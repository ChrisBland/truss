import SequentialConditions

namespace Truss.TypedCore.Fingerprint

open Truss.Compositional

private def zero : Word := ⟨0, by decide⟩
private def one : Word := ⟨1, by decide⟩
private def basis : Word := ⟨14695981039346656037, by decide⟩
private def prime : Word := ⟨1099511628211, by decide⟩

def byteInputs (state : State) : Prop :=
  ∀ index, index < state.extent.val → (state.cells index).val < 256

def foldPrefix (cells : Nat → Word) : Nat → Word
  | 0 => basis
  | index + 1 =>
    ⟨((foldPrefix cells index).val ^^^ (cells index).val) % wordLimit * prime.val % wordLimit,
      Nat.mod_lt _ (by decide)⟩

private theorem bitvecFoldStep {width byteWidth a b factor : Nat}
    (fitsA : a < 2 ^ width) (fitsB : b < 2 ^ byteWidth)
    (fitsWidth : byteWidth ≤ width) (fitsFactor : factor < 2 ^ width) :
    ((BitVec.ofNat width a ^^^ (BitVec.ofNat byteWidth b).setWidth width)
      * BitVec.ofNat width factor).toNat =
      (a ^^^ b) % (2 ^ width) * factor % (2 ^ width) := by
  have fitsB' := Nat.lt_of_lt_of_le fitsB (Nat.pow_le_pow_right (by decide) fitsWidth)
  have fitsXor := Nat.xor_lt_two_pow fitsA fitsB'
  simp only [BitVec.toNat_mul, BitVec.toNat_xor, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt fitsA, Nat.mod_eq_of_lt fitsB, Nat.mod_eq_of_lt fitsB',
    Nat.mod_eq_of_lt fitsFactor, Nat.mod_eq_of_lt fitsXor]

/-- A zero-extended byte load, EOR and modular MUL give the audited fold step. -/
theorem nativeStep_matches (hash byte : Word) (fitsByte : byte.val < 256) :
    ((BitVec.ofNat 64 hash.val ^^^ (BitVec.ofNat 8 byte.val).setWidth 64)
      * BitVec.ofNat 64 prime.val).toNat =
      (hash.val ^^^ byte.val) % wordLimit * prime.val % wordLimit := by
  exact bitvecFoldStep hash.isLt fitsByte (by decide) prime.isLt

def nativePrefix (cells : Nat → Word) : Nat → BitVec 64
  | 0 => BitVec.ofNat 64 basis.val
  | index + 1 =>
    (nativePrefix cells index ^^^ (BitVec.ofNat 8 (cells index).val).setWidth 64)
      * BitVec.ofNat 64 prime.val

theorem nativePrefix_matches (cells : Nat → Word) (index : Nat)
    (valid : ∀ position, position < index → (cells position).val < 256) :
    (nativePrefix cells index).toNat = (foldPrefix cells index).val := by
  induction index with
  | zero => exact Nat.mod_eq_of_lt basis.isLt
  | succ index ih =>
    have inductEq := ih (fun position inside => valid position (Nat.lt_succ_of_lt inside))
    have equal : nativePrefix cells index = BitVec.ofNat 64 (foldPrefix cells index).val := by
      apply BitVec.eq_of_toNat_eq
      rw [inductEq, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (foldPrefix cells index).isLt).symm
    rw [nativePrefix, equal]
    exact nativeStep_matches (foldPrefix cells index) (cells index) (valid index (Nat.lt_succ_self _))

private def guard : Test := .less (.local 1) .length
private def nextIndex : Expr := .add (.local 1) (.literal one)
private def mixed : Expr := .wrappingMul (.xor (.local 0) (.loadByte (.local 1))) (.literal prime)
private def step : Command :=
  .seq (.assign 2 nextIndex) (.seq (.assign 0 mixed) (.assign 1 (.local 2)))

def body : Command :=
  .seq (.assign 0 (.literal basis)) (.seq (.assign 1 (.literal zero))
    (.seq (.loop 0 guard step) (.ret (.local 0))))

def invariant : Invariants := fun _ entry current =>
  ∃ index : Word, current.locals 1 = some index ∧ index.val ≤ entry.extent.val ∧
    current.locals 0 = some (foldPrefix entry.cells index.val) ∧
    Frame (fun _ => False) entry current

def contract : Contract where
  requires := byteInputs
  ensures := fun entry value _ => value = foldPrefix entry.cells entry.extent.val
  allowsWrite := fun _ _ => False

private def noCalls : CallSummaries := fun _ => ⟨contract, invariant⟩

private theorem test_at (current : State) (index : Word) (known : current.locals 1 = some index) :
    guard.eval current = .ok (decide (index.val < current.extent.val)) := by
  simp [guard, Test.eval, Expr.eval, known, bind, Except.bind, pure, Except.pure]

private theorem index_at (current : State) (index : Word) (known : current.locals 1 = some index)
    (fits : index.val + 1 < wordLimit) :
    nextIndex.eval current = .ok ⟨index.val + 1, fits⟩ := by
  simp [nextIndex, Expr.eval, known, one, fits, bind, Except.bind]

private theorem mix_at (entry current : State) (index : Word)
    (known : current.locals 1 = some index) (acc : current.locals 0 = some (foldPrefix entry.cells index.val))
    (frame : Frame (fun _ => False) entry current) (inside : index.val < entry.extent.val)
    (valid : byteInputs entry) :
    mixed.eval current = .ok (foldPrefix entry.cells (index.val + 1)) := by
  have same := frame.2.1 index.val id
  have fits : index.val < current.extent.val := frame.1.symm ▸ inside
  simp [mixed, Expr.eval, known, acc, State.checkedIndex, fits, same, valid _ inside,
    foldPrefix, bind, Except.bind, pure, Except.pure]

private theorem frame_init (entry : State) : Frame (fun _ => False) entry entry := by
  exact ⟨rfl, fun _ _ => rfl, [], by simp, by simp⟩

theorem checkedConditions (entry : State) (valid : byteInputs entry) :
    ConditionsHold (requiredConditions noCalls contract invariant body entry) := by
  simp only [requiredConditions, body, step, makePlan, List.nil_append, List.append_nil]
  intro root member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · simp only [Expr.eval, checked, invariant]
    exact ⟨zero, by simp [State.assign], Nat.zero_le _, by simp [State.assign, zero, foldPrefix], frame_init entry⟩
  · intro current holds
    obtain ⟨index, known, _, acc, frame⟩ := holds
    rw [test_at current index known]
    by_cases inside : index.val < current.extent.val
    · have within : index.val < entry.extent.val := frame.1 ▸ inside
      have fits := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt within) entry.extent.isLt
      let successor : Word := ⟨index.val + 1, fits⟩
      let bumped := current.assign 2 successor
      have readIndex : bumped.locals 1 = some index := by simp [bumped, State.assign, known]
      have readAcc : bumped.locals 0 = some (foldPrefix entry.cells index.val) := by
        simp [bumped, State.assign, acc]
      have computed := mix_at entry bumped index readIndex readAcc frame within valid
      simp only [inside, decide_true, ↓reduceIte, checked, index_at current index known fits]
      change checked (mixed.eval bumped) fun hash =>
        checked ((Expr.local 2).eval (bumped.assign 0 hash)) fun saved =>
          invariant 0 entry ((bumped.assign 0 hash).assign 1 saved)
      rw [computed]
      simp only [checked]
      have saved : (Expr.local 2).eval (bumped.assign 0 (foldPrefix entry.cells (index.val + 1))) =
          .ok successor := by simp [Expr.eval, State.assign, bumped]
      rw [saved]
      exact ⟨successor, by simp [State.assign], Nat.succ_le_of_lt within,
        by simp [State.assign, successor], frame⟩
    · simp [inside, checked]
  · intro current holds
    obtain ⟨index, known, progress, acc, frame⟩ := holds
    rw [test_at current index known]
    by_cases inside : index.val < current.extent.val
    · simp [inside, checked]
    · have done : index.val = entry.extent.val := Nat.le_antisymm progress (by
        simpa [frame.1] using Nat.le_of_not_gt inside)
      simp [checked, Expr.eval, acc, contract, done, frame]

theorem finiteOutcome (entry : State) (valid : byteInputs entry) (fuel : Nat) :
    match execute fuel body entry with
    | .returned value final => value = foldPrefix entry.cells entry.extent.val ∧
        Frame (fun _ => False) entry final
    | .outOfFuel => True
    | _ => False :=
  generated_finite_outcome noCalls contract invariant body checkedConditions fuel entry valid

private theorem loopStops (entry : State) (valid : byteInputs entry) (remaining : Nat)
    (current : State) (holds : invariant 0 entry current)
    (distance : entry.extent.val - ((current.locals 1).getD zero).val = remaining) :
    ∃ final, execute (remaining + 4) (.loop 0 guard step) current = .next final := by
  induction remaining generalizing current with
  | zero =>
    obtain ⟨index, known, _, _, frame⟩ := holds
    simp only [known, Option.getD_some] at distance
    have finished : ¬ index.val < current.extent.val := by rw [frame.1]; omega
    exact ⟨current, by simp [execute, test_at current index known, finished, evalOutcome]⟩
  | succ remaining ih =>
    obtain ⟨index, known, _, acc, frame⟩ := holds
    simp only [known, Option.getD_some] at distance
    have inside : index.val < entry.extent.val := by omega
    have fits := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt inside) entry.extent.isLt
    let successor : Word := ⟨index.val + 1, fits⟩
    let bumped := current.assign 2 successor
    let nextHash := foldPrefix entry.cells (index.val + 1)
    let mixedState := bumped.assign 0 nextHash
    let updated := mixedState.assign 1 successor
    have readIndex : bumped.locals 1 = some index := by simp [bumped, State.assign, known]
    have readAcc : bumped.locals 0 = some (foldPrefix entry.cells index.val) := by simp [bumped, State.assign, acc]
    have computed := mix_at entry bumped index readIndex readAcc frame inside valid
    have saved : (Expr.local 2).eval mixedState = .ok successor := by
      simp [mixedState, Expr.eval, State.assign, bumped]
    have stepRan : execute (remaining + 4) step current = .next updated := by
      rw [step, execute]
      change (match evalOutcome current (nextIndex.eval current) (fun word => .next (current.assign 2 word)) with
        | .next middle => execute (remaining + 3) (.seq (.assign 0 mixed) (.assign 1 (.local 2))) middle
        | outcome => outcome) = _
      rw [index_at current index known fits]
      change execute (remaining + 3) (.seq (.assign 0 mixed) (.assign 1 (.local 2))) bumped = _
      rw [execute]
      change (match evalOutcome bumped (mixed.eval bumped) (fun word => .next (bumped.assign 0 word)) with
        | .next final => execute (remaining + 2) (.assign 1 (.local 2)) final
        | outcome => outcome) = _
      simp only [computed, evalOutcome]
      change evalOutcome mixedState ((Expr.local 2).eval mixedState) (fun word => .next (mixedState.assign 1 word)) = _
      rw [saved]
      rfl
    have newLocal : updated.locals 1 = some successor := by simp [updated, State.assign]
    have progress : successor.val ≤ entry.extent.val := Nat.succ_le_of_lt inside
    have established : invariant 0 entry updated :=
      ⟨successor, newLocal, progress, by simp [updated, mixedState, nextHash, successor, State.assign], frame⟩
    have shorter : entry.extent.val - ((updated.locals 1).getD zero).val = remaining := by
      simp only [newLocal, Option.getD_some, successor]
      omega
    obtain ⟨final, done⟩ := ih updated established shorter
    have test : index.val < current.extent.val := frame.1.symm ▸ inside
    exact ⟨final, by
      rw [show remaining.succ + 4 = (remaining + 4) + 1 by omega, execute]
      simp only [test_at current index known, test, decide_true, evalOutcome, ↓reduceIte, stepRan, done]⟩

theorem terminates (entry : State) (valid : byteInputs entry) :
    ∃ final, execute (entry.extent.val + 7) body entry =
      .returned (foldPrefix entry.cells entry.extent.val) final := by
  let ready := (entry.assign 0 basis).assign 1 zero
  have established : invariant 0 entry ready :=
    ⟨zero, by simp [ready, State.assign], Nat.zero_le _, by simp [ready, State.assign, zero, foldPrefix],
      frame_init entry⟩
  obtain ⟨final, ran⟩ := loopStops entry valid entry.extent.val ready established (by simp [ready, State.assign, zero])
  have returns : execute (entry.extent.val + 7) body entry =
      evalOutcome final ((Expr.local 0).eval final) (fun word => .returned word final) := by
    rw [body, execute]
    change execute (entry.extent.val + 6) (.seq (.assign 1 (.literal zero))
      (.seq (.loop 0 guard step) (.ret (.local 0)))) (entry.assign 0 basis) = _
    rw [execute]
    change execute (entry.extent.val + 5) (.seq (.loop 0 guard step) (.ret (.local 0))) ready = _
    rw [execute, ran]
    rfl
  have checked := finiteOutcome entry valid (entry.extent.val + 7)
  rw [returns] at checked ⊢
  cases found : (Expr.local 0).eval final with
  | error trap => simp [found, evalOutcome] at checked
  | ok value =>
    simp only [found, evalOutcome] at checked ⊢
    exact ⟨final, by rw [checked.1]⟩

end Truss.TypedCore.Fingerprint
