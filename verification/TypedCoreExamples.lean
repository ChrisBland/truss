import SequentialConditions

namespace Truss.TypedCore.Examples

open Truss.Compositional

private def zero : Word := ⟨0, by decide⟩
private def one : Word := ⟨1, by decide⟩
private def largest : Word := ⟨wordLimit - 1, by decide⟩

private def slice (extent : Word) (cell : Word) : State :=
  { locals := fun _ => none, extent := extent, cells := fun _ => cell, writes := [] }

-- A checked destination is required before evaluation of the stored value.
example : execute 1 (.store (.literal zero) (.local 7)) (slice zero zero) =
    .trapped (.indexOutOfBounds 0) (slice zero zero) := rfl

example : execute 1 (.store (.literal zero) (.local 7)) (slice one zero) =
    .trapped (.uninitializedLocal 7) (slice one zero) := rfl

example : execute 1 (.ret (.add (.literal largest) (.literal one))) (slice zero zero) =
    .trapped .overflow (slice zero zero) := rfl

example : execute 1 (.ret (.add (.local 7) (.load (.literal zero)))) (slice zero zero) =
    .trapped (.uninitializedLocal 7) (slice zero zero) := rfl

example : execute 2 (.branch (.and (.literal false) (.less (.local 7) .length))
    (.ret (.literal one)) (.ret (.literal zero))) (slice zero zero) =
    .returned zero (slice zero zero) := rfl

example : execute 2 (.seq (.ret .length) (.store (.literal zero) (.literal zero)))
    (slice one one) = .returned one (slice one one) := rfl

private def spin : Command := .loop 0 (.literal true) .skip

example (state : State) : Diverges spin state := by
  intro fuel
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    cases fuel with
    | zero => rfl
    | succ fuel => simpa [spin, execute, Test.eval, evalOutcome] using ih

example (state : State) : NoTrap spin state := by
  exact checked_no_trap (fun _ _ _ => True) state spin ⟨trivial, fun _ _ => trivial⟩

private theorem frame_initial (allowed : Nat → Prop) (state : State) :
    Frame allowed state state := by
  refine ⟨rfl, ?_, [], by simp, ?_⟩
  · intro _ _
    rfl
  · simp

private theorem frame_assign {allowed : Nat → Prop} {entry final : State}
    (frame : Frame allowed entry final) (slot : Nat) (value : Word) :
    Frame allowed entry (final.assign slot value) := frame

private theorem frame_write {allowed : Nat → Prop} {entry final : State}
    (frame : Frame allowed entry final) {index : Nat} (permitted : allowed index) (value : Word) :
    Frame allowed entry (final.write index value) := by
  obtain ⟨extent, outside, suffix, appended, inside⟩ := frame
  refine ⟨extent, ?_, suffix ++ [⟨index, value⟩], ?_, ?_⟩
  · intro other excluded
    have different : other ≠ index := by
      intro same
      exact excluded (same ▸ permitted)
    rw [State.read_disjoint _ _ _ _ different]
    exact outside other excluded
  · simp [State.write, appended]
  · intro write member
    rcases List.mem_append.mp member with old | last
    · exact inside write old
    · have same := List.mem_singleton.mp last
      exact same ▸ permitted

private def fillTest : Test := .less (.local 0) .length

private def fillStep : Command :=
  .seq (.store (.local 0) (.literal zero))
    (.assign 0 (.add (.local 0) (.literal one)))

def fill : Command :=
  .seq (.assign 0 (.literal zero))
    (.seq (.loop 0 fillTest fillStep) (.ret .length))

def fillInvariant : Invariants := fun _ entry current =>
  ∃ position : Word, current.locals 0 = some position ∧ position.val ≤ current.extent.val ∧
    (∀ index, index < position.val → current.cells index = zero) ∧
    Frame (fun index => index < entry.extent.val) entry current

def fillContract : Contract where
  requires := fun _ => True
  ensures := fun entry returned final =>
    returned = entry.extent ∧ ∀ index, index < entry.extent.val → final.cells index = zero
  allowsWrite := fun entry index => index < entry.extent.val

private theorem fill_test (state : State) (position : Word)
    (known : state.locals 0 = some position) :
    fillTest.eval state = .ok (decide (position.val < state.extent.val)) := by
  simp [fillTest, Test.eval, Expr.eval, known, bind, Except.bind, pure, Except.pure]

private theorem fill_store (state : State) (position : Word)
    (known : state.locals 0 = some position) (inBounds : position.val < state.extent.val) :
    state.store (.local 0) (.literal zero) = .ok (state.write position.val zero) := by
  simp [State.store, State.checkedIndex, Expr.eval, known, inBounds, bind, Except.bind, pure, Except.pure]

private theorem fill_load (state : State) (position : Word)
    (known : state.locals 0 = some position) (within : position.val < state.extent.val) :
    (Expr.load (.local 0)).eval state = .ok (state.cells position.val) := by
  simp [Expr.eval, known, State.checkedIndex, within, bind, Except.bind, pure, Except.pure]

private theorem fill_increment (state : State) (position : Word)
    (known : state.locals 0 = some position) (fits : position.val + 1 < wordLimit) :
    (Expr.add (.local 0) (.literal one)).eval state = .ok ⟨position.val + 1, fits⟩ := by
  simp [Expr.eval, one, known, fits, bind, Except.bind]

private theorem fill_step_exec (fuel : Nat) (state : State) (position : Word)
    (known : state.locals 0 = some position) (inBounds : position.val < state.extent.val)
    (fits : position.val + 1 < wordLimit) :
    execute (fuel + 2) fillStep state =
      .next ((state.write position.val zero).assign 0 ⟨position.val + 1, fits⟩) := by
  have afterStore : (state.write position.val zero).locals 0 = some position := known
  simp [fillStep, execute, evalOutcome, fill_store state position known inBounds,
    fill_increment (state.write position.val zero) position afterStore fits]

-- The remaining extent bounds the number of back edges for any body that
-- advances the index once and preserves the slice length.
private theorem advancing_loop_terminates (step : Command) (stepFuel : Nat)
    (stepRuns : ∀ (extra : Nat) (state : State) (position : Word),
      state.locals 0 = some position → position.val < state.extent.val →
      ∀ fits : position.val + 1 < wordLimit,
        ∃ updated,
          execute (extra + stepFuel) step state = .next updated ∧
          updated.locals 0 = some ⟨position.val + 1, fits⟩ ∧ updated.extent = state.extent)
    (remaining : Nat) (state : State) (position : Word)
    (known : state.locals 0 = some position) (progress : position.val ≤ state.extent.val)
    (distance : state.extent.val - position.val = remaining) :
    ∃ final, execute (remaining + stepFuel + 1) (.loop 0 fillTest step) state = .next final := by
  induction remaining generalizing state position with
  | zero =>
    have finished : ¬ position.val < state.extent.val := by omega
    exact ⟨state, by simp [execute, fill_test state position known, finished, evalOutcome]⟩
  | succ remaining ih =>
    have inBounds : position.val < state.extent.val := by omega
    have fits : position.val + 1 < wordLimit :=
      Nat.lt_of_le_of_lt (Nat.succ_le_of_lt inBounds) state.extent.isLt
    let successor : Word := ⟨position.val + 1, fits⟩
    obtain ⟨updated, stepRan, newLocal, extent⟩ := stepRuns (remaining + 1) state position known inBounds fits
    have newProgress : successor.val ≤ updated.extent.val := by
      rw [extent]
      exact Nat.succ_le_of_lt inBounds
    have newDistance : updated.extent.val - successor.val = remaining := by
      rw [extent]
      change state.extent.val - (position.val + 1) = remaining
      omega
    obtain ⟨final, ran⟩ := ih updated successor newLocal newProgress newDistance
    have fuelEq : remaining + 1 + stepFuel = remaining + stepFuel + 1 := by omega
    rw [fuelEq] at stepRan
    refine ⟨final, ?_⟩
    rw [show remaining.succ + stepFuel + 1 = (remaining + stepFuel + 1) + 1 by omega]
    change evalOutcome state (fillTest.eval state) (fun take =>
      if take then
        match execute (remaining + stepFuel + 1) step state with
        | .next middle => execute (remaining + stepFuel + 1) (.loop 0 fillTest step) middle
        | outcome => outcome
      else .next state) = .next final
    simp [fill_test state position known, inBounds, evalOutcome, stepRan, ran]

private theorem fill_loop_terminates (remaining : Nat) (state : State) (position : Word)
    (known : state.locals 0 = some position) (progress : position.val ≤ state.extent.val)
    (distance : state.extent.val - position.val = remaining) :
    ∃ final, execute (remaining + 3) (.loop 0 fillTest fillStep) state = .next final := by
  refine advancing_loop_terminates fillStep 2 ?_ remaining state position known progress distance
  intro extra current index currentIndex within fits
  exact ⟨_, fill_step_exec extra current index currentIndex within fits, by simp [State.assign], rfl⟩

theorem fill_checked : fillContract.checked fillInvariant fill := by
  intro entry _
  simp only [fill, vc, Expr.eval, checked]
  constructor
  · refine ⟨zero, ?_, Nat.zero_le _, ?_, frame_assign (frame_initial _ entry) 0 zero⟩
    · simp [State.assign]
    · intro _ impossible
      exact False.elim (Nat.not_lt_zero _ impossible)
  · intro current established
    obtain ⟨position, known, progress, cleared, frame⟩ := established
    rw [fill_test current position known]
    by_cases inBounds : position.val < current.extent.val
    · have afterStore : (current.write position.val zero).locals 0 = some position := known
      have fits : position.val + 1 < wordLimit := by
        have bounded := current.extent.isLt
        omega
      simp only [inBounds, decide_true, checked, ↓reduceIte, fillStep, vc,
        fill_store current position known inBounds,
        fill_increment (current.write position.val zero) position afterStore fits]
      refine ⟨⟨position.val + 1, fits⟩, ?_, ?_, ?_, ?_⟩
      · simp [State.assign]
      · exact Nat.succ_le_of_lt inBounds
      · intro index populated
        by_cases latest : index = position.val
        · subst index
          exact current.read_same position.val zero
        · change index < position.val + 1 at populated
          have earlier : index < position.val := by omega
          rw [show ((current.write position.val zero).assign 0 _).cells index = current.cells index
            from current.read_disjoint position.val index zero latest]
          exact cleared index earlier
      · apply frame_assign (frame_write frame ?_ zero)
        rw [← frame.1]
        exact inBounds
    · simp only [inBounds, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨frame.1, ?_⟩, frame⟩
      intro index inEntry
      apply cleared
      rw [← frame.1] at inEntry
      omega

theorem fill_return (entry final : State) (fuel : Nat) (returned : Word)
    (ran : execute fuel fill entry = .returned returned final) :
    (returned = entry.extent ∧
      ∀ index, index < entry.extent.val → final.cells index = zero) ∧
      Frame (fun index => index < entry.extent.val) entry final := by
  simpa [ran, fillContract] using
    (fillContract.finite_outcome fillInvariant fill fill_checked fuel entry trivial)

theorem fill_terminates (entry : State) :
    ∃ final, execute (entry.extent.val + 5) fill entry = .returned entry.extent final := by
  let initialized := entry.assign 0 zero
  have known : initialized.locals 0 = some zero := by simp [initialized, State.assign]
  obtain ⟨final, ran⟩ := fill_loop_terminates entry.extent.val initialized zero known
    (Nat.zero_le _) (Nat.sub_zero _)
  have finished : execute (entry.extent.val + 5) fill entry = .returned final.extent final := by
    have returned : execute (entry.extent.val + 3) (.ret .length) final =
        .returned final.extent final := rfl
    have initializedOK : execute (entry.extent.val + 4) (.assign 0 (.literal zero)) entry =
        .next initialized := rfl
    change (match execute (entry.extent.val + 4) (.assign 0 (.literal zero)) entry with
      | .next middle => execute (entry.extent.val + 4) (.seq (.loop 0 fillTest fillStep) (.ret .length)) middle
      | outcome => outcome) = _
    rw [initializedOK]
    change (match execute (entry.extent.val + 3) (.loop 0 fillTest fillStep) initialized with
      | .next middle => execute (entry.extent.val + 3) (.ret .length) middle
      | outcome => outcome) = _
    simp [ran, returned]
  have expected := (fill_return entry final (entry.extent.val + 5) final.extent finished).1.1
  exact ⟨final, expected ▸ finished⟩

-- The same-body loop with an invariant that forgets the cleared prefix
-- cannot satisfy the return obligation.
example : ¬ fillContract.checked (fun _ _ _ => True) fill := by
  intro checkedFill
  have checkedAtEntry := checkedFill (slice one one) trivial
  simp only [fill, vc, Expr.eval, checked] at checkedAtEntry
  have exits := checkedAtEntry.2 ((slice one one).assign 0 one) trivial
  have reachesReturn := exits
  change _ ∧ _ at reachesReturn
  have cleared := reachesReturn.1.2 0 (by decide)
  have oneIsZero : one = zero := cleared
  exact (by decide : one ≠ zero) oneIsZero

private def callEntry : State := ((slice one one).assign 2 one).write 0 one

-- Argument failures follow caller expression order, and a callee cannot see a
-- caller local just because it uses the same slot number.
example : execute 2 (.call 1 [.local 7, .local 8] (.ret (.local 0))) callEntry =
    .trapped (.uninitializedLocal 7) callEntry := rfl

example : execute 3 (.call 1 [.literal zero]
    (.seq (.store (.local 0) (.literal zero)) (.ret (.local 2)))) callEntry =
    .trapped (.uninitializedLocal 2) (callEntry.write 0 zero) := rfl

example : execute 2 (.call 1 [] .skip) callEntry =
    .trapped .missingReturn callEntry := rfl

-- The pre-call write, two callee writes, and subsequent caller write keep
-- their order, including writes that leave a cell equal to its prior value.
example : execute 5
    (.seq (.call 1 [.literal zero, .literal one]
      (.seq (.store (.local 0) (.local 1))
        (.seq (.store (.local 0) (.local 0)) (.ret (.local 1)))))
      (.store (.literal zero) (.local 1))) callEntry =
    .next (((callEntry.write 0 one).write 0 zero).assign 1 one |>.write 0 one) := rfl

private def clearAt : Command :=
  .seq (.assign 1 (.load (.local 0)))
    (.seq (.store (.local 0) (.literal zero)) (.ret (.local 1)))

private def writesArgument (entered : State) (index : Nat) : Prop :=
  ∃ position : Word, entered.locals 0 = some position ∧ index = position.val

private def clearAtContract : Contract where
  requires := fun entered =>
    ∃ position : Word, entered.locals 0 = some position ∧ position.val < entered.extent.val
  ensures := fun entered value final =>
    ∀ position : Word, entered.locals 0 = some position →
      final.cells position.val = zero ∧ value = entered.cells position.val
  allowsWrite := writesArgument

private def noInvariants : Invariants := fun _ _ _ => True

private theorem clearAt_checked : clearAtContract.checked noInvariants clearAt := by
  intro entered admitted
  obtain ⟨position, known, within⟩ := admitted
  let previous := entered.cells position.val
  let saved := entered.assign 1 previous
  let cleared := saved.write position.val zero
  have loaded : (Expr.load (.local 0)).eval entered = .ok previous :=
    fill_load entered position known within
  have retained : saved.locals 0 = some position := by simp [saved, State.assign, known]
  have stored : saved.store (.local 0) (.literal zero) = .ok cleared :=
    fill_store saved position retained within
  have returned : (Expr.local 1).eval cleared = .ok previous := by
    simp [cleared, saved, Expr.eval, State.write, State.assign]
  change vc noInvariants entered clearAt (fun _ => False) _ entered
  simp only [clearAt, vc, loaded, checked]
  change checked (saved.store (.local 0) (.literal zero)) _
  rw [stored]
  simp only [checked, returned]
  constructor
  · intro index atIndex
    have same := Option.some.inj (known.symm.trans atIndex)
    subst index
    exact ⟨saved.read_same position.val zero, rfl⟩
  · apply frame_write (frame_assign (frame_initial _ entered) 1 previous) ?_ zero
    exact ⟨position, known, rfl⟩

private def fillByCallingStep : Command :=
  .seq (.call 1 [.local 0] clearAt)
    (.assign 0 (.add (.local 0) (.literal one)))

def fillByCalling : Command :=
  .seq (.assign 0 (.literal zero))
    (.seq (.loop 0 fillTest fillByCallingStep) (.ret .length))

private def lastOld (entry current : State) (position : Nat) : Prop :=
  0 < position → current.locals 1 = some (entry.cells (position - 1))

def fillByCallingInvariant : Invariants := fun _ entry current =>
  ∃ position : Word, current.locals 0 = some position ∧ position.val ≤ current.extent.val ∧
    (∀ index, index < position.val → current.cells index = zero) ∧
    Frame (fun index => index < position.val) entry current ∧
    lastOld entry current position.val ∧ current.locals 2 = entry.locals 2

def fillByCallingContract : Contract where
  requires := fun _ => True
  ensures := fun entry result final =>
    result = entry.extent ∧ (∀ index, index < entry.extent.val → final.cells index = zero) ∧
    lastOld entry final entry.extent.val ∧ final.locals 2 = entry.locals 2
  allowsWrite := fun entry index => index < entry.extent.val

private def afterClear (entry resumed : State) : Prop :=
  checked ((Expr.add (.local 0) (.literal one)).eval resumed)
    (fun incremented => fillByCallingInvariant 0 entry (resumed.assign 0 incremented))

private theorem fill_call_continuation (entry current : State) (position : Word)
    (known : current.locals 0 = some position) (within : position.val < current.extent.val)
    (cleared : ∀ index, index < position.val → current.cells index = zero)
    (prefixFrame : Frame (fun index => index < position.val) entry current)
    (savedLocal : current.locals 2 = entry.locals 2) :
    CallContinuation clearAtContract current (current.enter [position]) 1 (afterClear entry) := by
  let entered := current.enter [position]
  have argument : entered.locals 0 = some position := rfl
  intro oldCell final ensures calleeFrame
  obtain ⟨written, oldValue⟩ := ensures position argument
  let resumed := current.resume final 1 oldCell
  have samePosition : resumed.locals 0 = some position :=
    (current.resume_other_local final 1 0 oldCell (by decide)).trans known
  have fits : position.val + 1 < wordLimit :=
    Nat.lt_of_le_of_lt (Nat.succ_le_of_lt within) current.extent.isLt
  have increment := fill_increment resumed position samePosition fits
  have oldCellFromEntry : oldCell = entry.cells position.val := by
    exact oldValue.trans (prefixFrame.2.1 _ (Nat.lt_irrefl _))
  have frameAtCall : Frame (writesArgument entered) current resumed :=
    calleeFrame.resume 1 oldCell
  have extendedFrame : Frame (fun index => index < position.val + 1) entry resumed := by
    apply Frame.compose prefixFrame frameAtCall
    · intro _ earlier
      omega
    · intro index affected
      obtain ⟨argumentWord, readArg, atArgument⟩ := affected
      have same := Option.some.inj (argument.symm.trans readArg)
      subst argumentWord
      omega
  change checked ((Expr.add (.local 0) (.literal one)).eval resumed) _
  rw [increment]
  refine ⟨⟨position.val + 1, fits⟩, ?_, Nat.succ_le_of_lt within, ?_, ?_, ?_, ?_⟩
  · simp [State.assign]
  · intro index populated
    by_cases latest : index = position.val
    · subst index
      exact written
    · change index < position.val + 1 at populated
      have before : index < position.val := by omega
      have excluded : ¬writesArgument entered index := by
        rintro ⟨argumentWord, readArg, atArgument⟩
        have same := Option.some.inj (argument.symm.trans readArg)
        subst argumentWord
        exact latest atArgument
      exact (frameAtCall.2.1 index excluded).trans (cleared index before)
  · exact frame_assign extendedFrame 0 _
  · intro _
    simpa [resumed, State.assign] using oldCellFromEntry
  · have restored : resumed.locals 2 = entry.locals 2 :=
      (current.resume_other_local final 1 2 oldCell (by decide)).trans savedLocal
    simpa [State.assign] using restored

private def fillCallSummaries : CallSummaries := fun _ => ⟨clearAtContract, noInvariants⟩

theorem fillByCalling_conditions (entry : State) :
    ConditionsHold (requiredConditions fillCallSummaries fillByCallingContract
      fillByCallingInvariant fillByCalling entry) := by
  simp only [requiredConditions, fillByCalling, fillByCallingStep, makePlan,
    List.nil_append, List.cons_append, List.append_nil]
  intro root member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · simp only [Expr.eval, checked]
    refine ⟨zero, by simp [State.assign], Nat.zero_le _, ?_, ?_, ?_, rfl⟩
    · intro _ impossible
      exact False.elim (Nat.not_lt_zero _ impossible)
    · exact frame_assign (frame_initial _ entry) 0 zero
    · intro impossible
      exact False.elim (Nat.lt_irrefl _ impossible)
  · intro called admitted
    simp only [fillCallSummaries]
    have straight : StraightLine clearAt := .seq (.assign _ _) (.seq (.store _ _) (.ret _))
    have planned := makePlan_straight fillCallSummaries noInvariants called clearAt straight
      [0, 0, 0, 0, 1] (fun _ => False) (fun value final =>
        clearAtContract.ensures called value final ∧ Frame (clearAtContract.allowsWrite called) called final)
    refine ⟨?_, ?_⟩
    · rw [planned.2]
      exact clearAt_checked called admitted
    · rw [planned.1]
      simp [ConditionsHold]
  · intro current established
    obtain ⟨position, known, _, cleared, frame, _, savedLocal⟩ := established
    rw [fill_test current position known]
    by_cases within : position.val < current.extent.val
    · simp only [within, decide_true, ↓reduceIte, checked]
      have args : evalArguments current [.local 0] = .ok [position] := by
        simp [evalArguments, Expr.eval, known, bind, Except.bind, pure, Except.pure]
      rw [args]
      exact ⟨⟨position, rfl, within⟩,
        fill_call_continuation entry current position known within cleared frame savedLocal⟩
    · simp only [within, decide_false, Bool.false_eq_true, ↓reduceIte, checked]
  · intro current established
    obtain ⟨position, known, progress, cleared, frame, last, savedLocal⟩ := established
    rw [fill_test current position known]
    by_cases within : position.val < current.extent.val
    · simp only [within, decide_true, ↓reduceIte, checked]
    · simp only [within, decide_false, Bool.false_eq_true, ↓reduceIte, checked, Expr.eval]
      have reached : position.val = entry.extent.val := by
        rw [← frame.1]
        exact Nat.le_antisymm progress (Nat.le_of_not_gt within)
      refine ⟨⟨frame.1, ?_, ?_, savedLocal⟩, ?_⟩
      · simpa only [reached] using cleared
      · simpa only [reached] using last
      · simpa only [reached] using frame

theorem fillByCalling_checked :
    fillByCallingContract.checked fillByCallingInvariant fillByCalling :=
  requiredConditions_sound fillCallSummaries fillByCallingContract fillByCallingInvariant fillByCalling
    (fun entry _ => fillByCalling_conditions entry)

theorem fillByCalling_return (entry final : State) (fuel : Nat) (result : Word)
    (ran : execute fuel fillByCalling entry = .returned result final) :
    fillByCallingContract.ensures entry result final ∧
      Frame (fillByCallingContract.allowsWrite entry) entry final := by
  simpa [ran] using
    (fillByCallingContract.finite_outcome fillByCallingInvariant fillByCalling
      fillByCalling_checked fuel entry trivial)

private theorem clearAt_runs (extra : Nat) (entered : State) (position : Word)
    (known : entered.locals 0 = some position) (within : position.val < entered.extent.val) :
    execute (extra + 3) clearAt entered =
      .returned (entered.cells position.val)
        ((entered.assign 1 (entered.cells position.val)).write position.val zero) := by
  let saved := entered.assign 1 (entered.cells position.val)
  have retained : saved.locals 0 = some position := by simp [saved, State.assign, known]
  have returned : (Expr.local 1).eval (saved.write position.val zero) =
      .ok (entered.cells position.val) := by
    simp [saved, State.assign, State.write, Expr.eval]
  simp [clearAt, execute, evalOutcome, fill_load entered position known within,
    fill_store saved position retained within, returned, saved]

private theorem fill_call_step_runs (extra : Nat) (current : State) (position : Word)
    (known : current.locals 0 = some position) (within : position.val < current.extent.val)
    (fits : position.val + 1 < wordLimit) :
    ∃ updated, execute (extra + 5) fillByCallingStep current = .next updated ∧
      updated.locals 0 = some ⟨position.val + 1, fits⟩ ∧ updated.extent = current.extent := by
  let entered := current.enter [position]
  let prior := current.cells position.val
  let resumed := (current.write position.val zero).assign 1 prior
  have args : evalArguments current [.local 0] = .ok [position] := by
    simp [evalArguments, Expr.eval, known, bind, Except.bind, pure, Except.pure]
  have helper := clearAt_runs extra entered position rfl within
  have callRan : execute (extra + 4) (.call 1 [.local 0] clearAt) current = .next resumed := by
    change evalOutcome current (evalArguments current [.local 0]) _ = _
    rw [args]
    simp only [evalOutcome, ← show entered = current.enter [position] from rfl, helper]
    rfl
  have sameLocal : resumed.locals 0 = some position := by
    simp [resumed, State.write, State.assign, known]
  let updated := resumed.assign 0 ⟨position.val + 1, fits⟩
  have stepRan : execute (extra + 5) fillByCallingStep current = .next updated := by
    change (match execute (extra + 4) (.call 1 [.local 0] clearAt) current with
      | .next middle => execute (extra + 4) (.assign 0 (.add (.local 0) (.literal one))) middle
      | outcome => outcome) = _
    rw [callRan]
    simp [execute, evalOutcome, fill_increment resumed position sameLocal fits, updated]
  exact ⟨updated, stepRan, by simp [updated, State.assign], rfl⟩

theorem fillByCalling_terminates (entry : State) :
    ∃ final, execute (entry.extent.val + 8) fillByCalling entry = .returned entry.extent final := by
  let initialized := entry.assign 0 zero
  have known : initialized.locals 0 = some zero := by simp [initialized, State.assign]
  obtain ⟨final, ran⟩ := advancing_loop_terminates fillByCallingStep 5 fill_call_step_runs
    entry.extent.val initialized zero known (Nat.zero_le _) (Nat.sub_zero _)
  have finished : execute (entry.extent.val + 8) fillByCalling entry = .returned final.extent final := by
    change (match execute (entry.extent.val + 7) (.assign 0 (.literal zero)) entry with
      | .next middle =>
        execute (entry.extent.val + 7) (.seq (.loop 0 fillTest fillByCallingStep) (.ret .length)) middle
      | outcome => outcome) = _
    rw [show execute (entry.extent.val + 7) (.assign 0 (.literal zero)) entry =
      .next initialized from rfl]
    change (match execute (entry.extent.val + 6) (.loop 0 fillTest fillByCallingStep) initialized with
      | .next middle => execute (entry.extent.val + 6) (.ret .length) middle
      | outcome => outcome) = _
    rw [ran]
    rfl
  have expected := (fillByCalling_return entry final (entry.extent.val + 8) final.extent finished).1.1
  exact ⟨final, expected ▸ finished⟩

theorem fillByCalling_subview {caller : State} (view : Subview caller) :
    ∃ callee, execute (view.length.val + 8) fillByCalling (view.enter []) =
        .returned view.length callee ∧
      (∀ i < view.length.val, (view.restore callee).cells (view.first + i) = zero) ∧
      Frame (fun i => view.first ≤ i ∧ i < view.first + view.length.val)
        caller (view.restore callee) := by
  obtain ⟨callee, ran⟩ := fillByCalling_terminates (view.enter [])
  obtain ⟨⟨_, filled, _, _⟩, frame⟩ := fillByCalling_return (view.enter []) callee _ _ ran
  refine ⟨callee, ran, ?_, ?_⟩
  · intro index inside
    have window : view.first ≤ view.first + index ∧ view.first + index < view.first + view.length.val := by
      omega
    simpa [Subview.restore, window] using filled index inside
  · have translated := Subview.restore_frame view [] (fun i => i < view.length.val) (fun _ h => h) frame
    have interval : (fun i => ∃ relative, relative < view.length.val ∧
        relative < view.length.val ∧ i = view.first + relative) =
        (fun i => view.first ≤ i ∧ i < view.first + view.length.val) := by
      funext index
      apply propext
      constructor
      · rintro ⟨relative, fits, _, rfl⟩
        omega
      · rintro ⟨before, after⟩
        exact ⟨index - view.first, by omega, by omega, by omega⟩
    simpa only [interval] using translated

def clearSpan : Command :=
  .seq (.viewCall 2 (.local 0) (.local 1) [] fillByCalling) (.ret (.local 2))

def shiftedFillPost {entry : State} (view : Subview entry) (value : Word) (final : State) : Prop :=
  value = view.length ∧
    (∀ index < view.length.val, final.cells (view.first + index) = zero) ∧
    Frame (fun index => view.first ≤ index ∧ index < view.first + view.length.val) entry final

theorem clearSpan_checked (entry : State) (view : Subview entry)
    (window : evalSubview entry (.local 0) (.local 1) = .ok view) :
    vc noInvariants entry clearSpan (fun _ => False) (shiftedFillPost view) entry := by
  let entered := view.enter []
  have writes : viewWrite fillByCallingContract entered = fillByCallingContract.allowsWrite entered := by
    funext index
    exact propext ⟨And.left, fun within => ⟨within, within⟩⟩
  have checkedFill := fillByCalling_checked entered trivial
  simp only [clearSpan, vc, window, checked, evalArguments]
  refine ⟨fillByCallingContract, fillByCallingInvariant, trivial, ?_, ?_⟩
  · change vc fillByCallingInvariant entered fillByCalling (fun _ => False)
      (fun value final => fillByCallingContract.ensures entered value final ∧
        Frame (viewWrite fillByCallingContract entered) entered final) entered
    rwa [writes]
  · intro value final ensured frame
    change checked ((Expr.local 2).eval ((view.restore final).assign 2 value)) (fun result =>
      shiftedFillPost view result ((view.restore final).assign 2 value))
    simp only [Expr.eval, State.assign, checked]
    obtain ⟨sized, filled, _, _⟩ := ensured
    refine ⟨sized, ?_, ?_⟩
    · intro index within
      have relative : view.first ≤ view.first + index ∧
          view.first + index < view.first + view.length.val := by omega
      simpa [Subview.restore, relative, entered] using filled index within
    · have translated := Subview.restore_frame view [] (viewWrite fillByCallingContract entered)
        (fun _ relative => relative.2) frame
      refine ⟨translated.1, ?_, ?_⟩
      · intro index outside
        exact translated.2.1 index (by
          rintro ⟨relative, _, within, rfl⟩
          exact outside (by omega))
      · obtain ⟨suffix, trace, permitted⟩ := translated.2.2
        refine ⟨suffix, trace, ?_⟩
        intro write member
        obtain ⟨relative, _, within, moved⟩ := permitted write member
        omega

theorem clearSpan_finite_outcome (entry : State) (view : Subview entry)
    (window : evalSubview entry (.local 0) (.local 1) = .ok view) (fuel : Nat) :
    Satisfies (fun _ => False) (shiftedFillPost view) (execute fuel clearSpan entry) :=
  vc_sound noInvariants entry fuel clearSpan _ _ entry (clearSpan_checked entry view window)

theorem clearSpan_terminates (entry : State) (view : Subview entry)
    (window : evalSubview entry (.local 0) (.local 1) = .ok view) :
    ∃ final, execute (view.length.val + 10) clearSpan entry = .returned view.length final := by
  obtain ⟨callee, ran⟩ := fillByCalling_terminates (view.enter [])
  refine ⟨(view.restore callee).assign 2 view.length, ?_⟩
  show execute (view.length.val + 8 + 1 + 1) clearSpan entry = _
  rw [clearSpan, execute, execute, window]
  simp only [evalOutcome, evalArguments, Subview.enter] at *
  rw [ran]
  rfl

private def weakenedClearAt : Contract :=
  { clearAtContract with ensures := fun _ _ _ => True }

-- An admitted return of the weakened summary can leave the selected cell
-- untouched. That summary cannot establish the cleared-prefix continuation.
example : ¬ CallContinuation weakenedClearAt callEntry (callEntry.enter [zero]) 1
    (fun resumed => resumed.cells 0 = zero) := by
  intro continuation
  let entered := callEntry.enter [zero]
  have unchanged := frame_initial (weakenedClearAt.allowsWrite entered) entered
  have oneIsZero : one = zero := continuation one entered trivial unchanged
  exact (by decide : one ≠ zero) oneIsZero

end Truss.TypedCore.Examples
