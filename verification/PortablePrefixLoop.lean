import PortableProgram

namespace Truss.Compositional.Portable

open Truss.TypedCore

private def zero : Word := ⟨0, by decide⟩
private def one : Word := ⟨1, by decide⟩

private def prefixGuard (cursor stop : Nat) : Test :=
  .less (.local cursor) (.local stop)

private def prefixStep (cursor : Nat) (value : Expr) : Command :=
  .seq (.store (.local cursor) value)
    (.assign cursor (.add (.local cursor) (.literal one)))

/-- The modeled command initializes the actual cursor slot, writes its cell
    on each visit, and returns the unchanged stop parameter. -/
def prefixUpdate (cursor stop : Nat) (value : Expr) : Command :=
  .seq (.assign cursor (.literal zero))
    (.seq (.loop 0 (prefixGuard cursor stop) (prefixStep cursor value))
      (.ret (.local stop)))

/-- The replacement is a literal or an initialized parameter distinct from
    the cursor. The typed projection admits the element width. -/
inductive StableReplacement (cursor : Nat) (state : State) : Expr → Word → Prop where
  | literal (value : Word) : StableReplacement cursor state (.literal value) value
  | parameter {slot : Nat} {value : Word}
      (different : slot ≠ cursor) (bound : state.locals slot = some value) :
      StableReplacement cursor state (.local slot) value

private theorem StableReplacement.evaluates
    (binding : StableReplacement cursor state expression value) :
    expression.eval state = .ok value := by
  cases binding with
  | literal => rfl
  | parameter _ bound => simp [Expr.eval, bound]

private theorem StableReplacement.assign
    (binding : StableReplacement cursor state expression value) (position : Word) :
    StableReplacement cursor (state.assign cursor position) expression value := by
  cases binding with
  | literal => exact .literal _
  | parameter different bound =>
    exact .parameter different (by simp [State.assign, different, bound])

private theorem StableReplacement.step
    (binding : StableReplacement cursor state expression value) (index : Nat) (next : Word) :
    StableReplacement cursor ((state.write index value).assign cursor next) expression value := by
  cases binding with
  | literal => exact .literal _
  | parameter different bound =>
    exact .parameter different (by simp [State.assign, State.write, different, bound])

def prefixWrites (first count : Nat) (value : Word) : List Write :=
  (List.range' first count).map fun index => ⟨index, value⟩

private theorem guardEval (state : State) (cursor stopSlot : Nat) (position stop : Word)
    (positionAt : state.locals cursor = some position) (stopAt : state.locals stopSlot = some stop) :
    (prefixGuard cursor stopSlot).eval state = .ok (decide (position.val < stop.val)) := by
  simp [prefixGuard, Test.eval, Expr.eval, positionAt, stopAt, bind, Except.bind,
    pure, Except.pure]

private theorem stepExec (fuel : Nat) (state : State) (cursor : Nat) (position value : Word)
    (expression : Expr) (positionAt : state.locals cursor = some position)
    (binding : StableReplacement cursor state expression value) (within : position.val < state.extent.val)
    (incrementFits : position.val + 1 < wordLimit) :
    execute (fuel + 2) (prefixStep cursor expression) state =
      .next ((state.write position.val value).assign cursor ⟨position.val + 1, incrementFits⟩) := by
  have valueAt := binding.evaluates
  have stored : state.store (.local cursor) expression = .ok (state.write position.val value) := by
    simp [State.store, State.checkedIndex, Expr.eval, positionAt, within, valueAt, bind,
      Except.bind, pure, Except.pure]
  have afterStore : (state.write position.val value).locals cursor = some position := positionAt
  have increased : (Expr.add (.local cursor) (.literal one)).eval (state.write position.val value) =
      .ok ⟨position.val + 1, incrementFits⟩ := by
    simp [Expr.eval, one, afterStore, incrementFits, bind, Except.bind]
  simp [prefixStep, execute, evalOutcome, stored, increased]

private theorem loopRuns (cursor stopSlot : Nat) (expression : Expr) (stop value : Word)
    (stopDistinct : stopSlot ≠ cursor) (remaining : Nat) (state : State) (position : Word)
    (positionAt : state.locals cursor = some position) (stopAt : state.locals stopSlot = some stop)
    (binding : StableReplacement cursor state expression value) (fits : stop.val ≤ state.extent.val)
    (progress : position.val ≤ stop.val) (distance : stop.val - position.val = remaining) :
    ∃ final, execute (remaining + 3) (.loop 0 (prefixGuard cursor stopSlot) (prefixStep cursor expression))
        state = .next final ∧
      final.locals stopSlot = some stop ∧ final.extent = state.extent ∧
      (∀ index, final.cells index =
        if position.val ≤ index ∧ index < stop.val then value else state.cells index) ∧
      final.writes = state.writes ++ prefixWrites position.val remaining value := by
  induction remaining generalizing state position with
  | zero =>
    have finished : ¬ position.val < stop.val := by omega
    refine ⟨state, ?_, stopAt, rfl, ?_, by simp [prefixWrites]⟩
    · simp [execute, guardEval state cursor stopSlot position stop positionAt stopAt,
        finished, evalOutcome]
    · intro index
      have outside : ¬ (position.val ≤ index ∧ index < stop.val) := by omega
      simp [outside]
  | succ remaining ih =>
    have active : position.val < stop.val := by omega
    have within : position.val < state.extent.val := by omega
    have incrementFits : position.val + 1 < wordLimit :=
      Nat.lt_of_le_of_lt (Nat.succ_le_of_lt active) stop.isLt
    let next : Word := ⟨position.val + 1, incrementFits⟩
    let middle := (state.write position.val value).assign cursor next
    have middlePosition : middle.locals cursor = some next := by simp [middle, State.assign]
    have middleStop : middle.locals stopSlot = some stop := by
      simp [middle, State.assign, State.write, stopDistinct, stopAt]
    have middleProgress : next.val ≤ stop.val := Nat.succ_le_of_lt active
    have middleDistance : stop.val - next.val = remaining := by
      change stop.val - (position.val + 1) = remaining
      omega
    obtain ⟨final, ran, finalStop, extent, cells, writes⟩ :=
      ih middle next middlePosition middleStop (binding.step position.val next)
        fits middleProgress middleDistance
    have advanced : execute (remaining + 3) (prefixStep cursor expression) state = .next middle :=
      stepExec (remaining + 1) state cursor position value expression positionAt binding within incrementFits
    refine ⟨final, ?_, finalStop, extent, ?_, ?_⟩
    · rw [show remaining.succ + 3 = (remaining + 3) + 1 by omega]
      change evalOutcome state ((prefixGuard cursor stopSlot).eval state) (fun take =>
        if take then
          match execute (remaining + 3) (prefixStep cursor expression) state with
          | .next updated =>
            execute (remaining + 3) (.loop 0 (prefixGuard cursor stopSlot) (prefixStep cursor expression)) updated
          | outcome => outcome
        else .next state) = .next final
      simp [guardEval state cursor stopSlot position stop positionAt stopAt, active,
        evalOutcome, advanced, ran]
    · intro index
      rw [cells]
      change (if position.val + 1 ≤ index ∧ index < stop.val then value
        else if index = position.val then value else state.cells index) =
        if position.val ≤ index ∧ index < stop.val then value else state.cells index
      by_cases latest : index = position.val
      · subst index
        simp [active]
      · have same : (position.val + 1 ≤ index ∧ index < stop.val) ↔
            (position.val ≤ index ∧ index < stop.val) := by omega
        simp [latest, same]
    · simp [writes, middle, State.assign, State.write, prefixWrites, next, List.range'_succ,
        List.append_assoc]

/-- Exact finite result, including the ordered interval of writes and a
    frame preserving every suffix cell. -/
structure PrefixUpdateResult (cursor stopSlot : Nat) (expression : Expr)
    (entry final : State) (stop value : Word) : Prop where
  execution : execute (stop.val + 5) (prefixUpdate cursor stopSlot expression) entry =
    .returned stop final
  cells : ∀ index, index < stop.val → final.cells index = value
  frame : Frame (fun index => index < stop.val) entry final
  writes : final.writes = entry.writes ++ prefixWrites 0 stop.val value

theorem prefixUpdate_correct (cursor stopSlot : Nat) (expression : Expr)
    (entry : State) (stop value : Word) (stopDistinct : stopSlot ≠ cursor)
    (stopAt : entry.locals stopSlot = some stop)
    (binding : StableReplacement cursor entry expression value) (fits : stop.val ≤ entry.extent.val) :
    ∃ final, PrefixUpdateResult cursor stopSlot expression entry final stop value := by
  let initialized := entry.assign cursor zero
  have positionAt : initialized.locals cursor = some zero := by simp [initialized, State.assign]
  have initializedStop : initialized.locals stopSlot = some stop := by
    simp [initialized, State.assign, stopDistinct, stopAt]
  obtain ⟨final, ran, finalStop, extent, cells, writes⟩ :=
    loopRuns cursor stopSlot expression stop value stopDistinct stop.val initialized zero positionAt
      initializedStop (binding.assign zero) fits (Nat.zero_le _) (Nat.sub_zero _)
  refine ⟨final, ?_, ?_, ?_, writes⟩
  · have finish : execute (stop.val + 3) (.ret (.local stopSlot)) final = .returned stop final := by
      simp [execute, Expr.eval, finalStop, evalOutcome]
    change (match execute (stop.val + 3) (.loop 0 (prefixGuard cursor stopSlot) (prefixStep cursor expression))
        initialized with
      | .next middle => execute (stop.val + 3) (.ret (.local stopSlot)) middle
      | outcome => outcome) = .returned stop final
    rw [ran]
    exact finish
  · intro index belongs
    simpa [zero, belongs] using cells index
  · refine ⟨extent, ?_, prefixWrites 0 stop.val value, writes, ?_⟩
    · intro index outside
      simpa [zero, outside, initialized, State.assign] using cells index
    · intro write member
      obtain ⟨index, inside, rfl⟩ := List.mem_map.mp member
      have bounds := List.mem_range'.mp inside
      simp at bounds
      exact bounds

-- The entry root binds the same stop and view that the executable uses.
def prefixCapacityRoot (premises : List (Formula (SliceScope width scope)))
    (stop : Term (SliceScope width scope) .integer) : Obligation :=
  ⟨_, premises, .lessEqual stop (.length (.var .here))⟩

theorem FamilyProof.prefixCapacity {roots : List Obligation} (proof : FamilyProof roots)
    {premises : List (Formula (SliceScope width scope))}
    {term : Term (SliceScope width scope) .integer} (member : prefixCapacityRoot premises term ∈ roots)
    (entry : State) (stop : Word) (env : Env (SliceScope width scope))
    (natural : NaturalParameters env) (admitted : HypothesesHold env premises)
    (stopBinding : term.eval env = some (Int.ofNat stop.val))
    (extentBinding : env.1.length = entry.extent.val) : stop.val ≤ entry.extent.val := by
  obtain ⟨stopInt, extentInt, atStop, atExtent, fits⟩ :=
    proof.sound (prefixCapacityRoot premises term) member env natural admitted
  have stopEq : stopInt = (stop.val : Int) := Option.some.inj (atStop.symm.trans stopBinding)
  change some (Int.ofNat env.1.length) = some extentInt at atExtent
  rw [extentBinding] at atExtent
  have extentEq : extentInt = (entry.extent.val : Int) := Option.some.inj atExtent.symm
  omega

def prefixIterationRoot (premises : List (Formula (SliceScope width scope)))
    (position stop : Term (SliceScope width scope) .integer) : Obligation :=
  accessRoot (premises ++ [.less position stop]) position

/-- The iteration root admits the guard at the actual cursor slot. Its
    conclusion is the checked executable index for the one store. -/
theorem FamilyProof.prefixIteration {roots : List Obligation} (proof : FamilyProof roots)
    {premises : List (Formula (SliceScope width scope))}
    {positionTerm stopTerm : Term (SliceScope width scope) .integer}
    (member : prefixIterationRoot premises positionTerm stopTerm ∈ roots)
    (state : State) (cursor stopSlot : Nat) (position stop : Word) (env : Env (SliceScope width scope))
    (natural : NaturalParameters env) (admitted : HypothesesHold env premises)
    (positionAt : state.locals cursor = some position) (stopAt : state.locals stopSlot = some stop)
    (taken : (prefixGuard cursor stopSlot).eval state = .ok true)
    (positionBinding : positionTerm.eval env = some (Int.ofNat position.val))
    (stopBinding : stopTerm.eval env = some (Int.ofNat stop.val))
    (extentBinding : env.1.length = state.extent.val) :
    state.checkedIndex position = .ok position.val := by
  have beforeStop : position.val < stop.val := by
    simpa [guardEval state cursor stopSlot position stop positionAt stopAt] using taken
  apply proof.checkedIndex member state position env natural ?_ positionBinding extentBinding
  intro premise supplied
  rcases List.mem_append.mp supplied with entry | guardFact
  · exact admitted premise entry
  · rw [List.mem_singleton.mp guardFact]
    exact ⟨_, _, positionBinding, stopBinding, Int.ofNat_lt.mpr beforeStop⟩

/-- Replay supplies the capacity premise for the modeled command. Slot and
    snapshot bindings identify the executable state. -/
theorem prefixUpdate_fromFamily {roots : List Obligation} (proof : FamilyProof roots)
    {premises : List (Formula (SliceScope width scope))}
    {term : Term (SliceScope width scope) .integer} (member : prefixCapacityRoot premises term ∈ roots)
    (cursor stopSlot : Nat) (expression : Expr) (entry : State) (stop value : Word)
    (env : Env (SliceScope width scope))
    (natural : NaturalParameters env) (admitted : HypothesesHold env premises)
    (stopBinding : term.eval env = some (Int.ofNat stop.val))
    (extentBinding : env.1.length = entry.extent.val)
    (stopDistinct : stopSlot ≠ cursor) (stopAt : entry.locals stopSlot = some stop)
    (binding : StableReplacement cursor entry expression value) :
    ∃ final, PrefixUpdateResult cursor stopSlot expression entry final stop value :=
  prefixUpdate_correct cursor stopSlot expression entry stop value stopDistinct stopAt binding
    (proof.prefixCapacity member entry stop env natural admitted stopBinding extentBinding)

end Truss.Compositional.Portable
