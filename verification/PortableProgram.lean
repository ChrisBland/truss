import CompositionalProgram
import PortableLogic

namespace Truss.Compositional.Portable

/-- The approved source context supplies every root. Each proof ends in the
    conclusion at its position in that exact family. -/
structure RootProof (root : Obligation) where
  earlier : List (Formula root.scope)
  replay : Replay root.hypotheses (root.conclusion :: earlier)

inductive FamilyProof : List Obligation → Type where
  | nil : FamilyProof []
  | cons : RootProof root → FamilyProof rest → FamilyProof (root :: rest)

theorem FamilyProof.sound {roots : List Obligation} (proof : FamilyProof roots) :
    ∀ root ∈ roots, ∀ env : Env root.scope,
      NaturalParameters env → HypothesesHold env root.hypotheses → root.conclusion.Holds env := by
  induction proof with
  | nil => simp
  | cons accepted _ other =>
    intro root member env natural premises
    rcases List.mem_cons.mp member with rfl | remaining
    · exact approved_result accepted.replay natural premises
    · exact other root remaining env natural premises

open Truss.TypedCore

abbrev SliceScope (width : Nat) (scope : List ProofType) := .sequence (.word width) :: scope

def accessRoot (premises : List (Formula (SliceScope width scope)))
    (index : Term (SliceScope width scope) .integer) : Obligation :=
  ⟨_, premises, .less index (.length (.var .here))⟩

/-- An access proof supplies the upper bound for the exact executable index.
    The correspondence premises bind the typed index and extent to the
    approved mathematical observations. -/
theorem FamilyProof.checkedIndex {roots : List Obligation} (proof : FamilyProof roots)
    {premises : List (Formula (SliceScope width scope))}
    {term : Term (SliceScope width scope) .integer} (member : accessRoot premises term ∈ roots)
    (state : State) (index : Word) (env : Env (SliceScope width scope))
    (natural : NaturalParameters env) (admitted : HypothesesHold env premises)
    (indexBinding : term.eval env = some (Int.ofNat index.val))
    (viewBinding : env.1.length = state.extent.val) :
    state.checkedIndex index = .ok index.val := by
  have proved := proof.sound (accessRoot premises term) member env natural admitted
  obtain ⟨i, extent, indexEval, extentEval, fits⟩ := proved
  have rightBound : extent = (state.extent.val : Int) := by
    change some (Int.ofNat env.1.length) = some extent at extentEval
    rw [viewBinding] at extentEval
    exact Option.some.inj extentEval.symm
  have leftBound : i = (index.val : Int) := Option.some.inj (indexEval.symm.trans indexBinding)
  have safe : index.val < state.extent.val := by omega
  simp [State.checkedIndex, safe]

def branchPremise (equal : Bool) (left right : Term scope type) : Formula scope :=
  if equal then .equals left right else .different left right

/-- The actual typed guard selects the assumption licensed for this branch.
    The assumption is appended only to the roots visited in that arm. -/
theorem FamilyProof.branchIndex {roots : List Obligation} (proof : FamilyProof roots)
    {premises : List (Formula (SliceScope width scope))}
    {term : Term (SliceScope width scope) .integer}
    {left right : Term (SliceScope width scope) type} (equal : Bool)
    (member : accessRoot (premises ++ [branchPremise equal left right]) term ∈ roots)
    (state : State) (index : Word) (env : Env (SliceScope width scope))
    (natural : NaturalParameters env) (admitted : HypothesesHold env premises)
    {a b : type.Value} (leftValue : left.eval env = some a) (rightValue : right.eval env = some b)
    (guard : if equal then a = b else a ≠ b)
    (indexBinding : term.eval env = some (Int.ofNat index.val))
    (viewBinding : env.1.length = state.extent.val) :
    state.checkedIndex index = .ok index.val := by
  apply proof.checkedIndex member state index env natural ?_ indexBinding viewBinding
  intro fact supplied
  rcases List.mem_append.mp supplied with own | branch
  · exact admitted fact own
  · have same := List.mem_singleton.mp branch
    subst fact
    cases equal
    · exact ⟨a, b, leftValue, rightValue, guard⟩
    · have sameValue : a = b := guard
      exact ⟨a, leftValue, sameValue.symm ▸ rightValue⟩

/-- The emitted bounds are premises of the executable trace. Each step uses
    the index and value of the corresponding typed operation. -/
inductive StoreTrace : State → List (Nat × Word) → State → Prop where
  | nil : StoreTrace state [] state
  | cons (fits : index < state.extent.val) :
      StoreTrace (state.write index value) rest final →
      StoreTrace state ((index, value) :: rest) final

def applyStores (observation : Snapshot Word) : List (Nat × Word) → Option (Snapshot Word)
  | [] => some observation
  | (index, value) :: rest =>
    (observation.update (Int.ofNat index) value).bind fun next => applyStores next rest

theorem StoreTrace.observations {entry final : State} {writes : List (Nat × Word)}
    (trace : StoreTrace entry writes final) :
    applyStores (observe entry) writes = some (observe final) := by
  induction trace with
  | nil => rfl
  | cons fits _ remaining =>
    rw [applyStores, observe_write fits]
    exact remaining

theorem StoreTrace.outside {entry final : State} {writes : List (Nat × Word)}
    (trace : StoreTrace entry writes final) (index : Nat)
    (untouched : ∀ write ∈ writes, index ≠ write.1) :
    final.cells index = entry.cells index := by
  induction trace with
  | nil => rfl
  | cons _ _ remaining =>
    rw [remaining (fun write member => untouched write (List.mem_cons_of_mem _ member))]
    exact State.read_disjoint _ _ _ _ (untouched _ List.mem_cons_self)

def replaceCommand (source destination replacement saved : Nat) : Command :=
  .seq (.assign saved (.load (.local source)))
    (.seq (.store (.local destination) (.local replacement)) (.ret (.local saved)))

/-- The typed load/store program returns the entry observation and changes
    exactly the designated cell. The two mathematical indices are bound to
    the executable locals and their bounds come from the reviewed family. -/
theorem replaceFromFamily {roots : List Obligation} (proof : FamilyProof roots)
    {premises : List (Formula (SliceScope 64 scope))}
    {readTerm writeTerm : Term (SliceScope 64 scope) .integer}
    (readRoot : accessRoot premises readTerm ∈ roots)
    (writeRoot : accessRoot premises writeTerm ∈ roots)
    (entry : State) (env : Env (SliceScope 64 scope))
    (source destination replacement saved : Nat) (first second value : Word)
    (sourceLocal : entry.locals source = some first)
    (destinationLocal : entry.locals destination = some second)
    (replacementLocal : entry.locals replacement = some value)
    (destinationFresh : destination ≠ saved) (replacementFresh : replacement ≠ saved)
    (readBinding : readTerm.eval env = some (Int.ofNat first.val))
    (writeBinding : writeTerm.eval env = some (Int.ofNat second.val))
    (extentBinding : env.1.length = entry.extent.val)
    (natural : NaturalParameters env) (admitted : HypothesesHold env premises) :
    let final := (entry.assign saved (entry.cells first.val)).write second.val value
    execute 3 (replaceCommand source destination replacement saved) entry =
      .returned (entry.cells first.val) final ∧
    (observe entry).update (Int.ofNat second.val) value = some (observe final) := by
  have readChecked := proof.checkedIndex readRoot entry first env natural admitted readBinding extentBinding
  have writeChecked := proof.checkedIndex writeRoot entry second env natural admitted writeBinding extentBinding
  have firstLoad : (Expr.load (.local source)).eval entry = .ok (entry.cells first.val) := by
    simp [Expr.eval, sourceLocal, readChecked, bind, Except.bind, pure, Except.pure]
  let intermediate := entry.assign saved (entry.cells first.val)
  have stored : intermediate.store (.local destination) (.local replacement) =
      .ok (intermediate.write second.val value) := by
    have checked : intermediate.checkedIndex second = .ok second.val := writeChecked
    have atDestination : (Expr.local destination).eval intermediate = .ok second := by
      simp [Expr.eval, intermediate, State.assign, destinationFresh, destinationLocal]
    have newValue : (Expr.local replacement).eval intermediate = .ok value := by
      simp [Expr.eval, intermediate, State.assign, replacementFresh, replacementLocal]
    simp [State.store, atDestination, checked, newValue, bind, Except.bind, pure, Except.pure]
  have returned : (Expr.local saved).eval (intermediate.write second.val value) =
      .ok (entry.cells first.val) := by
    simp [Expr.eval, intermediate, State.assign, State.write]
  constructor
  · simp [replaceCommand, execute, evalOutcome, firstLoad, ← show intermediate =
      entry.assign saved (entry.cells first.val) from rfl, stored, returned]
  · have safe : second.val < entry.extent.val := by
      unfold State.checkedIndex at writeChecked
      split at writeChecked
      · assumption
      · contradiction
    exact observe_write (state := intermediate) safe value

/-- For a whole-view call, the caller and callee share the same initial
    observations. Returning through the call frame preserves the callee's
    proved writes and restores the caller's extent and other locals. -/
theorem wholeViewTailCall (caller final : State) (callee : Command) (fuel target : Nat)
    (arguments : List Expr) (values : List Word) (result : Word) (allowed : Nat → Prop)
    (instantiated : evalArguments caller arguments = .ok values)
    (ran : execute fuel callee (caller.enter values) = .returned result final)
    (frame : Frame allowed (caller.enter values) final) :
    execute (fuel + 2) (.seq (.call target arguments callee) (.ret (.local target))) caller =
      .returned result (caller.resume final target result) ∧
    Frame allowed caller (caller.resume final target result) := by
  refine ⟨?_, frame.resume target result⟩
  change (match execute (fuel + 1) (.call target arguments callee) caller with
    | .next middle => execute (fuel + 1) (.ret (.local target)) middle
    | outcome => outcome) = _
  simp [execute, evalOutcome, instantiated, ran, Expr.eval]

/-- An exact update to the callee's entry view becomes an exact update at
    the translated index in the caller's entry observation. This statement
    describes contents at return under the declared exclusive view. -/
theorem rebaseSubviewUpdate {caller : State} (view : Subview caller)
    (arguments : List Word) (index : Nat) (value : Word) (inside : index < view.length.val) :
    (observe caller).update (Int.ofNat (view.first + index)) value =
      some (observe (view.restore ((view.enter arguments).write index value))) := by
  have bounded := Subview.translated_write_bounded view inside
  rw [observe_write bounded]
  apply congrArg some
  have restored : (view.restore ((view.enter arguments).write index value)).cells =
      (caller.write (view.first + index) value).cells := by
    funext absolute
    by_cases inView : view.first ≤ absolute ∧ absolute < view.first + view.length.val
    · have translated : absolute - view.first = index ↔ absolute = view.first + index := by omega
      have address : view.first + (absolute - view.first) = absolute := by omega
      simp [Subview.restore, Subview.enter, State.write, inView, translated, address]
    · have elsewhere : absolute ≠ view.first + index := by omega
      simp [Subview.restore, State.write, inView, elsewhere]
  change Snapshot.mk caller.extent.val (fun i => (caller.write (view.first + index) value).cells i.val) =
    Snapshot.mk caller.extent.val (fun i => (view.restore ((view.enter arguments).write index value)).cells i.val)
  rw [restored]

theorem shiftedViewTailCall {caller final : State} (view : Subview caller)
    (callee : Command) (fuel target : Nat) (start stop : Expr)
    (arguments : List Expr) (values : List Word) (result : Word) (allowed : Nat → Prop)
    (selected : evalSubview caller start stop = .ok view)
    (instantiated : evalArguments caller arguments = .ok values)
    (ran : execute fuel callee (view.enter values) = .returned result final)
    (bounded : ∀ index, allowed index → index < view.length.val)
    (frame : Frame allowed (view.enter values) final) :
    let resumed := (view.restore final).assign target result
    execute (fuel + 2) (.seq (.viewCall target start stop arguments callee) (.ret (.local target))) caller =
      .returned result resumed ∧
    Frame (fun index => ∃ relative, allowed relative ∧ relative < view.length.val ∧
      index = view.first + relative) caller resumed := by
  refine ⟨?_, Subview.restore_frame view values allowed bounded frame⟩
  change (match execute (fuel + 1) (.viewCall target start stop arguments callee) caller with
    | .next middle => execute (fuel + 1) (.ret (.local target)) middle
    | outcome => outcome) = _
  simp [execute, evalOutcome, selected, instantiated, ran, Expr.eval, State.assign]

end Truss.Compositional.Portable
