import AffineReplay
import CompositionalLogic
import TypedCore

namespace Truss.Compositional

/-- A source-generated obligation supplies the context and goal. The proof
    producer supplies rule applications for both the goal and its definedness. -/
structure Obligation where
  scope : List ProofType
  hypotheses : List (Formula scope)
  conclusion : Formula scope

structure Obligation.Evidence (root : Obligation) where
  proof : Derivation root.hypotheses root.conclusion
  defined : Derivation root.hypotheses root.conclusion.definedness

def Obligation.Valid (root : Obligation) : Prop :=
  ∀ env, HypothesesHold env root.hypotheses →
    root.conclusion.Ready env ∧ root.conclusion.Holds env

theorem Obligation.Evidence.sound {root : Obligation} (accepted : root.Evidence) :
    root.Valid := by
  intro env available
  exact ⟨(root.conclusion.holds_definedness env).mp (accepted.defined.sound available),
    accepted.proof.sound available⟩

/-- Indexing by the original list ensures complete coverage and binds every
    derivation to the root and hypothesis context at its position. -/
inductive RootEvidence : List Obligation → Type where
  | nil : RootEvidence []
  | cons : root.Evidence → RootEvidence rest → RootEvidence (root :: rest)

theorem RootEvidence.sound {roots : List Obligation} (accepted : RootEvidence roots) :
    ∀ root ∈ roots, root.Valid := by
  induction accepted with
  | nil => simp
  | cons proof _ remaining =>
    intro root member
    rcases List.mem_cons.mp member with rfl | member
    · exact proof.sound
    · exact remaining root member

open Truss.TypedCore

/-- This composition starts with a coverage proof for the source-generated
    list. The theorem does not equate a compiler's traversal with that list. -/
theorem verified_finite_outcome (contract : Contract) (invariants : Invariants)
    (body : Command) (roots : List Obligation) (accepted : RootEvidence roots)
    (coverage : (∀ root ∈ roots, root.Valid) → contract.checked invariants body)
    (fuel : Nat) (entry : State) (admitted : contract.requires entry) :
    match execute fuel body entry with
    | .returned value final =>
      contract.ensures entry value final ∧ Frame (contract.allowsWrite entry) entry final
    | .outOfFuel => True
    | _ => False :=
  contract.finite_outcome invariants body (coverage accepted.sound) fuel entry admitted

def observe (state : State) : Snapshot Word :=
  ⟨state.extent.val, fun i => state.cells i.val⟩

theorem observe_read {state : State} {index : Nat} (fits : index < state.extent.val) :
    (observe state).read (Int.ofNat index) = some (state.cells index) := by
  simp [Snapshot.read, observe, fits]

theorem observe_write {state : State} {index : Nat} (fits : index < state.extent.val)
    (value : Word) :
    (observe state).update (Int.ofNat index) value = some (observe (state.write index value)) := by
  simp [observe, Snapshot.update, fits, State.write]

theorem observe_store {state : State} {index value : Expr} {atWord newWord : Word}
    (indexEval : index.eval state = .ok atWord) (fits : atWord.val < state.extent.val)
    (valueEval : value.eval state = .ok newWord) :
    ∃ final, state.store index value = .ok final ∧
      (observe state).update (Int.ofNat atWord.val) newWord = some (observe final) := by
  refine ⟨state.write atWord.val newWord, ?_, observe_write fits newWord⟩
  unfold State.store
  rw [indexEval]
  change (do
    let checked ← state.checkedIndex atWord
    let word ← value.eval state
    pure (state.write checked word)) = Except.ok (state.write atWord.val newWord)
  have checked : state.checkedIndex atWord = .ok atWord.val := by
    simp [State.checkedIndex, fits]
  rw [checked, valueEval]
  rfl

theorem Subview.observation {caller : State} (view : Subview caller) (arguments : List Word) :
    (observe caller).slice (view.first : Int)
      ((view.first + view.length.val : Nat) : Int) = some (observe (view.enter arguments)) := by
  have fits : (0 : Int) ≤ view.first ∧ (view.first : Int) ≤ (view.first + view.length.val : Nat) ∧
      ((view.first + view.length.val : Nat) : Int) ≤ caller.extent.val := by
    have within := view.fits
    omega
  have length : (((view.first + view.length.val : Nat) : Int) - (view.first : Int)).toNat =
      view.length.val := by omega
  simp only [observe, Snapshot.slice, dif_pos fits, Subview.enter]
  apply congrArg some
  apply Snapshot.extensional
  · exact length
  · intro i lower upper
    have upperView : i < (view.length.val : Int) := by
      rwa [length] at upper
    have insideSlice : 0 ≤ i ∧ i < (((view.first + view.length.val : Nat) : Int) -
      (view.first : Int)).toNat := ⟨lower, upper⟩
    have insideView : 0 ≤ i ∧ i < (view.length.val : Int) := ⟨lower, upperView⟩
    simp only [Snapshot.read, dif_pos insideSlice, dif_pos insideView,
      Int.toNat_natCast]

theorem Subview.restore_frame {caller callee : State} (view : Subview caller)
    (arguments : List Word) (allowed : Nat → Prop)
    (bounded : ∀ i, allowed i → i < view.length.val)
    (checkedFrame : Frame allowed (view.enter arguments) callee) :
    Frame (fun i => ∃ relative, allowed relative ∧ relative < view.length.val ∧ i = view.first + relative)
      caller (view.restore callee) := by
  obtain ⟨_, outsideCells, writes, writeTrace, allowedWrites⟩ := checkedFrame
  refine ⟨rfl, ?_, writes.map (fun write => ⟨view.first + write.index, write.value⟩), ?_, ?_⟩
  · intro index unchanged
    by_cases inView : view.first ≤ index ∧ index < view.first + view.length.val
    · have outside : ¬ allowed (index - view.first) := by
        intro permitted
        exact unchanged ⟨_, permitted, bounded _ permitted, by omega⟩
      have cell := outsideCells _ outside
      have offset : view.first + (index - view.first) = index := by omega
      simpa [Subview.restore, Subview.enter, inView, offset] using cell
    · simp [Subview.restore, inView]
  · simp [Subview.restore, writeTrace, Subview.enter]
  · intro write member
    obtain ⟨relative, belongs, rfl⟩ := List.mem_map.mp member
    have permitted := allowedWrites relative belongs
    exact ⟨relative.index, permitted, bounded _ permitted, rfl⟩

theorem Subview.translated_write_bounded {caller : State} (view : Subview caller)
    {relative : Nat} (fits : relative < view.length.val) :
    view.first + relative < caller.extent.val := by
  have within := view.fits
  omega

open Truss.AffineReplay in
/-- A leaf connects an affine certificate to a source proposition by checking
    the premise rows under the current valuation, and converts the checked
    goal row back into the claimed proposition. -/
theorem affine_leaf {root : Obligation} {premises : List Row} {goal : Row} {bytes : List Byte}
    (accepted : bootstrapAcceptsBytes premises goal bytes = true)
    (bind : Env root.scope → Valuation)
    (premiseRows : ∀ env, HypothesesHold env root.hypotheses →
      ∀ row ∈ premises, row.holds (bind env))
    (goalRow : ∀ env, goal.holds (bind env) → root.conclusion.Holds env)
    (defined : Derivation root.hypotheses root.conclusion.definedness) : root.Valid := by
  intro env available
  exact ⟨(root.conclusion.holds_definedness env).mp (defined.sound available),
    goalRow env (bootstrapAcceptsBytes_sound accepted (bind env) (premiseRows env available))⟩

end Truss.Compositional
