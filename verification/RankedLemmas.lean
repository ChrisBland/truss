import Std

namespace Truss.RankedLemmas

/-- Actual arguments include the read-only views at the application point. -/
structure Specification (Arguments : Type) where
  requires : Arguments → Prop
  ensures : Arguments → Prop
  rank : Arguments → Int

/-- A proof body can use its conclusion at an application only after
    proving the instantiated requirements and both rank inequalities. -/
def RecursiveHypotheses {Arguments : Type} (spec : Specification Arguments)
    (entry : Arguments) : Prop :=
  ∀ next, spec.requires next →
    0 ≤ spec.rank next → spec.rank next < spec.rank entry → spec.ensures next

theorem sound {Arguments : Type} (spec : Specification Arguments)
    (nonnegative : ∀ entry, spec.requires entry → 0 ≤ spec.rank entry)
    (body : ∀ entry, spec.requires entry → RecursiveHypotheses spec entry →
      spec.ensures entry) :
    ∀ entry, spec.requires entry → spec.ensures entry := by
  have establish : ∀ n : Nat, ∀ entry,
      (spec.rank entry).toNat = n → spec.requires entry → spec.ensures entry := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n previous =>
      intro entry equal admitted
      apply body entry admitted
      intro next requiresNext nonnegativeNext decreases
      have nonnegativeEntry := nonnegative entry admitted
      have smaller : (spec.rank next).toNat < n := by omega
      exact previous (spec.rank next).toNat smaller next rfl requiresNext
  intro entry admitted
  exact establish (spec.rank entry).toNat entry rfl admitted

/-- Earlier declarations are available at their declared argument types and
    domains. The currently checked declaration has only the ranked recursive
    hypothesis. Declaration order and rank are independent measures. -/
theorem ordered_sound {Arguments : Nat → Type}
    (spec : (index : Nat) → Specification (Arguments index))
    (nonnegative : ∀ index entry, (spec index).requires entry → 0 ≤ (spec index).rank entry)
    (body : ∀ index,
      (∀ earlier < index, ∀ args, (spec earlier).requires args → (spec earlier).ensures args) →
      ∀ entry, (spec index).requires entry → RecursiveHypotheses (spec index) entry →
        (spec index).ensures entry) :
    ∀ index entry, (spec index).requires entry → (spec index).ensures entry := by
  intro index
  induction index using Nat.strongRecOn with
  | ind index previous =>
    exact sound (spec index) (nonnegative index) (body index previous)

/-- A pure typed body can use a result at a recursive application only with
    evidence for its domain and rank decrease. Arguments can include immutable
    snapshots, so changes to captured contents change the argument value. -/
structure Definition (Arguments Result : Type) where
  requires : Arguments → Prop
  rank : Arguments → Int
  nonnegative : ∀ args, requires args → 0 ≤ rank args
  body : ∀ entry, requires entry →
    (∀ next, requires next → 0 ≤ rank next → rank next < rank entry → Result) → Result

abbrev Definition.Admitted (definition : Definition Arguments Result) :=
  {args // definition.requires args}

def Definition.order (definition : Definition Arguments Result) :
    WellFoundedRelation definition.Admitted :=
  measure fun args => (definition.rank args.val).toNat

def Definition.step (definition : Definition Arguments Result)
    (entry : definition.Admitted)
    (recur : ∀ smaller : definition.Admitted, definition.order.rel smaller entry → Result) :
    Result :=
  definition.body entry.val entry.property fun next admitted nonnegative decreases =>
    recur ⟨next, admitted⟩ (by
      change (definition.rank next).toNat < (definition.rank entry.val).toNat
      have nonnegativeEntry := definition.nonnegative entry.val entry.property
      omega)

noncomputable def Definition.evaluate (definition : Definition Arguments Result)
    (entry : definition.Admitted) : Result :=
  definition.order.wf.fix definition.step entry

/-- An explicit unfolding equates an admitted call with one evaluation of its
    body. Recursive application results on the right remain opaque. -/
theorem Definition.unfold_call (definition : Definition Arguments Result)
    (entry : Arguments) (admitted : definition.requires entry) :
    definition.evaluate ⟨entry, admitted⟩ =
      definition.body entry admitted (fun next domain _ _ => definition.evaluate ⟨next, domain⟩) :=
  definition.order.wf.fix_eq definition.step ⟨entry, admitted⟩

theorem Definition.congruent_calls (definition : Definition Arguments Result)
    {first second : Arguments} (firstAdmitted : definition.requires first)
    (secondAdmitted : definition.requires second) (equal : first = second) :
    definition.evaluate ⟨first, firstAdmitted⟩ =
      definition.evaluate ⟨second, secondAdmitted⟩ := by
  subst second
  rfl

end Truss.RankedLemmas
