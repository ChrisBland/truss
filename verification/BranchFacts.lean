import Std

namespace Truss.BranchFacts

structure Flow where
  extent : Nat
  cell : Nat → Nat

def Flow.write (flow : Flow) (offset value : Nat) : Flow :=
  { flow with cell := fun cursor => if cursor = offset then value else flow.cell cursor }

def factCount (flow : Flow) := flow.cell 3
def factCapacity (flow : Flow) := flow.cell 18
def factBase (flow : Flow) := flow.cell 22
def factSlot (flow : Flow) := factBase flow + factCount flow

def admitted (flow : Flow) (predicate : Nat) : Prop :=
  38 ≤ flow.extent ∧ predicate ≠ 0 ∧ predicate ≤ 9223372036854775807 ∧
  38 ≤ factBase flow ∧ factBase flow < flow.extent ∧
  factCount flow < factCapacity flow ∧ factCount flow < flow.extent - factBase flow

instance (flow : Flow) (predicate : Nat) : Decidable (admitted flow predicate) := by
  unfold admitted
  infer_instance

def encoded (predicate : Nat) (truth : Bool) : Nat :=
  2 * predicate + if truth then 1 else 0

def append (flow : Flow) (predicate : Nat) (truth : Bool) : Bool × Flow :=
  if admitted flow predicate then
    (true, (flow.write (factSlot flow) (encoded predicate truth)).write 3 (factCount flow + 1))
  else (false, flow)

theorem legal_writes (flow : Flow) (predicate : Nat) (truth : Bool)
    (valid : admitted flow predicate) :
    3 < flow.extent ∧ 38 ≤ factSlot flow ∧ factSlot flow < flow.extent ∧
    encoded predicate truth < 2^64 ∧ factCount flow + 1 ≤ flow.extent := by
  rcases valid with ⟨extent, _, limit, header, _, _, room⟩
  cases truth <;> simp only [encoded, Bool.false_eq_true, ↓reduceIte, factSlot] <;> omega

theorem append_rejects (flow : Flow) (predicate : Nat) (truth : Bool)
    (invalid : ¬ admitted flow predicate) : append flow predicate truth = (false, flow) := by
  simp [append, invalid]

theorem append_exact (flow : Flow) (predicate : Nat) (truth : Bool)
    (valid : admitted flow predicate) :
    let next := (append flow predicate truth).2
    (append flow predicate truth).1 = true ∧
    next.extent = flow.extent ∧
    next.cell 3 = factCount flow + 1 ∧
    next.cell (factSlot flow) = encoded predicate truth ∧
    ∀ index, index ≠ 3 → index ≠ factSlot flow → next.cell index = flow.cell index := by
  have slot := (legal_writes flow predicate truth valid).2.1
  have separate : factSlot flow ≠ 3 := by omega
  simp [append, valid, Flow.write, separate]
  intro index counter fact
  simp [counter, fact]

def enter (flow : Flow) (cursor : Nat) : Bool × Flow :=
  if flow.extent = 0 then (false, flow) else (true, flow.write 0 cursor)

theorem append_then_enter (flow : Flow) (predicate cursor : Nat) (truth : Bool)
    (valid : admitted flow predicate) :
    let next := enter (append flow predicate truth).2 cursor
    next.1 = true ∧ next.2.cell 0 = cursor ∧
    next.2.cell 3 = factCount flow + 1 ∧
    next.2.cell (factSlot flow) = encoded predicate truth := by
  have frame := append_exact flow predicate truth valid
  have extent : (append flow predicate truth).2.extent ≠ 0 := by
    rw [frame.2.1]
    have bound := (legal_writes flow predicate truth valid).1
    omega
  have fact : factSlot flow ≠ 0 := by
    have bound := (legal_writes flow predicate truth valid).2.1
    omega
  simp [enter, Flow.write, extent, fact, frame.2.2.1, frame.2.2.2.1]

structure Plan where
  predicate : Nat
  cursor : Nat
  truth : Bool
  loopTest : Bool
  taken : Bool

def taken (predicate target : Nat) (jumpOnTrue loopTest : Bool) : Plan :=
  ⟨predicate, target, jumpOnTrue, loopTest, true⟩

def fallthrough (predicate following : Nat) (jumpOnTrue loopTest : Bool) : Plan :=
  ⟨predicate, following, !jumpOnTrue, loopTest, false⟩

theorem branch_hypotheses (predicate target following : Nat) (jumpOnTrue loopTest : Bool) :
    (taken predicate target jumpOnTrue loopTest).cursor = target ∧
    (fallthrough predicate following jumpOnTrue loopTest).cursor = following ∧
    (taken predicate target jumpOnTrue loopTest).predicate =
      (fallthrough predicate following jumpOnTrue loopTest).predicate ∧
    (taken predicate target jumpOnTrue loopTest).truth ≠
      (fallthrough predicate following jumpOnTrue loopTest).truth := by
  cases jumpOnTrue <;> simp [taken, fallthrough]

structure SignedPremise (Predicate : Type) where
  predicate : Predicate
  truth : Bool

def SignedPremise.holds {Predicate : Type} (denote : Predicate → Prop)
    (premise : SignedPremise Predicate) : Prop :=
  if premise.truth then denote premise.predicate else ¬ denote premise.predicate

theorem filter_premises {Predicate : Type} {goal : Prop} (denote : Predicate → Prop)
    (premises : List (SignedPremise Predicate)) (keep : Predicate → Bool)
    (proved : (∀ premise ∈ premises.filter (fun p => keep p.predicate), premise.holds denote) → goal)
    (context : ∀ premise ∈ premises, premise.holds denote) : goal := by
  apply proved
  intro premise retained
  exact context premise (List.mem_filter.mp retained).1

inductive Guard where
  | atom (value : Prop)
  | neg (guard : Guard)
  | conj (left right : Guard)
  | disj (left right : Guard)

def Guard.holds : Guard → Prop
  | .atom value => value
  | .neg guard => ¬ guard.holds
  | .conj left right => left.holds ∧ right.holds
  | .disj left right => left.holds ∨ right.holds

def Guard.signed (guard : Guard) (truth : Bool) : Prop :=
  if truth then guard.holds else ¬ guard.holds

-- Descend only into children fixed by the signed queue entry.
inductive ForcedAtom (atom : Prop) (sign : Bool) : Guard → Bool → Prop where
  | found : ForcedAtom atom sign (.atom atom) sign
  | neg {child : Guard} {truth : Bool} :
    ForcedAtom atom sign child (!truth) → ForcedAtom atom sign (.neg child) truth
  | conjLeft {left right : Guard} : ForcedAtom atom sign left true → ForcedAtom atom sign (.conj left right) true
  | conjRight {left right : Guard} : ForcedAtom atom sign right true → ForcedAtom atom sign (.conj left right) true
  | disjLeft {left right : Guard} : ForcedAtom atom sign left false → ForcedAtom atom sign (.disj left right) false
  | disjRight {left right : Guard} : ForcedAtom atom sign right false → ForcedAtom atom sign (.disj left right) false

theorem ForcedAtom.sound {atom : Prop} {sign : Bool} {guard : Guard} {truth : Bool}
    (selected : ForcedAtom atom sign guard truth) (assumed : guard.signed truth) :
    (Guard.atom atom).signed sign := by
  induction selected with
  | found => exact assumed
  | @neg child truth _ ih =>
    apply ih
    cases truth with
    | false => exact Classical.byContradiction assumed
    | true => exact assumed
  | conjLeft _ ih => exact ih assumed.1
  | conjRight _ ih => exact ih assumed.2
  | disjLeft _ ih => exact ih (fun left => assumed (.inl left))
  | disjRight _ ih => exact ih (fun right => assumed (.inr right))

theorem shifted_nonpositive_disequality (bound shift : Int)
    (known : bound ≤ 0) (shifted : shift ≤ 0) (different : bound + shift ≠ 0) :
    bound + shift < 0 := by omega

theorem shifted_nonnegative_disequality (bound shift : Int)
    (known : 0 ≤ bound) (shifted : 0 ≤ shift) (different : bound + shift ≠ 0) :
    0 < bound + shift := by omega

end Truss.BranchFacts
