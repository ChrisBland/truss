import PrefixCoverage

namespace Truss.ReturnedStoragePrefix

open PrefixCoverage

-- The offset in a checked result selects this initialized storage descriptor.
-- Its content identity is the current version, separate from the slot number.
structure Descriptor where
  content : Nat
  base : Int
  extent : Nat

structure ResultFrame where
  tag : Nat
  ownerAt : Nat → Option Descriptor

def select (frame : ResultFrame) (tag slot : Nat) : Option Descriptor :=
  if frame.tag = tag then frame.ownerAt slot else none

def makeClaim (owner : Descriptor) (lane count : Nat) (comparison : Comparison) (threshold : Int) : Claim :=
  ⟨owner.content, lane, owner.base, owner.base + count, comparison, threshold⟩

structure Export where
  tag : Nat
  slot : Nat
  lane : Nat
  count : Nat
  comparison : Comparison
  threshold : Int

def exportClaim (frame : ResultFrame) (guarantee : Export) : Option Claim :=
  match select frame guarantee.tag guarantee.slot with
  | none => none
  | some owner =>
    if guarantee.count ≤ owner.extent then
      some (makeClaim owner guarantee.lane guarantee.count guarantee.comparison guarantee.threshold)
    else none

def checked (memory : Memory) (frame : ResultFrame) (guarantee : Export) : Prop :=
  ∀ owner, select frame guarantee.tag guarantee.slot = some owner →
    guarantee.count ≤ owner.extent ∧
      (makeClaim owner guarantee.lane guarantee.count guarantee.comparison guarantee.threshold).holds memory

theorem export_checked {memory : Memory} {frame : ResultFrame} {guarantee : Export}
    (verified : checked memory frame guarantee) {claim : Claim} (taken : exportClaim frame guarantee = some claim) :
    claim.holds memory := by
  unfold exportClaim at taken
  split at taken
  · cases taken
  · rename_i owner selected
    obtain ⟨bound, known⟩ := verified owner selected
    simp [bound] at taken
    cases taken
    exact known

theorem wrong_tag {frame : ResultFrame} {guarantee : Export} (other : frame.tag ≠ guarantee.tag) :
    exportClaim frame guarantee = none := by
  simp [exportClaim, select, other]

theorem unavailable_slot {frame : ResultFrame} {guarantee : Export}
    (absent : frame.ownerAt guarantee.slot = none) : exportClaim frame guarantee = none := by
  by_cases tag : frame.tag = guarantee.tag <;> simp [exportClaim, select, tag, absent]

theorem excessive_prefix {frame : ResultFrame} {guarantee : Export} {owner : Descriptor}
    (selected : select frame guarantee.tag guarantee.slot = some owner)
    (oversized : owner.extent < guarantee.count) : exportClaim frame guarantee = none := by
  simp [exportClaim, selected, Nat.not_le_of_lt oversized]

theorem use_selected_prefix {memory : Memory} {frame : ResultFrame} {guarantee : Export}
    (verified : checked memory frame guarantee) {owner : Descriptor}
    (selected : select frame guarantee.tag guarantee.slot = some owner)
    {witness : Nat} (inPrefix : witness < guarantee.count) :
    witness < owner.extent ∧
      guarantee.comparison.holds
        (memory owner.content guarantee.lane (owner.base + witness)) guarantee.threshold := by
  obtain ⟨within, universal⟩ := verified owner selected
  refine ⟨Nat.lt_of_lt_of_le inPrefix within, ?_⟩
  apply universal
  simp only [makeClaim, Claim.admits]
  omega

theorem changed_backing_cannot_supply_coverage {first second : Descriptor} {lane count : Nat}
    {comparison : Comparison} {threshold : Int} (changed : first.content ≠ second.content) :
    ¬ (makeClaim first lane count comparison threshold).compatible (makeClaim second lane count comparison threshold) := by
  intro same
  exact changed same.1

theorem changed_lane_cannot_supply_coverage {owner : Descriptor} {first second count : Nat}
    {comparison : Comparison} {threshold : Int} (changed : first ≠ second) :
    ¬ (makeClaim owner first count comparison threshold).compatible (makeClaim owner second count comparison threshold) := by
  intro same
  exact changed same.2.1

end Truss.ReturnedStoragePrefix
