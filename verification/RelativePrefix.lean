import Std.Tactic

namespace Truss.RelativePrefix

-- Policy stores a relative threshold as the absolute view origin. Coverage
-- checks an observed backing position against its own position minus that origin.
def Covers (valueAt : Nat → Nat) (origin length : Nat) : Prop :=
  ∀ point, origin ≤ point → point < origin + length → valueAt point ≤ point - origin

theorem instantiate {valueAt : Nat → Nat} {origin length witness : Nat}
    (known : Covers valueAt origin length) (admitted : witness < length) :
    valueAt (origin + witness) ≤ witness := by
  have point := known (origin + witness) (by omega) (by omega)
  omega

theorem extend {valueAt : Nat → Nat} {origin length : Nat}
    (known : Covers valueAt origin length)
    (observed : valueAt (origin + length) ≤ length) :
    Covers valueAt origin (length + 1) := by
  intro point inside beforeEnd
  by_cases earlier : point < origin + length
  · exact known point inside earlier
  · have boundary : point = origin + length := by omega
    rw [boundary]
    omega

-- The two retained intervals use the original view origin, even
-- when the later interval starts after the written positions.
theorem retain_outside_write {before after : Nat → Nat} {origin extent writeStart writeEnd : Nat}
    (known : Covers before origin extent)
    (write : origin ≤ writeStart ∧ writeStart ≤ writeEnd ∧ writeEnd ≤ origin + extent)
    (frame : ∀ point, point < writeStart ∨ writeEnd ≤ point → after point = before point) :
    (∀ point, origin ≤ point → point < writeStart → after point ≤ point - origin) ∧
    (∀ point, writeEnd ≤ point → point < origin + extent → after point ≤ point - origin) := by
  constructor
  · intro point start beforeWrite
    rw [frame point (Or.inl beforeWrite)]
    exact known point start (by omega)
  · intro point afterWrite endView
    rw [frame point (Or.inr afterWrite)]
    exact known point (by omega) endView

theorem restore_write {before after : Nat → Nat} {origin extent writeStart writeEnd : Nat}
    (known : Covers before origin extent)
    (write : origin ≤ writeStart ∧ writeStart ≤ writeEnd ∧ writeEnd ≤ origin + extent)
    (frame : ∀ point, point < writeStart ∨ writeEnd ≤ point → after point = before point)
    (changed : ∀ point, writeStart ≤ point → point < writeEnd →
      after point ≤ point - origin) :
    Covers after origin extent := by
  have parts := retain_outside_write known write frame
  intro point start endView
  by_cases left : point < writeStart
  · exact parts.1 point start left
  · by_cases right : writeEnd ≤ point
    · exact parts.2 point right endView
    · exact changed point (by omega) (by omega)

theorem weaken_upper_bound {valueAt : Nat → Nat} {extent earlier later : Nat}
    (known : ∀ point, point < extent → valueAt point ≤ earlier)
    (grows : earlier ≤ later) :
    ∀ point, point < extent → valueAt point ≤ later :=
  fun point valid => Nat.le_trans (known point valid) grows

theorem changing_origin_is_not_weakening :
    Covers (fun point => point) 0 2 ∧ ¬ Covers (fun point => point) 1 1 := by
  refine ⟨fun _ _ _ => by simp, ?_⟩
  intro wronglyShared
  have impossible := instantiate wronglyShared (witness := 0) (by decide)
  omega

end Truss.RelativePrefix
