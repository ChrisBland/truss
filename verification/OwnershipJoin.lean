import Std

namespace Truss.OwnershipJoin

def mark (available : Bool) : Nat := if available then 2 else 1

def reached (processed : Nat) (available : Bool) : Prop :=
  processed / mark available % 2 = 1

def delta (processed : Nat) (available : Bool) : Nat :=
  if processed > 3 then 3
  else if available then
    if processed < 2 then 2 else 0
  else
    if processed = 0 ∨ processed = 2 then 1 else 0

theorem invalid_delta {processed : Nat} {available : Bool} :
    delta processed available = 3 ↔ processed > 3 := by
  by_cases invalid : processed > 3
  · simp [delta, invalid]
  · have bits : processed = 0 ∨ processed = 1 ∨ processed = 2 ∨ processed = 3 := by omega
    rcases bits with rfl | rfl | rfl | rfl <;> cases available <;> decide

theorem repeated_arrival {processed : Nat} (valid : processed < 4) (available : Bool) :
    delta processed available = 0 ↔ reached processed available := by
  have bits : processed = 0 ∨ processed = 1 ∨ processed = 2 ∨ processed = 3 := by omega
  rcases bits with rfl | rfl | rfl | rfl <;> cases available <;> unfold reached <;> decide

theorem merged_bits {processed : Nat} (valid : processed < 4) (available : Bool) :
    processed + delta processed available < 4 ∧
    ∀ other, reached (processed + delta processed available) other ↔
      reached processed other ∨ other = available := by
  have bits : processed = 0 ∨ processed = 1 ∨ processed = 2 ∨ processed = 3 := by omega
  rcases bits with rfl | rfl | rfl | rfl <;> cases available <;>
    refine ⟨by decide, ?_⟩ <;> intro other <;> cases other <;> unfold reached <;> decide

-- The real visited word holds the processed set in its low two bits.
-- Adding the checked delta leaves its queued flags intact.
theorem packed_reached (flags : Nat) (available : Bool) :
    reached (flags % 4) available ↔ reached flags available := by
  cases available <;> simp [reached, mark] <;> omega

theorem packed_merge (flags : Nat) (available : Bool) :
    let processed := flags % 4
    let updated := flags + delta processed available
    updated / 4 = flags / 4 ∧
    (∀ other, reached (updated % 4) other ↔ reached processed other ∨ other = available) := by
  dsimp only
  obtain ⟨fits, union⟩ := merged_bits (by omega : flags % 4 < 4) available
  have low : (flags + delta (flags % 4) available) % 4 =
      flags % 4 + delta (flags % 4) available := by omega
  refine ⟨by omega, ?_⟩
  rw [low]
  exact union

theorem packed_repeat (flags : Nat) (available : Bool) (seen : reached (flags % 4) available) :
    flags + delta (flags % 4) available = flags := by
  rw [(repeated_arrival (by omega : flags % 4 < 4) available).mpr seen, Nat.add_zero]

theorem packed_fits {flags : Nat} (valid : flags < 16) (available : Bool) :
    flags + delta (flags % 4) available < 16 := by
  have low := (merged_bits (by omega : flags % 4 < 4) available).1
  omega

def permitsUse (processed : Nat) : Prop :=
  ∀ available, reached processed available → available = true

def permitsStrictReturn (processed : Nat) : Prop :=
  ∀ available, reached processed available → available = false

theorem conflicting_arrivals (processed : Nat) (valid : processed < 4) (available : Bool)
    (otherArrived : reached processed (!available)) :
    let merged := processed + delta processed available
    ¬ permitsUse merged ∧ ¬ permitsStrictReturn merged := by
  dsimp only
  have union := (merged_bits valid available).2
  have arrives : reached (processed + delta processed available) available :=
    (union available).mpr (Or.inr rfl)
  have other := (union (!available)).mpr (Or.inl otherArrived)
  cases available with
  | false =>
    constructor
    · intro safe
      cases safe false arrives
    · intro safe
      cases safe true other
  | true =>
    constructor
    · intro safe
      cases safe false other
    · intro safe
      cases safe true arrives

end Truss.OwnershipJoin
