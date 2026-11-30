import Std.Tactic

namespace Truss.LexRank

-- Reserve the zero digit for the end of a spelling. Bytes occupy the
-- other 256 digits, so a first difference dominates any later digits.
def spellingRank : Nat → List UInt8 → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | width + 1, byte :: rest =>
    (byte.toNat + 1) * 257 ^ width + spellingRank width rest

theorem spellingRank_lt (width : Nat) (bytes : List UInt8) :
    spellingRank width bytes < 257 ^ width := by
  induction width generalizing bytes with
  | zero => simp [spellingRank]
  | succ width ih =>
    cases bytes with
    | nil => exact Nat.pow_pos (by decide)
    | cons byte rest =>
      have digit := byte.toNat_lt
      calc
        spellingRank (width + 1) (byte :: rest)
            < (byte.toNat + 1) * 257 ^ width + 257 ^ width :=
          Nat.add_lt_add_left (ih rest) _
        _ = (byte.toNat + 2) * 257 ^ width := by
          simpa only [Nat.one_mul] using (Nat.add_mul (byte.toNat + 1) 1 (257 ^ width)).symm
        _ ≤ 257 * 257 ^ width := Nat.mul_le_mul_right _ (by omega)
        _ = 257 ^ (width + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem before_at_different_byte {width : Nat} {left right : UInt8}
    {xs ys : List UInt8} (different : left.toNat < right.toNat) :
    spellingRank (width + 1) (left :: xs) < spellingRank (width + 1) (right :: ys) := by
  calc
    spellingRank (width + 1) (left :: xs)
        < (left.toNat + 1) * 257 ^ width + 257 ^ width :=
      Nat.add_lt_add_left (spellingRank_lt width xs) _
    _ = (left.toNat + 2) * 257 ^ width := by
      simpa only [Nat.one_mul] using (Nat.add_mul (left.toNat + 1) 1 (257 ^ width)).symm
    _ ≤ (right.toNat + 1) * 257 ^ width := Nat.mul_le_mul_right _ (by omega)
    _ ≤ spellingRank (width + 1) (right :: ys) := Nat.le_add_right _ _

theorem before_at_end (width : Nat) (byte : UInt8) (rest : List UInt8) :
    spellingRank (width + 1) [] < spellingRank (width + 1) (byte :: rest) := by
  change 0 < (byte.toNat + 1) * 257 ^ width + spellingRank width rest
  have positive := Nat.mul_pos (Nat.succ_pos byte.toNat) (Nat.pow_pos (n := width) (show 0 < 257 by decide))
  exact Nat.lt_of_lt_of_le positive (Nat.le_add_right _ _)

theorem common_prefix (shared : List UInt8) {width : Nat} {left right : List UInt8}
    (before : spellingRank width left < spellingRank width right) :
    spellingRank (shared.length + width) (shared ++ left) <
      spellingRank (shared.length + width) (shared ++ right) := by
  induction shared with
  | nil => simpa using before
  | cons byte shared ih =>
    simp only [List.length_cons, List.cons_append, Nat.succ_add, spellingRank]
    exact Nat.add_lt_add_left ih _

def descriptorRank (width : Nat) (bytes : List UInt8) (index : Nat) : Nat :=
  spellingRank width bytes * (2 ^ 64) + index

theorem spelling_precedes_index {width leftIndex rightIndex : Nat} {left right : List UInt8}
    (before : spellingRank width left < spellingRank width right) (admitted : leftIndex < 2 ^ 64) :
    descriptorRank width left leftIndex < descriptorRank width right rightIndex := by
  calc
    descriptorRank width left leftIndex < spellingRank width left * (2 ^ 64) + (2 ^ 64) :=
      Nat.add_lt_add_left admitted _
    _ = (spellingRank width left + 1) * (2 ^ 64) := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ spellingRank width right * (2 ^ 64) := Nat.mul_le_mul_right _ before
    _ ≤ descriptorRank width right rightIndex := Nat.le_add_right _ _

theorem equal_spelling_uses_index {width first second : Nat} {bytes : List UInt8} :
    descriptorRank width bytes first < descriptorRank width bytes second ↔ first < second := by
  simp [descriptorRank]

end Truss.LexRank
