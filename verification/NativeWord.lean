import Init.Data.BitVec.Lemmas

namespace Truss.NativeWord

-- Both the divisor and its mask are representable when the mask keeps
-- fewer bits than the word. The dividend needs only its machine-width bound.
theorem unsigned_remainder_eq_low_mask {w n : Nat} (value : BitVec w)
    (width : n < w) :
    value % BitVec.ofNat w (2 ^ n) =
      value &&& BitVec.ofNat w (2 ^ n - 1) := by
  have divisor_fits : 2 ^ n < 2 ^ w := Nat.pow_lt_pow_right (by decide) width
  have mask_fits : 2 ^ n - 1 < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) divisor_fits
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt divisor_fits, Nat.mod_eq_of_lt mask_fits,
    Nat.and_two_pow_sub_one_eq_mod]

theorem projected_xor {w a b : Nat} (fitsA : a < 2 ^ w) (fitsB : b < 2 ^ w) :
    (BitVec.ofNat w a ^^^ BitVec.ofNat w b).toNat = a ^^^ b := by
  simp [Nat.mod_eq_of_lt fitsA, Nat.mod_eq_of_lt fitsB]

theorem projected_wrapping_multiply {w a b : Nat}
    (fitsA : a < 2 ^ w) (fitsB : b < 2 ^ w) :
    (BitVec.ofNat w a * BitVec.ofNat w b).toNat = a * b % 2 ^ w := by
  simp [Nat.mod_eq_of_lt fitsA, Nat.mod_eq_of_lt fitsB]

-- The checker queries affine upper bounds on the current unsigned operands.
-- Admission requires their mathematical endpoint product to fit in w bits.
theorem bounded_unsigned_multiply {w capA capB : Nat} (a b : BitVec w)
    (left : a.toNat ≤ capA) (right : b.toNat ≤ capB)
    (fits : capA * capB < 2 ^ w) :
    (a * b).toNat = a.toNat * b.toNat ∧ (a * b).toNat ≤ capA * capB := by
  have bound := Nat.mul_le_mul left right
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound fits)]
  exact ⟨rfl, bound⟩

-- Truss admits the unsigned remainder expression only when the divisor
-- is positive. These premises establish its mathematical value and bound.
theorem projected_remainder {w a b : Nat} (fitsA : a < 2 ^ w)
    (fitsB : b < 2 ^ w) (positive : 0 < b) :
    (BitVec.ofNat w a % BitVec.ofNat w b).toNat = a % b ∧
    (BitVec.ofNat w a % BitVec.ofNat w b).toNat < b := by
  simp [BitVec.toNat_umod, Nat.mod_eq_of_lt fitsA, Nat.mod_eq_of_lt fitsB,
    Nat.mod_lt _ positive]

end Truss.NativeWord
