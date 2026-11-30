import Std

namespace Truss.ByteOrder

inductive Order where
  | big | little
  deriving DecidableEq

def littleWeights : Nat → List Nat
  | 0 => []
  | width + 1 => 1 :: (littleWeights width).map (256 * ·)

def weights (width : Nat) (order : Order) : List Nat :=
  match order with
  | .big => (littleWeights width).reverse
  | .little => littleWeights width

def digit (word place : Nat) : Nat :=
  word / place % 256

def encode (places : List Nat) (word : Nat) : List Nat :=
  places.map (digit word)

def store (places : List Nat) (word : Nat) (buffer : List Nat) : List Nat :=
  encode places word ++ buffer.drop places.length

def load (places buffer : List Nat) : Nat :=
  (places.zipWith (· * ·) buffer).sum

def signedBits (width : Nat) (value : Int) : Nat :=
  (if value < 0 then value + ((256 ^ width : Nat) : Int) else value).toNat

def signedLoad (places : List Nat) (signIndex width : Nat) (buffer : List Nat) : Int :=
  let raw := (load places buffer : Int)
  if buffer[signIndex]?.getD 0 < 128 then raw else raw - ((256 ^ width : Nat) : Int)

private theorem load_encoded (places : List Nat) (word : Nat) (tail : List Nat) :
    load places (encode places word ++ tail) =
      (places.map (fun place => place * digit word place)).sum := by
  induction places with
  | nil => rfl
  | cons place rest ih =>
    change place * digit word place + load rest (encode rest word ++ tail) =
      place * digit word place + (rest.map (fun place => place * digit word place)).sum
    rw [ih]

private theorem sum_scale (factor : Nat) (values : List Nat) :
    (values.map (factor * ·)).sum = factor * values.sum := by
  induction values with
  | nil => simp
  | cons value rest ih => simp [ih, Nat.mul_add]

private theorem weight_sum (width word : Nat) (domain : word < 256 ^ width) :
    ((littleWeights width).map (fun place => place * digit word place)).sum = word := by
  induction width generalizing word with
  | zero =>
    simp [littleWeights]
    omega
  | succ width ih =>
    have high : word / 256 < 256 ^ width :=
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa only [Nat.pow_succ] using domain)
    have weighted : ((littleWeights width).map (256 * ·)).map
        (fun place => place * digit word place) =
        ((littleWeights width).map (fun place => place * digit (word / 256) place)).map
          (256 * ·) := by
      simp [List.map_map, Function.comp_def, digit, Nat.div_div_eq_div_mul, Nat.mul_assoc]
    simp only [littleWeights, List.map_cons, List.sum_cons, weighted, sum_scale, ih _ high]
    simpa [digit] using Nat.mod_add_div word 256

theorem load_after_store (width : Nat) (order : Order) (word : Nat) (buffer : List Nat)
    (domain : word < 256 ^ width) :
    load (weights width order) (store (weights width order) word buffer) = word := by
  rw [store, load_encoded]
  cases order <;> simpa [weights, List.map_reverse, List.sum_reverse_nat] using weight_sum width word domain

theorem suffix_after_store (places : List Nat) (word : Nat) (buffer : List Nat) :
    (store places word buffer).drop places.length = buffer.drop places.length := by
  simp [store, encode]

inductive Width where
  | bits16 | bits32 | bits64
  deriving DecidableEq

def Width.bytes : Width → Nat
  | .bits16 => 2
  | .bits32 => 4
  | .bits64 => 8

def signIndex (width : Width) (order : Order) : Nat :=
  match order with
  | .big => 0
  | .little => width.bytes - 1

private theorem sign_digit (width : Width) (order : Order) (word : Nat) (buffer : List Nat) :
    (store (weights width.bytes order) word buffer)[signIndex width order]?.getD 0 =
      digit word (256 ^ (width.bytes - 1)) := by
  cases width <;> cases order <;> simp [store, encode, signIndex, weights, Width.bytes, littleWeights]

private theorem sign_digit_lt (word place : Nat) (positive : 0 < place) (fits : word < 256 * place) :
    digit word place < 128 ↔ word < 128 * place := by
  have high : word / place < 256 := (Nat.div_lt_iff_lt_mul positive).2 (by
    simpa [Nat.mul_comm] using fits)
  simp only [digit, Nat.mod_eq_of_lt high]
  exact Nat.div_lt_iff_lt_mul positive

theorem signed_load_after_store (width : Width) (order : Order) (value : Int) (buffer : List Nat)
    (lower : -((128 * 256 ^ (width.bytes - 1) : Nat) : Int) ≤ value)
    (upper : value < ((128 * 256 ^ (width.bytes - 1) : Nat) : Int)) :
    signedLoad (weights width.bytes order) (signIndex width order) width.bytes
      (store (weights width.bytes order) (signedBits width.bytes value) buffer) = value := by
  let place := 256 ^ (width.bytes - 1)
  have positive : 0 < place := Nat.pow_pos (by decide)
  have modulus : 256 ^ width.bytes = 256 * place := by cases width <;> decide
  have cast_modulus : ((256 ^ width.bytes : Nat) : Int) = 256 * (place : Int) := by
    rw [modulus, Int.natCast_mul]
    rfl
  have low_bound : -(128 * (place : Int)) ≤ value := by
    simpa only [Int.natCast_mul] using lower
  have high_bound : value < 128 * (place : Int) := by
    simpa only [Int.natCast_mul] using upper
  have encoded : (signedBits width.bytes value : Int) =
      if value < 0 then value + 256 * (place : Int) else value := by
    unfold signedBits
    rw [cast_modulus]
    split <;> exact Int.toNat_of_nonneg (by omega)
  have natural_domain : signedBits width.bytes value < 256 ^ width.bytes := by
    rw [← Int.ofNat_lt, cast_modulus, encoded]
    split <;> omega
  have signed_half : signedBits width.bytes value < 128 * place ↔ 0 ≤ value := by
    rw [← Int.ofNat_lt, encoded, Int.natCast_mul]
    split <;> omega
  have digit_half := (sign_digit_lt (signedBits width.bytes value) place positive
    (modulus ▸ natural_domain)).trans signed_half
  simp only [signedLoad, load_after_store _ _ _ _ natural_domain, sign_digit]
  by_cases negative : value < 0
  · rw [if_neg (fun small => (Int.not_le_of_gt negative) (digit_half.mp small)),
      encoded, if_pos negative, cast_modulus]
    omega
  · rw [if_pos (digit_half.mpr (Int.le_of_not_gt negative)), encoded, if_neg negative]

private theorem weights_length (width : Nat) (order : Order) : (weights width order).length = width := by
  have little_length : (littleWeights width).length = width := by
    induction width with
    | zero => rfl
    | succ width ih => simp [littleWeights, ih]
  cases order <;> simp [weights, little_length]

theorem published_frame (width : Width) (order : Order) (word : Nat) (buffer : List Nat)
    (admitted : width.bytes ≤ buffer.length) :
    (store (weights width.bytes order) word buffer).length = buffer.length ∧
    (store (weights width.bytes order) word buffer).drop width.bytes = buffer.drop width.bytes := by
  constructor
  · simp only [store, encode, List.length_append, List.length_map, List.length_drop, weights_length]
    omega
  · simpa only [weights_length] using suffix_after_store (weights width.bytes order) word buffer

def commaSeparated (values : List Nat) : String :=
  String.intercalate "," (values.map toString)

def row (width : Width) (order : Order) : String :=
  let name := match order with | .big => "big" | .little => "little"
  let places := commaSeparated (weights width.bytes order)
  s!"{width.bytes * 8} {name} store={places} load={places} sign={signIndex width order}:128:{256 ^ width.bytes}"

def profile : String :=
  String.intercalate "\n" ("truss-byte-order-v1" ::
    ([Width.bits16, .bits32, .bits64].flatMap (fun width => [row width .big, row width .little])))

end Truss.ByteOrder

def main : IO Unit := IO.println Truss.ByteOrder.profile
