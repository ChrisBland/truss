import AffineReplay

namespace Truss.ProofInteger

open AffineReplay

def unsignedLimit : Int := 2 * signedLimit

abbrev wordFits (value : Int) : Prop := 0 ≤ value ∧ value < wordBase

theorem unsigned_range {words : WordPair} (fits : words.wellFormed) :
    0 ≤ words.unsigned ∧ words.unsigned < unsignedLimit := by
  simp only [WordPair.wellFormed, WordPair.unsigned, unsignedLimit, wordBase, signedLimit] at *
  omega

theorem unsigned_zero_iff {words : WordPair} (fits : words.wellFormed) :
    words.unsigned = 0 ↔ words.low = 0 ∧ words.high = 0 := by
  simp only [WordPair.wellFormed, WordPair.unsigned, wordBase] at *
  omega

-- The lexicographic comparison in proof_magnitude_order compares magnitudes.
theorem unsigned_lt_iff {left right : WordPair} (leftFits : left.wellFormed)
    (rightFits : right.wellFormed) :
    left.unsigned < right.unsigned ↔
      left.high < right.high ∨ (left.high = right.high ∧ left.low < right.low) := by
  simp only [WordPair.wellFormed, WordPair.unsigned, wordBase] at *
  omega

theorem rawAdd_unsigned {left right : WordPair} (leftFits : left.wellFormed)
    (rightFits : right.wellFormed) (noWrap : left.unsigned + right.unsigned < unsignedLimit) :
    (left.rawAdd right).wellFormed ∧
      (left.rawAdd right).unsigned = left.unsigned + right.unsigned := by
  obtain ⟨fits, carry, equation⟩ := left.rawAdd_exact right leftFits rightFits
  have resultRange := unsigned_range fits
  have leftRange := unsigned_range leftFits
  have rightRange := unsigned_range rightFits
  refine ⟨fits, ?_⟩
  simp only [unsignedLimit, signedLimit] at *
  omega

theorem rawSubtract_unsigned {left right : WordPair} (leftFits : left.wellFormed)
    (rightFits : right.wellFormed) (ordered : right.unsigned ≤ left.unsigned) :
    (left.rawAdd right.rawNegate).wellFormed ∧
      (left.rawAdd right.rawNegate).unsigned = left.unsigned - right.unsigned := by
  obtain ⟨negatedFits, negatedCarry, negated⟩ := right.rawNegate_exact rightFits
  obtain ⟨fits, carry, equation⟩ := left.rawAdd_exact right.rawNegate leftFits negatedFits
  have resultRange := unsigned_range fits
  have leftRange := unsigned_range leftFits
  have rightRange := unsigned_range rightFits
  refine ⟨fits, ?_⟩
  simp only [unsignedLimit, signedLimit] at *
  omega

-- Shift the unsigned two-word value right by one bit.
def magnitudeHalf (value : WordPair) : WordPair :=
  ⟨value.low / 2 + value.high % 2 * (wordBase / 2), value.high / 2⟩

theorem magnitudeHalf_exact {value : WordPair} (fits : value.wellFormed) :
    (magnitudeHalf value).wellFormed ∧ (magnitudeHalf value).unsigned = value.unsigned / 2 := by
  simp only [WordPair.wellFormed, WordPair.unsigned, magnitudeHalf, wordBase] at *
  omega

-- Each field is one UnsignedWord. The record's validity flag is represented
-- by the Option type at operations that can fail.
structure Words where
  pair : WordPair
  fits : pair.wellFormed

def Words.toNat (words : Words) : Nat := words.pair.unsigned.toNat

def Words.toInt (words : Words) : Int := words.pair.signed

theorem Words.cast_toNat (words : Words) : (words.toNat : Int) = words.pair.unsigned :=
  Int.toNat_of_nonneg (unsigned_range words.fits).1

theorem Words.toNat_lt (words : Words) : words.toNat < unsignedLimit.toNat := by
  have upper := (unsigned_range words.fits).2
  have cast := words.cast_toNat
  simp only [unsignedLimit, signedLimit] at *
  omega

def Words.ofWord (word : Int) (fits : wordFits word) : Words :=
  ⟨⟨word, 0⟩, ⟨fits.1, fits.2, Int.le_refl 0, show 0 < wordBase by decide⟩⟩

def zeroWords : Words := .ofWord 0 (by decide)
def oneWords : Words := .ofWord 1 (by decide)

theorem Words.ofWord_toNat (word : Int) (fits : wordFits word) :
    (Words.ofWord word fits).toNat = word.toNat := by
  simp [Words.toNat, Words.ofWord, WordPair.unsigned]

@[simp] theorem zeroWords_toNat : zeroWords.toNat = 0 := by decide
@[simp] theorem oneWords_toNat : oneWords.toNat = 1 := by decide

def Words.rawAdd (left right : Words) : Words :=
  ⟨left.pair.rawAdd right.pair, (left.pair.rawAdd_exact right.pair left.fits right.fits).1⟩

def Words.rawNegate (words : Words) : Words :=
  ⟨words.pair.rawNegate, (words.pair.rawNegate_exact words.fits).1⟩

def Words.half (words : Words) : Words :=
  ⟨magnitudeHalf words.pair, (magnitudeHalf_exact words.fits).1⟩

theorem Words.rawAdd_toNat {left right : Words}
    (noWrap : left.toNat + right.toNat < unsignedLimit.toNat) :
    (left.rawAdd right).toNat = left.toNat + right.toNat := by
  have exactSum := (rawAdd_unsigned left.fits right.fits
    (by
      rw [← left.cast_toNat, ← right.cast_toNat]
      simp only [unsignedLimit, signedLimit] at *
      omega)).2
  have result := (left.rawAdd right).cast_toNat
  change ((left.rawAdd right).toNat : Int) = (left.pair.rawAdd right.pair).unsigned at result
  rw [exactSum, ← left.cast_toNat, ← right.cast_toNat] at result
  omega

theorem Words.rawSubtract_toNat {left right : Words} (ordered : right.toNat ≤ left.toNat) :
    (left.rawAdd right.rawNegate).toNat = left.toNat - right.toNat := by
  have difference := (rawSubtract_unsigned left.fits right.fits
    (by rw [← left.cast_toNat, ← right.cast_toNat]; omega)).2
  have result := (left.rawAdd right.rawNegate).cast_toNat
  change ((left.rawAdd right.rawNegate).toNat : Int) =
    (left.pair.rawAdd right.pair.rawNegate).unsigned at result
  rw [difference, ← left.cast_toNat, ← right.cast_toNat] at result
  omega

theorem Words.half_toNat (words : Words) : words.half.toNat = words.toNat / 2 := by
  have result := words.half.cast_toNat
  change (words.half.toNat : Int) = (magnitudeHalf words.pair).unsigned at result
  rw [(magnitudeHalf_exact words.fits).2, ← words.cast_toNat] at result
  omega

section Division

-- Source loops on unsigned two-word values interpreted as natural numbers.
-- Positive shifted divisors are invariant, so the extra positivity condition
-- in alignDivisor serves only to make its recursion total for all inputs.
def alignDivisor (half shifted weight : Nat) : Nat × Nat :=
  if 0 < shifted ∧ shifted ≤ half then
    alignDivisor half (2 * shifted) (2 * weight)
  else
    (shifted, weight)
termination_by half + 1 - shifted
decreasing_by omega

theorem alignDivisor_invariant (value divisor shifted weight limit : Nat)
    (valueFits : value < limit) (divisorPositive : 0 < divisor) (shiftedFits : shifted < limit)
    (weighted : shifted = divisor * weight) (power : ∃ bit : Nat, weight = 2 ^ bit) :
    let aligned := alignDivisor (value / 2) shifted weight
    aligned.1 = divisor * aligned.2 ∧ (∃ bit : Nat, aligned.2 = 2 ^ bit) ∧
      aligned.1 < limit ∧ value < 2 * aligned.1 := by
  have shiftedPositive : 0 < shifted := by
    obtain ⟨bit, rfl⟩ := power
    rw [weighted]
    exact Nat.mul_pos divisorPositive (Nat.pow_pos (by decide))
  rw [alignDivisor]
  by_cases fits : shifted ≤ value / 2
  · rw [if_pos ⟨shiftedPositive, fits⟩]
    have nextWeighted : 2 * shifted = divisor * (2 * weight) := by
      rw [weighted]
      grind
    have nextPower : ∃ bit : Nat, 2 * weight = 2 ^ bit := by
      obtain ⟨bit, rfl⟩ := power
      exact ⟨bit + 1, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    exact alignDivisor_invariant value divisor (2 * shifted) (2 * weight) limit
      valueFits divisorPositive (by omega) nextWeighted nextPower
  · rw [if_neg (by omega : ¬(0 < shifted ∧ shifted ≤ value / 2))]
    exact ⟨weighted, power, shiftedFits, by omega⟩
termination_by value / 2 + 1 - shifted
decreasing_by omega

-- Both doublings in the alignment loop stay within the input's width.
theorem alignment_step_fits {value divisor shifted weight limit : Nat}
    (valueFits : value < limit) (divisorPositive : 0 < divisor)
    (weighted : shifted = divisor * weight) (guard : shifted ≤ value / 2) :
    2 * shifted < limit ∧ 2 * weight < limit := by
  have weightBound : weight ≤ shifted := by
    rw [weighted]
    simpa using Nat.mul_le_mul_right weight divisorPositive
  omega

-- Pairs here are (quotient, remainder), matching the output record.
def takeDivisionBit (shifted weight remainder quotient : Nat) : Nat × Nat :=
  if shifted ≤ remainder then (quotient + weight, remainder - shifted)
  else (quotient, remainder)

def reduceDividend (shifted weight remainder quotient : Nat) : Nat × Nat :=
  if 0 < weight then
    let next := takeDivisionBit shifted weight remainder quotient
    reduceDividend (shifted / 2) (weight / 2) next.2 next.1
  else
    (quotient, remainder)
termination_by weight
decreasing_by omega

theorem takeDivisionBit_invariant {value divisor shifted weight remainder quotient : Nat}
    (weighted : shifted = divisor * weight) (upper : remainder < 2 * shifted)
    (equation : value = remainder + divisor * quotient) :
    let next := takeDivisionBit shifted weight remainder quotient
    value = next.2 + divisor * next.1 ∧ next.2 < shifted := by
  unfold takeDivisionBit
  split
  · simp only [Nat.mul_add]
    omega
  · exact ⟨equation, by omega⟩

-- Guarded subtraction stays nonnegative. The new quotient fits because the
-- invariant makes divisor * quotient no greater than the original dividend.
theorem reduction_step_fits {value divisor shifted weight remainder quotient limit : Nat}
    (valueFits : value < limit) (divisorPositive : 0 < divisor)
    (weighted : shifted = divisor * weight) (upper : remainder < 2 * shifted)
    (equation : value = remainder + divisor * quotient) :
    let next := takeDivisionBit shifted weight remainder quotient
    next.1 < limit ∧ next.2 < limit := by
  obtain ⟨nextEquation, _⟩ := takeDivisionBit_invariant weighted upper equation
  have quotientBound : (takeDivisionBit shifted weight remainder quotient).1 ≤
      divisor * (takeDivisionBit shifted weight remainder quotient).1 := by
    simpa using Nat.mul_le_mul_right (takeDivisionBit shifted weight remainder quotient).1 divisorPositive
  omega

theorem reduceDividend_invariant (value divisor bit shifted weight remainder quotient : Nat)
    (weighted : shifted = divisor * weight) (power : weight = 2 ^ bit)
    (upper : remainder < 2 * shifted) (equation : value = remainder + divisor * quotient) :
    let result := reduceDividend shifted weight remainder quotient
    value = result.2 + divisor * result.1 ∧ result.2 < divisor := by
  have positive : 0 < weight := power ▸ Nat.pow_pos (by decide)
  obtain ⟨nextEquation, nextUpper⟩ := takeDivisionBit_invariant weighted upper equation
  dsimp
  rw [reduceDividend, if_pos positive]
  cases bit with
  | zero =>
    have one : weight = 1 := by simpa using power
    have done : weight / 2 = 0 := by omega
    rw [done, reduceDividend]
    simp only [Nat.lt_irrefl, if_false]
    have same : shifted = divisor := by simpa [one] using weighted
    exact ⟨nextEquation, same ▸ nextUpper⟩
  | succ bit =>
    have twice : weight = 2 ^ bit * 2 := by simpa [Nat.pow_succ] using power
    have halfWeight : weight / 2 = 2 ^ bit := by omega
    have twiceShift : shifted = (divisor * 2 ^ bit) * 2 := by
      rw [weighted, twice, Nat.mul_assoc]
    have halfShift : shifted / 2 = divisor * (weight / 2) := by rw [halfWeight]; omega
    have halfUpper : (takeDivisionBit shifted weight remainder quotient).2 < 2 * (shifted / 2) := by
      omega
    exact reduceDividend_invariant value divisor bit (shifted / 2) (weight / 2)
      (takeDivisionBit shifted weight remainder quotient).2
      (takeDivisionBit shifted weight remainder quotient).1
      halfShift halfWeight halfUpper nextEquation
termination_by bit

def divideWide (value divisor : Nat) : Nat × Nat :=
  let aligned := alignDivisor (value / 2) divisor 1
  reduceDividend aligned.1 aligned.2 value 0

theorem divideWide_exact {value divisor limit : Nat}
    (valueFits : value < limit) (divisorFits : divisor < limit) (divisorPositive : 0 < divisor) :
    divideWide value divisor = (value / divisor, value % divisor) := by
  obtain ⟨weighted, ⟨bit, power⟩, _, upper⟩ := alignDivisor_invariant value divisor divisor 1 limit
    valueFits divisorPositive divisorFits (by simp) ⟨0, by simp⟩
  obtain ⟨equation, remainderBound⟩ := reduceDividend_invariant value divisor bit
    (alignDivisor (value / 2) divisor 1).1 (alignDivisor (value / 2) divisor 1).2 value 0
    weighted power upper (by simp)
  change value = (divideWide value divisor).2 + divisor * (divideWide value divisor).1 at equation
  change (divideWide value divisor).2 < divisor at remainderBound
  have quotient : value / divisor = (divideWide value divisor).1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]
      omega
    · rw [Nat.add_mul, Nat.mul_comm (divideWide value divisor).1 divisor]
      omega
  have decomposition := Nat.mod_add_div value divisor
  rw [quotient] at decomposition
  apply Prod.ext
  · exact quotient.symm
  · omega

-- The while loops on actual limb operations. The comparisons are written
-- on decoded unsigned values using unsigned_lt_iff and unsigned_zero_iff.
def alignWords (value shifted weight : Words) : Words × Words :=
  if 0 < shifted.toNat ∧ shifted.toNat ≤ value.half.toNat then
    alignWords value (shifted.rawAdd shifted) (weight.rawAdd weight)
  else
    (shifted, weight)
termination_by value.half.toNat + 1 - shifted.toNat
decreasing_by
  rename_i guard
  have valueFits := value.toNat_lt
  have half := value.half_toNat
  have double := Words.rawAdd_toNat (left := shifted) (right := shifted) (by omega)
  omega

theorem alignWords_refines (value shifted weight : Words) (divisor : Nat)
    (divisorPositive : 0 < divisor)
    (weighted : shifted.toNat = divisor * weight.toNat)
    (power : ∃ bit : Nat, weight.toNat = 2 ^ bit) :
    let result := alignWords value shifted weight
    (result.1.toNat, result.2.toNat) = alignDivisor (value.toNat / 2) shifted.toNat weight.toNat := by
  have shiftedPositive : 0 < shifted.toNat := by
    obtain ⟨bit, bitValue⟩ := power
    rw [weighted, bitValue]
    exact Nat.mul_pos divisorPositive (Nat.pow_pos (by decide))
  have half := value.half_toNat
  rw [alignWords, alignDivisor]
  by_cases guard : shifted.toNat ≤ value.toNat / 2
  · rw [if_pos ⟨shiftedPositive, by omega⟩, if_pos ⟨shiftedPositive, guard⟩]
    obtain ⟨shiftFits, weightFits⟩ := alignment_step_fits value.toNat_lt divisorPositive weighted guard
    have doubleShift := Words.rawAdd_toNat (left := shifted) (right := shifted) (by omega : _)
    have doubleWeight := Words.rawAdd_toNat (left := weight) (right := weight) (by omega : _)
    have nextWeighted : (shifted.rawAdd shifted).toNat = divisor * (weight.rawAdd weight).toNat := by
      rw [doubleShift, doubleWeight, weighted, Nat.mul_add]
    have nextPower : ∃ bit : Nat, (weight.rawAdd weight).toNat = 2 ^ bit := by
      obtain ⟨bit, bitValue⟩ := power
      refine ⟨bit + 1, ?_⟩
      rw [doubleWeight, bitValue, Nat.pow_succ]
      omega
    rw [show 2 * shifted.toNat = (shifted.rawAdd shifted).toNat by omega,
      show 2 * weight.toNat = (weight.rawAdd weight).toNat by omega]
    exact alignWords_refines value (shifted.rawAdd shifted) (weight.rawAdd weight) divisor
      divisorPositive nextWeighted nextPower
  · rw [if_neg (by omega : ¬(0 < shifted.toNat ∧ shifted.toNat ≤ value.half.toNat)),
      if_neg (by omega : ¬(0 < shifted.toNat ∧ shifted.toNat ≤ value.toNat / 2))]
termination_by value.half.toNat + 1 - shifted.toNat
decreasing_by omega

def takeWordDivisionBit (shifted weight remainder quotient : Words) : Words × Words :=
  if shifted.toNat ≤ remainder.toNat then
    (quotient.rawAdd weight, remainder.rawAdd shifted.rawNegate)
  else
    (quotient, remainder)

theorem takeWordDivisionBit_refines (value divisor : Nat) (shifted weight remainder quotient : Words)
    (valueFits : value < unsignedLimit.toNat) (divisorPositive : 0 < divisor)
    (weighted : shifted.toNat = divisor * weight.toNat) (upper : remainder.toNat < 2 * shifted.toNat)
    (equation : value = remainder.toNat + divisor * quotient.toNat) :
    let next := takeWordDivisionBit shifted weight remainder quotient
    (next.1.toNat, next.2.toNat) =
      takeDivisionBit shifted.toNat weight.toNat remainder.toNat quotient.toNat := by
  obtain ⟨fits, _⟩ := reduction_step_fits valueFits divisorPositive weighted upper equation
  simp only [takeWordDivisionBit, takeDivisionBit] at *
  split
  next guard =>
    rw [if_pos guard] at fits
    exact Prod.ext (Words.rawAdd_toNat fits) (Words.rawSubtract_toNat guard)
  next => rfl

def reduceWords (shifted weight remainder quotient : Words) : Words × Words :=
  if 0 < weight.toNat then
    let next := takeWordDivisionBit shifted weight remainder quotient
    reduceWords shifted.half weight.half next.2 next.1
  else
    (quotient, remainder)
termination_by weight.toNat
decreasing_by
  have half := weight.half_toNat
  omega

theorem reduceWords_refines (value divisor bit : Nat) (shifted weight remainder quotient : Words)
    (valueFits : value < unsignedLimit.toNat) (divisorPositive : 0 < divisor)
    (weighted : shifted.toNat = divisor * weight.toNat) (power : weight.toNat = 2 ^ bit)
    (upper : remainder.toNat < 2 * shifted.toNat)
    (equation : value = remainder.toNat + divisor * quotient.toNat) :
    let result := reduceWords shifted weight remainder quotient
    (result.1.toNat, result.2.toNat) =
      reduceDividend shifted.toNat weight.toNat remainder.toNat quotient.toNat := by
  have positive : 0 < weight.toNat := power ▸ Nat.pow_pos (by decide)
  let next := takeWordDivisionBit shifted weight remainder quotient
  have bridge := takeWordDivisionBit_refines value divisor shifted weight remainder quotient
    valueFits divisorPositive weighted upper equation
  change (next.1.toNat, next.2.toNat) = _ at bridge
  have nextQuotient := congrArg Prod.fst bridge
  have nextRemainder := congrArg Prod.snd bridge
  obtain ⟨nextEquation, nextUpper⟩ := takeDivisionBit_invariant weighted upper equation
  rw [← nextQuotient, ← nextRemainder] at nextEquation
  rw [← nextRemainder] at nextUpper
  rw [reduceWords, reduceDividend, if_pos positive, if_pos positive]
  change ( (reduceWords shifted.half weight.half next.2 next.1).1.toNat,
    (reduceWords shifted.half weight.half next.2 next.1).2.toNat ) =
    reduceDividend (shifted.toNat / 2) (weight.toNat / 2)
      (takeDivisionBit shifted.toNat weight.toNat remainder.toNat quotient.toNat).2
      (takeDivisionBit shifted.toNat weight.toNat remainder.toNat quotient.toNat).1
  rw [← nextQuotient, ← nextRemainder, ← shifted.half_toNat, ← weight.half_toNat]
  have weightHalf := weight.half_toNat
  have shiftHalf := shifted.half_toNat
  cases bit with
  | zero =>
    have one : weight.toNat = 1 := by simpa using power
    have done : ¬ 0 < weight.half.toNat := by omega
    rw [reduceWords, reduceDividend, if_neg done, if_neg done]
  | succ bit =>
    have twice : weight.toNat = 2 ^ bit * 2 := by simpa [Nat.pow_succ] using power
    have halfPower : weight.half.toNat = 2 ^ bit := by omega
    have twiceShift : shifted.toNat = (divisor * 2 ^ bit) * 2 := by
      rw [weighted, twice, Nat.mul_assoc]
    have halfShift : shifted.half.toNat = divisor * weight.half.toNat := by rw [halfPower]; omega
    have halfUpper : next.2.toNat < 2 * shifted.half.toNat := by omega
    exact reduceWords_refines value divisor bit shifted.half weight.half next.2 next.1
      valueFits divisorPositive halfShift halfPower halfUpper nextEquation
termination_by bit

def divideWideWords (value divisor : Words) : Words × Words :=
  let aligned := alignWords value divisor oneWords
  reduceWords aligned.1 aligned.2 value zeroWords

theorem divideWideWords_refines (value divisor : Words) (positive : 0 < divisor.toNat) :
    let result := divideWideWords value divisor
    (result.1.toNat, result.2.toNat) = (value.toNat / divisor.toNat, value.toNat % divisor.toNat) := by
  let aligned := alignWords value divisor oneWords
  have route := alignWords_refines value divisor oneWords divisor.toNat positive
    (by simp) ⟨0, by simp⟩
  change (aligned.1.toNat, aligned.2.toNat) = _ at route
  rw [oneWords_toNat] at route
  have left : aligned.1.toNat = (alignDivisor (value.toNat / 2) divisor.toNat 1).1 :=
    congrArg Prod.fst route
  have right : aligned.2.toNat = (alignDivisor (value.toNat / 2) divisor.toNat 1).2 :=
    congrArg Prod.snd route
  obtain ⟨weighted, ⟨bit, power⟩, _, upper⟩ := alignDivisor_invariant
    value.toNat divisor.toNat divisor.toNat 1 unsignedLimit.toNat
    value.toNat_lt positive divisor.toNat_lt (by simp) ⟨0, by simp⟩
  rw [← left, ← right] at weighted
  rw [← right] at power
  rw [← left] at upper
  have result := reduceWords_refines value.toNat divisor.toNat bit aligned.1 aligned.2 value
    zeroWords value.toNat_lt positive weighted power upper (by simp)
  dsimp only at result
  rw [left, right, zeroWords_toNat] at result
  exact result.trans (divideWide_exact value.toNat_lt divisor.toNat_lt positive)

private theorem lowWord_toNat (words : Words) (highZero : words.pair.high = 0) :
    words.toNat = words.pair.low.toNat := by
  simp [Words.toNat, WordPair.unsigned, highZero]

private theorem lowWord_fits (words : Words) :
    words.pair.low.toNat < wordBase.toNat := by
  have lowFits := words.fits.2.1
  simp only [wordBase] at *
  omega

private def naturalWord (value : Nat) (fits : value < wordBase.toNat) : Words :=
  .ofWord (value : Int) (by
    change 0 ≤ (value : Int) ∧ (value : Int) < wordBase
    simp only [wordBase] at fits ⊢
    omega)

@[simp] private theorem naturalWord_toNat {value : Nat} {fits : value < wordBase.toNat} :
    (naturalWord value fits).toNat = value := by
  simp [naturalWord, Words.ofWord_toNat]

-- The two fast paths use exactly the quotient and remainder of one word
-- when both high words vanish, or copy the dividend when the divisor is one.
def divideNonzero (value divisor : Words) (_positive : 0 < divisor.toNat) : Words × Words :=
  if divisor.pair.high = 0 ∧ divisor.pair.low = 1 then
    (value, zeroWords)
  else if value.pair.high = 0 ∧ divisor.pair.high = 0 then
    let lowValue := value.pair.low.toNat
    let lowDivisor := divisor.pair.low.toNat
    let fits := lowWord_fits value
    (naturalWord (lowValue / lowDivisor) (Nat.lt_of_le_of_lt (Nat.div_le_self ..) fits),
      naturalWord (lowValue % lowDivisor) (Nat.lt_of_le_of_lt (Nat.mod_le ..) fits))
  else
    divideWideWords value divisor

theorem divideNonzero_exact (value divisor : Words) (positive : 0 < divisor.toNat) :
    let result := divideNonzero value divisor positive
    (result.1.toNat, result.2.toNat) = (value.toNat / divisor.toNat, value.toNat % divisor.toNat) := by
  unfold divideNonzero
  split
  next guard =>
    have one : divisor.toNat = 1 := by simp [Words.toNat, WordPair.unsigned, guard.1, guard.2]
    simp [one, Nat.mod_one]
  next =>
    split
    next oneWord =>
      rw [lowWord_toNat value oneWord.1, lowWord_toNat divisor oneWord.2]
      simp
    · exact divideWideWords_refines value divisor positive

def magnitudeDivide (value divisor : Words) : Option (Words × Words) :=
  if positive : 0 < divisor.toNat then some (divideNonzero value divisor positive) else none

theorem magnitudeDivide_spec (value divisor : Words) :
    ((magnitudeDivide value divisor).map (fun result => (result.1.toNat, result.2.toNat))) =
      if divisor.toNat = 0 then none else some (value.toNat / divisor.toNat, value.toNat % divisor.toNat) := by
  unfold magnitudeDivide
  split
  next positive =>
    rw [if_neg (by omega : divisor.toNat ≠ 0)]
    exact congrArg some (divideNonzero_exact value divisor positive)
  next positive => rw [if_pos (by omega : divisor.toNat = 0)]; rfl

theorem divideNonzero_remainder_lt (value divisor : Words) (positive : 0 < divisor.toNat) :
    (divideNonzero value divisor positive).2.toNat < divisor.toNat := by
  have remainder : (divideNonzero value divisor positive).2.toNat = value.toNat % divisor.toNat :=
    congrArg Prod.snd (divideNonzero_exact value divisor positive)
  rw [remainder]
  exact Nat.mod_lt _ positive

def magnitudeGcd (left right : Words) : Words :=
  if positive : 0 < right.toNat then
    magnitudeGcd right (divideNonzero left right positive).2
  else left
termination_by right.toNat
decreasing_by exact divideNonzero_remainder_lt _ _ (by assumption)

theorem magnitudeGcd_exact (left right : Words) :
    (magnitudeGcd left right).toNat = Nat.gcd left.toNat right.toNat := by
  rw [magnitudeGcd]
  split
  next positive =>
    rw [magnitudeGcd_exact]
    have remainder : (divideNonzero left right positive).2.toNat = left.toNat % right.toNat :=
      congrArg Prod.snd (divideNonzero_exact left right positive)
    rw [remainder]
    calc
      Nat.gcd right.toNat (left.toNat % right.toNat) =
        Nat.gcd (left.toNat % right.toNat) right.toNat := Nat.gcd_comm _ _
      _ = Nat.gcd right.toNat left.toNat := (Nat.gcd_rec _ _).symm
      _ = Nat.gcd left.toNat right.toNat := Nat.gcd_comm _ _
  next notPositive =>
    have zero : right.toNat = 0 := by omega
    simp [zero]
termination_by right.toNat
decreasing_by exact divideNonzero_remainder_lt _ _ (by assumption)

end Division

section Multiplication

def halfWord : Int := 2 ^ (32 : Nat)

private theorem halfWord_parts (value : Int) (fits : wordFits value) :
    (0 ≤ value % halfWord ∧ value % halfWord < halfWord) ∧
      (0 ≤ value / halfWord ∧ value / halfWord < halfWord) := by
  simp only [wordFits, halfWord, wordBase] at *
  omega

private theorem halfWord_product {left right : Int}
    (leftFits : 0 ≤ left ∧ left < halfWord) (rightFits : 0 ≤ right ∧ right < halfWord) :
    0 ≤ left * right ∧ left * right ≤ (halfWord - 1) * (halfWord - 1) := by
  refine ⟨Int.mul_nonneg leftFits.1 rightFits.1, ?_⟩
  have upper : 0 ≤ halfWord - 1 := by decide
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega) rightFits.1)
    (Int.mul_le_mul_of_nonneg_left (by omega) upper)

-- Four half-word products and their carry fields implement one full product.
def wordMultiply (left right : Int) : WordPair :=
  let lowLeft := left % halfWord
  let highLeft := left / halfWord
  let lowRight := right % halfWord
  let highRight := right / halfWord
  let bottom := lowLeft * lowRight
  let middle := lowLeft * highRight + bottom / halfWord
  let carry := highLeft * lowRight + middle % halfWord
  ⟨carry % halfWord * halfWord + bottom % halfWord,
    highLeft * highRight + middle / halfWord + carry / halfWord⟩

theorem wordMultiply_exact {left right : Int} (leftFits : wordFits left) (rightFits : wordFits right) :
    (wordMultiply left right).wellFormed ∧ (wordMultiply left right).unsigned = left * right := by
  obtain ⟨lowLeftFits, highLeftFits⟩ := halfWord_parts left leftFits
  obtain ⟨lowRightFits, highRightFits⟩ := halfWord_parts right rightFits
  let lowLeft := left % halfWord
  let highLeft := left / halfWord
  let lowRight := right % halfWord
  let highRight := right / halfWord
  let bottom := lowLeft * lowRight
  let middle := lowLeft * highRight + bottom / halfWord
  let carry := highLeft * lowRight + middle % halfWord
  let highProduct := highLeft * highRight
  have bottomFits : 0 ≤ bottom ∧ bottom ≤ (halfWord - 1) * (halfWord - 1) :=
    halfWord_product lowLeftFits lowRightFits
  have middleProduct : 0 ≤ lowLeft * highRight ∧
      lowLeft * highRight ≤ (halfWord - 1) * (halfWord - 1) :=
    halfWord_product lowLeftFits highRightFits
  have carryProduct : 0 ≤ highLeft * lowRight ∧
      highLeft * lowRight ≤ (halfWord - 1) * (halfWord - 1) :=
    halfWord_product highLeftFits lowRightFits
  have highFits : 0 ≤ highProduct ∧ highProduct ≤ (halfWord - 1) * (halfWord - 1) :=
    halfWord_product highLeftFits highRightFits
  have middleFits : wordFits middle := by
    change wordFits (lowLeft * highRight + bottom / halfWord)
    simp only [wordFits, halfWord, wordBase] at *
    omega
  have carryFits : wordFits carry := by
    change wordFits (highLeft * lowRight + middle % halfWord)
    simp only [wordFits, halfWord, wordBase] at *
    omega
  let low := carry % halfWord * halfWord + bottom % halfWord
  let high := highProduct + middle / halfWord + carry / halfWord
  have leftSplit : left = lowLeft + halfWord * highLeft :=
    (Int.emod_add_mul_ediv left halfWord).symm
  have rightSplit : right = lowRight + halfWord * highRight :=
    (Int.emod_add_mul_ediv right halfWord).symm
  have expansion : left * right =
      bottom + halfWord * (lowLeft * highRight + highLeft * lowRight) + wordBase * highProduct := by
    calc
      left * right = (lowLeft + halfWord * highLeft) * (lowRight + halfWord * highRight) :=
        congr (congrArg (· * ·) leftSplit) rightSplit
      _ = _ := by simp only [halfWord, wordBase, bottom, highProduct]; grind
  change (0 ≤ low ∧ low < wordBase ∧ wordFits high) ∧ low + wordBase * high = left * right
  have lowFits : wordFits low := by
    change wordFits (carry % halfWord * halfWord + bottom % halfWord)
    simp only [wordFits, halfWord, wordBase] at *
    omega
  have highWordFits : wordFits high := by
    change wordFits (highProduct + middle / halfWord + carry / halfWord)
    simp only [wordFits, halfWord, wordBase] at *
    omega
  refine ⟨⟨lowFits.1, lowFits.2, highWordFits⟩, ?_⟩
  have middleEq : middle = lowLeft * highRight + bottom / halfWord := rfl
  have carryEq : carry = highLeft * lowRight + middle % halfWord := rfl
  change carry % halfWord * halfWord + bottom % halfWord +
    wordBase * (highProduct + middle / halfWord + carry / halfWord) = left * right
  simp only [wordFits, halfWord, wordBase] at *
  omega

private def lowProduct (left right : Words) : Words :=
  ⟨wordMultiply left.pair.low right.pair.low,
    (wordMultiply_exact ⟨left.fits.1, left.fits.2.1⟩ ⟨right.fits.1, right.fits.2.1⟩).1⟩

private def crossProduct (left right : Words) : Int :=
  left.pair.high * right.pair.low + right.pair.high * left.pair.low

private theorem crossProduct_nonnegative (left right : Words) : 0 ≤ crossProduct left right :=
  Int.add_nonneg (Int.mul_nonneg left.fits.2.2.1 right.fits.1)
    (Int.mul_nonneg right.fits.2.2.1 left.fits.1)

private theorem crossProduct_fits (left right : Words)
    (both : ¬(left.pair.high ≠ 0 ∧ right.pair.high ≠ 0))
    (leftGuard : ¬(left.pair.high ≠ 0 ∧ (wordBase - 1) / left.pair.high < right.pair.low))
    (rightGuard : ¬(right.pair.high ≠ 0 ∧ (wordBase - 1) / right.pair.high < left.pair.low)) :
    wordFits (crossProduct left right) := by
  refine ⟨crossProduct_nonnegative left right, ?_⟩
  by_cases leftZero : left.pair.high = 0
  · by_cases rightZero : right.pair.high = 0
    · simp [crossProduct, leftZero, rightZero]
      decide
    · have positive : 0 < right.pair.high := by have := right.fits.2.2.1; omega
      have bound : left.pair.low ≤ (wordBase - 1) / right.pair.high := by
        have notGreater : ¬((wordBase - 1) / right.pair.high < left.pair.low) :=
          fun greater => rightGuard ⟨rightZero, greater⟩
        omega
      have product := (Int.le_ediv_iff_mul_le positive).mp bound
      simp only [crossProduct, leftZero, Int.zero_mul, Int.zero_add]
      rw [Int.mul_comm]
      omega
  · have rightZero : right.pair.high = 0 := by simp [leftZero] at both; exact both
    have positive : 0 < left.pair.high := by have := left.fits.2.2.1; omega
    have bound : right.pair.low ≤ (wordBase - 1) / left.pair.high := by
      have notGreater : ¬((wordBase - 1) / left.pair.high < right.pair.low) :=
        fun greater => leftGuard ⟨leftZero, greater⟩
      omega
    have product := (Int.le_ediv_iff_mul_le positive).mp bound
    simp only [crossProduct, rightZero, Int.zero_mul, Int.add_zero]
    rw [Int.mul_comm]
    omega

def magnitudeMultiply (left right : Words) : Option Words :=
  if both : left.pair.high ≠ 0 ∧ right.pair.high ≠ 0 then none
  else if leftGuard : left.pair.high ≠ 0 ∧ right.pair.low > (wordBase - 1) / left.pair.high then none
  else if rightGuard : right.pair.high ≠ 0 ∧ left.pair.low > (wordBase - 1) / right.pair.high then none
  else
    let cross := crossProduct left right
    let product := lowProduct left right
    if highFits : cross > wordBase - 1 - product.pair.high then none
    else
      let crossFits := crossProduct_fits left right both leftGuard rightGuard
      some ⟨⟨product.pair.low, product.pair.high + cross⟩,
        ⟨product.fits.1, product.fits.2.1,
          Int.add_nonneg product.fits.2.2.1 crossFits.1,
          by change product.pair.high + cross < wordBase; omega⟩⟩

private theorem magnitudeProduct_expansion (left right : Words) :
    let product := lowProduct left right
    left.pair.unsigned * right.pair.unsigned =
      product.pair.low + wordBase * (product.pair.high + crossProduct left right) +
        unsignedLimit * (left.pair.high * right.pair.high) := by
  let product := lowProduct left right
  have lowEquation : product.pair.unsigned = left.pair.low * right.pair.low :=
    (wordMultiply_exact ⟨left.fits.1, left.fits.2.1⟩ ⟨right.fits.1, right.fits.2.1⟩).2
  change left.pair.unsigned * right.pair.unsigned =
    product.pair.low + wordBase * (product.pair.high + crossProduct left right) + _
  simp only [WordPair.unsigned, wordBase, unsignedLimit, signedLimit, crossProduct] at *
  grind

theorem magnitudeMultiply_spec (left right : Words) :
    (magnitudeMultiply left right).map (fun result => result.pair.unsigned) =
      if left.pair.unsigned * right.pair.unsigned < unsignedLimit then
        some (left.pair.unsigned * right.pair.unsigned)
      else none := by
  let product := lowProduct left right
  have expansion : left.pair.unsigned * right.pair.unsigned =
      product.pair.low + wordBase * (product.pair.high + crossProduct left right) +
        unsignedLimit * (left.pair.high * right.pair.high) :=
    magnitudeProduct_expansion left right
  have lowFits := product.fits.1
  have highFits := product.fits.2.2.1
  have crossLower := crossProduct_nonnegative left right
  have highProductLower := Int.mul_nonneg left.fits.2.2.1 right.fits.2.2.1
  unfold magnitudeMultiply
  split
  next both =>
    have leftPositive : 0 < left.pair.high := by have := left.fits.2.2.1; omega
    have rightPositive : 0 < right.pair.high := by have := right.fits.2.2.1; omega
    have highProductPositive : 0 < left.pair.high * right.pair.high :=
      Int.mul_pos leftPositive rightPositive
    rw [if_neg]
    · rfl
    · simp only [wordBase, unsignedLimit, signedLimit] at *
      omega
  next both =>
    split
    next leftGuard =>
      have positive : 0 < left.pair.high := by have := left.fits.2.2.1; omega
      have tooBig := (Int.ediv_lt_iff_lt_mul positive).mp leftGuard.2
      have otherCross := Int.mul_nonneg right.fits.2.2.1 left.fits.1
      rw [Int.mul_comm] at tooBig
      unfold crossProduct at expansion
      rw [if_neg]
      · rfl
      · simp only [wordBase, unsignedLimit, signedLimit] at *
        omega
    next leftGuard =>
      split
      next rightGuard =>
        have positive : 0 < right.pair.high := by have := right.fits.2.2.1; omega
        have tooBig := (Int.ediv_lt_iff_lt_mul positive).mp rightGuard.2
        have otherCross := Int.mul_nonneg left.fits.2.2.1 right.fits.1
        rw [Int.mul_comm] at tooBig
        unfold crossProduct at expansion
        rw [if_neg]
        · rfl
        · simp only [wordBase, unsignedLimit, signedLimit] at *
          omega
      next rightGuard =>
        have highProductZero : left.pair.high * right.pair.high = 0 := by
          by_cases leftZero : left.pair.high = 0
          · simp [leftZero]
          · have rightZero : right.pair.high = 0 := by simp [leftZero] at both; exact both
            simp [rightZero]
        rw [highProductZero, Int.mul_zero, Int.add_zero] at expansion
        dsimp only
        split
        next tooBig =>
          rw [if_neg]
          · rfl
          · change crossProduct left right > wordBase - 1 - product.pair.high at tooBig
            simp only [wordBase, unsignedLimit, signedLimit] at *
            omega
        next fits =>
          change ¬(crossProduct left right > wordBase - 1 - product.pair.high) at fits
          have lowBound := product.fits.2.1
          rw [if_pos]
          · exact congrArg some expansion.symm
          · simp only [wordBase, unsignedLimit, signedLimit] at *
            omega

end Multiplication

section SignedArithmetic

abbrev signedFits (value : Int) : Prop := -signedLimit ≤ value ∧ value < signedLimit

private theorem signedLimit_positive : 0 < signedLimit := by
  unfold signedLimit
  omega

theorem Words.negative_iff (value : Words) : value.pair.negative ↔ value.toInt < 0 :=
  value.pair.negative_iff value.fits

theorem Words.negative_iff_unsigned (value : Words) :
    value.pair.negative ↔ signedLimit ≤ value.pair.unsigned := by
  have fits := value.fits
  simp only [WordPair.negative, WordPair.wellFormed, WordPair.unsigned, wordBase, signedLimit] at *
  omega

private theorem signedBoundary_iff (value : Words) :
    value.pair.unsigned = signedLimit ↔ value.pair.high = wordBase / 2 ∧ value.pair.low = 0 := by
  have fits := value.fits
  simp only [WordPair.wellFormed, WordPair.unsigned, wordBase, signedLimit] at *
  omega

theorem Words.toInt_of_nonnegative (value : Words) (nonnegative : ¬value.pair.negative) :
    value.toInt = value.pair.unsigned := by
  simp only [Words.toInt, WordPair.signed, if_neg nonnegative]

theorem Words.toInt_of_negative (value : Words) (negative : value.pair.negative) :
    value.toInt = value.pair.unsigned - unsignedLimit := by
  simp only [Words.toInt, WordPair.signed, unsignedLimit, if_pos negative]

theorem Words.eq_of_toInt_eq {left right : Words} (same : left.toInt = right.toInt) :
    left = right := by
  have sameSign : left.pair.negative ↔ right.pair.negative := by
    rw [left.negative_iff, right.negative_iff, same]
  have sameUnsigned : left.pair.unsigned = right.pair.unsigned := by
    by_cases negative : left.pair.negative
    · rw [left.toInt_of_negative negative, right.toInt_of_negative (sameSign.mp negative)] at same
      omega
    · exact (left.toInt_of_nonnegative negative).symm.trans
        (same.trans (right.toInt_of_nonnegative (fun sign => negative (sameSign.mpr sign))))
  have leftFits := left.fits
  have rightFits := right.fits
  have limbs : left.pair.low = right.pair.low ∧ left.pair.high = right.pair.high := by
    simp only [WordPair.unsigned, WordPair.wellFormed, wordBase] at *
    omega
  obtain ⟨⟨leftLow, leftHigh⟩, _⟩ := left
  obtain ⟨⟨rightLow, rightHigh⟩, _⟩ := right
  obtain ⟨rfl, rfl⟩ := limbs
  rfl

private theorem signedLift (value : Words) :
    ∃ lift : Int, value.toInt + unsignedLimit * lift = value.pair.unsigned := by
  by_cases negative : value.pair.negative
  · exact ⟨1, by rw [value.toInt_of_negative negative, Int.mul_one]; omega⟩
  · exact ⟨0, by rw [value.toInt_of_nonnegative negative, Int.mul_zero, Int.add_zero]⟩

private theorem rawAdd_signed (left right : Words) :
    ∃ carry : Int, (left.rawAdd right).toInt + unsignedLimit * carry = left.toInt + right.toInt := by
  obtain ⟨_, carry, equation⟩ := left.pair.rawAdd_exact right.pair left.fits right.fits
  change (left.rawAdd right).pair.unsigned + unsignedLimit * carry =
    left.pair.unsigned + right.pair.unsigned at equation
  obtain ⟨leftLift, leftEquation⟩ := signedLift left
  obtain ⟨rightLift, rightEquation⟩ := signedLift right
  obtain ⟨sumLift, sumEquation⟩ := signedLift (left.rawAdd right)
  refine ⟨carry + sumLift - leftLift - rightLift, ?_⟩
  simp only [unsignedLimit, signedLimit] at *
  omega

private theorem rawSubtract_signed (left right : Words) :
    ∃ carry : Int, (left.rawAdd right.rawNegate).toInt + unsignedLimit * carry =
      left.toInt - right.toInt := by
  obtain ⟨_, negatedCarry, negatedEquation⟩ := right.pair.rawNegate_exact right.fits
  change right.rawNegate.pair.unsigned + right.pair.unsigned =
    unsignedLimit * negatedCarry at negatedEquation
  obtain ⟨rightLift, rightEquation⟩ := signedLift right
  obtain ⟨negatedLift, negatedLiftEquation⟩ := signedLift right.rawNegate
  obtain ⟨carry, sumEquation⟩ := rawAdd_signed left right.rawNegate
  refine ⟨carry - negatedCarry + rightLift + negatedLift, ?_⟩
  simp only [unsignedLimit, signedLimit] at *
  omega

private theorem signedUnique (result : Words) (expected : Int) (fits : signedFits expected)
    (congruent : ∃ carry : Int, result.toInt + unsignedLimit * carry = expected) :
    result.toInt = expected := by
  obtain ⟨carry, equation⟩ := congruent
  have range : signedFits result.toInt := result.pair.signed_range result.fits
  simp only [signedFits, unsignedLimit, signedLimit] at *
  omega

def add (left right : Words) : Option Words :=
  let sum := left.rawAdd right
  if (left.pair.negative ↔ right.pair.negative) ∧
      ¬(left.pair.negative ↔ sum.pair.negative) then none
  else some sum

theorem add_spec (left right : Words) :
    (add left right).map Words.toInt =
      if signedFits (left.toInt + right.toInt) then some (left.toInt + right.toInt) else none := by
  let sum := left.rawAdd right
  change (if (left.pair.negative ↔ right.pair.negative) ∧
    ¬(left.pair.negative ↔ sum.pair.negative) then none else some sum).map Words.toInt = _
  split
  next overflow =>
    rw [if_neg]
    · rfl
    · intro fits
      have exactSum := signedUnique sum (left.toInt + right.toInt) fits (rawAdd_signed left right)
      rw [left.negative_iff, right.negative_iff, sum.negative_iff, exactSum] at overflow
      omega
  next accepted =>
    have guard : (left.pair.negative ↔ right.pair.negative) →
        (left.pair.negative ↔ sum.pair.negative) := by
      intro same
      by_cases valid : left.pair.negative ↔ sum.pair.negative
      · exact valid
      · exact False.elim (accepted ⟨same, valid⟩)
    have exactSum : sum.toInt = left.toInt + right.toInt :=
      left.pair.checkedAdd_exact right.pair left.fits right.fits guard
    have range : signedFits sum.toInt := sum.pair.signed_range sum.fits
    rw [exactSum] at range
    rw [if_pos range]
    exact congrArg some exactSum

theorem add_exact {left right result : Words} (accepted : add left right = some result) :
    result.toInt = left.toInt + right.toInt := by
  have spec := add_spec left right
  rw [accepted] at spec
  split at spec
  · exact Option.some.inj spec
  · contradiction

def subtract (left right : Words) : Option Words :=
  let difference := left.rawAdd right.rawNegate
  if ¬(left.pair.negative ↔ right.pair.negative) ∧
      ¬(left.pair.negative ↔ difference.pair.negative) then none
  else some difference

theorem subtract_spec (left right : Words) :
    (subtract left right).map Words.toInt =
      if signedFits (left.toInt - right.toInt) then some (left.toInt - right.toInt) else none := by
  let difference := left.rawAdd right.rawNegate
  change (if ¬(left.pair.negative ↔ right.pair.negative) ∧
    ¬(left.pair.negative ↔ difference.pair.negative) then none else some difference).map Words.toInt = _
  split
  next overflow =>
    rw [if_neg]
    · rfl
    · intro fits
      have exactDifference := signedUnique difference (left.toInt - right.toInt) fits
        (rawSubtract_signed left right)
      rw [left.negative_iff, right.negative_iff, difference.negative_iff, exactDifference] at overflow
      omega
  next accepted =>
    have guard : ¬(left.pair.negative ↔ right.pair.negative) →
        (left.pair.negative ↔ difference.pair.negative) := by
      intro opposite
      by_cases valid : left.pair.negative ↔ difference.pair.negative
      · exact valid
      · exact False.elim (accepted ⟨opposite, valid⟩)
    have exactDifference : difference.toInt = left.toInt - right.toInt :=
      left.pair.checkedSubtract_exact right.pair left.fits right.fits guard
    have range : signedFits difference.toInt := difference.pair.signed_range difference.fits
    rw [exactDifference] at range
    rw [if_pos range]
    exact congrArg some exactDifference

theorem subtract_exact {left right result : Words} (accepted : subtract left right = some result) :
    result.toInt = left.toInt - right.toInt := by
  have spec := subtract_spec left right
  rw [accepted] at spec
  split at spec
  · exact Option.some.inj spec
  · contradiction

@[simp] theorem zeroWords_toInt : zeroWords.toInt = 0 := by decide
@[simp] theorem oneWords_toInt : oneWords.toInt = 1 := by decide

def negate (value : Words) : Option Words := subtract zeroWords value

theorem negate_spec (value : Words) :
    (negate value).map Words.toInt =
      if signedFits (-value.toInt) then some (-value.toInt) else none := by
  simpa [negate] using subtract_spec zeroWords value

theorem negate_exact {value result : Words} (accepted : negate value = some result) :
    result.toInt = -value.toInt := by
  simpa using subtract_exact accepted

private theorem Words.rawNegate_unsigned (value : Words) (positive : 0 < value.pair.unsigned) :
    value.rawNegate.pair.unsigned = unsignedLimit - value.pair.unsigned := by
  obtain ⟨_, carry, equation⟩ := value.pair.rawNegate_exact value.fits
  have valueRange := unsigned_range value.fits
  have negatedRange := unsigned_range value.rawNegate.fits
  change value.rawNegate.pair.unsigned + value.pair.unsigned = 2 * signedLimit * carry at equation
  simp only [unsignedLimit, signedLimit] at *
  omega

private theorem Words.rawNegate_zero (value : Words) (zero : value.pair.unsigned = 0) :
    value.rawNegate.pair.unsigned = 0 := by
  have zeroLimb := (unsigned_zero_iff value.fits).mp zero
  simp [Words.rawNegate, WordPair.rawNegate, zeroLimb.1, zeroLimb.2, zero]

def magnitude (value : Words) : Words :=
  if value.pair.negative then value.rawNegate else value

theorem magnitude_unsigned (value : Words) :
    (magnitude value).pair.unsigned =
      if value.pair.negative then -value.toInt else value.toInt := by
  unfold magnitude
  split
  next negative =>
    have sign := value.negative_iff_unsigned.mp negative
    have positive : 0 < value.pair.unsigned := by
      have limitPositive := signedLimit_positive
      omega
    rw [value.rawNegate_unsigned positive, value.toInt_of_negative negative]
    omega
  next negative => exact (value.toInt_of_nonnegative negative).symm

theorem magnitude_exact (value : Words) : (magnitude value).toNat = value.toInt.natAbs := by
  have absolute := (magnitude value).cast_toNat
  rw [magnitude_unsigned] at absolute
  by_cases negative : value.pair.negative
  · rw [if_pos negative] at absolute
    have sign := value.negative_iff.mp negative
    have natAbs := Int.ofNat_natAbs_of_nonpos (show value.toInt ≤ 0 by omega)
    omega
  · rw [if_neg negative] at absolute
    have sign : 0 ≤ value.toInt := by
      have := value.negative_iff
      omega
    have natAbs := Int.natAbs_of_nonneg sign
    omega

private def signedMagnitude (negative : Bool) (value : Int) : Int :=
  if negative then -value else value

def fromMagnitude (value : Words) (negative : Bool) : Option Words :=
  if value.pair.negative ∧
      (negative = false ∨ value.pair.high ≠ wordBase / 2 ∨ value.pair.low ≠ 0) then none
  else some (if negative then value.rawNegate else value)

theorem fromMagnitude_spec (value : Words) (negative : Bool) :
    (fromMagnitude value negative).map Words.toInt =
      if signedFits (signedMagnitude negative value.pair.unsigned) then
        some (signedMagnitude negative value.pair.unsigned) else none := by
  have valueRange := unsigned_range value.fits
  have limitPositive := signedLimit_positive
  cases negative with
  | false =>
    simp only [fromMagnitude, signedMagnitude, Bool.false_eq_true, if_false, true_or, and_true,
      signedFits]
    by_cases sign : value.pair.negative
    · rw [if_pos sign, if_neg]
      · rfl
      · have := value.negative_iff_unsigned.mp sign
        omega
    · rw [if_neg sign, if_pos]
      · exact congrArg some (value.toInt_of_nonnegative sign)
      · have := value.negative_iff_unsigned
        omega
  | true =>
    simp only [fromMagnitude, signedMagnitude, Bool.true_eq_false, false_or, if_true, signedFits]
    have sign := value.negative_iff_unsigned
    have boundary := signedBoundary_iff value
    by_cases range : value.pair.unsigned ≤ signedLimit
    · rw [if_neg, if_pos (by omega)]
      · change some value.rawNegate.toInt = some (-value.pair.unsigned)
        apply congrArg some
        by_cases positive : 0 < value.pair.unsigned
        · have negated := value.rawNegate_unsigned positive
          have negatedSign : value.rawNegate.pair.negative :=
            value.rawNegate.negative_iff_unsigned.mpr (by simp only [unsignedLimit] at *; omega)
          rw [value.rawNegate.toInt_of_negative negatedSign, negated]
          omega
        · have zero : value.pair.unsigned = 0 := by omega
          have negated := value.rawNegate_zero zero
          have negatedSign : ¬value.rawNegate.pair.negative := by
            rw [value.rawNegate.negative_iff_unsigned, negated]
            omega
          rw [value.rawNegate.toInt_of_nonnegative negatedSign, zero, negated]
          rfl
      · intro rejected
        have onBoundary : value.pair.unsigned = signedLimit := by
          have := sign.mp rejected.1
          omega
        have limbs := boundary.mp onBoundary
        exact rejected.2.elim (fun wrong => wrong limbs.1) (fun wrong => wrong limbs.2)
    · rw [if_pos, if_neg (by omega)]
      · rfl
      · refine ⟨sign.mpr (by omega), ?_⟩
        by_cases high : value.pair.high = wordBase / 2
        · refine Or.inr (fun low => ?_)
          have := boundary.mpr ⟨high, low⟩
          omega
        · exact Or.inl high

private def oppositeSigns (left right : Words) : Bool :=
  decide (¬(left.pair.negative ↔ right.pair.negative))

def scale (left right : Words) : Option Words := do
  let absolute ← magnitudeMultiply (magnitude left) (magnitude right)
  fromMagnitude absolute (oppositeSigns left right)

private theorem scale_sign (left right : Words) :
    signedMagnitude (oppositeSigns left right)
      ((magnitude left).pair.unsigned * (magnitude right).pair.unsigned) =
        left.toInt * right.toInt := by
  rw [magnitude_unsigned, magnitude_unsigned]
  by_cases leftNegative : left.pair.negative <;> by_cases rightNegative : right.pair.negative <;>
    simp [signedMagnitude, oppositeSigns, leftNegative, rightNegative, Int.neg_mul, Int.mul_neg]

theorem scale_spec (left right : Words) :
    (scale left right).map Words.toInt =
      if signedFits (left.toInt * right.toInt) then some (left.toInt * right.toInt) else none := by
  let a := magnitude left
  let b := magnitude right
  have product := magnitudeMultiply_spec a b
  change (scale left right).map Words.toInt = _
  unfold scale
  change ((magnitudeMultiply a b >>= fun absolute =>
    fromMagnitude absolute (oppositeSigns left right)).map Words.toInt) = _
  cases outcome : magnitudeMultiply a b with
  | none =>
    rw [outcome] at product
    rw [← scale_sign left right]
    have overflow : unsignedLimit ≤ a.pair.unsigned * b.pair.unsigned := by
      by_cases fits : a.pair.unsigned * b.pair.unsigned < unsignedLimit
      · simp [fits] at product
      · omega
    rw [if_neg]
    · rfl
    · unfold signedMagnitude
      have limitPositive := signedLimit_positive
      change unsignedLimit ≤ (magnitude left).pair.unsigned * (magnitude right).pair.unsigned at overflow
      simp only [unsignedLimit] at overflow
      split <;> change ¬(-signedLimit ≤ _ ∧ _ < signedLimit) <;> omega
  | some absolute =>
    rw [outcome] at product
    have exactProduct : absolute.pair.unsigned = a.pair.unsigned * b.pair.unsigned := by
      split at product
      · exact Option.some.inj product
      · contradiction
    change (fromMagnitude absolute (oppositeSigns left right)).map Words.toInt = _
    rw [fromMagnitude_spec, exactProduct, scale_sign left right]

theorem scale_exact {left right result : Words} (accepted : scale left right = some result) :
    result.toInt = left.toInt * right.toInt := by
  have spec := scale_spec left right
  rw [accepted] at spec
  split at spec
  · exact Option.some.inj spec
  · contradiction

private def roundQuotient (quotient remainder : Words) (negative : Bool) : Words :=
  if negative = true ∧ remainder.toNat ≠ 0 then quotient.rawAdd oneWords else quotient

private theorem roundQuotient_exact (quotient remainder : Words) (negative : Bool)
    (fits : quotient.toNat + 1 < unsignedLimit.toNat) :
    ((roundQuotient quotient remainder negative).toNat : Int) =
      (quotient.toNat : Int) + if negative = true ∧ remainder.toNat ≠ 0 then 1 else 0 := by
  unfold roundQuotient
  split
  next =>
    have sum := Words.rawAdd_toNat (left := quotient) (right := oneWords) (by simpa using fits)
    simp only [oneWords_toNat] at sum
    rw [sum]
    omega
  next => simp

private theorem floorFits {value divisor : Int} (fits : signedFits value) (positive : 0 < divisor) :
    signedFits (value / divisor) := by
  have monotone : signedLimit ≤ signedLimit * divisor := by
    simpa using Int.mul_le_mul_of_nonneg_left (show 1 ≤ divisor by omega)
      (Int.le_of_lt signedLimit_positive)
  constructor
  · apply (Int.le_ediv_iff_mul_le positive).mpr
    rw [Int.neg_mul]
    omega
  · apply (Int.ediv_lt_iff_lt_mul positive).mpr
    omega

private theorem roundQuotient_floor (value divisor quotient remainder : Words)
    (positive : 0 < divisor.toInt) (divisorSign : ¬divisor.pair.negative)
    (quotientValue : quotient.toNat = (magnitude value).toNat / divisor.toNat)
    (remainderValue : remainder.toNat = (magnitude value).toNat % divisor.toNat) :
    let negative := decide value.pair.negative
    signedMagnitude negative (roundQuotient quotient remainder negative).pair.unsigned =
      value.toInt / divisor.toInt := by
  have range : signedFits value.toInt := value.pair.signed_range value.fits
  have absoluteBound : (magnitude value).pair.unsigned ≤ signedLimit := by
    rw [magnitude_unsigned]
    split <;> omega
  have quotientBound : quotient.toNat ≤ (magnitude value).toNat := by
    rw [quotientValue]
    exact Nat.div_le_self ..
  have castMagnitude := (magnitude value).cast_toNat
  have fits : quotient.toNat + 1 < unsignedLimit.toNat := by
    simp only [unsignedLimit, signedLimit] at *
    omega
  have quotientInt : (quotient.toNat : Int) = (magnitude value).pair.unsigned / divisor.toInt := by
    rw [quotientValue, Int.natCast_ediv, castMagnitude, divisor.cast_toNat,
      ← divisor.toInt_of_nonnegative divisorSign]
  have remainderInt : (remainder.toNat : Int) = (magnitude value).pair.unsigned % divisor.toInt := by
    rw [remainderValue, Int.natCast_emod, castMagnitude, divisor.cast_toNat,
      ← divisor.toInt_of_nonnegative divisorSign]
  have rounded := roundQuotient_exact quotient remainder (decide value.pair.negative) fits
  rw [(roundQuotient quotient remainder (decide value.pair.negative)).cast_toNat] at rounded
  change signedMagnitude (decide value.pair.negative)
    (roundQuotient quotient remainder (decide value.pair.negative)).pair.unsigned = _
  rw [rounded]
  by_cases negative : value.pair.negative
  · simp only [magnitude_unsigned, if_pos negative] at quotientInt remainderInt
    have complement : value.toInt / divisor.toInt = -((-value.toInt) / divisor.toInt) -
        (if (-value.toInt) % divisor.toInt = 0 then 0 else 1) := by
      simpa only [Int.neg_neg, Int.dvd_iff_emod_eq_zero, Int.sign_eq_one_of_pos positive] using
        (Int.neg_ediv (a := -value.toInt) (b := divisor.toInt))
    rw [complement, ← quotientInt, ← remainderInt]
    by_cases remainderZero : remainder.toNat = 0
    · simp [signedMagnitude, negative, remainderZero]
    · simp [signedMagnitude, negative, remainderZero]
      omega
  · simp only [magnitude_unsigned, if_neg negative] at quotientInt
    simpa [signedMagnitude, negative] using quotientInt

-- Invalid inputs are represented by none at the caller. The positive-divisor
-- guard here is the other failure condition in proof_integer_floor_divide.
def floorDivide (value divisor : Words) : Option Words :=
  if divisor.pair.negative then none
  else if positive : 0 < divisor.toNat then
    let divided := divideNonzero (magnitude value) divisor positive
    let negative := decide value.pair.negative
    fromMagnitude (roundQuotient divided.1 divided.2 negative) negative
  else none

theorem floorDivide_spec (value divisor : Words) :
    (floorDivide value divisor).map Words.toInt =
      if 0 < divisor.toInt then some (value.toInt / divisor.toInt) else none := by
  unfold floorDivide
  split
  next negative =>
    rw [if_neg (by have sign := divisor.negative_iff.mp negative; omega)]
    rfl
  next divisorSign =>
    have divisorValue : (divisor.toNat : Int) = divisor.toInt :=
      divisor.cast_toNat.trans (divisor.toInt_of_nonnegative divisorSign).symm
    split
    next positive =>
      have signedPositive : 0 < divisor.toInt := by omega
      let divided := divideNonzero (magnitude value) divisor positive
      have division := divideNonzero_exact (magnitude value) divisor positive
      have rounded := roundQuotient_floor value divisor divided.1 divided.2 signedPositive divisorSign
        (congrArg Prod.fst division) (congrArg Prod.snd division)
      rw [if_pos signedPositive]
      change (fromMagnitude (roundQuotient divided.1 divided.2 (decide value.pair.negative))
        (decide value.pair.negative)).map Words.toInt = _
      have range : signedFits value.toInt := value.pair.signed_range value.fits
      rw [fromMagnitude_spec, rounded, if_pos (floorFits range signedPositive)]
    next notPositive =>
      rw [if_neg (by omega)]
      rfl

theorem floorDivide_exact {value divisor result : Words}
    (accepted : floorDivide value divisor = some result) :
    result.toInt = value.toInt / divisor.toInt := by
  have spec := floorDivide_spec value divisor
  rw [accepted] at spec
  split at spec
  · exact Option.some.inj spec
  · contradiction

end SignedArithmetic

end Truss.ProofInteger

/--
info: 'Truss.ProofInteger.add_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Truss.ProofInteger.add_spec

/--
info: 'Truss.ProofInteger.subtract_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Truss.ProofInteger.subtract_spec

/--
info: 'Truss.ProofInteger.negate_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Truss.ProofInteger.negate_spec

/--
info: 'Truss.ProofInteger.magnitude_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Truss.ProofInteger.magnitude_exact

/--
info: 'Truss.ProofInteger.scale_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Truss.ProofInteger.scale_spec

/--
info: 'Truss.ProofInteger.magnitudeDivide_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Truss.ProofInteger.magnitudeDivide_spec

/--
info: 'Truss.ProofInteger.magnitudeGcd_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Truss.ProofInteger.magnitudeGcd_exact

/--
info: 'Truss.ProofInteger.floorDivide_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Truss.ProofInteger.floorDivide_spec
