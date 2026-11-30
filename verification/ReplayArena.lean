import ProofInteger

namespace Truss.ReplayArena

open AffineReplay

/-!
The source-level storage model for `linear.truss` and `proof_cache.truss`.
The row prefix contains exactly the columns visited by the Truss loops.
The arena's occupancy flags share the same array after the fixed-stride rows.
-/

abbrev Word := { word : Int // 0 ≤ word ∧ word < wordBase }
abbrev Memory := Nat → Word

def zeroWord : Word := ⟨0, by decide⟩
def oneWord : Word := ⟨1, by decide⟩

def rowStride : Nat := 130
def arenaRows : Nat := 513
def flagBase : Nat := arenaRows * rowStride
def arenaWords : Nat := flagBase + arenaRows

def address (slot column : Nat) : Nat := slot * rowStride + 2 * column

def writeWord (memory : Memory) (index : Nat) (word : Word) : Memory :=
  fun cell => if cell = index then word else memory cell

def readPair (memory : Memory) (slot column : Nat) : WordPair :=
  ⟨(memory (address slot column)).val, (memory (address slot column + 1)).val⟩

theorem readPair_fits (memory : Memory) (slot column : Nat) :
    (readPair memory slot column).wellFormed :=
  ⟨(memory _).property.1, (memory _).property.2,
    (memory _).property.1, (memory _).property.2⟩

def readWords (memory : Memory) (slot column : Nat) : ProofInteger.Words :=
  ⟨readPair memory slot column, readPair_fits memory slot column⟩

def wordMod (value : Int) : Word :=
  ⟨value % wordBase, Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩

def encodedPair (value : Int) : Word × Word :=
  (wordMod value, wordMod (value / wordBase))

def signed (pair : Word × Word) : Int :=
  (WordPair.mk pair.1.val pair.2.val).signed

theorem signed_encodedPair (value : Int) (fits : -signedLimit ≤ value ∧ value < signedLimit) :
    signed (encodedPair value) = value := by
  simp only [signed, encodedPair, wordMod, WordPair.signed, WordPair.negative,
    WordPair.unsigned, wordBase, signedLimit] at *
  split <;> omega

def encodeWords (value : Int) : ProofInteger.Words :=
  let pair := encodedPair value
  ⟨⟨pair.1.val, pair.2.val⟩,
    ⟨pair.1.property.1, pair.1.property.2, pair.2.property.1, pair.2.property.2⟩⟩

def storeWords (words : ProofInteger.Words) : Word × Word :=
  (⟨words.pair.low, words.fits.1, words.fits.2.1⟩,
   ⟨words.pair.high, words.fits.2.2.1, words.fits.2.2.2⟩)

theorem encodeWords_exact (value : Int) (fits : -signedLimit ≤ value ∧ value < signedLimit) :
    (encodeWords value).toInt = value :=
  signed_encodedPair value fits

def readRow (memory : Memory) (slot symbols : Nat) : Row :=
  ⟨(readPair memory slot 0).signed,
    (List.range symbols).map (fun symbol => (readPair memory slot (symbol + 1)).signed)⟩

-- The first n iterations of a Truss loop writing words in ascending order.
def writePrefix (memory : Memory) (start : Nat) (words : Nat → Word) : Nat → Memory
  | 0 => memory
  | n + 1 => writeWord (writePrefix memory start words n) (start + n) (words n)

theorem writePrefix_read (memory : Memory) (start : Nat) (words : Nat → Word) (n index : Nat) :
    writePrefix memory start words n index =
      if start ≤ index ∧ index < start + n then words (index - start) else memory index := by
  induction n with
  | zero =>
    rw [writePrefix, if_neg (by omega)]
  | succ n ih =>
    simp only [writePrefix, writeWord, ih]
    by_cases hit : index = start + n
    · subst index
      simp
    · simp only [if_neg hit]
      have equivalent : (start ≤ index ∧ index < start + n) ↔
          (start ≤ index ∧ index < start + (n + 1)) := by omega
      simp only [equivalent]

def copyRow (memory input : Memory) (destination source symbols : Nat) : Memory :=
  writePrefix memory (destination * rowStride) (fun i => input (source * rowStride + i))
    (2 * (symbols + 1))

-- linear_move_row reads from the same array that it modifies.
def movePrefix (memory : Memory) (destination source : Nat) : Nat → Memory
  | 0 => memory
  | n + 1 =>
    let previous := movePrefix memory destination source n
    writeWord previous (destination + n) (previous (source + n))

theorem movePrefix_eq_copy (memory : Memory) (destination source count : Nat)
    (separate : destination = source ∨ destination + count ≤ source ∨
      source + count ≤ destination) :
    movePrefix memory destination source count =
      writePrefix memory destination (fun i => memory (source + i)) count := by
  induction count with
  | zero => rfl
  | succ n ih =>
    have smaller : destination = source ∨ destination + n ≤ source ∨
        source + n ≤ destination := by omega
    simp only [movePrefix, writePrefix, ih smaller]
    rw [writePrefix_read]
    have outside : ¬ (destination ≤ source + n ∧ source + n < destination + n) := by omega
    rw [if_neg outside]

theorem moveRow_eq_copy (memory : Memory) (destination source symbols : Nat)
    (columns : symbols ≤ 64) :
    movePrefix memory (destination * rowStride) (source * rowStride) (2 * (symbols + 1)) =
      copyRow memory memory destination source symbols := by
  apply movePrefix_eq_copy
  unfold rowStride
  omega

theorem copyRow_readPair (memory input : Memory) (destination source symbols column : Nat)
    (active : column ≤ symbols) :
    readPair (copyRow memory input destination source symbols) destination column =
      readPair input source column := by
  unfold readPair copyRow
  rw [writePrefix_read, writePrefix_read]
  unfold address
  have low : destination * rowStride ≤ destination * rowStride + 2 * column ∧
      destination * rowStride + 2 * column < destination * rowStride + 2 * (symbols + 1) := by omega
  have high : destination * rowStride ≤ destination * rowStride + 2 * column + 1 ∧
      destination * rowStride + 2 * column + 1 <
        destination * rowStride + 2 * (symbols + 1) := by omega
  rw [if_pos low, if_pos high]
  have lowOffset : destination * rowStride + 2 * column - destination * rowStride = 2 * column := by
    omega
  have highOffset : destination * rowStride + 2 * column + 1 - destination * rowStride =
      2 * column + 1 := by omega
  rw [lowOffset, highOffset, Nat.add_assoc]

theorem copyRow_readRow (memory input : Memory) (destination source symbols : Nat) :
    readRow (copyRow memory input destination source symbols) destination symbols =
      readRow input source symbols := by
  unfold readRow
  rw [copyRow_readPair _ _ _ _ _ _ (Nat.zero_le _)]
  congr 1
  apply List.map_congr_left
  intro symbol member
  rw [copyRow_readPair _ _ _ _ _ _ (by have := List.mem_range.mp member; omega)]

theorem flagWrite_readPair (memory : Memory) (flagSlot source column : Nat) (flag : Word)
    (rowBound : source < arenaRows) (columnBound : column ≤ 64) :
    readPair (writeWord memory (flagBase + flagSlot) flag) source column =
      readPair memory source column := by
  unfold readPair writeWord
  simp only [address, flagBase, arenaRows, rowStride] at *
  rw [if_neg (by omega), if_neg (by omega)]

def writePair (memory : Memory) (slot column : Nat) (pair : Word × Word) : Memory :=
  writeWord (writeWord memory (address slot column) pair.1) (address slot column + 1) pair.2

theorem writePair_here (memory : Memory) (slot column : Nat) (pair : Word × Word) :
    readPair (writePair memory slot column pair) slot column =
      ⟨pair.1.val, pair.2.val⟩ := by
  simp [readPair, writePair, writeWord]

theorem writePair_elsewhere (memory : Memory) (slot column source other : Nat)
    (pair : Word × Word) (colBound : column ≤ 64) (otherBound : other ≤ 64)
    (different : source ≠ slot ∨ other ≠ column) :
    readPair (writePair memory slot column pair) source other = readPair memory source other := by
  unfold readPair writePair writeWord
  simp only [address, rowStride]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem writePair_outside (memory : Memory) (slot column cell : Nat) (pair : Word × Word)
    (outside : cell ≠ address slot column ∧ cell ≠ address slot column + 1) :
    writePair memory slot column pair cell = memory cell := by
  simp [writePair, writeWord, outside.1, outside.2]

-- At each iteration the Truss loops can only read the current column
-- from any input row, even if one of those rows is also the destination.
abbrev ComputeColumn := Nat → (Nat → ProofInteger.Words) → Option (Word × Word)

def columnLoop (memory : Memory) (slot : Nat) (compute : ComputeColumn) : Nat → Option Memory
  | 0 => some memory
  | n + 1 => do
    let previous ← columnLoop memory slot compute n
    let pair ← compute n (fun row => readWords previous row n)
    return writePair previous slot n pair

theorem columnLoop_refines (memory : Memory) (slot : Nat) (compute : ComputeColumn)
    (count : Nat) (countBound : count ≤ 65) {result : Memory}
    (success : columnLoop memory slot compute count = some result) :
    (∀ cell, ¬ (slot * rowStride ≤ cell ∧ cell < slot * rowStride + 2 * count) →
      result cell = memory cell) ∧
    (∀ column < count, ∃ pair,
      compute column (fun row => readWords memory row column) = some pair ∧
      readPair result slot column = ⟨pair.1.val, pair.2.val⟩) := by
  induction count generalizing result with
  | zero =>
    have same : memory = result := by simpa only [columnLoop, Option.some.injEq] using success
    subst result
    exact ⟨fun _ _ => rfl, fun _ empty => by omega⟩
  | succ n ih =>
    cases prior : columnLoop memory slot compute n with
    | none => simp [columnLoop, prior] at success
    | some previous =>
      obtain ⟨unchanged, written⟩ := ih (by omega) prior
      have read : (fun row => readWords previous row n) = (fun row => readWords memory row n) := by
        funext row
        have pair : readPair previous row n = readPair memory row n := by
          unfold readPair
          have outLow : ¬ (slot * rowStride ≤ address row n ∧
              address row n < slot * rowStride + 2 * n) := by
            unfold address rowStride
            omega
          have outHigh : ¬ (slot * rowStride ≤ address row n + 1 ∧
              address row n + 1 < slot * rowStride + 2 * n) := by
            unfold address rowStride
            omega
          rw [unchanged _ outLow, unchanged _ outHigh]
        exact ProofInteger.Words.eq_of_toInt_eq (congrArg WordPair.signed pair)
      cases step : compute n (fun row => readWords previous row n) with
      | none => simp [columnLoop, prior, step] at success
      | some pair =>
        have same : writePair previous slot n pair = result := by
          simpa [columnLoop, prior, step] using success
        subst result
        constructor
        · intro cell outside
          rw [writePair_outside _ _ _ _ _ (by unfold address; omega)]
          exact unchanged cell (by omega)
        · intro column active
          by_cases newest : column = n
          · subst column
            exact ⟨pair, read ▸ step, writePair_here ..⟩
          · obtain ⟨old, computed, stored⟩ := written column (by omega)
            refine ⟨old, computed, ?_⟩
            rwa [writePair_elsewhere _ _ _ _ _ _ (by omega) (by omega) (Or.inr newest)]

def rowFrom (symbols : Nat) (value : Nat → Int) : Row :=
  ⟨value 0, (List.range symbols).map (fun symbol => value (symbol + 1))⟩

theorem readRow_eq_of_columns (memory : Memory) (slot symbols : Nat) (value : Nat → Int)
    (columns : ∀ column ≤ symbols, (readPair memory slot column).signed = value column) :
    readRow memory slot symbols = rowFrom symbols value := by
  unfold readRow rowFrom
  rw [columns 0 (Nat.zero_le _)]
  congr 1
  apply List.map_congr_left
  intro symbol member
  exact columns _ (by have := List.mem_range.mp member; omega)

def fitsSigned (value : Int) : Prop := -signedLimit ≤ value ∧ value < signedLimit

instance (value : Int) : Decidable (fitsSigned value) := inferInstanceAs (Decidable (_ ∧ _))

theorem storeResult {operation : Option ProofInteger.Words} {pair : Word × Word}
    (success : operation.map storeWords = some pair) :
    ∃ words, operation = some words ∧ signed pair = words.toInt := by
  cases operation with
  | none => simp at success
  | some words =>
    have same : storeWords words = pair := by simpa using success
    subst pair
    exact ⟨words, rfl, rfl⟩

theorem wordsFit (words : ProofInteger.Words) : fitsSigned words.toInt :=
  words.pair.signed_range words.fits

theorem rowFrom_checked (symbols : Nat) (value : Nat → Int)
    (bounds : ∀ column ≤ symbols, fitsSigned (value column)) :
    checked (rowFrom symbols value) = some (rowFrom symbols value) := by
  have constant := bounds 0 (Nat.zero_le _)
  have coefficients :
      ((List.range symbols).map (fun symbol => value (symbol + 1))).all
        (fun word => decide (fitsSigned word)) = true := by
    rw [List.all_eq_true]
    intro word member
    obtain ⟨symbol, h, rfl⟩ := List.mem_map.mp member
    exact decide_eq_true (bounds _ (by have := List.mem_range.mp h; omega))
  have representable : (rowFrom symbols value).representable = true := by
    simp only [Row.representable, rowFrom]
    change (decide (fitsSigned (value 0)) && _) = true
    rw [decide_eq_true constant]
    exact coefficients
  simp [checked, representable]

theorem rowFrom_scale (symbols : Nat) (value : Nat → Int) (weight : Int) :
    (rowFrom symbols value).scale weight = rowFrom symbols (fun column => weight * value column) := by
  simp [Row.scale, rowFrom, List.map_map, Function.comp_def]

private theorem addCoefficients_map {α : Type} (values : List α) (left right : α → Int) :
    addCoefficients (values.map left) (values.map right) = values.map (fun x => left x + right x) := by
  induction values with
  | nil => rfl
  | cons _ _ ih => simp [addCoefficients, ih]

theorem rowFrom_add (symbols : Nat) (left right : Nat → Int) :
    (rowFrom symbols left).add (rowFrom symbols right) =
      rowFrom symbols (fun column => left column + right column) := by
  simp only [Row.add, rowFrom, addCoefficients_map]

theorem rowFrom_negated (symbols : Nat) (value : Nat → Int) :
    (rowFrom symbols value).negated =
      rowFrom symbols (fun column => if column = 0 then -1 - value column else -value column) := by
  simp [Row.negated, rowFrom, List.map_map, Function.comp_def]

-- The coefficient scan can stop at a divisor of one.
def earlyGcd : List Int → Nat → Nat
  | [], divisor => divisor
  | coefficient :: rest, divisor =>
    if divisor = 1 then divisor else earlyGcd rest (Nat.gcd divisor coefficient.natAbs)

theorem earlyGcd_eq_fold (coefficients : List Int) (divisor : Nat) :
    earlyGcd coefficients divisor = Nat.gcd divisor (magnitudeGcd coefficients) := by
  induction coefficients generalizing divisor with
  | nil => simp [earlyGcd, magnitudeGcd]
  | cons first rest ih =>
    by_cases unit : divisor = 1
    · subst divisor
      simp [earlyGcd]
    · simp [earlyGcd, unit, ih, magnitudeGcd, Nat.gcd_assoc]

def earlyWordGcd : List ProofInteger.Words → ProofInteger.Words → ProofInteger.Words
  | [], divisor => divisor
  | coefficient :: rest, divisor =>
    if divisor.toNat = 1 then divisor else
      earlyWordGcd rest (ProofInteger.magnitudeGcd divisor (ProofInteger.magnitude coefficient))

theorem earlyWordGcd_exact (coefficients : List ProofInteger.Words) (divisor : ProofInteger.Words) :
    (earlyWordGcd coefficients divisor).toNat =
      earlyGcd (coefficients.map ProofInteger.Words.toInt) divisor.toNat := by
  induction coefficients generalizing divisor with
  | nil => rfl
  | cons coefficient rest ih =>
    by_cases unit : divisor.toNat = 1
    · simp [earlyWordGcd, earlyGcd, unit]
    · simp [earlyWordGcd, earlyGcd, unit, ih, ProofInteger.magnitudeGcd_exact,
        ProofInteger.magnitude_exact]

def scanGcd (memory : Memory) (slot symbols : Nat) : Nat :=
  (earlyWordGcd ((List.range symbols).map (fun symbol => readWords memory slot (symbol + 1)))
    ProofInteger.zeroWords).toNat

theorem scanGcd_exact (memory : Memory) (slot symbols : Nat) :
    scanGcd memory slot symbols = magnitudeGcd (readRow memory slot symbols).coefficients := by
  simp [scanGcd, earlyWordGcd_exact, earlyGcd_eq_fold, List.map_map, Function.comp_def,
    ProofInteger.Words.toInt, readWords, readRow]

def divideColumn (slot : Nat) (divisor : Int) : ComputeColumn :=
  fun _ read => (ProofInteger.floorDivide (read slot) (encodeWords divisor)).map storeWords

def normalize (memory : Memory) (slot symbols : Nat) : Option Memory :=
  let divisor : Int := scanGcd memory slot symbols
  if 1 < divisor ∧ divisor < signedLimit then
    columnLoop memory slot (divideColumn slot divisor) (symbols + 1)
  else some memory

theorem normalize_refines (memory : Memory) (slot symbols : Nat) (columns : symbols ≤ 64)
    {result : Memory} (success : normalize memory slot symbols = some result) :
    readRow result slot symbols = (readRow memory slot symbols).normalize ∧
    (∀ cell, ¬ (slot * rowStride ≤ cell ∧ cell < slot * rowStride + 2 * (symbols + 1)) →
      result cell = memory cell) := by
  let divisor : Int := magnitudeGcd (readRow memory slot symbols).coefficients
  simp only [normalize, scanGcd_exact] at success
  change (if 1 < divisor ∧ divisor < signedLimit then
    columnLoop memory slot (divideColumn slot divisor) (symbols + 1)
    else some memory) = some result at success
  have output : (readRow memory slot symbols).normalize =
    if 1 < divisor ∧ divisor < signedLimit then
      rowFrom symbols (fun column => (readPair memory slot column).signed / divisor)
    else readRow memory slot symbols := by
    unfold Row.normalize
    change (if 1 < divisor ∧ divisor < signedLimit then _ else _) = _
    split <;> simp [divisor, readRow, rowFrom, List.map_map, Function.comp_def]
  rw [output]
  split at success
  next range =>
    rw [if_pos range]
    have rows := columnLoop_refines memory slot (divideColumn slot divisor) (symbols + 1)
      (by omega) success
    refine ⟨readRow_eq_of_columns _ _ _ _ ?_, rows.1⟩
    intro column active
    obtain ⟨pair, computed, stored⟩ := rows.2 column (by omega)
    obtain ⟨value, division, exactValue⟩ := storeResult computed
    have quotient := ProofInteger.floorDivide_exact division
    rw [encodeWords_exact divisor (by omega)] at quotient
    rw [stored]
    exact exactValue.trans quotient
  next range =>
    rw [if_neg range]
    cases success
    exact ⟨rfl, fun _ _ => rfl⟩

def negateColumn (slot : Nat) : ComputeColumn :=
  fun column read =>
    let value := read slot
    (if column = 0 then ProofInteger.subtract (encodeWords (-1)) value
     else ProofInteger.negate value).map storeWords

def negateGoal (memory : Memory) (slot symbols : Nat) : Option Memory := do
  let normalized ← normalize memory slot symbols
  let negated ← columnLoop normalized slot (negateColumn slot) (symbols + 1)
  normalize negated slot symbols

theorem negateGoal_refines (memory : Memory) (slot symbols : Nat) (columns : symbols ≤ 64)
    {result : Memory} (success : negateGoal memory slot symbols = some result) :
    negatedGoalRow (readRow memory slot symbols) = some (readRow result slot symbols) ∧
    (∀ cell, ¬ (slot * rowStride ≤ cell ∧ cell < slot * rowStride + 2 * (symbols + 1)) →
      result cell = memory cell) := by
  cases first : normalize memory slot symbols with
  | none => simp [negateGoal, first] at success
  | some normalized =>
    cases second : columnLoop normalized slot (negateColumn slot) (symbols + 1) with
    | none => simp [negateGoal, first, second] at success
    | some negated =>
      have third : normalize negated slot symbols = some result := by
        simpa [negateGoal, first, second] using success
      obtain ⟨normalRow, firstWrites⟩ := normalize_refines memory slot symbols columns first
      obtain ⟨finalRow, thirdWrites⟩ := normalize_refines negated slot symbols columns third
      obtain ⟨secondWrites, columnValues⟩ := columnLoop_refines normalized slot
        (negateColumn slot) (symbols + 1) (by omega) second
      let value := fun column => (readPair normalized slot column).signed
      let flipped := fun column => if column = 0 then -1 - value column else -value column
      have agrees : ∀ column ≤ symbols,
          fitsSigned (flipped column) ∧ (readPair negated slot column).signed = flipped column := by
        intro column active
        obtain ⟨pair, computed, stored⟩ := columnValues column (by omega)
        unfold negateColumn at computed
        obtain ⟨output, outcome, exactValue⟩ := storeResult computed
        have exactOutput : output.toInt = flipped column := by
          by_cases constant : column = 0
          · rw [if_pos constant] at outcome
            have subtraction := ProofInteger.subtract_exact outcome
            have minusOne : (encodeWords (-1)).toInt = -1 :=
              encodeWords_exact (-1) (by simp only [signedLimit]; omega)
            rw [minusOne] at subtraction
            simpa [flipped, constant, value, readWords, ProofInteger.Words.toInt] using subtraction
          · rw [if_neg constant] at outcome
            have negation := ProofInteger.negate_exact outcome
            simpa [flipped, constant, value, readWords, ProofInteger.Words.toInt] using negation
        rw [stored]
        exact ⟨exactOutput ▸ wordsFit output, exactValue.trans exactOutput⟩
      have negatedRow : readRow negated slot symbols = rowFrom symbols flipped :=
        readRow_eq_of_columns _ _ _ _ (fun column active => (agrees column active).2)
      have same : (readRow normalized slot symbols).negated = rowFrom symbols flipped :=
        rowFrom_negated symbols value
      constructor
      · unfold negatedGoalRow
        rw [← normalRow, same, rowFrom_checked _ _ (fun column active => (agrees column active).1),
          finalRow, negatedRow]
        rfl
      · intro cell outside
        rw [thirdWrites _ outside, secondWrites _ outside, firstWrites _ outside]

def combineColumn (left right : Nat) (leftWeight rightWeight : Int) : ComputeColumn :=
  fun _ read => do
    let a ← ProofInteger.scale (read left) (encodeWords leftWeight)
    let b ← ProofInteger.scale (read right) (encodeWords rightWeight)
    (ProofInteger.add a b).map storeWords

theorem combineColumn_refines (left right : Nat) (leftWeight rightWeight : Int)
    (weightLeft : fitsSigned leftWeight) (weightRight : fitsSigned rightWeight)
    (column : Nat) (read : Nat → ProofInteger.Words) {pair : Word × Word}
    (success : combineColumn left right leftWeight rightWeight column read = some pair) :
    let a := leftWeight * (read left).toInt
    let b := rightWeight * (read right).toInt
    fitsSigned a ∧ fitsSigned b ∧ fitsSigned (a + b) ∧ signed pair = a + b := by
  dsimp
  cases leftResult : ProofInteger.scale (read left) (encodeWords leftWeight) with
  | none => simp [combineColumn, leftResult] at success
  | some a =>
    cases rightResult : ProofInteger.scale (read right) (encodeWords rightWeight) with
    | none => simp [combineColumn, leftResult, rightResult] at success
    | some b =>
      have output : (ProofInteger.add a b).map storeWords = some pair := by
        simpa [combineColumn, leftResult, rightResult] using success
      obtain ⟨sum, added, exactSum⟩ := storeResult output
      have aValue := ProofInteger.scale_exact leftResult
      have bValue := ProofInteger.scale_exact rightResult
      rw [encodeWords_exact leftWeight weightLeft, Int.mul_comm] at aValue
      rw [encodeWords_exact rightWeight weightRight, Int.mul_comm] at bValue
      have sumValue := ProofInteger.add_exact added
      rw [aValue, bValue] at sumValue
      exact ⟨aValue ▸ wordsFit a, bValue ▸ wordsFit b, sumValue ▸ wordsFit sum,
        exactSum.trans sumValue⟩

def combine (memory : Memory) (destination left right symbols : Nat)
    (leftWeight rightWeight : Int) : Option Memory := do
  if leftWeight ≤ 0 ∨ rightWeight ≤ 0 then none
  else if ¬ (fitsSigned leftWeight ∧ fitsSigned rightWeight) then none
  else
    let summed ← columnLoop memory destination (combineColumn left right leftWeight rightWeight)
      (symbols + 1)
    normalize summed destination symbols

theorem combine_refines (memory : Memory) (destination left right symbols : Nat)
    (leftWeight rightWeight : Int) (columns : symbols ≤ 64) {result : Memory}
    (success : combine memory destination left right symbols leftWeight rightWeight = some result) :
    combineRows (readRow memory left symbols) (readRow memory right symbols)
      leftWeight rightWeight = some (readRow result destination symbols) ∧
    (∀ cell, ¬ (destination * rowStride ≤ cell ∧ cell < destination * rowStride + 2 * (symbols + 1)) →
      result cell = memory cell) := by
  by_cases invalid : leftWeight ≤ 0 ∨ rightWeight ≤ 0
  · simp [combine, invalid] at success
  by_cases weights : fitsSigned leftWeight ∧ fitsSigned rightWeight
  · let compute := combineColumn left right leftWeight rightWeight
    have validWeights : ¬ ¬ (fitsSigned leftWeight ∧ fitsSigned rightWeight) := fun h => h weights
    simp only [combine, if_neg invalid, if_neg validWeights] at success
    change ((columnLoop memory destination compute (symbols + 1)).bind
      (fun summed => normalize summed destination symbols)) = some result at success
    cases summedResult : columnLoop memory destination compute (symbols + 1) with
    | none => simp [summedResult] at success
    | some summed =>
      have last : normalize summed destination symbols = some result := by
        simpa [summedResult] using success
      obtain ⟨summedWrites, columnValues⟩ :=
        columnLoop_refines memory destination compute (symbols + 1) (by omega) summedResult
      obtain ⟨finalRow, finalWrites⟩ := normalize_refines summed destination symbols columns last
      let a := fun column => leftWeight * (readPair memory left column).signed
      let b := fun column => rightWeight * (readPair memory right column).signed
      let total := fun column => a column + b column
      have agrees : ∀ column ≤ symbols,
          fitsSigned (a column) ∧ fitsSigned (b column) ∧ fitsSigned (total column) ∧
          (readPair summed destination column).signed = total column := by
        intro column active
        obtain ⟨pair, computed, stored⟩ := columnValues column (by omega)
        rw [stored]
        exact combineColumn_refines left right leftWeight rightWeight weights.1 weights.2 column _ computed
      have sumRow : readRow summed destination symbols = rowFrom symbols total :=
        readRow_eq_of_columns _ _ _ _ (fun column active => (agrees column active).2.2.2)
      have leftRow : (readRow memory left symbols).scale leftWeight = rowFrom symbols a :=
        rowFrom_scale symbols (fun column => (readPair memory left column).signed) leftWeight
      have rightRow : (readRow memory right symbols).scale rightWeight = rowFrom symbols b :=
        rowFrom_scale symbols (fun column => (readPair memory right column).signed) rightWeight
      constructor
      · unfold combineRows
        rw [if_neg invalid, leftRow, rightRow,
          rowFrom_checked _ _ (fun column active => (agrees column active).1),
          rowFrom_checked _ _ (fun column active => (agrees column active).2.1)]
        change (checked ((rowFrom symbols a).add (rowFrom symbols b))).map Row.normalize =
          some (readRow result destination symbols)
        have add : (rowFrom symbols a).add (rowFrom symbols b) = rowFrom symbols total :=
          rowFrom_add symbols a b
        rw [add, rowFrom_checked _ total (fun column active => (agrees column active).2.2.1),
          finalRow, sumRow]
        rfl
      · intro cell outside
        rw [finalWrites _ outside, summedWrites _ outside]
  · simp [combine, invalid, weights] at success

theorem readRow_unchanged (before after : Memory) (destination source symbols : Nat)
    (columns : symbols ≤ 64) (different : source ≠ destination)
    (unchanged : ∀ cell,
      ¬ (destination * rowStride ≤ cell ∧ cell < destination * rowStride + 2 * (symbols + 1)) →
      after cell = before cell) :
    readRow after source symbols = readRow before source symbols := by
  change readRow after source symbols = rowFrom symbols (fun column => (readPair before source column).signed)
  apply readRow_eq_of_columns
  intro column active
  unfold readPair
  have outLow : ¬ (destination * rowStride ≤ address source column ∧
      address source column < destination * rowStride + 2 * (symbols + 1)) := by
    unfold address rowStride
    omega
  have outHigh : ¬ (destination * rowStride ≤ address source column + 1 ∧
      address source column + 1 < destination * rowStride + 2 * (symbols + 1)) := by
    unfold address rowStride
    omega
  rw [unchanged _ outLow, unchanged _ outHigh]

def readRows (memory : Memory) (slots symbols : Nat) : List Row :=
  (List.range slots).map (fun slot => readRow memory slot symbols)

@[simp] theorem readRows_length (memory : Memory) (slots symbols : Nat) :
    (readRows memory slots symbols).length = slots := by
  simp [readRows]

theorem readRows_at (memory : Memory) (slots symbols slot : Nat) (bound : slot < slots) :
    (readRows memory slots symbols)[slot]? = some (readRow memory slot symbols) := by
  simp [readRows, List.getElem?_range bound]

theorem readRows_write (before after : Memory) (slots symbols destination : Nat)
    (columns : symbols ≤ 64) (destinationBound : destination < slots)
    (unchanged : ∀ cell,
      ¬ (destination * rowStride ≤ cell ∧ cell < destination * rowStride + 2 * (symbols + 1)) →
      after cell = before cell) :
    readRows after slots symbols =
      (readRows before slots symbols).set destination (readRow after destination symbols) := by
  apply List.ext_getElem?
  intro slot
  by_cases same : destination = slot
  · subst slot
    rw [List.getElem?_set_self (by simpa using destinationBound),
      readRows_at _ _ _ _ destinationBound]
  · rw [List.getElem?_set_ne same]
    by_cases inside : slot < slots
    · rw [readRows_at _ _ _ _ inside, readRows_at _ _ _ _ inside,
        readRow_unchanged before after destination slot symbols columns (Ne.symm same) unchanged]
    · have missing (memory : Memory) : (readRows memory slots symbols)[slot]? = none :=
        List.getElem?_eq_none_iff.mpr (by simpa using Nat.le_of_not_gt inside)
      rw [missing, missing]

structure Inputs where
  premises : Memory
  count : Nat
  goal : Memory
  goalSlot : Nat
  symbols : Nat

def Inputs.premiseRows (input : Inputs) : List Row :=
  readRows input.premises input.count input.symbols

def Inputs.goalRow (input : Inputs) : Row :=
  readRow input.goal input.goalSlot input.symbols

def executeStep (input : Inputs) (rows : Memory) (destination : Nat) (step : Step) : Option Memory :=
  if destination ≥ arenaRows then none
  else
    match step with
    | .premise index =>
      if index ≥ input.count then none
      else normalize (copyRow rows input.premises destination index input.symbols)
        destination input.symbols
    | .canonicalPremise index =>
      if index ≥ input.count then none
      else some (copyRow rows input.premises destination index input.symbols)
    | .negatedGoal => negateGoal (copyRow rows input.goal destination input.goalSlot input.symbols)
        destination input.symbols
    | .combine left right leftWeight rightWeight =>
      if left ≥ arenaRows ∨ right ≥ arenaRows then none
      else combine rows destination left right input.symbols leftWeight rightWeight

theorem copyRow_unchanged (memory input : Memory) (destination source symbols cell : Nat)
    (outside : ¬ (destination * rowStride ≤ cell ∧ cell < destination * rowStride + 2 * (symbols + 1))) :
    copyRow memory input destination source symbols cell = memory cell := by
  unfold copyRow
  rw [writePrefix_read, if_neg outside]

theorem executeStep_transition (input : Inputs) (rows : Memory) (destination : Nat) (step : Step)
    (columns : input.symbols ≤ 64) {after : Memory}
    (success : executeStep input rows destination step = some after) :
    destination < arenaRows ∧
    step.derive input.premiseRows input.goalRow (readRows rows arenaRows input.symbols) =
      some (readRow after destination input.symbols) ∧
    (∀ cell, ¬ (destination * rowStride ≤ cell ∧ cell < destination * rowStride + 2 * (input.symbols + 1)) →
      after cell = rows cell) := by
  by_cases outside : destination ≥ arenaRows
  · simp [executeStep, outside] at success
  ·
    have destinationBound : destination < arenaRows := by omega
    refine ⟨destinationBound, ?_⟩
    cases step with
    | premise index =>
      by_cases outOfRange : index ≥ input.count
      · simp [executeStep, outside, outOfRange] at success
      · have normalized : normalize (copyRow rows input.premises destination index input.symbols)
            destination input.symbols = some after := by
          simpa [executeStep, outside, outOfRange] using success
        obtain ⟨derived, untouched⟩ := normalize_refines _ _ _ columns normalized
        constructor
        · change (readRows input.premises input.count input.symbols)[index]?.map Row.normalize = _
          rw [readRows_at _ _ _ _ (by omega), derived, copyRow_readRow]
          rfl
        · intro cell outside
          rw [untouched _ outside, copyRow_unchanged _ _ _ _ _ _ outside]
    | canonicalPremise index =>
      by_cases outOfRange : index ≥ input.count
      · simp [executeStep, outside, outOfRange] at success
      · have copied : copyRow rows input.premises destination index input.symbols = after := by
          simpa [executeStep, outside, outOfRange] using success
        subst after
        constructor
        · change (readRows input.premises input.count input.symbols)[index]? = _
          rw [readRows_at _ _ _ _ (by omega), copyRow_readRow]
        · exact fun _ outside => copyRow_unchanged _ _ _ _ _ _ outside
    | negatedGoal =>
      have negated : negateGoal (copyRow rows input.goal destination input.goalSlot input.symbols)
          destination input.symbols = some after := by
        simpa [executeStep, outside] using success
      obtain ⟨derived, untouched⟩ := negateGoal_refines _ _ _ columns negated
      rw [copyRow_readRow] at derived
      exact ⟨derived, fun cell outside => (untouched cell outside).trans
        (copyRow_unchanged _ _ _ _ _ _ outside)⟩
    | combine left right leftWeight rightWeight =>
      by_cases parents : left ≥ arenaRows ∨ right ≥ arenaRows
      · simp [executeStep, outside, parents] at success
      · have combined : combine rows destination left right input.symbols leftWeight rightWeight =
            some after := by simpa [executeStep, outside, parents] using success
        obtain ⟨derived, untouched⟩ := combine_refines rows destination left right input.symbols
          leftWeight rightWeight columns combined
        constructor
        · simp only [Step.derive]
          rw [readRows_at _ _ _ _ (by omega), readRows_at _ _ _ _ (by omega)]
          exact derived
        · exact untouched

theorem executeStep_refines (input : Inputs) (rows : Memory) (destination : Nat) (step : Step)
    (columns : input.symbols ≤ 64) {after : Memory}
    (success : executeStep input rows destination step = some after) :
    destination < arenaRows ∧
    step.derive input.premiseRows input.goalRow (readRows rows arenaRows input.symbols) =
      some (readRow after destination input.symbols) ∧
    readRows after arenaRows input.symbols =
      (Destination.slot destination).write (readRows rows arenaRows input.symbols)
        (readRow after destination input.symbols) := by
  obtain ⟨inside, derived, unchanged⟩ := executeStep_transition input rows destination step columns success
  exact ⟨inside, derived, readRows_write rows after arenaRows input.symbols destination
    columns inside unchanged⟩

theorem executeStep_preserves_flags (input : Inputs) (rows : Memory) (destination : Nat) (step : Step)
    (columns : input.symbols ≤ 64) {after : Memory}
    (success : executeStep input rows destination step = some after) (slot : Nat) :
    after (flagBase + slot) = rows (flagBase + slot) := by
  obtain ⟨inside, _, unchanged⟩ := executeStep_transition input rows destination step columns success
  apply unchanged
  simp only [flagBase, arenaRows, rowStride] at *
  omega

def constantNegative (rows : Memory) (slot symbols : Nat) : Bool :=
  ((List.range symbols).all fun symbol =>
    let pair := readPair rows slot (symbol + 1)
    decide (pair.low = 0 ∧ pair.high = 0)) &&
  decide (readPair rows slot 0).negative

theorem constantNegative_refines (rows : Memory) (slot symbols : Nat) :
    constantNegative rows slot symbols = contradiction (readRow rows slot symbols) := by
  have zero (symbol : Nat) :
      decide ((readPair rows slot (symbol + 1)).low = 0 ∧ (readPair rows slot (symbol + 1)).high = 0) =
      ((readPair rows slot (symbol + 1)).signed == 0) := by
    by_cases isZero : (readPair rows slot (symbol + 1)).signed = 0 <;>
      simp [(readPair rows slot (symbol + 1)).zero_iff (readPair_fits ..), isZero]
  simp only [constantNegative, contradiction, readRow, List.all_map, Function.comp_def,
    (readPair rows slot 0).negative_iff (readPair_fits ..), zero]
  apply Bool.and_comm

-- The count pass and the two replay loops share this packed UInt32 array.
-- A nonzero high half stores the row index plus one.
abbrev References := Nat → Nat

structure Arena where
  rows : Memory
  references : References

def referenceRadix : Nat := 65536
def maxSteps : Nat := 16641

def updateReference (references : References) (step value : Nat) : References :=
  fun index => if index = step then value else references index

def decodeSlot (word : Nat) : Option Nat :=
  let high := word / referenceRadix
  if 0 < high ∧ high ≤ arenaRows then some (high - 1) else none

theorem decodeSlot_bound {word slot : Nat} (decoded : decodeSlot word = some slot) :
    slot < arenaRows := by
  by_cases valid : 0 < word / referenceRadix ∧ word / referenceRadix ≤ arenaRows
  · have same : word / referenceRadix - 1 = slot := by simpa [decodeSlot, valid] using decoded
    omega
  · simp only [decodeSlot, if_neg valid] at decoded
    contradiction

theorem decodeSlot_packed (slot count : Nat) (slotBound : slot < arenaRows)
    (countBound : count ≤ 2 * maxSteps) :
    decodeSlot (referenceRadix * (slot + 1) + count) = some slot := by
  have high : (referenceRadix * (slot + 1) + count) / referenceRadix = slot + 1 := by
    simp only [referenceRadix, maxSteps] at *
    omega
  simp [decodeSlot, high, Nat.succ_le_of_lt slotBound]

def openSlot (rows : Memory) : Option Nat :=
  (List.range arenaRows).find? (fun slot => decide (rows (flagBase + slot) = zeroWord))

set_option maxRecDepth 4096 in
theorem openSlot_bound {rows : Memory} {slot : Nat} (opened : openSlot rows = some slot) :
    slot < arenaRows :=
  List.mem_range.mp (List.mem_of_find?_eq_some opened)

def release (arena : Arena) (step : Nat) : Option Arena := do
  let word := arena.references step
  if word = 0 then none
  else
    let next := word - 1
    let references := updateReference arena.references step next
    if next % referenceRadix = 0 then
      let slot ← decodeSlot next
      return ⟨writeWord arena.rows (flagBase + slot) zeroWord, references⟩
    else return ⟨arena.rows, references⟩

def save (arena : Arena) (index slot : Nat) : Option Arena :=
  let count := arena.references index
  if count = 0 then some arena
  else
    let packed := count + referenceRadix * (slot + 1)
    if packed < 2 ^ 32 ∧ slot < arenaRows then
      some ⟨writeWord arena.rows (flagBase + slot) oneWord,
        updateReference arena.references index packed⟩
    else none

theorem flags_preserve (rows : Memory) (flagSlot symbols : Nat) (flag : Word)
    (columns : symbols ≤ 64) :
    readRows (writeWord rows (flagBase + flagSlot) flag) arenaRows symbols =
      readRows rows arenaRows symbols := by
  unfold readRows
  apply List.map_congr_left
  intro slot member
  have inside := List.mem_range.mp member
  change readRow (writeWord rows (flagBase + flagSlot) flag) slot symbols =
    rowFrom symbols (fun column => (readPair rows slot column).signed)
  apply readRow_eq_of_columns
  intro column active
  rw [flagWrite_readPair _ _ _ _ _ inside (by omega)]

theorem release_preserves_rows (arena after : Arena) (step symbols : Nat) (columns : symbols ≤ 64)
    (success : release arena step = some after) :
    readRows after.rows arenaRows symbols = readRows arena.rows arenaRows symbols := by
  by_cases zero : arena.references step = 0
  · simp [release, zero] at success
  ·
    by_cases empty : (arena.references step - 1) % referenceRadix = 0
    · cases decoded : decodeSlot (arena.references step - 1) with
      | none => simp [release, zero, empty, decoded] at success
      | some slot =>
        simp [release, zero, empty, decoded] at success
        subst after
        exact flags_preserve _ _ _ _ columns
    · simp [release, zero, empty] at success
      subst after
      rfl

theorem save_preserves_rows (arena after : Arena) (index slot symbols : Nat) (columns : symbols ≤ 64)
    (success : save arena index slot = some after) :
    readRows after.rows arenaRows symbols = readRows arena.rows arenaRows symbols := by
  by_cases empty : arena.references index = 0
  · have same : arena = after := by simpa [save, empty] using success
    subst after
    rfl
  · by_cases fits : arena.references index + referenceRadix * (slot + 1) < 2 ^ 32 ∧ slot < arenaRows
    · simp [save, empty, fits] at success
      subst after
      exact flags_preserve _ _ _ _ columns
    · simp [save, empty, fits] at success

inductive Command where
  | premise (index : Nat) (canonical : Bool)
  | goal
  | weighted (left right : Nat) (leftWeight rightWeight : Int)
  | pivot (left right column : Nat)

def Command.parents (command : Command) : Option (Nat × Nat) :=
  match command with
  | .weighted left right .. | .pivot left right .. => some (left, right)
  | _ => none

def Command.uses (command : Command) (index : Nat) : Nat :=
  match command.parents with
  | none => 0
  | some (left, right) => (if left = index then 1 else 0) + (if right = index then 1 else 0)

-- The reference-counting passes increment for both operands, including a
-- command with the same parent twice.
def countUses (commands : List Command) (index : Nat) : Nat :=
  commands.foldl (fun count command => count + command.uses index) 0

theorem countUses_bound (commands : List Command) (index : Nat) :
    countUses commands index ≤ 2 * commands.length := by
  have one (command : Command) : command.uses index ≤ 2 := by
    unfold Command.uses
    cases parent : command.parents with
    | none => simp
    | some parents =>
      obtain ⟨left, right⟩ := parents
      by_cases a : left = index <;> by_cases b : right = index <;> simp [a, b]
  have bound (steps : List Command) (count : Nat) :
      steps.foldl (fun total command => total + command.uses index) count ≤
        count + 2 * steps.length := by
    induction steps generalizing count with
    | nil => simp
    | cons command steps ih =>
      simp only [List.foldl_cons, List.length_cons]
      have first := one command
      have rest := ih (count + command.uses index)
      omega
  simpa [countUses] using bound commands 0

def wellOrdered : Nat → List Command → Bool
  | _, [] => true
  | index, command :: rest =>
    (match command.parents with
    | none => true
    | some (left, right) => decide (left < index ∧ right < index)) &&
      wellOrdered (index + 1) rest

def positiveQuotient (value divisor : ProofInteger.Words) : Option ProofInteger.Words := do
  let (quotient, remainder) ← ProofInteger.magnitudeDivide value divisor
  if quotient.pair.negative ∨ remainder.toNat ≠ 0 then none else some quotient

def pivotWeights (positive negative : ProofInteger.Words) : Option (Int × Int) := do
  if positive.toInt ≤ 0 ∨ 0 ≤ negative.toInt then none
  else
    let magnitude := ProofInteger.magnitude negative
    let divisor := ProofInteger.magnitudeGcd positive magnitude
    let left ← positiveQuotient magnitude divisor
    let right ← positiveQuotient positive divisor
    return (left.toInt, right.toInt)

def routedStep (input : Inputs) (arena : Arena) (command : Command) : Option Step := do
  match command with
  | .premise index canonical =>
    return if canonical then .canonicalPremise index else .premise index
  | .goal => return .negatedGoal
  | .weighted left right leftWeight rightWeight =>
    let leftSlot ← decodeSlot (arena.references left)
    let rightSlot ← decodeSlot (arena.references right)
    return .combine leftSlot rightSlot leftWeight rightWeight
  | .pivot left right column =>
    if column = 0 ∨ column > input.symbols then none
    else
      let leftSlot ← decodeSlot (arena.references left)
      let rightSlot ← decodeSlot (arena.references right)
      let (leftWeight, rightWeight) ←
        pivotWeights (readWords arena.rows leftSlot column) (readWords arena.rows rightSlot column)
      return .combine leftSlot rightSlot leftWeight rightWeight

def releaseParents (arena : Arena) (command : Command) : Option Arena := do
  match command.parents with
  | none => return arena
  | some (left, right) =>
    let afterLeft ← release arena left
    release afterLeft right

theorem releaseParents_preserves (arena after : Arena) (command : Command) (symbols : Nat)
    (columns : symbols ≤ 64) (success : releaseParents arena command = some after) :
    readRows after.rows arenaRows symbols = readRows arena.rows arenaRows symbols := by
  cases parents : command.parents with
  | none =>
    have same : arena = after := by simpa [releaseParents, parents] using success
    subst after
    rfl
  | some pair =>
    obtain ⟨left, right⟩ := pair
    cases released : release arena left with
    | none => simp [releaseParents, parents, released] at success
    | some afterLeft =>
      have last : release afterLeft right = some after := by
        simpa [releaseParents, parents, released] using success
      exact (release_preserves_rows _ _ _ _ columns last).trans
        (release_preserves_rows _ _ _ _ columns released)

structure Completed where
  slot : Nat
  step : Step
  arena : Arena

def process (input : Inputs) (arena : Arena) (command : Command) : Option Completed := do
  let destination ← openSlot arena.rows
  let step ← routedStep input arena command
  let rows ← executeStep input arena.rows destination step
  let after ← releaseParents ⟨rows, arena.references⟩ command
  return ⟨destination, step, after⟩

theorem process_refines (input : Inputs) (arena : Arena) (command : Command)
    (columns : input.symbols ≤ 64) {completed : Completed}
    (success : process input arena command = some completed) :
    completed.step.derive input.premiseRows input.goalRow (readRows arena.rows arenaRows input.symbols) =
      some (readRow completed.arena.rows completed.slot input.symbols) ∧
    readRows completed.arena.rows arenaRows input.symbols =
      (Destination.slot completed.slot).write (readRows arena.rows arenaRows input.symbols)
        (readRow completed.arena.rows completed.slot input.symbols) := by
  cases opened : openSlot arena.rows with
  | none => simp [process, opened] at success
  | some destination =>
    cases routed : routedStep input arena command with
    | none => simp [process, opened, routed] at success
    | some step =>
      cases written : executeStep input arena.rows destination step with
      | none => simp [process, opened, routed, written] at success
      | some rows =>
        cases released : releaseParents ⟨rows, arena.references⟩ command with
        | none => simp [process, opened, routed, written, released] at success
        | some after =>
          have same : Completed.mk destination step after = completed := by
            simpa [process, opened, routed, written, released] using success
          subst completed
          obtain ⟨inside, derived, exactWrite⟩ := executeStep_refines input arena.rows destination step
            columns written
          have unchanged := releaseParents_preserves _ _ command input.symbols columns released
          have preserved : readRow after.rows destination input.symbols =
              readRow rows destination input.symbols := by
            have row := congrArg (fun values : List Row => values[destination]?) unchanged
            change (readRows after.rows arenaRows input.symbols)[destination]? =
              (readRows rows arenaRows input.symbols)[destination]? at row
            rw [readRows_at _ _ _ _ inside, readRows_at _ _ _ _ inside] at row
            exact Option.some.inj row
          constructor
          · simpa [preserved] using derived
          · simpa [preserved, unchanged] using exactWrite

def runPhysical (input : Inputs) (index : Nat) (arena : Arena) :
    List Command → Option Bool
  | [] => none
  | command :: remaining => do
    let completed ← process input arena command
    match remaining with
    | [] => return constantNegative completed.arena.rows completed.slot input.symbols
    | _ :: _ =>
      let next ← save completed.arena index completed.slot
      runPhysical input (index + 1) next remaining

theorem runPhysical_refines (input : Inputs) (index : Nat) (arena : Arena)
    (columns : input.symbols ≤ 64) (commands : List Command) {answer : Bool}
    (success : runPhysical input index arena commands = some answer) :
    ∃ trace final,
      AffineReplay.run input.premiseRows input.goalRow (readRows arena.rows arenaRows input.symbols)
        trace = some final ∧ answer = contradiction final := by
  induction commands generalizing index arena with
  | nil => simp [runPhysical] at success
  | cons command remaining ih =>
    cases processed : process input arena command with
    | none => simp [runPhysical, processed] at success
    | some completed =>
      obtain ⟨derived, replaced⟩ := process_refines input arena command columns processed
      let first : Instruction := ⟨completed.step, .slot completed.slot⟩
      let row := readRow completed.arena.rows completed.slot input.symbols
      cases remaining with
      | nil =>
        refine ⟨[first], row, ?_, ?_⟩
        · simp [first, AffineReplay.run, derived, row]
        · have result : constantNegative completed.arena.rows completed.slot input.symbols = answer := by
            simpa [runPhysical, processed] using success
          rw [← result, constantNegative_refines]
      | cons next rest =>
        cases stored : save completed.arena index completed.slot with
        | none => simp [runPhysical, processed, stored] at success
        | some after =>
          have restSuccess : runPhysical input (index + 1) after (next :: rest) = some answer := by
            simpa only [runPhysical, processed, stored, Option.bind_some, bind, Option.bind] using success
          obtain ⟨tailTrace, final, result, negative⟩ := ih (index + 1) after restSuccess
          have saved := save_preserves_rows completed.arena after index completed.slot
            input.symbols columns stored
          rw [saved, replaced] at result
          refine ⟨first :: tailTrace, final, ?_, negative⟩
          cases tailTrace with
          | nil => simp [AffineReplay.run] at result
          | cons instruction instructions =>
            simpa [first, AffineReplay.run, derived, row] using result

def zeroMemory : Memory := fun _ => zeroWord

theorem zeroRow_holds (symbols slot : Nat) (value : Valuation) :
    (readRow zeroMemory slot symbols).holds value := by
  have zero : (WordPair.mk 0 0).signed = 0 := by decide
  have coefficients (columns : List Nat) (valuation : Valuation) :
      evaluateCoefficients (columns.map (fun _ => 0)) valuation = 0 := by
    induction columns generalizing valuation with
    | nil => rfl
    | cons _ _ ih => simp [evaluateCoefficients, ih]
  unfold Row.holds Row.evaluate
  simp only [readRow, readPair, zeroMemory, zeroWord, zero, coefficients]
  decide

def initialized (commands : List Command) : Arena :=
  ⟨zeroMemory, countUses commands⟩

def replay (input : Inputs) (commands : List Command) : Bool :=
  if input.count ≤ 256 ∧ input.symbols ≤ 64 ∧ commands.length ≤ maxSteps ∧ wellOrdered 0 commands then
    runPhysical input 0 (initialized commands) commands == some true
  else false

theorem replay_sound {input : Inputs} {commands : List Command} (accepted : replay input commands = true) :
    ∀ value, (∀ premise ∈ input.premiseRows, premise.holds value) → input.goalRow.holds value := by
  unfold replay at accepted
  split at accepted
  next limits =>
    have success : runPhysical input 0 (initialized commands) commands = some true :=
      beq_iff_eq.mp accepted
    obtain ⟨trace, final, result, negative⟩ :=
      runPhysical_refines input 0 (initialized commands) limits.2.1 commands success
    change AffineReplay.run input.premiseRows input.goalRow
      (readRows zeroMemory arenaRows input.symbols) trace = some final at result
    have checked : accepts input.premiseRows input.goalRow
        (readRows zeroMemory arenaRows input.symbols) trace = true := by
      unfold accepts
      rw [result]
      exact negative.symm
    apply accepts_sound checked
    intro row member value
    unfold readRows at member
    obtain ⟨slot, _, rfl⟩ := List.mem_map.mp member
    exact zeroRow_holds _ slot value
  next => contradiction

theorem replayCanonical_sound {input : Inputs} {premises : List Row} {goal : Row}
    {commands : List Command}
    (origin : ∀ row ∈ input.premiseRows, ∃ source ∈ premises, row = source.normalize)
    (goalOrigin : input.goalRow = goal.normalize)
    (accepted : replay input commands = true) :
    ∀ value, (∀ premise ∈ premises, premise.holds value) → goal.holds value := by
  apply canonical_goal_sound origin
  rw [← goalOrigin]
  exact replay_sound accepted

end Truss.ReplayArena
