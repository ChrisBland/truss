import Std.Tactic

namespace Truss.AffineReplay

abbrev Valuation := Nat → Int

structure Row where
  constant : Int
  coefficients : List Int
  deriving DecidableEq

def evaluateCoefficients : List Int → Valuation → Int
  | [], _ => 0
  | coefficient :: rest, value =>
    coefficient * value 0 + evaluateCoefficients rest (fun index => value (index + 1))

private theorem evaluate_zero_tail (count : Nat) (value : Valuation) :
    evaluateCoefficients (List.replicate count 0) value = 0 := by
  induction count generalizing value with
  | zero => rfl
  | succ count ih => simp [List.replicate_succ, evaluateCoefficients, ih]

theorem evaluate_padding (coefficients : List Int) (count : Nat) (value : Valuation) :
    evaluateCoefficients (coefficients ++ List.replicate count 0) value =
      evaluateCoefficients coefficients value := by
  induction coefficients generalizing value with
  | nil => simpa [evaluateCoefficients] using evaluate_zero_tail count value
  | cons coefficient rest ih => simp [evaluateCoefficients, ih]

def Row.evaluate (row : Row) (value : Valuation) : Int :=
  row.constant + evaluateCoefficients row.coefficients value

def Row.holds (row : Row) (value : Valuation) : Prop :=
  0 ≤ row.evaluate value

def Row.scale (row : Row) (weight : Int) : Row :=
  ⟨weight * row.constant, row.coefficients.map (weight * ·)⟩

def addCoefficients : List Int → List Int → List Int
  | [], right => right
  | left, [] => left
  | a :: left, b :: right => (a + b) :: addCoefficients left right

def Row.add (left right : Row) : Row :=
  ⟨left.constant + right.constant, addCoefficients left.coefficients right.coefficients⟩

def Row.negated (row : Row) : Row :=
  ⟨-1 - row.constant, row.coefficients.map (- ·)⟩

private theorem evaluate_map_scale (coefficients : List Int) (weight : Int) (value : Valuation) :
    evaluateCoefficients (coefficients.map (weight * ·)) value =
      weight * evaluateCoefficients coefficients value := by
  induction coefficients generalizing value with
  | nil => simp [evaluateCoefficients]
  | cons coefficient rest ih =>
    simp [evaluateCoefficients, ih, Int.mul_add, Int.mul_assoc]

theorem Row.evaluate_scale (row : Row) (weight : Int) (value : Valuation) :
    (row.scale weight).evaluate value = weight * row.evaluate value := by
  simp [Row.scale, Row.evaluate, evaluate_map_scale, Int.mul_add]

private theorem evaluate_coefficients_add (left right : List Int) (value : Valuation) :
    evaluateCoefficients (addCoefficients left right) value =
      evaluateCoefficients left value + evaluateCoefficients right value := by
  induction left generalizing right value with
  | nil => simp [addCoefficients, evaluateCoefficients]
  | cons a left ih =>
    cases right with
    | nil => simp [addCoefficients, evaluateCoefficients]
    | cons b right =>
      simp [addCoefficients, evaluateCoefficients, ih, Int.add_mul]
      omega

theorem Row.evaluate_add (left right : Row) (value : Valuation) :
    (left.add right).evaluate value = left.evaluate value + right.evaluate value := by
  simp only [Row.add, Row.evaluate]
  rw [evaluate_coefficients_add]
  omega

private theorem evaluate_map_neg (coefficients : List Int) (value : Valuation) :
    evaluateCoefficients (coefficients.map (- ·)) value =
      - evaluateCoefficients coefficients value := by
  simpa using evaluate_map_scale coefficients (-1) value

theorem Row.negated_holds (row : Row) (value : Valuation) :
    row.negated.holds value ↔ ¬ row.holds value := by
  simp [Row.holds, Row.negated, Row.evaluate, evaluate_map_neg]
  omega

-- Shared affine path pruning compares the unnormalized mathematical rows.
theorem Row.holds_of_stronger (premise goal : Row) (value : Valuation)
    (coefficients : premise.coefficients = goal.coefficients)
    (constantOrder : premise.constant ≤ goal.constant)
    (established : premise.holds value) : goal.holds value := by
  simp only [Row.holds, Row.evaluate, coefficients] at established ⊢
  omega

theorem Row.not_holds_of_stronger_complement (premise branch : Row) (value : Valuation)
    (coefficients : premise.coefficients = branch.negated.coefficients)
    (constantOrder : premise.constant ≤ branch.negated.constant)
    (established : premise.holds value) : ¬ branch.holds value := by
  exact (branch.negated_holds value).mp
    (Row.holds_of_stronger premise branch.negated value coefficients constantOrder established)

-- The replay implementations skip zero, one, and the unrepresentable positive
-- divisor 2^127. The magnitude gcd is taken only over variable coefficients.
def magnitudeGcd : List Int → Nat
  | [] => 0
  | coefficient :: rest => Nat.gcd coefficient.natAbs (magnitudeGcd rest)

theorem magnitudeGcd_foldl (coefficients : List Int) (initial : Nat) :
    coefficients.foldl (fun divisor coefficient => Nat.gcd divisor coefficient.natAbs) initial =
      Nat.gcd initial (magnitudeGcd coefficients) := by
  induction coefficients generalizing initial with
  | nil => simp [magnitudeGcd]
  | cons coefficient rest ih =>
    simp [magnitudeGcd, ih, Nat.gcd_assoc]

def signedLimit : Int := 2 ^ (127 : Nat)

def Row.normalize (row : Row) : Row :=
  let divisor : Int := magnitudeGcd row.coefficients
  if 1 < divisor ∧ divisor < signedLimit then
    ⟨row.constant / divisor, row.coefficients.map (· / divisor)⟩
  else row

private theorem magnitudeGcd_dvd (coefficients : List Int) :
    ∀ coefficient ∈ coefficients, (magnitudeGcd coefficients : Int) ∣ coefficient := by
  induction coefficients with
  | nil => simp
  | cons first rest ih =>
    intro coefficient membership
    simp only [List.mem_cons] at membership
    rcases membership with same | member
    · rw [same]
      apply Int.natAbs_dvd_natAbs.mp
      simpa [magnitudeGcd] using Nat.gcd_dvd_left first.natAbs (magnitudeGcd rest)
    · exact Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)) (ih coefficient member)

theorem truncation_exact (coefficients : List Int) {coefficient : Int}
    (member : coefficient ∈ coefficients) :
    let divisor : Int := magnitudeGcd coefficients
    coefficient.tdiv divisor = coefficient / divisor :=
  Int.tdiv_eq_ediv_of_dvd (magnitudeGcd_dvd coefficients coefficient member)

private theorem evaluate_exact_division (coefficients : List Int) (value : Valuation) (divisor : Int)
    (exact : ∀ coefficient ∈ coefficients, divisor ∣ coefficient) :
    divisor * evaluateCoefficients (coefficients.map (· / divisor)) value =
      evaluateCoefficients coefficients value := by
  induction coefficients generalizing value with
  | nil => simp [evaluateCoefficients]
  | cons first rest ih =>
    simp [evaluateCoefficients, Int.mul_add, ← Int.mul_assoc]
    rw [Int.mul_ediv_cancel_of_dvd (exact first (List.mem_cons_self ..))]
    rw [ih _ (fun coefficient member => exact coefficient (List.mem_cons_of_mem first member))]

theorem Row.normalize_holds (row : Row) (value : Valuation) :
    row.normalize.holds value ↔ row.holds value := by
  let divisor : Int := magnitudeGcd row.coefficients
  change (if 1 < divisor ∧ divisor < signedLimit then
    Row.mk (row.constant / divisor) (row.coefficients.map (· / divisor)) else row).holds value ↔ _
  split
  next range =>
    have positive : 0 < divisor := by omega
    have equation :
        divisor * (Row.mk (row.constant / divisor) (row.coefficients.map (· / divisor))).evaluate value
            + row.constant % divisor = row.evaluate value := by
      simp only [Row.evaluate, Int.mul_add]
      rw [evaluate_exact_division _ _ _ (magnitudeGcd_dvd row.coefficients)]
      rw [Int.mul_ediv_self]
      omega
    have remLower := Int.emod_nonneg row.constant (by omega : divisor ≠ 0)
    have remUpper := Int.emod_lt_of_pos row.constant positive
    simp only [Row.holds]
    constructor
    · intro nonnegative
      have product := Int.mul_nonneg (Int.le_of_lt positive) nonnegative
      omega
    · intro original
      let normalized := (Row.mk (row.constant / divisor)
        (row.coefficients.map (· / divisor))).evaluate value
      change 0 ≤ normalized
      change divisor * normalized + row.constant % divisor = row.evaluate value at equation
      by_cases nonnegative : 0 ≤ normalized
      · exact nonnegative
      · have product := Int.mul_le_mul_of_nonneg_left
          (show normalized ≤ -1 by omega) (Int.le_of_lt positive)
        simp only [Int.mul_neg, Int.mul_one] at product
        omega
  next => exact Iff.rfl

def Row.representable (row : Row) : Bool :=
  let fits (value : Int) := decide (-signedLimit ≤ value ∧ value < signedLimit)
  fits row.constant && row.coefficients.all fits

def checked (row : Row) : Option Row :=
  if row.representable then some row else none

private theorem checked_exact {input output : Row} (accepted : checked input = some output) :
    input = output := by
  unfold checked at accepted
  split at accepted <;> simp_all

def premiseRow (premises : List Row) (index : Nat) : Option Row :=
  (premises[index]?).map Row.normalize

def negatedGoalRow (goal : Row) : Option Row :=
  (checked goal.normalize.negated).map Row.normalize

def combineRows (left right : Row) (leftWeight rightWeight : Int) : Option Row := do
  if leftWeight ≤ 0 ∨ rightWeight ≤ 0 then none
  else
    let left ← checked (left.scale leftWeight)
    let right ← checked (right.scale rightWeight)
    (checked (left.add right)).map Row.normalize

private theorem premiseRow_holds {premises : List Row} {index : Nat} {row : Row} {value : Valuation}
    (accepted : premiseRow premises index = some row)
    (satisfied : ∀ premise ∈ premises, premise.holds value) :
    row.holds value := by
  unfold premiseRow at accepted
  cases found : premises[index]? with
  | none => simp [found] at accepted
  | some premise =>
    simp [found] at accepted
    rw [← accepted, Row.normalize_holds]
    exact satisfied premise (List.mem_of_getElem? found)

private theorem negatedGoalRow_holds {goal row : Row} {value : Valuation}
    (accepted : negatedGoalRow goal = some row) (falseGoal : ¬ goal.holds value) :
    row.holds value := by
  unfold negatedGoalRow at accepted
  cases result : checked goal.normalize.negated with
  | none => simp [result] at accepted
  | some negated =>
    simp [result] at accepted
    rw [← accepted, ← checked_exact result, Row.normalize_holds, Row.negated_holds, Row.normalize_holds]
    exact falseGoal

private theorem combineRows_holds {left right row : Row} {leftWeight rightWeight : Int}
    {value : Valuation} (accepted : combineRows left right leftWeight rightWeight = some row)
    (leftHolds : left.holds value) (rightHolds : right.holds value) :
    row.holds value := by
  unfold combineRows at accepted
  split at accepted
  next => contradiction
  next positive =>
    cases leftChecked : checked (left.scale leftWeight) with
    | none => simp [leftChecked] at accepted
    | some scaledLeft =>
      cases rightChecked : checked (right.scale rightWeight) with
      | none => simp [leftChecked, rightChecked] at accepted
      | some scaledRight =>
        cases sumChecked : checked (scaledLeft.add scaledRight) with
        | none => simp [leftChecked, rightChecked, sumChecked] at accepted
        | some sum =>
          simp [leftChecked, rightChecked, sumChecked] at accepted
          rw [← accepted, Row.normalize_holds, ← checked_exact sumChecked,
            ← checked_exact leftChecked, ← checked_exact rightChecked]
          simp only [Row.holds, Row.evaluate_add, Row.evaluate_scale] at *
          exact Int.add_nonneg
            (Int.mul_nonneg (by omega) leftHolds) (Int.mul_nonneg (by omega) rightHolds)

def contradiction (row : Row) : Bool :=
  decide (row.constant < 0) && row.coefficients.all (· == 0)

private theorem evaluate_zero_coefficients {coefficients : List Int} (value : Valuation)
    (zeros : coefficients.all (· == 0) = true) : evaluateCoefficients coefficients value = 0 := by
  induction coefficients generalizing value with
  | nil => rfl
  | cons coefficient rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at zeros
    simp [evaluateCoefficients, zeros.1, ih _ zeros.2]

private theorem contradiction_false {row : Row} {value : Valuation}
    (negative : contradiction row = true) : ¬ row.holds value := by
  simp only [contradiction, Bool.and_eq_true, decide_eq_true_eq] at negative
  simp only [Row.holds, Row.evaluate, evaluate_zero_coefficients value negative.2]
  omega

inductive Step where
  | premise (index : Nat)
  | canonicalPremise (index : Nat)
  | negatedGoal
  | combine (left right : Nat) (leftWeight rightWeight : Int)

def Step.derive (step : Step) (premises : List Row) (goal : Row) (rows : List Row) : Option Row :=
  match step with
  | .premise index => premiseRow premises index
  | .canonicalPremise index => premises[index]?
  | .negatedGoal => negatedGoalRow goal
  | .combine left right leftWeight rightWeight => do
    let a ← rows[left]?
    let b ← rows[right]?
    combineRows a b leftWeight rightWeight

private theorem Step.derive_holds {step : Step} {premises rows : List Row} {goal row : Row}
    {value : Valuation} (accepted : step.derive premises goal rows = some row)
    (satisfied : ∀ premise ∈ premises, premise.holds value) (falseGoal : ¬ goal.holds value)
    (established : ∀ derived ∈ rows, derived.holds value) :
    row.holds value := by
  cases step with
  | premise index => exact premiseRow_holds accepted satisfied
  | canonicalPremise index => exact satisfied row (List.mem_of_getElem? accepted)
  | negatedGoal => exact negatedGoalRow_holds accepted falseGoal
  | combine left right leftWeight rightWeight =>
    unfold Step.derive at accepted
    cases leftFound : rows[left]? with
    | none => simp [leftFound] at accepted
    | some a =>
      cases rightFound : rows[right]? with
      | none => simp [leftFound, rightFound] at accepted
      | some b =>
        simp [leftFound, rightFound] at accepted
        exact combineRows_holds accepted
          (established a (List.mem_of_getElem? leftFound))
          (established b (List.mem_of_getElem? rightFound))

-- The bootstrap appends derived rows. The self-hosted compiler overwrites
-- previously allocated slots. Slot liveness and correct ancestry are stronger
-- properties than are needed for the logical implication.
inductive Destination where
  | append
  | slot (index : Nat)

def Destination.write (destination : Destination) (rows : List Row) (row : Row) : List Row :=
  match destination with
  | .append => rows ++ [row]
  | .slot index => rows.set index row

private theorem mem_set_or {α : Type} {rows : List α} {index : Nat} {written found : α}
    (member : found ∈ rows.set index written) : found ∈ rows ∨ found = written := by
  induction rows generalizing index with
  | nil => simp at member
  | cons first rest ih =>
    cases index with
    | zero =>
      simp only [List.set, List.mem_cons] at member
      rcases member with same | tail
      · exact Or.inr same
      · exact Or.inl (List.mem_cons_of_mem first tail)
    | succ index =>
      simp only [List.set, List.mem_cons] at member
      rcases member with same | tail
      · exact Or.inl (same ▸ List.mem_cons_self ..)
      · rcases ih tail with earlier | newest
        · exact Or.inl (List.mem_cons_of_mem first earlier)
        · exact Or.inr newest

private theorem Destination.write_holds {destination : Destination} {rows : List Row} {row : Row}
    {value : Valuation} (established : ∀ prior ∈ rows, prior.holds value)
    (newest : row.holds value) :
    ∀ written ∈ destination.write rows row, written.holds value := by
  intro written member
  have origin : written ∈ rows ∨ written = row := by
    cases destination with
    | append => simpa [Destination.write] using member
    | slot index => exact mem_set_or member
  rcases origin with prior | rfl
  · exact established written prior
  · exact newest

structure Instruction where
  step : Step
  destination : Destination

def run (premises : List Row) (goal : Row) (rows : List Row) :
    List Instruction → Option Row
  | [] => none
  | instruction :: rest => do
    let row ← instruction.step.derive premises goal rows
    match rest with
    | [] => some row
    | _ :: _ => run premises goal (instruction.destination.write rows row) rest

private theorem run_holds {premises rows : List Row} {goal result : Row} {value : Valuation}
    {instructions : List Instruction} (accepted : run premises goal rows instructions = some result)
    (satisfied : ∀ premise ∈ premises, premise.holds value) (falseGoal : ¬ goal.holds value)
    (established : ∀ row ∈ rows, row.holds value) :
    result.holds value := by
  induction instructions generalizing rows with
  | nil => simp [run] at accepted
  | cons instruction rest ih =>
    unfold run at accepted
    cases derived : instruction.step.derive premises goal rows with
    | none => simp [derived] at accepted
    | some row =>
      have holds := Step.derive_holds derived satisfied falseGoal established
      cases rest with
      | nil =>
        have same : row = result := by simpa [derived] using accepted
        exact same ▸ holds
      | cons next rest =>
        exact ih (by simpa [derived] using accepted) (Destination.write_holds established holds)

def accepts (premises : List Row) (goal : Row) (rows : List Row)
    (instructions : List Instruction) : Bool :=
  match run premises goal rows instructions with
  | none => false
  | some final => contradiction final

theorem accepts_sound {premises rows : List Row} {goal : Row} {instructions : List Instruction}
    (accepted : accepts premises goal rows instructions = true)
    (initialized : ∀ row ∈ rows, ∀ value, row.holds value) :
    ∀ value, (∀ premise ∈ premises, premise.holds value) → goal.holds value := by
  intro value satisfied
  by_cases goalTrue : goal.holds value
  · exact goalTrue
  · unfold accepts at accepted
    cases final : run premises goal rows instructions with
    | none => simp [final] at accepted
    | some row =>
      have finalHolds := run_holds final satisfied goalTrue (fun row member => initialized row member value)
      exact False.elim (contradiction_false (by simpa [final] using accepted) finalHolds)

def bootstrapAccepts (premises : List Row) (goal : Row) (steps : List Step) : Bool :=
  accepts premises goal [] (steps.map fun step => ⟨step, .append⟩)

theorem bootstrapAccepts_sound {premises : List Row} {goal : Row} {steps : List Step}
    (accepted : bootstrapAccepts premises goal steps = true) :
    ∀ value, (∀ premise ∈ premises, premise.holds value) → goal.holds value :=
  accepts_sound accepted (by simp)

def arenaAccepts (premises : List Row) (goal : Row) (slots : Nat)
    (instructions : List Instruction) : Bool :=
  accepts premises goal (List.replicate slots ⟨0, []⟩) instructions

theorem arenaAccepts_sound {premises : List Row} {goal : Row} {slots : Nat}
    {instructions : List Instruction} (accepted : arenaAccepts premises goal slots instructions = true) :
    ∀ value, (∀ premise ∈ premises, premise.holds value) → goal.holds value := by
  apply accepts_sound accepted
  intro row member value
  have zero : row = ⟨0, []⟩ := (List.mem_replicate.mp member).2
  simp [zero, Row.holds, Row.evaluate, evaluateCoefficients]

-- A canonical premise can only be an unchanged normalized source row. Its
-- position and the number of duplicate copies retained are immaterial.
theorem canonical_goal_sound {premises canonical : List Row} {goal : Row}
    (origin : ∀ row ∈ canonical, ∃ source ∈ premises, row = Row.normalize source)
    (replay : ∀ value, (∀ row ∈ canonical, row.holds value) → goal.normalize.holds value) :
    ∀ value, (∀ row ∈ premises, row.holds value) → goal.holds value := by
  intro value satisfied
  apply (Row.normalize_holds goal value).mp
  apply replay
  intro row member
  obtain ⟨source, sourceMember, rfl⟩ := origin row member
  exact (Row.normalize_holds source value).mpr (satisfied source sourceMember)

theorem canonical_origin {premises ordered canonical : List Row}
    (sorts : ordered.Perm (premises.map Row.normalize))
    (drops : canonical ⊆ ordered) :
    ∀ row ∈ canonical, ∃ source ∈ premises, row = Row.normalize source := by
  intro row retained
  obtain ⟨source, member, rfl⟩ := List.mem_map.mp (sorts.mem_iff.mp (drops retained))
  exact ⟨source, member, rfl⟩

abbrev Byte := Fin 256

def littleEndian : List Byte → Nat
  | [] => 0
  | byte :: rest => byte.val + 256 * littleEndian rest

theorem littleEndian_range (bytes : List Byte) : littleEndian bytes < 256 ^ bytes.length := by
  induction bytes with
  | nil => decide
  | cons byte rest ih =>
    have byteBound := byte.isLt
    simp only [littleEndian, List.length_cons, Nat.pow_succ]
    omega

def signedWide (bytes : List Byte) : Int :=
  let unsigned : Int := littleEndian bytes
  if unsigned < signedLimit then unsigned else unsigned - 2 * signedLimit

theorem signedWide_range (bytes : List Byte) (width : bytes.length = 16) :
    -signedLimit ≤ signedWide bytes ∧ signedWide bytes < signedLimit := by
  have unsignedBound := littleEndian_range bytes
  rw [width] at unsignedBound
  unfold signedWide
  dsimp
  split <;> simp only [signedLimit] at * <;> omega

def takeBytes (width : Nat) (bytes : List Byte) : Option (List Byte × List Byte) :=
  if width ≤ bytes.length then some (bytes.take width, bytes.drop width) else none

def decodeStep (index : Nat) (bytes : List Byte) : Option (Step × List Byte) :=
  match bytes with
  | 0 :: rest => do
    let (identifier, remaining) ← takeBytes 2 rest
    let premise := littleEndian identifier
    if premise < 256 then some (.premise premise, remaining) else none
  | 1 :: rest => some (.negatedGoal, rest)
  | 2 :: rest => do
    let (leftBytes, rest) ← takeBytes 2 rest
    let (rightBytes, rest) ← takeBytes 2 rest
    let (leftWeightBytes, rest) ← takeBytes 16 rest
    let (rightWeightBytes, rest) ← takeBytes 16 rest
    let left := littleEndian leftBytes
    let right := littleEndian rightBytes
    let leftWeight := signedWide leftWeightBytes
    let rightWeight := signedWide rightWeightBytes
    if left < index ∧ right < index ∧ 0 < leftWeight ∧ 0 < rightWeight then
      some (.combine left right leftWeight rightWeight, rest)
    else none
  | _ => none

def decodeSteps (index : Nat) : Nat → List Byte → Option (List Step)
  | 0, [] => some []
  | 0, _ :: _ => none
  | count + 1, bytes => do
    let (step, rest) ← decodeStep index bytes
    let remaining ← decodeSteps (index + 1) count rest
    some (step :: remaining)

def decodeCertificate (bytes : List Byte) : Option (List Step) := do
  let (header, rest) ← takeBytes 4 bytes
  let count := littleEndian header
  if 0 < count ∧ count ≤ 16641 ∧ count ≤ rest.length then decodeSteps 0 count rest else none

def bootstrapAcceptsBytes (premises : List Row) (goal : Row) (bytes : List Byte) : Bool :=
  match decodeCertificate bytes with
  | none => false
  | some steps => bootstrapAccepts premises goal steps

theorem bootstrapAcceptsBytes_sound {premises : List Row} {goal : Row} {bytes : List Byte}
    (accepted : bootstrapAcceptsBytes premises goal bytes = true) :
    ∀ value, (∀ premise ∈ premises, premise.holds value) → goal.holds value := by
  cases decoded : decodeCertificate bytes with
  | none => simp [bootstrapAcceptsBytes, decoded] at accepted
  | some steps =>
    exact bootstrapAccepts_sound (by simpa [bootstrapAcceptsBytes, decoded] using accepted)

-- Key matching may select any byte string. It is the replay against the
-- supplied canonical rows that establishes the original obligation.
theorem bootstrapCache_sound {premises canonical : List Row} {goal : Row} {bytes : List Byte}
    (origin : ∀ row ∈ canonical, ∃ source ∈ premises, row = Row.normalize source)
    (accepted : bootstrapAcceptsBytes canonical goal.normalize bytes = true) :
    ∀ value, (∀ premise ∈ premises, premise.holds value) → goal.holds value :=
  canonical_goal_sound origin (bootstrapAcceptsBytes_sound accepted)

theorem selfHostedCache_sound {premises canonical : List Row} {goal : Row} {slots : Nat}
    {instructions : List Instruction}
    (origin : ∀ row ∈ canonical, ∃ source ∈ premises, row = Row.normalize source)
    (accepted : arenaAccepts canonical goal.normalize slots instructions = true) :
    ∀ value, (∀ premise ∈ premises, premise.holds value) → goal.holds value :=
  canonical_goal_sound origin (arenaAccepts_sound accepted)

section TrussRepresentation

def wordBase : Int := 2 ^ (64 : Nat)

structure WordPair where
  low : Int
  high : Int

def WordPair.wellFormed (words : WordPair) : Prop :=
  0 ≤ words.low ∧ words.low < wordBase ∧ 0 ≤ words.high ∧ words.high < wordBase

def WordPair.unsigned (words : WordPair) : Int :=
  words.low + wordBase * words.high

abbrev WordPair.negative (words : WordPair) : Prop :=
  wordBase / 2 ≤ words.high

def WordPair.signed (words : WordPair) : Int :=
  if words.negative then words.unsigned - 2 * signedLimit else words.unsigned

theorem WordPair.signed_range (words : WordPair) (fits : words.wellFormed) :
    -signedLimit ≤ words.signed ∧ words.signed < signedLimit := by
  unfold wellFormed at fits
  unfold signed
  split <;> simp only [negative, unsigned, wordBase, signedLimit] at * <;> omega

theorem WordPair.negative_iff (words : WordPair) (fits : words.wellFormed) :
    words.negative ↔ words.signed < 0 := by
  unfold wellFormed at fits
  unfold signed
  split <;> simp only [negative, unsigned, wordBase, signedLimit] at * <;> omega

theorem WordPair.zero_iff (words : WordPair) (fits : words.wellFormed) :
    (words.low = 0 ∧ words.high = 0) ↔ words.signed = 0 := by
  unfold wellFormed at fits
  unfold signed
  split <;> simp only [negative, unsigned, wordBase, signedLimit] at * <;> omega

-- The same carry decomposition used by proof_word_sum in the Truss checker.
def wordSum (left right : Int) : Int × Int :=
  let room := wordBase - 1 - left
  if right > room then (right - room - 1, 1) else (left + right, 0)

theorem wordSum_exact (left right : Int)
    (leftFits : 0 ≤ left ∧ left < wordBase) (rightFits : 0 ≤ right ∧ right < wordBase) :
    let sum := wordSum left right
    0 ≤ sum.1 ∧ sum.1 < wordBase ∧ (sum.2 = 0 ∨ sum.2 = 1) ∧
      sum.1 + wordBase * sum.2 = left + right := by
  dsimp only [wordSum]
  by_cases carry : right > wordBase - 1 - left
  · rw [if_pos carry]
    simp [wordBase] at *
    omega
  · rw [if_neg carry]
    simp [wordBase] at *
    omega

def WordPair.rawAdd (left right : WordPair) : WordPair :=
  let low := wordSum left.low right.low
  let high := wordSum left.high right.high
  let top := wordSum high.1 low.2
  ⟨low.1, top.1⟩

theorem WordPair.rawAdd_exact (left right : WordPair)
    (leftFits : left.wellFormed) (rightFits : right.wellFormed) :
    let result := left.rawAdd right
    result.wellFormed ∧
      ∃ carry : Int, result.unsigned + 2 * signedLimit * carry = left.unsigned + right.unsigned := by
  have low := wordSum_exact left.low right.low ⟨leftFits.1, leftFits.2.1⟩
    ⟨rightFits.1, rightFits.2.1⟩
  have high := wordSum_exact left.high right.high leftFits.2.2 rightFits.2.2
  have carryFits : 0 ≤ (wordSum left.low right.low).2 ∧ (wordSum left.low right.low).2 < wordBase := by
    have carries := low.2.2.1
    simp only [wordBase]
    omega
  have top := wordSum_exact (wordSum left.high right.high).1 (wordSum left.low right.low).2
    ⟨high.1, high.2.1⟩ carryFits
  refine ⟨⟨low.1, low.2.1, top.1, top.2.1⟩,
    (wordSum left.high right.high).2 + (wordSum (wordSum left.high right.high).1
      (wordSum left.low right.low).2).2, ?_⟩
  have lowEquation := low.2.2.2
  have highEquation := high.2.2.2
  have topEquation := top.2.2.2
  simp only [WordPair.rawAdd, WordPair.unsigned, wordBase, signedLimit] at *
  omega

def WordPair.rawNegate (value : WordPair) : WordPair :=
  if value.low = 0 ∧ value.high = 0 then value
  else if value.low = 0 then ⟨0, wordBase - 1 - value.high + 1⟩
  else ⟨wordBase - 1 - value.low + 1, wordBase - 1 - value.high⟩

theorem WordPair.rawNegate_exact (value : WordPair) (fits : value.wellFormed) :
    let result := value.rawNegate
    result.wellFormed ∧ ∃ carry : Int, result.unsigned + value.unsigned = 2 * signedLimit * carry := by
  dsimp only [WordPair.rawNegate]
  by_cases zero : value.low = 0 ∧ value.high = 0
  · rw [if_pos zero]
    refine ⟨fits, 0, ?_⟩
    simp [unsigned, zero.1, zero.2]
  · rw [if_neg zero]
    by_cases lowZero : value.low = 0
    · rw [if_pos lowZero]
      refine ⟨?_, 1, ?_⟩ <;>
        simp only [wellFormed, unsigned, wordBase, signedLimit] at * <;> omega
    · rw [if_neg lowZero]
      refine ⟨?_, 1, ?_⟩ <;>
        simp only [wellFormed, unsigned, wordBase, signedLimit] at * <;> omega

private theorem WordPair.signed_lift (value : WordPair) :
    ∃ lift : Int, value.signed + 2 * signedLimit * lift = value.unsigned := by
  unfold signed
  split
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

private theorem WordPair.rawAdd_signed (left right : WordPair)
    (leftFits : left.wellFormed) (rightFits : right.wellFormed) :
    let result := left.rawAdd right
    result.wellFormed ∧
      ∃ carry : Int, result.signed + 2 * signedLimit * carry = left.signed + right.signed := by
  obtain ⟨fits, carry, equation⟩ := left.rawAdd_exact right leftFits rightFits
  obtain ⟨leftLift, leftEquation⟩ := left.signed_lift
  obtain ⟨rightLift, rightEquation⟩ := right.signed_lift
  obtain ⟨resultLift, resultEquation⟩ := (left.rawAdd right).signed_lift
  refine ⟨fits, carry + resultLift - leftLift - rightLift, ?_⟩
  simp only [signedLimit] at *
  omega

private theorem WordPair.rawNegate_signed (value : WordPair) (fits : value.wellFormed) :
    let result := value.rawNegate
    result.wellFormed ∧ ∃ carry : Int, result.signed + value.signed = 2 * signedLimit * carry := by
  obtain ⟨resultFits, carry, equation⟩ := value.rawNegate_exact fits
  obtain ⟨valueLift, valueEquation⟩ := value.signed_lift
  obtain ⟨resultLift, resultEquation⟩ := value.rawNegate.signed_lift
  refine ⟨resultFits, carry - valueLift - resultLift, ?_⟩
  simp only [signedLimit] at *
  omega

-- The Truss signed operations return a value only when these sign guards hold.
theorem WordPair.checkedAdd_exact (left right : WordPair)
    (leftFits : left.wellFormed) (rightFits : right.wellFormed)
    (guard : (left.negative ↔ right.negative) →
      (left.negative ↔ (left.rawAdd right).negative)) :
    (left.rawAdd right).signed = left.signed + right.signed := by
  obtain ⟨fits, carry, equation⟩ := left.rawAdd_signed right leftFits rightFits
  have leftRange := left.signed_range leftFits
  have rightRange := right.signed_range rightFits
  have resultRange := (left.rawAdd right).signed_range fits
  rw [left.negative_iff leftFits, right.negative_iff rightFits,
    (left.rawAdd right).negative_iff fits] at guard
  simp only [signedLimit] at *
  by_cases a : left.signed < 0 <;> by_cases b : right.signed < 0 <;>
    by_cases c : (left.rawAdd right).signed < 0 <;> simp [a, b, c] at guard <;> omega

theorem WordPair.checkedSubtract_exact (left right : WordPair)
    (leftFits : left.wellFormed) (rightFits : right.wellFormed)
    (guard : ¬(left.negative ↔ right.negative) →
      (left.negative ↔ (left.rawAdd right.rawNegate).negative)) :
    (left.rawAdd right.rawNegate).signed = left.signed - right.signed := by
  obtain ⟨negatedFits, _, negateEquation⟩ := right.rawNegate_signed rightFits
  obtain ⟨fits, _, addEquation⟩ := left.rawAdd_signed right.rawNegate leftFits negatedFits
  have leftRange := left.signed_range leftFits
  have rightRange := right.signed_range rightFits
  have resultRange := (left.rawAdd right.rawNegate).signed_range fits
  rw [left.negative_iff leftFits, right.negative_iff rightFits,
    (left.rawAdd right.rawNegate).negative_iff fits] at guard
  simp only [signedLimit] at *
  by_cases a : left.signed < 0 <;> by_cases b : right.signed < 0 <;>
    by_cases c : (left.rawAdd right.rawNegate).signed < 0 <;> simp [a, b, c] at guard <;> omega

-- Each accepted step contributes at most two references. The upper part of
-- the packed word stores a slot plus one, and the lower part stores the count.
theorem packedReference_exact (slot count : Nat)
    (slotBound : slot < 513) (countBound : count ≤ 2 * 16641) :
    let packed := 65536 * (slot + 1) + count
    packed < 2 ^ 32 ∧ packed / 65536 - 1 = slot ∧ packed % 65536 = count := by
  dsimp
  omega

theorem packedReference_release (slot count : Nat)
    (countPositive : 0 < count) (countBound : count ≤ 2 * 16641) :
    let packed := 65536 * (slot + 1) + count
    (packed - 1) / 65536 - 1 = slot ∧ (packed - 1) % 65536 = count - 1 := by
  dsimp
  omega

-- For columns zero through 64, the two words stay within the row's own
-- fixed stride, and never overlap the arena's row-id storage.
theorem arenaCoefficient_bounds (slot column : Nat)
    (slotBound : slot < 513) (columnBound : column ≤ 64) :
    let offset := slot * 130 + 2 * column
    slot * 130 ≤ offset ∧ offset + 1 < (slot + 1) * 130 ∧
      offset + 1 < 513 * 130 := by
  dsimp
  omega

end TrussRepresentation

-- The source checker gives the quotient and remainder fresh affine symbols.
-- For an unsigned numerator in range and a positive fixed divisor, native
-- Euclidean division instantiates both symbols and satisfies every premise.
theorem unsigned_division_facts {numerator maximum divisor : Nat}
    (admitted : numerator ≤ maximum) (positive : 0 < divisor) :
    numerator / divisor ≤ maximum / divisor ∧
      numerator % divisor < divisor ∧
      divisor * (numerator / divisor) + numerator % divisor = numerator := by
  exact ⟨Nat.div_le_div_right admitted, Nat.mod_lt _ positive, Nat.div_add_mod _ _⟩

-- A runtime divisor may stay symbolic. Only the affine ranges are retained
-- until two opposite premises establish its exact value.
theorem unsigned_symbolic_division_facts {numerator maximum divisor : Nat}
    (admitted : numerator ≤ maximum) (positive : 0 < divisor) :
    numerator / divisor ≤ numerator ∧ numerator / divisor ≤ maximum ∧
      numerator % divisor ≤ numerator ∧ numerator % divisor ≤ maximum ∧
      numerator % divisor < divisor := by
  have quotient := Nat.div_le_self numerator divisor
  have remainder := Nat.mod_le numerator divisor
  exact ⟨quotient, Nat.le_trans quotient admitted, remainder,
    Nat.le_trans remainder admitted, Nat.mod_lt _ positive⟩

theorem divisor_exact_from_opposite_facts {divisor fixed : Int}
    (lower : 0 ≤ divisor - fixed) (upper : 0 ≤ fixed - divisor) : divisor = fixed := by
  omega

end Truss.AffineReplay

/--
info: 'Truss.AffineReplay.bootstrapCache_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Truss.AffineReplay.bootstrapCache_sound

/--
info: 'Truss.AffineReplay.selfHostedCache_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Truss.AffineReplay.selfHostedCache_sound
