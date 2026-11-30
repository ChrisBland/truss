import ReplayArena

namespace Truss.ReplayCanonical

open AffineReplay ReplayArena

/-!
Reference model of canonical affine rows. It materializes a sorted matrix
with at most 256 premises, a goal slot, and one scratch slot. The Truss
compiler instead keeps a sorted index into the normalized rows. This model
defines row ordering and proves origin properties in its own representation.
The origin theorem needs only the bounds on the chosen insertion point.
The total memory model reads the active columns of guarded Truss slices.
The source slice length checks are reflected in the address bound below.
-/

def maxPremises : Nat := 256
def scratch : Nat := maxPremises + 1
def matrixWords : Nat := (scratch + 1) * rowStride

theorem source_address_bound (count available source column symbols : Nat)
    (length : count * rowStride ≤ available) (sourceBound : source < count)
    (columnBound : column ≤ symbols) (columns : symbols ≤ 64) :
    address source column + 1 < available := by
  unfold address rowStride at *
  omega

def sparse : Nat → List Int → List (Nat × Int)
  | _, [] => []
  | index, value :: rest =>
    if value = 0 then sparse (index + 1) rest else (index, value) :: sparse (index + 1) rest

def sparseOrder : List (Nat × Int) → List (Nat × Int) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | (leftIndex, left) :: tail, (rightIndex, right) :: rest =>
    match compare leftIndex rightIndex with
    | .eq =>
      match compare left right with
      | .eq => sparseOrder tail rest
      | order => order
    | order => order

def rowOrder (left right : Row) : Ordering :=
  match compare left.constant right.constant with
  | .eq => sparseOrder (sparse 1 left.coefficients) (sparse 1 right.coefficients)
  | order => order

def insertionPoint (matrix : Memory) (symbols : Nat) : Nat → Nat → Nat
  | position, 0 => position
  | position, fuel + 1 =>
    if rowOrder (readRow matrix position symbols) (readRow matrix scratch symbols) = .lt then
      insertionPoint matrix symbols (position + 1) fuel
    else position

theorem insertionPoint_bounds (matrix : Memory) (symbols position fuel : Nat) :
    position ≤ insertionPoint matrix symbols position fuel ∧
      insertionPoint matrix symbols position fuel ≤ position + fuel := by
  induction fuel generalizing position with
  | zero => simp [insertionPoint]
  | succ fuel ih =>
    simp only [insertionPoint]
    split
    · have bounds := ih (position + 1)
      omega
    · omega

def moveRow (matrix : Memory) (destination source symbols : Nat) : Memory :=
  movePrefix matrix (destination * rowStride) (source * rowStride) (2 * (symbols + 1))

theorem copy_other (matrix input : Memory) (destination source slot symbols : Nat)
    (columns : symbols ≤ 64) (different : slot ≠ destination) :
    readRow (copyRow matrix input destination source symbols) slot symbols =
      readRow matrix slot symbols :=
  readRow_unchanged _ _ _ _ _ columns different (copyRow_unchanged _ _ _ _ _)

theorem move_here (matrix : Memory) (destination source symbols : Nat) (columns : symbols ≤ 64) :
    readRow (moveRow matrix destination source symbols) destination symbols =
      readRow matrix source symbols := by
  unfold moveRow
  rw [moveRow_eq_copy _ _ _ _ columns, copyRow_readRow]

theorem move_other (matrix : Memory) (destination source slot symbols : Nat)
    (columns : symbols ≤ 64) (different : slot ≠ destination) :
    readRow (moveRow matrix destination source symbols) slot symbols =
      readRow matrix slot symbols := by
  unfold moveRow
  rw [moveRow_eq_copy _ _ _ _ columns, copy_other _ _ _ _ _ _ columns different]

theorem outside_slot (slot symbols cell : Nat) (columns : symbols ≤ 64)
    (slotBound : slot ≤ scratch) (outside : matrixWords ≤ cell) :
    ¬ (slot * rowStride ≤ cell ∧ cell < slot * rowStride + 2 * (symbols + 1)) := by
  unfold matrixWords rowStride at *
  omega

theorem move_outside (matrix : Memory) (destination source symbols cell : Nat)
    (columns : symbols ≤ 64) (destinationBound : destination ≤ scratch)
    (outside : matrixWords ≤ cell) :
    moveRow matrix destination source symbols cell = matrix cell := by
  unfold moveRow
  rw [moveRow_eq_copy _ _ _ _ columns]
  exact copyRow_unchanged _ _ _ _ _ _ (outside_slot _ _ _ columns destinationBound outside)

-- Shift from the end, so each move reads the row from before the insertion.
def shift (matrix : Memory) (symbols start : Nat) : Nat → Memory
  | 0 => matrix
  | remaining + 1 =>
    shift (moveRow matrix (start + remaining + 1) (start + remaining) symbols)
      symbols start remaining

theorem shift_row (matrix : Memory) (symbols start amount slot : Nat) (columns : symbols ≤ 64) :
    readRow (shift matrix symbols start amount) slot symbols =
      readRow matrix (if start < slot ∧ slot ≤ start + amount then slot - 1 else slot) symbols := by
  induction amount generalizing matrix with
  | zero => rw [shift, Nat.add_zero, if_neg (by omega)]
  | succ remaining ih =>
    rw [shift, ih]
    by_cases moved : slot = start + remaining + 1
    · subst slot
      simp only [if_neg (show ¬ (start < start + remaining + 1 ∧
        start + remaining + 1 ≤ start + remaining) by omega)]
      rw [move_here _ _ _ _ columns, if_pos (by omega)]
      congr 1
    · rw [move_other _ _ _ _ _ columns (by split <;> omega)]
      congr 1
      split <;> split <;> omega

theorem shift_outside (matrix : Memory) (symbols start amount cell : Nat)
    (columns : symbols ≤ 64) (slots : start + amount ≤ scratch) (outside : matrixWords ≤ cell) :
    shift matrix symbols start amount cell = matrix cell := by
  induction amount generalizing matrix with
  | zero => rfl
  | succ remaining ih =>
    rw [shift, ih _ (by omega), move_outside _ _ _ _ _ columns (by omega) outside]

def Origins (input : Inputs) (matrix : Memory) (processed unique : Nat) : Prop :=
  ∀ slot, slot < unique → ∃ source, source < processed ∧
    readRow matrix slot input.symbols = (readRow input.premises source input.symbols).normalize

def insert (matrix : Memory) (symbols insertion unique : Nat) : Memory :=
  moveRow (shift matrix symbols insertion (unique - insertion)) insertion scratch symbols

theorem insert_origins (input : Inputs) (matrix : Memory) (index unique insertion : Nat)
    (columns : input.symbols ≤ 64) (room : unique < scratch) (position : insertion ≤ unique)
    (old : Origins input matrix index unique)
    (normalized : readRow matrix scratch input.symbols =
      (readRow input.premises index input.symbols).normalize) :
    Origins input (insert matrix input.symbols insertion unique) (index + 1) (unique + 1) := by
  intro slot active
  unfold insert
  by_cases same : slot = insertion
  · subst slot
    refine ⟨index, by omega, ?_⟩
    rw [move_here _ _ _ _ columns, shift_row _ _ _ _ _ columns,
      if_neg (by omega), normalized]
  · rw [move_other _ _ _ _ _ columns same, shift_row _ _ _ _ _ columns]
    split
    next shifted =>
      obtain ⟨source, bound, equal⟩ := old (slot - 1) (by omega)
      exact ⟨source, by omega, equal⟩
    next unchanged =>
      obtain ⟨source, bound, equal⟩ := old slot (by omega)
      exact ⟨source, by omega, equal⟩

theorem insert_outside (matrix : Memory) (symbols insertion unique cell : Nat)
    (columns : symbols ≤ 64) (slots : unique ≤ scratch) (position : insertion ≤ unique)
    (outside : matrixWords ≤ cell) : insert matrix symbols insertion unique cell = matrix cell := by
  unfold insert
  rw [move_outside _ _ _ _ _ columns (by omega) outside,
    shift_outside _ _ _ _ _ columns (by omega) outside]

def canonicalLoop (input : Inputs) (matrix : Memory) (index unique : Nat) : Nat → Option (Nat × Memory)
  | 0 => some (unique, matrix)
  | fuel + 1 => do
    let copied := copyRow matrix input.premises scratch index input.symbols
    let normalized ← normalize copied scratch input.symbols
    let insertion := insertionPoint normalized input.symbols 0 unique
    if insertion = unique ∨
        rowOrder (readRow normalized insertion input.symbols) (readRow normalized scratch input.symbols) ≠ .eq then
      canonicalLoop input (insert normalized input.symbols insertion unique) (index + 1) (unique + 1) fuel
    else
      canonicalLoop input normalized (index + 1) unique fuel

theorem canonicalLoop_refines (input : Inputs) (matrix : Memory) (index unique fuel : Nat)
    (columns : input.symbols ≤ 64) (bounded : index + fuel ≤ maxPremises) (counted : unique ≤ index)
    (old : Origins input matrix index unique)
    {result : Nat × Memory} (success : canonicalLoop input matrix index unique fuel = some result) :
    result.1 ≤ index + fuel ∧ Origins input result.2 (index + fuel) result.1 ∧
      (∀ cell, matrixWords ≤ cell → result.2 cell = matrix cell) := by
  induction fuel generalizing matrix index unique with
  | zero =>
    simp only [canonicalLoop, Option.some.injEq] at success
    subst result
    exact ⟨by simpa using counted, by simpa using old, fun _ _ => rfl⟩
  | succ fuel ih =>
    simp only [canonicalLoop] at success
    let copied := copyRow matrix input.premises scratch index input.symbols
    change (do
      let normalized ← normalize copied scratch input.symbols
      let insertion := insertionPoint normalized input.symbols 0 unique
      if insertion = unique ∨
          rowOrder (readRow normalized insertion input.symbols) (readRow normalized scratch input.symbols) ≠ .eq then
        canonicalLoop input (insert normalized input.symbols insertion unique) (index + 1) (unique + 1) fuel
      else canonicalLoop input normalized (index + 1) unique fuel) = some result at success
    cases normalization : normalize copied scratch input.symbols with
    | none => simp [normalization] at success
    | some normalized =>
      obtain ⟨scratchRow, untouched⟩ := normalize_refines copied scratch input.symbols columns normalization
      have scratchBound : unique < scratch := by unfold scratch; omega
      have frame (cell : Nat) (outside : matrixWords ≤ cell) : normalized cell = matrix cell := by
        have separate := outside_slot scratch input.symbols cell columns (by omega) outside
        exact (untouched cell separate).trans (copyRow_unchanged _ _ _ _ _ _ separate)
      have existing : Origins input normalized index unique := by
        intro slot bound
        rw [readRow_unchanged _ _ _ _ _ columns (by omega) untouched]
        rw [copy_other _ _ _ _ _ _ columns (by omega)]
        exact old slot bound
      rw [copyRow_readRow] at scratchRow
      let point := insertionPoint normalized input.symbols 0 unique
      have pointBound : point ≤ unique := by
        simpa [point] using (insertionPoint_bounds normalized input.symbols 0 unique).2
      rw [normalization] at success
      change (if point = unique ∨
          rowOrder (readRow normalized point input.symbols) (readRow normalized scratch input.symbols) ≠ .eq then
        canonicalLoop input (insert normalized input.symbols point unique) (index + 1) (unique + 1) fuel
      else canonicalLoop input normalized (index + 1) unique fuel) = some result at success
      split at success
      · have added := insert_origins input normalized index unique point columns scratchBound pointBound existing scratchRow
        obtain ⟨size, origin, unchanged⟩ := ih _ (index + 1) (unique + 1) (by omega) (by omega) added success
        refine ⟨by omega, by simpa only [Nat.add_assoc, Nat.add_comm 1 fuel] using origin, ?_⟩
        intro cell outside
        rw [unchanged cell outside, insert_outside _ _ _ _ _ columns (by omega) pointBound outside,
          frame cell outside]
      · have preserved : Origins input normalized (index + 1) unique := by
          intro slot bound
          obtain ⟨source, original, equal⟩ := existing slot bound
          exact ⟨source, by omega, equal⟩
        obtain ⟨size, origin, unchanged⟩ := ih _ (index + 1) unique (by omega) (by omega) preserved success
        refine ⟨by omega, by simpa only [Nat.add_assoc, Nat.add_comm 1 fuel] using origin, ?_⟩
        intro cell outside
        rw [unchanged cell outside, frame cell outside]

def canonicalize (input : Inputs) (matrix : Memory) : Option (Nat × Memory) := do
  if input.count > maxPremises ∨ input.symbols > 64 then none
  else
    let (unique, sorted) ← canonicalLoop input matrix 0 0 input.count
    let copied := copyRow sorted input.goal unique input.goalSlot input.symbols
    let result ← normalize copied unique input.symbols
    some (unique, result)

theorem canonicalize_with_frame (input : Inputs) (matrix : Memory) {result : Nat × Memory}
    (success : canonicalize input matrix = some result) :
    (result.1 ≤ input.count ∧ input.count ≤ maxPremises ∧ input.symbols ≤ 64 ∧
    Origins input result.2 input.count result.1 ∧
    readRow result.2 result.1 input.symbols = input.goalRow.normalize) ∧
    (∀ cell, matrixWords ≤ cell → result.2 cell = matrix cell) := by
  unfold canonicalize at success
  split at success
  next => contradiction
  next bounds =>
    have columns : input.symbols ≤ 64 := by omega
    have countBound : input.count ≤ maxPremises := by omega
    cases completed : canonicalLoop input matrix 0 0 input.count with
    | none => simp [completed] at success
    | some output =>
      obtain ⟨unique, sorted⟩ := output
      obtain ⟨uniqueBound, origins, frame⟩ := canonicalLoop_refines input matrix 0 0 input.count columns
        (by omega) (by omega) (by intro slot impossible; omega) completed
      rw [completed] at success
      let copied := copyRow sorted input.goal unique input.goalSlot input.symbols
      cases final : normalize copied unique input.symbols with
      | none => simp [copied, final] at success
      | some canonical =>
        change (normalize copied unique input.symbols >>= fun m => some (unique, m)) = some result at success
        rw [final] at success
        cases success
        obtain ⟨goalRow, untouched⟩ := normalize_refines copied unique input.symbols columns final
        refine ⟨⟨by omega, countBound, columns, ?_, ?_⟩, ?_⟩
        · intro slot bound
          rw [readRow_unchanged _ _ _ _ _ columns (by omega) untouched,
            copy_other _ _ _ _ _ _ columns (by omega)]
          simpa using origins slot bound
        · rw [copyRow_readRow] at goalRow
          exact goalRow
        · intro cell outside
          have slotBound : unique ≤ scratch := by unfold scratch; omega
          have separate := outside_slot unique input.symbols cell columns slotBound outside
          exact (untouched cell separate).trans
            ((copyRow_unchanged _ _ _ _ _ _ separate).trans (frame cell outside))

theorem canonicalize_refines (input : Inputs) (matrix : Memory) {result : Nat × Memory}
    (success : canonicalize input matrix = some result) :
    result.1 ≤ input.count ∧ input.count ≤ maxPremises ∧ input.symbols ≤ 64 ∧
    Origins input result.2 input.count result.1 ∧
    readRow result.2 result.1 input.symbols = input.goalRow.normalize :=
  (canonicalize_with_frame input matrix success).1

theorem canonicalize_list_origin (input : Inputs) (matrix : Memory) {unique : Nat} {result : Memory}
    (success : canonicalize input matrix = some (unique, result)) :
    ∀ row ∈ readRows result unique input.symbols,
      ∃ source ∈ input.premiseRows, row = source.normalize := by
  have origins := (canonicalize_refines input matrix success).2.2.2.1
  intro row present
  simp only [readRows, List.mem_map, List.mem_range] at present
  obtain ⟨slot, bound, equal⟩ := present
  obtain ⟨source, original, normalized⟩ := origins slot bound
  refine ⟨readRow input.premises source input.symbols, ?_, equal.symm.trans normalized⟩
  simp only [Inputs.premiseRows, readRows, List.mem_map, List.mem_range]
  exact ⟨source, original, rfl⟩

end Truss.ReplayCanonical
