import Std.Tactic
import PrefixCoverage

namespace Truss.SequenceVersions

abbrev Version := Nat
abbrev Root := Nat
abbrev Lane := Nat
abbrev Index := Int
abbrev Contents (Value : Type) := Lane → Index → Value

structure Span where
  start : Index
  count : Nat
  deriving DecidableEq

-- The compiler compares the integer endpoints of half-open ranges, with
-- a one-element read at [index, index + 1).
def Span.disjointPoint (span : Span) (index : Index) : Prop :=
  index + 1 ≤ span.start ∨ span.start + span.count ≤ index

instance (span : Span) (index : Index) : Decidable (span.disjointPoint index) := by
  unfold Span.disjointPoint
  infer_instance

def Span.overwrite (span : Span) (old replacement : Contents Value) : Contents Value :=
  fun lane index =>
    if span.start ≤ index ∧ index < span.start + span.count then replacement lane index
    else old lane index

theorem Span.overwrite_disjoint (span : Span) (old replacement : Contents Value)
    (lane : Lane) (index : Index) (disjoint : span.disjointPoint index) :
    span.overwrite old replacement lane index = old lane index := by
  have outside : ¬ (span.start ≤ index ∧ index < span.start + span.count) := by
    rintro ⟨lower, upper⟩
    unfold Span.disjointPoint at disjoint
    rcases disjoint with below | above
    · have lt : (index : Int) < span.start := Int.lt_of_add_one_le below
      exact (Int.not_lt_of_ge lower) lt
    · exact (Int.not_lt_of_ge above) upper
  exact if_neg outside

structure Versions (Value : Type) where
  next : Version
  contents : Version → Contents Value
  current : Root → Version
  entry : Root → Version

def Versions.valid (state : Versions Value) : Prop :=
  (∀ root, state.current root < state.next) ∧ (∀ root, state.entry root < state.next)

def Versions.read (state : Versions Value) (entry : Bool)
    (root : Root) (lane : Lane) (index : Index) : Value :=
  state.contents (if entry then state.entry root else state.current root) lane index

-- An untracked write can publish arbitrary replacement contents without
-- retaining an ancestry row. A precise write below also derives its frame.
def Versions.publish (state : Versions Value) (root : Root) (replacement : Contents Value) : Versions Value :=
  { next := state.next + 1
    contents := fun version =>
      if version = state.next then replacement else state.contents version
    current := fun other => if other = root then state.next else state.current other
    entry := state.entry }

theorem Versions.publish_valid (state : Versions Value) (valid : state.valid)
    (root : Root) (replacement : Contents Value) : (state.publish root replacement).valid := by
  constructor
  · intro other
    simp only [publish]
    by_cases same : other = root
    · simp [same]
    · simp only [if_neg same]
      exact Nat.lt_succ_of_lt (valid.1 other)
  · intro other
    exact Nat.lt_succ_of_lt (valid.2 other)

theorem Versions.publish_keeps_snapshot (state : Versions Value) (root : Root) (replacement : Contents Value)
    (version : Version) (issued : version < state.next) :
    (state.publish root replacement).contents version = state.contents version := by
  simp [publish, Nat.ne_of_lt issued]

theorem Versions.publish_keeps_entry (state : Versions Value) (valid : state.valid)
    (root other : Root) (replacement : Contents Value) (lane : Lane) (index : Index) :
    (state.publish root replacement).read true other lane index = state.read true other lane index :=
  congrFun (congrFun (state.publish_keeps_snapshot root replacement _ (valid.2 other)) lane) index

-- A call may publish a fresh symbolic version even in its no-write arm.
-- That arm supplies the entry contents for the original view's exact range.
theorem Versions.same_no_write_window (state : Versions Value) (valid : state.valid)
    (root : Root) (replacement : Contents Value) (lane : Lane)
    (extent liveStart entryStart count : Index)
    (sameStart : liveStart = entryStart) (lower : 0 ≤ liveStart)
    (upper : liveStart + count ≤ extent)
    (noWrite : ∀ index, 0 ≤ index → index < extent →
      replacement lane index = state.read true root lane index) :
    ∀ offset, 0 ≤ offset → offset < count →
      (state.publish root replacement).read false root lane (liveStart + offset) =
      (state.publish root replacement).read true root lane (entryStart + offset) := by
  intro offset offsetLower offsetUpper
  rw [state.publish_keeps_entry valid, ← sameStart]
  have observed : (state.publish root replacement).read false root lane (liveStart + offset) =
      replacement lane (liveStart + offset) := by simp [read, publish]
  rw [observed]
  exact noWrite (liveStart + offset) (Int.add_nonneg lower offsetLower)
    (Int.lt_of_lt_of_le (Int.add_lt_add_left offsetUpper liveStart) upper)

structure WriteRow where
  child : Version
  parent : Version
  span : Span

def WriteRow.valid (row : WriteRow) (contents : Version → Contents Value) : Prop :=
  row.parent < row.child ∧
    ∀ lane index, row.span.disjointPoint index → contents row.child lane index = contents row.parent lane index

def Versions.write (state : Versions Value) (root : Root)
    (span : Span) (replacement : Contents Value) : Versions Value :=
  state.publish root (span.overwrite (state.contents (state.current root)) replacement)

def Versions.writeRow (state : Versions Value) (root : Root) (span : Span) : WriteRow :=
  ⟨state.next, state.current root, span⟩

theorem Versions.write_row_valid (state : Versions Value) (valid : state.valid)
    (root : Root) (span : Span) (replacement : Contents Value) :
    (state.writeRow root span).valid (state.write root span replacement).contents := by
  refine ⟨valid.1 root, ?_⟩
  intro lane index disjoint
  unfold write writeRow publish
  simp only [if_neg (Nat.ne_of_lt (valid.1 root))]
  exact span.overwrite_disjoint _ _ lane index disjoint

theorem Versions.published_history_stays_valid (state : Versions Value)
    (root : Root) (replacement : Contents Value) (row : WriteRow)
    (issued : row.child < state.next) (valid : row.valid state.contents) :
    row.valid (state.publish root replacement).contents := by
  refine ⟨valid.1, ?_⟩
  intro lane index disjoint
  have parent : row.parent < state.next := Nat.lt_trans valid.1 issued
  rw [state.publish_keeps_snapshot root replacement _ issued,
    state.publish_keeps_snapshot root replacement _ parent]
  exact valid.2 lane index disjoint

theorem Versions.write_preserves_disjoint_prefix (state : Versions Int)
    (root : Root) (span : Span) (replacement : Contents Int) (claim : PrefixCoverage.Claim)
    (current : claim.content = state.current root)
    (outside : claim.stop ≤ span.start ∨ span.start + span.count ≤ claim.start)
    (known : claim.holds state.contents) :
    ({ claim with content := state.next }).holds (state.write root span replacement).contents := by
  intro index admitted
  have inside : claim.admits index := admitted
  have disjoint : span.disjointPoint index := by
    unfold Span.disjointPoint
    obtain ⟨lower, upper⟩ := inside
    rcases outside with before | after
    · exact Or.inl (Int.add_one_le_of_lt (Int.lt_of_lt_of_le upper before))
    · exact Or.inr (Int.le_trans after lower)
  have preserved : (state.write root span replacement).contents state.next claim.lane index =
      state.contents (state.current root) claim.lane index := by
    change (if state.next = state.next then span.overwrite (state.contents (state.current root)) replacement
      else state.contents state.next) claim.lane index = _
    rw [if_pos rfl]
    exact span.overwrite_disjoint _ _ claim.lane index disjoint
  change claim.comparison.holds ((state.write root span replacement).contents state.next claim.lane index)
    claim.threshold
  rw [preserved, ← current]
  exact known index inside

def EqualWindow (contents : Version → Contents Value) (live entry : Version)
    (start stop : Index) : Prop := ∀ lane index,
  start ≤ index → index < stop → contents live lane index = contents entry lane index

theorem permutation_with_frames {leading prior current trailing : List Value}
    (interior : prior.Perm current) :
    (leading ++ prior ++ trailing).Perm (leading ++ current ++ trailing) :=
  (interior.append_left leading).append_right trailing

theorem permutation_projects_payload {prior current : List (Key × Value)}
    (pairs : prior.Perm current) : (prior.map Prod.snd).Perm (current.map Prod.snd) :=
  pairs.map Prod.snd

theorem permutation_preserves_each {prior current : List Value} (reordered : prior.Perm current)
    {holds : Value → Prop} (checked : ∀ value ∈ prior, holds value) :
    ∀ value ∈ current, holds value := by
  intro value member
  exact checked value (reordered.mem_iff.mpr member)

def LookupClaim (source : Index → Int) (extent : Index) (field index : Value → Int)
    (row : Value) : Prop :=
  (0 ≤ index row ∧ index row < extent) ∧ field row = source (index row)

theorem lookup_claim_through_permutation {prior current : List Value} (reordered : prior.Perm current)
    {source : Index → Int} {extent : Index} {field index : Value → Int}
    (admitted : ∀ row ∈ prior, LookupClaim source extent field index row) :
    ∀ row ∈ current, LookupClaim source extent field index row :=
  permutation_preserves_each reordered admitted

theorem positional_lookup_through_uniform_permutation {prior current : List Value}
    (reordered : prior.Perm current) {source : Index → Int} {index : Value → Index}
    {start stop : Index} {common : Int}
    (before : ∀ row ∈ prior, ∃ rank, start ≤ rank ∧ rank < stop ∧ source (index row) = source rank)
    (uniform : ∀ rank, start ≤ rank → rank < stop → source rank = common)
    (row : Value) (member : row ∈ current) (rank : Index) (lower : start ≤ rank) (upper : rank < stop) :
    source (index row) = source rank := by
  obtain ⟨previous, low, high, selected⟩ := before row (reordered.mem_iff.mpr member)
  rw [selected, uniform previous low high, uniform rank lower upper]

def MaskedAdjacent (rank mask : Index → Int) (shift start stop : Index) : Prop :=
  ∀ i, start ≤ i → i < stop → mask (i + shift) = mask (i + shift + 1) → rank i ≤ rank (i + 1)

theorem masked_adjacent_join {rank mask : Index → Int} {shift start seam stop : Index}
    (head : MaskedAdjacent rank mask shift start seam)
    (tail : MaskedAdjacent rank mask shift (seam + 1) stop)
    (different : mask (seam + shift) ≠ mask (seam + shift + 1)) :
    MaskedAdjacent rank mask shift start stop := by
  intro i lower upper equal
  rcases Int.lt_trichotomy i seam with before | here | after
  · exact head i lower before equal
  · subst i
    exact False.elim (different equal)
  · exact tail i (Int.add_one_le_of_lt after) upper equal

def RowWindows (destination source : Index → UInt8)
    (destinationAt sourceAt width : Index → Index) (bound : Index) : Prop :=
  ∀ rank, 0 ≤ rank → rank < bound → ∀ offset, 0 ≤ offset → offset < width rank →
    destination (destinationAt rank + offset) = source (sourceAt rank + offset)

theorem row_windows_extend {previous destination source : Index → UInt8}
    {destinationAt sourceAt width : Index → Index} {bound : Index}
    (established : RowWindows previous source destinationAt sourceAt width bound)
    (frame : ∀ rank, 0 ≤ rank → rank < bound → ∀ offset, 0 ≤ offset → offset < width rank →
      destination (destinationAt rank + offset) = previous (destinationAt rank + offset))
    (last : ∀ offset, 0 ≤ offset → offset < width bound →
      destination (destinationAt bound + offset) = source (sourceAt bound + offset)) :
    RowWindows destination source destinationAt sourceAt width (bound + 1) := by
  intro rank low high offset lower upper
  by_cases earlier : rank < bound
  · exact (frame rank low earlier offset lower upper).trans (established rank low earlier offset lower upper)
  · have final : rank = bound := Int.le_antisymm (Int.lt_add_one_iff.mp high) (Int.not_lt.mp earlier)
    subst rank
    exact last offset lower upper

theorem equal_window_through_write {contents : Version → Contents Value}
    {row : WriteRow} (valid : row.valid contents) {entry : Version} {start stop : Index}
    (disjoint : stop ≤ row.span.start ∨ row.span.start + row.span.count ≤ start)
    (prior : EqualWindow contents row.parent entry start stop) :
    EqualWindow contents row.child entry start stop := by
  intro lane index low high
  have outside : row.span.disjointPoint index := by
    unfold Span.disjointPoint
    rcases disjoint with before | after
    · exact Or.inl (Int.add_one_le_of_lt (Int.lt_of_lt_of_le high before))
    · exact Or.inr (Int.le_trans after low)
  exact (valid.2 lane index outside).trans (prior lane index low high)

theorem same_elements_except_from_windows {contents : Version → Contents Value}
    {live entry : Version} {start excluded stop : Index}
    (preceding : EqualWindow contents live entry start excluded)
    (following : EqualWindow contents live entry (excluded + 1) stop) :
    ∀ lane index, start ≤ index → index < stop → index ≠ excluded →
      contents live lane index = contents entry lane index := by
  intro lane index low high other
  rcases Int.lt_or_gt_of_ne other with before | after
  · exact preceding lane index low before
  · exact following lane index (Int.add_one_le_of_lt after) high

-- A rank is relative to each view's origin. The frames relate each new
-- version to its own predecessor at the exact two unaffected intervals.
def EqualRowFields (contents : Version → Contents Value) (left right : Version)
    (leftLane rightLane : Lane) (leftStart rightStart bound : Index) : Prop :=
  ∀ rank, 0 ≤ rank → rank < bound →
    contents left leftLane (leftStart + rank) = contents right rightLane (rightStart + rank)

theorem equal_row_fields_replace {contents : Version → Contents Value}
    {leftOld rightOld leftNew rightNew : Version} {leftLane rightLane : Lane}
    {leftStart rightStart bound changed : Index}
    (old : EqualRowFields contents leftOld rightOld leftLane rightLane leftStart rightStart bound)
    (leftBefore : EqualWindow contents leftNew leftOld leftStart (leftStart + changed))
    (rightBefore : EqualWindow contents rightNew rightOld rightStart (rightStart + changed))
    (leftAfter : EqualWindow contents leftNew leftOld (leftStart + changed + 1) (leftStart + bound))
    (rightAfter : EqualWindow contents rightNew rightOld (rightStart + changed + 1) (rightStart + bound))
    (point : contents leftNew leftLane (leftStart + changed) =
      contents rightNew rightLane (rightStart + changed)) :
    EqualRowFields contents leftNew rightNew leftLane rightLane leftStart rightStart bound := by
  intro rank low high
  rcases Int.lt_trichotomy rank changed with before | here | after
  · have left := leftBefore leftLane (leftStart + rank)
      (by simpa using Int.add_le_add_left low leftStart) (Int.add_lt_add_left before leftStart)
    have right := rightBefore rightLane (rightStart + rank)
      (by simpa using Int.add_le_add_left low rightStart) (Int.add_lt_add_left before rightStart)
    exact left.trans ((old rank low high).trans right.symm)
  · simpa [here] using point
  · have left := leftAfter leftLane (leftStart + rank)
      (by simpa [Int.add_assoc] using Int.add_le_add_left (Int.add_one_le_of_lt after) leftStart)
      (Int.add_lt_add_left high leftStart)
    have right := rightAfter rightLane (rightStart + rank)
      (by simpa [Int.add_assoc] using Int.add_le_add_left (Int.add_one_le_of_lt after) rightStart)
      (Int.add_lt_add_left high rightStart)
    exact left.trans ((old rank low high).trans right.symm)

structure ObservationKey where
  version : Version
  lane : Lane
  deriving DecidableEq

def freshKey (state : Versions Value) (root : Root) (lane : Lane) : ObservationKey :=
  ⟨state.current root, lane⟩

-- Prefix compatibility compares content version and lane before interval
-- and comparison reasoning. Eviction of ancestry cannot make them equal.
theorem Versions.previous_prefix_is_stale (state : Versions Value) (valid : state.valid)
    (root : Root) (lane : Lane) (replacement : Contents Value) :
    freshKey (state.publish root replacement) root lane ≠ freshKey state root lane := by
  intro same
  have identical := congrArg ObservationKey.version same
  change (state.publish root replacement).current root = state.current root at identical
  have newest : (state.publish root replacement).current root = state.next := by simp [publish]
  exact (Nat.ne_of_lt (valid.1 root)) (identical.symm.trans newest)

abbrev Observations (Value : Type) := Version → Lane → Index → Option Value
abbrev RetainedRows := Nat → Option WriteRow

def Observations.valid (observed : Observations Value) (contents : Version → Contents Value) : Prop :=
  ∀ version lane index value, observed version lane index = some value → contents version lane index = value

def RetainedRows.valid (rows : RetainedRows) (contents : Version → Contents Value) : Prop :=
  ∀ slot row, rows slot = some row → row.valid contents

def retainWrite (rows : RetainedRows) (capacity : Nat) (row : WriteRow) : RetainedRows :=
  fun slot => if slot = row.child % capacity then some row else rows slot

theorem Versions.write_retains_valid_history (state : Versions Value) (valid : state.valid)
    (rows : RetainedRows) (capacity : Nat) (frames : rows.valid state.contents)
    (issued : ∀ slot row, rows slot = some row → row.child < state.next)
    (root : Root) (span : Span) (replacement : Contents Value) :
    (retainWrite rows capacity (state.writeRow root span)).valid (state.write root span replacement).contents := by
  intro slot row stored
  by_cases replaced : slot = (state.writeRow root span).child % capacity
  · have current : state.writeRow root span = row := by simpa [retainWrite, replaced] using stored
    rw [← current]
    exact state.write_row_valid valid root span replacement
  · have retained : rows slot = some row := by simpa [retainWrite, replaced] using stored
    exact state.published_history_stays_valid root _ row (issued slot row retained) (frames slot row retained)

theorem Versions.publish_keeps_observations (state : Versions Value)
    (observed : Observations Value) (known : observed.valid state.contents)
    (issued : ∀ version lane index value, observed version lane index = some value → version < state.next)
    (root : Root) (replacement : Contents Value) :
    observed.valid (state.publish root replacement).contents := by
  intro version lane index value found
  rw [state.publish_keeps_snapshot root replacement version (issued version lane index value found)]
  exact known version lane index value found

-- The ring may hold a stale row for the same slot, and rows can be missing.
-- The returned version is always usable for this observation or for seeding
-- a fresh symbol. Cursor exhaustion simply stops at the last checked version.
def observationVersion (observed : Observations Value) (rows : RetainedRows) (capacity : Nat)
    (lane : Lane) (index : Index) : Nat → Version → Version
  | 0, version => version
  | fuel + 1, version =>
    match observed version lane index with
    | some _ => version
    | none =>
      match rows (version % capacity) with
      | none => version
      | some row =>
        if row.child = version ∧ row.parent < version ∧ row.span.disjointPoint index then
          observationVersion observed rows capacity lane index fuel row.parent
        else version

theorem observation_version_sound {contents : Version → Contents Value}
    (observed : Observations Value) (rows : RetainedRows) (capacity : Nat)
    (valid : rows.valid contents) (lane : Lane) (index : Index) (fuel : Nat) (version : Version) :
    contents (observationVersion observed rows capacity lane index fuel version) lane index =
      contents version lane index := by
  induction fuel generalizing version with
  | zero => rfl
  | succ fuel ih =>
    rw [observationVersion]
    split
    · rfl
    · split
      · rfl
      · rename_i row retained
        by_cases follow : row.child = version ∧ row.parent < version ∧ row.span.disjointPoint index
        · rw [if_pos follow, ih]
          have frame := (valid _ row retained).2 lane index follow.2.2
          simpa only [follow.1] using frame.symm
        · rw [if_neg follow]

def readObservation (observed : Observations Value) (rows : RetainedRows)
    (capacity fuel : Nat) (version : Version) (lane : Lane) (index : Index) : Option Value :=
  observed (observationVersion observed rows capacity lane index fuel version) lane index

theorem read_observation_sound {contents : Version → Contents Value}
    (observed : Observations Value) (rows : RetainedRows) (capacity fuel : Nat)
    (known : observed.valid contents) (frames : rows.valid contents)
    {version : Version} {lane : Lane} {index : Index} {value : Value}
    (found : readObservation observed rows capacity fuel version lane index = some value) :
    contents version lane index = value := by
  have result := known _ _ _ _ found
  rwa [observation_version_sound observed rows capacity frames lane index fuel version] at result

abbrev Words := Nat → Nat

def versionBase : Nat := 11529215046068469760

def encodedVersion (version : Version) : Nat := versionBase + 1 + version

private theorem encodedVersion_above_base (version : Version) : versionBase < encodedVersion version := by
  unfold encodedVersion
  omega

private theorem encodedVersion_earlier {earlier later : Version} (age : earlier < later) :
    encodedVersion earlier < encodedVersion later :=
  Nat.add_lt_add_left age (versionBase + 1)

def publishWord (flow : Words) (extent slot next : Nat) : Bool × Words :=
  if slot < extent ∧ versionBase < flow slot ∧ flow slot < next then
    (true, fun other => if other = slot then next else flow other)
  else (false, flow)

theorem publish_word_rejected (flow : Words) (extent slot next : Nat)
    (invalid : ¬ (slot < extent ∧ versionBase < flow slot ∧ flow slot < next)) :
    publishWord flow extent slot next = (false, flow) := by
  simp [publishWord, invalid]

-- The flow table uses a distinct live slot for every root. Its entry table
-- occupies other slots. A precise write also satisfies these publication laws.
theorem publish_word_matches_version (state : Versions Value) (valid : state.valid)
    (root : Root) (replacement : Contents Value) (flow : Words) (extent : Nat)
    (liveSlot entrySlot : Root → Nat) (liveDistinct : Function.Injective liveSlot)
    (entrySeparate : ∀ other, entrySlot other ≠ liveSlot root)
    (inBounds : liveSlot root < extent)
    (current : ∀ other, flow (liveSlot other) = encodedVersion (state.current other)) :
    let result := publishWord flow extent (liveSlot root) (encodedVersion state.next)
    result.1 = true ∧
      (∀ other, result.2 (liveSlot other) =
        encodedVersion ((state.publish root replacement).current other)) ∧
      (∀ other, result.2 (entrySlot other) = flow (entrySlot other)) := by
  have admitted : liveSlot root < extent ∧ versionBase < flow (liveSlot root) ∧
      flow (liveSlot root) < encodedVersion state.next := by
    rw [current root]
    exact ⟨inBounds, encodedVersion_above_base _, encodedVersion_earlier (valid.1 root)⟩
  simp only [publishWord, if_pos admitted, true_and]
  constructor
  · intro other
    by_cases same : other = root
    · simp [same, Versions.publish]
    · have separate : liveSlot other ≠ liveSlot root := fun equality =>
        same (liveDistinct equality)
      simp [separate, same, current, Versions.publish]
  · intro other
    simp [entrySeparate other]

def retainedParentWord (words : Words) (extent slot child : Nat) : Nat :=
  if slot + 1 < extent ∧ words slot = child ∧
      versionBase < words (slot + 1) ∧ words (slot + 1) < child then
    words (slot + 1)
  else 0

theorem retained_parent_word_rejects_reused_slot (words : Words) (extent slot child : Nat)
    (reused : words slot ≠ child) : retainedParentWord words extent slot child = 0 := by
  simp [retainedParentWord, reused]

theorem retained_parent_word_matches_disjoint_history {contents : Version → Contents Value}
    (edge : WriteRow) (valid : edge.valid contents) (words : Words) (extent slot : Nat)
    (bounded : slot + 1 < extent) (child : words slot = encodedVersion edge.child)
    (parent : words (slot + 1) = encodedVersion edge.parent) (lane : Lane) (index : Index)
    (disjoint : edge.span.disjointPoint index) :
    retainedParentWord words extent slot (encodedVersion edge.child) = encodedVersion edge.parent ∧
      contents edge.child lane index = contents edge.parent lane index := by
  have eligible : slot + 1 < extent ∧ words slot = encodedVersion edge.child ∧
      versionBase < words (slot + 1) ∧ words (slot + 1) < encodedVersion edge.child := by
    refine ⟨bounded, child, ?_, ?_⟩
    · rw [parent]
      exact encodedVersion_above_base _
    · rw [parent]
      exact encodedVersion_earlier valid.1
  exact ⟨by rw [retainedParentWord, if_pos eligible, parent], valid.2 lane index disjoint⟩

private def radixFromLow (radix : Nat) : List Nat → Nat
  | [] => 0
  | digit :: rest => radix * radixFromLow radix rest + digit

private theorem radixFromLow_injective (radix : Nat) (positive : 0 < radix)
    (left right : List Nat) (width : left.length = right.length)
    (leftFits : ∀ digit ∈ left, digit < radix) (rightFits : ∀ digit ∈ right, digit < radix)
    (value : radixFromLow radix left = radixFromLow radix right) : left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons a left ih =>
    cases right with
    | nil => simp at width
    | cons b right =>
      have low := congrArg (· % radix) value
      simp only [radixFromLow, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (leftFits a (List.mem_cons_self ..)),
        Nat.mod_eq_of_lt (rightFits b (List.mem_cons_self ..))] at low
      have rest : radixFromLow radix left = radixFromLow radix right := by
        simp only [radixFromLow, low] at value
        exact Nat.eq_of_mul_eq_mul_left positive (Nat.add_right_cancel value)
      have equal := ih right (Nat.succ.inj width)
        (fun digit member => leftFits digit (List.mem_cons_of_mem a member))
        (fun digit member => rightFits digit (List.mem_cons_of_mem b member)) rest
      rw [low, equal]

private theorem radixFromLow_foldr (radix : Nat) (digits : List Nat) :
    radixFromLow radix digits = digits.foldr (fun digit value => radix * value + digit) 0 := by
  induction digits with
  | nil => rfl
  | cons digit rest ih => simp [radixFromLow, ih]

private theorem radixFromLow_reverse (radix : Nat) (digits : List Nat) :
    radixFromLow radix digits.reverse = digits.foldl (fun value digit => radix * value + digit) 0 := by
  rw [radixFromLow_foldr, List.foldr_reverse]

-- A fixed-width window and its value may be substituted both ways when
-- both sides use a consecutive alphabet with the same radix and bias.
theorem fixed_radix_fold_injective (radix : Nat) (positive : 0 < radix)
    (left right : List Nat) (width : left.length = right.length)
    (leftFits : ∀ digit ∈ left, digit < radix) (rightFits : ∀ digit ∈ right, digit < radix)
    (value : left.foldl (fun acc digit => radix * acc + digit) 0 =
      right.foldl (fun acc digit => radix * acc + digit) 0) : left = right := by
  have equal := radixFromLow_injective radix positive left.reverse right.reverse
    (by simpa using width)
    (fun digit member => leftFits digit (List.mem_reverse.mp member))
    (fun digit member => rightFits digit (List.mem_reverse.mp member))
    (by simpa only [radixFromLow_reverse] using value)
  simpa using congrArg List.reverse equal

private def oldPoint : Observations Int :=
  fun version lane index => if version = 4 ∧ lane = 1 ∧ index = 5 then some 17 else none

example : readObservation oldPoint
    (fun slot => if slot = 0 then some ⟨8, 4, ⟨0, 1⟩⟩ else none)
    2 5 6 1 5 = none := by decide

example : readObservation oldPoint
    (fun slot => if slot = 0 then some ⟨6, 4, ⟨5, 1⟩⟩ else none)
    2 5 6 1 5 = none := by decide

example : readObservation oldPoint
    (fun slot => if slot = 0 then some ⟨6, 5, ⟨0, 1⟩⟩ else some ⟨5, 4, ⟨10, 1⟩⟩)
    2 5 6 1 5 = some 17 := by decide

end Truss.SequenceVersions
