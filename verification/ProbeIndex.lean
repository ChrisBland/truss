import Std.Tactic

namespace Truss.ProbeIndex

abbrev Buckets := Nat → Nat

def slot (extent home distance : Nat) : Nat := (home + distance) % extent

def reached (buckets : Buckets) (extent home marker : Nat) : Prop :=
  ∃ distance < extent, buckets (slot extent home distance) = marker ∧
    ∀ prior < distance, 0 < buckets (slot extent home prior)

def indexed {Key : Type} (buckets : Buckets) (extent used : Nat) (home : Key → Nat)
    (rows : Nat → Key) : Prop :=
  ∀ row < used, reached buckets extent (home (rows row)) (row + 1)

theorem direct_slot {extent home distance : Nat} (beforeWrap : home + distance < extent) :
    slot extent home distance = home + distance :=
  Nat.mod_eq_of_lt beforeWrap

theorem wrapped_slot {extent home distance : Nat} (homeFits : home < extent)
    (distanceFits : distance < extent) (afterWrap : extent ≤ home + distance) :
    slot extent home distance = home + distance - extent := by
  unfold slot
  rw [Nat.mod_eq_sub_mod afterWrap, Nat.mod_eq_of_lt (by omega)]

/-- Branch form used by the transparent source model. Subtraction in the
    second branch avoids evaluating an overflowing word sum at a wrap. -/
def splitSlot (extent home distance : Nat) : Nat :=
  if distance < extent - home then home + distance else distance - (extent - home)

theorem splitSlot_eq {extent home distance : Nat} (homeFits : home < extent)
    (distanceFits : distance < extent) : splitSlot extent home distance = slot extent home distance := by
  unfold splitSlot
  split
  · rw [direct_slot (by omega)]
  · rw [wrapped_slot homeFits distanceFits (by omega)]
    omega

def reachedBySplit (buckets : Buckets) (extent home marker : Nat) : Prop :=
  ∃ distance < extent, buckets (splitSlot extent home distance) = marker ∧
    ∀ prior < distance, 0 < buckets (splitSlot extent home prior)

theorem reachedBySplit_iff (buckets : Buckets) {extent home marker : Nat} (homeFits : home < extent) :
    reachedBySplit buckets extent home marker ↔ reached buckets extent home marker := by
  constructor
  · rintro ⟨distance, fits, present, each⟩
    refine ⟨distance, fits, ?_, ?_⟩
    · simpa only [splitSlot_eq homeFits fits] using present
    · intro prior earlier
      simpa only [splitSlot_eq homeFits (Nat.lt_trans earlier fits)] using each prior earlier
  · rintro ⟨distance, fits, present, each⟩
    refine ⟨distance, fits, ?_, ?_⟩
    · simpa only [splitSlot_eq homeFits fits] using present
    · intro prior earlier
      simpa only [splitSlot_eq homeFits (Nat.lt_trans earlier fits)] using each prior earlier

/-- The named home is a witness for the same exact remainder. An empty ring
    admits only an empty indexed prefix. -/
theorem witnessed_home_index_iff {Key : Type} (buckets : Buckets) (extent used : Nat)
    (hash : Key → Nat) (rows : Nat → Key) :
    (∀ row < used, ∃ home < extent, home = hash (rows row) % extent ∧
      reachedBySplit buckets extent home (row + 1)) ↔
    indexed buckets extent used (fun key => hash key % extent) rows := by
  constructor
  · intro witnesses row fits
    obtain ⟨home, homeFits, equals, reachable⟩ := witnesses row fits
    change reached buckets extent (hash (rows row) % extent) (row + 1)
    rw [← equals]
    exact (reachedBySplit_iff buckets homeFits).mp reachable
  · intro previous row fits
    obtain ⟨distance, distanceFits, present, path⟩ := previous row fits
    let home := hash (rows row) % extent
    have homeFits : home < extent := Nat.mod_lt _ (by omega)
    exact ⟨home, homeFits, rfl, (reachedBySplit_iff buckets homeFits).mpr
      ⟨distance, distanceFits, present, path⟩⟩

private theorem write_vacant_keeps_positive (buckets : Buckets) (vacant marker index : Nat)
    (zero : buckets vacant = 0) (occupied : 0 < buckets index) :
    (if index = vacant then marker else buckets index) = buckets index := by
  split
  · rename_i same
    subst index
    omega
  · rfl

-- Establish a new marker only after proving an old vacant slot and every
-- cell in the open probe prefix. The same local write preserves old paths.
theorem publish_first_vacancy (buckets : Buckets) (extent home distance marker : Nat)
    (fits : distance < extent) (vacant : buckets (slot extent home distance) = 0)
    (openPath : ∀ prior < distance, 0 < buckets (slot extent home prior)) :
    let next := fun index => if index = slot extent home distance then marker else buckets index
    reached next extent home marker ∧
      ∀ oldHome oldMarker, 0 < oldMarker → reached buckets extent oldHome oldMarker →
        reached next extent oldHome oldMarker := by
  dsimp
  constructor
  · refine ⟨distance, fits, if_pos rfl, ?_⟩
    intro prior before
    dsimp only
    rw [write_vacant_keeps_positive _ _ _ _ vacant (openPath prior before)]
    exact openPath prior before
  · intro oldHome oldMarker oldPositive old
    rcases old with ⟨rank, within, markerAt, path⟩
    have positiveAt : 0 < buckets (slot extent oldHome rank) := by rw [markerAt]; exact oldPositive
    refine ⟨rank, within, ?_, ?_⟩
    · dsimp only
      rw [write_vacant_keeps_positive _ _ _ _ vacant positiveAt, markerAt]
    · intro prior before
      dsimp only
      rw [write_vacant_keeps_positive _ _ _ _ vacant (path prior before)]
      exact path prior before

-- The row-to-bucket witness uses the exact key hash. For a matching key,
-- its home equals the query home, so the scanner must visit its marker.
theorem stopped_probe_visits_reachable_marker (buckets : Buckets)
    (extent home seen marker : Nat) (within : seen ≤ extent) (positive : 0 < marker)
    (stopped : seen = extent ∨ buckets (slot extent home seen) = 0)
    (reachable : reached buckets extent home marker) :
    ∃ distance < seen, buckets (slot extent home distance) = marker := by
  rcases reachable with ⟨distance, fits, present, path⟩
  refine ⟨distance, ?_, present⟩
  rcases stopped with full | emptyAt
  · omega
  by_cases before : distance < seen
  · exact before
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt before) with equal | earlier
  · subst seen
    omega
  · have nonzero := path seen earlier
    omega

theorem preserve_index_through_spelling_frame {Key : Type} (home : Key → Nat)
    (before after : Nat → Key) (buckets : Buckets) (extent used changed : Nat)
    (previous : indexed buckets extent used home before)
    (neighbors : ∀ row < used, row ≠ changed → after row = before row)
    (spelling : after changed = before changed) :
    indexed buckets extent used home after := by
  intro row fits
  by_cases same : row = changed
  · subst row
    rw [spelling]
    exact previous changed fits
  · rw [neighbors row fits same]
    exact previous row fits

theorem extend_rejected_rows {Key : Type} (rows : Nat → Key) (key : Key) (used : Nat)
    (prior : ∀ row < used, rows row ≠ key) (next : rows used ≠ key) :
    ∀ row < used + 1, rows row ≠ key := by
  intro row fits
  by_cases latest : row = used
  · simpa [latest] using next
  · exact prior row (by omega)

theorem rejected_prefix_excludes_key {Key : Type} (home : Key → Nat) (rows : Nat → Key)
    (buckets : Buckets) (extent used seen : Nat) (key : Key)
    (valid : indexed buckets extent used home rows)
    (within : seen ≤ extent)
    (stopped : seen = extent ∨ buckets (slot extent (home key) seen) = 0)
    (rejected : ∀ distance < seen, ∀ row < used,
      buckets (slot extent (home key) distance) = row + 1 → rows row ≠ key) :
    ∀ row < used, rows row ≠ key := by
  intro row admitted sameKey
  have reachable := valid row admitted
  rw [sameKey] at reachable
  rcases stopped_probe_visits_reachable_marker buckets extent (home key) seen (row + 1)
      within (Nat.zero_lt_succ row) stopped reachable with ⟨distance, before, present⟩
  exact rejected distance before row admitted present sameKey

end Truss.ProbeIndex
