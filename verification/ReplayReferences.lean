import ReplayArena

namespace Truss.ReplayReferences

open ReplayArena

/-! Reference counting for the Truss replay arena. The count scan increments
the two operands sequentially. A saved step word stores its assigned slot in
the high half and the number of remaining operand uses in the low half. -/

def increment (references : References) (step : Nat) : References :=
  updateReference references step (references step + 1)

def countCommand (references : References) (command : Command) : References :=
  match command.parents with
  | none => references
  | some (left, right) => increment (increment references left) right

def countPass (references : References) (commands : List Command) : References :=
  commands.foldl countCommand references

theorem countCommand_refines (references : References) (command : Command) (step : Nat) :
    countCommand references command step = references step + command.uses step := by
  cases parent : command.parents with
  | none => simp [countCommand, Command.uses, parent]
  | some parents =>
    obtain ⟨left, right⟩ := parents
    by_cases first : left = step <;> by_cases second : right = step
    · subst left; subst right
      simp [countCommand, Command.uses, parent, increment, updateReference, Nat.add_assoc]
    · subst left
      simp [countCommand, Command.uses, parent, increment, updateReference, second, Ne.symm second]
    · subst right
      simp [countCommand, Command.uses, parent, increment, updateReference, first, Ne.symm first]
    · simp [countCommand, Command.uses, parent, increment, updateReference, first, second,
        Ne.symm first, Ne.symm second]

private theorem sum_from (commands : List Command) (step count : Nat) :
    commands.foldl (fun sum command => sum + command.uses step) count = count + countUses commands step := by
  induction commands generalizing count with
  | nil => simp [countUses]
  | cons command rest ih =>
    simp only [List.foldl_cons, countUses, Nat.zero_add]
    rw [ih, ih (command.uses step), Nat.add_assoc]

theorem countUses_cons (command : Command) (remaining : List Command) (step : Nat) :
    countUses (command :: remaining) step = command.uses step + countUses remaining step := by
  simp only [countUses, List.foldl_cons, Nat.zero_add]
  exact sum_from remaining step (command.uses step)

theorem countPass_refines (references : References) (commands : List Command) (step : Nat) :
    countPass references commands step = references step + countUses commands step := by
  induction commands generalizing references with
  | nil => simp [countPass, countUses]
  | cons command rest ih =>
    change countPass (countCommand references command) rest step = _
    rw [ih, countCommand_refines, countUses_cons, Nat.add_assoc]

theorem countPass_fits (commands : List Command) (length : commands.length ≤ maxSteps) (step : Nat) :
    countPass (fun _ => 0) commands step ≤ 2 * maxSteps ∧
    countPass (fun _ => 0) commands step < referenceRadix := by
  have bound := countUses_bound commands step
  rw [countPass_refines, Nat.zero_add]
  simp only [maxSteps, referenceRadix] at *
  omega

theorem countPass_initializes (commands : List Command) :
    countPass (fun _ => 0) commands = (initialized commands).references := by
  funext step
  simp [countPass_refines, initialized]

theorem countPass_increment_fits (processed : List Command) (length : processed.length ≤ maxSteps) (step : Nat) :
    countPass (fun _ => 0) processed step + 2 < 2 ^ 32 := by
  have bounded := (countPass_fits processed length step).1
  unfold maxSteps at bounded
  omega

theorem ordered_parents {index left right : Nat} {command : Command} {remaining : List Command}
    (ordered : wellOrdered index (command :: remaining) = true)
    (parents : command.parents = some (left, right)) : left < index ∧ right < index := by
  have valid : (left < index ∧ right < index) ∧ wellOrdered (index + 1) remaining = true := by
    simpa [wellOrdered, parents] using ordered
  exact valid.1

theorem count_addresses {index left right : Nat} {command : Command} {remaining : List Command}
    (ordered : wellOrdered index (command :: remaining) = true)
    (parents : command.parents = some (left, right)) (indexBound : index < maxSteps) :
    left < maxSteps ∧ right < maxSteps := by
  obtain ⟨first, second⟩ := ordered_parents ordered parents
  omega

def packed (slot count : Nat) : Nat := referenceRadix * (slot + 1) + count

theorem packed_fits (slot count : Nat) (row : slot < arenaRows) (bounded : count ≤ 2 * maxSteps) :
    packed slot count < 2 ^ 32 := by
  unfold packed arenaRows referenceRadix maxSteps at *
  omega

theorem packed_count (slot count : Nat) (bounded : count ≤ 2 * maxSteps) :
    packed slot count % referenceRadix = count := by
  unfold packed referenceRadix maxSteps at *
  omega

theorem packed_row (slot count : Nat) (row : slot < arenaRows) (bounded : count ≤ 2 * maxSteps) :
    decodeSlot (packed slot count) = some slot := decodeSlot_packed slot count row bounded

theorem flag_address (slot : Nat) (inside : slot < arenaRows) : flagBase + slot < arenaWords := by
  unfold arenaWords
  omega

theorem data_address (slot column : Nat) (inside : slot < arenaRows) (active : column ≤ 64) :
    address slot column + 1 < flagBase := by
  unfold address flagBase rowStride
  omega

theorem save_packs (arena : Arena) (step slot count : Nat) (exactCount : arena.references step = count)
    (positive : 0 < count) (bounded : count ≤ 2 * maxSteps) (row : slot < arenaRows) :
    save arena step slot = some ⟨writeWord arena.rows (flagBase + slot) oneWord,
      updateReference arena.references step (packed slot count)⟩ := by
  have fits : count + referenceRadix * (slot + 1) < 2 ^ 32 := by
    simpa [packed, Nat.add_comm] using packed_fits slot count row bounded
  simp [save, exactCount, Nat.ne_of_gt positive, fits, row, packed, Nat.add_comm]

theorem release_packed (arena : Arena) (step slot count : Nat)
    (exactCount : arena.references step = packed slot count) (positive : 0 < count)
    (bounded : count ≤ 2 * maxSteps) (row : slot < arenaRows) :
    release arena step = some
      ⟨if count = 1 then writeWord arena.rows (flagBase + slot) zeroWord else arena.rows,
        updateReference arena.references step (packed slot (count - 1))⟩ := by
  have nonzero : packed slot count ≠ 0 := by unfold packed; omega
  have remaining : packed slot count - 1 = packed slot (count - 1) := by unfold packed; omega
  have countLeft := packed_count slot (count - 1) (by omega)
  have slotLeft := packed_row slot (count - 1) row (by omega)
  unfold release
  rw [exactCount, if_neg nonzero]
  simp only [remaining, countLeft]
  by_cases last : count = 1
  · have empty : count - 1 = 0 := by omega
    rw [if_pos empty, slotLeft, if_pos last]
    rfl
  · have more : count - 1 ≠ 0 := by omega
    simp [more, last]

def decrement (needed : Nat → Nat) (parent step : Nat) : Nat :=
  needed step - (if step = parent then 1 else 0)

-- The invariant speaks only about steps which have already run and still
-- have outstanding uses. A dead step may retain its high half in the table.
structure LiveAt (arena : Arena) (index : Nat) (needed slots : Nat → Nat) : Prop where
  packedWord : ∀ step, step < index → 0 < needed step →
    slots step < arenaRows ∧ arena.references step = packed (slots step) (needed step) ∧
    arena.rows (flagBase + slots step) = oneWord
  distinct : ∀ left right, left < index → right < index → 0 < needed left → 0 < needed right →
    slots left = slots right → left = right

theorem live_decode {arena : Arena} {index : Nat} {needed slots : Nat → Nat}
    (live : LiveAt arena index needed slots) (step : Nat) (earlier : step < index)
    (positive : 0 < needed step) (bounded : needed step ≤ 2 * maxSteps) :
    decodeSlot (arena.references step) = some (slots step) := by
  obtain ⟨inside, word, _⟩ := live.packedWord step earlier positive
  rw [word]
  exact packed_row _ _ inside bounded

theorem release_live {arena : Arena} {index : Nat} {needed slots : Nat → Nat}
    (live : LiveAt arena index needed slots) (parent : Nat) (earlier : parent < index)
    (positive : 0 < needed parent) (bounded : needed parent ≤ 2 * maxSteps) :
    ∃ after, release arena parent = some after ∧ LiveAt after index (decrement needed parent) slots ∧
      (∀ step, step ≠ parent → after.references step = arena.references step) ∧
      (∀ cell, arena.rows cell = zeroWord → after.rows cell = zeroWord) := by
  obtain ⟨parentSlot, word, _⟩ := live.packedWord parent earlier positive
  refine ⟨⟨_, _⟩, release_packed arena parent (slots parent) (needed parent) word positive bounded parentSlot, ?_, ?_, ?_⟩
  rotate_left
  · intro step different
    simp [updateReference, different]
  · intro cell free
    change (if needed parent = 1 then writeWord arena.rows (flagBase + slots parent) zeroWord else arena.rows)
      cell = zeroWord
    by_cases last : needed parent = 1 <;> simp [last, writeWord, free]
  constructor
  · intro step before remains
    have stays : 0 < needed step := by unfold decrement at remains; omega
    obtain ⟨inside, entry, occupied⟩ := live.packedWord step before stays
    refine ⟨inside, ?_, ?_⟩
    · by_cases same : step = parent
      · subst step; simp [updateReference, decrement]
      · simp [updateReference, decrement, same, entry]
    · by_cases last : needed parent = 1
      · have different : step ≠ parent := by
          intro same
          subst step
          simp [decrement, last] at remains
        have differentSlot : slots step ≠ slots parent := by
          intro same
          exact different (live.distinct step parent before earlier stays positive same)
        change (if needed parent = 1 then writeWord arena.rows (flagBase + slots parent) zeroWord else arena.rows)
          (flagBase + slots step) = oneWord
        simp [last, writeWord, differentSlot, occupied]
      · change (if needed parent = 1 then writeWord arena.rows (flagBase + slots parent) zeroWord else arena.rows)
          (flagBase + slots step) = oneWord
        simp [last, occupied]
  · intro left right leftEarlier rightEarlier leftRemaining rightRemaining same
    apply live.distinct left right leftEarlier rightEarlier _ _ same
    · unfold decrement at leftRemaining; omega
    · unfold decrement at rightRemaining; omega

theorem release_parents_tracks_suffix {arena : Arena} {index : Nat} {slots : Nat → Nat}
    (command : Command) (remaining : List Command)
    (ordered : wellOrdered index (command :: remaining) = true)
    (length : (command :: remaining).length ≤ maxSteps)
    (live : LiveAt arena index (countUses (command :: remaining)) slots) :
    ∃ after, releaseParents arena command = some after ∧ LiveAt after index (countUses remaining) slots ∧
      (∀ step, index ≤ step → after.references step = arena.references step) ∧
      (∀ cell, arena.rows cell = zeroWord → after.rows cell = zeroWord) := by
  cases parents : command.parents with
  | none =>
    refine ⟨arena, by simp [releaseParents, parents], ?_, fun _ _ => rfl, fun _ free => free⟩
    have same : countUses (command :: remaining) = countUses remaining := by
      funext step
      simp [countUses_cons, Command.uses, parents]
    simpa [same] using live
  | some pair =>
    obtain ⟨left, right⟩ := pair
    obtain ⟨leftEarlier, rightEarlier⟩ := ordered_parents ordered parents
    let needed := countUses (command :: remaining)
    have bound (step : Nat) : needed step ≤ 2 * maxSteps := by
      have counted := countUses_bound (command :: remaining) step
      unfold needed
      omega
    have first : 0 < needed left := by
      simp [needed, countUses_cons, Command.uses, parents]
      omega
    obtain ⟨afterLeft, released, liveAfterLeft, leftUnchanged, leftFree⟩ :=
      release_live live left leftEarlier first (bound left)
    have second : 0 < decrement needed left right := by
      by_cases same : left = right
      · subst right
        simp [decrement, needed, countUses_cons, Command.uses, parents]
        omega
      · simp [decrement, needed, countUses_cons, Command.uses, parents, same, Ne.symm same]
        omega
    have secondBound : decrement needed left right ≤ 2 * maxSteps := by
      unfold decrement
      have counted := bound right
      omega
    obtain ⟨after, releasedRight, liveAfter, rightUnchanged, rightFree⟩ :=
      release_live liveAfterLeft right rightEarlier second secondBound
    refine ⟨after, by simp [releaseParents, parents, released, releasedRight], ?_, ?_, ?_⟩
    rotate_left
    · intro step future
      exact (rightUnchanged step (by omega)).trans (leftUnchanged step (by omega))
    · intro cell free
      exact rightFree cell (leftFree cell free)
    have consumed : decrement (decrement needed left) right = countUses remaining := by
      funext step
      by_cases first : step = left <;> by_cases second : step = right <;>
        simp [decrement, needed, countUses_cons, Command.uses, parents, first, second,
          eq_comm] <;> omega
    change LiveAt after index (decrement (decrement needed left) right) slots at liveAfter
    rwa [consumed] at liveAfter

structure Ready (arena : Arena) (index : Nat) (remaining : List Command) (slots : Nat → Nat) : Prop where
  live : LiveAt arena index (countUses remaining) slots
  pending : ∀ step, index ≤ step → arena.references step = countUses remaining step

private theorem same_word_impossible : oneWord ≠ zeroWord := by decide

private theorem occupied_ne_free (rows : Memory) (used openSlot : Nat)
    (occupied : rows (flagBase + used) = oneWord) (free : rows (flagBase + openSlot) = zeroWord) :
    used ≠ openSlot := by
  intro same
  subst used
  exact same_word_impossible (occupied.symm.trans free)

theorem save_ready {arena : Arena} {index slot : Nat} {remaining : List Command} {slots : Nat → Nat}
    (ready : Ready arena index remaining slots) (length : remaining.length ≤ maxSteps)
    (validSlot : slot < arenaRows) (free : arena.rows (flagBase + slot) = zeroWord) :
    ∃ next, save arena index slot = some next ∧
      Ready next (index + 1) remaining (updateReference slots index slot) := by
  let count := countUses remaining index
  have exactCount : arena.references index = count := ready.pending index (by omega)
  have countBound : count ≤ 2 * maxSteps := by
    have bound := countUses_bound remaining index
    unfold count
    omega
  by_cases empty : count = 0
  · refine ⟨arena, by simp [save, exactCount, empty], ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro step earlier used
      have different : step ≠ index := by
        intro same
        subst step
        exact (Nat.ne_of_gt used) empty
      simpa [updateReference, different] using ready.live.packedWord step (by omega) used
    · intro left right earlierLeft earlierRight usesLeft usesRight equal
      have leftDifferent : left ≠ index := by
        intro same
        subst left
        exact (Nat.ne_of_gt usesLeft) empty
      have rightDifferent : right ≠ index := by
        intro same
        subst right
        exact (Nat.ne_of_gt usesRight) empty
      exact ready.live.distinct left right (by omega) (by omega) usesLeft usesRight
        (by simpa [updateReference, leftDifferent, rightDifferent] using equal)
    · intro step later
      exact ready.pending step (by omega)
  · have positive : 0 < count := by omega
    let next : Arena := ⟨writeWord arena.rows (flagBase + slot) oneWord,
      updateReference arena.references index (packed slot count)⟩
    refine ⟨next, save_packs arena index slot count exactCount positive countBound validSlot,
      ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro step earlier used
      by_cases same : step = index
      · subst step
        simp [next, updateReference, validSlot, writeWord, count]
      · obtain ⟨inside, word, occupied⟩ := ready.live.packedWord step (by omega) used
        have separate := occupied_ne_free arena.rows (slots step) slot occupied free
        simp [next, updateReference, same, inside, word, writeWord, separate, occupied]
    · intro left right earlierLeft earlierRight usesLeft usesRight equal
      by_cases leftSame : left = index <;> by_cases rightSame : right = index
      · omega
      · subst left
        obtain ⟨_, _, occupied⟩ := ready.live.packedWord right (by omega) usesRight
        have separate := occupied_ne_free arena.rows (slots right) slot occupied free
        exact (separate (by simpa [updateReference, rightSame] using equal.symm)).elim
      · subst right
        obtain ⟨_, _, occupied⟩ := ready.live.packedWord left (by omega) usesLeft
        have separate := occupied_ne_free arena.rows (slots left) slot occupied free
        exact (separate (by simpa [updateReference, leftSame] using equal)).elim
      · exact ready.live.distinct left right (by omega) (by omega) usesLeft usesRight
          (by simpa [updateReference, leftSame, rightSame] using equal)
    · intro step later
      have different : step ≠ index := by omega
      simp [next, updateReference, different, ready.pending step (by omega)]

set_option maxRecDepth 4096 in
theorem finish_written {input : Inputs} {arena : Arena} {index destination : Nat}
    {slots : Nat → Nat} {command : Command} {remaining : List Command}
    {step : AffineReplay.Step} {rows : Memory}
    (ready : Ready arena index (command :: remaining) slots)
    (ordered : wellOrdered index (command :: remaining) = true)
    (length : (command :: remaining).length ≤ maxSteps) (columns : input.symbols ≤ 64)
    (opened : openSlot arena.rows = some destination)
    (written : executeStep input arena.rows destination step = some rows) :
    ∃ after, releaseParents ⟨rows, arena.references⟩ command = some after ∧
      Ready after index remaining slots ∧ destination < arenaRows ∧
      after.rows (flagBase + destination) = zeroWord := by
  have validDestination := openSlot_bound opened
  have free : arena.rows (flagBase + destination) = zeroWord := by
    unfold openSlot at opened
    have checked := List.find?_some (p := fun slot => decide (arena.rows (flagBase + slot) = zeroWord)) opened
    exact of_decide_eq_true checked
  let writtenArena : Arena := ⟨rows, arena.references⟩
  have flags := executeStep_preserves_flags input arena.rows destination step columns written
  have stillLive : LiveAt writtenArena index (countUses (command :: remaining)) slots := by
    refine ⟨?_, ready.live.distinct⟩
    intro step earlier used
    obtain ⟨slot, word, occupied⟩ := ready.live.packedWord step earlier used
    exact ⟨slot, word, (flags _).trans occupied⟩
  obtain ⟨after, released, live, references, freeFlags⟩ :=
    release_parents_tracks_suffix command remaining ordered length stillLive
  refine ⟨after, released, ⟨live, ?_⟩, validDestination, freeFlags _ ((flags _).trans free)⟩
  intro step later
  have unused : command.uses step = 0 := by
    cases parents : command.parents with
    | none => simp [Command.uses, parents]
    | some pair =>
      obtain ⟨left, right⟩ := pair
      obtain ⟨first, second⟩ := ordered_parents ordered parents
      have leftDifferent : left ≠ step := by omega
      have rightDifferent : right ≠ step := by omega
      simp [Command.uses, parents, leftDifferent, rightDifferent]
  have unchanged := references step later
  change after.references step = arena.references step at unchanged
  rw [unchanged, ready.pending step later, countUses_cons, unused, Nat.zero_add]

theorem process_ready {input : Inputs} {arena : Arena} {index : Nat} {slots : Nat → Nat}
    {command : Command} {remaining : List Command} {completed : Completed}
    (ready : Ready arena index (command :: remaining) slots)
    (ordered : wellOrdered index (command :: remaining) = true)
    (length : (command :: remaining).length ≤ maxSteps) (columns : input.symbols ≤ 64)
    (success : process input arena command = some completed) :
    Ready completed.arena index remaining slots ∧ completed.slot < arenaRows ∧
      completed.arena.rows (flagBase + completed.slot) = zeroWord := by
  cases opened : openSlot arena.rows with
  | none => simp [process, opened] at success
  | some destination =>
    cases routed : routedStep input arena command with
    | none => simp [process, opened, routed] at success
    | some step =>
      cases written : executeStep input arena.rows destination step with
      | none => simp [process, opened, routed, written] at success
      | some rows =>
        obtain ⟨after, released, nextReady, slot, free⟩ :=
          finish_written ready ordered length columns opened written
        have same : Completed.mk destination step after = completed := by
          simpa [process, opened, routed, written, released] using success
        subst completed
        exact ⟨nextReady, slot, free⟩

-- A reached iteration is the initial count table or the result of successful
-- source row work, both releases, and saving the prior result when needed.
inductive Reached (input : Inputs) (commands : List Command) : Nat → List Command → Arena → Prop where
  | initial : Reached input commands 0 commands (initialized commands)
  | next {index command remaining arena completed next} :
    Reached input commands index (command :: remaining) arena →
    process input arena command = some completed → save completed.arena index completed.slot = some next →
    Reached input commands (index + 1) remaining next

theorem reached_ready {input : Inputs} {commands remaining : List Command} {index : Nat} {arena : Arena}
    (reached : Reached input commands index remaining arena)
    (ordered : wellOrdered 0 commands = true) (length : commands.length ≤ maxSteps)
    (columns : input.symbols ≤ 64) :
    wellOrdered index remaining = true ∧ index + remaining.length = commands.length ∧
      ∃ slots, Ready arena index remaining slots := by
  induction reached with
  | initial =>
    refine ⟨ordered, by omega, fun _ => 0, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro step earlier; omega
    · intro left right earlier; omega
    · intro step _; rfl
  | @next index command remaining arena completed next reached worked saved ih =>
    obtain ⟨orderedNow, size, slots, ready⟩ := ih
    have bounded : (command :: remaining).length ≤ maxSteps := by omega
    obtain ⟨after, destination, free⟩ := process_ready ready orderedNow bounded columns worked
    obtain ⟨recorded, exactly, nextReady⟩ := save_ready after (by simp at bounded; omega) destination free
    have equal : recorded = next := Option.some.inj (exactly.symm.trans saved)
    subst recorded
    refine ⟨?_, by simp at size; omega, _, nextReady⟩
    have both : (_ && wellOrdered (index + 1) remaining) = true := orderedNow
    exact ((by simpa using both : _ ∧ wellOrdered (index + 1) remaining = true)).2

theorem reached_parents_packed {input : Inputs} {commands remaining : List Command}
    {index left right : Nat} {arena : Arena} {command : Command}
    (reached : Reached input commands index (command :: remaining) arena)
    (ordered : wellOrdered 0 commands = true) (length : commands.length ≤ maxSteps)
    (columns : input.symbols ≤ 64) (parents : command.parents = some (left, right)) :
    left < maxSteps ∧ right < maxSteps ∧ ∃ leftSlot rightSlot,
      leftSlot < arenaRows ∧ rightSlot < arenaRows ∧
      decodeSlot (arena.references left) = some leftSlot ∧ decodeSlot (arena.references right) = some rightSlot := by
  obtain ⟨orderedNow, size, slots, ready⟩ := reached_ready reached ordered length columns
  have indexBound : index < maxSteps := by simp at size; omega
  obtain ⟨leftAddress, rightAddress⟩ := count_addresses orderedNow parents indexBound
  obtain ⟨first, second⟩ := ordered_parents orderedNow parents
  have countBound (parent : Nat) : countUses (command :: remaining) parent ≤ 2 * maxSteps := by
    have counted := countUses_bound (command :: remaining) parent
    omega
  have leftLive : 0 < countUses (command :: remaining) left := by
    simp [countUses_cons, Command.uses, parents]
    omega
  have rightLive : 0 < countUses (command :: remaining) right := by
    simp [countUses_cons, Command.uses, parents]
    omega
  have leftSlot := (ready.live.packedWord left first leftLive).1
  have rightSlot := (ready.live.packedWord right second rightLive).1
  exact ⟨leftAddress, rightAddress, slots left, slots right, leftSlot, rightSlot,
    live_decode ready.live left first leftLive (countBound left),
    live_decode ready.live right second rightLive (countBound right)⟩

theorem reached_written_advances {input : Inputs} {commands remaining : List Command}
    {index destination : Nat} {arena : Arena} {command : Command}
    {step : AffineReplay.Step} {rows : Memory}
    (reached : Reached input commands index (command :: remaining) arena)
    (ordered : wellOrdered 0 commands = true) (length : commands.length ≤ maxSteps)
    (columns : input.symbols ≤ 64) (opened : openSlot arena.rows = some destination)
    (routed : routedStep input arena command = some step)
    (written : executeStep input arena.rows destination step = some rows) :
    index < maxSteps ∧ ∃ after next,
      process input arena command = some ⟨destination, step, after⟩ ∧
      save after index destination = some next ∧ Reached input commands (index + 1) remaining next := by
  obtain ⟨orderedNow, size, _, ready⟩ := reached_ready reached ordered length columns
  have bounded : (command :: remaining).length ≤ maxSteps := by omega
  obtain ⟨after, released, readyAfter, slot, free⟩ :=
    finish_written ready orderedNow bounded columns opened written
  obtain ⟨next, saved, _⟩ := save_ready readyAfter (by simp at bounded; omega) slot free
  have processed : process input arena command = some ⟨destination, step, after⟩ := by
    simp [process, opened, routed, written, released]
  exact ⟨by simp at size; omega, after, next, processed, saved, .next reached processed saved⟩

end Truss.ReplayReferences
