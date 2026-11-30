import ReplayCanonical

namespace Truss.ReplayWire

open AffineReplay ReplayArena

abbrev PackedWord := Fin (2 ^ 64)

def maxPremises : Nat := 256
def goalTag : Nat := maxPremises
def combinationTag : Nat := goalTag + 1
def indexRadix : Nat := 32768
def pairRadix : Nat := indexRadix * indexRadix

def earlier (index : Nat) (command : Command) : Prop :=
  match command.parents with
  | none => True
  | some (left, right) => left < index ∧ right < index

def decodePackedStep (premises symbols index : Nat) (words : List PackedWord) :
    Option (Command × List PackedWord) :=
  match words with
  | [] => none
  | raw :: rest =>
    let word := raw.val
    if word < goalTag then
      if word < premises then some (.premise word false, rest) else none
    else if word = goalTag then
      some (.goal, rest)
    else
      let combination := word - combinationTag
      let left := combination % indexRadix
      let right := combination / indexRadix % indexRadix
      let pivot := combination / pairRadix
      if left < index ∧ right < index ∧ pivot < symbols then
        some (.pivot left right (pivot + 1), rest)
      else none

-- The step count pass and the execution loop use the same packed operands.
-- Premise commands normalize a copied input row on this path.
theorem decodePackedStep_meaning {premises symbols index : Nat} {raw : PackedWord}
    {rest remaining : List PackedWord} {command : Command}
    (accepted : decodePackedStep premises symbols index (raw :: rest) = some (command, remaining)) :
    remaining = rest ∧
      match command with
      | .premise source canonical =>
        canonical = false ∧ source = raw.val ∧ source < goalTag ∧ source < premises
      | .goal => raw.val = goalTag
      | .weighted .. => False
      | .pivot left right column =>
        let combination := raw.val - combinationTag
        combinationTag ≤ raw.val ∧ left = combination % indexRadix ∧
          right = combination / indexRadix % indexRadix ∧ column = combination / pairRadix + 1 ∧
          left < index ∧ right < index ∧ 0 < column ∧ column ≤ symbols := by
  simp only [decodePackedStep] at accepted
  split at accepted
  next premise =>
    split at accepted
    next inRange =>
      cases accepted
      exact ⟨rfl, rfl, rfl, premise, inRange⟩
    next => contradiction
  next notPremise =>
    split at accepted
    next goal =>
      cases accepted
      exact ⟨rfl, goal⟩
    next notGoal =>
      split at accepted
      next valid =>
        cases accepted
        have tag : combinationTag ≤ raw.val := by unfold combinationTag; omega
        exact ⟨rfl, tag, rfl, rfl, rfl, valid.1, valid.2.1,
          Nat.zero_lt_succ _, Nat.succ_le_of_lt valid.2.2⟩
      next => contradiction

private theorem decodePackedStep_checked {premises symbols index : Nat} {words remaining : List PackedWord}
    {command : Command}
    (accepted : decodePackedStep premises symbols index words = some (command, remaining)) :
    earlier index command ∧ 1 ≤ words.length ∧ remaining = words.drop 1 := by
  cases words with
  | nil => contradiction
  | cons raw rest =>
    obtain ⟨tail, meaning⟩ := decodePackedStep_meaning accepted
    refine ⟨?_, by simp, by simpa using tail⟩
    cases command with
    | premise => trivial
    | goal => trivial
    | weighted => exact False.elim meaning
    | pivot => exact ⟨meaning.2.2.2.2.1, meaning.2.2.2.2.2.1⟩

-- proof_cache_read_word visits bytes from the high end of a field and
-- shifts the accumulator left by one byte before adding each byte.
def readWord (bytes : List Byte) : Nat :=
  bytes.reverse.foldl (fun value byte => value * 256 + byte.val) 0

theorem readWord_exact (bytes : List Byte) : readWord bytes = littleEndian bytes := by
  induction bytes with
  | nil => rfl
  | cons byte rest ih =>
    simp only [readWord, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      littleEndian] at *
    rw [ih, Nat.mul_comm, Nat.add_comm]

theorem readWord_intermediate_fits (bytes : List Byte) (count : Nat) (width : count ≤ 8) :
    (bytes.reverse.take count).foldl (fun value byte => value * 256 + byte.val) 0 < 2 ^ 64 := by
  let processed := bytes.reverse.take count
  have exactWord := readWord_exact processed.reverse
  simp only [readWord, List.reverse_reverse] at exactWord
  have range := littleEndian_range processed.reverse
  have length : processed.reverse.length ≤ 8 := by
    simp only [List.length_reverse, processed, List.length_take]
    exact Nat.le_trans (Nat.min_le_left _ _) width
  have upper := Nat.pow_le_pow_right (by decide : 0 < 256) length
  rw [← exactWord] at range
  exact Nat.lt_of_lt_of_le range (show 256 ^ processed.reverse.length ≤ 2 ^ 64 from upper)

-- These reads appear only after the caller has checked the field width.
def readU16 (bytes : List Byte) : Nat :=
  (bytes[0]?.map Fin.val).getD 0 + 256 * (bytes[1]?.map Fin.val).getD 0

theorem readU16_exact (bytes : List Byte) : readU16 bytes = littleEndian (bytes.take 2) := by
  cases bytes with
  | nil => rfl
  | cons low rest =>
    cases rest <;> simp [readU16, littleEndian]

def readU32 (bytes : List Byte) : Nat :=
  readU16 bytes + 65536 * readU16 (bytes.drop 2)

theorem readU32_exact (bytes : List Byte) : readU32 bytes = littleEndian (bytes.take 4) := by
  cases bytes with
  | nil => rfl
  | cons first rest =>
    cases rest with
    | nil => simp [readU32, readU16_exact, littleEndian]
    | cons second rest =>
      cases rest with
      | nil => simp [readU32, readU16_exact, littleEndian]
      | cons third rest =>
        cases rest <;> simp [readU32, readU16_exact, littleEndian] <;> omega

def weightPair (payload : List Byte) (offset : Nat) : WordPair :=
  ⟨(readWord ((payload.drop offset).take 8) : Int),
    (readWord ((payload.drop (offset + 8)).take 8) : Int)⟩

private theorem eightByteWord_fits (bytes : List Byte) :
    ProofInteger.wordFits (littleEndian (bytes.take 8) : Int) := by
  have length : (bytes.take 8).length ≤ 8 := by
    rw [List.length_take]
    exact Nat.min_le_left _ _
  have value := littleEndian_range (bytes.take 8)
  have upper := Nat.pow_le_pow_right (by decide : 0 < 256) length
  change 0 ≤ (littleEndian (bytes.take 8) : Int) ∧ (littleEndian (bytes.take 8) : Int) < wordBase
  simp only [wordBase] at *
  omega

theorem weightPair_fits (payload : List Byte) (offset : Nat) :
    (weightPair payload offset).wellFormed := by
  have low := eightByteWord_fits (payload.drop offset)
  have high := eightByteWord_fits (payload.drop (offset + 8))
  simp only [weightPair, readWord_exact]
  exact ⟨low.1, low.2, high.1, high.2⟩

theorem weightPair_widths {payload : List Byte} {offset : Nat} (complete : offset + 16 ≤ payload.length) :
    ((payload.drop offset).take 8).length = 8 ∧
      ((payload.drop (offset + 8)).take 8).length = 8 := by
  simp only [List.length_take, List.length_drop]
  exact ⟨Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)⟩

def decodeWeight (payload : List Byte) (offset : Nat) : Option Int :=
  let pair := weightPair payload offset
  if pair.high < wordBase / 2 ∧ (pair.high ≠ 0 ∨ pair.low ≠ 0) then some pair.signed
  else none

theorem decodeWeight_meaning {payload : List Byte} {offset : Nat} {weight : Int}
    (accepted : decodeWeight payload offset = some weight) :
    let pair := weightPair payload offset
    weight = pair.signed ∧ weight = pair.low + wordBase * pair.high ∧
      0 < weight ∧ weight < signedLimit := by
  simp only [decodeWeight] at accepted
  split at accepted
  next guard =>
    cases accepted
    let pair := weightPair payload offset
    change pair.high < wordBase / 2 ∧ (pair.high ≠ 0 ∨ pair.low ≠ 0) at guard
    have fits := weightPair_fits payload offset
    have range := pair.signed_range fits
    have nonnegative : ¬pair.negative := by
      change ¬wordBase / 2 ≤ pair.high
      omega
    have decoded : pair.signed = pair.unsigned := by
      simp only [WordPair.signed, if_neg nonnegative]
    have nonzero : pair.signed ≠ 0 := by
      intro zero
      have both := (pair.zero_iff fits).mpr zero
      exact guard.2.elim (fun high => high both.2) (fun low => low both.1)
    have sign := pair.negative_iff fits
    have positive : 0 < pair.signed := by omega
    exact ⟨rfl, decoded, positive, range.2⟩
  next => contradiction

def wireWidth : Command → Nat
  | .premise .. => 3
  | .goal => 1
  | .weighted .. => 37
  | .pivot .. => 0

def decodeWireStep (index : Nat) (bytes : List Byte) : Option (Command × List Byte) :=
  match bytes with
  | [] => none
  | tag :: rest =>
    if tag = 0 then
      if 2 ≤ rest.length then
        let premise := readU16 rest
        if premise < maxPremises then some (.premise premise true, rest.drop 2) else none
      else none
    else if tag = 1 then some (.goal, rest)
    else if tag = 2 ∧ 36 ≤ rest.length then
      let left := readU16 rest
      let right := readU16 (rest.drop 2)
      if left < index ∧ right < index then do
        let leftWeight ← decodeWeight rest 4
        let rightWeight ← decodeWeight rest 20
        some (.weighted left right leftWeight rightWeight, rest.drop 36)
      else none
    else none

-- The offsets are relative to the tail immediately after the tag. The
-- weights therefore start at cursor + 5 and cursor + 21 in Truss.
theorem decodeWireStep_meaning {index : Nat} {tag : Byte} {payload remaining : List Byte}
    {command : Command}
    (accepted : decodeWireStep index (tag :: payload) = some (command, remaining)) :
    wireWidth command ≤ (tag :: payload).length ∧ remaining = (tag :: payload).drop (wireWidth command) ∧
      match command with
      | .premise source canonical =>
        tag = 0 ∧ canonical = true ∧ source = littleEndian (payload.take 2) ∧ source < maxPremises
      | .goal => tag = 1
      | .pivot .. => False
      | .weighted left right leftWeight rightWeight =>
        tag = 2 ∧ left = littleEndian (payload.take 2) ∧
          right = littleEndian ((payload.drop 2).take 2) ∧ left < index ∧ right < index ∧
          decodeWeight payload 4 = some leftWeight ∧ decodeWeight payload 20 = some rightWeight := by
  simp only [decodeWireStep, readU16_exact] at accepted
  split at accepted
  next tagZero =>
    split at accepted
    next width =>
      split at accepted
      next source =>
        cases accepted
        exact ⟨Nat.succ_le_succ width, rfl, tagZero, rfl, rfl, source⟩
      next => contradiction
    next => contradiction
  next =>
    split at accepted
    next tagOne =>
      cases accepted
      exact ⟨Nat.succ_le_succ (Nat.zero_le _), rfl, tagOne⟩
    next =>
      split at accepted
      next tagTwo =>
        split at accepted
        next parents =>
          cases left : decodeWeight payload 4 with
          | none => simp [left] at accepted
          | some leftWeight =>
            cases right : decodeWeight payload 20 with
            | none => simp [left, right] at accepted
            | some rightWeight =>
              simp [left, right] at accepted
              obtain ⟨rfl, rfl⟩ := accepted
              exact ⟨Nat.succ_le_succ tagTwo.2,
                rfl, tagTwo.1, rfl, rfl, parents.1, parents.2, rfl, rfl⟩
        next => contradiction
      next => contradiction

theorem decodeWireStep_weights {index left right : Nat} {tag : Byte} {payload remaining : List Byte}
    {leftWeight rightWeight : Int}
    (accepted : decodeWireStep index (tag :: payload) =
      some (.weighted left right leftWeight rightWeight, remaining)) :
    0 < leftWeight ∧ leftWeight < signedLimit ∧ 0 < rightWeight ∧ rightWeight < signedLimit := by
  obtain ⟨_, _, _, _, _, _, _, leftDecoded, rightDecoded⟩ := decodeWireStep_meaning accepted
  exact ⟨(decodeWeight_meaning leftDecoded).2.2.1, (decodeWeight_meaning leftDecoded).2.2.2,
    (decodeWeight_meaning rightDecoded).2.2.1, (decodeWeight_meaning rightDecoded).2.2.2⟩

private theorem decodeWireStep_checked {index : Nat} {bytes remaining : List Byte} {command : Command}
    (accepted : decodeWireStep index bytes = some (command, remaining)) :
    earlier index command ∧ wireWidth command ≤ bytes.length ∧ remaining = bytes.drop (wireWidth command) := by
  cases bytes with
  | nil => contradiction
  | cons tag payload =>
    obtain ⟨width, tail, meaning⟩ := decodeWireStep_meaning accepted
    refine ⟨?_, width, tail⟩
    cases command with
    | premise => trivial
    | goal => trivial
    | pivot => exact False.elim meaning
    | weighted => exact ⟨meaning.2.2.2.1, meaning.2.2.2.2.1⟩

private def scan (parse : Nat → List α → Option (Command × List α)) (index : Nat) :
    Nat → List α → Option (List Command × List α)
  | 0, input => some ([], input)
  | count + 1, input => do
    let (command, rest) ← parse index input
    let (commands, remaining) ← scan parse (index + 1) count rest
    some (command :: commands, remaining)

def consumed (width : Command → Nat) : List Command → Nat
  | [] => 0
  | command :: commands => width command + consumed width commands

private theorem scan_checked {parse : Nat → List α → Option (Command × List α)} {width : Command → Nat}
    (step : ∀ {index input command remaining},
      parse index input = some (command, remaining) →
        earlier index command ∧ width command ≤ input.length ∧ remaining = input.drop (width command))
    {index count : Nat} {input remaining : List α} {commands : List Command}
    (accepted : scan parse index count input = some (commands, remaining)) :
    commands.length = count ∧ wellOrdered index commands = true ∧
      consumed width commands ≤ input.length ∧ remaining = input.drop (consumed width commands) := by
  induction count generalizing index input commands remaining with
  | zero =>
    simp only [scan, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    simp [wellOrdered, consumed]
  | succ count ih =>
    simp only [scan] at accepted
    cases decoded : parse index input with
    | none => simp [decoded] at accepted
    | some first =>
      obtain ⟨command, rest⟩ := first
      obtain ⟨prior, widthBound, suffix⟩ := step decoded
      cases scanned : scan parse (index + 1) count rest with
      | none => simp [decoded, scanned] at accepted
      | some output =>
        obtain ⟨tail, leftover⟩ := output
        obtain ⟨length, order, totalBound, tailSuffix⟩ := ih scanned
        simp [decoded, scanned] at accepted
        obtain ⟨rfl, rfl⟩ := accepted
        have allOrdered : wellOrdered index (command :: tail) = true := by
          cases parents : command.parents with
          | none => simp [wellOrdered, parents, order]
          | some pair =>
            obtain ⟨left, right⟩ := pair
            have earlierParents : left < index ∧ right < index := by
              simpa only [earlier, parents] using prior
            simp [wellOrdered, parents, earlierParents, order]
        rw [suffix, List.length_drop] at totalBound
        refine ⟨by simp [length], allOrdered, ?_, ?_⟩
        · simp only [consumed]
          omega
        · rw [tailSuffix, suffix, List.drop_drop]
          rfl

def decodePacked (premises symbols references : Nat) (certificate : List PackedWord) :
    Option (List Command) :=
  match certificate with
  | [] => none
  | header :: body =>
    let count := header.val
    if count = 0 ∨ count > maxSteps ∨ count > body.length ∨ count > references then none
    else (scan (decodePackedStep premises symbols) 0 count body).map Prod.fst

-- A compressed certificate lives in a fixed-size array. The checker consumes
-- exactly the number of words in the header and leaves any capacity unused.
theorem decodePacked_checked {premises symbols references : Nat} {header : PackedWord}
    {body : List PackedWord} {commands : List Command}
    (accepted : decodePacked premises symbols references (header :: body) = some commands) :
    0 < commands.length ∧ commands.length = header.val ∧
      commands.length ≤ maxSteps ∧ commands.length ≤ references ∧ wellOrdered 0 commands = true ∧
      scan (decodePackedStep premises symbols) 0 header.val body =
        some (commands, body.drop header.val) := by
  simp only [decodePacked] at accepted
  split at accepted
  next => contradiction
  next bounds =>
    cases scanned : scan (decodePackedStep premises symbols) 0 header.val body with
    | none => simp [scanned] at accepted
    | some result =>
      obtain ⟨program, tail⟩ := result
      obtain ⟨length, ordered, _, leftover⟩ :=
        scan_checked (width := fun _ => 1) (fun h => decodePackedStep_checked h) scanned
      simp [scanned] at accepted
      subst commands
      have sameLength (program : List Command) : consumed (fun _ => 1) program = program.length := by
        induction program with
        | nil => rfl
        | cons command rest ih => simp [consumed, ih, Nat.add_comm]
      rw [sameLength, length] at leftover
      exact ⟨by omega, length, by omega, by omega, ordered,
        congrArg (fun rest => some (program, rest)) leftover⟩

def decodeWire (references : Nat) (bytes : List Byte) : Option (List Command) := do
  if bytes.length < 5 then none
  else
    let count := readWord (bytes.take 4)
    let body := bytes.drop 4
    if count = 0 ∨ count > maxSteps ∨ count > body.length ∨ count > references then none
    else
      let (commands, remaining) ← scan decodeWireStep 0 count body
      if remaining.isEmpty then some commands else none

-- A cache entry body has no padding. Its count and decoded step widths must
-- account for every byte in the entry.
theorem decodeWire_checked {references : Nat} {bytes : List Byte} {commands : List Command}
    (accepted : decodeWire references bytes = some commands) :
    0 < commands.length ∧ commands.length = littleEndian (bytes.take 4) ∧
      commands.length ≤ maxSteps ∧ commands.length ≤ references ∧ wellOrdered 0 commands = true ∧
      4 + consumed wireWidth commands = bytes.length := by
  simp only [decodeWire, readWord_exact] at accepted
  split at accepted
  next => contradiction
  next headerFits =>
    split at accepted
    next => contradiction
    next bounds =>
      let count := littleEndian (bytes.take 4)
      let body := bytes.drop 4
      cases scanned : scan decodeWireStep 0 count body with
      | none => simp [count, body, scanned] at accepted
      | some result =>
        obtain ⟨program, tail⟩ := result
        change (do
          let (commands, remaining) ← scan decodeWireStep 0 count body
          if remaining.isEmpty then some commands else none) = some commands at accepted
        rw [scanned] at accepted
        change (if tail.isEmpty then some program else none) = some commands at accepted
        obtain ⟨length, ordered, width, leftover⟩ :=
          scan_checked decodeWireStep_checked scanned
        split at accepted
        next empty =>
          cases accepted
          have tailZero : tail.length = 0 := by
            cases tail <;> simp_all
          have bodyLength : body.length = bytes.length - 4 := by simp [body]
          have droppedLength := congrArg List.length leftover
          rw [List.length_drop, bodyLength] at droppedLength
          change ¬(count = 0 ∨ count > maxSteps ∨ count > body.length ∨ count > references) at bounds
          exact ⟨by omega, length, by omega, by omega, ordered, by omega⟩
        next => contradiction

theorem referenceCount_fits {commands : List Command} (bounded : commands.length ≤ maxSteps) (step : Nat) :
    countUses commands step < referenceRadix := by
  have count := countUses_bound commands step
  unfold maxSteps at bounded
  unfold referenceRadix
  omega

def entryHeaderBytes : Nat := 36

-- Inspecting the outer cache selects a candidate entry by key. Replay
-- soundness is independent of that selection. Any offset is safe to try
-- once the header and body pass the same range checks as the Truss decoder.
def decodeCacheEntry (cache : List Byte) (used offset : Nat) : Option (List Byte) :=
  if used > cache.length ∨ offset > used ∨ used - offset < entryHeaderBytes then none
  else
    let start := offset + entryHeaderBytes
    let length := readU32 (cache.drop (offset + 32))
    if length > used - start then none
    else some ((cache.drop start).take length)

theorem decodeCacheEntry_checked {cache body : List Byte} {used offset : Nat}
    (accepted : decodeCacheEntry cache used offset = some body) :
    let start := offset + entryHeaderBytes
    let length := littleEndian ((cache.drop (offset + 32)).take 4)
    body = (cache.drop start).take length ∧ body.length = length ∧
      start + body.length ≤ used ∧ used ≤ cache.length := by
  simp only [decodeCacheEntry, readU32_exact] at accepted
  split at accepted
  next => contradiction
  next header =>
    split at accepted
    next => contradiction
    next range =>
      cases accepted
      let start := offset + entryHeaderBytes
      let length := littleEndian ((cache.drop (offset + 32)).take 4)
      change ¬(length > used - start) at range
      have startBound : start ≤ used := by
        change offset + entryHeaderBytes ≤ used
        omega
      have fits : length ≤ (cache.drop start).length := by
        rw [List.length_drop]
        omega
      have bodyLength : ((cache.drop start).take length).length = length := by
        rw [List.length_take, Nat.min_eq_left fits]
      exact ⟨rfl, bodyLength, by rw [bodyLength]; omega, by omega⟩

def canonicalInputs (input : Inputs) (result : Nat × Memory) : Inputs :=
  ⟨result.2, result.1, result.2, result.1, input.symbols⟩

def replayCache (input : Inputs) (cache : List Byte) (entryOffset : Nat) : Bool :=
  (do
    let canonical ← ReplayCanonical.canonicalize input zeroMemory
    let body ← decodeCacheEntry cache cache.length entryOffset
    let commands ← decodeWire maxSteps body
    return replay (canonicalInputs input canonical) commands).getD false

theorem trussCache_sound {input : Inputs} {cache : List Byte} {entryOffset : Nat}
    (accepted : replayCache input cache entryOffset = true) :
    ∀ value, (∀ premise ∈ input.premiseRows, premise.holds value) → input.goalRow.holds value := by
  cases canonical : ReplayCanonical.canonicalize input zeroMemory with
  | none => simp [replayCache, canonical] at accepted
  | some result =>
    obtain ⟨count, matrix⟩ := result
    cases entry : decodeCacheEntry cache cache.length entryOffset with
    | none => simp [replayCache, canonical, entry] at accepted
    | some body =>
      cases decoded : decodeWire maxSteps body with
      | none => simp [replayCache, canonical, entry, decoded] at accepted
      | some commands =>
        have replayed : replay (canonicalInputs input (count, matrix)) commands = true := by
          simpa [replayCache, canonical, entry, decoded] using accepted
        have origins := ReplayCanonical.canonicalize_list_origin input zeroMemory canonical
        have goal := (ReplayCanonical.canonicalize_refines input zeroMemory canonical).2.2.2.2
        exact replayCanonical_sound (input := canonicalInputs input (count, matrix)) origins goal replayed

def replayPacked (input : Inputs) (certificate : List PackedWord) : Bool :=
  match decodePacked input.count input.symbols maxSteps certificate with
  | none => false
  | some commands => replay input commands

theorem trussPacked_sound {input : Inputs} {certificate : List PackedWord}
    (accepted : replayPacked input certificate = true) :
    ∀ value, (∀ premise ∈ input.premiseRows, premise.holds value) → input.goalRow.holds value := by
  cases decoded : decodePacked input.count input.symbols maxSteps certificate with
  | none => simp [replayPacked, decoded] at accepted
  | some commands =>
    exact replay_sound (by simpa [replayPacked, decoded] using accepted)

end Truss.ReplayWire

/--
info: 'Truss.ReplayWire.trussPacked_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Truss.ReplayWire.trussPacked_sound

/--
info: 'Truss.ReplayWire.trussCache_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Truss.ReplayWire.trussCache_sound
