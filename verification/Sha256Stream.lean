import Std.Tactic

namespace Truss.Sha256

abbrev Bytes := List UInt8

def blockBytes : Nat := 64
def maxMessageBytes : Nat := 2305843009213693951

theorem byte_length_domain (length : Nat) : length ≤ maxMessageBytes ↔ 8 * length < 18446744073709551616 := by
  unfold maxMessageBytes
  omega

theorem provider_length_guard (total incoming : Nat) :
    (total > maxMessageBytes ∨ incoming > maxMessageBytes - total) ↔ maxMessageBytes < total + incoming := by
  omega

def encodeBig : Nat → Nat → Bytes
  | 0, _ => []
  | width + 1, value => encodeBig width (value / 256) ++ [UInt8.ofNat (value % 256)]

def decodeBig : Bytes → Nat
  | [] => 0
  | byte :: rest => byte.toNat * 256 ^ rest.length + decodeBig rest

@[simp] theorem encode_big_length (width value : Nat) : (encodeBig width value).length = width := by
  induction width generalizing value with
  | zero => rfl
  | succ width ih => simp [encodeBig, ih]

private theorem decode_big_snoc (head : Bytes) (byte : UInt8) :
    decodeBig (head ++ [byte]) = decodeBig head * 256 + byte.toNat := by
  induction head with
  | nil => simp [decodeBig]
  | cons before rest ih =>
    simp [decodeBig, ih, Nat.pow_succ, Nat.mul_assoc, Nat.add_mul, Nat.add_assoc]

theorem decode_encode_big (width value : Nat) (fits : value < 256 ^ width) :
    decodeBig (encodeBig width value) = value := by
  induction width generalizing value with
  | zero =>
    have zero : value = 0 := by simpa using fits
    simp [encodeBig, decodeBig, zero]
  | succ width ih =>
    have upper : value / 256 < 256 ^ width := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa only [Nat.pow_succ] using fits
    rw [encodeBig, decode_big_snoc, ih _ upper, UInt8.toNat_ofNat']
    change value / 256 * 256 + (value % 256) % 256 = value
    omega

-- FIPS 180-4 §5.1.1 specialized to a byte-aligned input. The marker
-- byte contains the required one bit followed by seven zero bits.
def zeros (total : Nat) : Nat :=
  let tail := total % blockBytes
  if tail < 56 then 55 - tail else 119 - tail

def lengthTrailer (total : Nat) : Bytes := encodeBig 8 (8 * total)

def padding (total : Nat) : Bytes := [128] ++ List.replicate (zeros total) 0 ++ lengthTrailer total

theorem length_trailer (total : Nat) (admitted : total ≤ maxMessageBytes) :
    (lengthTrailer total).length = 8 ∧ decodeBig (lengthTrailer total) = 8 * total := by
  refine ⟨encode_big_length _ _, decode_encode_big _ _ ?_⟩
  exact (byte_length_domain total).mp admitted

theorem final_block_length (total : Nat) :
    total % blockBytes + (padding total).length = if total % blockBytes < 56 then 64 else 128 := by
  have tail : total % blockBytes < blockBytes := Nat.mod_lt _ (by decide)
  dsimp only [padding, zeros, lengthTrailer]
  simp only [List.length_append, List.length_singleton, List.length_replicate, encode_big_length]
  split <;> simp_all [blockBytes] <;> omega

theorem padding_least_zeros (total : Nat) :
    (total + 1 + zeros total) % blockBytes = 56 ∧
      ∀ earlier, earlier < zeros total → (total + 1 + earlier) % blockBytes ≠ 56 := by
  have tail : total % blockBytes < blockBytes := Nat.mod_lt _ (by decide)
  dsimp only [zeros]
  unfold blockBytes at *
  constructor
  · split <;> omega
  · intro earlier before equal
    split at before <;> omega

theorem bit_padding_least_zeros (total : Nat) :
    (8 * total + 1 + (7 + 8 * zeros total)) % 512 = 448 ∧
      ∀ earlier, earlier < 7 + 8 * zeros total → (8 * total + 1 + earlier) % 512 ≠ 448 := by
  dsimp only [zeros, blockBytes]
  constructor
  · split <;> omega
  · intro earlier before equal
    split at before <;> omega

structure Buffered (Chain : Type) where
  chain : Chain
  pending : Bytes
  deriving DecidableEq, Repr

abbrev Compress (Chain : Type) := Chain → Bytes → Chain

def flush (compress : Compress Chain) (chain : Chain) (input : Bytes) : Buffered Chain :=
  if blockBytes ≤ input.length then
    flush compress (compress chain (input.take blockBytes)) (input.drop blockBytes)
  else ⟨chain, input⟩
termination_by input.length
decreasing_by rw [List.length_drop]; unfold blockBytes at *; omega

theorem flush_append (compress : Compress Chain) (chain : Chain) (left right : Bytes) :
    flush compress chain (left ++ right) =
      let first := flush compress chain left
      flush compress first.chain (first.pending ++ right) := by
  by_cases full : blockBytes ≤ left.length
  · have combined : blockBytes ≤ (left ++ right).length := by simp; omega
    have first : flush compress chain left =
        flush compress (compress chain (left.take blockBytes)) (left.drop blockBytes) := by
      rw [flush, if_pos full]
    calc
      flush compress chain (left ++ right) =
          flush compress (compress chain (left.take blockBytes)) (left.drop blockBytes ++ right) := by
        rw [flush, if_pos combined, List.take_append_of_le_length full, List.drop_append_of_le_length full]
      _ = _ := by rw [first]; exact flush_append compress (compress chain (left.take blockBytes)) (left.drop blockBytes) right
  · have first : flush compress chain left = ⟨chain, left⟩ := by rw [flush, if_neg full]
    rw [first]
termination_by left.length
decreasing_by rw [List.length_drop]; unfold blockBytes at *; omega

theorem flush_pending_length (compress : Compress Chain) (chain : Chain) (input : Bytes) :
    (flush compress chain input).pending.length = input.length % blockBytes := by
  rw [flush]
  by_cases full : blockBytes ≤ input.length
  · rw [if_pos full, flush_pending_length, List.length_drop]
    have split : input.length - blockBytes + blockBytes = input.length := by omega
    calc
      (input.length - blockBytes) % blockBytes = (input.length - blockBytes + blockBytes) % blockBytes := by
        rw [Nat.add_mod_right]
      _ = input.length % blockBytes := by rw [split]
  · rw [if_neg full]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_not_ge full)).symm
termination_by input.length
decreasing_by rw [List.length_drop]; unfold blockBytes at *; omega

-- The provider copies a short chunk directly. Otherwise it fills a pending
-- block first, if present, before processing blocks from the input slice.
def bulkUpdate (compress : Compress Chain) (before : Buffered Chain) (input : Bytes) : Buffered Chain :=
  let room := blockBytes - before.pending.length
  if input.length < room then ⟨before.chain, before.pending ++ input⟩
  else if before.pending.isEmpty then flush compress before.chain input
  else flush compress (compress before.chain (before.pending ++ input.take room)) (input.drop room)

theorem bulk_update_matches_flush (compress : Compress Chain) (before : Buffered Chain) (input : Bytes)
    (pending : before.pending.length < blockBytes) :
    bulkUpdate compress before input = flush compress before.chain (before.pending ++ input) := by
  dsimp only [bulkUpdate]
  by_cases short : input.length < blockBytes - before.pending.length
  · have small : ¬ blockBytes ≤ (before.pending ++ input).length := by
      simp only [List.length_append]
      omega
    rw [if_pos short, flush, if_neg small]
  · rw [if_neg short]
    by_cases empty : before.pending.isEmpty = true
    · have cleared : before.pending = [] := by simpa using empty
      simp [cleared]
    · have fills : blockBytes ≤ (before.pending ++ input).length := by
        simp only [List.length_append]
        omega
      have inputHead : (before.pending ++ input).take blockBytes =
          before.pending ++ input.take (blockBytes - before.pending.length) := by
        rw [List.take_append, List.take_of_length_le (Nat.le_of_lt pending)]
      have inputTail : (before.pending ++ input).drop blockBytes =
          input.drop (blockBytes - before.pending.length) := by
        rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_of_lt pending), List.nil_append]
      rw [if_neg empty]
      symm
      rw [flush, if_pos fills, inputHead, inputTail]

structure Stream (Chain : Type) where
  total : Nat
  data : Buffered Chain
  deriving DecidableEq, Repr

def begin (initial : Chain) : Stream Chain := ⟨0, ⟨initial, []⟩⟩

def Stream.wellFormed (stream : Stream Chain) : Prop :=
  stream.total ≤ maxMessageBytes ∧ stream.data.pending.length = stream.total % blockBytes

def update (compress : Compress Chain) (stream : Stream Chain) (input : Bytes) : Bool × Stream Chain :=
  let total := stream.total + input.length
  if total ≤ maxMessageBytes then
    (true, ⟨total, flush compress stream.data.chain (stream.data.pending ++ input)⟩)
  else (false, stream)

theorem rejected_update_unchanged (compress : Compress Chain) (stream : Stream Chain) (input : Bytes)
    (tooLarge : maxMessageBytes < stream.total + input.length) : update compress stream input = (false, stream) := by
  simp [update, Nat.not_le_of_gt tooLarge]

theorem update_preserves_state (compress : Compress Chain) (stream : Stream Chain) (input : Bytes)
    (valid : stream.wellFormed) : (update compress stream input).2.wellFormed := by
  by_cases fits : stream.total + input.length ≤ maxMessageBytes
  · have aligned := valid.2
    rw [update, if_pos fits]
    refine ⟨fits, ?_⟩
    change (flush compress stream.data.chain (stream.data.pending ++ input)).pending.length =
      (stream.total + input.length) % blockBytes
    rw [flush_pending_length, List.length_append, aligned, Nat.mod_add_mod]
  · simpa [update, fits] using valid

theorem update_append (compress : Compress Chain) (stream : Stream Chain) (left right : Bytes)
    (admitted : stream.total + (left ++ right).length ≤ maxMessageBytes) :
    update compress (update compress stream left).2 right = update compress stream (left ++ right) := by
  have first : stream.total + left.length ≤ maxMessageBytes := by simp only [List.length_append] at admitted; omega
  have second : stream.total + left.length + right.length ≤ maxMessageBytes := by
    simpa only [List.length_append, Nat.add_assoc] using admitted
  have all : stream.total + (left.length + right.length) ≤ maxMessageBytes := by
    simpa only [List.length_append] using admitted
  simp only [update, List.length_append, if_pos first, if_pos second, if_pos all]
  rw [← List.append_assoc, flush_append compress stream.data.chain (stream.data.pending ++ left) right, Nat.add_assoc]

def updateChunks (compress : Compress Chain) (stream : Stream Chain) (chunks : List Bytes) : Stream Chain :=
  chunks.foldl (fun before input => (update compress before input).2) stream

theorem update_chunks (compress : Compress Chain) (stream : Stream Chain) (chunks : List Bytes)
    (valid : stream.total ≤ maxMessageBytes) (pending : stream.data.pending.length < blockBytes)
    (admitted : stream.total + chunks.flatten.length ≤ maxMessageBytes) :
    updateChunks compress stream chunks = (update compress stream chunks.flatten).2 := by
  induction chunks generalizing stream with
  | nil =>
    simp only [updateChunks, List.foldl_nil, List.flatten_nil, update, List.length_nil, Nat.add_zero, if_pos valid,
      List.append_nil]
    rw [flush, if_neg (Nat.not_le_of_gt pending)]
  | cons chunk rest ih =>
    change updateChunks compress (update compress stream chunk).2 rest = (update compress stream (chunk ++ rest.flatten)).2
    change stream.total + (chunk ++ rest.flatten).length ≤ maxMessageBytes at admitted
    let next := (update compress stream chunk).2
    have first : stream.total + chunk.length ≤ maxMessageBytes := by simp only [List.length_append] at admitted; omega
    have nextTotal : next.total = stream.total + chunk.length := by simp [next, update, first]
    have nextPending : next.data.pending.length < blockBytes := by
      simp only [next, update, if_pos first, flush_pending_length]
      exact Nat.mod_lt _ (by decide)
    have all : next.total + rest.flatten.length ≤ maxMessageBytes := by
      rw [nextTotal]
      simpa only [List.length_append, Nat.add_assoc] using admitted
    rw [ih next (nextTotal ▸ first) nextPending all, update_append compress stream chunk rest.flatten admitted]

def snapshot (compress : Compress Chain) (stream : Stream Chain) : Chain :=
  (flush compress stream.data.chain (stream.data.pending ++ padding stream.total)).chain

def finishBlocks (compress : Compress Chain) (stream : Stream Chain) : Chain :=
  let finalBytes := stream.data.pending ++ padding stream.total
  let first := compress stream.data.chain (finalBytes.take blockBytes)
  if stream.total % blockBytes < 56 then first else compress first (finalBytes.drop blockBytes)

theorem finish_blocks_exact (compress : Compress Chain) (stream : Stream Chain) (valid : stream.wellFormed) :
    finishBlocks compress stream = snapshot compress stream := by
  let data := stream.data.pending ++ padding stream.total
  have length : data.length = if stream.total % blockBytes < 56 then 64 else 128 := by
    simpa only [data, List.length_append, valid.2] using final_block_length stream.total
  change (if stream.total % blockBytes < 56 then compress stream.data.chain (data.take blockBytes)
    else compress (compress stream.data.chain (data.take blockBytes)) (data.drop blockBytes)) =
    (flush compress stream.data.chain data).chain
  by_cases single : stream.total % blockBytes < 56
  · rw [if_pos single] at length ⊢
    have fits : blockBytes ≤ data.length := by rw [length]; decide
    have empty : data.drop blockBytes = [] := List.drop_eq_nil_of_le (by rw [length]; decide)
    rw [flush, if_pos fits, empty]
    have none : ¬ blockBytes ≤ ([] : Bytes).length := by decide
    rw [flush, if_neg none]
  · rw [if_neg single] at length ⊢
    have fits : blockBytes ≤ data.length := by rw [length]; decide
    rw [flush, if_pos fits]
    let rest := data.drop blockBytes
    have half : rest.length = blockBytes := by rw [List.length_drop, length]; decide
    change compress (compress stream.data.chain (data.take blockBytes)) rest =
      (flush compress (compress stream.data.chain (data.take blockBytes)) rest).chain
    rw [flush, if_pos (Nat.le_of_eq half.symm), List.take_of_length_le (Nat.le_of_eq half),
      List.drop_eq_nil_of_le (Nat.le_of_eq half)]
    have none : ¬ blockBytes ≤ ([] : Bytes).length := by decide
    rw [flush, if_neg none]

def whole (compress : Compress Chain) (initial : Chain) (message : Bytes) : Chain :=
  (flush compress initial (message ++ padding message.length)).chain

theorem stream_snapshot (compress : Compress Chain) (initial : Chain) (chunks : List Bytes)
    (admitted : chunks.flatten.length ≤ maxMessageBytes) :
    snapshot compress (updateChunks compress (begin initial) chunks) = whole compress initial chunks.flatten := by
  have measured : (begin initial).total + chunks.flatten.length ≤ maxMessageBytes := by simpa [begin] using admitted
  rw [update_chunks compress (begin initial) chunks (by simp [begin, maxMessageBytes])
    (by simp [begin, blockBytes]) measured]
  simp only [snapshot, whole, update, begin, Nat.zero_add, List.nil_append, if_pos admitted]
  rw [flush_append compress initial chunks.flatten (padding chunks.flatten.length)]

theorem majority_source_form (a b c : BitVec 32) :
    ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)) = ((a &&& b) ^^^ ((a ^^^ b) &&& c)) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro bit _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases a.getLsbD bit <;> cases b.getLsbD bit <;> cases c.getLsbD bit <;> rfl

theorem wrapping_sum (start : UInt32) (words : List UInt32) :
    (words.foldl (· + ·) start).toNat = (start.toNat + (words.map UInt32.toNat).sum) % 4294967296 := by
  induction words generalizing start with
  | nil =>
    have bound : start.toNat < 4294967296 := start.toNat_lt
    simp [Nat.mod_eq_of_lt bound]
  | cons word rest ih =>
    simp only [List.foldl_cons, ih, UInt32.toNat_add, List.map_cons, List.sum_cons]
    rw [show 2 ^ 32 = 4294967296 by decide, Nat.mod_add_mod, Nat.add_assoc]

theorem round_inner_sum_fits_uint64 (words : List UInt32) (bounded : words.length ≤ 7) :
    (words.map UInt32.toNat).sum < 18446744073709551616 := by
  suffices (words.map UInt32.toNat).sum ≤ words.length * 4294967295 by omega
  induction words with
  | nil => simp
  | cons word rest ih =>
    have bound : word.toNat < 4294967296 := word.toNat_lt
    have tail := ih (by simp only [List.length_cons] at bounded; omega)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
    omega

structure Words where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32
  deriving DecidableEq, Repr

def initial : Words := ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

-- FIPS 180-4 §§4.1.2, 4.2.2, 5.3.3 and 6.2.2.
private def constants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private def rotr (word count : UInt32) : UInt32 := (word >>> count) ||| (word <<< (32 - count))

private def scheduleLow (word : UInt32) : UInt32 := rotr word 7 ^^^ rotr word 18 ^^^ (word >>> 3)
private def scheduleHigh (word : UInt32) : UInt32 := rotr word 17 ^^^ rotr word 19 ^^^ (word >>> 10)
private def roundLow (word : UInt32) : UInt32 := rotr word 2 ^^^ rotr word 13 ^^^ rotr word 22
private def roundHigh (word : UInt32) : UInt32 := rotr word 6 ^^^ rotr word 11 ^^^ rotr word 25

def schedule (block : Bytes) : Array UInt32 :=
  let first := Array.ofFn fun i : Fin 16 => UInt32.ofNat (decodeBig ((block.drop (4 * i.val)).take 4))
  (List.range' 16 48).foldl (fun words i =>
    words.push (words[i - 16]! + scheduleLow words[i - 15]! + words[i - 7]! + scheduleHigh words[i - 2]!)) first

private def round (state : Words) (constant word : UInt32) : Words :=
  let choose := (state.e &&& state.f) ^^^ (~~~state.e &&& state.g)
  let majority := (state.a &&& state.b) ^^^ (state.a &&& state.c) ^^^ (state.b &&& state.c)
  let first := state.h + roundHigh state.e + choose + constant + word
  let second := roundLow state.a + majority
  ⟨first + second, state.a, state.b, state.c, state.d + first, state.e, state.f, state.g⟩

def compressBlock (initial : Words) (block : Bytes) : Words :=
  let words := schedule block
  let final := (List.range 64).foldl (fun state i => round state constants[i]! words[i]!) initial
  ⟨initial.a + final.a, initial.b + final.b, initial.c + final.c, initial.d + final.d,
    initial.e + final.e, initial.f + final.f, initial.g + final.g, initial.h + final.h⟩

def encodeWords (state : Words) : Bytes :=
  [state.a, state.b, state.c, state.d, state.e, state.f, state.g, state.h].flatMap (encodeBig 4 ∘ UInt32.toNat)

theorem digest_output_extent (state : Words) : (encodeWords state).length = 32 := by
  simp [encodeWords]

def digest (message : Bytes) : Bytes := encodeWords (whole compressBlock initial message)

theorem streamed_digest (chunks : List Bytes) (admitted : chunks.flatten.length ≤ maxMessageBytes) :
    encodeWords (snapshot compressBlock (updateChunks compressBlock (begin initial) chunks)) = digest chunks.flatten :=
  congrArg encodeWords (stream_snapshot compressBlock initial chunks admitted)

-- The truss/crypto/sha256/inline 1.0.0 workspace stores the big-endian count,
-- chaining words, and pending bytes in the active region. The inactive tail may be stale.
def activeWorkspace (stream : Stream Words) : Bytes :=
  encodeBig 8 stream.total ++ encodeWords stream.data.chain ++ stream.data.pending

private def seededWorkspace (stream : Stream Words) : Bytes :=
  activeWorkspace stream ++ List.replicate (blockBytes - stream.data.pending.length) 0xa5

private structure Witness where
  name : String
  input : Bytes
  split : Nat
  seed : Option (Stream Words) := none

private def pattern (length salt : Nat) : Bytes :=
  (List.range length).map (fun index => UInt8.ofNat (index * 137 + salt))

private def witnesses : List Witness :=
  let alternating : Words := ⟨0xffffffff, 0x80000000, 0x7ffffffb, 0, 0xaaaaaaaa, 0xffffffff, 1, 0x55555555⟩
  let limitSeed : Stream Words := ⟨maxMessageBytes - 2, ⟨alternating, pattern 61 12⟩⟩
  [⟨"empty", [], 0, none⟩, ⟨"abc", [97, 98, 99], 1, none⟩,
    ⟨"one-block-pad", pattern 55 7, 54, none⟩, ⟨"two-block-pad", pattern 56 8, 55, none⟩,
    ⟨"last-pending", pattern 63 9, 56, none⟩, ⟨"complete-block", pattern 64 10, 63, none⟩,
    ⟨"pending-and-blocks", pattern 225 11, 9, none⟩, ⟨"aligned-and-blocks", pattern 257 12, 64, none⟩,
    ⟨"second-pad-boundary", pattern 120 13, 119, none⟩, ⟨"empty-after-data", pattern 131 14, 131, none⟩,
    ⟨"seeded-block", pattern 64 0, 64, some ⟨512, ⟨alternating, []⟩⟩⟩,
    ⟨"seeded-pending", pattern 193 113, 17, some ⟨130, ⟨alternating, [255, 128]⟩⟩⟩,
    ⟨"exact-length-limit", [1, 2], 1, some limitSeed⟩,
    ⟨"failed-length-limit", [1, 2, 3], 2, some limitSeed⟩]

private def hex (input : Bytes) : String :=
  if input.isEmpty then "-" else
    String.join (input.map fun byte => [Nat.digitChar (byte.toNat / 16), Nat.digitChar (byte.toNat % 16)].asString)

private def witnessRow (test : Witness) : String :=
  let start := test.seed.getD (begin initial)
  let first := update compressBlock start (test.input.take test.split)
  let last := update compressBlock first.2 (test.input.drop test.split)
  let resultMask : Nat := (if first.1 then 1 else 0) + (if last.1 then 2 else 0)
  let expected := fun stream => activeWorkspace stream ++ encodeWords (snapshot compressBlock stream)
  String.intercalate " " [
    test.name, toString test.split, toString resultMask, hex test.input, hex ((test.seed.map seededWorkspace).getD []),
    hex (expected first.2), hex (expected last.2)]

def witness : String :=
  "truss-sha256-stream-v1\n" ++ String.join (witnesses.map fun test => witnessRow test ++ "\n")


-- With C0's overflow checks discharged, addition of widened words represents
-- this tree's natural sum. The one final narrowing has the same value as
-- interpreting each node as a wrapping UInt32 addition.
inductive WideSum where
  | word (value : UInt32)
  | add (left right : WideSum)

def WideSum.natural : WideSum → Nat
  | .word value => value.toNat
  | .add left right => left.natural + right.natural

def WideSum.wrapping : WideSum → UInt32
  | .word value => value
  | .add left right => left.wrapping + right.wrapping

theorem WideSum.reduced (sum : WideSum) : UInt32.ofNat sum.natural = sum.wrapping := by
  induction sum with
  | word value => simp [WideSum.natural, WideSum.wrapping]
  | add left right ihLeft ihRight =>
    simp [WideSum.natural, WideSum.wrapping, UInt32.ofNat_add, ihLeft, ihRight]

inductive RoundWord where
  | register (index : Nat)
  | constant
  | scheduled
  | band (left right : RoundWord)
  | bxor (left right : RoundWord)
  | bnot (word : RoundWord)
  | rotate (word : RoundWord) (count : Nat)
  | add (left right : RoundWord)

def Words.register (state : Words) : Nat → UInt32
  | 0 => state.a
  | 1 => state.b
  | 2 => state.c
  | 3 => state.d
  | 4 => state.e
  | 5 => state.f
  | 6 => state.g
  | _ => state.h

def RoundWord.eval (state : Words) (constant scheduled : UInt32) : RoundWord → UInt32
  | .register index => state.register index
  | .constant => constant
  | .scheduled => scheduled
  | .band left right => eval state constant scheduled left &&& eval state constant scheduled right
  | .bxor left right => eval state constant scheduled left ^^^ eval state constant scheduled right
  | .bnot word => eval state constant scheduled word ^^^ 4294967295
  | .rotate word count => rotr (eval state constant scheduled word) (UInt32.ofNat count)
  | .add left right => eval state constant scheduled left + eval state constant scheduled right

def RoundWord.addTree (state : Words) (constant scheduled : UInt32) : RoundWord → WideSum
  | .add left right => .add (addTree state constant scheduled left) (addTree state constant scheduled right)
  | word => .word (word.eval state constant scheduled)

theorem RoundWord.eval_reduced (state : Words) (constant scheduled : UInt32) (word : RoundWord) :
    UInt32.ofNat (word.addTree state constant scheduled).natural = word.eval state constant scheduled := by
  rw [WideSum.reduced]
  induction word with
  | add left right leftIH rightIH => simp only [addTree, WideSum.wrapping, eval, leftIH, rightIH]
  | _ => rfl

def RoundWord.wire : RoundWord → String
  | .register index => s!"r{index}"
  | .constant => "constant"
  | .scheduled => "scheduled"
  | .band left right => s!"(and {left.wire} {right.wire})"
  | .bxor left right => s!"(xor {left.wire} {right.wire})"
  | .bnot word => s!"(not {word.wire})"
  | .rotate word count => s!"(ror {word.wire} {count})"
  | .add left right => s!"(+ {left.wire} {right.wire})"

-- Fully substituted round assignments. The projection reconstructs this list
-- by evaluating local assignments in source order, before writing the result.
def roundAssignments : List RoundWord :=
  let a := RoundWord.register 0
  let b := RoundWord.register 1
  let c := RoundWord.register 2
  let d := RoundWord.register 3
  let e := RoundWord.register 4
  let f := RoundWord.register 5
  let g := RoundWord.register 6
  let h := RoundWord.register 7
  let choose : RoundWord := .bxor (.band e f) (.band (.bnot e) g)
  let majority : RoundWord := .bxor (.band a b) (.band (.bxor a b) c)
  let low : RoundWord := .bxor (.bxor (.rotate a 2) (.rotate a 13)) (.rotate a 22)
  let high : RoundWord := .bxor (.bxor (.rotate e 6) (.rotate e 11)) (.rotate e 25)
  let first : RoundWord := .add (.add (.add (.add h high) choose) .constant) .scheduled
  let second : RoundWord := .add low majority
  [.add first second, a, b, c, .add d first, e, f, g]

def sourceRound (state : Words) (constant scheduled : UInt32) : Words :=
  match roundAssignments.map (RoundWord.eval state constant scheduled) with
  | [a, b, c, d, e, f, g, h] => ⟨a, b, c, d, e, f, g, h⟩
  | _ => state

theorem source_round_matches (state : Words) (constant scheduled : UInt32) :
    sourceRound state constant scheduled = round state constant scheduled := by
  have majority (a b c : UInt32) : (a &&& b) ^^^ ((a ^^^ b) &&& c) =
      (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c) := by
    apply UInt32.toBitVec_inj.1
    simpa using (majority_source_form a.toBitVec b.toBitVec c.toBitVec).symm
  have flip (word : UInt32) : word ^^^ 4294967295 = ~~~word := by
    rw [show (4294967295 : UInt32) = -1 by decide, UInt32.xor_comm, UInt32.neg_one_xor]
  simp [sourceRound, roundAssignments, RoundWord.eval, Words.register,
    round, roundLow, roundHigh, majority, flip]

def sourceRounds (start : Words) (scheduled : Nat → UInt32) : Words :=
  let state := (List.range 64).foldl (fun state i => sourceRound state constants[i]! (scheduled i)) start
  ⟨start.a + state.a, start.b + state.b, start.c + state.c, start.d + state.d,
    start.e + state.e, start.f + state.f, start.g + state.g, start.h + state.h⟩

theorem source_rounds_match_compression (start : Words) (block : Bytes) :
    sourceRounds start (fun i => (schedule block)[i]!) = compressBlock start block := by
  simp [sourceRounds, compressBlock, source_round_matches]

def roundsProfile : String :=
  let wordOrder := String.intercalate "," ((List.range 8).map toString)
  let row := String.intercalate "," (constants.toList.map (toString ∘ UInt32.toNat))
  String.intercalate "\n" [
    "truss-sha256-rounds-v1",
    "rotate 32",
    "add 4294967296",
    s!"constants {row}",
    s!"load {wordOrder}",
    "iterations 64",
    s!"assign {String.intercalate " " (roundAssignments.map RoundWord.wire)}",
    s!"feed {wordOrder}"
  ]


private def scheduleSize : Nat := 64
private def loadedWords : Nat := 16
private def loadWidth : Nat := 4
private def loadStride : Nat := 4

private def loadWeights : List Nat := [16777216, 65536, 256, 1]

private def weightedLoad (bytes : Bytes) : UInt32 :=
  UInt32.ofNat ((loadWeights.zipWith (fun weight byte => weight * byte.toNat) bytes).sum)

private def sourceLoad (block : Bytes) (i : Nat) : UInt32 :=
  weightedLoad ((block.drop (i * loadStride)).take loadWidth)

private theorem weighted_load_matches (bytes : Bytes) (width : bytes.length = loadWidth) :
    weightedLoad bytes = UInt32.ofNat (decodeBig bytes) := by
  rcases bytes with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩ <;>
    simp_all [loadWidth, weightedLoad, loadWeights, decodeBig, Nat.mul_comm]

private theorem source_load_matches (block : Bytes) (i : Nat) (length : block.length = 64)
    (inRange : i < loadedWords) :
    sourceLoad block i = UInt32.ofNat (decodeBig ((block.drop (4 * i)).take 4)) := by
  unfold sourceLoad loadStride
  rw [weighted_load_matches]
  · rw [Nat.mul_comm]
    rfl
  · simp only [List.length_take, List.length_drop, loadWidth, length]
    unfold loadedWords at inRange
    omega

inductive ScheduleWord where
  | previous (distanceMinusOne : Nat)
  | rotate (word : ScheduleWord) (count : Nat)
  | shift (word : ScheduleWord) (count : Nat)
  | bxor (left right : ScheduleWord)
  | add (left right : ScheduleWord)

def ScheduleWord.eval (past : Nat → UInt32) : ScheduleWord → UInt32
  | .previous distance => past distance
  | .rotate word count => rotr (eval past word) (UInt32.ofNat count)
  | .shift word count => eval past word >>> UInt32.ofNat count
  | .bxor left right => eval past left ^^^ eval past right
  | .add left right => eval past left + eval past right

def ScheduleWord.wire : ScheduleWord → String
  | .previous distance => s!"previous{distance + 1}"
  | .rotate word count => s!"(ror {word.wire} {count})"
  | .shift word count => s!"(shr {word.wire} {count})"
  | .bxor left right => s!"(xor {left.wire} {right.wire})"
  | .add left right => s!"(+ {left.wire} {right.wire})"

def scheduleAssignment : ScheduleWord :=
  let first := ScheduleWord.previous 14
  let second := ScheduleWord.previous 1
  let low : ScheduleWord := .bxor (.bxor (.rotate first 7) (.rotate first 18)) (.shift first 3)
  let high : ScheduleWord := .bxor (.bxor (.rotate second 17) (.rotate second 19)) (.shift second 10)
  .add (.add (.add (.previous 15) low) (.previous 6)) high

def sourceExtend (words : Array UInt32) (i : Nat) : UInt32 :=
  scheduleAssignment.eval (fun distance => words[i - (distance + 1)]!)

theorem source_extend_matches (words : Array UInt32) (i : Nat) :
    sourceExtend words i =
      words[i - 16]! + scheduleLow words[i - 15]! + words[i - 7]! + scheduleHigh words[i - 2]! := rfl

private def paddedSchedule (written : Array UInt32) : Array UInt32 :=
  written ++ Array.replicate (scheduleSize - written.size) 0

private theorem padded_schedule_write (written : Array UInt32) (value : UInt32)
    (room : written.size < scheduleSize) :
    (paddedSchedule written).setIfInBounds written.size value = paddedSchedule (written.push value) := by
  apply Array.toList_inj.mp
  simp only [paddedSchedule, Array.toList_setIfInBounds, Array.toList_append, Array.toList_replicate,
    Array.toList_push, Array.size_push]
  rw [List.set_append_right _ _ (by simp), Array.length_toList, Nat.sub_self]
  rw [show scheduleSize - written.size = (scheduleSize - (written.size + 1)) + 1 by omega]
  simp [List.replicate_succ, List.append_assoc]

private theorem padded_schedule_read (written : Array UInt32) (i : Nat) (valid : i < written.size) :
    (paddedSchedule written)[i]! = written[i]! := by
  have inPadding : i < (paddedSchedule written).size := by
    simp [paddedSchedule]
    omega
  rw [getElem!_pos (paddedSchedule written) i inPadding, getElem!_pos written i valid]
  exact Array.getElem_append_left valid

private theorem extend_uses_written_prefix (written : Array UInt32) (nonempty : 0 < written.size) :
    sourceExtend (paddedSchedule written) written.size = sourceExtend written written.size := by
  unfold sourceExtend
  congr 1
  funext distance
  exact padded_schedule_read _ _ (by omega)

private def fillSchedule (value : Array UInt32 → Nat → UInt32) (array : Array UInt32)
    (first count : Nat) : Array UInt32 :=
  (List.range' first count).foldl (fun words i => words.setIfInBounds i (value words i)) array

private def growSchedule (value : Array UInt32 → Nat → UInt32) (written : Array UInt32)
    (first count : Nat) : Array UInt32 :=
  (List.range' first count).foldl (fun words i => words.push (value words i)) written

private theorem growing_size (value : Array UInt32 → Nat → UInt32) (written : Array UInt32)
    (first count : Nat) : (growSchedule value written first count).size = written.size + count := by
  induction count generalizing written first with
  | zero => simp [growSchedule, List.range'_zero]
  | succ count ih =>
    simp only [growSchedule, List.range'_succ, List.foldl_cons] at *
    rw [ih, Array.size_push]
    omega

private theorem filling_matches_growth (value : Array UInt32 → Nat → UInt32) (bound count : Nat)
    (written : Array UInt32) (after : bound ≤ written.size) (room : written.size + count ≤ scheduleSize)
    (stable : ∀ initialized : Array UInt32, bound ≤ initialized.size →
      value (paddedSchedule initialized) initialized.size = value initialized initialized.size) :
    fillSchedule value (paddedSchedule written) written.size count =
      paddedSchedule (growSchedule value written written.size count) := by
  induction count generalizing written with
  | zero => simp [fillSchedule, growSchedule, List.range'_zero]
  | succ count ih =>
    simp only [fillSchedule, growSchedule, List.range'_succ, List.foldl_cons] at *
    rw [stable written after, padded_schedule_write _ _ (by omega)]
    have h := ih (written.push (value written written.size)) (by simp; omega) (by simp; omega)
    simpa only [Array.size_push] using h

private theorem growing_load (block : Bytes) (length : block.length = 64) :
    growSchedule (fun _ => sourceLoad block) #[] 0 loadedWords =
      Array.ofFn (fun i : Fin 16 => UInt32.ofNat (decodeBig ((block.drop (4 * i.val)).take 4))) := by
  simp only [growSchedule, List.foldl_push_eq_append, Array.empty_append]
  apply Array.ext
  · simp [loadedWords]
  · intro i left right
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range', Nat.one_mul,
      Nat.zero_add, Array.getElem_ofFn]
    simpa only [Array.size_ofFn, loadedWords] using source_load_matches block i length
      (by simpa only [Array.size_ofFn, loadedWords] using right)

def sourceSchedule (block : Bytes) : Array UInt32 :=
  let loaded := fillSchedule (fun _ => sourceLoad block) (Array.replicate scheduleSize 0) 0 loadedWords
  fillSchedule sourceExtend loaded loadedWords (scheduleSize - loadedWords)

theorem source_schedule_matches (block : Bytes) (length : block.length = 64) :
    sourceSchedule block = schedule block := by
  let loaded := growSchedule (fun _ => sourceLoad block) #[] 0 loadedWords
  have loadedSize : loaded.size = loadedWords := by
    simp [loaded, growing_size]
  have loading : fillSchedule (fun _ => sourceLoad block) (Array.replicate scheduleSize 0) 0 loadedWords =
      paddedSchedule loaded := by
    simpa [loaded, paddedSchedule] using
      filling_matches_growth (fun _ => sourceLoad block) 0 loadedWords #[] (by simp)
        (by decide) (fun _ _ => rfl)
  have extending : fillSchedule sourceExtend (paddedSchedule loaded) loadedWords (scheduleSize - loadedWords) =
      paddedSchedule (growSchedule sourceExtend loaded loadedWords (scheduleSize - loadedWords)) := by
    have h := filling_matches_growth sourceExtend loadedWords (scheduleSize - loadedWords) loaded (by simp [loadedSize])
      (by rw [loadedSize]; decide) (fun initialized enough => extend_uses_written_prefix initialized (by
        unfold loadedWords at enough
        omega))
    simpa only [loadedSize] using h
  have full : (growSchedule sourceExtend loaded loadedWords (scheduleSize - loadedWords)).size = scheduleSize := by
    rw [growing_size, loadedSize]
    decide
  calc
    sourceSchedule block = paddedSchedule (growSchedule sourceExtend loaded loadedWords (scheduleSize - loadedWords)) := by
      unfold sourceSchedule
      rw [loading]
      exact extending
    _ = growSchedule sourceExtend loaded loadedWords (scheduleSize - loadedWords) := by
      simp [paddedSchedule, full]
    _ = schedule block := by
      have loadedMatches : loaded =
          Array.ofFn (fun i : Fin 16 => UInt32.ofNat (decodeBig ((block.drop (4 * i.val)).take 4))) :=
        growing_load block length
      unfold growSchedule schedule
      simp only [source_extend_matches, loadedMatches]
      rfl

theorem source_compression_matches (start : Words) (block : Bytes) (length : block.length = 64) :
    sourceRounds start (fun i => (sourceSchedule block)[i]!) = compressBlock start block := by
  rw [source_schedule_matches block length]
  exact source_rounds_match_compression start block

def scheduleProfile : String :=
  String.intercalate "\n" [
    "truss-sha256-schedule-v1",
    s!"load width={loadWidth} weights={String.intercalate "," (loadWeights.map toString)}",
    s!"load from=0 until={loadedWords} stride={loadStride}",
    s!"extend from={loadedWords} until={scheduleSize} {scheduleAssignment.wire}",
    s!"compress zero={scheduleSize} load extend rounds"
  ]

private def workspaceExtent : Nat := 104
private def countWidth : Nat := 8
private def digestExtent : Nat := 32
private def pendingOffset : Nat := countWidth + digestExtent
private def paddingExtent : Nat := 128
private def paddingMarker : UInt8 := 128
private def lengthScale : Nat := 8

private def bigEndianPlaces (width : Nat) : List Nat :=
  (List.range width).reverse.map (fun i => 256 ^ i)

private def sourceEncode (width value : Nat) : Bytes :=
  (bigEndianPlaces width).map (fun place => UInt8.ofNat (value / place % 256))

private theorem source_encode_matches (width value : Nat) :
    sourceEncode width value = encodeBig width value := by
  induction width generalizing value with
  | zero => rfl
  | succ width ih =>
    rw [sourceEncode, bigEndianPlaces, List.range_succ_eq_map]
    rw [List.reverse_cons, ← List.map_reverse]
    rw [encodeBig, ← ih]
    simp [sourceEncode, bigEndianPlaces, Function.comp_def, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

private def sourceDecode (width : Nat) (bytes : Bytes) : Nat :=
  ((bigEndianPlaces width).zipWith (fun place byte => place * byte.toNat) bytes).sum

private theorem source_decode_matches (bytes : Bytes) : sourceDecode bytes.length bytes = decodeBig bytes := by
  induction bytes with
  | nil => rfl
  | cons byte rest ih =>
    have places : bigEndianPlaces (rest.length + 1) = 256 ^ rest.length :: bigEndianPlaces rest.length := by
      simp [bigEndianPlaces, List.range_succ, List.reverse_append]
    change sourceDecode (rest.length + 1) (byte :: rest) = _
    rw [sourceDecode, places]
    change 256 ^ rest.length * byte.toNat + sourceDecode rest.length rest =
      byte.toNat * 256 ^ rest.length + decodeBig rest
    rw [ih, Nat.mul_comm]

-- Each byte store is offset the next position of the contiguous destination.
def storeBytes (buffer : Bytes) (offset : Nat) : Bytes → Bytes
  | [] => buffer
  | byte :: rest => storeBytes (buffer.set offset byte) (offset + 1) rest

private theorem store_bytes_cons (head : UInt8) (buffer payload : Bytes) (offset : Nat) :
    storeBytes (head :: buffer) (offset + 1) payload = head :: storeBytes buffer offset payload := by
  induction payload generalizing buffer offset with
  | nil => rfl
  | cons byte rest ih => simpa only [storeBytes, List.set_cons_succ] using ih (buffer.set offset byte) (offset + 1)

private theorem store_bytes_zero (buffer payload : Bytes) (fits : payload.length ≤ buffer.length) :
    storeBytes buffer 0 payload = payload ++ buffer.drop payload.length := by
  induction payload generalizing buffer with
  | nil => rfl
  | cons byte rest ih =>
    cases buffer with
    | nil => simp at fits
    | cons head tail =>
      have enough : rest.length ≤ tail.length := by simpa using fits
      simp [storeBytes, store_bytes_cons, ih tail enough]

private theorem store_bytes_exact (buffer payload : Bytes) (offset : Nat) (fits : offset + payload.length ≤ buffer.length) :
    storeBytes buffer offset payload = buffer.take offset ++ payload ++ buffer.drop (offset + payload.length) := by
  induction offset generalizing buffer with
  | zero => simpa using store_bytes_zero buffer payload (by simpa using fits)
  | succ offset ih =>
    cases buffer with
    | nil => simp at fits
    | cons head tail =>
      have enough : offset + payload.length ≤ tail.length := by simp at fits; omega
      simp [store_bytes_cons, ih tail enough, Nat.succ_add]

private theorem store_bytes_append (buffer left right : Bytes) (offset : Nat) :
    storeBytes buffer offset (left ++ right) = storeBytes (storeBytes buffer offset left) (offset + left.length) right := by
  induction left generalizing buffer offset with
  | nil => simp [storeBytes]
  | cons head tail ih =>
    simp [storeBytes, ih, Nat.add_assoc, Nat.add_comm 1]

private theorem store_among_zeros (head payload : Bytes) (before after : Nat) :
    storeBytes (head ++ List.replicate (before + payload.length + after) 0)
      (head.length + before) payload =
        head ++ List.replicate before 0 ++ payload ++ List.replicate after 0 := by
  rw [store_bytes_exact _ _ _ (by simp; omega)]
  rw [List.take_length_add_append,
    show head.length + before + payload.length = head.length + (before + payload.length) by omega,
    List.drop_length_add_append]
  simp [Nat.min_eq_left (by omega : before ≤ before + payload.length + after), List.append_assoc]

private def paddingEnd (total : Nat) : Nat :=
  if total % blockBytes < blockBytes - countWidth then blockBytes else paddingExtent

def sourcePadding (pending : Bytes) (total : Nat) : Bytes :=
  let copied := storeBytes (List.replicate paddingExtent 0) 0 pending
  let marked := storeBytes copied (total % blockBytes) [paddingMarker]
  let trailer := sourceEncode countWidth (total * lengthScale)
  let finished := storeBytes marked (paddingEnd total - countWidth) trailer
  finished.take (paddingEnd total)

theorem source_padding_matches (pending : Bytes) (total : Nat)
    (represents : pending.length = total % blockBytes) :
    sourcePadding pending total = pending ++ padding total := by
  let tail := pending.length
  have tailBound : tail < blockBytes := by
    change pending.length < blockBytes
    rw [represents]
    exact Nat.mod_lt total (by decide)
  have copied : storeBytes (List.replicate paddingExtent 0) 0 pending =
      pending ++ List.replicate (paddingExtent - tail) 0 := by
    rw [store_bytes_zero _ _ (by simp; unfold blockBytes paddingExtent at *; omega), List.drop_replicate]
  have markRoom : paddingExtent - tail = 0 + [paddingMarker].length + (paddingExtent - tail - 1) := by
    simp only [List.length_singleton, Nat.zero_add]
    unfold blockBytes paddingExtent at *
    omega
  have marker : storeBytes (pending ++ List.replicate (paddingExtent - tail) 0) tail [paddingMarker] =
      (pending ++ [paddingMarker]) ++ List.replicate (paddingExtent - tail - 1) 0 := by
    calc
      _ = storeBytes (pending ++ List.replicate (0 + [paddingMarker].length + (paddingExtent - tail - 1)) 0)
          tail [paddingMarker] := by rw [← markRoom]
      _ = _ := by simpa only [tail, Nat.add_zero, List.replicate_zero, List.append_nil] using
        store_among_zeros pending [paddingMarker] 0 (paddingExtent - tail - 1)
  let before := zeros total
  let trailer := lengthTrailer total
  let endAt := paddingEnd total
  have trailerSize : trailer.length = countWidth := by simp [trailer, lengthTrailer, countWidth]
  have trailerAt : (pending ++ [paddingMarker]).length + before = endAt - countWidth := by
    simp only [List.length_append, List.length_singleton, represents]
    change total % 64 + 1 +
      (if total % 64 < 56 then 55 - total % 64 else 119 - total % 64) =
      (if total % 64 < 56 then 64 else 128) - 8
    have modBound : total % 64 < 64 := Nat.mod_lt _ (by decide)
    by_cases single : total % 64 < 56
    · simp only [if_pos single]; omega
    · simp only [if_neg single]; omega
  have trailerStart : (pending ++ [paddingMarker]).length + before + trailer.length = endAt := by
    rw [trailerAt, trailerSize]
    unfold endAt paddingEnd blockBytes countWidth paddingExtent
    split <;> decide
  have zerosExtent : paddingExtent - tail - 1 = before + trailer.length + (paddingExtent - endAt) := by
    have leEnd : endAt ≤ paddingExtent := by unfold endAt paddingEnd; split <;> decide
    simp only [List.length_append, List.length_singleton] at trailerStart
    change pending.length + 1 + before + trailer.length = endAt at trailerStart
    change paddingExtent - pending.length - 1 = before + trailer.length + (paddingExtent - endAt)
    omega
  have encodeTrailer : sourceEncode countWidth (total * lengthScale) = trailer := by
    simp [source_encode_matches, countWidth, lengthScale, trailer, lengthTrailer, Nat.mul_comm]
  change (storeBytes (storeBytes (storeBytes (List.replicate paddingExtent 0) 0 pending)
    (total % blockBytes) [paddingMarker]) (endAt - countWidth) (sourceEncode countWidth (total * lengthScale))).take endAt = _
  rw [copied, ← represents]
  change (storeBytes (storeBytes (pending ++ List.replicate (paddingExtent - tail) 0) tail [paddingMarker])
    (endAt - countWidth) (sourceEncode countWidth (total * lengthScale))).take endAt = _
  rw [marker, encodeTrailer, ← trailerAt, zerosExtent, store_among_zeros]
  let live := (pending ++ [paddingMarker]) ++ List.replicate before 0 ++ trailer
  have liveLength : live.length = endAt := by
    simpa only [live, List.length_append, List.length_replicate] using trailerStart
  change (live ++ List.replicate (paddingExtent - endAt) 0).take endAt = _
  rw [← liveLength, List.take_left]
  simp [live, padding, paddingMarker, before, trailer, List.append_assoc]

private def readStoredChain (decode : Bytes → Nat) (workspace : Bytes) : Words :=
  let word := fun i => UInt32.ofNat (decode ((workspace.drop (countWidth + i * loadStride)).take loadWidth))
  ⟨word 0, word 1, word 2, word 3, word 4, word 5, word 6, word 7⟩

private def sourceChain (workspace : Bytes) : Words :=
  readStoredChain (sourceDecode loadWidth) workspace

theorem workspace_chain_matches (workspace : Bytes) (full : workspace.length = workspaceExtent) :
    sourceChain workspace = readStoredChain decodeBig workspace := by
  have words (index : Nat) (admitted : index < 8) :
      sourceDecode loadWidth ((workspace.drop (countWidth + index * loadStride)).take loadWidth) =
        decodeBig ((workspace.drop (countWidth + index * loadStride)).take loadWidth) := by
    let window := (workspace.drop (countWidth + index * loadStride)).take loadWidth
    have exactWidth : window.length = loadWidth := by
      simp only [window, List.length_take, List.length_drop, full, workspaceExtent,
        countWidth, loadStride, loadWidth]
      omega
    simpa only [exactWidth] using source_decode_matches window
  unfold sourceChain readStoredChain
  simp only [
    words 0 (by decide), words 1 (by decide), words 2 (by decide), words 3 (by decide),
    words 4 (by decide), words 5 (by decide), words 6 (by decide), words 7 (by decide)]

def workspaceStream (workspace : Bytes) : Stream Words :=
  let total := sourceDecode countWidth (workspace.take countWidth)
  ⟨total, ⟨sourceChain workspace, (workspace.drop pendingOffset).take (total % blockBytes)⟩⟩

theorem workspace_count_matches (workspace : Bytes) (full : workspace.length = workspaceExtent) :
    (workspaceStream workspace).total = decodeBig (workspace.take countWidth) := by
  have width : (workspace.take countWidth).length = countWidth := by
    simp [List.length_take, full, workspaceExtent, countWidth]
  change sourceDecode countWidth (workspace.take countWidth) = decodeBig (workspace.take countWidth)
  simpa only [width] using source_decode_matches (workspace.take countWidth)

private theorem workspace_stream_valid (workspace : Bytes) (full : workspace.length = workspaceExtent)
    (admitted : (workspaceStream workspace).total ≤ maxMessageBytes) : (workspaceStream workspace).wellFormed := by
  refine ⟨admitted, ?_⟩
  have pending : (workspace.drop pendingOffset).length = blockBytes := by
    simp [List.length_drop, full, workspaceExtent, pendingOffset, countWidth, digestExtent, blockBytes]
  change ((workspace.drop pendingOffset).take ((workspaceStream workspace).total % blockBytes)).length =
    (workspaceStream workspace).total % blockBytes
  rw [List.length_take, pending, Nat.min_eq_left (Nat.le_of_lt (Nat.mod_lt _ (by decide)))]

private def sourceCompress (state : Words) (block : Bytes) : Words :=
  sourceRounds state (fun i => (sourceSchedule block)[i]!)

private def sourceFinishBlocks (stream : Stream Words) : Words :=
  let bytes := sourcePadding stream.data.pending stream.total
  let first := sourceCompress stream.data.chain (bytes.take blockBytes)
  if paddingEnd stream.total != blockBytes then sourceCompress first (bytes.drop blockBytes) else first

private theorem source_finish_blocks_matches (stream : Stream Words) (valid : stream.wellFormed) :
    sourceFinishBlocks stream = snapshot compressBlock stream := by
  let bytes := stream.data.pending ++ padding stream.total
  have length : bytes.length = if stream.total % blockBytes < 56 then 64 else 128 := by
    simpa only [bytes, List.length_append, valid.2] using final_block_length stream.total
  have firstSize : (bytes.take blockBytes).length = 64 := by
    rw [List.length_take, length]
    split <;> decide
  unfold sourceFinishBlocks
  rw [source_padding_matches _ _ valid.2]
  change (if paddingEnd stream.total != blockBytes then
    sourceCompress (sourceCompress stream.data.chain (bytes.take blockBytes)) (bytes.drop blockBytes)
    else sourceCompress stream.data.chain (bytes.take blockBytes)) = _
  rw [show sourceCompress stream.data.chain (bytes.take blockBytes) = _ from source_compression_matches _ _ firstSize]
  rw [← finish_blocks_exact compressBlock stream valid]
  by_cases single : stream.total % blockBytes < 56
  · have firstOnly : paddingEnd stream.total = blockBytes := if_pos single
    simp [firstOnly, finishBlocks, single, bytes]
  · have secondSize : (bytes.drop blockBytes).length = 64 := by
      rw [List.length_drop, length, if_neg single]
      decide
    have second : paddingEnd stream.total ≠ blockBytes := by
      change (if stream.total % blockBytes < 56 then blockBytes else paddingExtent) ≠ blockBytes
      rw [if_neg single]
      decide
    rw [if_pos (by simpa using second)]
    unfold sourceCompress
    rw [source_compression_matches _ _ secondSize]
    simp [finishBlocks, single, bytes]

private def chainWords (state : Words) : List UInt32 :=
  [state.a, state.b, state.c, state.d, state.e, state.f, state.g, state.h]

private theorem encode_chain_words (state : Words) :
    (chainWords state).flatMap (encodeBig 4 ∘ UInt32.toNat) = encodeWords state := rfl

private def sourceStoreChain (output : Bytes) (offset : Nat) (chain : List UInt32) : Bytes :=
  match chain with
  | [] => output
  | word :: rest => sourceStoreChain (storeBytes output offset (sourceEncode loadWidth word.toNat)) (offset + loadWidth) rest

private theorem chain_store_matches (output : Bytes) (offset : Nat) (chain : List UInt32) :
    sourceStoreChain output offset chain =
      storeBytes output offset (chain.flatMap (encodeBig 4 ∘ UInt32.toNat)) := by
  induction chain generalizing output offset with
  | nil => rfl
  | cons word rest ih =>
    simp only [sourceStoreChain, source_encode_matches, ih, List.flatMap_cons, Function.comp_apply, loadWidth]
    rw [store_bytes_append, encode_big_length]

def sourceFinish (workspace output : Bytes) : Bool × Bytes :=
  if workspace.length != workspaceExtent || output.length < digestExtent then (false, output) else
  let stream := workspaceStream workspace
  if stream.total > maxMessageBytes then (false, output) else
  (true, sourceStoreChain output 0 (chainWords (sourceFinishBlocks stream)))

theorem source_finish_correct (workspace output : Bytes) (full : workspace.length = workspaceExtent)
    (capacity : digestExtent ≤ output.length) (admitted : (workspaceStream workspace).total ≤ maxMessageBytes) :
    sourceFinish workspace output =
      (true, encodeWords (snapshot compressBlock (workspaceStream workspace)) ++ output.drop digestExtent) := by
  unfold sourceFinish
  simp [full, Nat.not_lt.mpr capacity, Nat.not_lt.mpr admitted]
  rw [source_finish_blocks_matches _ (workspace_stream_valid workspace full admitted),
    chain_store_matches, encode_chain_words]
  rw [store_bytes_zero _ _ (by rw [digest_output_extent]; exact capacity), digest_output_extent]
  rfl

theorem source_finish_rejects (workspace output : Bytes)
    (invalid : workspace.length ≠ workspaceExtent ∨ output.length < digestExtent ∨
      maxMessageBytes < (workspaceStream workspace).total) :
    sourceFinish workspace output = (false, output) := by
  unfold sourceFinish
  rcases invalid with extent | capacity | total
  · simp [extent]
  · simp [capacity]
  · split <;> simp_all

def finishProfile : String :=
  String.intercalate "\n" [
    "truss-sha256-finish-v1",
    s!"finish workspace={workspaceExtent} digest={digestExtent} maximum={maxMessageBytes}",
    s!"count read={countWidth} write={countWidth} multiplier={lengthScale}",
    s!"chain words=8 load={countWidth} stride={loadStride} store=0",
    s!"padding zero={paddingExtent} modulo={blockBytes} copy={pendingOffset} marker={paddingMarker.toNat}",
    s!"boundary short={blockBytes - countWidth} single={blockBytes} double={paddingExtent}",
    s!"compress first=0..{blockBytes} second={blockBytes}..boundary"
  ]

-- Bytes after the live pending prefix remain in the workspace but have no
-- influence on the count, chaining words, or future block contents.
structure WorkspaceImage where
  count : Nat
  chain : Words
  pendingArea : Bytes
  deriving DecidableEq, Repr

def WorkspaceImage.stream (image : WorkspaceImage) : Stream Words :=
  ⟨image.count, ⟨image.chain, image.pendingArea.take (image.count % blockBytes)⟩⟩

private def initialWorkspace : WorkspaceImage := ⟨0, initial, List.replicate blockBytes 0⟩

def sourceBegin (extent : Nat) (workspace : WorkspaceImage) : Bool × WorkspaceImage :=
  if extent ≠ workspaceExtent then (false, workspace) else (true, initialWorkspace)

theorem source_begin_correct (workspace : WorkspaceImage) :
    (sourceBegin workspaceExtent workspace).1 = true ∧
    (sourceBegin workspaceExtent workspace).2.stream = begin initial ∧
    (sourceBegin workspaceExtent workspace).2.pendingArea.length = blockBytes := by
  simp [sourceBegin, initialWorkspace, WorkspaceImage.stream, begin]

theorem source_begin_rejects (extent : Nat) (workspace : WorkspaceImage) (bad : extent ≠ workspaceExtent) :
    sourceBegin extent workspace = (false, workspace) := by
  simp [sourceBegin, bad]

private theorem stored_length (buffer payload : Bytes) (offset : Nat)
    (fits : offset + payload.length ≤ buffer.length) :
    (storeBytes buffer offset payload).length = buffer.length := by
  rw [store_bytes_exact _ _ _ fits]
  simp only [List.length_append, List.length_take, List.length_drop,
    Nat.min_eq_left (by omega : offset ≤ buffer.length)]
  omega

private theorem stored_prefix (buffer payload : Bytes) (offset : Nat)
    (fits : offset + payload.length ≤ buffer.length) :
    (storeBytes buffer offset payload).take (offset + payload.length) =
      buffer.take offset ++ payload := by
  rw [store_bytes_exact _ _ _ fits]
  have size : (buffer.take offset ++ payload).length = offset + payload.length := by
    simp [Nat.min_eq_left (by omega : offset ≤ buffer.length)]
  rw [← size, List.take_left]

private theorem workspace_image_valid (image : WorkspaceImage) (full : image.pendingArea.length = blockBytes)
    (admitted : image.count ≤ maxMessageBytes) : image.stream.wellFormed := by
  unfold WorkspaceImage.stream
  refine ⟨admitted, ?_⟩
  rw [List.length_take, full, Nat.min_eq_left (Nat.le_of_lt (Nat.mod_lt _ (by decide)))]

private def sourceUpdateLoop (state : Words) (input : Bytes) (cursor : Nat) : Nat × Words :=
  if blockBytes ≤ input.length - cursor then
    let next := sourceCompress state ((input.drop cursor).take blockBytes)
    sourceUpdateLoop next input (cursor + blockBytes)
  else (cursor, state)
termination_by input.length - cursor
decreasing_by unfold blockBytes at *; omega

private def consumeInput (state : Words) (input : Bytes) (cursor : Nat) : Buffered Words :=
  let (after, state) := sourceUpdateLoop state input cursor
  ⟨state, input.drop after⟩

private theorem source_update_loop_matches (state : Words) (input : Bytes) (cursor : Nat) :
    consumeInput state input cursor = flush compressBlock state (input.drop cursor) := by
  unfold consumeInput
  rw [sourceUpdateLoop, flush, List.length_drop]
  by_cases full : blockBytes ≤ input.length - cursor
  · simp only [if_pos full]
    have admitted : ((input.drop cursor).take blockBytes).length = 64 := by
      rw [List.length_take, List.length_drop, Nat.min_eq_left full]
      rfl
    have compressed : sourceCompress state ((input.drop cursor).take blockBytes) =
        compressBlock state ((input.drop cursor).take blockBytes) := source_compression_matches _ _ admitted
    rw [compressed, List.drop_drop]
    exact source_update_loop_matches _ _ _
  · simp only [if_neg full]
termination_by input.length - cursor
decreasing_by unfold blockBytes at *; omega

private def sourceAdvance (workspace : WorkspaceImage) (input : Bytes) : WorkspaceImage :=
  let buffered := workspace.count % blockBytes
  let room := blockBytes - buffered
  let total := workspace.count + input.length
  if input.length < room then
    ⟨total, workspace.chain, storeBytes workspace.pendingArea buffered input⟩
  else
    let current := if buffered ≠ 0 then
      let filled := storeBytes workspace.pendingArea buffered (input.take room)
      (sourceCompress workspace.chain filled, room, filled)
    else (workspace.chain, 0, workspace.pendingArea)
    let next := consumeInput current.1 input current.2.1
    ⟨total, next.chain, storeBytes current.2.2 0 next.pending⟩

private theorem commit_pending (previous : Bytes) (data : Buffered Words) (total : Nat)
    (valid : previous.length = blockBytes) (extent : data.pending.length = total % blockBytes) :
    let image : WorkspaceImage := ⟨total, data.chain, storeBytes previous 0 data.pending⟩
    image.stream = ⟨total, data⟩ ∧ image.pendingArea.length = blockBytes := by
  have room : data.pending.length ≤ previous.length := by
    rw [valid, extent]
    exact Nat.le_of_lt (Nat.mod_lt _ (by decide))
  have prefixWritten := stored_prefix previous data.pending 0 (by simp [room])
  constructor
  · cases data
    simp [WorkspaceImage.stream, ← extent, Nat.zero_add] at prefixWritten ⊢
    exact prefixWritten
  · exact (stored_length previous data.pending 0 (by simp [room])).trans valid

private theorem advance_matches (workspace : WorkspaceImage) (input : Bytes)
    (full : workspace.pendingArea.length = blockBytes) :
    let result := sourceAdvance workspace input
    result.stream = ⟨workspace.count + input.length,
      flush compressBlock workspace.chain (workspace.stream.data.pending ++ input)⟩ ∧
      result.pendingArea.length = blockBytes := by
  let buffered := workspace.count % blockBytes
  let room := blockBytes - buffered
  let total := workspace.count + input.length
  let pending := workspace.pendingArea.take buffered
  have pendingSize : pending.length = buffered := by
    exact List.length_take_of_le (full ▸ Nat.le_of_lt (Nat.mod_lt _ (by decide)))
  have bufferedBound : buffered < blockBytes := Nat.mod_lt _ (by decide)
  have normalized : (buffered + input.length) % blockBytes = total % blockBytes :=
    Nat.mod_add_mod _ _ _
  have reducedExtent : (flush compressBlock workspace.chain (pending ++ input)).pending.length = total % blockBytes := by
    rw [flush_pending_length, List.length_append, pendingSize, normalized]
  change (sourceAdvance workspace input).stream = ⟨total, flush compressBlock workspace.chain (pending ++ input)⟩ ∧
    (sourceAdvance workspace input).pendingArea.length = blockBytes
  unfold sourceAdvance
  by_cases short : input.length < room
  · simp only [room, buffered] at short
    rw [if_pos short]
    have small : buffered + input.length < blockBytes := by unfold room buffered at *; omega
    have appended : ¬ blockBytes ≤ (pending ++ input).length := by
      simp [pendingSize]
      omega
    have written := stored_prefix workspace.pendingArea input buffered (by omega)
    have countMod : total % blockBytes = buffered + input.length :=
      normalized.symm.trans (Nat.mod_eq_of_lt small)
    rw [flush, if_neg appended]
    refine ⟨?_, (stored_length workspace.pendingArea input buffered (by omega)).trans full⟩
    change (⟨total, ⟨workspace.chain, (storeBytes workspace.pendingArea buffered input).take (total % blockBytes)⟩⟩ : Stream Words) = _
    rw [countMod]
    exact congrArg (fun ready => (⟨total, ⟨workspace.chain, ready⟩⟩ : Stream Words)) written
  · have more : ¬ input.length < blockBytes - workspace.count % blockBytes := short
    rw [if_neg more]
    by_cases empty : buffered = 0
    · rw [if_neg (fun notzero => notzero empty)]
      have none : pending = [] := by simp [pending, empty]
      have same : consumeInput workspace.chain input 0 = flush compressBlock workspace.chain (pending ++ input) := by
        rw [source_update_loop_matches, none, List.nil_append, List.drop_zero]
      simp only [same]
      exact commit_pending workspace.pendingArea _ total full reducedExtent
    · rw [if_pos empty]
      have fills : room ≤ input.length := Nat.le_of_not_gt short
      have size : (input.take room).length = room := List.length_take_of_le fills
      have joined : buffered + (input.take room).length = blockBytes := by
        rw [size]
        unfold room
        omega
      have fit : buffered + (input.take room).length ≤ workspace.pendingArea.length := by omega
      let filled := storeBytes workspace.pendingArea buffered (input.take room)
      have filledSize : filled.length = blockBytes := (stored_length _ _ _ fit).trans full
      have first : filled = pending ++ input.take room := by
        have prefixWritten : filled.take (buffered + (input.take room).length) = pending ++ input.take room :=
          stored_prefix workspace.pendingArea (input.take room) buffered fit
        rw [joined, List.take_of_length_le (Nat.le_of_eq filledSize)] at prefixWritten
        exact prefixWritten
      have same : consumeInput (sourceCompress workspace.chain filled) input room =
          flush compressBlock workspace.chain (pending ++ input) := by
        rw [source_update_loop_matches, show sourceCompress workspace.chain filled = _ from
          source_compression_matches _ _ filledSize, first]
        have enough : blockBytes ≤ (pending ++ input).length := by simp [pendingSize]; omega
        have inputHead : (pending ++ input).take blockBytes = pending ++ input.take room := by
          rw [List.take_append, List.take_of_length_le (by omega), pendingSize]
        have inputTail : (pending ++ input).drop blockBytes = input.drop room := by
          rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, pendingSize]
        have split : flush compressBlock workspace.chain (pending ++ input) =
            flush compressBlock (compressBlock workspace.chain (pending ++ input.take room)) (input.drop room) := by
          rw [flush, if_pos enough, inputHead, inputTail]
        exact split.symm
      let next := consumeInput (sourceCompress workspace.chain filled) input room
      change (⟨total, next.chain, storeBytes filled 0 next.pending⟩ : WorkspaceImage).stream = _ ∧
        (storeBytes filled 0 next.pending).length = blockBytes
      unfold next
      rw [same]
      exact commit_pending filled _ total filledSize reducedExtent

def sourceUpdate (extent : Nat) (workspace : WorkspaceImage) (input : Bytes) : Bool × WorkspaceImage :=
  if extent ≠ workspaceExtent then (false, workspace) else
  if workspace.count > maxMessageBytes ∨ input.length > maxMessageBytes - workspace.count then (false, workspace) else
  if input.isEmpty then (true, workspace) else (true, sourceAdvance workspace input)

theorem source_update_correct (workspace : WorkspaceImage) (input : Bytes)
    (full : workspace.pendingArea.length = blockBytes) (admitted : workspace.count ≤ maxMessageBytes) :
    let result := sourceUpdate workspaceExtent workspace input
    (result.1, result.2.stream) = update compressBlock workspace.stream input ∧
    result.2.pendingArea.length = blockBytes := by
  dsimp only
  unfold sourceUpdate
  simp only [ne_self_iff_false, if_false]
  by_cases fits : workspace.count + input.length ≤ maxMessageBytes
  · have readable := workspace_image_valid workspace full admitted
    have sizeLimit : input.length ≤ maxMessageBytes - workspace.count := by omega
    rw [if_neg (fun either => either.elim (Nat.not_lt.mpr admitted) (Nat.not_lt.mpr sizeLimit))]
    unfold update
    have admissible : workspace.stream.total + input.length ≤ maxMessageBytes := fits
    rw [if_pos admissible]
    cases input with
    | nil =>
      simp [WorkspaceImage.stream, full]
      rw [flush, if_neg (by
        change ¬ blockBytes ≤ workspace.stream.data.pending.length
        rw [readable.2]
        exact Nat.not_le_of_lt (Nat.mod_lt _ (by decide)))]
    | cons first rest =>
      have progress := advance_matches workspace (first :: rest) full
      simp only [List.isEmpty_cons, Bool.false_eq_true, if_false]
      exact ⟨congrArg (fun next => (true, next)) progress.1, progress.2⟩
  · have tooLong : input.length > maxMessageBytes - workspace.count := by omega
    rw [if_pos (Or.inr tooLong)]
    unfold update
    have notAdmitted : ¬ workspace.stream.total + input.length ≤ maxMessageBytes := fits
    rw [if_neg notAdmitted]
    exact ⟨rfl, full⟩

theorem source_update_rejects (extent : Nat) (workspace : WorkspaceImage) (input : Bytes)
    (invalid : extent ≠ workspaceExtent ∨ maxMessageBytes < workspace.count ∨
      maxMessageBytes < workspace.count + input.length) :
    sourceUpdate extent workspace input = (false, workspace) := by
  unfold sourceUpdate
  rcases invalid with bad | count | combined
  · simp [bad]
  · split <;> simp_all
  · split
    · rfl
    · by_cases count : maxMessageBytes < workspace.count
      · simp [count]
      · have tooLong : maxMessageBytes - workspace.count < input.length := by omega
        simp [tooLong]

def sourceUpdateChunks (workspace : WorkspaceImage) (chunks : List Bytes) : WorkspaceImage :=
  chunks.foldl (fun before input => (sourceUpdate workspaceExtent before input).2) workspace

private theorem source_update_chunks_matches (workspace : WorkspaceImage) (chunks : List Bytes)
    (full : workspace.pendingArea.length = blockBytes)
    (admitted : workspace.count + chunks.flatten.length ≤ maxMessageBytes) :
    let final := sourceUpdateChunks workspace chunks
    final.stream = updateChunks compressBlock workspace.stream chunks ∧
      final.pendingArea.length = blockBytes ∧ final.count ≤ maxMessageBytes := by
  induction chunks generalizing workspace with
  | nil =>
    have valid : workspace.count ≤ maxMessageBytes := by simpa using admitted
    simpa [sourceUpdateChunks, updateChunks] using And.intro full valid
  | cons chunk rest ih =>
    change workspace.count + (chunk ++ rest.flatten).length ≤ maxMessageBytes at admitted
    have valid : workspace.count ≤ maxMessageBytes := by omega
    have fits : workspace.stream.total + chunk.length ≤ maxMessageBytes := by
      change workspace.count + chunk.length ≤ maxMessageBytes
      simp only [List.length_append] at admitted
      omega
    let next := (sourceUpdate workspaceExtent workspace chunk).2
    have step := source_update_correct workspace chunk full valid
    have stream : next.stream = (update compressBlock workspace.stream chunk).2 := congrArg Prod.snd step.1
    have count : next.count = workspace.count + chunk.length := by
      have count := congrArg Stream.total stream
      have fitsCount : workspace.count + chunk.length ≤ maxMessageBytes := fits
      simpa only [WorkspaceImage.stream, update, if_pos fitsCount] using count
    have enough : next.count + rest.flatten.length ≤ maxMessageBytes := by
      rw [count]
      simpa only [List.length_append, Nat.add_assoc] using admitted
    change (sourceUpdateChunks next rest).stream =
        updateChunks compressBlock (update compressBlock workspace.stream chunk).2 rest ∧
      (sourceUpdateChunks next rest).pendingArea.length = blockBytes ∧
      (sourceUpdateChunks next rest).count ≤ maxMessageBytes
    rw [← stream]
    exact ih next step.2 enough

def WorkspaceImage.bytes (image : WorkspaceImage) : Bytes :=
  encodeBig countWidth image.count ++ encodeWords image.chain ++ image.pendingArea

private theorem encoded_word_at (words : List UInt32) (tail : Bytes) (index : Nat) (present : index < words.length) :
    UInt32.ofNat (decodeBig (((words.flatMap (encodeBig 4 ∘ UInt32.toNat) ++ tail).drop (index * 4)).take 4)) =
      words[index] := by
  induction index generalizing words with
  | zero =>
    cases words with
    | nil => simp at present
    | cons word rest =>
      simp only [List.flatMap_cons, Function.comp_apply, List.append_assoc, Nat.zero_mul, List.drop_zero, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
        decode_encode_big 4 word.toNat (by exact word.toNat_lt)]
      simp
  | succ index ih =>
    cases words with
    | nil => simp at present
    | cons word rest =>
      simp only [List.flatMap_cons, Function.comp_apply, List.append_assoc, List.getElem_cons_succ]
      rw [show (index + 1) * 4 = (encodeBig 4 word.toNat).length + index * 4 by simp; omega,
        List.drop_length_add_append]
      exact ih rest (by simpa using present)

private theorem workspace_image_extent (image : WorkspaceImage) (full : image.pendingArea.length = blockBytes) :
    image.bytes.length = workspaceExtent := by
  simp [WorkspaceImage.bytes, full, digest_output_extent, countWidth, blockBytes, workspaceExtent]

theorem workspace_image_decodes (image : WorkspaceImage) (full : image.pendingArea.length = blockBytes)
    (admitted : image.count ≤ maxMessageBytes) : workspaceStream image.bytes = image.stream := by
  have extent := workspace_image_extent image full
  have count : (workspaceStream image.bytes).total = image.count := by
    have takeCount : image.bytes.take countWidth = encodeBig countWidth image.count := by
      let encoded := encodeBig countWidth image.count
      calc
        _ = image.bytes.take encoded.length := by simp [encoded]
        _ = encoded := by
          unfold WorkspaceImage.bytes
          rw [List.append_assoc]
          exact List.take_left
    rw [workspace_count_matches _ extent, takeCount, decode_encode_big]
    unfold countWidth maxMessageBytes at *
    omega
  have chain : sourceChain image.bytes = image.chain := by
    rw [workspace_chain_matches _ extent]
    have read_word (index : Nat) (valid : index < 8) :
        UInt32.ofNat (decodeBig ((image.bytes.drop (countWidth + index * loadStride)).take loadWidth)) =
          (chainWords image.chain)[index]'(by simpa [chainWords] using valid) := by
      simp only [WorkspaceImage.bytes, ← encode_chain_words, List.append_assoc, loadStride, loadWidth]
      rw [show countWidth + index * 4 = (encodeBig countWidth image.count).length + index * 4 by simp,
        List.drop_length_add_append]
      exact encoded_word_at _ _ _ (by simpa [chainWords] using valid)
    unfold readStoredChain
    simp only [read_word 0 (by decide), read_word 1 (by decide), read_word 2 (by decide),
      read_word 3 (by decide), read_word 4 (by decide), read_word 5 (by decide),
      read_word 6 (by decide), read_word 7 (by decide)]
    cases image.chain
    rfl
  have pending : image.bytes.drop pendingOffset = image.pendingArea := by
    rw [show pendingOffset = (encodeBig countWidth image.count ++ encodeWords image.chain).length by
      simp [pendingOffset, digest_output_extent, countWidth, digestExtent]]
    exact List.drop_left
  change (⟨(workspaceStream image.bytes).total, ⟨sourceChain image.bytes,
    (image.bytes.drop pendingOffset).take ((workspaceStream image.bytes).total % blockBytes)⟩⟩ : Stream Words) = _
  rw [count, chain, pending]
  rfl

theorem source_stream_finish (workspace : WorkspaceImage) (chunks : List Bytes) (output : Bytes)
    (admitted : chunks.flatten.length ≤ maxMessageBytes) (capacity : digestExtent ≤ output.length) :
    let initialized := (sourceBegin workspaceExtent workspace).2
    let final := sourceUpdateChunks initialized chunks
    sourceFinish final.bytes output = (true, digest chunks.flatten ++ output.drop digestExtent) := by
  let initialized := (sourceBegin workspaceExtent workspace).2
  let final := sourceUpdateChunks initialized chunks
  have started := source_begin_correct workspace
  have zero : initialized.count = 0 := by
    have total := congrArg Stream.total started.2.1
    exact total
  have steps := source_update_chunks_matches initialized chunks started.2.2 (by simpa only [zero, Nat.zero_add] using admitted)
  have extent := workspace_image_extent final steps.2.1
  have valid : (workspaceStream final.bytes).total ≤ maxMessageBytes := by
    rw [workspace_image_decodes final steps.2.1 steps.2.2]
    exact steps.2.2
  change sourceFinish final.bytes output = _
  rw [source_finish_correct _ _ extent capacity valid, workspace_image_decodes _ steps.2.1 steps.2.2,
    steps.1, started.2.1, streamed_digest _ admitted]

def updateProfile : String :=
  String.intercalate "\n" [
    "truss-sha256-update-v1",
    s!"begin workspace={workspaceExtent} count=0 chain={String.intercalate "," ((chainWords initial).map (toString ∘ UInt32.toNat))}",
    s!"initialize count=0 chain={countWidth} zero={pendingOffset}..{workspaceExtent}",
    s!"update workspace={workspaceExtent} maximum={maxMessageBytes} skip-empty",
    s!"copy base={pendingOffset} from=0",
    s!"advance modulo={blockBytes} short=room copy-buffered update-count",
    s!"advance fill=0..room workspace={pendingOffset}..{workspaceExtent} cursor=room",
    s!"advance block={blockBytes} copy-remainder chain={countWidth} update-count=0"
  ]

end Truss.Sha256

def main (args : List String) : IO Unit :=
  if args == ["--rounds-profile"] then IO.println Truss.Sha256.roundsProfile
  else if args == ["--schedule-profile"] then IO.println Truss.Sha256.scheduleProfile
  else if args == ["--finish-profile"] then IO.println Truss.Sha256.finishProfile
  else if args == ["--update-profile"] then IO.println Truss.Sha256.updateProfile
  else IO.print Truss.Sha256.witness
