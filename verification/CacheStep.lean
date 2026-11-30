import ReplayWire

namespace Truss.CacheStep

open AffineReplay ReplayArena ReplayWire

-- Only the step header is decoded here. The scanner validates the weights
-- of a combination after the header supplies its width and parent indices.
structure Input where
  length : Nat
  cursor : Nat
  limit : Nat
  index : Nat
  byte : Nat → Nat

structure Header where
  width : Nat
  tag : Nat
  left : Nat
  right : Nat
  deriving DecidableEq

inductive Operand where
  | literal (n : Nat)
  | length
  | cursor
  | limit
  | index
  | remaining
  | byte (offset : Nat)
  | u16 (offset : Nat)

def Operand.eval (input : Input) : Operand → Nat
  | .literal n => n
  | .length => input.length
  | .cursor => input.cursor
  | .limit => input.limit
  | .index => input.index
  | .remaining => input.limit - input.cursor
  | .byte offset => input.byte (input.cursor + offset)
  | .u16 offset => input.byte (input.cursor + offset) + 256 * input.byte (input.cursor + offset + 1)

inductive Decision where
  | ret (width tag left right : Operand)
  | less (left right : Operand) (yes no : Decision)
  | equal (left right : Operand) (yes no : Decision)

def Decision.eval (input : Input) : Decision → Header
  | .ret width tag left right =>
      ⟨width.eval input, tag.eval input, left.eval input, right.eval input⟩
  | .less left right yes no =>
      if left.eval input < right.eval input then yes.eval input else no.eval input
  | .equal left right yes no =>
      if left.eval input = right.eval input then yes.eval input else no.eval input

def reject : Decision := .ret (.literal 0) (.literal 0) (.literal 0) (.literal 0)

def decoder : Decision :=
  .less .length .limit reject
    (.less .cursor .limit
      (.equal (.byte 0) (.literal 0)
        (.less .remaining (.literal 3) reject
          (.less (.u16 1) (.literal ReplayWire.maxPremises)
            (.ret (.literal 3) (.literal 0) (.u16 1) (.literal 0)) reject))
        (.equal (.byte 0) (.literal 1)
          (.ret (.literal 1) (.literal 1) (.literal 0) (.literal 0))
          (.equal (.byte 0) (.literal 2)
            (.less .remaining (.literal 37) reject
              (.less (.u16 1) .index
                (.less (.u16 3) .index
                  (.ret (.literal 37) (.literal 2) (.u16 1) (.u16 3)) reject)
                reject))
            reject)))
      reject)

theorem decoder_eval (input : Input) :
    decoder.eval input =
      if input.length < input.limit then ⟨0, 0, 0, 0⟩
      else if input.cursor < input.limit then
        let tag := (Operand.byte 0).eval input
        let left := (Operand.u16 1).eval input
        let right := (Operand.u16 3).eval input
        if tag = 0 then
          if input.limit - input.cursor < 3 then ⟨0, 0, 0, 0⟩
          else if left < maxPremises then ⟨3, 0, left, 0⟩ else ⟨0, 0, 0, 0⟩
        else if tag = 1 then ⟨1, 1, 0, 0⟩
        else if tag = 2 then
          if input.limit - input.cursor < 37 then ⟨0, 0, 0, 0⟩
          else if left < input.index then
            if right < input.index then ⟨37, 2, left, right⟩ else ⟨0, 0, 0, 0⟩
          else ⟨0, 0, 0, 0⟩
        else ⟨0, 0, 0, 0⟩
      else ⟨0, 0, 0, 0⟩ := rfl

theorem decoder_bounds (input : Input) (accepted : 0 < (decoder.eval input).width) :
    input.cursor + (decoder.eval input).width ≤ input.limit ∧ input.limit ≤ input.length ∧
      ((decoder.eval input).tag = 2 →
        (decoder.eval input).width = 37 ∧ (decoder.eval input).left < input.index ∧
          (decoder.eval input).right < input.index) := by
  simp only [decoder, reject, Decision.eval, Operand.eval] at *
  split at accepted
  next => contradiction
  next length =>
    split at accepted
    next cursor =>
      split at accepted
      next premise =>
        split at accepted
        next => contradiction
        next width =>
          split at accepted
          next index =>
            simp only [if_neg length, if_pos cursor, if_pos premise, if_neg width, if_pos index]
            omega
          next => contradiction
      next notPremise =>
        split at accepted
        next goal =>
          simp only [if_neg length, if_pos cursor, if_neg notPremise, if_pos goal]
          omega
        next notGoal =>
          split at accepted
          next combination =>
            split at accepted
            next => contradiction
            next width =>
              split at accepted
              next left =>
                split at accepted
                next right =>
                  simp only [if_neg length, if_pos cursor, if_neg notPremise, if_neg notGoal,
                    if_pos combination, if_neg width, if_pos left, if_pos right]
                  refine ⟨by omega, by omega, fun _ => ⟨trivial, left, right⟩⟩
                next => contradiction
              next => contradiction
          next => contradiction
    next => contradiction

def forBytes (bytes : List Byte) (index : Nat) : Input :=
  ⟨bytes.length, 0, bytes.length, index, fun atIndex => (bytes[atIndex]?.map Fin.val).getD 0⟩

def commandHeader : Command → Header
  | .premise source _ => ⟨3, 0, source, 0⟩
  | .goal => ⟨1, 1, 0, 0⟩
  | .weighted left right .. => ⟨37, 2, left, right⟩
  | .pivot .. => ⟨0, 0, 0, 0⟩

theorem forBytes_word (bytes : List Byte) (index offset : Nat) :
    (Operand.u16 offset).eval (forBytes bytes index) = readU16 (bytes.drop offset) := by
  simp [Operand.eval, forBytes, readU16, List.getElem?_drop]

theorem decodeWireStep_header {bytes remaining : List Byte} {index : Nat} {command : Command}
    (accepted : decodeWireStep index bytes = some (command, remaining)) :
    decoder.eval (forBytes bytes index) = commandHeader command := by
  cases bytes with
  | nil => contradiction
  | cons tag payload =>
    obtain ⟨fits, _, meaning⟩ := decodeWireStep_meaning accepted
    have readsLeft :
        (Operand.u16 1).eval (forBytes (tag :: payload) index) = littleEndian (payload.take 2) := by
      rw [forBytes_word]
      simpa using readU16_exact payload
    have readsRight :
        (Operand.u16 3).eval (forBytes (tag :: payload) index) =
          littleEndian ((payload.drop 2).take 2) := by
      rw [forBytes_word]
      simpa using readU16_exact (payload.drop 2)
    have tagValue : (Operand.byte 0).eval (forBytes (tag :: payload) index) = tag.val := rfl
    rw [decoder_eval, tagValue, readsLeft, readsRight]
    simp only [forBytes, List.length_cons, Nat.sub_zero, Nat.lt_irrefl, Nat.zero_lt_succ,
      if_false, if_true]
    cases command with
    | premise source canonical =>
      obtain ⟨tagZero, _, value, bound⟩ := meaning
      have zero : tag.val = 0 := congrArg Fin.val tagZero
      have width : 3 ≤ payload.length + 1 := by simpa [wireWidth] using fits
      simp [zero, Nat.not_lt_of_ge width, ← value, bound, commandHeader]
    | goal =>
      have one : tag.val = 1 := congrArg Fin.val meaning
      simp [one, commandHeader]
    | weighted left right leftWeight rightWeight =>
      obtain ⟨tagTwo, leftValue, rightValue, leftBound, rightBound, _, _⟩ := meaning
      have two : tag.val = 2 := congrArg Fin.val tagTwo
      have width : 37 ≤ payload.length + 1 := by simpa [wireWidth] using fits
      simp [two, ← leftValue, ← rightValue, Nat.not_lt_of_ge width, leftBound, rightBound,
        commandHeader]
    | pivot => exact False.elim meaning

def forBuffer (bytes : List Byte) (cursor limit index : Nat) : Input :=
  ⟨bytes.length, cursor, limit, index, fun atIndex => (bytes[atIndex]?.map Fin.val).getD 0⟩

theorem decoder_rebase (bytes : List Byte) (cursor limit index : Nat)
    (startBound : cursor ≤ limit) (endBound : limit ≤ bytes.length) :
    decoder.eval (forBuffer bytes cursor limit index) =
      decoder.eval (forBytes ((bytes.drop cursor).take (limit - cursor)) index) := by
  let window := (bytes.drop cursor).take (limit - cursor)
  change decoder.eval (forBuffer bytes cursor limit index) = decoder.eval (forBytes window index)
  have windowLength : window.length = limit - cursor := by
    simp only [window, List.length_take, List.length_drop]
    apply Nat.min_eq_left
    omega
  have byteEq (offset : Nat) (within : offset < limit - cursor) :
      (Operand.byte offset).eval (forBuffer bytes cursor limit index) =
        (Operand.byte offset).eval (forBytes window index) := by
    simp only [Operand.eval, forBuffer, forBytes, Nat.zero_add, window]
    rw [List.getElem?_take_of_lt within, List.getElem?_drop]
  have wordEq (offset : Nat) (within : offset + 1 < limit - cursor) :
      (Operand.u16 offset).eval (forBuffer bytes cursor limit index) =
        (Operand.u16 offset).eval (forBytes window index) := by
    have low := byteEq offset (by omega)
    have high := byteEq (offset + 1) within
    simp only [Operand.eval, Nat.add_assoc] at low high ⊢
    rw [low, high]
  rw [decoder_eval, decoder_eval]
  have ordered : ¬ bytes.length < limit := by omega
  by_cases empty : cursor = limit
  · have noBytes : window.length = 0 := by omega
    simp [forBuffer, forBytes, empty, ordered, noBytes]
  · have cursorBound : cursor < limit := by omega
    have someBytes : 0 < window.length := by omega
    -- Keep byte and word operands folded until the field bounds permit
    -- replacing them with the corresponding reads of the window.
    rw [if_neg (show ¬ (forBuffer bytes cursor limit index).length <
      (forBuffer bytes cursor limit index).limit from ordered),
      if_pos (show (forBuffer bytes cursor limit index).cursor <
        (forBuffer bytes cursor limit index).limit from cursorBound),
      if_neg (show ¬ (forBytes window index).length < (forBytes window index).limit from Nat.lt_irrefl _),
      if_pos (show (forBytes window index).cursor < (forBytes window index).limit from someBytes)]
    simp only [byteEq 0 (by omega)]
    have width : (forBuffer bytes cursor limit index).limit - (forBuffer bytes cursor limit index).cursor =
        (forBytes window index).limit - (forBytes window index).cursor := by
      simp [forBuffer, forBytes, windowLength]
    rw [width]
    by_cases shortPremise : window.length < 3
    · by_cases shortCombination : window.length < 37
      · simp only [forBytes, Nat.sub_zero, shortPremise, shortCombination, if_true]
      · simp only [forBytes, Nat.sub_zero, shortPremise, if_true, if_neg shortCombination]
        have impossible : False := by omega
        exact impossible.elim
    · have left := wordEq 1 (by omega)
      rw [left]
      by_cases shortCombination : window.length < 37
      · simp only [forBuffer, forBytes, Nat.sub_zero, shortCombination, if_true]
      · rw [wordEq 3 (by omega)] <;> rfl

theorem decodeWireStep_window_header {bytes remaining : List Byte} {cursor limit index : Nat}
    {command : Command} (startBound : cursor ≤ limit) (endBound : limit ≤ bytes.length)
    (accepted : decodeWireStep index ((bytes.drop cursor).take (limit - cursor)) =
      some (command, remaining)) :
    decoder.eval (forBuffer bytes cursor limit index) = commandHeader command := by
  rw [decoder_rebase bytes cursor limit index startBound endBound]
  exact decodeWireStep_header accepted

def Operand.render : Operand → String
  | .literal n => "constant " ++ toString n
  | .length => "length"
  | .cursor => "cursor"
  | .limit => "limit"
  | .index => "index"
  | .remaining => "remaining"
  | .byte offset => "byte " ++ toString offset
  | .u16 offset => "u16 " ++ toString offset

def Decision.render : Decision → String
  | .ret width tag left right =>
      String.intercalate " " ["return", width.render, tag.render, left.render, right.render]
  | .less left right yes no =>
      String.intercalate " " ["less", left.render, right.render, yes.render, no.render]
  | .equal left right yes no =>
      String.intercalate " " ["equal", left.render, right.render, yes.render, no.render]

end Truss.CacheStep

def main : IO Unit := IO.println Truss.CacheStep.decoder.render

/--
info: 'Truss.CacheStep.decodeWireStep_window_header' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Truss.CacheStep.decodeWireStep_window_header
