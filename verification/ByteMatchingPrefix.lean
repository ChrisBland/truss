import Std.Tactic

namespace Truss.ByteMatchingPrefix

def matchingPrefix {α : Type} [DecidableEq α] : List α → List α → Nat
  | source :: tail, byte :: rest =>
    if source = byte then matchingPrefix tail rest + 1 else 0
  | _, _ => 0

theorem matching_prefix_full {α : Type} [DecidableEq α] (input pattern : List α) :
    matchingPrefix input pattern = pattern.length ↔ input.take pattern.length = pattern := by
  induction pattern generalizing input with
  | nil => cases input <;> simp [matchingPrefix]
  | cons byte pattern prior =>
    cases input with
    | nil => simp [matchingPrefix]
    | cons source tail =>
      by_cases same : source = byte
      · simp [matchingPrefix, same, prior]
      · simp [matchingPrefix, same]

def startsWith {α : Type} [DecidableEq α] (input : List α) (offset : Nat) (pattern : List α) : Bool :=
  if offset > input.length || pattern.length > input.length - offset then false
  else matchingPrefix (input.drop offset) pattern == pattern.length

theorem startsWith_exact {α : Type} [DecidableEq α] (input : List α) (offset : Nat) (pattern : List α) :
    startsWith input offset pattern = true ↔
      offset ≤ input.length ∧ (input.drop offset).take pattern.length = pattern := by
  constructor
  · intro actual
    unfold startsWith at actual
    split at actual
    · contradiction
    · rename_i within
      have starts : offset ≤ input.length := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at within
        omega
      exact ⟨starts, (matching_prefix_full _ _).mp (by simpa using actual)⟩
  · rintro ⟨starts, seen⟩
    have count := congrArg List.length seen
    simp only [List.length_take, List.length_drop] at count
    have room : pattern.length ≤ input.length - offset := by omega
    simp [startsWith, Nat.not_lt.mpr starts, Nat.not_lt.mpr room, (matching_prefix_full _ _).mpr seen]

theorem startsWith_zero {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α] (input pattern : List α) :
    startsWith input 0 pattern = (input.take pattern.length == pattern) := by
  apply Bool.eq_iff_iff.mpr
  simpa using startsWith_exact input 0 pattern

end Truss.ByteMatchingPrefix
