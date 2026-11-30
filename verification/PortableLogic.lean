import CompositionalLogic

namespace Truss.Compositional.Portable

/-- Wire integer parameters represent natural values. Witness bounds use
    integer comparisons. Comparisons of sequence cells use unsigned order. -/
def NaturalParameters (env : Env scope) : Prop :=
  ∀ parameter : Var scope .integer, (0 : Int) ≤ parameter.get env

/-- The approved entry table supplies the available views of each parameter.
    Source projection supplies the magnitude for the natural view of an
    unsigned value. Only UInt8 and UInt64 also have the exact element views
    used by reads. -/
inductive EntryParameter (scope : List ProofType) where
  /-- The natural-only view of Natural, UInt16, or UInt32. -/
  | natural (magnitude : Var scope .integer)
  | byte (magnitude : Var scope .integer) (value : Var scope (.word 8))
  | word (magnitude : Var scope .integer) (value : Var scope (.word 64))
  | sequence

abbrev ParameterTerm (scope : List ProofType) := Σ type : ProofType, Term scope type

def EntryParameter.decode : EntryParameter scope → Nat → Option (ParameterTerm scope)
  | .natural magnitude, 1 | .byte magnitude _, 1 | .word magnitude _, 1 =>
      some ⟨.integer, .var magnitude⟩
  | .byte _ value, 6 => some ⟨.word 8, .var value⟩
  | .word _ value, 6 => some ⟨.word 64, .var value⟩
  | _, _ => none

/-- The parameter cases of the term decoder, over an independently supplied
    entry table. The tag is part of the judgment, while TRLGC supplies replay
    steps for that judgment. Other term rows and the byte parser are outside
    this projection. -/
def decodeParameter (parameters : List (EntryParameter scope))
    (tag slot reserved₁ reserved₂ : Nat) : Option (ParameterTerm scope) :=
  if reserved₁ != 0 || reserved₂ != 0 then none
  else parameters[slot]?.bind fun parameter => parameter.decode tag

theorem element_parameter_leaf {parameters : List (EntryParameter scope)}
    {term : ParameterTerm scope} (accepted : decodeParameter parameters 6 slot b c = some term) :
    (∃ byte : Var scope (.word 8), term = ⟨.word 8, .var byte⟩) ∨
      (∃ word : Var scope (.word 64), term = ⟨.word 64, .var word⟩) := by
  cases selected : parameters[slot]? with
  | none => simp [decodeParameter, selected] at accepted
  | some parameter =>
    by_cases reserved : (b != 0 || c != 0) = true
    · simp [decodeParameter, reserved] at accepted
    · cases parameter <;> simp [decodeParameter, reserved, selected, EntryParameter.decode] at accepted
      · subst term; exact Or.inl ⟨_, rfl⟩
      · subst term; exact Or.inr ⟨_, rfl⟩

/-- Term tag 6 reads an entry variable. A quantifier extends the environment
    without changing the value of this leaf. -/
theorem entry_variable_under_binder (parameter : Var scope type) (env : Env scope) (index : Int) :
    (Term.var (Var.there (σ := .integer) parameter)).eval (Env.push (τ := .integer) index env) =
      some (parameter.get env) := rfl

theorem substitute_keeps_entry_variable (parameter : Var scope type) (witness : Term scope .integer) :
    (Term.var (Var.there (σ := .integer) parameter)).substitute (Substitution.top witness) =
      .var parameter := rfl

theorem unsigned_order_of_reads {width : Nat} {env : Env scope}
    {first second : Term scope (.sequence (.word width))} {atFirst atSecond : Term scope .integer}
    {a b : Fin (2 ^ width)} (readFirst : (Term.read first atFirst).eval env = some a)
    (readSecond : (Term.read second atSecond).eval env = some b) :
    (Formula.lessWord (.read first atFirst) (.read second atSecond)).Holds env ↔ a.val < b.val := by
  simp [Formula.Holds, readFirst, readSecond]

example : (Formula.lessWord (scope := [])
      (.read (.singleton (.word (1 : Fin (2 ^ 8)))) (.integer 0))
      (.read (.singleton (.word (255 : Fin (2 ^ 8)))) (.integer 0))).Holds () :=
  (unsigned_order_of_reads (a := 1) (b := 255) rfl rfl).mpr (by decide)

example : ¬ (Formula.lessWord (scope := [])
      (.read (.singleton (.word (18446744073709551615 : Fin (2 ^ 64)))) (.integer 0))
      (.read (.singleton (.word (1 : Fin (2 ^ 64)))) (.integer 0))).Holds () :=
  fun ordered => (by decide : ¬ (18446744073709551615 : Nat) < 1)
    ((unsigned_order_of_reads (a := 18446744073709551615) (b := 1) rfl rfl).mp ordered)

example : ¬ (Formula.lessWord
      (.read (.empty : Term [] (.sequence (.word 8))) (.integer 0))
      (.read (.singleton (.word (1 : Fin (2 ^ 8)))) (.integer 0))).Holds () := by
  rintro ⟨_, _, invalid, _, _⟩
  contradiction

inductive NaturalWitness {scope : List ProofType} : Term scope .integer → Type where
  | parameter (slot : Var scope .integer) : NaturalWitness (.var slot)
  | literal (n : Nat) : NaturalWitness (.integer (Int.ofNat n))
  | length (sequence : Var scope (.sequence element)) : NaturalWitness (.length (.var sequence))

/-- A natural witness needs an integer term. An exact element parameter
    cannot occupy that premise, even when it has a natural entry view. -/
theorem element_parameter_not_witness {parameters : List (EntryParameter scope)}
    {term : ParameterTerm scope} (accepted : decodeParameter parameters 6 slot b c = some term) :
    term.1 ≠ .integer := by
  rcases element_parameter_leaf accepted with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

example (magnitude : Var scope .integer) (byte : Var scope (.word 8)) :
    decodeParameter [.byte magnitude byte] 1 0 0 0 = some ⟨.integer, .var magnitude⟩ ∧
      decodeParameter [.byte magnitude byte] 6 0 0 0 = some ⟨.word 8, .var byte⟩ :=
  ⟨rfl, rfl⟩

example (magnitude : Var scope .integer) (word : Var scope (.word 64)) :
    decodeParameter [.word magnitude word] 1 0 0 0 = some ⟨.integer, .var magnitude⟩ ∧
      decodeParameter [.word magnitude word] 6 0 0 0 = some ⟨.word 64, .var word⟩ :=
  ⟨rfl, rfl⟩

example (magnitude : Var scope .integer) (byte : Var scope (.word 8)) :
    decodeParameter [.natural magnitude, .sequence, .byte magnitude byte] 6 0 0 0 = none ∧
      decodeParameter [.natural magnitude, .sequence, .byte magnitude byte] 6 1 0 0 = none ∧
      decodeParameter [.natural magnitude, .sequence, .byte magnitude byte] 6 3 0 0 = none ∧
      decodeParameter [.byte magnitude byte] 6 0 1 0 = none ∧
      decodeParameter [.byte magnitude byte] 6 0 0 1 = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example : (Formula.lessWord (scope := [.word 8])
      (.read (.singleton (.word (1 : Fin (2 ^ 8)))) (.integer 0)) (.var .here)).Holds
      ((255 : Fin (2 ^ 8)), ()) := by
  exact ⟨_, _, rfl, rfl, by decide⟩

example : ¬ (Formula.lessWord (scope := [.word 64]) (.var .here)
      (.read (.singleton (.word (1 : Fin (2 ^ 64)))) (.integer 0))).Holds
      ((18446744073709551615 : Fin (2 ^ 64)), ()) := by
  rintro ⟨_, _, readParameter, readCell, ordered⟩
  cases readParameter
  cases readCell
  exact (by decide : ¬ (18446744073709551615 : Nat) < 1) ordered

theorem NaturalWitness.nonnegative {witness : Term scope .integer}
    (accepted : NaturalWitness witness) (parameters : NaturalParameters env)
    (value : witness.eval env = some integer) : (0 : Int) ≤ integer := by
  cases accepted with
  | parameter slot =>
    change some (slot.get env) = some integer at value
    exact Option.some.inj value ▸ parameters slot
  | literal natural =>
    change some (Int.ofNat natural) = some integer at value
    exact Option.some.inj value ▸ Int.natCast_nonneg natural
  | length sequence =>
    change some (Int.ofNat (sequence.get env).length) = some integer at value
    exact Option.some.inj value ▸ Int.natCast_nonneg _

inductive Order : ProofType → Type where
  | integer : Order .integer
  | word (width : Nat) : Order (.word width)

def Order.compare (order : Order type) (strict : Bool) (a b : Term scope type) : Formula scope :=
  match order with
  | .integer => if strict then .less a b else .lessEqual a b
  | .word _ => if strict then .lessWord a b else .lessEqualWord a b

def Order.magnitude (order : Order type) (value : type.Value) : Int :=
  match order with
  | .integer => value
  | .word _ => Int.ofNat value.val

def ordered (strict : Bool) (left right : Int) : Prop :=
  if strict then left < right else left ≤ right

theorem ordered_trans {first second : Bool} {a b c : Int}
    (ab : ordered first a b) (bc : ordered second b c) : ordered (first || second) a c := by
  cases first <;> cases second <;> simp [ordered] at * <;> omega

theorem Order.holds {a b : Term scope type} (order : Order type) {strict : Bool} :
    (order.compare strict a b).Holds env ↔ ∃ x y, a.eval env = some x ∧ b.eval env = some y ∧
      ordered strict (order.magnitude x) (order.magnitude y) := by
  cases order with
  | integer => cases strict <;> rfl
  | word width => cases strict <;>
    simp [Order.compare, Order.magnitude, Formula.Holds, ordered, Int.ofNat_lt, Int.ofNat_le]

/-- A decoded row refers to premises of the independently approved judgment
    or to earlier replay results. The premises, witnesses, and conclusion
    have already passed typing and scope checks when constructing a row. -/
inductive Step (approved earlier : List (Formula scope)) : Formula scope → Type where
  | assume : claim ∈ approved → Step approved earlier claim
  | left : Formula.and left right ∈ earlier → Step approved earlier left
  | right : Formula.and left right ∈ earlier → Step approved earlier right
  | conjoin : left ∈ earlier → right ∈ earlier → Step approved earlier (.and left right)
  | specialize : Formula.all upper body ∈ earlier →
      NaturalWitness witness →
      Formula.less witness upper ∈ earlier →
      Step approved earlier (instantiate body witness)
  | witness : NaturalWitness term →
      Formula.and (.less term upper) (instantiate body term) ∈ earlier →
      Step approved earlier (.any upper body)
  | reverseEquality : Formula.equals a b ∈ earlier → Step approved earlier (.equals b a)
  | equalityChain : Formula.equals a b ∈ earlier → Formula.equals b c ∈ earlier →
      Step approved earlier (.equals a c)
  | orderChain (order : Order type) : order.compare first a b ∈ earlier →
      order.compare second b c ∈ earlier → Step approved earlier (order.compare (first || second) a c)
  | equalThenOrder (order : Order type) : Formula.equals a b ∈ earlier →
      order.compare strict b c ∈ earlier → Step approved earlier (order.compare strict a c)
  | orderThenEqual (order : Order type) : order.compare strict a b ∈ earlier →
      Formula.equals b c ∈ earlier → Step approved earlier (order.compare strict a c)

theorem Step.sound {approved earlier : List (Formula scope)} {result : Formula scope}
    (step : Step approved earlier result) (natural : NaturalParameters env)
    (assumptions : HypothesesHold env approved) (known : HypothesesHold env earlier) :
    result.Holds env := by
  cases step with
  | assume member => exact assumptions _ member
  | left member => exact (known _ member).1
  | right member => exact (known _ member).2
  | conjoin left right => exact ⟨known _ left, known _ right⟩
  | specialize universal witness bound =>
    obtain ⟨maximum, extent, each⟩ := known _ universal
    obtain ⟨atIndex, upper, evaluates, upperEval, fits⟩ := known _ bound
    have same := Option.some.inj (upperEval.symm.trans extent)
    have result := each atIndex (witness.nonnegative natural evaluates) (same ▸ fits)
    exact (holds_instantiate _ evaluates).mpr result
  | witness accepted member =>
    obtain ⟨bound, body⟩ := known _ member
    obtain ⟨index, upper, evaluates, upperEval, fits⟩ := bound
    exact ⟨upper, upperEval, index, accepted.nonnegative natural evaluates, fits,
      (holds_instantiate _ evaluates).mp body⟩
  | reverseEquality member =>
    obtain ⟨value, a, b⟩ := known _ member
    exact ⟨value, b, a⟩
  | equalityChain first second =>
    obtain ⟨x, a, b⟩ := known _ first
    obtain ⟨y, middle, c⟩ := known _ second
    exact ⟨x, a, (Option.some.inj (middle.symm.trans b)) ▸ c⟩
  | orderChain order first second =>
    obtain ⟨x, y, a, b, xy⟩ := order.holds.mp (known _ first)
    obtain ⟨z, w, middle, c, zw⟩ := order.holds.mp (known _ second)
    have same := Option.some.inj (middle.symm.trans b)
    exact order.holds.mpr ⟨x, w, a, c, ordered_trans xy (same ▸ zw)⟩
  | equalThenOrder order first second =>
    obtain ⟨x, a, b⟩ := known _ first
    obtain ⟨y, z, middle, c, yz⟩ := order.holds.mp (known _ second)
    exact order.holds.mpr ⟨x, z, a, c, (Option.some.inj (middle.symm.trans b)) ▸ yz⟩
  | orderThenEqual order first second =>
    obtain ⟨x, y, a, b, xy⟩ := order.holds.mp (known _ first)
    obtain ⟨z, middle, c⟩ := known _ second
    exact order.holds.mpr ⟨x, y, a, (Option.some.inj (middle.symm.trans b)) ▸ c, xy⟩

inductive Replay (approved : List (Formula scope)) : List (Formula scope) → Type where
  | empty : Replay approved []
  | push : Replay approved earlier → Step approved earlier result → Replay approved (result :: earlier)

theorem Replay.sound {approved earlier : List (Formula scope)}
    (replay : Replay approved earlier) (natural : NaturalParameters env)
    (assumptions : HypothesesHold env approved) : HypothesesHold env earlier := by
  induction replay with
  | empty => simp [HypothesesHold]
  | push _ step known => exact known.extend (step.sound natural assumptions known)

/-- The final replayed claim must be the approved conclusion. The theorem
    reasons from well-typed decoded rows. Relating an actual decoder and source
    projection to these rows remains an implementation correspondence task. -/
theorem approved_result {approved earlier : List (Formula scope)} {goal : Formula scope}
    (replay : Replay approved (goal :: earlier)) (natural : NaturalParameters env)
    (assumptions : HypothesesHold env approved) : goal.Holds env :=
  replay.sound natural assumptions goal List.mem_cons_self

end Truss.Compositional.Portable
