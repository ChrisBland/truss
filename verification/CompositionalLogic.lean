import Std.Tactic

namespace Truss.Compositional

/-- An immutable initialized sequence observation. Its contents are independent
    of allocation identity, ownership and frame permissions. -/
structure Snapshot (Element : Type) where
  length : Nat
  cell : Fin length → Element

def Snapshot.read (s : Snapshot Element) (i : Int) : Option Element :=
  if fits : 0 ≤ i ∧ i < (s.length : Int) then
    some (s.cell ⟨i.toNat, by omega⟩)
  else none

def Snapshot.update (s : Snapshot Element) (i : Int) (value : Element) :
    Option (Snapshot Element) :=
  if 0 ≤ i ∧ i < (s.length : Int) then
    some ⟨s.length, fun j => if j.val = i.toNat then value else s.cell j⟩
  else none

theorem Snapshot.read_defined (s : Snapshot Element) (i : Int) :
    (∃ value, s.read i = some value) ↔ 0 ≤ i ∧ i < (s.length : Int) := by
  by_cases fits : 0 ≤ i ∧ i < (s.length : Int) <;> simp [Snapshot.read, fits]

theorem Snapshot.update_length (s next : Snapshot Element) (i : Int) (value : Element)
    (updated : s.update i value = some next) : next.length = s.length := by
  unfold Snapshot.update at updated
  split at updated
  · cases updated
    rfl
  · contradiction

theorem Snapshot.read_update_same (s next : Snapshot Element) (i : Int) (value : Element)
    (updated : s.update i value = some next) : next.read i = some value := by
  unfold Snapshot.update at updated
  split at updated
  · rename_i fits
    cases updated
    simp [Snapshot.read, fits]
  · contradiction

theorem Snapshot.read_update_other (s next : Snapshot Element) (i j : Int) (value : Element)
    (updated : s.update i value = some next) (different : j ≠ i) :
    next.read j = s.read j := by
  unfold Snapshot.update at updated
  split at updated
  · rename_i fits
    cases updated
    by_cases valid : 0 ≤ j ∧ j < (s.length : Int)
    · have other : j.toNat ≠ i.toNat := by omega
      simp [Snapshot.read, valid, other]
    · simp [Snapshot.read, valid]
  · contradiction

def Snapshot.empty : Snapshot Element :=
  ⟨0, fun i => Fin.elim0 i⟩

def Snapshot.singleton (value : Element) : Snapshot Element :=
  ⟨1, fun _ => value⟩

def Snapshot.slice (s : Snapshot Element) (first stop : Int) : Option (Snapshot Element) :=
  if fits : 0 ≤ first ∧ first ≤ stop ∧ stop ≤ (s.length : Int) then
    some ⟨(stop - first).toNat, fun i =>
      s.cell ⟨first.toNat + i.val, by have index := i.isLt; omega⟩⟩
  else none

def Snapshot.concat (first after : Snapshot Element) : Snapshot Element :=
  ⟨first.length + after.length, fun i =>
    if before : i.val < first.length then first.cell ⟨i.val, before⟩
    else after.cell ⟨i.val - first.length, by have index := i.isLt; omega⟩⟩

theorem Snapshot.read_slice (s view : Snapshot Element) (first stop i : Int)
    (window : s.slice first stop = some view)
    (fits : 0 ≤ i ∧ i < stop - first) :
    view.read i = s.read (first + i) := by
  unfold Snapshot.slice at window
  split at window
  · rename_i contents
    cases window
    have inView : 0 ≤ i ∧ i < ((stop - first).toNat : Int) := by omega
    have inBacking : 0 ≤ first + i ∧ first + i < (s.length : Int) := by omega
    have offset : first.toNat + i.toNat = (first + i).toNat := by omega
    simp only [Snapshot.read, dif_pos inView, dif_pos inBacking]
    congr
  · contradiction

theorem Snapshot.read_concat_left (first after : Snapshot Element) (i : Int)
    (fits : 0 ≤ i ∧ i < (first.length : Int)) :
    (first.concat after).read i = first.read i := by
  have total : 0 ≤ i ∧ i < ((first.length + after.length : Nat) : Int) := by omega
  have before : i.toNat < first.length := by omega
  simp only [Snapshot.concat, Snapshot.read, dif_pos fits, dif_pos total, dif_pos before]

theorem Snapshot.read_concat_right (first after : Snapshot Element) (i : Int)
    (fits : (first.length : Int) ≤ i ∧ i < ((first.length + after.length : Nat) : Int)) :
    (first.concat after).read i = after.read (i - (first.length : Int)) := by
  have total : 0 ≤ i ∧ i < ((first.length + after.length : Nat) : Int) := by omega
  have within : 0 ≤ i - (first.length : Int) ∧
      i - (first.length : Int) < (after.length : Int) := by omega
  have past : ¬ i.toNat < first.length := by omega
  have offset : i.toNat - first.length = (i - (first.length : Int)).toNat := by omega
  simp only [Snapshot.concat, Snapshot.read, dif_pos total, dif_pos within, dif_neg past]
  congr

theorem Snapshot.extensional (first other : Snapshot Element)
    (lengths : first.length = other.length)
    (cells : ∀ i : Int, 0 ≤ i → i < (first.length : Int) → first.read i = other.read i) :
    first = other := by
  cases first with
  | mk length a =>
    cases other with
    | mk otherLength b =>
      change length = otherLength at lengths
      subst otherLength
      congr
      funext k
      have zero : 0 ≤ (k.val : Int) := by omega
      have below : (k.val : Int) < (length : Int) := by exact_mod_cast k.isLt
      simpa [Snapshot.read, k.isLt] using cells (k.val : Int) zero below

inductive ProofType where
  | integer
  | word (width : Nat)
  | sequence (element : ProofType)
  deriving DecidableEq

def ProofType.Value : ProofType → Type
  | .integer => Int
  | .word width => Fin (2 ^ width)
  | .sequence element => Snapshot element.Value

def Env : List ProofType → Type
  | [] => Unit
  | type :: scope => type.Value × Env scope

def Env.push {τ : ProofType} {scope : List ProofType} (value : τ.Value) (env : Env scope) :
    Env (τ :: scope) := (value, env)

/-- Intrinsically typed de Bruijn variables. The head is the newest binder. -/
inductive Var : List ProofType → ProofType → Type where
  | here : Var (τ :: scope) τ
  | there : Var scope τ → Var (σ :: scope) τ

def Var.get : Var scope τ → Env scope → τ.Value
  | .here, (value, _) => value
  | .there var, (_, env) => var.get env

inductive Term (scope : List ProofType) : ProofType → Type where
  | var : Var scope τ → Term scope τ
  | integer : Int → Term scope .integer
  | word : Fin (2 ^ width) → Term scope (.word width)
  | add : Term scope .integer → Term scope .integer → Term scope .integer
  | sub : Term scope .integer → Term scope .integer → Term scope .integer
  | empty : Term scope (.sequence τ)
  | singleton : Term scope τ → Term scope (.sequence τ)
  | length : Term scope (.sequence τ) → Term scope .integer
  | read : Term scope (.sequence τ) → Term scope .integer → Term scope τ
  | slice : Term scope (.sequence τ) → Term scope .integer → Term scope .integer →
      Term scope (.sequence τ)
  | concat : Term scope (.sequence τ) → Term scope (.sequence τ) → Term scope (.sequence τ)
  | update : Term scope (.sequence τ) → Term scope .integer → Term scope τ →
      Term scope (.sequence τ)

def Term.eval (env : Env scope) : Term scope τ → Option τ.Value
  | .var v => some (v.get env)
  | .integer n => some n
  | .word w => some w
  | .add l r => do pure (Int.add (← l.eval env) (← r.eval env))
  | .sub l r => do pure (Int.sub (← l.eval env) (← r.eval env))
  | .empty => some Snapshot.empty
  | .singleton e => do pure (Snapshot.singleton (← e.eval env))
  | .length s => do pure (Int.ofNat (← s.eval env).length)
  | .read s i => do (← s.eval env).read (← i.eval env)
  | .slice s first stop => do (← s.eval env).slice (← first.eval env) (← stop.eval env)
  | .concat l r => do pure ((← l.eval env).concat (← r.eval env))
  | .update s i value => do (← s.eval env).update (← i.eval env) (← value.eval env)

abbrev Rename (source target : List ProofType) := ∀ {τ}, Var source τ → Var target τ

def Term.rename (mapping : Rename source target) : Term source τ → Term target τ
  | .var v => .var (mapping v)
  | .integer n => .integer n
  | .word w => .word w
  | .add l r => .add (l.rename mapping) (r.rename mapping)
  | .sub l r => .sub (l.rename mapping) (r.rename mapping)
  | .empty => .empty
  | .singleton e => .singleton (e.rename mapping)
  | .length s => .length (s.rename mapping)
  | .read s i => .read (s.rename mapping) (i.rename mapping)
  | .slice s first stop => .slice (s.rename mapping) (first.rename mapping) (stop.rename mapping)
  | .concat l r => .concat (l.rename mapping) (r.rename mapping)
  | .update s i value => .update (s.rename mapping) (i.rename mapping) (value.rename mapping)

theorem Term.eval_rename (term : Term source τ) (mapping : Rename source target)
    {old : Env source} {new : Env target}
    (agrees : ∀ {σ}, ∀ v : Var source σ, (mapping v).get new = v.get old) :
    (term.rename mapping).eval new = term.eval old := by
  induction term with
  | var v => simp [rename, eval, agrees v]
  | integer | word | empty => rfl
  | add _ _ lhs rhs | sub _ _ lhs rhs | concat _ _ lhs rhs => simp [rename, eval, lhs, rhs]
  | length _ ih | singleton _ ih => simp [rename, eval, ih]
  | read _ _ data index => simp [rename, eval, data, index]
  | slice _ _ _ data first stop => simp [rename, eval, data, first, stop]
  | update _ _ _ data index value => simp [rename, eval, data, index, value]

abbrev Substitution (source target : List ProofType) := ∀ {τ}, Var source τ → Term target τ

def Substitution.lift (substitutes : Substitution source target) :
    Substitution (τ :: source) (τ :: target)
  | _, .here => .var .here
  | _, .there var => (substitutes var).rename Var.there

def Substitution.top (replacement : Term scope τ) : Substitution (τ :: scope) scope
  | _, .here => replacement
  | _, .there var => .var var

def Term.substitute (substitutes : Substitution source target) : Term source τ → Term target τ
  | .var v => substitutes v
  | .integer n => .integer n
  | .word w => .word w
  | .add l r => .add (l.substitute substitutes) (r.substitute substitutes)
  | .sub l r => .sub (l.substitute substitutes) (r.substitute substitutes)
  | .empty => .empty
  | .singleton e => .singleton (e.substitute substitutes)
  | .length s => .length (s.substitute substitutes)
  | .read s i => .read (s.substitute substitutes) (i.substitute substitutes)
  | .slice s first stop =>
    .slice (s.substitute substitutes) (first.substitute substitutes) (stop.substitute substitutes)
  | .concat l r => .concat (l.substitute substitutes) (r.substitute substitutes)
  | .update s i value =>
    .update (s.substitute substitutes) (i.substitute substitutes) (value.substitute substitutes)

def Realizes (substitutes : Substitution source target) (old : Env source) (new : Env target) : Prop :=
  ∀ {σ}, ∀ var : Var source σ, (substitutes var).eval new = some (var.get old)

theorem Realizes.lift {substitutes : Substitution source target} {old : Env source} {new : Env target}
    (realizes : Realizes substitutes old new) (value : τ.Value) :
    Realizes (Substitution.lift (τ := τ) substitutes) (value, old) (value, new) := by
  intro _ var
  cases var with
  | here => rfl
  | there var =>
    change Term.eval (Env.push (τ := τ) value new)
      ((substitutes var).rename Var.there) = some (var.get old)
    rw [Term.eval_rename (substitutes var) Var.there (old := new) (by intro _ _; rfl)]
    exact realizes var

theorem Realizes.top {env : Env scope} {replacement : Term scope τ} {value : τ.Value}
    (evaluates : replacement.eval env = some value) :
    Realizes (Substitution.top replacement) (value, env) env := by
  intro _ var
  cases var with
  | here => exact evaluates
  | there _ => rfl

theorem Term.eval_substitute (term : Term source τ) (substitutes : Substitution source target)
    {old : Env source} {new : Env target} (realizes : Realizes substitutes old new) :
    (term.substitute substitutes).eval new = term.eval old := by
  induction term with
  | var v => exact realizes v
  | integer | word | empty => rfl
  | add _ _ lhs rhs | sub _ _ lhs rhs | concat _ _ lhs rhs => simp [substitute, eval, lhs, rhs]
  | length _ ih | singleton _ ih => simp [substitute, eval, ih]
  | read _ _ data index => simp [substitute, eval, data, index]
  | slice _ _ _ data first stop => simp [substitute, eval, data, first, stop]
  | update _ _ _ data index value => simp [substitute, eval, data, index, value]

inductive Formula : List ProofType → Type where
  | truth : Formula scope
  | falsity : Formula scope
  | defined (term : Term scope τ) : Formula scope
  | equals (left right : Term scope τ) : Formula scope
  | different (left right : Term scope τ) : Formula scope
  | less (left right : Term scope .integer) : Formula scope
  | lessWord (left right : Term scope (.word width)) : Formula scope
  | lessEqualWord (left right : Term scope (.word width)) : Formula scope
  | lessEqual (left right : Term scope .integer) : Formula scope
  | and (left right : Formula scope) : Formula scope
  | or (left right : Formula scope) : Formula scope
  | implies (premise conclusion : Formula scope) : Formula scope
  | all (upper : Term scope .integer) (body : Formula (.integer :: scope)) : Formula scope
  | any (upper : Term scope .integer) (body : Formula (.integer :: scope)) : Formula scope

def Formula.Holds : (formula : Formula scope) → Env scope → Prop
  | .truth, _ => True
  | .falsity, _ => False
  | .defined term, env => ∃ value, term.eval env = some value
  | .equals l r, env => ∃ value, l.eval env = some value ∧ r.eval env = some value
  | .different l r, env => ∃ a b, l.eval env = some a ∧ r.eval env = some b ∧ a ≠ b
  | .less l r, env => ∃ a b : Int, l.eval env = some a ∧ r.eval env = some b ∧ a < b
  | .lessWord l r, env => ∃ a b, l.eval env = some a ∧ r.eval env = some b ∧ a.val < b.val
  | .lessEqualWord l r, env => ∃ a b, l.eval env = some a ∧ r.eval env = some b ∧ a.val ≤ b.val
  | .lessEqual l r, env => ∃ a b : Int, l.eval env = some a ∧ r.eval env = some b ∧ a ≤ b
  | .and l r, env => l.Holds env ∧ r.Holds env
  | .or l r, env => l.Holds env ∨ r.Holds env
  | .implies premise conclusion, env => premise.Holds env → conclusion.Holds env
  | .all upper body, env => ∃ n, upper.eval env = some n ∧
      ∀ i : Int, 0 ≤ i → i < n → body.Holds (i, env)
  | .any upper body, env => ∃ n, upper.eval env = some n ∧
      ∃ i : Int, 0 ≤ i ∧ i < n ∧ body.Holds (i, env)

/-- Definedness is a separate obligation. An invalid read never establishes
    inequality by making an equality test false. Conjunction, disjunction
    and implication check the right operand under the corresponding guard. -/
def Formula.Ready : (formula : Formula scope) → Env scope → Prop
  | .truth, _ | .falsity, _ | .defined _, _ => True
  | .equals l r, env | .different l r, env =>
    (Formula.defined l).Holds env ∧ (Formula.defined r).Holds env
  | .less l r, env | .lessEqual l r, env | .lessWord l r, env | .lessEqualWord l r, env =>
    (Formula.defined l).Holds env ∧ (Formula.defined r).Holds env
  | .and premise conclusion, env | .implies premise conclusion, env =>
    premise.Ready env ∧ (premise.Holds env → conclusion.Ready env)
  | .or premise conclusion, env =>
    premise.Ready env ∧ (¬ premise.Holds env → conclusion.Ready env)
  | .all upper body, env | .any upper body, env => ∃ n, upper.eval env = some n ∧
      ∀ i : Int, 0 ≤ i → i < n → body.Ready (i, env)

def Formula.definedness : Formula scope → Formula scope
  | .truth | .falsity | .defined _ => .truth
  | .equals l r | .different l r => .and (.defined l) (.defined r)
  | .less l r | .lessEqual l r | .lessWord l r | .lessEqualWord l r => .and (.defined l) (.defined r)
  | .and premise conclusion | .implies premise conclusion =>
    .and premise.definedness (.implies premise conclusion.definedness)
  | .or premise conclusion =>
    .and premise.definedness (.implies (.implies premise .falsity) conclusion.definedness)
  | .all upper body | .any upper body => .all upper body.definedness

theorem Formula.holds_definedness (formula : Formula scope) (env : Env scope) :
    formula.definedness.Holds env ↔ formula.Ready env := by
  induction formula with
  | truth | falsity | defined | equals | different | less | lessEqual | lessWord | lessEqualWord => rfl
  | and _ _ lhs rhs | or _ _ lhs rhs | implies _ _ lhs rhs =>
    simp [definedness, Holds, Ready, lhs env, rhs env]
  | all _ _ ih | any _ _ ih =>
    simp [definedness, Holds, Ready, fun i : Int => ih (i, env)]

def Formula.substitute (substitutes : Substitution source target) : Formula source → Formula target
  | .truth => .truth
  | .falsity => .falsity
  | .defined term => .defined (term.substitute substitutes)
  | .equals l r => .equals (l.substitute substitutes) (r.substitute substitutes)
  | .different l r => .different (l.substitute substitutes) (r.substitute substitutes)
  | .less l r => .less (l.substitute substitutes) (r.substitute substitutes)
  | .lessWord l r => .lessWord (l.substitute substitutes) (r.substitute substitutes)
  | .lessEqualWord l r => .lessEqualWord (l.substitute substitutes) (r.substitute substitutes)
  | .lessEqual l r => .lessEqual (l.substitute substitutes) (r.substitute substitutes)
  | .and l r => .and (l.substitute substitutes) (r.substitute substitutes)
  | .or l r => .or (l.substitute substitutes) (r.substitute substitutes)
  | .implies l r => .implies (l.substitute substitutes) (r.substitute substitutes)
  | .all upper body => .all (upper.substitute substitutes) (body.substitute substitutes.lift)
  | .any upper body => .any (upper.substitute substitutes) (body.substitute substitutes.lift)

def weaken (formula : Formula scope) : Formula (τ :: scope) :=
  formula.substitute (fun v => .var (.there v))

def instantiate (formula : Formula (τ :: scope)) (value : Term scope τ) : Formula scope :=
  formula.substitute (Substitution.top value)

theorem Formula.holds_substitute (formula : Formula source) (substitutes : Substitution source target)
    {old : Env source} {new : Env target} (realizes : Realizes substitutes old new) :
    (formula.substitute substitutes).Holds new ↔ formula.Holds old := by
  induction formula generalizing target with
  | truth | falsity => rfl
  | defined term => simp [substitute, Holds, term.eval_substitute substitutes realizes]
  | equals l r | different l r | less l r | lessEqual l r | lessWord l r | lessEqualWord l r =>
    simp [substitute, Holds, l.eval_substitute substitutes realizes, r.eval_substitute substitutes realizes]
  | and _ _ lhs rhs | or _ _ lhs rhs | implies _ _ lhs rhs =>
    simp [substitute, Holds, lhs substitutes realizes, rhs substitutes realizes]
  | all upper _ ih | any upper _ ih =>
    simp [substitute, Holds, upper.eval_substitute substitutes realizes,
      fun i : Int => ih substitutes.lift (realizes.lift (τ := .integer) i)]

theorem Formula.ready_substitute (formula : Formula source) (substitutes : Substitution source target)
    {old : Env source} {new : Env target} (realizes : Realizes substitutes old new) :
    (formula.substitute substitutes).Ready new ↔ formula.Ready old := by
  induction formula generalizing target with
  | truth | falsity | defined => rfl
  | equals l r | different l r | less l r | lessEqual l r | lessWord l r | lessEqualWord l r =>
    simp [substitute, Ready, Holds, l.eval_substitute substitutes realizes, r.eval_substitute substitutes realizes]
  | and premise _ lhs rhs | or premise _ lhs rhs | implies premise _ lhs rhs =>
    simp [substitute, Ready, lhs substitutes realizes, premise.holds_substitute substitutes realizes,
      rhs substitutes realizes]
  | all upper _ ih | any upper _ ih =>
    simp [substitute, Ready, upper.eval_substitute substitutes realizes,
      fun i : Int => ih substitutes.lift (realizes.lift (τ := .integer) i)]

theorem holds_weaken (formula : Formula scope) (env : Env scope) (value : τ.Value) :
    (weaken (τ := τ) formula).Holds (value, env) ↔ formula.Holds env :=
  formula.holds_substitute _ (by intro _ _; rfl)

theorem holds_instantiate (formula : Formula (τ :: scope)) {env : Env scope}
    {term : Term scope τ} {value : τ.Value} (evaluates : term.eval env = some value) :
    (instantiate formula term).Holds env ↔ formula.Holds (value, env) :=
  formula.holds_substitute _ (Realizes.top evaluates)

def InRange (index upper : Term scope .integer) : Formula scope :=
  .and (.lessEqual (.integer 0) index) (.less index upper)

theorem holds_in_range {index upper : Term scope .integer} {env : Env scope} :
    (InRange index upper).Holds env ↔
      ∃ i n : Int, index.eval env = some i ∧ upper.eval env = some n ∧ 0 ≤ i ∧ i < n := by
  constructor
  · rintro ⟨⟨z, j, hz, hj, lowerBound⟩, i, n, indexValue, upperValue, upperBound⟩
    have equalIndex : j = i := Option.some.inj (hj.symm.trans indexValue)
    have equalZero : 0 = z := Option.some.inj hz
    exact ⟨i, n, indexValue, upperValue, by omega, upperBound⟩
  · rintro ⟨i, n, indexValue, upperValue, nonnegative, upperBound⟩
    exact ⟨⟨0, i, rfl, indexValue, nonnegative⟩, i, n, indexValue, upperValue, upperBound⟩

/-- The rules after structural replay. A wire implementation must check each
    constructor premise and use the source-generated roots and hypotheses. -/
inductive Derivation : {scope : List ProofType} → List (Formula scope) → Formula scope → Type where
  | hyp : claim ∈ hypotheses → Derivation hypotheses claim
  | truth : Derivation hypotheses .truth
  | falseElim : Derivation hypotheses .falsity → Derivation hypotheses conclusion
  | andIntro : Derivation hypotheses l → Derivation hypotheses r → Derivation hypotheses (.and l r)
  | andLeft : Derivation hypotheses (.and l r) → Derivation hypotheses l
  | andRight : Derivation hypotheses (.and l r) → Derivation hypotheses r
  | orLeft : Derivation hypotheses l → Derivation hypotheses (.or l r)
  | orRight : Derivation hypotheses r → Derivation hypotheses (.or l r)
  | orElim : Derivation hypotheses (.or l r) → Derivation (l :: hypotheses) conclusion →
      Derivation (r :: hypotheses) conclusion → Derivation hypotheses conclusion
  | impliesIntro : Derivation (premise :: hypotheses) conclusion →
      Derivation hypotheses (.implies premise conclusion)
  | impliesElim : Derivation hypotheses (.implies premise conclusion) →
      Derivation hypotheses premise → Derivation hypotheses conclusion
  | varDefined : Derivation hypotheses (.defined (.var v))
  | integerDefined : Derivation hypotheses (.defined (.integer number))
  | wordDefined : Derivation hypotheses (.defined (.word word))
  | lengthDefined : Derivation hypotheses (.defined s) →
      Derivation hypotheses (.defined (.length s))
  | readDefined : Derivation hypotheses (InRange i (.length s)) →
      Derivation hypotheses (.defined (.read s i))
  | equalsRefl : Derivation hypotheses (.defined term) → Derivation hypotheses (.equals term term)
  | equalsSymm : Derivation hypotheses (.equals l r) → Derivation hypotheses (.equals r l)
  | equalsTrans : Derivation hypotheses (.equals l m) → Derivation hypotheses (.equals m r) →
      Derivation hypotheses (.equals l r)
  | congruence {l r : Term scope τ} {template : Term (τ :: scope) resultType} :
      Derivation hypotheses (.equals l r) →
      Derivation hypotheses (.defined (template.substitute (Substitution.top l))) →
      Derivation hypotheses (.equals (template.substitute (Substitution.top l))
        (template.substitute (Substitution.top r)))
  | allIntro : Derivation hypotheses (.defined upper) →
      Derivation
        (InRange (.var .here) (upper.rename Var.there) :: hypotheses.map weaken) body →
      Derivation hypotheses (.all upper body)
  | allElim : Derivation hypotheses (.all upper body) →
      Derivation hypotheses (InRange witness upper) →
      Derivation hypotheses (instantiate body witness)
  | anyIntro : Derivation hypotheses (InRange witness upper) →
      Derivation hypotheses (instantiate body witness) →
      Derivation hypotheses (.any upper body)
  | anyElim : Derivation hypotheses (.any upper body) →
      Derivation (body :: InRange (.var .here) (upper.rename Var.there) :: hypotheses.map weaken)
        (weaken conclusion) → Derivation hypotheses conclusion

def HypothesesHold (env : Env scope) (hypotheses : List (Formula scope)) : Prop :=
  ∀ hypothesis ∈ hypotheses, hypothesis.Holds env

theorem HypothesesHold.extend {env : Env scope} {hypotheses : List (Formula scope)}
    (available : HypothesesHold env hypotheses) {claim : Formula scope} (holds : claim.Holds env) :
    HypothesesHold env (claim :: hypotheses) := by
  intro hypothesis member
  rcases List.mem_cons.mp member with rfl | earlier
  · exact holds
  · exact available hypothesis earlier

theorem HypothesesHold.lift {env : Env scope} {hypotheses : List (Formula scope)}
    (available : HypothesesHold env hypotheses) (value : τ.Value) :
    HypothesesHold (scope := τ :: scope) (value, env) (hypotheses.map weaken) := by
  intro hypothesis member
  obtain ⟨source, present, rfl⟩ := List.mem_map.mp member
  exact (holds_weaken source env value).mpr (available source present)

theorem Derivation.sound {hypotheses : List (Formula scope)} {conclusion : Formula scope}
    (derivation : Derivation hypotheses conclusion) {env : Env scope}
    (available : HypothesesHold env hypotheses) : conclusion.Holds env := by
  induction derivation with
  | hyp member => exact available _ member
  | truth => exact True.intro
  | falseElim _ denied => exact False.elim (denied available)
  | andIntro _ _ lhs rhs => exact ⟨lhs available, rhs available⟩
  | andLeft _ pair => exact (pair available).1
  | andRight _ pair => exact (pair available).2
  | orLeft _ lhs => exact Or.inl (lhs available)
  | orRight _ rhs => exact Or.inr (rhs available)
  | orElim _ _ _ either lhs rhs =>
    exact (either available).elim (fun l => lhs (available.extend l))
      (fun r => rhs (available.extend r))
  | impliesIntro _ body => exact fun given => body (available.extend given)
  | impliesElim _ _ implication premise => exact implication available (premise available)
  | varDefined => exact ⟨_, rfl⟩
  | integerDefined => exact ⟨_, rfl⟩
  | wordDefined => exact ⟨_, rfl⟩
  | lengthDefined _ known =>
    obtain ⟨value, eq⟩ := known available
    exact ⟨Int.ofNat value.length, by simp [Term.eval, eq]⟩
  | @readDefined scope ty hypotheses i s _ known =>
    obtain ⟨index, extent, indexEval, extentEval, lo, hi⟩ :=
      holds_in_range.mp (known available)
    cases snapshotEval : s.eval env with
    | none => simp [Term.eval, snapshotEval] at extentEval
    | some snapshot =>
      have eq : (snapshot.length : Int) = extent := by
        simpa [Term.eval, snapshotEval] using extentEval
      have within : index < (snapshot.length : Int) := eq.symm ▸ hi
      obtain ⟨value, selected⟩ := (snapshot.read_defined index).mpr ⟨lo, within⟩
      exact ⟨value, by simp [Term.eval, snapshotEval, indexEval, selected]⟩
  | equalsRefl _ defined =>
    obtain ⟨value, eq⟩ := defined available
    exact ⟨value, eq, eq⟩
  | equalsSymm _ equals =>
    obtain ⟨value, l, r⟩ := equals available
    exact ⟨value, r, l⟩
  | equalsTrans _ _ left right =>
    obtain ⟨l, h₁, h₂⟩ := left available
    obtain ⟨r, h₃, h₄⟩ := right available
    have same : l = r := Option.some.inj (h₂.symm.trans h₃)
    exact ⟨r, same ▸ h₁, h₄⟩
  | @congruence scope τ resultType hypotheses l r template _ _ input defined =>
    obtain ⟨value, lEq, rEq⟩ := input available
    obtain ⟨answer, lDefined⟩ := defined available
    refine ⟨answer, lDefined, ?_⟩
    rw [template.eval_substitute _ (Realizes.top rEq),
      ← template.eval_substitute _ (Realizes.top lEq)]
    exact lDefined
  | @allIntro scope hypotheses upper body _ _ bound proofBody =>
    obtain ⟨n, upperEval⟩ := bound available
    refine ⟨n, upperEval, ?_⟩
    intro i lower hi
    have shiftedEq : Term.eval (Env.push (τ := .integer) i env)
        (upper.rename Var.there) = some n := by
      rw [Term.eval_rename upper Var.there (old := env) (by intro _ _; rfl)]
      exact upperEval
    have inScope : (InRange (.var .here) (upper.rename Var.there)).Holds
        (Env.push (τ := .integer) i env) :=
      holds_in_range.mpr ⟨i, n, rfl, shiftedEq, lower, hi⟩
    exact proofBody ((available.lift (τ := .integer) i).extend inScope)
  | allElim _ _ forallH bound =>
    obtain ⟨n, upperEval, holds⟩ := forallH available
    obtain ⟨i, n', witnessEval, upperEval', lower, hi⟩ := holds_in_range.mp (bound available)
    have same := Option.some.inj (upperEval'.symm.trans upperEval)
    exact (holds_instantiate _ witnessEval).mpr (holds i lower (same ▸ hi))
  | anyIntro _ _ bound body =>
    obtain ⟨i, n, witnessEval, upperEval, lower, hi⟩ := holds_in_range.mp (bound available)
    exact ⟨n, upperEval, i, lower, hi, (holds_instantiate _ witnessEval).mp (body available)⟩
  | @anyElim scope hypotheses upper body conclusion _ _ existsH useWitness =>
    obtain ⟨n, upperEval, i, lower, hi, witness⟩ := existsH available
    have shiftedEq : Term.eval (Env.push (τ := .integer) i env)
        (upper.rename Var.there) = some n := by
      rw [Term.eval_rename upper Var.there (old := env) (by intro _ _; rfl)]
      exact upperEval
    have inScope : (InRange (.var .here) (upper.rename Var.there)).Holds
        (Env.push (τ := .integer) i env) :=
      holds_in_range.mpr ⟨i, n, rfl, shiftedEq, lower, hi⟩
    apply (holds_weaken (τ := .integer) conclusion env i).mp
    exact useWitness (((available.lift (τ := .integer) i).extend inScope).extend witness)

end Truss.Compositional
