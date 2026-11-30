import Std.Tactic

namespace Truss.TypedCore

def wordLimit : Nat := 2 ^ 64

abbrev Word := Fin wordLimit

inductive Trap where
  | uninitializedLocal (slot : Nat)
  | indexOutOfBounds (index : Nat)
  | invalidByte (index : Nat)
  | missingView (slot : Nat)
  | invalidField (view index field : Nat)
  | overflow
  | divisionByZero
  | invalidSubview
  | invalidTag
  | missingReturn
  deriving DecidableEq, Repr

private def requireValue (value : Option α) (cause : Trap) : Except Trap α :=
  match value with
  | some result => .ok result
  | none => .error cause

structure Write where
  index : Nat
  value : Word
  deriving DecidableEq

/-- A shared initialized view, indexed by element and scalar field offset. -/
structure ReadView where
  extent : Word
  field : Nat → Nat → Option Word

-- The slice is initialized throughout its extent. Cells outside the extent
-- are inaccessible to the program but can be used to state a frame.
structure State where
  locals : Nat → Option Word
  extent : Word
  cells : Nat → Word
  writes : List Write
  views : Nat → Option ReadView := fun _ => none
  returnFields : List (Nat × Word) := []
  savedReturns : Nat → Option (List (Nat × Word)) := fun _ => none

def State.assign (state : State) (slot : Nat) (value : Word) : State :=
  { state with locals := fun i => if i = slot then some value else state.locals i }

def State.write (state : State) (index : Nat) (value : Word) : State :=
  { state with
    cells := fun i => if i = index then value else state.cells i
    writes := state.writes ++ [⟨index, value⟩] }

-- Callee locals contain only the supplied scalars. The mutable slice and its
-- ordered write trace are shared across frames.
def State.enter (caller : State) (arguments : List Word) : State :=
  { caller with locals := fun slot => arguments[slot]? }

def State.bindView (state : State) (slot : Nat) (view : ReadView) : State :=
  { state with views := fun i => if i = slot then some view else state.views i }

def State.restore (caller callee : State) : State :=
  { caller with cells := callee.cells, writes := callee.writes }

def State.resume (caller callee : State) (target : Nat) (result : Word) : State :=
  (caller.restore callee).assign target result

def State.resumeRead (caller callee : State) (target : Nat) (tagged writes : Bool) (result : Word) : State :=
  let caller := if writes then caller.restore callee else caller
  if tagged then
    let cleared := { caller with
      locals := fun i => if target ≤ i ∧ i < target + 8 then none else caller.locals i
      savedReturns := fun i => if i = target then some callee.returnFields else caller.savedReturns i }
    callee.returnFields.foldl (fun state (offset, value) => state.assign (target + offset) value)
      (cleared.assign target result)
  else caller.assign target result

@[simp] theorem State.resume_local (caller callee : State) (target : Nat) (result : Word) :
    (caller.resume callee target result).locals target = some result := by
  simp [State.resume, State.assign]

theorem State.resume_other_local (caller callee : State) (target other : Nat) (result : Word)
    (different : other ≠ target) :
    (caller.resume callee target result).locals other = caller.locals other := by
  simp [State.resume, State.restore, State.assign, different]

theorem State.read_same (state : State) (index : Nat) (value : Word) :
    (state.write index value).cells index = value := by
  simp [State.write]

theorem State.read_disjoint (state : State) (index other : Nat) (value : Word)
    (disjoint : other ≠ index) :
    (state.write index value).cells other = state.cells other := by
  simp [State.write, disjoint]

def State.checkedIndex (state : State) (index : Word) : Except Trap Nat :=
  if index.val < state.extent.val then .ok index.val else .error (.indexOutOfBounds index.val)

inductive Expr where
  | literal (value : Word)
  | local (slot : Nat)
  | length
  | viewLength (view : Nat)
  | viewField (view field width : Nat) (index : Expr)
  | load (index : Expr)
  | loadByte (index : Expr)
  | add (left right : Expr)
  | sub (left right : Expr)
  | remainder (left right : Expr)
  | xor (left right : Expr)
  | wrappingMul (left right : Expr)
  deriving DecidableEq

def Expr.eval (state : State) : Expr → Except Trap Word
  | .literal value => .ok value
  | .local slot =>
    match state.locals slot with
    | some word => .ok word
    | none => .error (.uninitializedLocal slot)
  | .length => .ok state.extent
  | .viewLength slot =>
    match state.views slot with
    | some view => .ok view.extent
    | none => .error (.missingView slot)
  | .viewField slot field width index => do
    let index ← index.eval state
    let view ← requireValue (state.views slot) (.missingView slot)
    if index.val < view.extent.val then
      let value ← requireValue (view.field index.val field) (.invalidField slot index.val field)
      if value.val < 2 ^ width then return value else throw (.invalidField slot index.val field)
    else throw (.indexOutOfBounds index.val)
  | .load index => do
    let index ← index.eval state
    let checked ← state.checkedIndex index
    return state.cells checked
  | .loadByte index => do
    let index ← index.eval state
    let checked ← state.checkedIndex index
    let byte := state.cells checked
    if byte.val < 256 then return byte else throw (.invalidByte checked)
  | .add left right => do
    let x ← left.eval state
    let y ← right.eval state
    let sum := x.val + y.val
    if inRange : sum < wordLimit then .ok ⟨sum, inRange⟩ else .error .overflow
  | .sub left right => do
    let x ← left.eval state
    let y ← right.eval state
    if y.val ≤ x.val then
      return ⟨x.val - y.val, Nat.lt_of_le_of_lt (Nat.sub_le ..) x.isLt⟩
    else throw .overflow
  | .remainder left right => do
    let x ← left.eval state
    let y ← right.eval state
    if positive : 0 < y.val then
      return ⟨x.val % y.val, Nat.lt_trans (Nat.mod_lt _ positive) y.isLt⟩
    else throw .divisionByZero
  | .xor left right => do
    let x ← left.eval state
    let y ← right.eval state
    return ⟨(x.val ^^^ y.val) % wordLimit, Nat.mod_lt _ (by decide)⟩
  | .wrappingMul left right => do
    let x ← left.eval state
    let y ← right.eval state
    return ⟨(x.val * y.val) % wordLimit, Nat.mod_lt _ (by decide)⟩

def evalArguments (state : State) : List Expr → Except Trap (List Word)
  | [] => .ok []
  | first :: remaining => do
    let value ← first.eval state
    let values ← evalArguments state remaining
    return value :: values

inductive Test where
  | literal (value : Bool)
  | less (left right : Expr)
  | equal (left right : Expr)
  | lessEqual (left right : Expr)
  | and (left right : Test)
  | or (left right : Test)
  | not (test : Test)
  deriving DecidableEq

def Test.eval (state : State) : Test → Except Trap Bool
  | .literal value => .ok value
  | .less left right => do
    let x ← left.eval state
    let y ← right.eval state
    return decide (x.val < y.val)
  | .equal left right => do
    let x ← left.eval state
    let y ← right.eval state
    return decide (x = y)
  | .lessEqual left right => do
    let x ← left.eval state
    let y ← right.eval state
    return decide (x.val ≤ y.val)
  | .and left right => do
    let x ← left.eval state
    if x then right.eval state else .ok false
  | .or left right => do
    let x ← left.eval state
    if x then .ok true else right.eval state
  | .not test => do
    return !(← test.eval state)

inductive ReadArgument where
  | scalar (slot : Nat) (value : Expr)
  | whole (slot source : Nat)
  | window (slot source : Nat) (start stop : Expr)
  | exclusive
  | observePrimary (slot : Nat)
  | observeWindow (slot : Nat) (start stop : Expr)
  deriving DecidableEq

def ReadArgument.writes : ReadArgument → Bool
  | .exclusive => true
  | _ => false

def State.primaryView (state : State) : ReadView :=
  ⟨state.extent, fun index lane => if lane = 0 then some (state.cells index) else none⟩

def evalReadWindow (caller : State) (view : ReadView) (start stop : Expr) : Except Trap ReadView := do
  let first ← start.eval caller
  let last ← stop.eval caller
  if first.val ≤ last.val ∧ last.val ≤ view.extent.val then
    let length : Word := ⟨last.val - first.val, Nat.lt_of_le_of_lt (Nat.sub_le ..) last.isLt⟩
    return ⟨length, fun i => view.field (first.val + i)⟩
  else throw .invalidSubview

def evalReadArgument (caller entered : State) : ReadArgument → Except Trap State
  | .scalar slot value => do return entered.assign slot (← value.eval caller)
  | .whole slot source => do
    return entered.bindView slot (← requireValue (caller.views source) (.missingView source))
  | .window slot source start stop => do
    let view ← requireValue (caller.views source) (.missingView source)
    return entered.bindView slot (← evalReadWindow caller view start stop)
  | .exclusive => .ok { entered with extent := caller.extent, cells := caller.cells, writes := caller.writes }
  | .observePrimary slot => .ok (entered.bindView slot caller.primaryView)
  | .observeWindow slot start stop => do
    return entered.bindView slot (← evalReadWindow caller caller.primaryView start stop)

def evalReadArguments (caller : State) (arguments : List ReadArgument) : Except Trap State :=
  let empty : State := {
    locals := fun _ => none
    extent := ⟨0, by decide⟩
    cells := fun _ => ⟨0, by decide⟩
    writes := []
  }
  arguments.foldlM (evalReadArgument caller) empty

def evalReturnFields (state : State) : List (Nat × Expr) → Except Trap (List (Nat × Word)) :=
  List.mapM fun (slot, value) => do return (slot, ← value.eval state)

def evalForward (state : State) (slot : Nat) : Except Trap (Word × List (Nat × Word)) := do
  let value ← (Expr.local slot).eval state
  let fields ← requireValue (state.savedReturns slot) .invalidTag
  return (value, fields)

/-- A checked caller window. The callee starts its trace at zero and can only
    read or write relative indices below the window length. -/
structure Subview (caller : State) where
  first : Nat
  length : Word
  fits : first + length.val ≤ caller.extent.val

def Subview.enter {caller : State} (view : Subview caller) (arguments : List Word) : State :=
  { locals := fun i => arguments[i]?, extent := view.length,
    cells := fun i => caller.cells (view.first + i), writes := [] }

def Subview.restore {caller : State} (view : Subview caller) (callee : State) : State :=
  { caller with
    cells := fun i => if view.first ≤ i ∧ i < view.first + view.length.val
      then callee.cells (i - view.first) else caller.cells i,
    writes := caller.writes ++ callee.writes.map
      (fun write => ⟨view.first + write.index, write.value⟩) }

def evalSubview (state : State) (start stop : Expr) : Except Trap (Subview state) := do
  let first ← start.eval state
  let last ← stop.eval state
  if admitted : first.val ≤ last.val ∧ last.val ≤ state.extent.val then
    let length := last.val - first.val
    have word : length < wordLimit := Nat.lt_of_le_of_lt (Nat.sub_le ..) last.isLt
    return ⟨first.val, ⟨length, word⟩, by dsimp [length]; omega⟩
  else throw .invalidSubview

inductive Command where
  | skip
  | rejectTag
  | assign (slot : Nat) (value : Expr)
  | store (index value : Expr)
  | seq (first second : Command)
  | branch (condition : Test) (yes no : Command)
  | loop (id : Nat) (condition : Test) (body : Command)
  | ret (value : Expr)
  | retTagged (tag : Word) (fields : List (Nat × Expr))
  | retForward (slot : Nat)
  -- A closed callee body is a strict subterm, so the model admits nested
  -- calls without recursive call edges.
  | call (target : Nat) (arguments : List Expr) (callee : Command)
  | viewCall (target : Nat) (start stop : Expr) (arguments : List Expr) (callee : Command)
  | readCall (target : Nat) (tagged : Bool) (arguments : List ReadArgument) (callee : Command)
  deriving DecidableEq

def State.store (state : State) (index value : Expr) : Except Trap State := do
  let index ← index.eval state
  let checked ← state.checkedIndex index
  let value ← value.eval state
  return state.write checked value

inductive Outcome where
  | next (state : State)
  | returned (value : Word) (state : State)
  | trapped (cause : Trap) (state : State)
  | outOfFuel

def evalOutcome (state : State) (result : Except Trap α) (success : α → Outcome) : Outcome :=
  match result with
  | .ok value => success value
  | .error cause => .trapped cause state

def execute : Nat → Command → State → Outcome
  | 0, _, _ => .outOfFuel
  | fuel + 1, command, state =>
    match command with
    | .skip => .next state
    | .rejectTag => .trapped .invalidTag state
    | .assign slot value =>
      evalOutcome state (value.eval state) fun word => .next (state.assign slot word)
    | .store index value => evalOutcome state (state.store index value) .next
    | .seq first second =>
      match execute fuel first state with
      | .next middle => execute fuel second middle
      | outcome => outcome
    | .branch condition yes no =>
      evalOutcome state (condition.eval state) fun take =>
        execute fuel (if take then yes else no) state
    | .loop id condition body =>
      evalOutcome state (condition.eval state) fun take =>
        if take then
          match execute fuel body state with
          | .next middle => execute fuel (.loop id condition body) middle
          | outcome => outcome
        else .next state
    | .ret value => evalOutcome state (value.eval state) fun word => .returned word state
    | .retTagged tag fields =>
      evalOutcome state (evalReturnFields state fields) fun values =>
        .returned tag { state with returnFields := values }
    | .retForward slot =>
      evalOutcome state (evalForward state slot) fun (tag, fields) =>
        .returned tag { state with returnFields := fields }
    | .call target arguments callee =>
      evalOutcome state (evalArguments state arguments) fun values =>
        match execute fuel callee (state.enter values) with
        | .returned value final => .next (state.resume final target value)
        | .next final => .trapped .missingReturn (state.restore final)
        | .trapped cause final => .trapped cause (state.restore final)
        | .outOfFuel => .outOfFuel
    | .viewCall target start stop arguments callee =>
      evalOutcome state (evalSubview state start stop) fun view =>
        evalOutcome state (evalArguments state arguments) fun values =>
          match execute fuel callee (view.enter values) with
          | .returned value final => .next ((view.restore final).assign target value)
          | .next final => .trapped .missingReturn (view.restore final)
          | .trapped cause final => .trapped cause (view.restore final)
          | .outOfFuel => .outOfFuel
    | .readCall target tagged arguments callee =>
      evalOutcome state (evalReadArguments state arguments) fun entered =>
        let writes := arguments.any ReadArgument.writes
        let restore := fun final => if writes then state.restore final else state
        match execute fuel callee entered with
        | .returned value final => .next (state.resumeRead final target tagged writes value)
        | .next final => .trapped .missingReturn (restore final)
        | .trapped cause final => .trapped cause (restore final)
        | .outOfFuel => .outOfFuel

def Diverges (command : Command) (state : State) : Prop :=
  ∀ fuel, execute fuel command state = .outOfFuel

def NoTrap (command : Command) (entry : State) : Prop :=
  ∀ fuel cause final, execute fuel command entry ≠ .trapped cause final

abbrev Assertion := State → Prop
abbrev Postcondition := Word → State → Prop
abbrev Invariants := Nat → State → Assertion

def Frame (allowed : Nat → Prop) (entry final : State) : Prop :=
  final.extent = entry.extent ∧
  (∀ index, ¬ allowed index → final.cells index = entry.cells index) ∧
  ∃ suffix, final.writes = entry.writes ++ suffix ∧
    ∀ write ∈ suffix, allowed write.index

theorem Frame.compose {first second allowed : Nat → Prop} {entry middle final : State}
    (before : Frame first entry middle) (after : Frame second middle final)
    (firstIncluded : ∀ index, first index → allowed index)
    (secondIncluded : ∀ index, second index → allowed index) :
    Frame allowed entry final := by
  obtain ⟨middleExtent, middleOutside, earlierWrites, middleTrace, earlierAllowed⟩ := before
  obtain ⟨finalExtent, finalOutside, suffix, finalTrace, suffixAllowed⟩ := after
  refine ⟨finalExtent.trans middleExtent, ?_, earlierWrites ++ suffix, ?_, ?_⟩
  · intro index excluded
    rw [finalOutside index (fun write => excluded (secondIncluded index write))]
    exact middleOutside index (fun write => excluded (firstIncluded index write))
  · simp [finalTrace, middleTrace, List.append_assoc]
  · intro write member
    rcases List.mem_append.mp member with earlier | later
    · exact firstIncluded write.index (earlierAllowed write earlier)
    · exact secondIncluded write.index (suffixAllowed write later)

theorem Frame.resume {allowed : Nat → Prop} {caller final : State} {arguments : List Word}
    (checkedFrame : Frame allowed (caller.enter arguments) final) (target : Nat) (value : Word) :
    Frame allowed caller (caller.resume final target value) :=
  ⟨rfl, checkedFrame.2.1, checkedFrame.2.2⟩

structure Contract where
  requires : Assertion
  ensures : State → Postcondition
  allowsWrite : State → Nat → Prop

def CallContinuation (contract : Contract) (caller entered : State)
    (target : Nat) (next : Assertion) : Prop :=
  ∀ value final, contract.ensures entered value final →
    Frame (contract.allowsWrite entered) entered final →
    next (caller.resume final target value)

def viewWrite (contract : Contract) (entered : State) (index : Nat) : Prop :=
  contract.allowsWrite entered index ∧ index < entered.extent.val

def ViewContinuation (contract : Contract) {caller : State} (view : Subview caller)
    (entered : State) (target : Nat) (next : Assertion) : Prop :=
  ∀ value final, contract.ensures entered value final →
    Frame (viewWrite contract entered) entered final →
    next ((view.restore final).assign target value)

def ReadContinuation (contract : Contract) (caller entered : State)
    (target : Nat) (tagged writes : Bool) (next : Assertion) : Prop :=
  ∀ value final, contract.ensures entered value final →
    Frame (contract.allowsWrite entered) entered final →
    next (caller.resumeRead final target tagged writes value)

def checked (result : Except Trap α) (post : α → Prop) : Prop :=
  match result with
  | .ok value => post value
  | .error _ => False

-- The entry state is fixed for the entire derivation. Loop assertions are
-- supplied independently of execution and checked for entry and every back edge.
def vc (invariants : Invariants) (entry : State) :
    Command → Assertion → Postcondition → Assertion
  | .skip, next, _, state => next state
  | .rejectTag, _, _, _ => False
  | .assign slot value, next, _, state =>
    checked (value.eval state) fun word => next (state.assign slot word)
  | .store index value, next, _, state => checked (state.store index value) next
  | .seq first second, next, returned, state =>
    vc invariants entry first (vc invariants entry second next returned) returned state
  | .branch condition yes no, next, returned, state =>
    checked (condition.eval state) fun take =>
      if take then vc invariants entry yes next returned state
      else vc invariants entry no next returned state
  | .loop id condition body, next, returned, state =>
    let invariant := invariants id entry
    invariant state ∧
    ∀ current, invariant current →
      checked (condition.eval current) fun take =>
        if take then vc invariants entry body invariant returned current
        else next current
  | .ret value, _, returned, state =>
    checked (value.eval state) fun word => returned word state
  | .retTagged tag fields, _, returned, state =>
    checked (evalReturnFields state fields) fun values =>
      returned tag { state with returnFields := values }
  | .retForward slot, _, returned, state =>
    checked (evalForward state slot) fun (tag, fields) =>
      returned tag { state with returnFields := fields }
  | .call target arguments callee, next, _, state =>
    checked (evalArguments state arguments) fun values =>
      let entered := state.enter values
      ∃ contract : Contract, ∃ calleeInvariants : Invariants,
        contract.requires entered ∧
        vc calleeInvariants entered callee (fun _ => False)
          (fun value final =>
            contract.ensures entered value final ∧ Frame (contract.allowsWrite entered) entered final)
          entered ∧
        CallContinuation contract state entered target next
  | .viewCall target start stop arguments callee, next, _, state =>
    checked (evalSubview state start stop) fun view =>
      checked (evalArguments state arguments) fun values =>
        let entered := view.enter values
        ∃ contract : Contract, ∃ calleeInvariants : Invariants,
          contract.requires entered ∧
          vc calleeInvariants entered callee (fun _ => False)
            (fun value final =>
              contract.ensures entered value final ∧ Frame (viewWrite contract entered) entered final)
            entered ∧
          ViewContinuation contract view entered target next
  | .readCall target tagged arguments callee, next, _, state =>
    checked (evalReadArguments state arguments) fun entered =>
      ∃ contract : Contract, ∃ calleeInvariants : Invariants,
        contract.requires entered ∧
        vc calleeInvariants entered callee (fun _ => False)
          (fun value final => contract.ensures entered value final ∧
            Frame (contract.allowsWrite entered) entered final) entered ∧
        ReadContinuation contract state entered target tagged (arguments.any ReadArgument.writes) next

def Satisfies (next : Assertion) (returned : Postcondition) : Outcome → Prop
  | .next state => next state
  | .returned value state => returned value state
  | .trapped _ _ => False
  | .outOfFuel => True

private theorem checked_outcome (state : State) (result : Except Trap α)
    (success : α → Outcome) (next : Assertion) (returned : Postcondition) :
    checked result (fun value => Satisfies next returned (success value)) →
      Satisfies next returned (evalOutcome state result success) := by
  cases result <;> simp [checked, evalOutcome, Satisfies]

theorem vc_sound (invariants : Invariants) (entry : State) (fuel : Nat)
    (command : Command) (next : Assertion) (returned : Postcondition) (state : State)
    (valid : vc invariants entry command next returned state) :
    Satisfies next returned (execute fuel command state) := by
  induction fuel generalizing invariants entry command next returned state with
  | zero => trivial
  | succ fuel ih =>
    cases command with
    | skip => exact valid
    | rejectTag => exact valid.elim
    | assign slot value =>
      exact checked_outcome state (value.eval state) _ next returned valid
    | store index value =>
      exact checked_outcome state (state.store index value) _ next returned valid
    | seq first second =>
      have firstOK := ih invariants entry first (vc invariants entry second next returned) returned state valid
      simp only [execute]
      cases result : execute fuel first state with
      | next middle =>
        exact ih invariants entry second next returned middle (by simpa [result, Satisfies] using firstOK)
      | returned value final => simpa [result, Satisfies] using firstOK
      | trapped cause final => simp [result, Satisfies] at firstOK
      | outOfFuel => trivial
    | branch condition yes no =>
      apply checked_outcome
      simp only [vc] at valid
      cases result : condition.eval state with
      | error cause => simp [result, checked] at valid
      | ok take =>
        cases take <;> simp only [checked, Bool.false_eq_true, ↓reduceIte] at valid ⊢
        · exact ih invariants entry no next returned state (by simpa only [result] using valid)
        · exact ih invariants entry yes next returned state (by simpa only [result] using valid)
    | loop id condition body =>
      simp only [vc] at valid
      obtain ⟨established, preserved⟩ := valid
      have testOK := preserved state established
      apply checked_outcome
      cases result : condition.eval state with
      | error cause => simp [result, checked] at testOK
      | ok take =>
        cases take with
        | false => simpa [result, checked, Satisfies] using testOK
        | true =>
          have bodyOK := ih invariants entry body (invariants id entry) returned state
            (by simpa [result, checked] using testOK)
          simp only [checked, ↓reduceIte]
          cases bodyResult : execute fuel body state with
          | next middle =>
            have middleOK : invariants id entry middle := by
              simpa [bodyResult, Satisfies] using bodyOK
            exact ih invariants entry (.loop id condition body) next returned middle ⟨middleOK, preserved⟩
          | returned value final => simpa [bodyResult, Satisfies] using bodyOK
          | trapped cause final => simp [bodyResult, Satisfies] at bodyOK
          | outOfFuel => trivial
    | ret value => exact checked_outcome state (value.eval state) _ next returned valid
    | retTagged tag fields => exact checked_outcome state (evalReturnFields state fields) _ next returned valid
    | retForward slot => exact checked_outcome state (evalForward state slot) _ next returned valid
    | call target arguments callee =>
      apply checked_outcome
      cases evaluated : evalArguments state arguments with
      | error cause => simp [vc, evaluated, checked] at valid
      | ok values =>
        let entered := state.enter values
        obtain ⟨contract, calleeInvariants, _, body, continuation⟩ :
            ∃ contract : Contract, ∃ calleeInvariants : Invariants,
              contract.requires entered ∧
              vc calleeInvariants entered callee (fun _ => False)
                (fun value final => contract.ensures entered value final ∧
                  Frame (contract.allowsWrite entered) entered final) entered ∧
              CallContinuation contract state entered target next := by
          simpa [vc, evaluated, checked, entered] using valid
        have bodyOK := ih calleeInvariants entered callee (fun _ => False)
          (fun value final => contract.ensures entered value final ∧
            Frame (contract.allowsWrite entered) entered final)
          entered body
        cases calleeResult : execute fuel callee entered with
        | next final => simp [calleeResult, Satisfies] at bodyOK
        | returned value final =>
          have returnedOK : contract.ensures entered value final ∧
              Frame (contract.allowsWrite entered) entered final := by
            simpa [calleeResult, Satisfies] using bodyOK
          simpa [checked, evaluated, calleeResult, Satisfies, entered] using
            continuation value final returnedOK.1 returnedOK.2
        | trapped cause final => simp [calleeResult, Satisfies] at bodyOK
        | outOfFuel => simp [checked, calleeResult, Satisfies, entered]
    | viewCall target start stop arguments callee =>
      apply checked_outcome
      cases window : evalSubview state start stop with
      | error cause => simp [vc, window, checked] at valid
      | ok view =>
        simp only [vc, window, checked] at valid
        apply checked_outcome
        cases evaluated : evalArguments state arguments with
        | error cause => simp [evaluated] at valid
        | ok values =>
          let entered := view.enter values
          obtain ⟨contract, calleeInvariants, _, body, continuation⟩ :
              ∃ contract : Contract, ∃ calleeInvariants : Invariants,
                contract.requires entered ∧
                vc calleeInvariants entered callee (fun _ => False)
                  (fun value final => contract.ensures entered value final ∧
                    Frame (viewWrite contract entered) entered final) entered ∧
                ViewContinuation contract view entered target next := by
            simpa [evaluated, checked, entered] using valid
          have bodyOK := ih calleeInvariants entered callee (fun _ => False)
            (fun value final => contract.ensures entered value final ∧
              Frame (viewWrite contract entered) entered final) entered body
          cases calleeResult : execute fuel callee entered with
          | next final => simp [calleeResult, Satisfies] at bodyOK
          | returned value final =>
            have returnedOK : contract.ensures entered value final ∧
                Frame (viewWrite contract entered) entered final := by
              simpa [calleeResult, Satisfies] using bodyOK
            simpa [checked, evaluated, calleeResult, Satisfies, entered] using
              continuation value final returnedOK.1 returnedOK.2
          | trapped cause final => simp [calleeResult, Satisfies] at bodyOK
          | outOfFuel => simp [checked, calleeResult, Satisfies, entered]
    | readCall target tagged arguments callee =>
      apply checked_outcome
      cases evaluated : evalReadArguments state arguments with
      | error cause => simp [vc, evaluated, checked] at valid
      | ok entered =>
        obtain ⟨contract, calleeInvariants, _, body, continuation⟩ :
            ∃ contract : Contract, ∃ calleeInvariants : Invariants,
              contract.requires entered ∧
              vc calleeInvariants entered callee (fun _ => False)
                (fun value final => contract.ensures entered value final ∧
                  Frame (contract.allowsWrite entered) entered final) entered ∧
              ReadContinuation contract state entered target tagged (arguments.any ReadArgument.writes) next := by
          simpa [vc, evaluated, checked] using valid
        have bodyOK := ih calleeInvariants entered callee (fun _ => False)
          (fun value final => contract.ensures entered value final ∧
            Frame (contract.allowsWrite entered) entered final) entered body
        cases calleeResult : execute fuel callee entered with
        | next final => simp [calleeResult, Satisfies] at bodyOK
        | returned value final =>
          have returnedOK : contract.ensures entered value final ∧
              Frame (contract.allowsWrite entered) entered final := by
            simpa [calleeResult, Satisfies] using bodyOK
          simpa [checked, evaluated, calleeResult, Satisfies] using
            continuation value final returnedOK.1 returnedOK.2
        | trapped cause final => simp [calleeResult, Satisfies] at bodyOK
        | outOfFuel => simp [checked, calleeResult, Satisfies]

theorem checked_no_trap (invariants : Invariants) (entry : State) (command : Command)
    (valid : vc invariants entry command (fun _ => True) (fun _ _ => True) entry) :
    NoTrap command entry := by
  intro fuel cause final trapped
  have sound := vc_sound invariants entry fuel command (fun _ => True) (fun _ _ => True)
    entry valid
  simp [trapped, Satisfies] at sound

def Contract.checked (contract : Contract) (invariants : Invariants) (command : Command) : Prop :=
  ∀ entry, contract.requires entry → vc invariants entry command (fun _ => False)
    (fun value final => contract.ensures entry value final ∧ Frame (contract.allowsWrite entry) entry final)
    entry

theorem vc_call_checked (invariants calleeInvariants : Invariants) (entry caller : State)
    (target : Nat) (arguments : List Expr) (values : List Word) (callee : Command)
    (contract : Contract) (next : Assertion) (returned : Postcondition)
    (evaluated : evalArguments caller arguments = .ok values)
    (valid : contract.checked calleeInvariants callee)
    (admitted : contract.requires (caller.enter values))
    (continuation : CallContinuation contract caller (caller.enter values) target next) :
    vc invariants entry (.call target arguments callee) next returned caller := by
  simp only [vc, evaluated, checked]
  exact ⟨contract, calleeInvariants, admitted, valid _ admitted, continuation⟩

theorem Contract.finite_outcome (contract : Contract) (invariants : Invariants)
    (command : Command) (valid : contract.checked invariants command) (fuel : Nat)
    (entry : State) (admitted : contract.requires entry) :
    match execute fuel command entry with
    | .returned value final =>
      contract.ensures entry value final ∧ Frame (contract.allowsWrite entry) entry final
    | .outOfFuel => True
    | _ => False := by
  have sound := vc_sound invariants entry fuel command (fun _ => False)
    (fun value final => contract.ensures entry value final ∧ Frame (contract.allowsWrite entry) entry final)
    entry (valid entry admitted)
  cases result : execute fuel command entry
  · simp [result, Satisfies] at sound
  · simpa [result, Satisfies] using sound
  · simp [result, Satisfies] at sound
  · trivial

end Truss.TypedCore
