import CompositionalProgram

namespace Truss.Compositional

open Truss.TypedCore

/-- Child paths distinguish program occurrences of the same typed body. The
    labels carry no logical authority. Each root still has its own proposition. -/
inductive RootKind where
  | entry
  | loopBackedge
  | loopExit
  | callee
  deriving DecidableEq

structure Condition where
  site : List Nat
  kind : RootKind
  proposition : Prop

def ConditionsHold (conditions : List Condition) : Prop :=
  ∀ condition ∈ conditions, condition.proposition

theorem ConditionsHold.first {root : Condition} {remaining : List Condition}
    (holds : ConditionsHold (root :: remaining)) : root.proposition :=
  holds root List.mem_cons_self

theorem ConditionsHold.remaining {root : Condition} {rest : List Condition}
    (holds : ConditionsHold (root :: rest)) : ConditionsHold rest :=
  fun condition member => holds condition (List.mem_cons_of_mem root member)

theorem ConditionsHold.left {xs ys : List Condition}
    (holds : ConditionsHold (xs ++ ys)) : ConditionsHold xs :=
  fun condition member => holds condition (List.mem_append_left ys member)

theorem ConditionsHold.right {xs ys : List Condition}
    (holds : ConditionsHold (xs ++ ys)) : ConditionsHold ys :=
  fun condition member => holds condition (List.mem_append_right xs member)

structure Plan where
  precondition : Assertion
  conditions : List Condition

structure CallSummary where
  contract : Contract
  invariants : Invariants

abbrev CallSummaries := List Nat → CallSummary

/-- This traversal reconstructs loop and callee roots from the actual typed
    syntax. Stores, local assignments, branches and returns contribute to the
    generated continuation at the positions where they execute. Child roots
    under a callee are checked for every state the callee contract admits. -/
def makePlan (summaries : CallSummaries) (path : List Nat)
    (invariants : Invariants) (entry : State) :
    Command → Assertion → Postcondition → Plan
  | .skip, next, _ => ⟨next, []⟩
  | .rejectTag, _, _ => ⟨fun _ => False, []⟩
  | .assign slot value, next, _ =>
    ⟨fun state => checked (value.eval state) fun word => next (state.assign slot word), []⟩
  | .store index value, next, _ =>
    ⟨fun state => checked (state.store index value) next, []⟩
  | .seq first second, next, returned =>
    let secondPlan := makePlan summaries (1 :: path) invariants entry second next returned
    let firstPlan := makePlan summaries (0 :: path) invariants entry first secondPlan.precondition returned
    ⟨firstPlan.precondition, firstPlan.conditions ++ secondPlan.conditions⟩
  | .branch test yes no, next, returned =>
    let yesPlan := makePlan summaries (0 :: path) invariants entry yes next returned
    let noPlan := makePlan summaries (1 :: path) invariants entry no next returned
    ⟨fun state => checked (test.eval state) fun take =>
      if take then yesPlan.precondition state else noPlan.precondition state,
      yesPlan.conditions ++ noPlan.conditions⟩
  | .loop id test body, next, returned =>
    let invariant := invariants id entry
    let bodyPlan := makePlan summaries (0 :: path) invariants entry body invariant returned
    let backedge := ∀ current, invariant current → checked (test.eval current) fun take =>
      if take then bodyPlan.precondition current else True
    let exits := ∀ current, invariant current → checked (test.eval current) fun take =>
      if take then True else next current
    ⟨invariant, bodyPlan.conditions ++ [⟨path, .loopBackedge, backedge⟩, ⟨path, .loopExit, exits⟩]⟩
  | .ret value, _, returned =>
    ⟨fun state => checked (value.eval state) fun word => returned word state, []⟩
  | .retTagged tag fields, _, returned =>
    ⟨fun state => checked (evalReturnFields state fields) fun values =>
      returned tag { state with returnFields := values }, []⟩
  | .retForward slot, _, returned =>
    ⟨fun state => checked (evalForward state slot) fun (tag, fields) =>
      returned tag { state with returnFields := fields }, []⟩
  | .call target arguments callee, next, _ =>
    let summary := summaries path
    let contract := summary.contract
    let validatesCallee := ∀ entered, contract.requires entered →
      let calleePlan := makePlan summaries (0 :: path) summary.invariants entered callee
        (fun _ => False) (fun value final =>
          contract.ensures entered value final ∧ Frame (contract.allowsWrite entered) entered final)
      calleePlan.precondition entered ∧ ConditionsHold calleePlan.conditions
    ⟨fun caller => checked (evalArguments caller arguments) fun values =>
      let entered := caller.enter values
      contract.requires entered ∧ CallContinuation contract caller entered target next,
      [⟨path, .callee, validatesCallee⟩]⟩

  | .readCall target tagged arguments callee, next, _ =>
    let summary := summaries path
    let contract := summary.contract
    let validatesCallee := ∀ entered, contract.requires entered →
      let calleePlan := makePlan summaries (0 :: path) summary.invariants entered callee
        (fun _ => False) (fun value final =>
          contract.ensures entered value final ∧ Frame (contract.allowsWrite entered) entered final)
      calleePlan.precondition entered ∧ ConditionsHold calleePlan.conditions
    ⟨fun caller => checked (evalReadArguments caller arguments) fun entered =>
      contract.requires entered ∧
        ReadContinuation contract caller entered target tagged (arguments.any ReadArgument.writes) next,
      [⟨path, .callee, validatesCallee⟩]⟩
  | .viewCall target start stop arguments callee, next, _ =>
    let summary := summaries path
    let contract := summary.contract
    let validatesCallee := ∀ entered, contract.requires entered →
      let calleePlan := makePlan summaries (0 :: path) summary.invariants entered callee
        (fun _ => False) (fun value final =>
          contract.ensures entered value final ∧ Frame (viewWrite contract entered) entered final)
      calleePlan.precondition entered ∧ ConditionsHold calleePlan.conditions
    ⟨fun caller => checked (evalSubview caller start stop) fun view =>
      checked (evalArguments caller arguments) fun values =>
        let entered := view.enter values
        contract.requires entered ∧ ViewContinuation contract view entered target next,
      [⟨path, .callee, validatesCallee⟩]⟩

abbrev ObligationSite := List Nat × RootKind

/-- When decoding an exported call closure, open each callee root to list the
    nested planner sites as well. Logical authority stays with the propositions
    in `makePlan`, whose local site list ends at the callee root. -/
def commandSites (openCallees : Bool) (path : List Nat) : Command → List ObligationSite
  | .skip | .rejectTag | .assign _ _ | .store _ _ | .ret _ | .retTagged .. | .retForward _ => []
  | .seq first second | .branch _ first second =>
    commandSites openCallees (0 :: path) first ++ commandSites openCallees (1 :: path) second
  | .loop _ _ body => commandSites openCallees (0 :: path) body ++
    [(path, .loopBackedge), (path, .loopExit)]
  | .call _ _ callee | .viewCall _ _ _ _ callee | .readCall _ _ _ callee =>
    (path, .callee) :: if openCallees then commandSites openCallees (0 :: path) callee else []

theorem makePlan_sites (summaries : CallSummaries) (path : List Nat)
    (invariants : Invariants) (entry : State) (body : Command) (next : Assertion)
    (returned : Postcondition) :
    (makePlan summaries path invariants entry body next returned).conditions.map
      (fun root => (root.site, root.kind)) = commandSites false path body := by
  induction body generalizing path next with
  | skip | rejectTag | assign | store | ret | retTagged | retForward | call | viewCall | readCall => rfl
  | seq first second firstIH secondIH | branch _ first second firstIH secondIH =>
    simp [makePlan, commandSites, firstIH, secondIH]
  | loop id condition body ih => simp [makePlan, commandSites, ih]

inductive StraightLine : Command → Prop where
  | skip : StraightLine .skip
  | assign (slot : Nat) (value : Expr) : StraightLine (.assign slot value)
  | store (index value : Expr) : StraightLine (.store index value)
  | ret (value : Expr) : StraightLine (.ret value)
  | seq : StraightLine first → StraightLine second → StraightLine (.seq first second)
  | branch (test : Test) : StraightLine yes → StraightLine no → StraightLine (.branch test yes no)

theorem makePlan_straight (summaries : CallSummaries) (invariants : Invariants) (entry : State)
    (body : Command) (direct : StraightLine body) (path : List Nat) (next : Assertion)
    (returned : Postcondition) :
    (makePlan summaries path invariants entry body next returned).conditions = [] ∧
    (makePlan summaries path invariants entry body next returned).precondition =
      vc invariants entry body next returned := by
  induction direct generalizing path next with
  | skip | assign | store | ret => exact ⟨rfl, rfl⟩
  | @seq first second _ _ firstIH secondIH =>
    obtain ⟨secondRoots, secondPre⟩ := secondIH (1 :: path) next
    obtain ⟨firstRoots, firstPre⟩ := firstIH (0 :: path)
      (vc invariants entry second next returned)
    simp [makePlan, vc, firstRoots, secondRoots, firstPre, secondPre]
  | branch test _ _ yesIH noIH =>
    obtain ⟨yesRoots, yesPre⟩ := yesIH (0 :: path) next
    obtain ⟨noRoots, noPre⟩ := noIH (1 :: path) next
    simp [makePlan, vc, yesRoots, noRoots, yesPre, noPre]

theorem makePlan_sound (summaries : CallSummaries) (body : Command) (path : List Nat)
    (invariants : Invariants) (entry : State) (next derivedNext : Assertion)
    (returned : Postcondition)
    (advance : ∀ state, next state → derivedNext state)
    (obligations : ConditionsHold (makePlan summaries path invariants entry body next returned).conditions)
    (state : State) (starts : (makePlan summaries path invariants entry body next returned).precondition state) :
    vc invariants entry body derivedNext returned state := by
  induction body generalizing path invariants entry next derivedNext returned state with
  | skip => exact advance state starts
  | rejectTag => exact starts
  | assign slot expression =>
    cases computed : expression.eval state with
    | error why => simp [makePlan, computed, checked] at starts
    | ok word =>
      simp [makePlan, computed, checked] at starts
      simpa [vc, computed, checked] using advance (state.assign slot word) starts
  | store index expression =>
    cases computed : state.store index expression with
    | error why => simp [makePlan, computed, checked] at starts
    | ok final =>
      simp [makePlan, computed, checked] at starts
      simpa [vc, computed, checked] using advance final starts
  | seq first second firstSound secondSound =>
    simp only [makePlan] at obligations starts
    simp only [vc]
    refine firstSound (0 :: path) _ _ _ _ _ ?_ obligations.left state starts
    intro resumed there
    exact secondSound (1 :: path) _ _ _ _ _ advance obligations.right resumed there
  | branch test yes no yesSound noSound =>
    simp only [makePlan] at obligations starts
    cases evaluated : test.eval state with
    | error why => simp [evaluated, checked] at starts
    | ok take =>
      cases take
      · simp [evaluated, checked] at starts
        have safe := noSound (1 :: path) _ _ _ _ _ advance obligations.right state starts
        simpa [vc, evaluated, checked] using safe
      · simp [evaluated, checked] at starts
        have safe := yesSound (0 :: path) _ _ _ _ _ advance obligations.left state starts
        simpa [vc, evaluated, checked] using safe
  | loop id test body sound =>
    simp only [makePlan] at obligations starts
    simp only [vc]
    refine ⟨starts, ?_⟩
    intro current invariant
    have backedge := obligations.right.first
    have exits := obligations.right.remaining.first
    cases evaluated : test.eval current with
    | error why =>
      have fails := backedge current invariant
      simp [evaluated, checked] at fails
    | ok take =>
      cases take
      · have exitsNow := exits current invariant
        simp [evaluated, checked] at exitsNow
        simpa [evaluated, checked] using advance current exitsNow
      · have more := backedge current invariant
        simp [evaluated, checked] at more
        have safe := sound (0 :: path) _ _ _ _ _ (fun _ h => h) obligations.left current more
        simpa [evaluated, checked] using safe
  | ret value => exact starts
  | retTagged tag fields => exact starts
  | retForward slot => exact starts
  | call target args callee sound =>
    simp only [makePlan] at obligations starts
    cases evaluated : evalArguments state args with
    | error why => simp [evaluated, checked] at starts
    | ok values =>
      let summary := summaries path
      let entered := state.enter values
      have validCallee : summary.contract.checked summary.invariants callee := by
        intro calleeEntry admitted
        have valid := obligations.first calleeEntry admitted
        exact sound (0 :: path) _ _ _ _ _ (fun _ h => h) valid.2 calleeEntry valid.1
      obtain ⟨admitted, returns⟩ := show
          summary.contract.requires entered ∧
            CallContinuation summary.contract state entered target next by
        simpa [evaluated, checked, summary, entered] using starts
      apply vc_call_checked _ summary.invariants _ _ _ _ values _ summary.contract _ _ evaluated
        validCallee admitted
      intro result final post frame
      exact advance _ (returns result final post frame)
  | viewCall target start stop args callee sound =>
    simp only [makePlan] at obligations starts
    cases window : evalSubview state start stop with
    | error why => simp [window, checked] at starts
    | ok view =>
      simp only [window, checked] at starts
      cases evaluated : evalArguments state args with
      | error why => simp [evaluated] at starts
      | ok values =>
        let summary := summaries path
        let entered := view.enter values
        have validates := obligations.first entered
        obtain ⟨admitted, returns⟩ : summary.contract.requires entered ∧
            ViewContinuation summary.contract view entered target next := by
          simpa [evaluated, checked, summary, entered] using starts
        have valid := validates admitted
        have checkedCallee := sound (0 :: path) summary.invariants entered _ _ _ (fun _ h => h)
          valid.2 entered valid.1
        have continuation : ViewContinuation summary.contract view entered target derivedNext := by
          intro value final post frame
          exact advance _ (returns value final post frame)
        have resumed : ∃ contract : Contract, ∃ calleeInvariants : Invariants,
            contract.requires entered ∧
            vc calleeInvariants entered callee (fun _ => False)
              (fun value final => contract.ensures entered value final ∧
                Frame (viewWrite contract entered) entered final) entered ∧
            ViewContinuation contract view entered target derivedNext :=
          ⟨summary.contract, summary.invariants, admitted, checkedCallee, continuation⟩
        simpa [vc, window, evaluated, checked, entered] using resumed
  | readCall target tagged arguments callee sound =>
    simp only [makePlan] at obligations starts
    cases evaluated : evalReadArguments state arguments with
    | error why => simp [evaluated, checked] at starts
    | ok entered =>
      let summary := summaries path
      obtain ⟨admitted, returns⟩ : summary.contract.requires entered ∧
          ReadContinuation summary.contract state entered target tagged (arguments.any ReadArgument.writes) next := by
        simpa [evaluated, checked, summary] using starts
      have valid := obligations.first entered admitted
      have checkedCallee := sound (0 :: path) summary.invariants entered _ _ _ (fun _ h => h)
        valid.2 entered valid.1
      have continuation : ReadContinuation summary.contract state entered target tagged
          (arguments.any ReadArgument.writes) derivedNext := by
        intro value final post frame
        exact advance _ (returns value final post frame)
      have resumed : ∃ contract : Contract, ∃ calleeInvariants : Invariants,
          contract.requires entered ∧
          vc calleeInvariants entered callee (fun _ => False)
            (fun value final => contract.ensures entered value final ∧
              Frame (contract.allowsWrite entered) entered final) entered ∧
          ReadContinuation contract state entered target tagged (arguments.any ReadArgument.writes) derivedNext :=
        ⟨summary.contract, summary.invariants, admitted, checkedCallee, continuation⟩
      simpa [vc, evaluated, checked] using resumed

def requiredConditions (summaries : CallSummaries) (contract : Contract)
    (invariants : Invariants) (body : Command) (entry : State) : List Condition :=
  let result := makePlan summaries [] invariants entry body (fun _ => False)
    (fun value final => contract.ensures entry value final ∧
      Frame (contract.allowsWrite entry) entry final)
  ⟨[], .entry, result.precondition entry⟩ :: result.conditions

theorem requiredConditions_sites (summaries : CallSummaries) (contract : Contract)
    (invariants : Invariants) (body : Command) (entry : State) :
    (requiredConditions summaries contract invariants body entry).map
      (fun condition => (condition.site, condition.kind)) =
        ([], .entry) :: commandSites false [] body := by
  simp [requiredConditions, makePlan_sites]

theorem requiredConditions_sound (summaries : CallSummaries) (contract : Contract)
    (invariants : Invariants) (body : Command)
    (roots : ∀ entry, contract.requires entry →
      ConditionsHold (requiredConditions summaries contract invariants body entry)) :
    contract.checked invariants body := by
  intro entry admitted
  have valid := roots entry admitted
  exact makePlan_sound summaries body [] invariants entry _ _ _ (fun _ h => h)
    valid.remaining entry valid.first

theorem generated_finite_outcome (summaries : CallSummaries) (contract : Contract)
    (invariants : Invariants) (body : Command)
    (roots : ∀ entry, contract.requires entry →
      ConditionsHold (requiredConditions summaries contract invariants body entry))
    (fuel : Nat) (entry : State) (admitted : contract.requires entry) :
    match execute fuel body entry with
    | .returned value final =>
      contract.ensures entry value final ∧ Frame (contract.allowsWrite entry) entry final
    | .outOfFuel => True
    | _ => False :=
  contract.finite_outcome invariants body
    (requiredConditions_sound summaries contract invariants body roots) fuel entry admitted

end Truss.Compositional
