import TypedCoreExamples

namespace Truss.TypedCore

def Expr.wire : Expr → String
  | .literal value => toString value.val
  | .local slot => s!"(local {slot})"
  | .length => "length"
  | .viewLength view => s!"(view-length {view})"
  | .viewField view field width index => s!"(view-field {view} {field} {width} {index.wire})"
  | .load index => s!"(load {index.wire})"
  | .loadByte index => s!"(load-byte {index.wire})"
  | .add left right => s!"(+ {left.wire} {right.wire})"
  | .sub left right => s!"(- {left.wire} {right.wire})"
  | .remainder left right => s!"(% {left.wire} {right.wire})"
  | .xor left right => s!"(xor {left.wire} {right.wire})"
  | .wrappingMul left right => s!"(wrapping-mul {left.wire} {right.wire})"

def Test.wire : Test → String
  | .literal value => toString value
  | .less left right => s!"(< {left.wire} {right.wire})"
  | .equal left right => s!"(= {left.wire} {right.wire})"
  | .lessEqual left right => s!"(<= {left.wire} {right.wire})"
  | .and left right => s!"(and {left.wire} {right.wire})"
  | .or left right => s!"(or {left.wire} {right.wire})"
  | .not test => s!"(not {test.wire})"

def ReadArgument.wire : ReadArgument → String
  | .scalar slot value => s!"(scalar {slot} {value.wire})"
  | .whole slot source => s!"(whole {slot} {source})"
  | .window slot source start stop => s!"(window {slot} {source} {start.wire} {stop.wire})"
  | .exclusive => "exclusive"
  | .observePrimary slot => s!"(primary {slot})"
  | .observeWindow slot start stop => s!"(primary-window {slot} {start.wire} {stop.wire})"

def Command.wire : Command → String
  | .skip => "skip"
  | .rejectTag => "reject-tag"
  | .assign slot value => s!"(assign {slot} {value.wire})"
  | .store index value => s!"(store {index.wire} {value.wire})"
  | .seq first second => s!"(seq {first.wire} {second.wire})"
  | .branch condition yes no => s!"(branch {condition.wire} {yes.wire} {no.wire})"
  | .loop id condition body => s!"(loop {id} {condition.wire} {body.wire})"
  | .ret value => s!"(return {value.wire})"
  | .retTagged tag fields => s!"(return-tag {tag.val} {String.intercalate " "
      (fields.map fun (slot, value) => s!"({slot} {value.wire})")})"
  | .retForward slot => s!"(forward-tag {slot})"
  | .call target arguments callee =>
    s!"(call {target} ({String.intercalate " " (arguments.map Expr.wire)}) {callee.wire})"
  | .viewCall target start stop arguments callee =>
    s!"(view-call {target} {start.wire} {stop.wire} ({String.intercalate " " (arguments.map Expr.wire)}) {callee.wire})"
  | .readCall target tagged arguments callee =>
    let kind := if tagged then "tag-call" else "read-call"
    s!"({kind} {target} ({String.intercalate " " (arguments.map ReadArgument.wire)}) {callee.wire})"

def fillProfile : String := String.intercalate "\n" [
  "truss-core-model-v1",
  "root (requires) (ensures (= result length))",
  "helper (requires (< (local 0) length)) (ensures (and (= (load (local 0)) 0) (= result (old (load (local 0))))))",
  "loop 0 (invariant (<= (local 0) length)) (decreases (- length (local 0)))",
  s!"command {Examples.fillByCalling.wire}"]

theorem fillProfile_sound (entry : State) :
    NoTrap Examples.fillByCalling entry ∧
    ∃ final, execute (entry.extent.val + 8) Examples.fillByCalling entry =
      .returned entry.extent final ∧
      Examples.fillByCallingContract.ensures entry entry.extent final ∧
      Frame (Examples.fillByCallingContract.allowsWrite entry) entry final := by
  constructor
  · intro fuel cause final trapped
    simpa [trapped] using Examples.fillByCallingContract.finite_outcome
      Examples.fillByCallingInvariant Examples.fillByCalling Examples.fillByCalling_checked
      fuel entry trivial
  · obtain ⟨final, ran⟩ := Examples.fillByCalling_terminates entry
    exact ⟨final, ran, Examples.fillByCalling_return _ _ _ _ ran⟩

end Truss.TypedCore

def main : IO Unit := IO.println Truss.TypedCore.fillProfile
