import TypedCoreExamples
import SequentialFingerprint
import SequentialReadViews
import PortablePrefixLoop
import Lean.Data.Json

namespace Truss.Compositional.ModelWire

open Truss.TypedCore
open Lean (Json)

private def decodeLiteral (value : Json) : Except String Word := do
  let number ← value.getNat?
  if fits : number < wordLimit then return ⟨number, fits⟩
  else throw "word literal is outside UInt64"

def decodeWord : Nat → Json → Except String Expr
  | 0, _ => .error "word exceeds the model depth limit"
  | fuel + 1, value => do
    match value with
    | .num _ => return .literal (← decodeLiteral value)
    | .arr fields =>
      match fields.toList with
      | [.str "local", slot] => return .local (← slot.getNat?)
      | [.str "length"] => return .length
      | [.str "view-length", view] => return .viewLength (← view.getNat?)
      | [.str "view-field", view, field, width, index] =>
        let width ← width.getNat?
        if width != 8 && width != 64 then throw "unsupported scalar field width"
        return .viewField (← view.getNat?) (← field.getNat?) width (← decodeWord fuel index)
      | [.str "load", index] => return .load (← decodeWord fuel index)
      | [.str "load-byte", index] => return .loadByte (← decodeWord fuel index)
      | [.str "add", left, right] =>
        return .add (← decodeWord fuel left) (← decodeWord fuel right)
      | [.str "sub", left, right] =>
        return .sub (← decodeWord fuel left) (← decodeWord fuel right)
      | [.str "rem", left, right] =>
        return .remainder (← decodeWord fuel left) (← decodeWord fuel right)
      | [.str "xor", left, right] =>
        return .xor (← decodeWord fuel left) (← decodeWord fuel right)
      | [.str "wrapping-mul", left, right] =>
        return .wrappingMul (← decodeWord fuel left) (← decodeWord fuel right)
      | _ => throw "unknown word expression"
    | _ => throw "expected a word expression"

def decodeTest : Nat → Json → Except String Test
  | 0, _ => .error "test exceeds the model depth limit"
  | _ + 1, .bool value => .ok (.literal value)
  | fuel + 1, .arr fields => do
    match fields.toList with
    | [.str "less", left, right] =>
      return .less (← decodeWord fuel left) (← decodeWord fuel right)
    | [.str "equal", left, right] =>
      return .equal (← decodeWord fuel left) (← decodeWord fuel right)
    | [.str "less-equal", left, right] =>
      return .lessEqual (← decodeWord fuel left) (← decodeWord fuel right)
    | [.str "and", left, right] =>
      return .and (← decodeTest fuel left) (← decodeTest fuel right)
    | [.str "or", left, right] =>
      return .or (← decodeTest fuel left) (← decodeTest fuel right)
    | [.str "not", test] => return .not (← decodeTest fuel test)
    | _ => throw "unknown test expression"
  | _, _ => .error "expected a test expression"

private def decodeReadArgument (fuel : Nat) (value : Json) : Except String ReadArgument := do
  match (← value.getArr?).toList with
  | [.str "scalar", slot, value] => return .scalar (← slot.getNat?) (← decodeWord fuel value)
  | [.str "whole", slot, source] => return .whole (← slot.getNat?) (← source.getNat?)
  | [.str "window", slot, source, start, stop] =>
    return .window (← slot.getNat?) (← source.getNat?) (← decodeWord fuel start) (← decodeWord fuel stop)
  | [.str "exclusive"] => return .exclusive
  | [.str "primary", slot] => return .observePrimary (← slot.getNat?)
  | [.str "primary-window", slot, start, stop] =>
    return .observeWindow (← slot.getNat?) (← decodeWord fuel start) (← decodeWord fuel stop)
  | _ => throw "unknown shared call argument"

private def decodeReturnField (fuel : Nat) (value : Json) : Except String (Nat × Expr) := do
  match (← value.getArr?).toList with
  | [offset, value] =>
    let offset ← offset.getNat?
    if offset == 0 || offset >= 8 then throw "tagged return field is outside its payload"
    return (offset, ← decodeWord fuel value)
  | _ => throw "invalid tagged return field"

def decodeCommand : Nat → Json → Except String Command
  | 0, _ => .error "command exceeds the model depth limit"
  | fuel + 1, .arr fields => do
    match fields.toList with
    | [.str "skip"] => return .skip
    | [.str "reject-tag"] => return .rejectTag
    | [.str "assign", slot, value] => return .assign (← slot.getNat?) (← decodeWord fuel value)
    | [.str "store", index, value] => return .store (← decodeWord fuel index) (← decodeWord fuel value)
    | [.str "seq", first, second] =>
      return .seq (← decodeCommand fuel first) (← decodeCommand fuel second)
    | [.str "branch", test, yes, no] =>
      return .branch (← decodeTest fuel test) (← decodeCommand fuel yes) (← decodeCommand fuel no)
    | [.str "loop", id, test, body] =>
      return .loop (← id.getNat?) (← decodeTest fuel test) (← decodeCommand fuel body)
    | [.str "return", value] => return .ret (← decodeWord fuel value)
    | [.str "return-tag", tag, .arr fields] =>
      let fields ← fields.toList.mapM (decodeReturnField fuel)
      if ((fields.map Prod.fst).eraseDups).length != fields.length then
        throw "duplicate tagged return field"
      return .retTagged (← decodeLiteral tag) fields
    | [.str "forward-tag", slot] => return .retForward (← slot.getNat?)
    | [.str "call", target, .arr args, callee] =>
      return .call (← target.getNat?) (← args.toList.mapM (decodeWord fuel)) (← decodeCommand fuel callee)
    | [.str "view-call", target, start, stop, .arr args, callee] =>
      return .viewCall (← target.getNat?) (← decodeWord fuel start) (← decodeWord fuel stop)
        (← args.toList.mapM (decodeWord fuel)) (← decodeCommand fuel callee)
    | [.str "read-call", target, .arr args, callee] =>
      return .readCall (← target.getNat?) false (← args.toList.mapM (decodeReadArgument fuel)) (← decodeCommand fuel callee)
    | [.str "tag-call", target, .arr args, callee] =>
      return .readCall (← target.getNat?) true (← args.toList.mapM (decodeReadArgument fuel)) (← decodeCommand fuel callee)
    | _ => throw "unknown command"
  | _, _ => .error "expected a command"

def decodeSite (row : Json) : Except String ObligationSite := do
  match (← row.getArr?).toList with
  | [.arr children, kind] =>
    let path ← children.toList.mapM fun child => do
      let child ← child.getNat?
      if child < 2 then pure child else throw "invalid branch in obligation site"
    let root ← match ← kind.getNat? with
      | 0 => pure .entry
      | 1 => pure .loopBackedge
      | 2 => pure .loopExit
      | 3 => pure .callee
      | _ => throw "unknown obligation site kind"
    return (path, root)
  | _ => throw "expected an obligation site"

def recordedSites (body : Command) : List ObligationSite :=
  ([], .entry) :: commandSites true [] body

def checkSites (body : Command) (sites : List ObligationSite) : Except String Command :=
  if sites = recordedSites body then .ok body
  else .error "recorded obligation sites differ from the independent structural traversal"

theorem checkSites_sound (body observed : Command) (sites : List ObligationSite)
    (accepted : checkSites body sites = .ok observed) :
    body = observed ∧ sites = recordedSites observed := by
  unfold checkSites at accepted
  split at accepted
  next agrees =>
    cases accepted
    exact ⟨rfl, agrees⟩
  next => contradiction

def readPlan (wire : String) : Except String Command := do
  if wire.utf8ByteSize > 1024 * 1024 then throw "sequential model exceeds the size limit"
  match wire.splitOn "\n" with
  | ["truss-sequential-model-v1", payload, ""] =>
    match (← (← Json.parse payload).getArr?).toList with
    | [encoded, .arr sites] =>
      let body ← decodeCommand 160 encoded
      checkSites body (← sites.toList.mapM decodeSite)
    | _ => throw "expected a command and obligation sites"
  | _ => throw "invalid sequential model wire header or framing"

def checkClearSpan (body : Command) : Except String Unit :=
  if body = Examples.clearSpan then .ok ()
  else .error "source executable differs from the audited shifted fill"

theorem checkClearSpan_sound (body : Command) (accepted : checkClearSpan body = .ok ()) :
    body = Examples.clearSpan := by
  unfold checkClearSpan at accepted
  split at accepted
  next agrees => exact agrees
  next => contradiction

def checkFingerprint (body : Command) : Except String Unit :=
  if body = Fingerprint.body then .ok ()
  else .error "source executable differs from the audited byte fingerprint"

theorem checkFingerprint_sound (body : Command) (accepted : checkFingerprint body = .ok ()) :
    body = Fingerprint.body := by
  unfold checkFingerprint at accepted
  split at accepted
  next agrees => exact agrees
  next => contradiction

def checkReadViews (body : Command) : Except String Unit :=
  if body = ReadViews.inspect then .ok ()
  else .error "source executable differs from the audited shared-view fixture"

theorem checkReadViews_sound (body : Command) (accepted : checkReadViews body = .ok ()) :
    body = ReadViews.inspect := by
  unfold checkReadViews at accepted
  split at accepted
  next agrees => exact agrees
  next => contradiction

def checkPublication (body : Command) : Except String Unit :=
  if body = ReadViews.publishVacancy then .ok ()
  else .error "source executable differs from the audited vacancy store"

theorem checkPublication_sound (body : Command) (accepted : checkPublication body = .ok ()) :
    body = ReadViews.publishVacancy := by
  unfold checkPublication at accepted
  split at accepted
  next agrees => exact agrees
  next => contradiction

def checkPrefixLoop (body : Command) : Except String Unit :=
  if body = Portable.prefixUpdate 2 0 (.local 1) then .ok ()
  else .error "source executable differs from the audited ranked prefix loop"

theorem checkPrefixLoop_sound (body : Command) (accepted : checkPrefixLoop body = .ok ()) :
    body = Portable.prefixUpdate 2 0 (.local 1) := by
  unfold checkPrefixLoop at accepted
  split at accepted
  next agrees => exact agrees
  next => contradiction

def shiftedStore : Command :=
  .seq (.viewCall 4 (.local 0) (.local 1) [.local 3, .local 2] (Portable.replaceCommand 1 1 0 2))
    (.ret (.local 4))

def checkShiftedStore (body : Command) : Except String Unit :=
  if body = shiftedStore then .ok ()
  else .error "source executable differs from the audited shifted store"

theorem checkShiftedStore_sound (body : Command) (accepted : checkShiftedStore body = .ok ()) :
    body = shiftedStore := by
  unfold checkShiftedStore at accepted
  split at accepted
  next agrees => exact agrees
  next => contradiction

example : recordedSites Examples.clearSpan =
    [([], .entry), ([0], .callee), ([0, 0, 0, 1, 0, 0], .callee),
      ([0, 1, 0, 0], .loopBackedge), ([0, 1, 0, 0], .loopExit)] := rfl

example : checkSites Examples.clearSpan [([], .entry)] =
    .error "recorded obligation sites differ from the independent structural traversal" := rfl

example : checkClearSpan .skip = .error "source executable differs from the audited shifted fill" := rfl

end Truss.Compositional.ModelWire

def main (args : List String) : IO UInt32 := do
  let selection := match args with
    | [file] => some ("", file)
    | [profile, file] => some (profile, file)
    | _ => none
  let some (profile, file) := selection |
    IO.eprintln "usage: SequentialModelWire [--clear-span | --fingerprint | --read-views | --publish-vacancy | --portable-prefix-loop | --portable-shifted-store] <model-plan>"
    return 2
  let wire ← IO.FS.readFile file
  let checked : Except String Nat := do
    let body ← Truss.Compositional.ModelWire.readPlan wire
    match profile with
    | "" => pure ()
    | "--clear-span" => Truss.Compositional.ModelWire.checkClearSpan body
    | "--fingerprint" => Truss.Compositional.ModelWire.checkFingerprint body
    | "--read-views" => Truss.Compositional.ModelWire.checkReadViews body
    | "--publish-vacancy" => Truss.Compositional.ModelWire.checkPublication body
    | "--portable-prefix-loop" => Truss.Compositional.ModelWire.checkPrefixLoop body
    | "--portable-shifted-store" => Truss.Compositional.ModelWire.checkShiftedStore body
    | _ => throw "unknown sequential model profile"
    let count := (Truss.Compositional.ModelWire.recordedSites body).length
    return count
  match checked with
  | .error why => IO.eprintln why; return 1
  | .ok count =>
    IO.println s!"checked truss-sequential-model-v1 executable with {count} structural obligation sites"
    if profile == "--clear-span" then IO.println "matched the audited shifted fill executable"
    if profile == "--fingerprint" then IO.println "matched the audited byte fingerprint executable"
    if profile == "--read-views" then IO.println "matched the audited shared-view executable"
    if profile == "--publish-vacancy" then IO.println "matched the audited vacancy store executable"
    if profile == "--portable-prefix-loop" then IO.println "matched the audited ranked prefix loop executable"
    if profile == "--portable-shifted-store" then IO.println "matched the audited shifted store executable"
    return 0
