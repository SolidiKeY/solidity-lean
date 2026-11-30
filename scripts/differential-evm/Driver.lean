import Solidity.Evm.MachineV3
import Lean

open Lean Solidity.Evm

private def getString (j : Json) (key : String) : Except String String :=
  j.getObjValAs? String key

private def natString (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => if n < W then .ok n else .error "word exceeds uint256"
  | none => .error "invalid decimal word"

private def parseInstr (all : Array Json) (index : Nat) (j : Json) : Except String InstrV3 := do
  let op ← getString j "op"
  match op with
  | "PUSH" => return .base (.push (.val (wmod (← natString (← getString j "value")))))
  | "ADD" => return .base .add
  | "MUL" => return .base .mul
  | "EXP" => return .base .exp
  | "SUB" => return .base .sub
  | "DIV" => return .base .div
  | "SDIV" => return .base .sdiv
  | "MOD" => return .base .mod
  | "SMOD" => return .base .smod
  | "LT" => return .base .lt
  | "GT" => return .base .gt
  | "SLT" => return .base .slt
  | "SGT" => return .base .sgt
  | "EQ" => return .base .eq
  | "AND" => return .base .and
  | "OR" => return .base .or
  | "XOR" => return .base .xor
  | "NOT" => return .base .not
  | "ISZERO" => return .base .iszero
  | "SHL" => return .base .shl
  | "SHR" => return .base .shr
  | "SAR" => return .base .sar
  | "POP" => return .base .pop
  | "BYTE" => return .byte
  | "SIGNEXTEND" => return .signextend
  | "MLOAD" => return .mload
  | "MSTORE" => return .mstore
  | "MSTORE8" => return .mstore8
  | "CALLDATALOAD" => return .calldataload
  | "CALLDATASIZE" => return .calldatasize
  | "CALLDATACOPY" => return .calldatacopy
  | "STOP" => return .stop
  | "RETURN" => return .ret
  | "REVERT" => return .revert
  | "JUMPDEST" => return .base (.jump 0)
  | "JUMP" | "JUMPI" =>
    let target ← getString j "target"
    let some dest := (all.toList.findIdx? fun x => (getString x "label").toOption == some target)
      | throw "unresolved target"
    if dest ≤ index then throw "only forward jumps are supported"
    if (getString all[dest]! "op").toOption != some "JUMPDEST" then throw "target is not JUMPDEST"
    let skip := dest - index - 1
    return .base (if op == "JUMP" then .jump skip else .jumpi skip)
  | _ => throw s!"unsupported opcode: {op}"

private def hexDigit (c : Char) : Except String Nat :=
  if '0' ≤ c ∧ c ≤ '9' then .ok (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then .ok (c.toNat - 'a'.toNat + 10)
  else .error "invalid lowercase hexadecimal"

private def parseHex : List Char → Except String (List UInt8)
  | [] => .ok []
  | a :: b :: rest => do
    let x ← hexDigit a
    let y ← hexDigit b
    return UInt8.ofNat (x * 16 + y) :: (← parseHex rest)
  | _ => .error "odd hex length"

private def hex (bs : List UInt8) : String :=
  let digits := "0123456789abcdef".toList
  String.mk (bs.flatMap fun b => [digits[b.toNat / 16]!, digits[b.toNat % 16]!])

private def observe (status : String) (m : MachineV3) (data : List UInt8) : Json :=
  Json.mkObj [
    ("status", toJson status),
    ("stack", toJson (m.base.stack.map fun w => match w with
      | .val n => toString n.val
      | .slot _ => "symbolic-slot")),
    ("memory", toJson (hex ((memoryReadV3 m.base.mem 0 256).getD []))),
    ("returnData", toJson (hex data))]

private def window (offset length : Nat) : Except String Unit :=
  if length ≤ 256 ∧ (length = 0 ∨ offset + length ≤ 256) then .ok ()
  else .error "memory window exceeds observation bound"

private def admitStep (i : InstrV3) (m : MachineV3) : Except String Unit := do
  match i, m.base.stack with
  | .mload, .val o :: _ => window o.val 32
  | .mstore, .val o :: _ => window o.val 32
  | .mstore8, .val o :: _ => window o.val 1
  | .calldatacopy, .val d :: _ :: .val n :: _ => window d.val n.val
  | .ret, .val o :: .val n :: _ => window o.val n.val
  | .revert, .val o :: .val n :: _ => window o.val n.val
  | .base .exp, .val _ :: .val exponent :: _ =>
    if exponent.val ≤ 8 then pure () else throw "exponent bound exceeded"
  | _, _ => pure ()

private def boundedExec : List InstrV3 → Nat → MachineV3 → Except String OutV3
  | [], skip, m => .ok (.ok m skip)
  | _ :: code, skip + 1, m => boundedExec code skip m
  | i :: code, 0, m => do
    admitStep i m
    match i.step m with
    | .ok m' skip => boundedExec code skip m'
    | out => return out

private def execute (record : Json) : Except String Json := do
  let schema ← record.getObjValAs? Nat "schema"
  if schema != 1 then throw "unsupported schema"
  let wire ← record.getObjValAs? (Array Json) "instructions"
  if wire.size > 512 then throw "instruction bound exceeded"
  let data ← getString record "calldata"
  if data.length > 512 then throw "calldata bound exceeded"
  let calldata ← parseHex data.toList
  let code ← wire.toList.zipIdx |>.mapM fun (j, i) => parseInstr wire i j
  let m : MachineV3 := { base := Machine.init, calldata := calldata }
  match ← boundedExec code 0 m with
  | .ok m _ => return observe "success" m []
  | .halt reverted m data => return observe (if reverted then "revert" else "success") m data
  | .fault m => return observe "fault" m []

/-- JSONL protocol: a driver failure is a refusal, never an agreement. -/
def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let result := do execute (← Json.parse line)
    let json := match result with
      | .ok j => j
      | .error reason => Json.mkObj [("refusal", toJson reason)]
    output.putStrLn json.compress
