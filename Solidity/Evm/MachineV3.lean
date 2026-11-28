import Solidity.Evm.MachineV2

/-!
# Additive byte and calldata instructions for differential execution

V3 delegates existing instructions to `Instr.step`; V1/V2 are unchanged.
Memory remains the existing word-cell function, with byte addresses for the
new memory operations. Bytes within a word are big-endian. Calldata is immutable
and reads beyond it yield zero. Exit outcomes retain the final internal stack
and memory even on REVERT, for testing; this is not transaction rollback state.
No gas, stack limit, call execution or bytecode decoder is added. Relative jumps
are the existing structured forward jumps; the harness assembles their targets.
-/
namespace Solidity.Evm

/-- One byte in the existing word-cell memory; symbolic slots have no bytes. -/
def memoryByteV3 (mem : Nat → Word) (address : Nat) : Option UInt8 :=
  match mem (address / 32) with
  | .val w => some (UInt8.ofNat (w.val / 256 ^ (31 - address % 32)))
  | .slot _ => none

/-- A byte-addressed window without expansion or gas accounting. -/
def memoryReadV3 (mem : Nat → Word) (address : Nat) : Nat → Option (List UInt8)
  | 0 => some []
  | n + 1 => do
    let b ← memoryByteV3 mem address
    let bs ← memoryReadV3 mem (address + 1) n
    return b :: bs

/-- Write one byte, preserving the other 31 bytes of its cell. -/
def memoryWriteByteV3 (mem : Nat → Word) (address : Nat) (b : UInt8) :
    Option (Nat → Word) := do
  let .val w := mem (address / 32) | none
  let scale := 256 ^ (31 - address % 32)
  let old := (w.val / scale) % 256
  return upd mem (address / 32) (.val (wmod (w.val - old * scale + b.toNat * scale)))

/-- Write a byte sequence, including unaligned windows. -/
def memoryWriteV3 (mem : Nat → Word) (address : Nat) : List UInt8 → Option (Nat → Word)
  | [] => some mem
  | b :: bs => do
    let mem' ← memoryWriteByteV3 mem address b
    memoryWriteV3 mem' (address + 1) bs

/-- EVM BYTE, most significant byte first; indexes at least 32 yield zero. -/
def byteWordV3 (index value : Fin W) : Fin W :=
  wmod (if index.val < 32 then (value.val / 256 ^ (31 - index.val)) % 256 else 0)

/-- EVM SIGNEXTEND from byte index; indexes at least 32 leave the word alone. -/
def signextendWordV3 (index value : Fin W) : Fin W :=
  if index.val < 32 then
    let width := 8 * (index.val + 1)
    let low := value.val % 2 ^ width
    wmod (if low < 2 ^ (width - 1) then low else W - 2 ^ width + low)
  else value

structure MachineV3 where
  base : Machine
  calldata : List UInt8 := []

/-- New instructions coexist with the unchanged V1 instruction type. -/
inductive InstrV3 where
  | base (i : Instr)
  | byte | signextend
  | mload | mstore | mstore8
  | calldataload | calldatasize | calldatacopy
  | stop | ret | revert

/-- Internal terminal observations retain machine state on both exits. -/
inductive OutV3 where
  | ok (m : MachineV3) (skip : Nat)
  | halt (reverted : Bool) (m : MachineV3) (data : List UInt8)
  | fault (m : MachineV3)

/-- Embed the exact result of a frozen instruction. -/
def OutV3.ofBase (m : MachineV3) : Out → OutV3
  | .ok b skip => .ok { m with base := b } skip
  | .revert => .halt true m []
  | .fault => .fault m

/-- Forget the added byte/calldata observation, retaining the V1 outcome. -/
def OutV3.forget : OutV3 → Out
  | .ok m skip => .ok m.base skip
  | .halt true _ _ => .revert
  | .halt false m _ => .ok m.base 0
  | .fault _ => .fault

theorem OutV3.forget_ofBase (m : MachineV3) (o : Out) :
    (OutV3.ofBase m o).forget = o := by cases o <;> rfl

private def nextV3 (m : MachineV3) (stack : List Word) : OutV3 :=
  .ok { m with base := { m.base with stack := stack } } 0

/-- Padded calldata window. Zero length never examines the source offset. -/
def calldataReadV3 (data : List UInt8) (offset length : Nat) : List UInt8 :=
  (List.range length).map fun i => data[offset + i]?.getD 0

/-- Execute one instruction. All arithmetic uses the frozen machine step. -/
def InstrV3.step : InstrV3 → MachineV3 → OutV3
  | .base i, m => OutV3.ofBase m (i.step m.base)
  | .byte, m => match m.base.stack with
    | .val i :: .val v :: st => nextV3 m (.val (byteWordV3 i v) :: st)
    | _ => .fault m
  | .signextend, m => match m.base.stack with
    | .val i :: .val v :: st => nextV3 m (.val (signextendWordV3 i v) :: st)
    | _ => .fault m
  | .mload, m => match m.base.stack with
    | .val o :: st => match memoryReadV3 m.base.mem o.val 32 with
      | some bs => nextV3 m (.val (bytesWord bs) :: st)
      | none => .fault m
    | _ => .fault m
  | .mstore, m => match m.base.stack with
    | .val o :: .val v :: st => match memoryWriteV3 m.base.mem o.val (wordBytes v) with
      | some mem => .ok { m with base := { m.base with mem := mem, stack := st } } 0
      | none => .fault m
    | _ => .fault m
  | .mstore8, m => match m.base.stack with
    | .val o :: .val v :: st => match memoryWriteByteV3 m.base.mem o.val (UInt8.ofNat v.val) with
      | some mem => .ok { m with base := { m.base with mem := mem, stack := st } } 0
      | none => .fault m
    | _ => .fault m
  | .calldataload, m => match m.base.stack with
    | .val o :: st => nextV3 m (.val (bytesWord (calldataReadV3 m.calldata o.val 32)) :: st)
    | _ => .fault m
  | .calldatasize, m => nextV3 m (.val (wmod m.calldata.length) :: m.base.stack)
  | .calldatacopy, m => match m.base.stack with
    | .val d :: .val o :: .val n :: st =>
      match memoryWriteV3 m.base.mem d.val (calldataReadV3 m.calldata o.val n.val) with
      | some mem => .ok { m with base := { m.base with mem := mem, stack := st } } 0
      | none => .fault m
    | _ => .fault m
  | .stop, m => .halt false m []
  | .ret, m => match m.base.stack with
    | .val o :: .val n :: st => match memoryReadV3 m.base.mem o.val n.val with
      | some data => .halt false { m with base := { m.base with stack := st } } data
      | none => .fault m
    | _ => .fault m
  | .revert, m => match m.base.stack with
    | .val o :: .val n :: st => match memoryReadV3 m.base.mem o.val n.val with
      | some data => .halt true { m with base := { m.base with stack := st } } data
      | none => .fault m
    | _ => .fault m

/-- Every embedded V1 step has exactly its original V1 result. -/
theorem InstrV3.base_step_preserved (i : Instr) (m : MachineV3) :
    ((InstrV3.base i).step m).forget = i.step m.base :=
  OutV3.forget_ofBase m (i.step m.base)

/-- Execute structured forward code; no loops or backward bytecode jumps. -/
def execV3 : List InstrV3 → Nat → MachineV3 → OutV3
  | [], skip, m => .ok m skip
  | _ :: code, skip + 1, m => execV3 code skip m
  | i :: code, 0, m => match i.step m with
    | .ok m' skip => execV3 code skip m'
    | .halt reverted m' data => .halt reverted m' data
    | .fault m' => .fault m'

end Solidity.Evm
