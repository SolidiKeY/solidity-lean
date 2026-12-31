import Solidity.Yul.Builtins
import Solidity.Yul.World.AdapterRules
/-! CALL-family operand binding passes a fresh return-data buffer to the world port. The producer
owes reachable code, account, context, static and world adequacy. Call completion retains the
outcome on copy refusal, which still needs the enclosing physical/source-fault rollback adapter. -/
namespace Solidity.Yul.World
open Solidity.Source
open Solidity.Roadmap (Address Word)
variable {D : Layout} {L T : Address → Solidity.Source.SPath → STy} {Memory : Type}
/-- CALL-family operands address the low 160 bits, not a cleaned source local. -/
def calleeAddress (word : Word) : Address :=
  ⟨word.val % 2^160, Nat.mod_lt _ (by decide)⟩

/-- Child entry preserves execution and observations, with an empty return-data buffer. -/
def freshCallEntry (entry : ObservedEffects D L T) : ObservedEffects D L T :=
  ⟨freshChild entry.effects, entry.trace, entry.logs_eq⟩

def callBuiltin {a : Nat} (builtin : Solidity.Yul.Builtin a 1)
    (port : BytePort Memory) (invoke : WorldPort D L T)
    (before : AdapterRules.Configuration Memory D L T) (parent : CallFrame)
    (args : Fin a → Word) : Option (CompletedCall Memory D L T) :=
  let run := callAdapter port (invoke ∘ freshCallEntry) before.observed before.memory parent
  let withoutValue := fun kind (args : Fin 6 → Word) =>
    run kind (calleeAddress (args 1)) (args 0) (toWord 0) (args 2) (args 3) (args 4) (args 5)
  match builtin with
  | .call => run .call (calleeAddress (args 1)) (args 0) (args 2) (args 3) (args 4) (args 5) (args 6)
  | .staticcall => withoutValue .staticcall args
  | .delegatecall => withoutValue .delegatecall args
  | _ => none

/-- Optional normal view, not a discarded call completion or fault classifier. -/
def callContinuation (result : CompletedCall Memory D L T) :
    Option (Vector Word 1 × AdapterRules.Configuration Memory D L T) :=
  result.copiedMemory.map (fun memory => (#v[callFlag result.outcome],⟨result.observed,memory⟩))

theorem calleeAddress_value (word : Word) : (calleeAddress word).val = word.val % 2^160 := rfl
theorem callContinuation_copied (result : CompletedCall Memory D L T) (memory : Memory)
    (copied : result.copiedMemory = some memory) :
    callContinuation result = some (#v[callFlag result.outcome],⟨result.observed,memory⟩) := by simp only [callContinuation, copied, Option.map_some]
theorem callContinuation_refused (result : CompletedCall Memory D L T) (refused : result.copiedMemory = none) :
    callContinuation result = none := by simp only [callContinuation, refused, Option.map_none]
theorem callBuiltin_static_value (port : BytePort Memory) (invoke : WorldPort D L T)
    (before : AdapterRules.Configuration Memory D L T) (parent : CallFrame)
    (args : Fin 7 → Word) (static : parent.static = true) (value : (args 2).val ≠ 0) :
    callBuiltin .call port invoke before parent args = none :=
  callAdapter_static_value_refusal port (invoke ∘ freshCallEntry) before.observed before.memory parent
    (calleeAddress (args 1)) (args 0) (args 2) (args 3) (args 4) (args 5) (args 6) static value
theorem call_binding (port : BytePort Memory) (invoke : WorldPort D L T)
    (before : AdapterRules.Configuration Memory D L T) (parent : CallFrame) (args : Fin 7 → Word) :
    callBuiltin .call port invoke before parent args =
      callAdapter port (invoke ∘ freshCallEntry) before.observed before.memory parent
      .call (calleeAddress (args 1)) (args 0) (args 2) (args 3) (args 4) (args 5) (args 6) := rfl

theorem staticcall_binding (port : BytePort Memory) (invoke : WorldPort D L T)
    (before : AdapterRules.Configuration Memory D L T) (parent : CallFrame) (args : Fin 6 → Word) :
    callBuiltin .staticcall port invoke before parent args =
      callAdapter port (invoke ∘ freshCallEntry) before.observed before.memory parent
      .staticcall (calleeAddress (args 1)) (args 0) (toWord 0) (args 2) (args 3) (args 4) (args 5) := rfl

theorem delegatecall_binding (port : BytePort Memory) (invoke : WorldPort D L T)
    (before : AdapterRules.Configuration Memory D L T) (parent : CallFrame) (args : Fin 6 → Word) :
    callBuiltin .delegatecall port invoke before parent args =
      callAdapter port (invoke ∘ freshCallEntry) before.observed before.memory parent
      .delegatecall (calleeAddress (args 1)) (args 0) (toWord 0) (args 2) (args 3) (args 4) (args 5) := rfl
end Solidity.Yul.World
