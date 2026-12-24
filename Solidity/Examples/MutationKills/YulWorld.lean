import Solidity.Yul.World.ByteMemory
import Solidity.Yul.World.CallBuiltin
import Solidity.Yul.World.CreationFrames
import Solidity.Yul.World.LogBuiltin
import Solidity.Yul.World.ReturndataBuiltin
import Solidity.Yul.World.TerminalBuiltin

/-!
# Mutation kills: Yul calls, creation and logs

Each theorem is a law of a definition of `Yul/World/` that fails under a small mutant of
that definition, although the modules using the definition still checked under it (for
`port_acceptOutput_iff`, once one proof script was repaired).  The docstrings name the
change; only the one for `observeYul_exact` changes two definitions.  A leaf's `none` means
that the leaf does not handle the builtin, not an EVM verdict.
Protocol: `docs/audits/direction-tools/mutation-run/`.
-/

namespace Solidity.Examples.MutationKills.YulWorld
open Solidity.Source Solidity.Yul.World
open Solidity.Roadmap (Address Word Bytes Outcome Fixed Event)
variable {D : Layout} {L T : Address → Solidity.Source.SPath → STy} {Memory : Type}

/-- The call leaf runs `call`, `staticcall` and `delegatecall` only.
Mutant: `create` runs as a call. -/
theorem callBuiltin_other {a : Nat} (b : Yul.Builtin a 1)
    (h : b.name ∉ ["call", "staticcall", "delegatecall"]) (port : BytePort Memory)
    (invoke : WorldPort D L T) (before : AdapterRules.Configuration Memory D L T)
    (parent : CallFrame) (args : Fin a → Word) :
    callBuiltin b port invoke before parent args = none := by
  cases b <;> first | rfl | exact absurd (by decide) h

/-- The log leaf handles `log0` to `log4` only.  Mutant: `sstore` appends a log. -/
theorem logBuiltin_other {a : Nat} (b : Yul.Builtin a 0)
    (h : b.name ∉ ["log0", "log1", "log2", "log3", "log4"]) (port : BytePort Memory)
    (entry : ObservedEffects D L T) (memory : Memory) (frame : CallFrame) (args : Fin a → Word) :
    logBuiltin b port entry memory frame args = none := by
  cases b <;> first | rfl | exact absurd (by decide) h

/-- The return-data leaf handles `returndatasize` and `returndatacopy` only.
Mutant: `msize` answers zero. -/
theorem returndataBuiltin_other {a r : Nat} (b : Yul.Builtin a r)
    (h : b.name ∉ ["returndatasize", "returndatacopy"]) (port : BytePort Memory)
    (before : AdapterRules.Configuration Memory D L T) (args : Fin a → Word) :
    returndataBuiltin b port before args = none := by
  cases b <;> first | rfl | exact absurd (by decide) h

/-- The terminal leaf handles `stop`, `return` and `revert` only.
Mutant: `selfdestruct` succeeds with no data. -/
theorem terminalBuiltin_other {a : Nat} (b : Yul.Builtin a 0)
    (h : b.name ∉ ["stop", "return", "revert"]) (port : BytePort Memory) (memory : Memory)
    (args : Fin a → Word) : terminalBuiltin b port memory args = none := by
  cases b <;> first | rfl | exact absurd (by decide) h

/-- A constructor runs in a frame that may write state (EIP-214: creation inside a static
frame fails before there is a constructor frame).  Mutant: the constructor frame is static. -/
theorem constructorFrame_not_static (entry : ExecState D L T) (parent : CallFrame)
    (allocated : Address) (value : Word) :
    (constructorFrame entry parent allocated value).static = false := rfl

/-- The output window of a call is accepted exactly when it ends inside the address space;
a window ending at its last byte is accepted.  Mutant: that last window is refused. -/
theorem port_acceptOutput_iff (memory : Backend.Environment.Memory) (offset size : Word) :
    TargetMemory.port.acceptOutput memory offset size = true ↔
      offset.val + size.val ≤ 2 ^ 256 := decide_eq_true_iff

/-- `observeYul` keeps the emitter, the topics and the data of a log.
Mutant: `observeYul` and `observeEmit` both drop the data. -/
theorem observeYul_exact (log : Log) : observeYul log = .log log := rfl

/-- Outside a static frame `appendLog` puts the log at the end of the trace.
Mutant: at its start. -/
theorem appendLog_exact (trace : List Observation) (log : Log) :
    appendLog false trace log = some (trace ++ [.log log]) := rfl

/-- The interaction events of a trace of events are those events, in order.
Mutant: `interactionEvents` is always empty. -/
theorem interactionEvents_map (events : List Event) :
    interactionEvents (events.map .event) = events := by
  induction events with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons, interactionEvents, ih]

/-- `CREATE` derives the address from the nonce it is given, which `addressedCreation` reads
before the increment.  Mutant: from that nonce plus one. -/
theorem createAddress_nonce (F : Fixed) (sender : Address) (nonce : Fin (2 ^ 64)) :
    createAddress F sender nonce = F.createAddress sender nonce := rfl

end Solidity.Examples.MutationKills.YulWorld

/-- info: 'Solidity.Examples.MutationKills.YulWorld.callBuiltin_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.YulWorld.callBuiltin_other
/-- info: 'Solidity.Examples.MutationKills.YulWorld.logBuiltin_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.YulWorld.logBuiltin_other
/-- info: 'Solidity.Examples.MutationKills.YulWorld.returndataBuiltin_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.YulWorld.returndataBuiltin_other
/-- info: 'Solidity.Examples.MutationKills.YulWorld.terminalBuiltin_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.YulWorld.terminalBuiltin_other
/-- info: 'Solidity.Examples.MutationKills.YulWorld.constructorFrame_not_static' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.YulWorld.constructorFrame_not_static
/-- info: 'Solidity.Examples.MutationKills.YulWorld.port_acceptOutput_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.YulWorld.port_acceptOutput_iff
/-- info: 'Solidity.Examples.MutationKills.YulWorld.observeYul_exact' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.YulWorld.observeYul_exact
/-- info: 'Solidity.Examples.MutationKills.YulWorld.appendLog_exact' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.YulWorld.appendLog_exact
/-- info: 'Solidity.Examples.MutationKills.YulWorld.interactionEvents_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.YulWorld.interactionEvents_map
/-- info: 'Solidity.Examples.MutationKills.YulWorld.createAddress_nonce' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.YulWorld.createAddress_nonce
