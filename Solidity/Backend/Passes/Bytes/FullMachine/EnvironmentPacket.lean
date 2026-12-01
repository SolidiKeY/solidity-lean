import Solidity.Backend.Passes.Bytes.FullMachine.EnvironmentInput
import Solidity.Backend.Selection.LiteralSelection

/-!
# Runtime environment packets from original intrinsic input

Compose existing intrinsic environment instructions under the unchanged core
simulation. Static keys determine code, while source encodings describe its
actual stack result. This establishes intrinsic operand provenance only, not
physical byte-entry initialization or a new global agreement interface.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.EnvironmentPacket

/-- Read in reverse order so runtime words retain the requested key order. -/
def code : List EnvKey → List Evm.Instr
  | [] => []
  | key :: keys => code keys ++ [Evm.envInstr key]

/-- Independent scalar coordinates for the original source environment values. -/
def values {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (keys : List EnvKey) : Scalar.Stack :=
  keys.map (fun key => Scalar.encodeValue .uint (source.envVal key))

/-- Execute the existing intrinsic read with exactly the scalar word encoding. -/
theorem read {C : Contract} {Γ : Ctx} {F : Evm.Frag Γ}
    {b L : Nat} {source : Solidity.State C Γ} {machine : Evm.Machine}
    (sim : Evm.Sim C L b F source machine) (key : EnvKey) :
    Evm.run [Evm.envInstr key] machine =
      .ok (machine.push (.val (Evm.wmod
        (Scalar.encodeValue .uint (source.envVal key)).toNat))) 0 := by
  obtain ⟨word, actual, encoded⟩ := EnvironmentInput.environment_word sim key
  have same : Evm.wmod (Scalar.encodeValue .uint (source.envVal key)).toNat = word := by
    rw [← encoded]
    exact Selection.literal_word_restore word
  rw [same]
  exact actual

/-- All fields except the stack are unchanged; no capacity or layout assumption
is added to this intrinsic execution theorem. -/
theorem run {C : Contract} {Γ : Ctx} {F : Evm.Frag Γ}
    {b L : Nat} {source : Solidity.State C Γ} {machine : Evm.Machine}
    (sim : Evm.Sim C L b F source machine) (keys : List EnvKey) :
    Evm.run (code keys) machine =
      .ok { machine with stack := Selection.irStack (values source keys) ++ machine.stack } 0 := by
  induction keys with
  | nil => rfl
  | cons key keys ih =>
    rw [code, Evm.run_append_ok ih]
    have next := read (Evm.SimL.stack sim
      (Selection.irStack (values source keys) ++ machine.stack)) key
    simpa only [values, List.map_cons, Selection.irStack, List.cons_append,
      Evm.Machine.push] using next

/-- The actual intrinsic packet determines its scalar words uniquely in both
directions, retaining any original stack suffix, including symbolic entries. -/
theorem run_iff {C : Contract} {Γ : Ctx} {F : Evm.Frag Γ}
    {b L : Nat} {source : Solidity.State C Γ} {machine : Evm.Machine}
    (sim : Evm.Sim C L b F source machine) (keys : List EnvKey) (words : Scalar.Stack) :
    Evm.run (code keys) machine =
      .ok { machine with stack := Selection.irStack words ++ machine.stack } 0 ↔
      words = values source keys := by
  constructor
  · intro actual
    have machines := (Evm.Out.ok.inj (actual.symm.trans (run sim keys))).1
    have stacks := congrArg Evm.Machine.stack machines
    exact Selection.irStack_injective (List.append_cancel_right stacks)
  · intro same
    rw [same]
    exact run sim keys

/-- Original compiler Input suffices for every finite packet of environment keys. -/
theorem input_run {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b L frame : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {source : Solidity.State C Γ} {machine : Evm.Machine}
    (input : r.Input L frame base source machine) (keys : List EnvKey) :
    Evm.run (code keys) machine =
      .ok { machine with stack := Selection.irStack (values source keys) ++ machine.stack } 0 :=
  run (EnvironmentInput.input_sim r input) keys

/-- Exact packet length; repeated keys and the empty packet are permitted. -/
theorem length {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (keys : List EnvKey) : (values source keys).length = keys.length :=
  List.length_map _

#print axioms run_iff
#print axioms read
#print axioms run
#print axioms input_run
#print axioms length

end Solidity.Backend.Passes.Bytes.FullMachine.V2.EnvironmentPacket
