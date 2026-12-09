import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlRevertCompose

/-! Payload and capture controls. These kernel proofs concern the intrinsic
model, not external EVM execution or the actual production lowering endpoint. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Simulation.ControlRevertCompose
open Solidity.Source
open Solidity.Correctness.Lowering.Total.Pipeline.Simulation
open Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlRevertCompose

/-- `revert("m")`: a retained ABI reason agrees exactly, with no bound needed
when the same Source encoding is used on both sides. -/
theorem reason_payload (bs : Roadmap.Bytes) :
    ControlAbrupt.Agree.HaltAgrees (errorData bs) (THalt.ofData (errorData bs)) :=
  (payload_iff _ _).2 rfl

/-- `revert E(a,b)`: selector then encoded arguments, including empty data. -/
theorem custom_payload (sel data : Roadmap.Bytes) :
    ControlAbrupt.Agree.HaltAgrees (sel ++ data) (THalt.ofData (sel ++ data)) :=
  (payload_iff _ _).2 rfl

/-- `revertRaw(m)`: exact bytes, including an empty buffer. -/
theorem raw_payload (bs : Roadmap.Bytes) :
    ControlAbrupt.Agree.HaltAgrees bs (THalt.ofData bs) := (payload_iff _ _).2 rfl

/-- `revert E(a,b)`: reversing selector/data is observably different. -/
theorem swapped_parts : ¬ ControlAbrupt.Agree.HaltAgrees [1, 2, 3]
    (THalt.ofData [3, 1, 2]) := by
  rw [payload_iff]
  decide

/-- `revertRaw(m)`: one changed byte separates the executions. -/
theorem changed_byte : ¬ ControlAbrupt.Agree.HaltAgrees [1, 2]
    (THalt.ofData [1, 3]) := by
  rw [payload_iff]
  decide

/-- `revert("m")`: the existing payload-loss witness remains applicable. -/
theorem reason_loss (bs : Roadmap.Bytes) :
    ¬ ControlAbrupt.Agree.HaltAgrees (errorData bs) .revert :=
  ControlAbrupt.Agree.requireMsg_unretained bs

/-- `revert E(a,b)`: the existing custom-error payload-loss witness remains. -/
theorem custom_loss (sel data : Roadmap.Bytes) (hs : sel ≠ []) :
    ¬ ControlAbrupt.Agree.HaltAgrees (sel ++ data) .revert :=
  ControlAbrupt.Agree.revertErr_unretained sel data hs

section Runs
variable {E : Env} {Γ : RCtx} (G : Glob E) (F : Fr) (n : Nat) (x : EMState E Γ)
variable {C : Contract} {Δ : Ctx} (s : State C Δ)

/-- `revert("m")`: the real Source literal run and a target capture followed
by the exact retained payload, with both returned states explicit. -/
theorem literal_reason (bs : Roadmap.Bytes) :
    (evalBuiltin G F (n + 3) .revert (.cons (.str bs) .nil) (.tuple [])).run x =
        (.error (.revert (errorData bs)), x) ∧
    Prog.run s (.cons (.block .nil) (.cons (.revertData [.bytes (errorData bs)]) .nil)) =
        .error (THalt.ofData (errorData bs)) ∧
    ControlAbrupt.Agree.HaltAgrees (errorData bs) (THalt.ofData (errorData bs)) := by
  have run := reason G F n none true (.block .nil) [.bytes (errorData bs)] s
    ⟨s, List.prefix_refl _⟩ rfl (.str bs) (x := x) (x₁ := x) (x₂ := x)
    (bs := bs) [errorData bs] rfl rfl rfl
  exact ⟨run.1, by simpa using run.2.1, reason_payload bs⟩

/-- `revert E(a,b)`: a successful capture reads selector before argument data. -/
theorem ordered_capture (sel data : Roadmap.Bytes) :
    Prog.run s (.cons (.block .nil)
      (.cons (.revertData [.bytes sel, .bytes data]) .nil)) =
        .error (THalt.ofData (sel ++ data)) := by
  have h := capture_data (.block .nil) [.bytes sel, .bytes data] s
    ⟨s, List.prefix_refl _⟩ rfl [sel, data] rfl
  simpa using h

/-- `revertRaw(m)`: raw data is not wrapped as `Error(m)`. -/
theorem wrapped_raw_mismatch : ¬ ControlAbrupt.Agree.HaltAgrees []
    (THalt.ofData (errorData [])) := by
  rw [payload_iff]
  decide
/-- `revert E()`: actual Source and captured target runs with selector only. -/
theorem nullary_custom {R : List STy} {M : Bool} {k : SCtx}
    (er : Decl) (hp : er.paramTys E = some []) (l : Locals E.layout Γ)
    (lo : Locals E.layout []) (st : St E) :
    (execS G F (n + 2) 0 none (.revertError er hp .nil : RStmt E R M k Γ Γ) l).run (lo, st) =
        (.error (.revert (G.selector (sigOf E.layout er.name []))), (lo, st)) ∧
    Prog.run s (.cons (.block .nil)
      (.cons (.revertData [.bytes (G.selector (sigOf E.layout er.name []))]) .nil)) =
        .error (THalt.ofData (G.selector (sigOf E.layout er.name []))) := by
  have run := custom G F (n + 1) none true (.block .nil)
    [.bytes (G.selector (sigOf E.layout er.name []))] s ⟨s, List.prefix_refl _⟩ rfl
    (R := R) (M := M) (k := k) 0 none er hp .nil l l lo
    (st := st) (st₁ := st) (x₂ := (lo, st)) (vs := .nil) (data := [])
    [G.selector (sigOf E.layout er.name [])] rfl rfl rfl
  exact ⟨by simpa using run.1, by simpa using run.2.1⟩

/-- `revertRaw(m)`: instantiate composition at an arbitrary successful heap
read; a target raw buffer uses those bytes without transformation. -/
theorem raw_run {R : List STy} {M : Bool} {k : SCtx}
    (i : Source.Idx Γ (.bytes .memory)) (l : Locals E.layout Γ)
    {q : (STy.bytes .memory).loc? = some .memory} {a : Nat}
    (x₀ x₁ : EMState E []) (bs : Roadmap.Bytes) (hl : l.get i = .memRef q a)
    (hb : (heapBytes a : EM E [] _).run x₀ = (.ok bs, x₁)) :
    (execS G F (n + 1) 0 none (.rethrow i : RStmt E R M k Γ Γ) l).run x₀ =
        (.error (.revert bs), x₁) ∧
    Prog.run s (.cons (.block .nil) (.cons (.revertData [.bytes bs]) .nil)) =
        .error (THalt.ofData bs) := by
  have run := rethrow G F n none true (.block .nil) [.bytes bs] s
    ⟨s, List.prefix_refl _⟩ rfl (R := R) (M := M) (k := k) 0 none i l [bs] hl hb rfl
  exact ⟨run.1, by simpa using run.2.1⟩

/-- `assume(false); revertRaw(m)`: failed capture exhausts, never diverges. -/
theorem failed_capture (d : List (RevPart C Δ)) :
    Prog.run s (.cons .assumeFalse (.cons (.revertData d) .nil)) = .error .exhausted :=
  capture_failed .assumeFalse d s .exhausted rfl

/-- `revertRaw(m)`: every failed part read after capture is returned unchanged. -/
theorem failed_encoding (d : List (RevPart C Δ)) (e : THalt)
    (hd : d.mapM (·.evalT s) = .error e) :
    Prog.run s (.cons (.block .nil) (.cons (.revertData d) .nil)) = .error e :=
  capture_encoding_failed (.block .nil) d s ⟨s, List.prefix_refl _⟩ rfl e hd
/-- `revertRaw(a); revertRaw(b);`: an early capture halt keeps its own payload. -/
theorem early_capture_payload :
    Prog.run s (.cons (.revertData [.bytes [7]]) (.cons (.revertData [.bytes [9]]) .nil)) =
      .error (THalt.ofData [7]) :=
  target_failure (.revertData [.bytes [7]]) [.bytes [9]] s (THalt.ofData [7]) (.inl rfl)

end Runs
end Solidity.Examples.Lowering.Total.Pipeline.Simulation.ControlRevertCompose
