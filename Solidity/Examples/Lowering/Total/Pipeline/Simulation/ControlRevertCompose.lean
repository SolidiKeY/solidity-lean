import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlRevertCompose

/-! Payload and capture controls. These kernel proofs concern the intrinsic
model, not external EVM execution or the actual production lowering endpoint. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Simulation.ControlRevertCompose
open Solidity.Source
open Solidity.Correctness.Lowering.Total.Pipeline.Simulation
open Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlRevertCompose
/-- A retained ABI reason agrees exactly, using the same Source encoding on both sides. -/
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
/-- Compose a real Source literal run and target capture with exact payload and returned states. -/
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
/-- Instantiate rethrow composition at any successful heap read and complete Source state. -/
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
section Failures
variable {E : Env} {Γ : RCtx} {C : Contract} {Δ : Ctx}
variable (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan) (ck : Bool)
variable (s : State C Δ) (d : List (RevPart C Δ)) (bs : Roadmap.Bytes)
variable {R : List STy} {M : Bool} {k : SCtx} {ps : List STy}
variable (nps : Nat) (ph : Option (Ph E)) (er : Decl) (hp : er.paramTys E = some ps)
variable (args : RConvArgs E Γ ps) (l l₁ : Locals E.layout Γ) (lo : Locals E.layout [])
variable {st st₁ : St E} {vs : Vals E.layout ps} {x x₁ x₂ : EMState E Γ} {z : EMState E []}
/-- Operand reverts retain their payload before the outer reason wrapper or later target reads. -/
theorem reason_operand_payload {τ : STy} (m : RExpr E Γ τ)
    (hm : (evalE G F (n + 1) m plan ck).run x = (.error (.revert bs), x₁)) :
    (evalBuiltin G F (n + 3) .revert (.cons m .nil) (.tuple []) plan ck).run x =
      (.error (.revert bs), x₁) ∧
    Prog.run s (.cons (.revertData [.bytes bs]) (.cons (.revertData [.bytes [9]]) .nil)) =
      .error (THalt.ofData bs) :=
  reason_operand_failure G F n plan ck (.revertData [.bytes bs]) [.bytes [9]] s m hm (.inl (by simp [Stmt.run, Stmt.runR, TRun.revertData, RevPart.evalT]))
/-- Argument failure can pair with a payload-read failure after a successful no-op capture. -/
theorem custom_operand_payload
    (ha : (evalConvArgs G F n args plan ck).run (l, st) = (.error (.revert bs), (l₁, st₁)))
    (hd : d.mapM (·.evalT s) = .error (THalt.ofData bs)) :
    (execS G F (n + 1) nps ph (.revertError er hp args : RStmt E R M k Γ Γ) l plan ck).run
      (lo, st) = (.error (.revert bs), (lo, st₁)) ∧
    Prog.run s (.cons (.block .nil) (.cons (.revertData d) .nil)) = .error (THalt.ofData bs) :=
  custom_operand_failure G F n plan ck (.block .nil) d s nps ph er hp args l l₁ lo ha
    (.inr ⟨⟨s, List.prefix_refl _⟩, rfl, hd⟩)
/-- Failed byte conversion keeps its exact returned state across a post-capture failure. -/
theorem reason_encoding_payload {τ : STy} (m : RExpr E Γ τ) {mv : RVal E.layout τ}
    (hm : (evalE G F (n + 1) m plan ck).run x = (.ok mv, x₁))
    (hb : (bytesOfRV F (n + 2) mv).run x₁ = (.error (.revert bs), x₂))
    (hd : d.mapM (·.evalT s) = .error (THalt.ofData bs)) :
    (evalBuiltin G F (n + 3) .revert (.cons m .nil) (.tuple []) plan ck).run x =
      (.error (.revert bs), x₂) ∧
    Prog.run s (.cons (.block .nil) (.cons (.revertData d) .nil)) = .error (THalt.ofData bs) :=
  reason_encoding_failure G F n plan ck (.block .nil) d s m hm hb
    (.inr ⟨⟨s, List.prefix_refl _⟩, rfl, hd⟩)
/-- ABI failure may occur inside capture; its payload precedes the terminal custom-error data. -/
theorem custom_encoding_payload
    (ha : (evalConvArgs G F n args plan ck).run (l, st) = (.ok vs, (l₁, st₁)))
    (he : (encodeVals (Γ := []) F n false vs.toR).run (lo, st₁) = (.error (.revert bs), z)) :
    (execS G F (n + 1) nps ph (.revertError er hp args : RStmt E R M k Γ Γ) l plan ck).run
      (lo, st) = (.error (.revert bs), z) ∧
    Prog.run s (.cons (.revertData [.bytes bs]) (.cons (.revertData [.bytes [9]]) .nil)) =
      .error (THalt.ofData bs) :=
  custom_encoding_failure G F n plan ck (.revertData [.bytes bs]) [.bytes [9]] s
    nps ph er hp args l l₁ lo ha he (.inl (by simp [Stmt.run, Stmt.runR, TRun.revertData, RevPart.evalT]))
/-- The same heap failure pairs with both target stages, retaining the raw payload. -/
theorem rethrow_failed_payloads (i : Source.Idx Γ (.bytes .memory))
    {q : (STy.bytes .memory).loc? = some .memory} {a : Nat} {z₁ : EMState E []}
    (hl : l.get i = .memRef q a) (hb : (heapBytes a : EM E [] _).run z = (.error (.revert bs), z₁))
    (hd : d.mapM (·.evalT s) = .error (THalt.ofData bs)) :
    (execS G F (n + 1) nps ph (.rethrow i : RStmt E R M k Γ Γ) l plan ck).run z =
      (.error (.revert bs), z₁) ∧
    Prog.run s (.cons (.revertData [.bytes bs]) (.cons (.revertData [.bytes [9]]) .nil)) =
      .error (THalt.ofData bs) ∧
    Prog.run s (.cons (.block .nil) (.cons (.revertData d) .nil)) = .error (THalt.ofData bs) := by
  have early := rethrow_operand G F n plan ck (.revertData [.bytes bs]) [.bytes [9]] s
    (R := R) (M := M) (k := k) nps ph i l hl hb rfl
  have late := rethrow_encoding G F n plan ck (.block .nil) d s
    (R := R) (M := M) (k := k) nps ph i l ⟨s, List.prefix_refl _⟩ hl hb rfl hd
  exact ⟨early.1, by simpa using early.2, late.2⟩
end Failures
/-- A pure encoder and successful capture agree on a concrete terminal payload. -/
theorem encoded_payload {E : Env} {Γ : RCtx} {C : Contract} {Δ : Ctx}
    (x : EMState E Γ) (s : State C Δ) :
    ∃ e after h, ((pure [7] >>= fun bs => EM.halt (.revert bs)) : EM E Γ Unit).run x =
      (.error e, after) ∧
    Prog.run s (.cons (.block .nil) (.cons (.revertData [.bytes [7]]) .nil)) = .error h ∧
    (match e with | .revert bs => ControlAbrupt.Agree.HaltAgrees bs h | _ => False) :=
  encode_capture (α := Unit) (pure [7]) id x (.block .nil) [.bytes [7]] s
    ⟨s, List.prefix_refl _⟩ rfl (fun _ _ => False) rfl
/-- A changed byte fails the actual Final error clause for every state relation. -/
theorem final_payload_mismatch {p : Solidity.Correctness.Lowering.Total.SourceProgram}
    {C : Contract} {Γ Δ : Ctx} {H : HTy}
    (rel : Solidity.Correctness.Lowering.Total.Simulation.StateRelation p.env C)
    (m : Solidity.Lowering.V07.ContextMap p.before Γ) (m' : Solidity.Lowering.V07.ContextMap p.after Δ)
    (emb : Thin Γ Δ) (G : Glob p.env) (F : Fr) (st : Locals p.env.layout [] × St p.env) :
    ¬ Solidity.Correctness.Lowering.Total.Simulation.Final rel m m' emb G F
      (.error (.revert [1]), st) (.error (THalt.ofData [2]) : TRes (Solidity.Out C H Δ)) := by
  intro h
  exact (by decide : ([1] : Roadmap.Bytes) ≠ [2]) ((final_payload_iff rel m m' emb G F [1] [2] st).mp h)
end Solidity.Examples.Lowering.Total.Pipeline.Simulation.ControlRevertCompose
