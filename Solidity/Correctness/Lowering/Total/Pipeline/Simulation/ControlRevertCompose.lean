import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlAbrupt

/-!
Conditional revert composition toward `Solidity.Goals.lowerLoopsCorrect`
for w3l-sim-control. These are local obligations,
not restrictions on `Request.Succeeds`: no decoder, production linkage or
complete execution relation is assumed. Source argument evaluators retain their
order and full states; target captures retain the entire `Out`, including heap
extension. Error agreement uses the existing rollback observation.
-/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlRevertCompose

open Solidity.Source
open ControlAbrupt

/-- Exact payload agreement, including the empty payload normalization. -/
theorem payload_iff (source target : Roadmap.Bytes) :
    Agree.HaltAgrees source (THalt.ofData target) ↔ source = target := by
  have data : ∀ bs, (THalt.ofData bs).data = bs := by
    intro bs; cases bs <;> rfl
  constructor
  · intro h
    rcases h with h | ⟨h, _⟩
    · have bytes := congrArg THalt.data h
      rw [data, data] at bytes
      exact bytes.symm
    · cases target <;> cases h
  · intro h
    exact Or.inl (congrArg THalt.ofData h.symm)

section Capture
variable {C : Contract} {Γ Δ : Ctx}

/-- A successful capture followed by successful ordered part reads terminates
with exactly their concatenation. `o.st` is the complete captured state. -/
theorem capture_data (cap : Stmt C Γ Δ) (d : List (RevPart C Δ)) (s : State C Γ)
    (o : Solidity.Out C s.H Δ) (hc : Stmt.run s cap = .ok o) (bss : List Roadmap.Bytes)
    (hd : d.mapM (·.evalT o.st) = .ok bss) :
    Prog.run s (.cons cap (.cons (.revertData d) .nil)) =
      .error (THalt.ofData bss.flatten) :=
  (Tgt.capture_then cap (.revertData d) s).2 o hc (Tgt.revertData_eq d o.st hd)

/-- Failure in any capture operand prevents every payload read. -/
theorem capture_failed (cap : Stmt C Γ Δ) (d : List (RevPart C Δ)) (s : State C Γ)
    (e : THalt) (hc : Stmt.run s cap = .error e) :
    Prog.run s (.cons cap (.cons (.revertData d) .nil)) = .error e :=
  (Tgt.capture_then cap (.revertData d) s).1 hc

/-- Failure in any ordered part read after capture is returned unchanged. -/
theorem capture_encoding_failed (cap : Stmt C Γ Δ) (d : List (RevPart C Δ)) (s : State C Γ)
    (o : Solidity.Out C s.H Δ) (hc : Stmt.run s cap = .ok o) (e : THalt)
    (hd : d.mapM (·.evalT o.st) = .error e) :
    Prog.run s (.cons cap (.cons (.revertData d) .nil)) = .error e :=
  (Tgt.capture_then cap (.revertData d) s).2 o hc (Tgt.revertData_operand d o.st hd)

/-- Local target failure: copying/encoding may fail inside capture or in a part read. -/
def TargetFailure (cap : Stmt C Γ Δ) (d : List (RevPart C Δ)) (s : State C Γ) (h : THalt) : Prop :=
  Stmt.run s cap = .error h ∨ ∃ o : Solidity.Out C s.H Δ,
    Stmt.run s cap = .ok o ∧ d.mapM (·.evalT o.st) = .error h

/-- Both failure stages propagate the exact halt, before the terminal revert. -/
theorem target_failure (cap : Stmt C Γ Δ) (d : List (RevPart C Δ)) (s : State C Γ) (h : THalt)
    (hf : TargetFailure cap d s h) :
    Prog.run s (.cons cap (.cons (.revertData d) .nil)) = .error h := by
  rcases hf with hc | ⟨o, hc, hd⟩
  · exact capture_failed cap d s h hc
  · exact capture_encoding_failed cap d s o hc h hd

/-- Local operand/encoding correspondence. Mixed outcomes are excluded here,
not by a compiler success restriction; the canonical lane must discharge it.
Every failure is paired by the caller's halt relation, and successful reads
agree on exact payload bytes. No relation on complete statement runs occurs. -/
def EncodingAgrees {E : Env} {Ξ : RCtx} (halts : Source.Halt → THalt → Prop)
    (payload : Roadmap.Bytes → Roadmap.Bytes)
    (src : Except Source.Halt Roadmap.Bytes × EMState E Ξ)
    (tgt : TRes (List Roadmap.Bytes)) : Prop :=
  match src.1, tgt with
  | .error e, .error h => halts e h ∧
      (match e with | .revert bs => Agree.HaltAgrees bs h | _ => True)
  | .ok bs, .ok bss => payload bs = bss.flatten
  | _, _ => False

/-- Total local encoding composition: both encoding failures and terminal
reverts, preserving the exact Source returned state. This is a bind lemma,
not an assumed complete execution relation. -/
theorem encode_capture {E : Env} {Ξ : RCtx} {α : Type}
    (enc : EM E Ξ Roadmap.Bytes) (payload : Roadmap.Bytes → Roadmap.Bytes)
    (x : EMState E Ξ) (cap : Stmt C Γ Δ) (d : List (RevPart C Δ)) (s : State C Γ)
    (o : Solidity.Out C s.H Δ) (hc : Stmt.run s cap = .ok o)
    (halts : Source.Halt → THalt → Prop)
    (agree : EncodingAgrees halts payload (enc.run x) (d.mapM (·.evalT o.st))) :
    ∃ e after h,
      ((enc >>= fun bs => EM.halt (.revert (payload bs))) : EM E Ξ α).run x =
        (.error e, after) ∧
      Prog.run s (.cons cap (.cons (.revertData d) .nil)) = .error h ∧
      (match e with | .revert bs => Agree.HaltAgrees bs h | _ => halts e h) := by
  cases hs : enc.run x with
  | mk r after =>
    cases r with
    | error e =>
      cases ht : d.mapM (·.evalT o.st) with
      | ok bss => simp [EncodingAgrees, hs, ht] at agree
      | error h =>
        have he := agree
        simp only [hs, ht, EncodingAgrees] at he
        refine ⟨e, after, h, Src.run_bind_err hs,
          capture_encoding_failed cap d s o hc h ht, ?_⟩
        cases e with
        | revert bs => exact he.2
        | stuck why => exact he.1
        | timeout => exact he.1
    | ok bs =>
      cases ht : d.mapM (·.evalT o.st) with
      | error h => simp [EncodingAgrees, hs, ht] at agree
      | ok bss =>
        have hp : payload bs = bss.flatten := by simpa [EncodingAgrees, hs, ht] using agree
        exact ⟨.revert (payload bs), after, THalt.ofData bss.flatten,
          (Src.run_bind_ok hs).trans rfl, capture_data cap d s o hc bss ht,
          (payload_iff _ _).2 hp⟩
end Capture

section Source
variable {E : Env} {Γ : RCtx}
variable (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan) (ck : Bool)

/-- `revert(m)` can fail while obtaining bytes, after the operand succeeds. -/
theorem reason_encoding_failed {τ : STy} (m : RExpr E Γ τ)
    {x x₁ x₂ : EMState E Γ} {mv : RVal E.layout τ} {e : Source.Halt}
    (hm : (evalE G F (n + 1) m plan ck).run x = (.ok mv, x₁))
    (hb : (bytesOfRV F (n + 2) mv).run x₁ = (.error e, x₂)) :
    (evalBuiltin G F (n + 3) .revert (.cons m .nil) (.tuple []) plan ck).run x =
      (.error e, x₂) := by
  simp only [evalBuiltin, evalArgs, reduceCtorEq, decide_false, Bool.false_or,
    Bool.false_and, Bool.false_eq_true, if_false, bind_assoc]
  rw [Src.run_bind_ok hm]
  simp only [pure_bind]
  rw [Src.run_bind_err hb]

/-- Custom-error encoding fails in the caller's scope after all converted
arguments were read in order in the statement scope. -/
theorem custom_encoding_failed {R : List STy} {M : Bool} {k : SCtx} {ps : List STy}
    (nps : Nat) (ph : Option (Ph E)) (er : Decl) (h : er.paramTys E = some ps)
    (args : RConvArgs E Γ ps) (l l₁ : Locals E.layout Γ) (lo : Locals E.layout [])
    {s s₁ : St E} {vs : Vals E.layout ps} {x₂ : EMState E []} {e : Source.Halt}
    (ha : (evalConvArgs G F n args plan ck).run (l, s) = (.ok vs, (l₁, s₁)))
    (hd : (encodeVals (Γ := []) F n false vs.toR).run (lo, s₁) = (.error e, x₂)) :
    (execS G F (n + 1) nps ph (.revertError er h args : RStmt E R M k Γ Γ) l plan ck).run
      (lo, s) = (.error e, x₂) := by
  have hs := run_sub l (evalConvArgs G F n args plan ck) lo s
  rw [ha] at hs
  simp only [execS]
  rw [Src.run_bind_ok hs]
  simp only []
  rw [Src.run_bind_err hd]

/-- A failed heap read during rethrow returns its halt and complete state. -/
theorem rethrow_failed {R : List STy} {M : Bool} {k : SCtx} (nps : Nat) (ph : Option (Ph E))
    (i : Source.Idx Γ (.bytes .memory)) (l : Locals E.layout Γ)
    {q : (STy.bytes .memory).loc? = some .memory} {a : Nat} {x x' : EMState E []}
    {e : Source.Halt} (hl : l.get i = .memRef q a)
    (hb : (heapBytes a : EM E [] _).run x = (.error e, x')) :
    (execS G F (n + 1) nps ph (.rethrow i : RStmt E R M k Γ Γ) l plan ck).run x =
      (.error e, x') := by
  simp only [execS, hl]
  rw [Src.run_bind_err hb]
end Source

/-- The precise payload test transported through the existing final interface.
No alternate final observation or decoder is introduced. -/
theorem final_payload_iff {p : Solidity.Correctness.Lowering.Total.SourceProgram}
    {C : Contract} {Γ Δ : Ctx} {H : HTy}
    (rel : Solidity.Correctness.Lowering.Total.Simulation.StateRelation p.env C)
    (m : Solidity.Lowering.V07.ContextMap p.before Γ)
    (m' : Solidity.Lowering.V07.ContextMap p.after Δ) (emb : Thin Γ Δ)
    (G : Glob p.env) (F : Fr) (a b : Roadmap.Bytes)
    (st : Locals p.env.layout [] × St p.env) :
    Solidity.Correctness.Lowering.Total.Simulation.Final rel m m' emb G F
      (.error (.revert a), st) (.error (THalt.ofData b) : TRes (Solidity.Out C H Δ)) ↔ a = b :=
  (Agree.final_error_iff rel m m' emb G F a st (THalt.ofData b)).trans (payload_iff a b)

section Failures
variable {E : Env} {Γ : RCtx} {C : Contract} {Δ Ω : Ctx}
variable (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan) (ck : Bool)
variable (cap : Stmt C Δ Ω) (d : List (RevPart C Ω)) (s : State C Δ)

/-- Any failed reason operand paired with a failed target capture. The actual
halts remain separate so canonical halt correspondence must still be proved. -/
theorem reason_operand {τ : STy} (m : RExpr E Γ τ) {x x' : EMState E Γ}
    {e : Source.Halt} {h : THalt}
    (hm : (evalE G F (n + 1) m plan ck).run x = (.error e, x'))
    (hc : Stmt.run s cap = .error h) :
    (evalBuiltin G F (n + 3) .revert (.cons m .nil) (.tuple []) plan ck).run x = (.error e, x') ∧
    Prog.run s (.cons cap (.cons (.revertData d) .nil)) = .error h :=
  ⟨Src.revertMsg_operand G F n plan ck m hm, capture_failed cap d s h hc⟩

/-- Any failed converted argument (at any position) paired with a failed
capture. Source caller locals are restored and all argument effects retained. -/
theorem custom_operand {R : List STy} {M : Bool} {k : SCtx} {ps : List STy}
    (nps : Nat) (ph : Option (Ph E)) (er : Decl) (hp : er.paramTys E = some ps)
    (args : RConvArgs E Γ ps) (l l₁ : Locals E.layout Γ) (lo : Locals E.layout [])
    {st st₁ : St E} {e : Source.Halt} {h : THalt}
    (ha : (evalConvArgs G F n args plan ck).run (l, st) = (.error e, (l₁, st₁)))
    (hc : Stmt.run s cap = .error h) :
    (execS G F (n + 1) nps ph (.revertError er hp args : RStmt E R M k Γ Γ) l plan ck).run
      (lo, st) = (.error e, (lo, st₁)) ∧
    Prog.run s (.cons cap (.cons (.revertData d) .nil)) = .error h :=
  ⟨Src.revertError_operand G F n plan ck nps ph er hp args l l₁ lo ha,
    capture_failed cap d s h hc⟩

/-- A failed reason byte conversion paired with a failed post-capture read. -/
theorem reason_encoding {τ : STy} (m : RExpr E Γ τ) {x x₁ x₂ : EMState E Γ}
    {mv : RVal E.layout τ} {e : Source.Halt} {h : THalt} (o : Solidity.Out C s.H Ω)
    (hm : (evalE G F (n + 1) m plan ck).run x = (.ok mv, x₁))
    (hb : (bytesOfRV F (n + 2) mv).run x₁ = (.error e, x₂))
    (hc : Stmt.run s cap = .ok o) (hd : d.mapM (·.evalT o.st) = .error h) :
    (evalBuiltin G F (n + 3) .revert (.cons m .nil) (.tuple []) plan ck).run x = (.error e, x₂) ∧
    Prog.run s (.cons cap (.cons (.revertData d) .nil)) = .error h :=
  ⟨reason_encoding_failed G F n plan ck m hm hb, capture_encoding_failed cap d s o hc h hd⟩

/-- A failed custom ABI encoding paired with a failed post-capture read. -/
theorem custom_encoding {R : List STy} {M : Bool} {k : SCtx} {ps : List STy}
    (nps : Nat) (ph : Option (Ph E)) (er : Decl) (hp : er.paramTys E = some ps)
    (args : RConvArgs E Γ ps) (l l₁ : Locals E.layout Γ) (lo : Locals E.layout [])
    {st st₁ : St E} {vs : Vals E.layout ps} {x₂ : EMState E []}
    {e : Source.Halt} {h : THalt} (o : Solidity.Out C s.H Ω)
    (ha : (evalConvArgs G F n args plan ck).run (l, st) = (.ok vs, (l₁, st₁)))
    (he : (encodeVals (Γ := []) F n false vs.toR).run (lo, st₁) = (.error e, x₂))
    (hc : Stmt.run s cap = .ok o) (hd : d.mapM (·.evalT o.st) = .error h) :
    (execS G F (n + 1) nps ph (.revertError er hp args : RStmt E R M k Γ Γ) l plan ck).run
      (lo, st) = (.error e, x₂) ∧
    Prog.run s (.cons cap (.cons (.revertData d) .nil)) = .error h :=
  ⟨custom_encoding_failed G F n plan ck nps ph er hp args l l₁ lo ha he,
    capture_encoding_failed cap d s o hc h hd⟩
/-- Rethrow heap failure paired with a capture failure; neither side proceeds
to the terminal revert, and the Source heap-read state is returned exactly. -/
theorem rethrow_operand {R : List STy} {M : Bool} {k : SCtx}
    (nps : Nat) (ph : Option (Ph E)) (i : Source.Idx Γ (.bytes .memory))
    (l : Locals E.layout Γ) {q : (STy.bytes .memory).loc? = some .memory} {a : Nat}
    {x x' : EMState E []} {e : Source.Halt} {h : THalt} (hl : l.get i = .memRef q a)
    (hb : (heapBytes a : EM E [] _).run x = (.error e, x'))
    (hc : Stmt.run s cap = .error h) :
    (execS G F (n + 1) nps ph (.rethrow i : RStmt E R M k Γ Γ) l plan ck).run x = (.error e, x') ∧
    Prog.run s (.cons cap (.cons (.revertData d) .nil)) = .error h :=
  ⟨rethrow_failed G F n plan ck nps ph i l hl hb, capture_failed cap d s h hc⟩

/-- Rethrow heap failure after a successful target buffer capture pairs with
the failed payload read on that complete captured state. -/
theorem rethrow_encoding {R : List STy} {M : Bool} {k : SCtx}
    (nps : Nat) (ph : Option (Ph E)) (i : Source.Idx Γ (.bytes .memory))
    (l : Locals E.layout Γ) {q : (STy.bytes .memory).loc? = some .memory} {a : Nat}
    {x x' : EMState E []} {e : Source.Halt} {h : THalt} (o : Solidity.Out C s.H Ω)
    (hl : l.get i = .memRef q a) (hb : (heapBytes a : EM E [] _).run x = (.error e, x'))
    (hc : Stmt.run s cap = .ok o) (hd : d.mapM (·.evalT o.st) = .error h) :
    (execS G F (n + 1) nps ph (.rethrow i : RStmt E R M k Γ Γ) l plan ck).run x = (.error e, x') ∧
    Prog.run s (.cons cap (.cons (.revertData d) .nil)) = .error h :=
  ⟨rethrow_failed G F n plan ck nps ph i l hl hb, capture_encoding_failed cap d s o hc h hd⟩

/-- A reason operand failure with either target failure stage. -/
theorem reason_operand_failure {τ : STy} (m : RExpr E Γ τ) {x x' : EMState E Γ}
    {e : Source.Halt} {h : THalt}
    (hm : (evalE G F (n + 1) m plan ck).run x = (.error e, x')) (hf : TargetFailure cap d s h) :
    (evalBuiltin G F (n + 3) .revert (.cons m .nil) (.tuple []) plan ck).run x = (.error e, x') ∧
    Prog.run s (.cons cap (.cons (.revertData d) .nil)) = .error h :=
  ⟨Src.revertMsg_operand G F n plan ck m hm, target_failure cap d s h hf⟩

/-- Any converted argument failure with either target failure stage. -/
theorem custom_operand_failure {R : List STy} {M : Bool} {k : SCtx} {ps : List STy}
    (nps : Nat) (ph : Option (Ph E)) (er : Decl) (hp : er.paramTys E = some ps)
    (args : RConvArgs E Γ ps) (l l₁ : Locals E.layout Γ) (lo : Locals E.layout [])
    {st st₁ : St E} {e : Source.Halt} {h : THalt}
    (ha : (evalConvArgs G F n args plan ck).run (l, st) = (.error e, (l₁, st₁)))
    (hf : TargetFailure cap d s h) :
    (execS G F (n + 1) nps ph (.revertError er hp args : RStmt E R M k Γ Γ) l plan ck).run
      (lo, st) = (.error e, (lo, st₁)) ∧
    Prog.run s (.cons cap (.cons (.revertData d) .nil)) = .error h :=
  ⟨Src.revertError_operand G F n plan ck nps ph er hp args l l₁ lo ha, target_failure cap d s h hf⟩

/-- Source byte conversion can fail during target copying inside capture. -/
theorem reason_encoding_failure {τ : STy} (m : RExpr E Γ τ) {x x₁ x₂ : EMState E Γ}
    {mv : RVal E.layout τ} {e : Source.Halt} {h : THalt}
    (hm : (evalE G F (n + 1) m plan ck).run x = (.ok mv, x₁))
    (hb : (bytesOfRV F (n + 2) mv).run x₁ = (.error e, x₂)) (hf : TargetFailure cap d s h) :
    (evalBuiltin G F (n + 3) .revert (.cons m .nil) (.tuple []) plan ck).run x = (.error e, x₂) ∧
    Prog.run s (.cons cap (.cons (.revertData d) .nil)) = .error h :=
  ⟨reason_encoding_failed G F n plan ck m hm hb, target_failure cap d s h hf⟩

/-- Reference ABI encoding in the target prefix can fail before the final part read. -/
theorem custom_encoding_failure {R : List STy} {M : Bool} {k : SCtx} {ps : List STy}
    (nps : Nat) (ph : Option (Ph E)) (er : Decl) (hp : er.paramTys E = some ps)
    (args : RConvArgs E Γ ps) (l l₁ : Locals E.layout Γ) (lo : Locals E.layout [])
    {st st₁ : St E} {vs : Vals E.layout ps} {x₂ : EMState E []} {e : Source.Halt} {h : THalt}
    (ha : (evalConvArgs G F n args plan ck).run (l, st) = (.ok vs, (l₁, st₁)))
    (he : (encodeVals (Γ := []) F n false vs.toR).run (lo, st₁) = (.error e, x₂))
    (hf : TargetFailure cap d s h) :
    (execS G F (n + 1) nps ph (.revertError er hp args : RStmt E R M k Γ Γ) l plan ck).run
      (lo, st) = (.error e, x₂) ∧
    Prog.run s (.cons cap (.cons (.revertData d) .nil)) = .error h :=
  ⟨custom_encoding_failed G F n plan ck nps ph er hp args l l₁ lo ha he, target_failure cap d s h hf⟩

end Failures

section Compose
variable {E : Env} {Γ : RCtx} {C : Contract} {Δ Ω : Ctx}
variable (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan) (ck : Bool)
variable (cap : Stmt C Δ Ω) (d : List (RevPart C Ω)) (s : State C Δ)
    (o : Solidity.Out C s.H Ω) (hc : Stmt.run s cap = .ok o)
include hc

/-- Reason composition: exact Source bytes and states, exact captured target
run, and the precise remaining payload obligation for `final_error_iff`. -/
theorem reason {τ : STy} (m : RExpr E Γ τ) {x x₁ x₂ : EMState E Γ}
    {mv : RVal E.layout τ} {bs : Roadmap.Bytes} (bss : List Roadmap.Bytes)
    (hm : (evalE G F (n + 1) m plan ck).run x = (.ok mv, x₁))
    (hb : (bytesOfRV F (n + 2) mv).run x₁ = (.ok bs, x₂))
    (hd : d.mapM (·.evalT o.st) = .ok bss) :
    (evalBuiltin G F (n + 3) .revert (.cons m .nil) (.tuple []) plan ck).run x =
        (.error (.revert (errorData bs)), x₂) ∧
    Prog.run s (.cons cap (.cons (.revertData d) .nil)) = .error (THalt.ofData bss.flatten) ∧
    (Agree.HaltAgrees (errorData bs) (THalt.ofData bss.flatten) ↔ errorData bs = bss.flatten) :=
  ⟨Src.revertMsg_eq G F n plan ck m hm hb, capture_data cap d s o hc bss hd, payload_iff _ _⟩

/-- Custom-error composition retains argument order and selector-before-data;
the encoder starts with caller locals and the post-argument Source state. -/
theorem custom {R : List STy} {M : Bool} {k : SCtx} {ps : List STy}
    (nps : Nat) (ph : Option (Ph E)) (er : Decl) (h : er.paramTys E = some ps)
    (args : RConvArgs E Γ ps) (l l₁ : Locals E.layout Γ) (lo : Locals E.layout [])
    {st st₁ : St E} {vs : Vals E.layout ps} {x₂ : EMState E []} {data : Roadmap.Bytes}
    (bss : List Roadmap.Bytes)
    (ha : (evalConvArgs G F n args plan ck).run (l, st) = (.ok vs, (l₁, st₁)))
    (he : (encodeVals (Γ := []) F n false vs.toR).run (lo, st₁) = (.ok data, x₂))
    (hd : d.mapM (·.evalT o.st) = .ok bss) :
    (execS G F (n + 1) nps ph (.revertError er h args : RStmt E R M k Γ Γ) l plan ck).run (lo, st) =
        (.error (.revert (G.selector (sigOf E.layout er.name ps) ++ data)), x₂) ∧
    Prog.run s (.cons cap (.cons (.revertData d) .nil)) = .error (THalt.ofData bss.flatten) ∧
    (Agree.HaltAgrees (G.selector (sigOf E.layout er.name ps) ++ data) (THalt.ofData bss.flatten) ↔
      G.selector (sigOf E.layout er.name ps) ++ data = bss.flatten) :=
  ⟨Src.revertError_eq G F n plan ck nps ph er h args l l₁ lo ha he,
    capture_data cap d s o hc bss hd, payload_iff _ _⟩

/-- Rethrow composition preserves raw bytes without adding a selector or ABI
wrapper. Both the heap read's returned state and capture's state are explicit. -/
theorem rethrow {R : List STy} {M : Bool} {k : SCtx} (nps : Nat) (ph : Option (Ph E))
    (i : Source.Idx Γ (.bytes .memory)) (l : Locals E.layout Γ)
    {q : (STy.bytes .memory).loc? = some .memory} {a : Nat} {x x' : EMState E []}
    {bs : Roadmap.Bytes} (bss : List Roadmap.Bytes) (hl : l.get i = .memRef q a)
    (hb : (heapBytes a : EM E [] _).run x = (.ok bs, x'))
    (hd : d.mapM (·.evalT o.st) = .ok bss) :
    (execS G F (n + 1) nps ph (.rethrow i : RStmt E R M k Γ Γ) l plan ck).run x =
        (.error (.revert bs), x') ∧
    Prog.run s (.cons cap (.cons (.revertData d) .nil)) = .error (THalt.ofData bss.flatten) ∧
    (Agree.HaltAgrees bs (THalt.ofData bss.flatten) ↔ bs = bss.flatten) :=
  ⟨Src.rethrow_eq G F n plan ck nps ph i l hl hb, capture_data cap d s o hc bss hd, payload_iff _ _⟩
end Compose
end Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlRevertCompose
