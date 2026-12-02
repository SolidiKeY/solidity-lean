import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2
import Solidity.Lowering.G16.Arithmetic
import Solidity.Lowering.G16.UnsignedQuotRem
import Solidity.Lowering.G17.OperandStore
import Solidity.Lowering.V07.SignedNegation
import Solidity.Lowering.V07.UnsignedQuotRemGuard
import Solidity.Lowering.V07.ContextMapWrite
import Solidity.Source.HorizonFuel
import Solidity.Correctness.Lowering.Checker.SourceAssociation

/-! Unchecked arithmetic for `Solidity.Goals.loweringBySimulationV3`.
The outer frame remains checked; the Source block changes checkedness only
for its interior. Integer widths and signedness are retained throughout. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2
open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07
open Solidity.Lowering.G16.Arithmetic

/-- Transfer a derived completed run to every completed horizon. This private
proof adapter permits normal and halting outcomes alike; each arithmetic leaf
still proves its own Source execution and matching actual target executions. -/
private theorem simulates_of_completed {E : Source.Env} {R : List Source.STy}
    {M : Bool} {k : Source.SCtx} {srcΓ : Source.RCtx} {C : Contract} {Γ Γ' : Ctx}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ)
    (statement : Source.RStmt E R M k srcΓ srcΓ) (program : Prog C Γ Γ')
    (m : ContextMap srcΓ Γ) (emb : Thin Γ Γ') (j : Nat)
    (done : ((Source.execS G F j nps ph statement src.1).run (.nil, src.2)).1 ≠ .error .timeout)
    (final : ∀ n, diagramV3.Final m emb
      ((Source.execS G F j nps ph statement src.1).run (.nil, src.2)) (program.runF n tgt)) :
    let run := fun n => (Source.execS G F n nps ph statement src.1).run (.nil, src.2)
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m emb (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge →
      ∃ j, diagramV3.Final m emb (run j) (program.runF n tgt)) := by
  let run := fun n => (Source.execS G F n nps ph statement src.1).run (.nil, src.2)
  have stable (n n' : Nat) (le : n ≤ n') (completed : (run n).1 ≠ .error .timeout) :
      run n' = run n :=
    (Source.Below.mono (f := fun k => Source.execS G F k nps ph statement src.1)
      (fun k => (Source.belowAt G k).execS F nps ph statement src.1) le).eq_of_done _ completed
  refine ⟨?_, stable, fun n _ => ⟨j, final n⟩⟩
  intro n completed
  have same : run n = run j := by
    rcases Nat.le_total n j with le | le
    · exact (stable n j le completed).symm
    · exact stable j n le done
  change diagramV3.Final m emb (run n) _
  rw [same]
  exact final _

/-- A computed local assignment executes without consuming loop fuel. -/
private theorem assignment_target_run {C : Contract} {Γ : Ctx} {p : PrimTy}
    (tgt : State C Γ) (out : Idx Γ (.val p)) (e : Val C Γ p)
    (v : p.Denote) (value : e.evalT tgt = .ok v) (n : Nat) :
    (Prog.cons (.assignLocal out e) .nil).runF n tgt =
      .ok (⟨tgt.setLocal out v, List.prefix_refl _⟩ : Out C tgt.H Γ) := by
  have assigned : (Stmt.assignLocal out e).run tgt =
      .ok (⟨tgt.setLocal out v, List.prefix_refl _⟩ : Out C tgt.H Γ) := by
    change (do let v ← e.evalT tgt; pure (⟨tgt.setLocal out v, List.prefix_refl _⟩ : Out C tgt.H Γ)) = _
    rw [value]
    rfl
  change (Prog.cons (.assignLocal out e) .nil).run tgt = _
  rw [Prog.run_cons_ok assigned, Prog.run_nil]
  rfl

/-- The arithmetic assignment inside an explicit unchecked Source block. -/
def arithmeticBlock {E : Source.Env} {R : List Source.STy} {M : Bool}
    {Γ : Source.RCtx} (t : Source.IntTy) (op : RingOp)
    (i a b : Source.Idx Γ (.int t)) : Source.RStmt E R M .body Γ Γ :=
  .block (.unchecked (.stmt (.expr (.assign (.local i)
    (.binary op.source (.local a) (.local b)))) .nil) .nil)

/-- ContextMap supplies both operand values and alias preservation. -/
theorem integerFamily {D : Source.Layout} {C : Contract} {H : HTy}
    {srcΓ : Source.RCtx} {Γ : Ctx} {ι : Type}
    (m : ContextMap srcΓ Γ) (src : Source.Locals D srcΓ) (tgt : TEnv C H Γ)
    (related : m.Related (fun τ u => valRel τ u) src tgt)
    (t : Source.IntTy) (si : ι → Source.Idx srcΓ (.int t))
    (ti : ι → Idx Γ (.val (integerPrim t)))
    (mapped : ∀ k, m.slot (si k) = ⟨.val (integerPrim t), ti k⟩) :
    IntegerLocalFamily t si ti src tgt := by
  refine ⟨fun k => ?_, fun k l => ?_⟩
  · exact (m.value_at _ _ _ related (si k) (ti k) (mapped k)).2
  · have h := m.positions (si k) (si l)
    rw [mapped k, mapped l] at h
    exact h

/-- Entering a real unchecked block restores its caller locals at exit. -/
theorem block_run {E : Source.Env} {R : List Source.STy} {M : Bool} {Γ : Source.RCtx}
    (G : Source.Glob E) (F : Source.Fr) (n nps : Nat) (ph : Option (Source.Ph E))
    (s : Source.RStmt E R M ⟨false, true⟩ Γ Γ)
    (ls ls' : Source.Locals E.layout Γ) (st : Source.St E)
    (ran : (Source.execS G { F with checked := false } (n+1) nps ph s ls).run
      (.nil, st) = (.ok (.normal ls'), (.nil, st))) :
    (Source.execS G F (n+4) nps ph
      (.block (.unchecked (.stmt s .nil) .nil)) ls).run (.nil, st) =
      (.ok (.normal ls'), (.nil, st)) := by
  rw [Source.execS, Source.Hoare.run_bind, Source.execItems,
    Source.Hoare.run_bind, Source.execItems, Source.Hoare.run_bind, ran]
  simp only [Source.execItems, Source.Out.up, Source.Out.close,
    Solidity.Lowering.G19.AssignmentWhileReset.restore_self, Source.EM.lift,
    pure_bind]
  rfl

/-- Lift RHS execution through assignment and an unchecked block, preserving
successful locals and both outcomes’ global poststates. Only success writes. -/
private theorem assignment_block_run {E : Source.Env} {R : List Source.STy} {M : Bool}
    {Γ : Source.RCtx} {τ : Source.STy} (G : Source.Glob E) (F : Source.Fr)
    (n nps : Nat) (ph : Option (Source.Ph E)) (src after : Source.EMState E Γ)
    (i : Source.Idx Γ τ) (e : Source.RExpr E Γ τ) (result : Except Source.Halt (Source.Val E.layout τ))
    (ran : (Source.evalE G {F with checked := false} (n+1) e).run src =
      (result.map Source.RVal.val, after)) :
    (Source.execS G F (n+6) nps ph
      (Source.RStmt.block (R := R) (M := M) (k := .body)
        (.unchecked (.stmt (.expr (.assign (.local i) e)) .nil) .nil)) src.1).run (.nil, src.2) =
      (result.map (fun v => Source.Out.normal (after.1.set i v)), (.nil, after.2)) := by
  have assigned : (Source.evalE G {F with checked := false} (n+2)
      (.assign (.local i) e)).run src =
      match result with
      | .ok v => (.ok (.val v), (after.1.set i v, after.2))
      | .error h => (.error h, after) := by
    cases result <;> dsimp only at *
    all_goals rw [Source.evalE, Source.Hoare.run_bind, ran]; rfl
  simp only [ExceptT.run] at assigned
  have sub : (Source.EM.sub src.1 (Source.evalE G {F with checked := false} (n+2)
      (.assign (.local i) e))).run (.nil, src.2) =
      (result.map (fun v => (Source.RVal.val v, after.1.set i v)), (.nil, after.2)) := by
    simp only [Source.EM.sub, ExceptT.run, ExceptT.mk, assigned]
    cases result <;> rfl
  rw [Source.execS, Source.Hoare.run_bind, Source.execItems, Source.Hoare.run_bind,
    Source.execItems, Source.Hoare.run_bind, Source.execS, Source.Hoare.run_bind, sub]
  cases result <;> simp only [Source.execItems, Source.Out.up, Source.Out.close,
    Solidity.Lowering.G19.AssignmentWhileReset.restore_self, Source.EM.lift, pure_bind] <;> rfl

/-- The full Source statement, not just binVal, executes wrapping arithmetic. -/
theorem arithmetic_source {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx} {ι : Type}
    (G : Source.Glob E) (F : Source.Fr) (n nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (t : Source.IntTy) (op : RingOp)
    (si : ι → Source.Idx srcΓ (.int t)) (ti : ι → Idx Γ (.val (integerPrim t)))
    (family : IntegerLocalFamily t si ti src.1 tgt.env) (dest : Source.Idx srcΓ (.int t))
    (a b : ι) (x y : Int) (hx : t.lo ≤ x ∧ x ≤ t.hi) (hy : t.lo ≤ y ∧ y ≤ t.hi)
    (readA : src.1.get (si a) = .int x hx) (readB : src.1.get (si b) = .int y hy) :
    (Source.execS G F (n+8) nps ph (arithmeticBlock (R := R) (M := M)
      t op dest (si a) (si b)) src.1).run (.nil, src.2) =
      (.ok (.normal (src.1.set dest (Source.intWrap t (op.calculate x y)))), (.nil, src.2)) := by
  exact assignment_block_run G F (n+2) nps ph src src dest
    (.binary op.source (.local (si a)) (.local (si b)))
    (.ok (Source.intWrap t (op.calculate x y)))
    (wrapping_transport G F n src tgt t op si ti family a b x y hx hy readA readB).1

/-- The arithmetic assignment case of the diagram: forward matching at every
completed Source horizon, stability, and backward matching of every completed
emitted run. The emitted program is fixed by syntax, never a run certificate.
All legal integer widths/signs and add/sub/mul are included, without a result
range premise. Producer selection of this syntax remains a separate obligation. -/
theorem arithmetic_simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx} {ι : Type}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (t : Source.IntTy) (op : RingOp)
    (si : ι → Source.Idx srcΓ (.int t)) (ti : ι → Idx Γ (.val (integerPrim t)))
    (mapped : ∀ k, m.slot (si k) = ⟨.val (integerPrim t), ti k⟩)
    (dest : Source.Idx srcΓ (.int t)) (out : Idx Γ (.val (integerPrim t)))
    (destMap : m.slot dest = ⟨.val (integerPrim t), out⟩)
    (a b : ι) (x y : Int) (hx : t.lo ≤ x ∧ x ≤ t.hi) (hy : t.lo ≤ y ∧ y ≤ t.hi)
    (readA : src.1.get (si a) = .int x hx) (readB : src.1.get (si b) = .int y hy)
    (program : Prog C Γ Γ)
    (emitted : program = .cons (.assignLocal out
      (wrappingValue t op (.simple (.local (ti a))) (.simple (.local (ti b))))) .nil) :
    let run := fun n => (Source.execS G F n nps ph
      (arithmeticBlock (R := R) (M := M) t op dest (si a) (si b)) src.1).run (.nil, src.2)
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m .refl (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge →
      ∃ j, diagramV3.Final m .refl (run j) (program.runF n tgt)) ∧
    FrameRel G F (tgt.setLocal out
      (integerValue t (t.wrap (op.calculate x y)) (t.wrap_mem (op.calculate x y)))) := by
  let sv : Source.Val E.layout (.int t) := Source.intWrap t (op.calculate x y)
  let tv := integerValue t (t.wrap (op.calculate x y)) (t.wrap_mem (op.calculate x y))
  have family := integerFamily m src.1 tgt.env related t si ti mapped
  have arith := wrapping_transport G F 0 src tgt t op si ti family a b x y hx hy readA readB
  have targetRun (n : Nat) : program.runF n tgt =
      .ok (⟨tgt.setLocal out tv, List.prefix_refl _⟩ : Out C tgt.H Γ) := by
    rw [emitted]
    exact assignment_target_run tgt out _ tv arith.2.1 n
  let statement := arithmeticBlock (E := E) (R := R) (M := M) t op dest (si a) (si b)
  let run := fun n => (Source.execS G F n nps ph statement src.1).run (.nil, src.2)
  have sourceRun : run 8 = (.ok (.normal (src.1.set dest sv)), (.nil, src.2)) :=
    arithmetic_source G F 0 nps ph src tgt t op si ti family dest a b x y hx hy readA readB
  have done8 : (run 8).1 ≠ .error .timeout := by rw [sourceRun]; intro h; cases h
  have final (n : Nat) : diagramV3.Final m .refl (run 8) (program.runF n tgt) := by
    rw [sourceRun, targetRun]
    change (m.wk .refl).Related _ _ _ ∧ globRel src.2 (tgt.setLocal out tv)
    rw [ContextMap.wk_identity]
    exact ⟨m.related_write _ _ _ related dest out destMap sv tv ⟨rfl, arith.2.2⟩, glob⟩
  have result := simulates_of_completed G F nps ph src tgt statement program m .refl
    8 done8 final
  exact ⟨result.1, result.2.1, result.2.2, frame⟩

/-- Identity conversions on both operands preserve the complete evaluation action,
including the pipeline-dependent order and effects, at one extra horizon. -/
theorem pair_identity {E : Source.Env} {Γ : Source.RCtx} {σ τ : Source.STy}
    (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (a : Source.RExpr E Γ σ) (b : Source.RExpr E Γ τ)
    (ha : Source.Conv E.isBase E.mapFree σ σ)
    (hb : Source.Conv E.isBase E.mapFree τ τ) :
    Source.evalPair G F (n + 2) (.conv a ha) (.conv b hb) =
      Source.evalPair G F (n + 1) a b := by
  simp only [Source.evalPair]
  cases G.pipeline <;> simp only [Checker.SourceAssociation.identity_eval]

/-- The arithmetic operands inserted by typed Source resolution consume one
extra horizon; no conversion or operand effect is erased at equal fuel. -/
theorem ring_identity {E : Source.Env} {Γ : Source.RCtx} {τ : Source.STy}
    (G : Source.Glob E) (F : Source.Fr) (n : Nat) (op : RingOp)
    (a b : Source.RExpr E Γ τ) (h : Source.Conv E.isBase E.mapFree τ τ) :
    Source.evalE G F (n + 4) (.binary op.source (.conv a h) (.conv b h)) =
      Source.evalE G F (n + 3) (.binary op.source a b) := by
  conv => lhs; rw [Source.evalE]
  conv => rhs; rw [Source.evalE]
  cases op <;> simp only [RingOp.source, reduceCtorEq, decide_false, Bool.false_or,
    Bool.false_eq_true, ite_false, pair_identity]

/-- The assignment conversion preserves arbitrary RHS effects when the
assignment destination is local. Local writes need no additional horizon. -/
theorem assignment_identity {E : Source.Env} {Γ : Source.RCtx} {τ : Source.STy}
    (G : Source.Glob E) (F : Source.Fr) (n : Nat) (i : Source.Idx Γ τ)
    (e : Source.RExpr E Γ τ) (h : Source.Conv E.isBase E.mapFree τ τ) :
    Source.evalE G F (n + 3) (.assign (.local i) (.conv e h)) =
      Source.evalE G F (n + 2) (.assign (.local i) e) := by
  conv => lhs; rw [Source.evalE]
  rw [Checker.SourceAssociation.identity_eval]
  rfl

/-- Typed arithmetic resolution inserts one conversion on each operand and
one around the assignment RHS. Together they consume two expression horizons. -/
theorem converted_assignment_identity {E : Source.Env} {Γ : Source.RCtx} {τ : Source.STy}
    (G : Source.Glob E) (F : Source.Fr) (n : Nat) (op : RingOp)
    (i : Source.Idx Γ τ) (a b : Source.RExpr E Γ τ)
    (h : Source.Conv E.isBase E.mapFree τ τ) :
    Source.evalE G F (n + 6) (.assign (.local i)
      (.conv (.binary op.source (.conv a h) (.conv b h)) h)) =
      Source.evalE G F (n + 4) (.assign (.local i) (.binary op.source a b)) := by
  rw [assignment_identity G F (n + 3)]
  conv => lhs; rw [Source.evalE]
  conv => rhs; rw [Source.evalE]
  rw [ring_identity]
  simp only [Source.evalLoc, pure_bind, Source.writeLoc]

/-- The arithmetic block with the identity conversions retained by Source typing. -/
def convertedArithmeticBlock {E : Source.Env} {R : List Source.STy} {M : Bool}
    {Γ : Source.RCtx} (t : Source.IntTy) (op : RingOp)
    (i a b : Source.Idx Γ (.int t))
    (h : Source.Conv E.isBase E.mapFree (.int t) (.int t)) :
    Source.RStmt E R M .body Γ Γ :=
  .block (.unchecked (.stmt (.expr (.assign (.local i)
    (.conv (.binary op.source (.conv (.local a) h) (.conv (.local b) h)) h))) .nil) .nil)

/-- Full action equality for the typed arithmetic block at its larger horizon,
including failures and poststates. The caller frame stays unchanged. -/
theorem converted_block_identity {E : Source.Env} {R : List Source.STy} {M : Bool}
    {Γ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr) (n nps : Nat)
    (ph : Option (Source.Ph E)) (ls : Source.Locals E.layout Γ)
    (t : Source.IntTy) (op : RingOp) (i a b : Source.Idx Γ (.int t))
    (h : Source.Conv E.isBase E.mapFree (.int t) (.int t)) :
    Source.execS G F (n + 10) nps ph
      (convertedArithmeticBlock (R := R) (M := M) t op i a b h) ls =
    Source.execS G F (n + 8) nps ph (arithmeticBlock (R := R) (M := M) t op i a b) ls := by
  simp only [convertedArithmeticBlock, arithmeticBlock, Source.execS, Source.execItems]
  rw [converted_assignment_identity]

/-- The full arithmetic simulation clauses for the conversion-bearing Source block.
This transports the existing ring case; it does not assume a Source run or
change the diagram's fuel map or FrameRel. The emitted-syntax premise remains;
producer selection is not established by this theorem. -/
theorem converted_arithmetic_simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx} {ι : Type}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (t : Source.IntTy) (op : RingOp)
    (si : ι → Source.Idx srcΓ (.int t)) (ti : ι → Idx Γ (.val (integerPrim t)))
    (mapped : ∀ k, m.slot (si k) = ⟨.val (integerPrim t), ti k⟩)
    (dest : Source.Idx srcΓ (.int t)) (out : Idx Γ (.val (integerPrim t)))
    (destMap : m.slot dest = ⟨.val (integerPrim t), out⟩)
    (a b : ι) (x y : Int) (hx : t.lo ≤ x ∧ x ≤ t.hi) (hy : t.lo ≤ y ∧ y ≤ t.hi)
    (readA : src.1.get (si a) = .int x hx) (readB : src.1.get (si b) = .int y hy)
    (program : Prog C Γ Γ)
    (emitted : program = .cons (.assignLocal out
      (wrappingValue t op (.simple (.local (ti a))) (.simple (.local (ti b))))) .nil)
    (h : Source.Conv E.isBase E.mapFree (.int t) (.int t)) :
    let run := fun n => (Source.execS G F n nps ph
      (convertedArithmeticBlock (R := R) (M := M) t op dest (si a) (si b) h) src.1).run (.nil, src.2)
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m .refl (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge →
      ∃ j, diagramV3.Final m .refl (run j) (program.runF n tgt)) ∧
    FrameRel G F (tgt.setLocal out
      (integerValue t (t.wrap (op.calculate x y)) (t.wrap_mem (op.calculate x y)))) := by
  have base := arithmetic_simulates (R := R) (M := M) G F nps ph src tgt m related glob frame
    t op si ti mapped dest out destMap a b x y hx hy readA readB program emitted
  let bareRun := fun n => (Source.execS G F n nps ph
    (arithmeticBlock (R := R) (M := M) t op dest (si a) (si b)) src.1).run (.nil, src.2)
  let statement := convertedArithmeticBlock (E := E) (R := R) (M := M)
    t op dest (si a) (si b) h
  let run := fun n => (Source.execS G F n nps ph statement src.1).run (.nil, src.2)
  have bridge : run 10 = bareRun 8 := congrArg (fun action => action.run (.nil, src.2))
    (converted_block_identity G F 0 nps ph src.1 t op dest (si a) (si b) h)
  have sourceRun := arithmetic_source (R := R) (M := M) G F 0 nps ph src tgt t op si ti
    (integerFamily m src.1 tgt.env related t si ti mapped) dest a b x y hx hy readA readB
  have done8 : (bareRun 8).1 ≠ .error .timeout := by
    change ((Source.execS G F 8 nps ph _ src.1).run (.nil, src.2)).1 ≠ _
    rw [sourceRun]
    intro impossible
    cases impossible
  have done10 : (run 10).1 ≠ .error .timeout := by rw [bridge]; exact done8
  have final (n : Nat) : diagramV3.Final m .refl (run 10) (program.runF n tgt) := by
    rw [bridge]
    have same : program.runF n tgt = program.runF (diagramV3.fuel 8) tgt := by
      rw [emitted]
      rfl
    rw [same]
    exact base.1 8 done8
  have result := simulates_of_completed G F nps ph src tgt statement program m .refl
    10 done10 final
  exact ⟨result.1, result.2.1, result.2.2, base.2.2.2⟩

/-- Unchecked signed negation assignment, retaining the conversion inserted
around the assignment RHS by typed Source resolution. -/
def negationBlock {E : Source.Env} {R : List Source.STy} {M : Bool}
    {Γ : Source.RCtx} (t : Source.IntTy) (i a : Source.Idx Γ (.int t))
    (h : Source.Conv E.isBase E.mapFree (.int t) (.int t)) :
    Source.RStmt E R M .body Γ Γ :=
  .block (.unchecked (.stmt (.expr (.assign (.local i)
    (.conv (.unary .neg (.local a)) h))) .nil) .nil)

/-- The actual Source statement wraps negation at every signed width,
including the minimum signed integer; only the initial operand is bounded. -/
theorem negation_source {E : Source.Env} {R : List Source.STy} {M : Bool}
    {Γ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr) (n nps : Nat)
    (ph : Option (Source.Ph E)) (src : Source.EMState E Γ)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (i a : Source.Idx Γ (.int (SignedWidthCasts.ty bits valid)))
    (h : Source.Conv E.isBase E.mapFree
      (.int (SignedWidthCasts.ty bits valid)) (.int (SignedWidthCasts.ty bits valid)))
    (x : Int) (hx : (SignedWidthCasts.ty bits valid).lo ≤ x ∧
      x ≤ (SignedWidthCasts.ty bits valid).hi) (read : src.1.get a = .int x hx) :
    (Source.execS G F (n + 8) nps ph (negationBlock (R := R) (M := M)
      (SignedWidthCasts.ty bits valid) i a h) src.1).run (.nil, src.2) =
      (.ok (.normal (src.1.set i (Source.intWrap (SignedWidthCasts.ty bits valid) (-x)))),
        (.nil, src.2)) := by
  apply assignment_block_run G F (n+2) nps ph src src i _
    (.ok (Source.intWrap (SignedWidthCasts.ty bits valid) (-x)))
  rw [Checker.SourceAssociation.identity_eval]
  exact SignedNegation.source_local_run bits valid G F n src a x hx read

/-- Full unchecked signed-negation assignment simulation at unchanged FrameRel
frames. Every signed width and input, including its minimum, is retained.
The emitted syntax is a premise; producer selection is a separate obligation. -/
theorem negation_simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (a dest : Source.Idx srcΓ (.int (SignedWidthCasts.ty bits valid)))
    (input out : Idx Γ (.val .int))
    (readMap : m.slot a = ⟨.val .int, input⟩)
    (destMap : m.slot dest = ⟨.val .int, out⟩)
    (h : Source.Conv E.isBase E.mapFree
      (.int (SignedWidthCasts.ty bits valid)) (.int (SignedWidthCasts.ty bits valid)))
    (x : Int) (hx : (SignedWidthCasts.ty bits valid).lo ≤ x ∧
      x ≤ (SignedWidthCasts.ty bits valid).hi) (read : src.1.get a = .int x hx)
    (program : Prog C Γ Γ)
    (emitted : program = .cons (.assignLocal out
      (SignedNegation.negValue bits (.simple (.local input)))) .nil) :
    let run := fun n => (Source.execS G F n nps ph
      (negationBlock (R := R) (M := M) (SignedWidthCasts.ty bits valid) dest a h) src.1).run
        (.nil, src.2)
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m .refl (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge →
      ∃ j, diagramV3.Final m .refl (run j) (program.runF n tgt)) ∧
    FrameRel G F (tgt.setLocal out
      (integerValue (SignedWidthCasts.ty bits valid) ((SignedWidthCasts.ty bits valid).wrap (-x))
        ((SignedWidthCasts.ty bits valid).wrap_mem (-x)))) := by
  let t := SignedWidthCasts.ty bits valid
  let sv : Source.Val E.layout (.int t) := Source.intWrap t (-x)
  let tv := integerValue t (t.wrap (-x)) (t.wrap_mem (-x))
  have family := integerFamily m src.1 tgt.env related t
    (fun _ : Unit => a) (fun _ => input) (fun _ => readMap)
  have value : (SignedNegation.negValue bits (.simple (.local input))).evalT tgt = .ok tv := by
    apply SignedNegation.value_run bits valid tgt _ x hx
    change Except.ok (TEnv.get input tgt.env) = _
    rw [family.read () x hx read]
  have targetRun (n : Nat) : program.runF n tgt =
      .ok (⟨tgt.setLocal out tv, List.prefix_refl _⟩ : Out C tgt.H Γ) := by
    rw [emitted]
    exact assignment_target_run tgt out _ tv value n
  let statement := negationBlock (E := E) (R := R) (M := M) t dest a h
  let run := fun n => (Source.execS G F n nps ph statement src.1).run (.nil, src.2)
  have sourceRun : run 8 = (.ok (.normal (src.1.set dest sv)), (.nil, src.2)) :=
    negation_source G F 0 nps ph src bits valid dest a h x hx read
  have done8 : (run 8).1 ≠ .error .timeout := by rw [sourceRun]; intro impossible; cases impossible
  have final (n : Nat) : diagramV3.Final m .refl (run 8) (program.runF n tgt) := by
    rw [sourceRun, targetRun]
    change (m.wk .refl).Related _ _ _ ∧ globRel src.2 (tgt.setLocal out tv)
    rw [ContextMap.wk_identity]
    exact ⟨m.related_write _ _ _ related dest out destMap sv tv
      ⟨rfl, integer_related t _ _⟩, glob⟩
  have result := simulates_of_completed G F nps ph src tgt statement program m .refl
    8 done8 final
  exact ⟨result.1, result.2.1, result.2.2, frame⟩

/-- Typed quotient/remainder assignment inside an unchecked block. -/
def quotientBlock {E : Source.Env} {R : List Source.STy} {M : Bool} {Γ : Source.RCtx}
    (t : Source.IntTy) (rem : Bool) (i a b : Source.Idx Γ (.int t))
    (h : Source.Conv E.isBase E.mapFree (.int t) (.int t)) :
    Source.RStmt E R M .body Γ Γ :=
  .block (.unchecked (.stmt (.expr (.assign (.local i)
    (.conv (.binary (UnsignedQuotRem.sourceOp rem) (.conv (.local a) h) (.conv (.local b) h)) h))) .nil) .nil)

/-- Unsigned division and remainder retain both outcomes, including exact zero
panic bytes. The target has the real panic guard before assignment and the Source retains
its typed conversions. Producer selection remains a separate obligation. -/
theorem unsigned_quotrem_simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx} {ι : Type}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (si : ι → Source.Idx srcΓ (.int (UnsignedNarrowing.ty bits valid)))
    (ti : ι → Idx Γ (.val .uint)) (mapped : ∀ k, m.slot (si k) = ⟨.val .uint, ti k⟩)
    (dest : Source.Idx srcΓ (.int (UnsignedNarrowing.ty bits valid))) (out : Idx Γ (.val .uint))
    (destMap : m.slot dest = ⟨.val .uint, out⟩) (rem : Bool) (a b : ι) (x y : Int)
    (hx : (UnsignedNarrowing.ty bits valid).lo ≤ x ∧ x ≤ (UnsignedNarrowing.ty bits valid).hi)
    (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
    (readA : src.1.get (si a) = .int x hx) (readB : src.1.get (si b) = .int y hy)
    (h : Source.Conv E.isBase E.mapFree (.int (UnsignedNarrowing.ty bits valid))
      (.int (UnsignedNarrowing.ty bits valid)))
    (program : Prog C Γ Γ) (emitted : program = .cons (UnsignedQuotRemGuard.guard (ti b))
      (.cons (.assignLocal out (UnsignedQuotRem.value rem
        (.simple (.local (ti a))) (.simple (.local (ti b))))) .nil)) :
    let run := fun n => (Source.execS G F n nps ph
      (quotientBlock (R := R) (M := M) (UnsignedNarrowing.ty bits valid) rem dest (si a) (si b) h)
      src.1).run (.nil, src.2)
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m .refl (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge →
      ∃ j, diagramV3.Final m .refl (run j) (program.runF n tgt)) ∧
    (∀ v : PrimTy.uint.Denote, FrameRel G F (tgt.setLocal out v)) := by
  let t := UnsignedNarrowing.ty bits valid
  let statement := quotientBlock (E := E) (R := R) (M := M) t rem dest (si a) (si b) h
  let run := fun n => (Source.execS G F n nps ph statement src.1).run (.nil, src.2)
  have family := integerFamily m src.1 tgt.env related t si ti mapped
  have adapted : Source.evalE G {F with checked := false} 5
      (.conv (.binary (UnsignedQuotRem.sourceOp rem) (.conv (.local (si a)) h)
        (.conv (.local (si b)) h)) h) =
      Source.evalE G {F with checked := false} 3
        (.binary (UnsignedQuotRem.sourceOp rem) (.local (si a)) (.local (si b))) := by
    rw [Checker.SourceAssociation.identity_eval]
    conv => lhs; rw [Source.evalE]
    conv => rhs; rw [Source.evalE]
    cases rem <;> simp only [UnsignedQuotRem.sourceOp, Bool.false_eq_true, ite_false, ite_true,
      reduceCtorEq, decide_false, Bool.false_or, pair_identity]
  by_cases zero : y = 0
  · subst y
    have arithmetic := UnsignedQuotRem.locals_zero bits valid G {F with checked := false}
      0 src tgt rem si ti family a b x hx readA readB
    have sourceRun : run 10 = (.error (.revert (Source.panicData .divZero)), (.nil, src.2)) := by
      apply assignment_block_run G F 4 nps ph src src dest _ (.error (.revert (Source.panicData .divZero)))
      rw [adapted]
      exact arithmetic.1
    have targetRun (n : Nat) : program.runF n tgt =
        .error (THalt.ofData (Source.panicData .divZero)) := by
      have guard := UnsignedQuotRemGuard.guard_zero tgt (ti b)
        (integerValue t 0 (integer_zero_range t)) (family.read b 0 _ readB) rfl
      rw [emitted]
      change TRun.seq (UnsignedQuotRemGuard.guard (ti b)).runR _ tgt = _
      simp only [TRun.seq, show (UnsignedQuotRemGuard.guard (ti b)).runR tgt = _ from guard]
    have done : (run 10).1 ≠ .error .timeout := by rw [sourceRun]; intro impossible; cases impossible
    have final (n : Nat) : diagramV3.Final m .refl (run 10) (program.runF n tgt) := by
      rw [sourceRun, targetRun]
      exact Or.inl rfl
    have result := simulates_of_completed G F nps ph src tgt statement program m .refl 10 done final
    exact ⟨result.1, result.2.1, result.2.2, fun _ => frame⟩
  · have arithmetic := UnsignedQuotRem.locals_transport bits valid G {F with checked := false}
      0 src tgt rem si ti family a b x y hx hy zero readA readB
    let bound := UnsignedQuotRem.result_range bits valid rem x y hx hy zero
    let sv : Source.Val E.layout (.int t) := .int (UnsignedQuotRem.calculate rem x y) bound
    let tv := integerValue t (UnsignedQuotRem.calculate rem x y) bound
    have sourceRun : run 10 = (.ok (.normal (src.1.set dest sv)), (.nil, src.2)) := by
      apply assignment_block_run G F 4 nps ph src src dest _ (.ok sv)
      rw [adapted]
      exact arithmetic.1
    have targetRun (n : Nat) : program.runF n tgt =
        .ok (⟨tgt.setLocal out tv, List.prefix_refl _⟩ : Out C tgt.H Γ) := by
      have guard := UnsignedQuotRemGuard.guard_success tgt (ti b) (integerValue t y hy)
        (family.read b y hy readB) zero
      have assigned : (Stmt.assignLocal out (UnsignedQuotRem.value rem
          (.simple (.local (ti a))) (.simple (.local (ti b))))).run tgt =
          .ok (⟨tgt.setLocal out tv, List.prefix_refl _⟩ : Out C tgt.H Γ) := by
        change (do
          let v ← (UnsignedQuotRem.value rem (.simple (.local (ti a))) (.simple (.local (ti b)))).evalT tgt
          pure (⟨tgt.setLocal out v, List.prefix_refl _⟩ : Out C tgt.H Γ)) = _
        rw [arithmetic.2.1]
        rfl
      rw [emitted]
      change (Prog.cons (UnsignedQuotRemGuard.guard (ti b))
        (.cons (.assignLocal out (UnsignedQuotRem.value rem
          (.simple (.local (ti a))) (.simple (.local (ti b))))) .nil)).run tgt = _
      rw [Prog.run_cons_ok guard, Prog.run_cons_ok assigned, Prog.run_nil]
      rfl
    have done : (run 10).1 ≠ .error .timeout := by rw [sourceRun]; intro impossible; cases impossible
    have final (n : Nat) : diagramV3.Final m .refl (run 10) (program.runF n tgt) := by
      rw [sourceRun, targetRun]
      change (m.wk .refl).Related _ _ _ ∧ globRel src.2 (tgt.setLocal out tv)
      rw [ContextMap.wk_identity]
      exact ⟨m.related_write _ _ _ related dest out destMap sv tv ⟨rfl, arithmetic.2.2⟩, glob⟩
    have result := simulates_of_completed G F nps ph src tgt statement program m .refl 10 done final
    exact ⟨result.1, result.2.1, result.2.2, fun _ => frame⟩

/-- Consume an actual deferred operand by assigning its value after its prefix.
Same-context prefixes retain all writes and heap growth on successful execution. -/
private theorem assignment_operand_run {C : Contract} {Γ : Ctx} {p : PrimTy}
    (steps : Prog C Γ Γ) (value : Val C Γ p) (out : Idx Γ (.val p)) (tgt : State C Γ) :
    (steps.join (.cons (.assignLocal out value) .nil)).run tgt =
      (DeferredSource.Operand.run ⟨Γ, steps, .val value⟩ tgt).map
        (fun q => (⟨q.1.st.setLocal out q.2.view, q.1.ext⟩ : Out C tgt.H Γ)) := by
  rw [DeferredSource.join_run]
  unfold DeferredSource.Operand.run
  rw [Ext.eq_of_depth steps.ext Ext.refl]
  unfold TRun.seq
  dsimp only [Prog.run]
  cases ran : steps.runR tgt with
  | error err => rfl
  | ok reached =>
    simp only [Prog.runR, TRun.seq, TRun.assignLocal, TRun.nil, Src.valueT]
    dsimp only [bind, Except.bind, pure, Except.pure]
    cases value.evalT reached.st <;> rfl

/-- Signed quotient and remainder preserve zero panics and unchecked minimum divided by negative one wrapping.
The emitted operand includes its actual guard; producer selection is separate. -/
theorem signed_quotrem_simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx} {ι : Type}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (si : ι → Source.Idx srcΓ (.int (SignedWidthCasts.ty bits valid)))
    (ti : ι → Idx Γ (.val .int)) (mapped : ∀ k, m.slot (si k) = ⟨.val .int, ti k⟩)
    (dest : Source.Idx srcΓ (.int (SignedWidthCasts.ty bits valid))) (out : Idx Γ (.val .int))
    (destMap : m.slot dest = ⟨.val .int, out⟩) (rem : Bool) (a b : ι) (x y : Int)
    (hx : (SignedWidthCasts.ty bits valid).lo ≤ x ∧ x ≤ (SignedWidthCasts.ty bits valid).hi)
    (hy : (SignedWidthCasts.ty bits valid).lo ≤ y ∧ y ≤ (SignedWidthCasts.ty bits valid).hi)
    (readA : src.1.get (si a) = .int x hx) (readB : src.1.get (si b) = .int y hy)
    (h : Source.Conv E.isBase E.mapFree (.int (SignedWidthCasts.ty bits valid))
      (.int (SignedWidthCasts.ty bits valid)))
    (program : Prog C Γ Γ) (emitted : program =
      (SignedQuotRem.operand bits valid rem false (ti a) (ti b)).code.join
        (.cons (.assignLocal out (SignedQuotRem.value bits valid rem
          (.simple (.local (ti a))) (.simple (.local (ti b))))) .nil)) :
    let run := fun n => (Source.execS G F n nps ph
      (quotientBlock (R := R) (M := M) (SignedWidthCasts.ty bits valid) rem dest (si a) (si b) h)
      src.1).run (.nil, src.2)
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m .refl (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge →
      ∃ j, diagramV3.Final m .refl (run j) (program.runF n tgt)) ∧
    (∀ v : PrimTy.int.Denote, FrameRel G F (tgt.setLocal out v)) := by
  let t := SignedWidthCasts.ty bits valid
  let statement := quotientBlock (E := E) (R := R) (M := M) t rem dest (si a) (si b) h
  let run := fun n => (Source.execS G F n nps ph statement src.1).run (.nil, src.2)
  have family := integerFamily m src.1 tgt.env related t si ti mapped
  have adapted : Source.evalE G {F with checked := false} 5
      (.conv (.binary (UnsignedQuotRem.sourceOp rem) (.conv (.local (si a)) h)
        (.conv (.local (si b)) h)) h) =
      Source.evalE G {F with checked := false} 3
        (.binary (UnsignedQuotRem.sourceOp rem) (.local (si a)) (.local (si b))) := by
    rw [Checker.SourceAssociation.identity_eval]
    conv => lhs; rw [Source.evalE]
    conv => rhs; rw [Source.evalE]
    cases rem <;> simp only [UnsignedQuotRem.sourceOp, Bool.false_eq_true, ite_false, ite_true,
      reduceCtorEq, decide_false, Bool.false_or, pair_identity]
  have targetRun (n : Nat) : program.runF n tgt =
      ((SignedQuotRem.operand bits valid rem false (ti a) (ti b)).run tgt).map
        (fun q => (⟨q.1.st.setLocal out q.2.view, q.1.ext⟩ : Out C tgt.H Γ)) := by
    rw [emitted]
    exact assignment_operand_run
      (SignedQuotRem.operand bits valid rem false (ti a) (ti b)).code
      (SignedQuotRem.value bits valid rem (.simple (.local (ti a))) (.simple (.local (ti b)))) out tgt
  have arithmetic := SignedQuotRem.transport G {F with checked := false} 0 src tgt
    bits valid rem si ti family a b x y hx hy readA readB
  simp only [Bool.false_eq_true, false_and, if_false] at arithmetic
  by_cases zero : y = 0
  · rw [if_pos zero] at arithmetic
    have sourceRun : run 10 = (.error (.revert (Source.panicData .divZero)), (.nil, src.2)) := by
      apply assignment_block_run G F 4 nps ph src src dest _ (.error (.revert (Source.panicData .divZero)))
      rw [adapted]
      exact arithmetic.1
    have done : (run 10).1 ≠ .error .timeout := by rw [sourceRun]; intro impossible; cases impossible
    have final (n : Nat) : diagramV3.Final m .refl (run 10) (program.runF n tgt) := by
      rw [sourceRun, targetRun, arithmetic.2]
      exact Or.inl rfl
    have result := simulates_of_completed G F nps ph src tgt statement program m .refl 10 done final
    exact ⟨result.1, result.2.1, result.2.2, fun _ => frame⟩
  · rw [if_neg zero] at arithmetic
    let sv : Source.Val E.layout (.int t) := Source.intWrap t (SignedQuotRem.calculate rem x y)
    let tv := integerValue t (t.wrap (SignedQuotRem.calculate rem x y))
      (t.wrap_mem (SignedQuotRem.calculate rem x y))
    have sourceRun : run 10 = (.ok (.normal (src.1.set dest sv)), (.nil, src.2)) := by
      apply assignment_block_run G F 4 nps ph src src dest _ (.ok sv)
      rw [adapted]
      exact arithmetic.1
    have done : (run 10).1 ≠ .error .timeout := by rw [sourceRun]; intro impossible; cases impossible
    have final (n : Nat) : diagramV3.Final m .refl (run 10) (program.runF n tgt) := by
      rw [sourceRun, targetRun, arithmetic.2.1]
      change (m.wk .refl).Related _ _ _ ∧ globRel src.2 (tgt.setLocal out tv)
      rw [ContextMap.wk_identity]
      exact ⟨m.related_write _ _ _ related dest out destMap sv tv ⟨rfl, arithmetic.2.2⟩, glob⟩
    have result := simulates_of_completed G F nps ph src tgt statement program m .refl 10 done final
    exact ⟨result.1, result.2.1, result.2.2, fun _ => frame⟩

/-- Consume two private captures inside a block, retaining caller writes and heap growth. -/
private theorem captured_assignment_run {C : Contract} {Γ : Ctx} {p : PrimTy}
    (steps : Prog C Γ (.val p :: .val p :: Γ))
    (value : Val C (.val p :: .val p :: Γ) p) (out : Idx Γ (.val p)) (tgt : State C Γ) :
    (Prog.cons (.block (steps.join (.cons (.assignLocal (.there (.there out)) value) .nil))) .nil).run tgt =
      (DeferredSource.Operand.run ⟨_, steps, .val value⟩ tgt).map
        (fun q => (⟨q.1.st.setLocal out q.2.view, q.1.ext⟩ : Out C tgt.H Γ)) := by
  change TRun.seq (TRun.block _ ((steps.join _).run)) TRun.nil tgt = _
  unfold TRun.seq TRun.block
  dsimp only
  rw [DeferredSource.join_run]
  unfold DeferredSource.Operand.run
  rw [Ext.eq_of_depth (steps.join (.cons (.assignLocal (.there (.there out)) value) .nil)).ext
    (.push (.push .refl)), Ext.eq_of_depth steps.ext (.push (.push .refl))]
  unfold TRun.seq
  dsimp only [Prog.run]
  cases ran : steps.runR tgt with
  | error err => rfl
  | ok reached =>
    simp only [Prog.runR, TRun.seq, TRun.assignLocal, TRun.nil, Src.valueT]
    dsimp only [bind, Except.bind, pure, Except.pure]
    cases value.evalT reached.st <;> rfl

/-- The left operand writes a caller local; the right read follows the actual pipeline order. -/
def effectArithmeticBlock {E : Source.Env} {R : List Source.STy} {M : Bool} {Γ : Source.RCtx}
    (t : Source.IntTy) (op : RingOp) (dest i a : Source.Idx Γ (.int t)) :
    Source.RStmt E R M .body Γ Γ :=
  .block (.unchecked (.stmt (.expr (.assign (.local dest)
    (.binary op.source (.assign (.local i) (.local a)) (.local i)))) .nil) .nil)

/-- Unchecked assignment-read arithmetic retains both writes, both pipelines and arbitrary
aliasing. The two target captures are scoped away, never substituted for caller locals.
Producer selection and nested typing conversions remain separate obligations. -/
theorem effect_arithmetic_simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx} {ι : Type}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (t : Source.IntTy) (op : RingOp)
    (si : ι → Source.Idx srcΓ (.int t)) (ti : ι → Idx Γ (.val (integerPrim t)))
    (mapped : ∀ k, m.slot (si k) = ⟨.val (integerPrim t), ti k⟩)
    (dest : Source.Idx srcΓ (.int t)) (out : Idx Γ (.val (integerPrim t)))
    (destMap : m.slot dest = ⟨.val (integerPrim t), out⟩)
    (i a : ι) (x y : Int) (hx : t.lo ≤ x ∧ x ≤ t.hi) (hy : t.lo ≤ y ∧ y ≤ t.hi)
    (readA : src.1.get (si a) = .int x hx) (readI : src.1.get (si i) = .int y hy)
    (program : Prog C Γ Γ) (emitted : program = .cons (.block
      ((CheckedAssignment.operand t op false G.pipeline (ti i) (ti a)).code.join
        (.cons (.assignLocal (.there (.there out))
          (wrappingValue t op (.simple (.local .here)) (.simple (.local (.there .here))))) .nil))) .nil) :
    let run := fun n => (Source.execS G F n nps ph
      (effectArithmeticBlock (R := R) (M := M) t op dest (si i) (si a)) src.1).run (.nil, src.2)
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m .refl (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge →
      ∃ j, diagramV3.Final m .refl (run j) (program.runF n tgt)) ∧
    (∀ v, FrameRel G F ((tgt.setLocal (ti i) (integerValue t x hx)).setLocal out v)) := by
  let result := op.calculate x (if G.pipeline = .legacy then y else x)
  let sv : Source.Val E.layout (.int t) := Source.intWrap t result
  let tv := integerValue t (t.wrap result) (t.wrap_mem result)
  have family := integerFamily m src.1 tgt.env related t si ti mapped
  have arith := CheckedAssignment.transport G {F with checked := false} 0 src tgt t op
    si ti family i a x y hx hy readA readI
  simp only [Bool.false_eq_true, false_and, if_false, not_false_eq_true, true_implies] at arith
  have targetRun (n : Nat) : program.runF n tgt =
      .ok (⟨(tgt.setLocal (ti i) (integerValue t x hx)).setLocal out tv,
        List.prefix_refl _⟩ : Out C tgt.H Γ) := by
    have bridge := captured_assignment_run
      (CheckedAssignment.operand t op false G.pipeline (ti i) (ti a)).code
      (wrappingValue t op (.simple (.local .here)) (.simple (.local (.there .here)))) out tgt
    change _ = ((CheckedAssignment.operand t op false G.pipeline (ti i) (ti a)).run tgt).map
      (fun q => (⟨q.1.st.setLocal out q.2.view, q.1.ext⟩ : Out C tgt.H Γ)) at bridge
    rw [arith.2.1] at bridge
    have fuel : program.runF n tgt = program.run tgt := by
      rw [emitted]
      cases G.pipeline <;> rfl
    rw [fuel, emitted]
    exact bridge
  let statement := effectArithmeticBlock (E := E) (R := R) (M := M) t op dest (si i) (si a)
  let run := fun n => (Source.execS G F n nps ph statement src.1).run (.nil, src.2)
  have sourceRun : run 9 =
      (.ok (.normal ((src.1.set (si i) (.int x hx)).set dest sv)), (.nil, src.2)) :=
    assignment_block_run G F 3 nps ph src (src.1.set (si i) (.int x hx), src.2) dest _ (.ok sv) arith.1
  have done9 : (run 9).1 ≠ .error .timeout := by rw [sourceRun]; intro h; cases h
  have final (n : Nat) : diagramV3.Final m .refl (run 9) (program.runF n tgt) := by
    rw [sourceRun, targetRun]
    change (m.wk .refl).Related _ _ _ ∧ globRel src.2 _
    rw [ContextMap.wk_identity]
    have wrote : m.Related (fun τ u => diagramV3.valRel τ u)
        (src.1.set (si i) (.int x hx)) (tgt.setLocal (ti i) (integerValue t x hx)).env :=
      m.related_write _ _ _ related (si i) (ti i) (mapped i)
        (.int x hx) (integerValue t x hx) ⟨rfl, integer_related t x hx⟩
    exact ⟨m.related_write _ _ _ wrote dest out destMap sv tv ⟨rfl, arith.2.2.1⟩, glob⟩
  have completed := simulates_of_completed G F nps ph src tgt statement program m .refl 9 done9 final
  exact ⟨completed.1, completed.2.1, completed.2.2, fun _ => frame⟩

/-- Removing the inner assignment conversion preserves both pipeline orders and writes.
The right operand is a local read, so its extra positive horizon is immaterial. -/
theorem effect_pair_identity {E : Source.Env} {Γ : Source.RCtx} {τ : Source.STy}
    (G : Source.Glob E) (F : Source.Fr) (n : Nat) (i a : Source.Idx Γ τ)
    (h : Source.Conv E.isBase E.mapFree τ τ) :
    Source.evalPair G F (n + 4) (.assign (.local i) (.conv (.local a) h)) (.local i) =
      Source.evalPair G F (n + 3) (.assign (.local i) (.local a)) (.local i) := by
  cases G.pipeline <;> simp only [Source.evalPair, assignment_identity] <;> rfl

/-- The four conversions retained by typing cost three horizons along the longest path.
This is equality of complete actions, including operand effects and failures. -/
theorem effect_rhs_identity {E : Source.Env} {Γ : Source.RCtx} {τ : Source.STy}
    (G : Source.Glob E) (F : Source.Fr) (n : Nat) (op : RingOp)
    (i a : Source.Idx Γ τ) (h : Source.Conv E.isBase E.mapFree τ τ) :
    Source.evalE G F (n + 7) (.conv (.binary op.source
      (.conv (.assign (.local i) (.conv (.local a) h)) h) (.conv (.local i) h)) h) =
      Source.evalE G F (n + 4) (.binary op.source (.assign (.local i) (.local a)) (.local i)) := by
  rw [Checker.SourceAssociation.identity_eval, ring_identity G F (n + 2)]
  conv => lhs; rw [Source.evalE]
  conv => rhs; rw [Source.evalE]
  cases op <;> simp only [RingOp.source, reduceCtorEq, decide_false, Bool.false_or,
    Bool.false_eq_true, ite_false, effect_pair_identity]

/-- The resolved assignment-read block with every typing conversion retained. -/
def convertedEffectArithmeticBlock {E : Source.Env} {R : List Source.STy} {M : Bool}
    {Γ : Source.RCtx} (t : Source.IntTy) (op : RingOp) (dest i a : Source.Idx Γ (.int t))
    (h : Source.Conv E.isBase E.mapFree (.int t) (.int t)) : Source.RStmt E R M .body Γ Γ :=
  .block (.unchecked (.stmt (.expr (.assign (.local dest) (.conv (.binary op.source
    (.conv (.assign (.local i) (.conv (.local a) h)) h) (.conv (.local i) h)) h))) .nil) .nil)

/-- Full action equality of the typed and bare effectful blocks at their respective horizons. -/
theorem converted_effect_block_identity {E : Source.Env} {R : List Source.STy} {M : Bool}
    {Γ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr) (n nps : Nat)
    (ph : Option (Source.Ph E)) (ls : Source.Locals E.layout Γ)
    (t : Source.IntTy) (op : RingOp) (dest i a : Source.Idx Γ (.int t))
    (h : Source.Conv E.isBase E.mapFree (.int t) (.int t)) :
    Source.execS G F (n + 12) nps ph (convertedEffectArithmeticBlock (R := R) (M := M)
      t op dest i a h) ls =
      Source.execS G F (n + 9) nps ph (effectArithmeticBlock (R := R) (M := M) t op dest i a) ls := by
  have assigned : Source.evalE G {F with checked := false} (n + 8)
      (.assign (.local dest) (.conv (.binary op.source
        (.conv (.assign (.local i) (.conv (.local a) h)) h) (.conv (.local i) h)) h)) =
      Source.evalE G {F with checked := false} (n + 5)
        (.assign (.local dest) (.binary op.source (.assign (.local i) (.local a)) (.local i))) := by
    conv => lhs; rw [Source.evalE]
    conv => rhs; rw [Source.evalE]
    rw [effect_rhs_identity]
    simp only [Source.evalLoc, pure_bind, Source.writeLoc]
  simp only [convertedEffectArithmeticBlock, effectArithmeticBlock, Source.execS, Source.execItems]
  rw [assigned]

/-- Conversion-bearing assignment-read simulation with the unchanged diagram and frame.
This links typed Source syntax to the operational case, not to an unapproved producer. -/
theorem converted_effect_arithmetic_simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx} {ι : Type}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (t : Source.IntTy) (op : RingOp)
    (si : ι → Source.Idx srcΓ (.int t)) (ti : ι → Idx Γ (.val (integerPrim t)))
    (mapped : ∀ k, m.slot (si k) = ⟨.val (integerPrim t), ti k⟩)
    (dest : Source.Idx srcΓ (.int t)) (out : Idx Γ (.val (integerPrim t)))
    (destMap : m.slot dest = ⟨.val (integerPrim t), out⟩)
    (i a : ι) (x y : Int) (hx : t.lo ≤ x ∧ x ≤ t.hi) (hy : t.lo ≤ y ∧ y ≤ t.hi)
    (readA : src.1.get (si a) = .int x hx) (readI : src.1.get (si i) = .int y hy)
    (program : Prog C Γ Γ) (emitted : program = .cons (.block
      ((CheckedAssignment.operand t op false G.pipeline (ti i) (ti a)).code.join
        (.cons (.assignLocal (.there (.there out))
          (wrappingValue t op (.simple (.local .here)) (.simple (.local (.there .here))))) .nil))) .nil)
    (h : Source.Conv E.isBase E.mapFree (.int t) (.int t)) :
    let run := fun n => (Source.execS G F n nps ph
      (convertedEffectArithmeticBlock (R := R) (M := M) t op dest (si i) (si a) h) src.1).run (.nil, src.2)
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m .refl (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge →
      ∃ j, diagramV3.Final m .refl (run j) (program.runF n tgt)) ∧
    (∀ v, FrameRel G F ((tgt.setLocal (ti i) (integerValue t x hx)).setLocal out v)) := by
  have base := effect_arithmetic_simulates (R := R) (M := M) G F nps ph src tgt m related glob frame
    t op si ti mapped dest out destMap i a x y hx hy readA readI program emitted
  let bareRun := fun n => (Source.execS G F n nps ph
    (effectArithmeticBlock (R := R) (M := M) t op dest (si i) (si a)) src.1).run (.nil, src.2)
  let statement := convertedEffectArithmeticBlock (E := E) (R := R) (M := M)
    t op dest (si i) (si a) h
  let run := fun n => (Source.execS G F n nps ph statement src.1).run (.nil, src.2)
  have bridge : run 12 = bareRun 9 := congrArg (fun action => action.run (.nil, src.2))
    (converted_effect_block_identity G F 0 nps ph src.1 t op dest (si i) (si a) h)
  have arith := CheckedAssignment.transport G {F with checked := false} 0 src tgt t op si ti
    (integerFamily m src.1 tgt.env related t si ti mapped) i a x y hx hy readA readI
  simp only [Bool.false_eq_true, false_and, if_false] at arith
  have sourceRun := assignment_block_run (R := R) (M := M) G F 3 nps ph src
    (src.1.set (si i) (.int x hx), src.2) dest _
    (.ok (Source.intWrap t (op.calculate x (if G.pipeline = .legacy then y else x)))) arith.1
  have done9 : (bareRun 9).1 ≠ .error .timeout := by
    change ((Source.execS G F 9 nps ph _ src.1).run (.nil, src.2)).1 ≠ _
    simp only [effectArithmeticBlock]
    rw [sourceRun]
    intro impossible
    cases impossible
  have done12 : (run 12).1 ≠ .error .timeout := by rw [bridge]; exact done9
  have final (n : Nat) : diagramV3.Final m .refl (run 12) (program.runF n tgt) := by
    rw [bridge]
    have same : program.runF n tgt = program.runF (diagramV3.fuel 9) tgt := by
      rw [emitted]
      cases G.pipeline <;> rfl
    rw [same]
    exact base.1 9 done9
  have completed := simulates_of_completed G F nps ph src tgt statement program m .refl 12 done12 final
  exact ⟨completed.1, completed.2.1, completed.2.2, base.2.2.2⟩

/-- Unchecked local power assignment. The exponent retains its own unsigned
width, and the assignment retains its identity conversion. -/
def powerBlock {E : Source.Env} {R : List Source.STy} {M : Bool} {Γ : Source.RCtx}
    (t : Source.IntTy) (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest a : Source.Idx Γ (.int t))
    (b : Source.Idx Γ (.int (UnsignedNarrowing.ty bits valid)))
    (h : Source.Conv E.isBase E.mapFree (.int t) (.int t)) :
    Source.RStmt E R M .body Γ Γ :=
  .block (.unchecked (.stmt (.expr (.assign (.local dest)
    (.conv (.shiftLike .exp (.local a) (.local b) rfl) h))) .nil) .nil)

/-- Power assignment satisfies the forward, stability and backward clauses at
FrameRel frames, for every base width/sign and typed unsigned exponent width.
The exponent cutoff follows from its type, with no extra bound premise.
Actual producer selection and general effectful operands remain separate. -/
theorem power_simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (t : Source.IntTy) (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest a : Source.Idx srcΓ (.int t))
    (b : Source.Idx srcΓ (.int (UnsignedNarrowing.ty bits valid)))
    (out input : Idx Γ (.val (integerPrim t))) (exponent : Idx Γ (.val .uint))
    (destMap : m.slot dest = ⟨.val (integerPrim t), out⟩)
    (baseMap : m.slot a = ⟨.val (integerPrim t), input⟩)
    (exponentMap : m.slot b = ⟨.val .uint, exponent⟩)
    (h : Source.Conv E.isBase E.mapFree (.int t) (.int t))
    (x y : Int) (hx : t.lo ≤ x ∧ x ≤ t.hi)
    (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
    (readA : src.1.get a = .int x hx) (readB : src.1.get b = .int y hy)
    (program : Prog C Γ Γ) (emitted : program = .cons (.assignLocal out
      (TypedPower.value t (.simple (.local input)) (.simple (.local exponent)))) .nil) :
    let run := fun n => (Source.execS G F n nps ph
      (powerBlock (R := R) (M := M) t bits valid dest a b h) src.1).run (.nil, src.2)
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m .refl (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge →
      ∃ j, diagramV3.Final m .refl (run j) (program.runF n tgt)) ∧
    FrameRel G F (tgt.setLocal out
      (integerValue t (t.wrap (x ^ y.toNat)) (t.wrap_mem (x ^ y.toNat)))) := by
  let sv : Source.Val E.layout (.int t) := Source.intWrap t (x ^ y.toNat)
  let tv := integerValue t (t.wrap (x ^ y.toNat)) (t.wrap_mem (x ^ y.toNat))
  have baseFamily := integerFamily m src.1 tgt.env related t
    (fun _ : Unit => a) (fun _ => input) (fun _ => baseMap)
  have exponentFamily := integerFamily m src.1 tgt.env related
    (UnsignedNarrowing.ty bits valid) (fun _ : Unit => b)
    (fun _ => exponent) (fun _ => exponentMap)
  have arithmetic := TypedPower.transport G F 0 src tgt t bits valid a b input exponent
    x y hx hy readA readB (baseFamily.read () x hx readA) (exponentFamily.read () y hy readB)
  let statement := powerBlock (E := E) (R := R) (M := M) t bits valid dest a b h
  let run := fun n => (Source.execS G F n nps ph statement src.1).run (.nil, src.2)
  have sourceRun : run 9 = (.ok (.normal (src.1.set dest sv)), (.nil, src.2)) := by
    apply assignment_block_run G F 3 nps ph src src dest _ (.ok sv)
    rw [Checker.SourceAssociation.identity_eval]
    exact arithmetic.1
  have targetRun (n : Nat) : program.runF n tgt =
      .ok (⟨tgt.setLocal out tv, List.prefix_refl _⟩ : Out C tgt.H Γ) := by
    rw [emitted]
    exact assignment_target_run tgt out _ tv arithmetic.2.1 n
  have done : (run 9).1 ≠ .error .timeout := by
    rw [sourceRun]
    intro impossible
    cases impossible
  have final (n : Nat) : diagramV3.Final m .refl (run 9) (program.runF n tgt) := by
    rw [sourceRun, targetRun]
    change (m.wk .refl).Related _ _ _ ∧ globRel src.2 (tgt.setLocal out tv)
    rw [ContextMap.wk_identity]
    exact ⟨m.related_write _ _ _ related dest out destMap sv tv ⟨rfl, arithmetic.2.2⟩, glob⟩
  have result := simulates_of_completed G F nps ph src tgt statement program m .refl 9 done final
  exact ⟨result.1, result.2.1, result.2.2, frame⟩

/-- A conversion on the left preserves effects when the right operand is a local.
The local read is unchanged by the extra positive evaluation horizon. -/
theorem pair_left_local_identity {E : Source.Env} {Γ : Source.RCtx} {σ τ : Source.STy}
    (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (a : Source.RExpr E Γ σ) (b : Source.Idx Γ τ)
    (h : Source.Conv E.isBase E.mapFree σ σ) :
    Source.evalPair G F (n + 3) (.conv a h) (.local b) =
      Source.evalPair G F (n + 2) a (.local b) := by
  cases G.pipeline <;> simp only [Source.evalPair, Checker.SourceAssociation.identity_eval] <;> rfl

/-- Typed power retains its base conversion as well as the assignment conversion. -/
def convertedPowerBlock {E : Source.Env} {R : List Source.STy} {M : Bool} {Γ : Source.RCtx}
    (t : Source.IntTy) (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest a : Source.Idx Γ (.int t))
    (b : Source.Idx Γ (.int (UnsignedNarrowing.ty bits valid)))
    (h : Source.Conv E.isBase E.mapFree (.int t) (.int t)) :
    Source.RStmt E R M .body Γ Γ :=
  .block (.unchecked (.stmt (.expr (.assign (.local dest)
    (.conv (.shiftLike .exp (.conv (.local a) h) (.local b) rfl) h))) .nil) .nil)

/-- Full power-block action equality, including failures and both pipeline orders. -/
theorem converted_power_block_identity {E : Source.Env} {R : List Source.STy} {M : Bool}
    {Γ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr) (n nps : Nat)
    (ph : Option (Source.Ph E)) (ls : Source.Locals E.layout Γ)
    (t : Source.IntTy) (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest a : Source.Idx Γ (.int t))
    (b : Source.Idx Γ (.int (UnsignedNarrowing.ty bits valid)))
    (h : Source.Conv E.isBase E.mapFree (.int t) (.int t)) :
    Source.execS G F (n + 10) nps ph
      (convertedPowerBlock (R := R) (M := M) t bits valid dest a b h) ls =
      Source.execS G F (n + 9) nps ph (powerBlock (R := R) (M := M) t bits valid dest a b h) ls := by
  have rhs : Source.evalE G {F with checked := false} (n + 5)
      (.conv (.shiftLike .exp (.conv (.local a) h) (.local b) rfl) h) =
      Source.evalE G {F with checked := false} (n + 4)
        (.conv (.shiftLike .exp (.local a) (.local b) rfl) h) := by
    simp only [Checker.SourceAssociation.identity_eval]
    conv => lhs; rw [Source.evalE]
    conv => rhs; rw [Source.evalE]
    rw [pair_left_local_identity]
  simp only [convertedPowerBlock, powerBlock, Source.execS, Source.execItems]
  conv => lhs; rw [Source.evalE]
  conv => rhs; rw [Source.evalE]
  rw [rhs]
  simp only [Source.evalLoc, pure_bind, Source.writeLoc]

/-- Exact typed-power simulation at FrameRel frames, for all base widths/signs
and unsigned exponent widths. No numerical exponent cutoff is assumed. -/
theorem converted_power_simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (t : Source.IntTy) (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest a : Source.Idx srcΓ (.int t))
    (b : Source.Idx srcΓ (.int (UnsignedNarrowing.ty bits valid)))
    (out input : Idx Γ (.val (integerPrim t))) (exponent : Idx Γ (.val .uint))
    (destMap : m.slot dest = ⟨.val (integerPrim t), out⟩)
    (baseMap : m.slot a = ⟨.val (integerPrim t), input⟩)
    (exponentMap : m.slot b = ⟨.val .uint, exponent⟩)
    (h : Source.Conv E.isBase E.mapFree (.int t) (.int t))
    (x y : Int) (hx : t.lo ≤ x ∧ x ≤ t.hi)
    (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
    (readA : src.1.get a = .int x hx) (readB : src.1.get b = .int y hy)
    (program : Prog C Γ Γ) (emitted : program = .cons (.assignLocal out
      (TypedPower.value t (.simple (.local input)) (.simple (.local exponent)))) .nil) :
    let run := fun n => (Source.execS G F n nps ph
      (convertedPowerBlock (R := R) (M := M) t bits valid dest a b h) src.1).run (.nil, src.2)
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m .refl (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge →
      ∃ j, diagramV3.Final m .refl (run j) (program.runF n tgt)) ∧
    FrameRel G F (tgt.setLocal out
      (integerValue t (t.wrap (x ^ y.toNat)) (t.wrap_mem (x ^ y.toNat)))) := by
  have base := power_simulates (R := R) (M := M) G F nps ph src tgt m related glob frame
    t bits valid dest a b out input exponent destMap baseMap exponentMap h x y hx hy
    readA readB program emitted
  let bareRun := fun n => (Source.execS G F n nps ph
    (powerBlock (R := R) (M := M) t bits valid dest a b h) src.1).run (.nil, src.2)
  let statement := convertedPowerBlock (E := E) (R := R) (M := M) t bits valid dest a b h
  let run := fun n => (Source.execS G F n nps ph statement src.1).run (.nil, src.2)
  have bridge : run 10 = bareRun 9 := congrArg (fun action => action.run (.nil, src.2))
    (converted_power_block_identity G F 0 nps ph src.1 t bits valid dest a b h)
  have arithmetic := TypedPower.transport G F 0 src tgt t bits valid a b input exponent
    x y hx hy readA readB
    ((integerFamily m src.1 tgt.env related t (fun _ : Unit => a)
      (fun _ => input) (fun _ => baseMap)).read () x hx readA)
    ((integerFamily m src.1 tgt.env related (UnsignedNarrowing.ty bits valid)
      (fun _ : Unit => b) (fun _ => exponent) (fun _ => exponentMap)).read () y hy readB)
  have sourceRun : bareRun 9 =
      (.ok (.normal (src.1.set dest (Source.intWrap t (x ^ y.toNat)))), (.nil, src.2)) := by
    apply assignment_block_run G F 3 nps ph src src dest _ (.ok _)
    rw [Checker.SourceAssociation.identity_eval]
    exact arithmetic.1
  have done9 : (bareRun 9).1 ≠ .error .timeout := by
    rw [sourceRun]
    intro impossible
    cases impossible
  have done10 : (run 10).1 ≠ .error .timeout := by rw [bridge]; exact done9
  have final (n : Nat) : diagramV3.Final m .refl (run 10) (program.runF n tgt) := by
    rw [bridge]
    have same : program.runF n tgt = program.runF (diagramV3.fuel 9) tgt := by rw [emitted]; rfl
    rw [same]
    exact base.1 9 done9
  have completed := simulates_of_completed G F nps ph src tgt statement program m .refl 10 done10 final
  exact ⟨completed.1, completed.2.1, completed.2.2, base.2.2.2⟩

/-- Assignment-read quotient/remainder with the caller write inside the left operand. -/
def effectQuotientBlock {E : Source.Env} {R : List Source.STy} {M : Bool} {Γ : Source.RCtx}
    (t : Source.IntTy) (rem : Bool) (dest i a : Source.Idx Γ (.int t)) :
    Source.RStmt E R M .body Γ Γ :=
  .block (.unchecked (.stmt (.expr (.assign (.local dest)
    (.binary (UnsignedQuotRem.sourceOp rem)
      (.assign (.local i) (.local a)) (.local i)))) .nil) .nil)

/-- Signed quotient/remainder retains operand writes, pipeline order, aliases and exact
zero panic data. Division of the minimum by -1 wraps in unchecked division. The guard tests the selected
post-evaluation divisor, not necessarily its initial local value. -/
theorem signed_effect_quotrem_simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx} {ι : Type}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (si : ι → Source.Idx srcΓ (.int (SignedWidthCasts.ty bits valid)))
    (ti : ι → Idx Γ (.val .int)) (mapped : ∀ k, m.slot (si k) = ⟨.val .int, ti k⟩)
    (dest : Source.Idx srcΓ (.int (SignedWidthCasts.ty bits valid))) (out : Idx Γ (.val .int))
    (destMap : m.slot dest = ⟨.val .int, out⟩) (rem : Bool) (i a : ι) (x y : Int)
    (hx : (SignedWidthCasts.ty bits valid).lo ≤ x ∧ x ≤ (SignedWidthCasts.ty bits valid).hi)
    (hy : (SignedWidthCasts.ty bits valid).lo ≤ y ∧ y ≤ (SignedWidthCasts.ty bits valid).hi)
    (readA : src.1.get (si a) = .int x hx) (readI : src.1.get (si i) = .int y hy)
    (program : Prog C Γ Γ) (emitted : program = .cons (.block
      ((SignedQuotRem.assignmentOperand bits valid rem false G.pipeline (ti i) (ti a)).code.join
        (.cons (.assignLocal (.there (.there out)) (SignedQuotRem.value bits valid rem
          (.simple (.local .here)) (.simple (.local (.there .here))))) .nil))) .nil) :
    let run := fun n => (Source.execS G F n nps ph
      (effectQuotientBlock (R := R) (M := M) (SignedWidthCasts.ty bits valid)
        rem dest (si i) (si a)) src.1).run (.nil, src.2)
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m .refl (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge →
      ∃ j, diagramV3.Final m .refl (run j) (program.runF n tgt)) ∧
    (∀ v, FrameRel G F ((tgt.setLocal (ti i)
      (integerValue (SignedWidthCasts.ty bits valid) x hx)).setLocal out v)) := by
  let t := SignedWidthCasts.ty bits valid
  let z := if G.pipeline = .legacy then y else x
  let statement := effectQuotientBlock (E := E) (R := R) (M := M) t rem dest (si i) (si a)
  let run := fun n => (Source.execS G F n nps ph statement src.1).run (.nil, src.2)
  have arithmetic := SignedQuotRem.assignment_transport G {F with checked := false} 0 src tgt
    bits valid rem si ti (integerFamily m src.1 tgt.env related t si ti mapped) i a
    x y hx hy readA readI
  dsimp only at arithmetic
  simp only [Bool.false_eq_true, false_and, if_false, not_false_eq_true, true_implies] at arithmetic
  have targetRun (n : Nat) : program.runF n tgt =
      ((SignedQuotRem.assignmentOperand bits valid rem false G.pipeline (ti i) (ti a)).run tgt).map
        (fun q => (⟨q.1.st.setLocal out q.2.view, q.1.ext⟩ : Out C tgt.H Γ)) := by
    have bridge := captured_assignment_run
      (SignedQuotRem.assignmentOperand bits valid rem false G.pipeline (ti i) (ti a)).code
      (SignedQuotRem.value bits valid rem (.simple (.local .here))
        (.simple (.local (.there .here)))) out tgt
    have fuel : program.runF n tgt = program.run tgt := by
      rw [emitted]
      cases G.pipeline <;> rfl
    rw [fuel, emitted]
    exact bridge
  by_cases zero : z = 0
  · rw [if_pos zero, if_pos zero] at arithmetic
    have sourceRun : run 9 = (.error (.revert (Source.panicData .divZero)), (.nil, src.2)) :=
      assignment_block_run G F 3 nps ph src (src.1.set (si i) (.int x hx), src.2) dest _
        (.error (.revert (Source.panicData .divZero))) arithmetic.1
    have done : (run 9).1 ≠ .error .timeout := by rw [sourceRun]; intro impossible; cases impossible
    have final (n : Nat) : diagramV3.Final m .refl (run 9) (program.runF n tgt) := by
      rw [sourceRun, targetRun, arithmetic.2.1]
      exact Or.inl rfl
    have result := simulates_of_completed G F nps ph src tgt statement program m .refl 9 done final
    exact ⟨result.1, result.2.1, result.2.2, fun _ => frame⟩
  · rw [if_neg zero, if_neg zero] at arithmetic
    let sv : Source.Val E.layout (.int t) := Source.intWrap t (SignedQuotRem.calculate rem x z)
    let tv := integerValue t (t.wrap (SignedQuotRem.calculate rem x z))
      (t.wrap_mem (SignedQuotRem.calculate rem x z))
    have sourceRun : run 9 =
        (.ok (.normal ((src.1.set (si i) (.int x hx)).set dest sv)), (.nil, src.2)) :=
      assignment_block_run G F 3 nps ph src (src.1.set (si i) (.int x hx), src.2) dest _ (.ok sv) arithmetic.1
    have done : (run 9).1 ≠ .error .timeout := by rw [sourceRun]; intro impossible; cases impossible
    have final (n : Nat) : diagramV3.Final m .refl (run 9) (program.runF n tgt) := by
      rw [sourceRun, targetRun, arithmetic.2.1]
      change (m.wk .refl).Related _ _ _ ∧ globRel src.2 _
      rw [ContextMap.wk_identity]
      have wrote : m.Related (fun τ u => diagramV3.valRel τ u)
          (src.1.set (si i) (.int x hx)) (tgt.setLocal (ti i) (integerValue t x hx)).env :=
        m.related_write _ _ _ related (si i) (ti i) (mapped i)
          (.int x hx) (integerValue t x hx) ⟨rfl, integer_related t x hx⟩
      exact ⟨m.related_write _ _ _ wrote dest out destMap sv tv
        ⟨rfl, arithmetic.2.2.1 zero⟩, glob⟩
    have result := simulates_of_completed G F nps ph src tgt statement program m .refl 9 done final
    exact ⟨result.1, result.2.1, result.2.2, fun _ => frame⟩

/-- The four typing conversions preserve the complete quotient/remainder RHS action,
including writes before a zero-divisor panic and either operand evaluation order. -/
theorem effect_quotient_rhs_identity {E : Source.Env} {Γ : Source.RCtx} {τ : Source.STy}
    (G : Source.Glob E) (F : Source.Fr) (n : Nat) (rem : Bool)
    (i a : Source.Idx Γ τ) (h : Source.Conv E.isBase E.mapFree τ τ) :
    Source.evalE G F (n + 7) (.conv (.binary (UnsignedQuotRem.sourceOp rem)
      (.conv (.assign (.local i) (.conv (.local a) h)) h) (.conv (.local i) h)) h) =
      Source.evalE G F (n + 4)
        (.binary (UnsignedQuotRem.sourceOp rem) (.assign (.local i) (.local a)) (.local i)) := by
  rw [Checker.SourceAssociation.identity_eval]
  conv => lhs; rw [Source.evalE]
  conv => rhs; rw [Source.evalE]
  cases rem <;> simp only [UnsignedQuotRem.sourceOp, Bool.false_eq_true, ite_false, ite_true,
    reduceCtorEq, decide_false, Bool.false_or, pair_identity, effect_pair_identity]

/-- Resolved assignment-read quotient/remainder with all four typing conversions. -/
def convertedEffectQuotientBlock {E : Source.Env} {R : List Source.STy} {M : Bool}
    {Γ : Source.RCtx} (t : Source.IntTy) (rem : Bool) (dest i a : Source.Idx Γ (.int t))
    (h : Source.Conv E.isBase E.mapFree (.int t) (.int t)) : Source.RStmt E R M .body Γ Γ :=
  .block (.unchecked (.stmt (.expr (.assign (.local dest)
    (.conv (.binary (UnsignedQuotRem.sourceOp rem)
      (.conv (.assign (.local i) (.conv (.local a) h)) h) (.conv (.local i) h)) h))) .nil) .nil)

/-- Complete block actions agree at the typing-adjusted horizons, without a success premise. -/
theorem converted_effect_quotient_block_identity {E : Source.Env} {R : List Source.STy} {M : Bool}
    {Γ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr) (n nps : Nat)
    (ph : Option (Source.Ph E)) (ls : Source.Locals E.layout Γ)
    (t : Source.IntTy) (rem : Bool) (dest i a : Source.Idx Γ (.int t))
    (h : Source.Conv E.isBase E.mapFree (.int t) (.int t)) :
    Source.execS G F (n + 12) nps ph (convertedEffectQuotientBlock (R := R) (M := M)
      t rem dest i a h) ls =
      Source.execS G F (n + 9) nps ph (effectQuotientBlock (R := R) (M := M) t rem dest i a) ls := by
  have assigned : Source.evalE G {F with checked := false} (n + 8)
      (.assign (.local dest) (.conv (.binary (UnsignedQuotRem.sourceOp rem)
        (.conv (.assign (.local i) (.conv (.local a) h)) h) (.conv (.local i) h)) h)) =
      Source.evalE G {F with checked := false} (n + 5)
        (.assign (.local dest) (.binary (UnsignedQuotRem.sourceOp rem)
          (.assign (.local i) (.local a)) (.local i))) := by
    conv => lhs; rw [Source.evalE]
    conv => rhs; rw [Source.evalE]
    rw [effect_quotient_rhs_identity]
    simp only [Source.evalLoc, pure_bind, Source.writeLoc]
  simp only [convertedEffectQuotientBlock, effectQuotientBlock, Source.execS, Source.execItems]
  rw [assigned]

/-- Typed signed effect simulation retains all three run clauses and the frame,
including selected-divisor zero panics. Actual producer selection remains separate. -/
theorem converted_signed_effect_quotrem_simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx} {ι : Type}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (si : ι → Source.Idx srcΓ (.int (SignedWidthCasts.ty bits valid)))
    (ti : ι → Idx Γ (.val .int)) (mapped : ∀ k, m.slot (si k) = ⟨.val .int, ti k⟩)
    (dest : Source.Idx srcΓ (.int (SignedWidthCasts.ty bits valid))) (out : Idx Γ (.val .int))
    (destMap : m.slot dest = ⟨.val .int, out⟩) (rem : Bool) (i a : ι) (x y : Int)
    (hx : (SignedWidthCasts.ty bits valid).lo ≤ x ∧ x ≤ (SignedWidthCasts.ty bits valid).hi)
    (hy : (SignedWidthCasts.ty bits valid).lo ≤ y ∧ y ≤ (SignedWidthCasts.ty bits valid).hi)
    (readA : src.1.get (si a) = .int x hx) (readI : src.1.get (si i) = .int y hy)
    (program : Prog C Γ Γ) (emitted : program = .cons (.block
      ((SignedQuotRem.assignmentOperand bits valid rem false G.pipeline (ti i) (ti a)).code.join
        (.cons (.assignLocal (.there (.there out)) (SignedQuotRem.value bits valid rem
          (.simple (.local .here)) (.simple (.local (.there .here))))) .nil))) .nil)
    (h : Source.Conv E.isBase E.mapFree (.int (SignedWidthCasts.ty bits valid))
      (.int (SignedWidthCasts.ty bits valid))) :
    let run := fun n => (Source.execS G F n nps ph
      (convertedEffectQuotientBlock (R := R) (M := M) (SignedWidthCasts.ty bits valid)
        rem dest (si i) (si a) h) src.1).run (.nil, src.2)
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m .refl (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge →
      ∃ j, diagramV3.Final m .refl (run j) (program.runF n tgt)) ∧
    (∀ v, FrameRel G F ((tgt.setLocal (ti i)
      (integerValue (SignedWidthCasts.ty bits valid) x hx)).setLocal out v)) := by
  let t := SignedWidthCasts.ty bits valid
  let z := if G.pipeline = .legacy then y else x
  let sv : Source.Val E.layout (.int t) := Source.intWrap t (SignedQuotRem.calculate rem x z)
  have base := signed_effect_quotrem_simulates (R := R) (M := M) G F nps ph src tgt m
    related glob frame bits valid si ti mapped dest out destMap rem i a x y hx hy readA readI
    program emitted
  let bareRun := fun n => (Source.execS G F n nps ph
    (effectQuotientBlock (R := R) (M := M) t rem dest (si i) (si a)) src.1).run (.nil, src.2)
  let statement := convertedEffectQuotientBlock (E := E) (R := R) (M := M)
    t rem dest (si i) (si a) h
  let run := fun n => (Source.execS G F n nps ph statement src.1).run (.nil, src.2)
  have bridge : run 12 = bareRun 9 := congrArg (fun action => action.run (.nil, src.2))
    (converted_effect_quotient_block_identity G F 0 nps ph src.1 t rem dest (si i) (si a) h)
  have arithmetic := SignedQuotRem.assignment_transport G {F with checked := false} 0 src tgt
    bits valid rem si ti (integerFamily m src.1 tgt.env related t si ti mapped) i a
    x y hx hy readA readI
  dsimp only at arithmetic
  simp only [Bool.false_eq_true, false_and, if_false] at arithmetic
  have sourceRun : bareRun 9 = if z = 0 then
      (.error (.revert (Source.panicData .divZero)), (.nil, src.2)) else
      (.ok (.normal ((src.1.set (si i) (.int x hx)).set dest sv)), (.nil, src.2)) := by
    have rhs := arithmetic.1
    by_cases zero : z = 0
    · rw [if_pos zero]
      rw [if_pos zero] at rhs
      exact assignment_block_run G F 3 nps ph src (src.1.set (si i) (.int x hx), src.2)
        dest _ (.error (.revert (Source.panicData .divZero))) rhs
    · rw [if_neg zero]
      rw [if_neg zero] at rhs
      exact assignment_block_run G F 3 nps ph src (src.1.set (si i) (.int x hx), src.2)
        dest _ (.ok sv) rhs
  have done9 : (bareRun 9).1 ≠ .error .timeout := by
    rw [sourceRun]
    split <;> intro impossible <;> cases impossible
  have done12 : (run 12).1 ≠ .error .timeout := by rw [bridge]; exact done9
  have final (n : Nat) : diagramV3.Final m .refl (run 12) (program.runF n tgt) := by
    rw [bridge]
    have same : program.runF n tgt = program.runF (diagramV3.fuel 9) tgt := by
      rw [emitted]
      cases G.pipeline <;> rfl
    rw [same]
    exact base.1 9 done9
  have completed := simulates_of_completed G F nps ph src tgt statement program m .refl 12 done12 final
  exact ⟨completed.1, completed.2.1, completed.2.2, base.2.2.2⟩

/-- Unsigned division and remainder preserve operand writes and the selected divisor
in both pipelines, including zero panics. The target uses the published panic pass
and generic primitive capture; actual frontend selection remains separate. -/
theorem unsigned_effect_quotrem_simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx} {ι : Type}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (si : ι → Source.Idx srcΓ (.int (UnsignedNarrowing.ty bits valid)))
    (ti : ι → Idx Γ (.val .uint)) (mapped : ∀ k, m.slot (si k) = ⟨.val .uint, ti k⟩)
    (dest : Source.Idx srcΓ (.int (UnsignedNarrowing.ty bits valid)))
    (out : Idx Γ (.val .uint)) (destMap : m.slot dest = ⟨.val .uint, out⟩)
    (rem : Bool) (i a : ι) (x y : Int)
    (hx : (UnsignedNarrowing.ty bits valid).lo ≤ x ∧ x ≤ (UnsignedNarrowing.ty bits valid).hi)
    (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
    (readA : src.1.get (si a) = .int x hx) (readI : src.1.get (si i) = .int y hy)
    (program : Prog C Γ Γ) (emitted : program = .cons
      (Solidity.Lowering.G17.storePrimitiveOperand out
        (UnsignedQuotRemPass.effectsOperand G.pipeline rem (ti i) (ti a))) .nil) :
    let run := fun n => (Source.execS G F n nps ph
      (effectQuotientBlock (R := R) (M := M) (UnsignedNarrowing.ty bits valid)
        rem dest (si i) (si a)) src.1).run (.nil, src.2)
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m .refl (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge →
      ∃ j, diagramV3.Final m .refl (run j) (program.runF n tgt)) ∧
    (∀ v, FrameRel G F ((tgt.setLocal (ti i)
      (integerValue (UnsignedNarrowing.ty bits valid) x hx)).setLocal out v)) := by
  let t := UnsignedNarrowing.ty bits valid
  let z := UnsignedQuotRemEffects.divisor G.pipeline x y
  let statement := effectQuotientBlock (E := E) (R := R) (M := M) t rem dest (si i) (si a)
  let run := fun n => (Source.execS G F n nps ph statement src.1).run (.nil, src.2)
  have arithmetic := Solidity.Lowering.G16.UnsignedQuotRem.transport bits valid G
    {F with checked := false} 0 src tgt rem si ti
    (integerFamily m src.1 tgt.env related t si ti mapped) i a x y hx hy readA readI
  have targetRun (n : Nat) : program.runF n tgt =
      ((UnsignedQuotRemPass.effectsOperand G.pipeline rem (ti i) (ti a)).run tgt).map
        (fun q => (⟨q.1.st.setLocal out q.2.view, q.1.ext⟩ : Out C tgt.H Γ)) := by
    have fuel : program.runF n tgt = program.run tgt := by
      rw [emitted]
      cases G.pipeline <;> cases rem <;> rfl
    rw [fuel, emitted]
    change TRun.seq
      (fun st => (Solidity.Lowering.G17.storePrimitiveOperand out
        (UnsignedQuotRemPass.effectsOperand G.pipeline rem (ti i) (ti a))).run st)
      (fun st => Prog.nil.run st) tgt = _
    simp only [TRun.seq, Solidity.Lowering.G17.storePrimitiveOperand_run, Prog.run_nil]
    cases ran : (UnsignedQuotRemPass.effectsOperand G.pipeline rem (ti i) (ti a)).run tgt with
    | error err => rfl
    | ok q => obtain ⟨reached, value⟩ := q; cases value; rfl
  by_cases zero : z = 0
  · rw [dif_pos zero] at arithmetic
    have sourceRun : run 9 = (.error (.revert (Source.panicData .divZero)), (.nil, src.2)) :=
      assignment_block_run G F 3 nps ph src (src.1.set (si i) (.int x hx), src.2) dest _
        (.error (.revert (Source.panicData .divZero))) arithmetic.1
    have done : (run 9).1 ≠ .error .timeout := by rw [sourceRun]; intro impossible; cases impossible
    have final (n : Nat) : diagramV3.Final m .refl (run 9) (program.runF n tgt) := by
      rw [sourceRun, targetRun, arithmetic.2.1]
      exact Or.inl rfl
    have result := simulates_of_completed G F nps ph src tgt statement program m .refl 9 done final
    exact ⟨result.1, result.2.1, result.2.2, fun _ => frame⟩
  · rw [dif_neg zero] at arithmetic
    have bound := UnsignedQuotRem.result_range bits valid rem x z hx
      (UnsignedQuotRemEffects.divisor_range G.pipeline t x y hx hy) zero
    let sv : Source.Val E.layout (.int t) := .int (UnsignedQuotRem.calculate rem x z) bound
    let tv := integerValue t (UnsignedQuotRem.calculate rem x z) bound
    have sourceRun : run 9 =
        (.ok (.normal ((src.1.set (si i) (.int x hx)).set dest sv)), (.nil, src.2)) :=
      assignment_block_run G F 3 nps ph src (src.1.set (si i) (.int x hx), src.2) dest _ (.ok sv) arithmetic.1
    have done : (run 9).1 ≠ .error .timeout := by rw [sourceRun]; intro impossible; cases impossible
    have final (n : Nat) : diagramV3.Final m .refl (run 9) (program.runF n tgt) := by
      rw [sourceRun, targetRun, arithmetic.2.1]
      change (m.wk .refl).Related _ _ _ ∧ globRel src.2 _
      rw [ContextMap.wk_identity]
      have wrote : m.Related (fun τ u => diagramV3.valRel τ u)
          (src.1.set (si i) (.int x hx)) (tgt.setLocal (ti i) (integerValue t x hx)).env :=
        m.related_write _ _ _ related (si i) (ti i) (mapped i)
          (.int x hx) (integerValue t x hx) ⟨rfl, integer_related t x hx⟩
      exact ⟨m.related_write _ _ _ wrote dest out destMap sv tv ⟨rfl, arithmetic.2.2.1⟩, glob⟩
    have result := simulates_of_completed G F nps ph src tgt statement program m .refl 9 done final
    exact ⟨result.1, result.2.1, result.2.2, fun _ => frame⟩

/-- The unsigned effect case retains all four conversions introduced by typing.
No nonzero premise or successful Source execution premise is added. -/
theorem converted_unsigned_effect_quotrem_simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx} {ι : Type}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (si : ι → Source.Idx srcΓ (.int (UnsignedNarrowing.ty bits valid)))
    (ti : ι → Idx Γ (.val .uint)) (mapped : ∀ k, m.slot (si k) = ⟨.val .uint, ti k⟩)
    (dest : Source.Idx srcΓ (.int (UnsignedNarrowing.ty bits valid)))
    (out : Idx Γ (.val .uint)) (destMap : m.slot dest = ⟨.val .uint, out⟩)
    (rem : Bool) (i a : ι)
    (h : Source.Conv E.isBase E.mapFree (.int (UnsignedNarrowing.ty bits valid))
      (.int (UnsignedNarrowing.ty bits valid))) (x y : Int)
    (hx : (UnsignedNarrowing.ty bits valid).lo ≤ x ∧ x ≤ (UnsignedNarrowing.ty bits valid).hi)
    (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
    (readA : src.1.get (si a) = .int x hx) (readI : src.1.get (si i) = .int y hy)
    (program : Prog C Γ Γ) (emitted : program = .cons
      (Solidity.Lowering.G17.storePrimitiveOperand out
        (UnsignedQuotRemPass.effectsOperand G.pipeline rem (ti i) (ti a))) .nil) :
    let run := fun n => (Source.execS G F n nps ph
      (convertedEffectQuotientBlock (R := R) (M := M) (UnsignedNarrowing.ty bits valid)
        rem dest (si i) (si a) h) src.1).run (.nil, src.2)
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m .refl (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge →
      ∃ j, diagramV3.Final m .refl (run j) (program.runF n tgt)) ∧
    (∀ v, FrameRel G F ((tgt.setLocal (ti i)
      (integerValue (UnsignedNarrowing.ty bits valid) x hx)).setLocal out v)) := by
  let t := UnsignedNarrowing.ty bits valid
  have base := unsigned_effect_quotrem_simulates (R := R) (M := M) G F nps ph src tgt m
    related glob frame bits valid si ti mapped dest out destMap rem i a x y hx hy readA readI
    program emitted
  let bareRun := fun n => (Source.execS G F n nps ph
    (effectQuotientBlock (R := R) (M := M) t rem dest (si i) (si a)) src.1).run (.nil, src.2)
  let statement := convertedEffectQuotientBlock (E := E) (R := R) (M := M)
    t rem dest (si i) (si a) h
  let run := fun n => (Source.execS G F n nps ph statement src.1).run (.nil, src.2)
  have bridge : run 12 = bareRun 9 := congrArg (fun action => action.run (.nil, src.2))
    (converted_effect_quotient_block_identity G F 0 nps ph src.1 t rem dest (si i) (si a) h)
  have arithmetic := Solidity.Lowering.G16.UnsignedQuotRem.transport bits valid G
    {F with checked := false} 0 src tgt rem si ti
    (integerFamily m src.1 tgt.env related t si ti mapped) i a x y hx hy readA readI
  have done9 : (bareRun 9).1 ≠ .error .timeout := by
    by_cases zero : UnsignedQuotRemEffects.divisor G.pipeline x y = 0
    · rw [dif_pos zero] at arithmetic
      have ran := assignment_block_run (R := R) (M := M) G F 3 nps ph src
        (src.1.set (si i) (.int x hx), src.2) dest _
        (.error (.revert (Source.panicData .divZero))) arithmetic.1
      change bareRun 9 = _ at ran
      rw [ran]
      intro impossible; cases impossible
    · rw [dif_neg zero] at arithmetic
      have ran := assignment_block_run (R := R) (M := M) G F 3 nps ph src
        (src.1.set (si i) (.int x hx), src.2) dest _ (.ok (.int _ _)) arithmetic.1
      change bareRun 9 = _ at ran
      rw [ran]
      intro impossible; cases impossible
  have done12 : (run 12).1 ≠ .error .timeout := by rw [bridge]; exact done9
  have final (n : Nat) : diagramV3.Final m .refl (run 12) (program.runF n tgt) := by
    rw [bridge]
    have same : program.runF n tgt = program.runF (diagramV3.fuel 9) tgt := by
      rw [emitted]
      cases G.pipeline <;> cases rem <;> rfl
    rw [same]
    exact base.1 9 done9
  have completed := simulates_of_completed G F nps ph src tgt statement program m .refl 12 done12 final
  exact ⟨completed.1, completed.2.1, completed.2.2, base.2.2.2⟩

end Solidity.Correctness.Lowering.Sim.UncheckedV2
