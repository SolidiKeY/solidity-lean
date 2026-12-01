import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2
import Solidity.Lowering.G16.Arithmetic
import Solidity.Lowering.V07.ContextMapWrite
import Solidity.Source.HorizonFuel

/-! Unchecked arithmetic for `Solidity.Goals.loweringBySimulationV3`.
The outer frame remains checked; the Source block changes checkedness only
for its interior. Integer widths and signedness are retained throughout. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2
open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07
open Solidity.Lowering.G16.Arithmetic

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
  have binary := (wrapping_transport G F n src tgt t op si ti family a b x y hx hy readA readB).1
  have assign : (Source.evalE G {F with checked := false} (n+4)
      (.assign (.local dest) (.binary op.source (.local (si a)) (.local (si b))))).run src =
      (.ok (.val (Source.intWrap t (op.calculate x y))),
        (src.1.set dest (Source.intWrap t (op.calculate x y)), src.2)) := by
    rw [Source.evalE, Source.Hoare.run_bind, binary]
    rfl
  simp only [ExceptT.run] at assign
  have sub : (Source.EM.sub src.1 (Source.evalE G {F with checked := false} (n+4)
      (.assign (.local dest) (.binary op.source (.local (si a)) (.local (si b)))))).run
      (.nil, src.2) = (.ok (.val (Source.intWrap t (op.calculate x y)),
        src.1.set dest (Source.intWrap t (op.calculate x y))), (.nil, src.2)) := by
    simp only [Source.EM.sub, ExceptT.run, ExceptT.mk, assign]
  apply block_run G F (n+4) nps ph _ src.1 _ src.2
  rw [Source.execS, Source.Hoare.run_bind, sub]
  rfl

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
    have assigned : (Stmt.assignLocal out
        (wrappingValue t op (.simple (.local (ti a))) (.simple (.local (ti b))))).run tgt =
        .ok (⟨tgt.setLocal out tv, List.prefix_refl _⟩ : Out C tgt.H Γ) := by
      change (do
        let v ← (wrappingValue t op (.simple (.local (ti a))) (.simple (.local (ti b)))).evalT tgt
        pure (⟨tgt.setLocal out v, List.prefix_refl _⟩ : Out C tgt.H Γ)) = _
      rw [arith.2.1]
      rfl
    rw [emitted]
    change (Prog.cons (.assignLocal out
      (wrappingValue t op (.simple (.local (ti a))) (.simple (.local (ti b))))) .nil).run tgt = _
    rw [Prog.run_cons_ok assigned, Prog.run_nil]
    rfl
  let statement := arithmeticBlock (E := E) (R := R) (M := M) t op dest (si a) (si b)
  let run := fun n => (Source.execS G F n nps ph statement src.1).run (.nil, src.2)
  have sourceRun : run 8 = (.ok (.normal (src.1.set dest sv)), (.nil, src.2)) :=
    arithmetic_source G F 0 nps ph src tgt t op si ti family dest a b x y hx hy readA readB
  have done8 : (run 8).1 ≠ .error .timeout := by rw [sourceRun]; intro h; cases h
  have stable (n n' : Nat) (le : n ≤ n') (done : (run n).1 ≠ .error .timeout) :
      run n' = run n :=
    (Source.Below.mono (f := fun k => Source.execS G F k nps ph statement src.1)
      (fun k => (Source.belowAt G k).execS F nps ph statement src.1) le).eq_of_done _ done
  have final (n : Nat) : diagramV3.Final m .refl (run 8) (program.runF n tgt) := by
    rw [sourceRun, targetRun]
    change (m.wk .refl).Related _ _ _ ∧ globRel src.2 (tgt.setLocal out tv)
    rw [ContextMap.wk_identity]
    exact ⟨m.related_write _ _ _ related dest out destMap sv tv ⟨rfl, arith.2.2⟩, glob⟩
  refine ⟨?_, stable, fun n _ => ⟨8, final n⟩, frame⟩
  intro n done
  have same : run n = run 8 := by
    rcases Nat.le_total n 8 with le | le
    · exact (stable n 8 le done).symm
    · exact stable 8 n le done8
  change diagramV3.Final m .refl (run n) _
  rw [same]
  exact final _

end Solidity.Correctness.Lowering.Sim.UncheckedV2
