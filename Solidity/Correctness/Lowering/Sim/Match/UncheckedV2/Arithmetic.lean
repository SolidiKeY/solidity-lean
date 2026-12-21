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


end Solidity.Correctness.Lowering.Sim.UncheckedV2
