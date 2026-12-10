import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.Arithmetic

-- Check each proof before elaborating the next to bound retained proof-task memory.
set_option Elab.async false

/-! Effectful unchecked power. This semantic leaf does not select a producer
or discharge the parent diagram's coverage and composition obligations. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2.EffectPower
open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07 Solidity.Lowering.G16.Arithmetic

/-- The exponent is read at its pipeline-specific point, including aliases. -/
def readLocals {D : Source.Layout} {Γ : Source.RCtx} {τ : Source.STy}
    (pipeline : Roadmap.Pipeline) (ls : Source.Locals D Γ)
    (i : Source.Idx Γ τ) (v : Source.Val D τ) : Source.Locals D Γ :=
  if pipeline = .legacy then ls else ls.set i v

/-- `unchecked { dest = (i = a) ** b; }`, retaining the assignment conversion. -/
def statement {E : Source.Env} {R : List Source.STy} {M : Bool} {Γ : Source.RCtx}
    (t : Source.IntTy) (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest i a : Source.Idx Γ (.int t))
    (b : Source.Idx Γ (.int (UnsignedNarrowing.ty bits valid)))
    (h : Source.Conv E.isBase E.mapFree (.int t) (.int t)) :
    Source.RStmt E R M .body Γ Γ :=
  .block (.unchecked (.stmt (.expr (.assign (.local dest)
    (.conv (.shiftLike .exp (.assign (.local i) (.local a)) (.local b) rfl) h))) .nil) .nil)

/-- The actual ordered capture prefix keeps different base/exponent types.
The final power reads each capture before the enclosing store drops it. -/
def operand {C : Contract} {Γ : Ctx} (t : Source.IntTy)
    (pipeline : Roadmap.Pipeline) (i a : Idx Γ (.val (integerPrim t)))
    (b : Idx Γ (.val .uint)) : DeferredSource.Operand C Γ (.prim (integerPrim t)) :=
  match pipeline with
  | .legacy =>
    ⟨_, .cons (.declLocal .uint (.user "v07_right") (some (.simple (.local b))))
      (.cons (.assignLocal (.there i) (.simple (.local (.there a))))
        (.cons (.declLocal (integerPrim t) (.user "v07_left")
          (some (.simple (.local (.there i))))) .nil)),
      .val (TypedPower.value t (.simple (.local .here)) (.simple (.local (.there .here))))⟩
  | .viaIR =>
    ⟨_, .cons (.assignLocal i (.simple (.local a)))
      (.cons (.declLocal (integerPrim t) (.user "v07_left") (some (.simple (.local i))))
        (.cons (.declLocal .uint (.user "v07_right")
          (some (.simple (.local (.there b))))) .nil)),
      .val (TypedPower.value t (.simple (.local (.there .here))) (.simple (.local .here)))⟩

/-- Both orders retain the base write and semantic left/right value positions. -/
theorem pair_run {E : Source.Env} {Γ : Source.RCtx} {τ σ : Source.STy}
    (G : Source.Glob E) (F : Source.Fr) (n : Nat) (src : Source.EMState E Γ)
    (i a : Source.Idx Γ τ) (b : Source.Idx Γ σ) (x : Source.Val E.layout τ)
    (y : Source.Val E.layout σ) (ha : src.1.get a = x)
    (hb : (readLocals G.pipeline src.1 i x).get b = y) :
    (Source.evalPair G F (n+3) (.assign (.local i) (.local a)) (.local b)).run src =
      (.ok (.val x, .val y), (src.1.set i x, src.2)) := by
  cases order : G.pipeline with
  | legacy =>
    simp only [readLocals, order, if_true] at hb
    have read : (Source.evalE G F (n+2) (.local b)).run src =
        (.ok (.val y), src) := by
      change (Except.ok (Source.RVal.val (src.1.get b)), src) = _
      rw [hb]
    rw [Source.evalPair, order, Source.Hoare.run_bind, read]
    dsimp only
    rw [Source.Hoare.run_bind, source_assign_local_run G F n src i a x ha]
    rfl
  | viaIR =>
    simp only [readLocals, order, reduceCtorEq, if_false] at hb
    rw [Source.evalPair, order, Source.Hoare.run_bind,
      source_assign_local_run G F n src i a x ha]
    change (Except.ok (Source.RVal.val x, Source.RVal.val ((src.1.set i x).get b)), _) = _
    rw [hb]

/-- Reuse typed power at captured values; its unsigned type derives the cutoff. -/
private theorem computations {E : Source.Env} {C : Contract} {Γ : Ctx}
    (G : Source.Glob E) (F : Source.Fr) (st : Source.St E) (tgt : State C Γ)
    (t : Source.IntTy) (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (a : Idx Γ (.val (integerPrim t))) (b : Idx Γ (.val .uint))
    (x y : Int) (hx : t.lo ≤ x ∧ x ≤ t.hi)
    (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
    (ha : TEnv.get a tgt.env = integerValue t x hx)
    (hb : TEnv.get b tgt.env = integerValue (UnsignedNarrowing.ty bits valid) y hy) :
    (Source.intPow (D := E.layout) t false x y.toNat).map Source.RVal.val =
      .ok (.val (Source.intWrap t (x^y.toNat))) ∧
    (TypedPower.value t (.simple (.local a)) (.simple (.local b))).evalT tgt =
      .ok (integerValue t (t.wrap (x^y.toNat)) (t.wrap_mem (x^y.toNat))) := by
  let captured : Source.EMState E [.int t, .int (UnsignedNarrowing.ty bits valid)] :=
    (.cons (.int x hx) (.cons (.int y hy) .nil), st)
  have arithmetic := TypedPower.transport G F 0 captured tgt t bits valid
    .here (.there .here) a b x y hx hy rfl rfl ha hb
  refine ⟨?_, arithmetic.2.1⟩
  have purePair := source_pure_pair G {F with checked := false} 1 captured
    (.local .here) (.local (.there .here)) (.val (.int x hx)) (.val (.int y hy)) rfl rfl
  have run := arithmetic.1
  rw [Source.evalE, Source.Hoare.run_bind, purePair] at run
  change (do let v ← Source.EM.lift (Source.intPow t false x y.toNat)
             pure (Source.RVal.val v)).run captured = _ at run
  cases hp : Source.intPow (D := E.layout) t false x y.toNat <;>
    rw [hp] at run <;> exact congrArg Prod.fst run

/-- The effectful RHS preserves the complete reached state, for either order. -/
theorem source_run {E : Source.Env} {Γ : Source.RCtx}
    (G : Source.Glob E) (F : Source.Fr) (n : Nat) (src : Source.EMState E Γ)
    (t : Source.IntTy) (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (i a : Source.Idx Γ (.int t)) (b : Source.Idx Γ (.int (UnsignedNarrowing.ty bits valid)))
    (x y : Int) (hx : t.lo ≤ x ∧ x ≤ t.hi)
    (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
    (ha : src.1.get a = .int x hx)
    (hb : (readLocals G.pipeline src.1 i (.int x hx)).get b = .int y hy) :
    (Source.evalE G {F with checked := false} (n+4)
      (.shiftLike .exp (.assign (.local i) (.local a)) (.local b) rfl)).run src =
      (.ok (.val (Source.intWrap t (x^y.toNat))), (src.1.set i (.int x hx), src.2)) := by
  let target := ((State.init (default : Contract)).push
    (t := .val .uint) (integerValue (UnsignedNarrowing.ty bits valid) y hy)).push
    (t := .val (integerPrim t)) (integerValue t x hx)
  have computed := (computations G F src.2 target t bits valid .here (.there .here)
    x y hx hy rfl rfl).1
  rw [Source.evalE, Source.Hoare.run_bind, pair_run G _ n src i a b _ _ ha hb]
  change (do let v ← Source.EM.lift (Source.intPow t false x y.toNat)
             pure (Source.RVal.val v)).run (src.1.set i (.int x hx), src.2) = _
  cases hp : Source.intPow (D := E.layout) t false x y.toNat <;>
    rw [hp] at computed <;> exact Prod.ext computed rfl

/-- Execute the scoped target captures, preserving every caller field and write. -/
theorem operand_run {E : Source.Env} {C : Contract} {Γ : Ctx}
    (G : Source.Glob E) (F : Source.Fr) (st : Source.St E) (tgt : State C Γ)
    (t : Source.IntTy) (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (i a : Idx Γ (.val (integerPrim t))) (b : Idx Γ (.val .uint))
    (x y : Int) (hx : t.lo ≤ x ∧ x ≤ t.hi)
    (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
    (ha : TEnv.get a tgt.env = integerValue t x hx)
    (hb : TEnv.get b (if G.pipeline = .legacy then tgt.env else
      TEnv.set i (integerValue t x hx) tgt.env) = integerValue (UnsignedNarrowing.ty bits valid) y hy) :
    (operand t G.pipeline i a b).run tgt =
      .ok (⟨tgt.setLocal i (integerValue t x hx), List.prefix_refl _⟩,
        .prim (integerValue t (t.wrap (x^y.toNat)) (t.wrap_mem (x^y.toNat)))) := by
  let vx := integerValue t x hx
  let vy := integerValue (UnsignedNarrowing.ty bits valid) y hy
  cases order : G.pipeline with
  | legacy =>
    simp only [order, if_true] at hb
    let reached := ((tgt.setLocal i vx).push (t := .val .uint) vy).push (t := .val (integerPrim t)) vx
    have pref : (operand (C := C) t .legacy i a b).code.run tgt =
        .ok (⟨reached, List.prefix_refl _⟩) := by
      change (do
        let right ← (Except.ok (TEnv.get b tgt.env) : TRes PrimTy.uint.Denote)
        let left ← (Except.ok (TEnv.get a tgt.env) : TRes (integerPrim t).Denote)
        let captured ← (Except.ok (TEnv.get i (TEnv.set i left tgt.env)) : TRes (integerPrim t).Denote)
        pure (⟨((tgt.setLocal i left).push (t := .val .uint) right).push
          (t := .val (integerPrim t)) captured, List.prefix_refl _⟩ :
          Out C tgt.H (.val (integerPrim t) :: .val .uint :: Γ))) = _
      rw [hb, ha]
      change Except.ok (⟨((tgt.setLocal i vx).push (t := .val .uint) vy).push
        (t := .val (integerPrim t)) (TEnv.get i (TEnv.set i vx tgt.env)), List.prefix_refl _⟩ :
        Out C tgt.H (.val (integerPrim t) :: .val .uint :: Γ)) = _
      rw [TEnv.get_set]
    have value := (computations G F st reached t bits valid .here (.there .here)
      x y hx hy rfl rfl).2
    unfold DeferredSource.Operand.run
    rw [pref]
    simp only [operand, Src.valueT, bind, Except.bind, pure, Except.pure]
    rw [value]
    rfl
  | viaIR =>
    simp only [order, reduceCtorEq, if_false] at hb
    let reached := ((tgt.setLocal i vx).push (t := .val (integerPrim t)) vx).push (t := .val .uint) vy
    have pref : (operand (C := C) t .viaIR i a b).code.run tgt =
        .ok (⟨reached, List.prefix_refl _⟩) := by
      change (do
        let left ← (Except.ok (TEnv.get a tgt.env) : TRes (integerPrim t).Denote)
        let captured ← (Except.ok (TEnv.get i (TEnv.set i left tgt.env)) : TRes (integerPrim t).Denote)
        let right ← (Except.ok (TEnv.get b (TEnv.set i left tgt.env)) : TRes PrimTy.uint.Denote)
        pure (⟨((tgt.setLocal i left).push (t := .val (integerPrim t)) captured).push
          (t := .val .uint) right, List.prefix_refl _⟩ :
          Out C tgt.H (.val .uint :: .val (integerPrim t) :: Γ))) = _
      rw [ha]
      change (do
        let captured ← (Except.ok (TEnv.get i (TEnv.set i vx tgt.env)) : TRes (integerPrim t).Denote)
        let right ← (Except.ok (TEnv.get b (TEnv.set i vx tgt.env)) : TRes PrimTy.uint.Denote)
        pure (⟨((tgt.setLocal i vx).push (t := .val (integerPrim t)) captured).push
          (t := .val .uint) right, List.prefix_refl _⟩ :
          Out C tgt.H (.val .uint :: .val (integerPrim t) :: Γ))) = _
      rw [TEnv.get_set, hb]
      rfl
    have value := (computations G F st reached t bits valid (.there .here) .here
      x y hx hy rfl rfl).2
    unfold DeferredSource.Operand.run
    rw [pref]
    simp only [operand, Src.valueT, bind, Except.bind, pure, Except.pure]
    rw [value]
    rfl

/-- The outer identity conversion and unchecked block retain both local writes. -/
theorem statement_run {E : Source.Env} {R : List Source.STy} {M : Bool} {Γ : Source.RCtx}
    (G : Source.Glob E) (F : Source.Fr) (n nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E Γ) (t : Source.IntTy) (bits : Nat)
    (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) (dest i a : Source.Idx Γ (.int t))
    (b : Source.Idx Γ (.int (UnsignedNarrowing.ty bits valid)))
    (h : Source.Conv E.isBase E.mapFree (.int t) (.int t))
    (x y : Int) (hx : t.lo ≤ x ∧ x ≤ t.hi)
    (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
    (ha : src.1.get a = .int x hx)
    (hb : (readLocals G.pipeline src.1 i (.int x hx)).get b = .int y hy) :
    (Source.execS G F (n+10) nps ph
      (statement (R := R) (M := M) t bits valid dest i a b h) src.1).run (.nil, src.2) =
      (.ok (.normal ((src.1.set i (.int x hx)).set dest (Source.intWrap t (x^y.toNat)))),
        (.nil, src.2)) := by
  have rhs := source_run G F n src t bits valid i a b x y hx hy ha hb
  have assigned : (Source.evalE G {F with checked := false} (n+6)
      (.assign (.local dest) (.conv
        (.shiftLike .exp (.assign (.local i) (.local a)) (.local b) rfl) h))).run src =
      (.ok (.val (Source.intWrap t (x^y.toNat))),
        ((src.1.set i (.int x hx)).set dest (Source.intWrap t (x^y.toNat)), src.2)) := by
    rw [Source.evalE, Source.Hoare.run_bind, Checker.SourceAssociation.identity_eval, rhs]
    rfl
  apply block_run G F (n+6) nps ph
  rw [Source.execS, Source.Hoare.run_bind]
  simp only [Source.EM.sub, ExceptT.run, ExceptT.mk] at assigned ⊢
  rw [assigned]
  rfl

/-- Generic effectful power assignment, with no alias exclusions or extra exponent
bound. The exact emitted scoped program has forward and backward completion,
timeout stability, complete writeback, and final FrameRel correspondence.
The emitted equality fixes syntax only; producer admission remains with the parent. -/
theorem simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (t : Source.IntTy) (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest i a : Source.Idx srcΓ (.int t))
    (b : Source.Idx srcΓ (.int (UnsignedNarrowing.ty bits valid)))
    (out write input : Idx Γ (.val (integerPrim t))) (exponent : Idx Γ (.val .uint))
    (destMap : m.slot dest = ⟨.val (integerPrim t), out⟩)
    (writeMap : m.slot i = ⟨.val (integerPrim t), write⟩)
    (baseMap : m.slot a = ⟨.val (integerPrim t), input⟩)
    (exponentMap : m.slot b = ⟨.val .uint, exponent⟩)
    (h : Source.Conv E.isBase E.mapFree (.int t) (.int t))
    (x y : Int) (hx : t.lo ≤ x ∧ x ≤ t.hi)
    (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
    (readA : src.1.get a = .int x hx)
    (readB : (readLocals G.pipeline src.1 i (.int x hx)).get b = .int y hy)
    (program : Prog C Γ Γ) (emitted : program = .cons
      (Solidity.Lowering.G17.storePrimitiveOperand out (operand t G.pipeline write input exponent)) .nil) :
    let run := fun n => (Source.execS G F n nps ph
      (statement (R := R) (M := M) t bits valid dest i a b h) src.1).run (.nil, src.2)
    let finalState := (tgt.setLocal write (integerValue t x hx)).setLocal out
      (integerValue t (t.wrap (x^y.toNat)) (t.wrap_mem (x^y.toNat)))
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m .refl (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge →
      ∃ j, diagramV3.Final m .refl (run j) (program.runF n tgt)) ∧
    (∀ n, program.runF n tgt = .ok (⟨finalState, List.prefix_refl _⟩ : Out C tgt.H Γ)) ∧
    FrameRel G F finalState := by
  let vx := integerValue t x hx
  let sv : Source.Val E.layout (.int t) := Source.intWrap t (x^y.toNat)
  let tv := integerValue t (t.wrap (x^y.toNat)) (t.wrap_mem (x^y.toNat))
  have wrote : m.Related (fun τ u => diagramV3.valRel τ u)
      (src.1.set i (.int x hx)) (TEnv.set write vx tgt.env) :=
    m.related_write _ _ _ related i write writeMap
    (.int x hx) vx ⟨rfl, integer_related t x hx⟩
  have baseValue := (m.value_at _ _ _ related a input baseMap).2
  rw [readA] at baseValue
  have baseRead := integer_relation_target t x hx _ baseValue
  have selected : m.Related (fun τ u => diagramV3.valRel τ u)
      (readLocals G.pipeline src.1 i (.int x hx))
      (if G.pipeline = .legacy then tgt.env else TEnv.set write vx tgt.env) := by
    cases G.pipeline <;> first | exact related | exact wrote
  have exponentValue := (m.value_at _ _ _ selected b exponent exponentMap).2
  rw [readB] at exponentValue
  have exponentRead := integer_relation_target (UnsignedNarrowing.ty bits valid) y hy _ exponentValue
  have operandRun := operand_run G F src.2 tgt t bits valid write input exponent
    x y hx hy baseRead exponentRead
  have targetRun (n : Nat) : program.runF n tgt =
      .ok (⟨(tgt.setLocal write vx).setLocal out tv, List.prefix_refl _⟩ : Out C tgt.H Γ) := by
    have stored := Solidity.Lowering.G17.storePrimitiveOperand_run out
      (operand t G.pipeline write input exponent) tgt
    rw [operandRun] at stored
    have fuel : program.runF n tgt = program.run tgt := by
      rw [emitted]; cases G.pipeline <;> rfl
    rw [fuel, emitted, Prog.run_cons_ok stored, Prog.run_nil]
    rfl
  let stmt := statement (E := E) (R := R) (M := M) t bits valid dest i a b h
  let run := fun n => (Source.execS G F n nps ph stmt src.1).run (.nil, src.2)
  have sourceRun : run 10 =
      (.ok (.normal ((src.1.set i (.int x hx)).set dest sv)), (.nil, src.2)) :=
    statement_run G F 0 nps ph src t bits valid dest i a b h x y hx hy readA readB
  have done : (run 10).1 ≠ .error .timeout := by rw [sourceRun]; intro bad; cases bad
  have final (n : Nat) : diagramV3.Final m .refl (run 10) (program.runF n tgt) := by
    rw [sourceRun, targetRun]
    change (m.wk .refl).Related _ _ _ ∧ globRel src.2 _
    rw [ContextMap.wk_identity]
    exact ⟨m.related_write _ _ _ wrote dest out destMap sv tv
      ⟨rfl, integer_related t _ _⟩, glob⟩
  have stable (n n' : Nat) (le : n ≤ n') (completed : (run n).1 ≠ .error .timeout) :
      run n' = run n :=
    (Source.Below.mono (f := fun k => Source.execS G F k nps ph stmt src.1)
      (fun k => (Source.belowAt G k).execS F nps ph stmt src.1) le).eq_of_done _ completed
  refine ⟨?_, stable, fun n _ => ⟨10, final n⟩, targetRun, frame⟩
  intro n completed
  have same : run n = run 10 := by
    rcases Nat.le_total n 10 with le | le
    · exact (stable n 10 le completed).symm
    · exact stable 10 n le done
  change diagramV3.Final m .refl (run n) _
  rw [same]
  exact final _

end Solidity.Correctness.Lowering.Sim.UncheckedV2.EffectPower
