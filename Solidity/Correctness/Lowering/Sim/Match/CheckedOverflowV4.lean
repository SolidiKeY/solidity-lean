import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2
import Solidity.Goals.LoweringDiagramV3
import Solidity.Correctness.Lowering.Sim.Coverage.BooleanStmtInference
import Solidity.Correctness.Lowering.Total.ArithmeticInference.Budget
import Solidity.Correctness.Lowering.Total.Decode.Widths
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps

/-! Checked-overflow spelling at actual loop production sites.
The producer reads the original request, including its scope. It admits only
`some .checking`, never `ignoring`, and uses the existing raw-item spelling
and Source typing. This is additive association, not universal loop coverage
or an execution simulation for `loweringBySimulationV3`. -/
namespace Solidity.Correctness.Lowering.Sim.CheckedOverflowV4

open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07 (ContextMap)

local instance : FreshNames := productionNames

/-- The exact supported caller policy; no request field is rewritten. -/
def Policy (r : Total.Request) : Prop :=
  r.callee = none ∧ r.input.returnSlots = none ∧
    r.input.scope.unchecked = false ∧ r.input.scope.overflow = some .checking

instance (r : Total.Request) : Decidable (Policy r) := by
  unfold Policy
  cases r.callee <;> simp only [reduceCtorEq, false_and, true_and] <;> infer_instance

/-- Fixed checked producer. Failure identifies a producer gap, not an exclusion
from the consumer's universal `Site.loop` obligation. -/
def produce (r : Total.Request) : Option Total.SourceProgram :=
  if Policy r then do
    let C ← Total.Decode.context r
    let L ← Total.Decode.locals r.input.before.locals.1
    let raw ← Total.Decode.items .body r.input.raw
    let ⟨L', d⟩ ← Source.ItemsD.infer C L raw
    pure ⟨C.env, C.rets, C.inModifier, .body, Source.tysOf L, Source.tysOf L', d.toR⟩
  else none

/-- Typed spelling of the actual raw items under the retained checked policy.
The fixed canonical context and locals prevent arbitrary Source relations. -/
def Spelling (r : Total.Request) (s : Total.SourceProgram) : Prop :=
  Policy r ∧ ∃ (C : Source.Ctx) (L : List (String × Source.STy))
    (raw : Source.Syn (.list (.item .body))) (L' : List (String × Source.STy))
    (d : Source.ItemsD C L raw L'),
    Total.Decode.context r = some C ∧
    Total.Decode.locals r.input.before.locals.1 = some L ∧
    Total.Spells.Items .body r.input.raw raw ∧
    s = ⟨C.env, C.rets, C.inModifier, .body, Source.tysOf L, Source.tysOf L', d.toR⟩

/-- Exact stage receipts. Their failure is the producer gap: checked policy,
canonical unit/context, caller locals, raw spelling, or Source inference.
These are not restrictions on the consumer's universal loop obligation. -/
theorem produce_eq_some_iff {r s} : produce r = some s ↔
    Policy r ∧ ∃ (C : Source.Ctx) (L : List (String × Source.STy))
      (raw : Source.Syn (.list (.item .body))) (L' : List (String × Source.STy))
      (d : Source.ItemsD C L raw L'),
      Total.Decode.context r = some C ∧
      Total.Decode.locals r.input.before.locals.1 = some L ∧
      Total.Decode.items .body r.input.raw = some raw ∧
      Source.ItemsD.infer C L raw = some ⟨L', d⟩ ∧
      s = ⟨C.env, C.rets, C.inModifier, .body, Source.tysOf L, Source.tysOf L', d.toR⟩ := by
  unfold produce
  split
  · rename_i policy
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq, policy, true_and]
    constructor
    · rintro ⟨C, hC, L, hL, raw, hr, ⟨L', d⟩, hd, rfl⟩
      exact ⟨C, L, raw, L', d, hC, hL, hr, hd, rfl⟩
    · rintro ⟨C, L, raw, L', d, hC, hL, hr, hd, rfl⟩
      exact ⟨C, hC, L, hL, raw, hr, ⟨L', d⟩, hd, rfl⟩
  · rename_i policy
    simp only [reduceCtorEq, policy, false_and]

/-- Producer success supplies spelling; spelling is never a producer premise. -/
theorem produce_spelling {r s} (h : produce r = some s) : Spelling r s := by
  unfold produce at h
  split at h
  · rename_i policy
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨C, hC, L, hL, raw, hr, ⟨L', d⟩, _, rfl⟩ := h
    exact ⟨policy, C, L, raw, L', d, hC, hL, Total.Spells.items_spellsT _ _ _ (by rw [Total.Decode.items_tables1]; exact hr), rfl⟩
  · cases h

/-- Read exactly the produced items as a block, including empty input. -/
def Reads (b : Body) (s : Total.SourceProgram) : Prop :=
  ∃ (Δ : Source.RCtx)
    (items : Source.RItems b.E b.returns b.modifier b.control b.ctx Δ),
    b.input.resolved = .block items ∧ s = ⟨_, _, _, _, _, _, items⟩

/-- Preserve every old association; add only actual checked producer output,
with exact reading, matching placement, alignment and storage typing. -/
def AssocV4 (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ) : Prop :=
  UncheckedV2.AssocV3 b u m ∨
    (b.site = .loop ∧ u.Γ = (request b u).context.ctx ∧
      u.output.names = (request b u).context.names ∧ Aligned m ∧ StorageTyped b.E u.C ∧
      ∃ s, produce (request b u) = some s ∧ Spelling (request b u) s ∧ Reads b s)

theorem AssocV4.aligned {b u m} (h : AssocV4 b u m) : Aligned m := by
  rcases h with old | new
  · exact old.aligned
  · exact new.2.2.2.1

theorem AssocV4.storageTyped {b u m} (h : AssocV4 b u m) : StorageTyped b.E u.C := by
  rcases h with old | new
  · exact old.storageTyped
  · exact new.2.2.2.2.1

/-- Canonical checked spelling supplies total local alignment independently
of the lowerer's execution. -/
theorem Spelling.aligned {r s} (h : Spelling r s) :
    ∃ m : ContextMap s.before r.context.ctx, Aligned m := by
  obtain ⟨policy, C, L, raw, L', d, _, hL, _, rfl⟩ := h
  obtain ⟨contract, input, callee⟩ := r
  have none : callee = none := policy.1
  subst none
  obtain ⟨ps, hs, hm⟩ := Total.Simulation.locals_primitive _ _ hL
  have key : ∀ {srcΓ : Source.RCtx} {Γ : Ctx},
      srcΓ = Source.Agreement.sourceContext ps → Γ = Source.Agreement.modelContext ps →
      ∃ m : ContextMap srcΓ Γ, Aligned m := by
    intro srcΓ Γ e e'
    subst e e'
    exact ⟨Total.Simulation.primitiveMap ps, aligned_primitiveMap ps⟩
  exact key hs (hm input.names)

/-- Canonical context decoding retains every model storage cell type. -/
private theorem context_storageTyped {r : Total.Request} {C : Source.Ctx}
    (hC : Total.Decode.context r = some C) : StorageTyped C.env r.contract := by
  simp only [Total.Decode.context, Option.map_eq_some_iff] at hC
  obtain ⟨un, hu, rfl⟩ := hC
  have hu' := hu
  unfold Total.Decode.unit at hu'
  split at hu'
  · simp only [Option.map_eq_some_iff] at hu'
    obtain ⟨parts, hparts, _⟩ := hu'
    intro x T mem
    obtain ⟨p, rfl⟩ := Total.Simulation.stateVars_prim _ _ hparts x T mem
    exact ⟨p, rfl, Total.Decode.unit_cellTy hu
      (Total.Simulation.lookup_of_mem _ r.contract.vars_nodup x _ mem)⟩
  · cases hu'

/-- Canonical unit spelling retains the storage type of every model cell. -/
theorem Spelling.storageTyped {r s} (h : Spelling r s) : StorageTyped s.env r.contract := by
  obtain ⟨_, C, L, raw, L', d, hC, _, _, rfl⟩ := h
  exact context_storageTyped hC

/-- Successful fixed production gives an associated Source body on precisely
the same input. Actual lowering, elaboration, threading and acceptance remain
in the conclusion. No Source spelling or inference-completeness oracle is assumed. -/
theorem associated (b : Body) (u : Emitted) (loop : b.site = .loop)
    (lowered : Lowered b u) (receipt : Checker.ElaborationReceipt u.output)
    (threaded : ThreadedV2 b u) (accepted : Accepted u)
    (s : Total.SourceProgram) (produced : produce (request b u) = some s) :
    ∃ b' : Body, b'.SameInput b ∧
      @ProductionV2 productionNames b' u ∧ Accepted u ∧
      ∃ m, AssocV4 b' u m := by
  let b' : Body :=
    { E := s.env, returns := s.returns, modifier := s.modifier, control := s.control,
      ctx := s.before, input :=
        { raw := b.input.raw, resolved := .block s.items, returnSlots := b.input.returnSlots,
          scope := b.input.scope, before := b.input.before }, site := b.site }
  have spelled := produce_spelling produced
  obtain ⟨m, aligned⟩ := spelled.aligned
  have placed : u.Γ = (request b u).context.ctx := by
    simpa only [ThreadedV2, loop, request, siteCallee, Total.Request.context,
      Option.map_none, Option.getD_none] using threaded.2.1
  have names : u.output.names = (request b u).context.names := by
    simpa only [ThreadedV2, loop, request, siteCallee, Total.Request.context,
      Option.map_none, Option.getD_none] using threaded.2.2
  have transport : ∀ Γ, Γ = (request b u).context.ctx →
      ∃ m : ContextMap b'.ctx Γ, Aligned m := by
    intro Γ eq
    subst Γ
    exact ⟨m, aligned⟩
  obtain ⟨m', aligned'⟩ := transport u.Γ placed
  refine ⟨b', ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨lowered, receipt, threaded⟩,
    accepted, m', Or.inr ?_⟩
  exact ⟨loop, placed, names, aligned', spelled.storageTyped, s, produced, spelled,
    s.after, s.items, rfl, rfl⟩

/-- A structural family of empty checked requests, not a restriction on the
universal accepted-input obligation. Counter, memo, names, other scope fields,
and contract fields not inspected by the canonical decoder are unrestricted.
There is no spelling, inference, or producer-success premise. -/
def EmptyPrimitiveInput (r : Total.Request) : Prop :=
  Policy r ∧ r.input.raw = [] ∧
  r.contract.transientRoots = [] ∧ r.contract.funs = [] ∧
  r.contract.enums = [] ∧ r.contract.ctor = none ∧
  r.contract.widths = [] ∧ r.contract.inits = [] ∧
  (∃ ps : List (Name × PrimTy),
    r.contract.vars = ps.map (fun (x, p) => (x, .prim p))) ∧
  ∃ ps : List (String × PrimTy),
    r.input.before.locals.1 = ps.map (fun (x, p) => (x, .val p 256 []))

private theorem primitive_locals_decoded (ps : List (String × PrimTy)) :
    Total.Decode.locals (ps.map (fun (x, p) => (x, .val p 256 []))) =
      some (ps.map (fun (x, p) => (x, Source.Agreement.sourceTy p))) := by
  induction ps with
  | nil => rfl
  | cons xp ps ih =>
    rcases xp with ⟨x, p⟩
    simp only [List.map_cons, Total.Decode.locals, Total.Decode.localTy, ih]
    rfl

private theorem primitive_state_decoded (ps : List (Name × PrimTy)) :
    ∃ parts, Total.Decode.stateVars (ps.map (fun (x, p) => (x, .prim p))) = some parts := by
  induction ps with
  | nil => exact ⟨_, rfl⟩
  | cons xp ps ih =>
    obtain ⟨parts, hparts⟩ := ih
    rcases xp with ⟨x, p⟩
    cases p <;> simp only [List.map_cons, Total.Decode.stateVars,
      Total.Decode.stateTy, hparts] <;> exact ⟨_, rfl⟩

/-- Shared success of the canonical context decoder for primitive storage. -/
private theorem primitive_context_decoded {r : Total.Request}
    (transient : r.contract.transientRoots = []) (funs : r.contract.funs = [])
    (enums : r.contract.enums = []) (ctor : r.contract.ctor = none)
    (widths : r.contract.widths = []) (inits : r.contract.inits = [])
    (state : List (Name × PrimTy))
    (vars : r.contract.vars = state.map (fun (x, p) => (x, .prim p))) :
    ∃ C, Total.Decode.context r = some C := by
  obtain ⟨parts, hparts⟩ := primitive_state_decoded state
  simp only [Total.Decode.context, Total.Decode.unit, transient, funs, enums,
    ctor, widths, inits, List.isEmpty_nil, Bool.true_and, Option.isNone_none,
    ite_true, vars, hparts]
  exact ⟨_, rfl⟩

/-- The fixed producer succeeds on this entire structural family. It reads the
original request without changing its checked scope or caller state. -/
theorem EmptyPrimitiveInput.produced {r} (h : EmptyPrimitiveInput r) :
    ∃ s, produce r = some s := by
  obtain ⟨policy, raw, transient, funs, enums, ctor, widths, inits,
    ⟨state, vars⟩, ⟨locals, hlocals⟩⟩ := h
  obtain ⟨C, hC⟩ := primitive_context_decoded transient funs enums ctor widths inits state vars
  let L := locals.map (fun (x, p) => (x, Source.Agreement.sourceTy p))
  refine ⟨_, produce_eq_some_iff.mpr ⟨policy, C, L, .nil, L, .nil,
    hC, ?_, ?_, rfl, rfl⟩⟩
  · rw [hlocals]
    exact primitive_locals_decoded locals
  · rw [raw]
    rfl

/-- Same-input association for every actual accepted production in the family.
Unlike `associated`, this theorem derives producer success. Neither that success
nor Source spelling is a premise; all actual production receipts are retained.
This component does not assert universal empty-input or loop coverage. -/
theorem EmptyPrimitiveInput.associated {b : Body} {u : Emitted}
    (loop : b.site = .loop) (h : EmptyPrimitiveInput (request b u))
    (production : @ProductionV2 productionNames b u) (accepted : Accepted u) :
    ∃ b' : Body, b'.SameInput b ∧
      @ProductionV2 productionNames b' u ∧ Accepted u ∧
      ∃ m, AssocV4 b' u m := by
  obtain ⟨s, produced⟩ := h.produced
  exact CheckedOverflowV4.associated b u loop production.1 production.2.1
    production.2.2 accepted s produced

/-- The existing Boolean sequence grammar under explicit checked policy.
Only structural fields and first-binding lookup are premises; spelling,
inference and producer success are conclusions. This is a component family,
not an exclusion from the original accepted-input obligation. -/
def BooleanSequenceInput (r : Total.Request) : Prop :=
  Policy r ∧ r.contract.transientRoots = [] ∧ r.contract.funs = [] ∧
  r.contract.enums = [] ∧ r.contract.ctor = none ∧
  r.contract.widths = [] ∧ r.contract.inits = [] ∧
  (∃ ps : List (Name × PrimTy),
    r.contract.vars = ps.map (fun (x, p) => (x, .prim p))) ∧
  ∃ (ps : List (String × PrimTy)) (names : List String),
    r.input.before.locals.1 = ps.map (fun (x, p) => (x, .val p 256 [])) ∧
    Coverage.BooleanDomain.Stmts names false r.input.raw ∧
    ∀ x ∈ names, (ps.find? (fun q => q.1 == x)).map Prod.snd = some .bool

/-- Every prior empty primitive input belongs to the sequence family. -/
theorem EmptyPrimitiveInput.booleanSequence {r} (h : EmptyPrimitiveInput r) :
    BooleanSequenceInput r := by
  obtain ⟨policy, raw, transient, funs, enums, ctor, widths, inits, state,
    ⟨ps, locals⟩⟩ := h
  refine ⟨policy, transient, funs, enums, ctor, widths, inits, state,
    ps, [], locals, ?_, ?_⟩
  · rw [raw]
    exact .nil
  · simp

/-- Existing Boolean inference proves actual fixed-producer success for finite
sequences of arbitrary length and nesting, without altering the request. -/
theorem BooleanSequenceInput.produced {r} (h : BooleanSequenceInput r) :
    ∃ s, produce r = some s := by
  obtain ⟨policy, transient, funs, enums, ctor, widths, inits,
    ⟨state, vars⟩, ps, names, locals, grammar, first⟩ := h
  obtain ⟨C, hC⟩ := primitive_context_decoded transient funs enums ctor widths inits state vars
  let L := ps.map (fun (x, p) => (x, Source.Agreement.sourceTy p))
  obtain ⟨rawSource, spelled, inferred, _⟩ :=
    Coverage.BooleanDomain.Stmts.inferred_at (C := C) (L := L)
      (Coverage.BooleanDomain.primitive_bound_names rfl first) grammar
  obtain ⟨d, hd⟩ := inferred (rawSource.nodes.length + 1) (by omega)
  refine ⟨_, produce_eq_some_iff.mpr ⟨policy, C, L, rawSource, L, d,
    hC, ?_, Total.Spells.Items.decode spelled, ?_, rfl⟩⟩
  · rw [locals]
    exact primitive_locals_decoded ps
  · exact hd

/-- Bind the sequence producer to actual accepted loop production, preserving
all original receipts and input fields. This does not claim that every grammar
member produces an accepted target or establish execution simulation. -/
theorem BooleanSequenceInput.associated {b : Body} {u : Emitted}
    (loop : b.site = .loop) (h : BooleanSequenceInput (request b u))
    (production : @ProductionV2 productionNames b u) (accepted : Accepted u) :
    ∃ b' : Body, b'.SameInput b ∧
      @ProductionV2 productionNames b' u ∧ Accepted u ∧
      ∃ m, AssocV4 b' u m := by
  obtain ⟨s, produced⟩ := h.produced
  exact CheckedOverflowV4.associated b u loop production.1 production.2.1
    production.2.2 accepted s produced

/-- A numeric head local updated by one existing arithmetic operator. The
remaining primitive locals may shadow the head name later in the list. This
is a sufficient component family, never a universal accepted-input filter. -/
def ArithmeticHeadInput (r : Total.Request) : Prop :=
  Policy r ∧ r.contract.transientRoots = [] ∧ r.contract.funs = [] ∧
  r.contract.enums = [] ∧ r.contract.ctor = none ∧
  r.contract.widths = [] ∧ r.contract.inits = [] ∧
  (∃ ps : List (Name × PrimTy),
    r.contract.vars = ps.map (fun (x, p) => (x, .prim p))) ∧
  ∃ (x : String) (p : PrimTy) (ps : List (String × PrimTy)) (op : BinOp),
    (p = .uint ∨ p = .int) ∧ (op = .add ∨ op = .sub ∨ op = .mul) ∧
    r.input.before.locals.1 = (x, .val p 256 []) ::
      ps.map (fun (y, q) => (y, .val q 256 [])) ∧
    r.input.raw = [.assign (.name x) (.binop op (.name x) (.name x))]

private theorem width_int_implicit (t : Source.IntTy)
    (B : Source.DeclName → Source.DeclName → Bool) (M : Source.DeclName → Bool) :
    (Source.STy.int t).implicit B M (.int t) = true := by
  change t.implicit t = true
  simp only [Source.IntTy.implicit, beq_self_eq_true, Nat.le_refl, decide_true,
    Bool.true_and, Bool.true_or]

private theorem width_int_common (t : Source.IntTy)
    (B : Source.DeclName → Source.DeclName → Bool) (M : Source.DeclName → Bool) :
    Source.STy.common? B M (.int t) (.int t) = some (.int t) := by
  simp only [Source.STy.common?, Source.STy.isConstTy, Bool.false_and,
    Bool.false_eq_true, if_false, Source.STy.mobile, width_int_implicit, if_true]

/-- Actual arithmetic inference at any resolved numeric local slot. -/
theorem width_arithmetic_local_stmt (C : Source.Ctx) (L : List (String × Source.STy))
    (x : String) (t : Source.IntTy) (op : BinOp) (hop : op = .add ∨ op = .sub ∨ op = .mul)
    (i : Nat) (resolved : (C.at L).resolve x = some (.loc i))
    (typed : (C.at L).tys[i]? = some (.int t)) :
    ∃ raw : Source.Syn (.stmt .body),
      Total.Decode.stmt .body (.assign (.name x) (.binop op (.name x) (.name x))) = some raw ∧
      Coverage.BooleanDomain.InfersStmt C L raw := by
  let τ := Source.STy.int t
  let locals := L
  let Γ := C.at locals
  have hr : Γ.resolve x = some (.loc i) := resolved
  have ht : Γ.tys[i]? = some τ := typed
  have leaf : Total.ArithmeticInference.Infers Γ (.name x) τ := .local hr ht
  have family : Total.ArithmeticInference.family op = some .arith := by
    rcases hop with rfl | rfl | rfl <;> rfl
  have common : Source.STy.common? Γ.isBase Γ.mapFree τ τ = some τ := by
    exact width_int_common t _ _
  have numeric : τ.isNumeric = true := by rfl
  have divisor : (Total.ArithmeticInference.divMod op && τ.isZeroConst) = false := by
    rcases hop with rfl | rfl | rfl <;> rfl
  have rhs := Total.ArithmeticInference.Infers.arith family leaf leaf common numeric divisor
  obtain ⟨s, hs⟩ := rhs.spelled (T := Total.Decode.tables1)
  obtain ⟨d, hd⟩ := rhs.inferN_of_le hs (n := s.nodes.length + 2)
    (by have := Total.ArithmeticInference.depth_le_nodes hs; omega)
  have hl : ∃ l : Source.LVal Γ (.ident x) τ,
      Source.LVal.inferN (s.nodes.length + 2) Γ (.ident x) = some ⟨τ, l⟩ := by
    simp only [Source.LVal.inferN]
    split
    · rename_i j hj
      have eq : j = i := by simpa only [hr, Option.some.injEq, Source.Denot.loc.injEq] using hj.symm
      subst j
      split
      · rename_i σ hσ
        have eq : σ = τ := by simpa only [ht, Option.some.injEq] using hσ.symm
        subst σ
        exact ⟨_, rfl⟩
      · simp_all only [reduceCtorEq]
    · simp_all only [Option.some.injEq, reduceCtorEq]
    · simp_all only [Option.some.injEq, Source.Denot.loc.injEq, imp_false, forall_eq']
  obtain ⟨l, hl⟩ := hl
  have implicit : τ.implicit Γ.isBase Γ.mapFree τ = true := by
    exact width_int_implicit t _ _
  have refused : Γ.assignRefused τ (.ident x) = false := by
    rfl
  have ha := Total.Decode.SuccessfulExpr.inferN_assign hl hd implicit refused
  have hai : Source.Typed.infer Γ (.assign .assign (.ident x) s) =
      some ⟨τ, .assign l d implicit refused⟩ := by
    have fuel : (Source.Syn.assign .assign (.ident x) s).nodes.length + 1 =
        s.nodes.length + 2 + 1 := by
      simp only [Source.Syn.nodes, List.length_cons, List.length_append, List.length_nil]
      omega
    unfold Source.Typed.infer
    rw [fuel]
    exact ha
  have hi : Coverage.BooleanDomain.InfersStmt C locals
      (k := .body) (.simpleStmt (.exprStmt (.assign .assign (.ident x) s))) := by
    refine ⟨rfl, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      exact ⟨_, Total.Decode.SuccessfulStmt.inferN_simple
        (Total.Decode.SuccessfulStmt.inferSimple_expr hai (by simp [Source.Syn.isUnderscore]))⟩
  refine ⟨_, ?_, hi⟩
  have decoded : Total.Decode.expr (.binop op (.name x) (.name x)) = some s := by
    simpa only [Total.Decode.expr_tables1] using hs
  simp only [Total.Decode.stmt, Total.Decode.simple, decoded]
  rfl

/-- The original head-slot interface specializes the shared local proof. -/
private theorem width_arithmetic_head_stmt (C : Source.Ctx) (L : List (String × Source.STy))
    (x : String) (t : Source.IntTy) (op : BinOp) (hop : op = .add ∨ op = .sub ∨ op = .mul) :
    ∃ raw : Source.Syn (.stmt .body),
      Total.Decode.stmt .body (.assign (.name x) (.binop op (.name x) (.name x))) = some raw ∧
      Coverage.BooleanDomain.InfersStmt C ((x, Source.STy.int t) :: L) raw := by
  apply width_arithmetic_local_stmt C ((x, .int t) :: L) x t op hop 0
  · simp [Source.Ctx.at, Source.Ctx.resolve, Source.Env.resolve, List.idxOf?_cons]
  · rfl

/-- Actual arithmetic item inference retains any valid Source integer width.
No spelling, inference-success or value-range premise is added. -/
theorem width_arithmetic_head_items (C : Source.Ctx) (L : List (String × Source.STy))
    (x : String) (t : Source.IntTy) (op : BinOp) (hop : op = .add ∨ op = .sub ∨ op = .mul) :
    ∃ (raw : Source.Syn (.list (.item .body)))
      (d : Source.ItemsD C ((x, Source.STy.int t) :: L) raw
        ((x, Source.STy.int t) :: L)),
      Total.Decode.items .body [.assign (.name x) (.binop op (.name x) (.name x))] = some raw ∧
      Source.ItemsD.infer C ((x, Source.STy.int t) :: L) raw =
        some ⟨_, d⟩ := by
  obtain ⟨raw, decoded, inferred⟩ := width_arithmetic_head_stmt C L x t op hop
  obtain ⟨d, hd⟩ := inferred.singleton
  refine ⟨_, _, ?_, hd⟩
  simp only [Total.Decode.items, decoded]
  rfl


private theorem arithmetic_head_items (C : Source.Ctx) (L : List (String × Source.STy))
    (x : String) (p : PrimTy) (op : BinOp)
    (hp : p = .uint ∨ p = .int) (hop : op = .add ∨ op = .sub ∨ op = .mul) :
    ∃ (raw : Source.Syn (.list (.item .body)))
      (d : Source.ItemsD C ((x, Source.Agreement.sourceTy p) :: L) raw
        ((x, Source.Agreement.sourceTy p) :: L)),
      Total.Decode.items .body [.assign (.name x) (.binop op (.name x) (.name x))] = some raw ∧
      Source.ItemsD.infer C ((x, Source.Agreement.sourceTy p) :: L) raw =
        some ⟨_, d⟩ := by
  rcases hp with rfl | rfl
  · exact width_arithmetic_head_items C L x .u256 op hop
  · exact width_arithmetic_head_items C L x { Source.IntTy.u256 with signed := true } op hop

/-- Actual fixed-producer success, derived from raw arithmetic and primitive
caller structure. No spelling, elaboration or success equation is a premise. -/
theorem ArithmeticHeadInput.produced {r} (h : ArithmeticHeadInput r) :
    ∃ s, produce r = some s := by
  obtain ⟨policy, transient, funs, enums, ctor, widths, inits,
    ⟨state, vars⟩, x, p, ps, op, hp, hop, locals, raw⟩ := h
  obtain ⟨C, hC⟩ := primitive_context_decoded transient funs enums ctor widths inits state vars
  obtain ⟨b, d, hb, hd⟩ := arithmetic_head_items C
    (ps.map (fun (y, q) => (y, Source.Agreement.sourceTy q))) x p op hp hop
  refine ⟨_, produce_eq_some_iff.mpr ⟨policy, C, _, b, _, d, hC, ?_, ?_, hd, rfl⟩⟩
  · rw [locals]
    exact primitive_locals_decoded ((x, p) :: ps)
  · simpa only [raw] using hb

/-- Associate this arithmetic family with the same actual accepted loop output;
all production, placement and storage evidence is retained. -/
theorem ArithmeticHeadInput.associated {b : Body} {u : Emitted}
    (loop : b.site = .loop) (h : ArithmeticHeadInput (request b u))
    (production : @ProductionV2 productionNames b u) (accepted : Accepted u) :
    ∃ b' : Body, b'.SameInput b ∧
      @ProductionV2 productionNames b' u ∧ Accepted u ∧
      ∃ m, AssocV4 b' u m := by
  obtain ⟨s, produced⟩ := h.produced
  exact CheckedOverflowV4.associated b u loop production.1 production.2.1
    production.2.2 accepted s produced

/-- The existing width decoder preserves a Source type whose values lift to
its model local. This is one-way alignment, not model range coverage. -/
theorem width_local_liftable {t : LocalTy} {τ : Source.STy}
    (h : Total.Decode.localTyW t = some τ) : Liftable τ t.toLTy := by
  cases t with
  | val p bits shape =>
    cases shape with
    | cons _ _ => simp [Total.Decode.localTyW] at h
    | nil =>
      cases p <;>
        simp only [Total.Decode.localTyW, Total.Decode.primTy, Total.Decode.primElem] at h
      · split at h <;> simp [Source.Elem.ty] at h
        subst τ
        exact liftable_bool
      · split at h <;> simp [Source.Elem.ty] at h
        subst τ
        exact liftable_int _
      · split at h <;> simp [Source.Elem.ty] at h
        subst τ
        exact liftable_int _
  | _ => simp [Total.Decode.localTyW] at h

/-- Successful width-aware local decoding supplies positional alignment,
without changing the original full-width producer or storage decoder. -/
theorem width_locals_aligned {Γ : ECtx} {L : List (String × Source.STy)}
    (h : Total.Decode.tablesW.locals Γ = some L) :
    ∃ m : ContextMap (Source.tysOf L) (ECtx.toNCtx Γ).ctx, Aligned m := by
  induction Γ generalizing L with
  | nil =>
    simp [Total.Decode.Tables.locals] at h
    subst L
    exact ⟨.empty, .nil⟩
  | cons xt Γ ih =>
    rcases xt with ⟨x, t⟩
    cases ht : Total.Decode.localTyW t with
    | none => simp [Total.Decode.Tables.locals, Total.Decode.tablesW, ht] at h
    | some τ =>
      cases hl : Total.Decode.tablesW.locals Γ with
      | none =>
        change (do pure ((x, ← Total.Decode.localTyW t) ::
          (← Total.Decode.tablesW.locals Γ))) = some L at h
        simp [ht, hl] at h
      | some L' =>
        change (do pure ((x, ← Total.Decode.localTyW t) ::
          (← Total.Decode.tablesW.locals Γ))) = some L at h
        simp [ht, hl] at h
        cases h
        obtain ⟨m, hm⟩ := ih hl
        exact ⟨m.cons τ t.toLTy, .cons τ t.toLTy hm (width_local_liftable ht)⟩

/-- Additive checked producer retaining the original policy, canonical context
and raw decoder, but spelling caller locals at their actual valid widths.
Unsupported inputs remain obligations, not exclusions from coverage. -/
def produceWidths (r : Total.Request) : Option Total.SourceProgram :=
  if Policy r then do
    let C ← Total.Decode.context r
    let L ← Total.Decode.tablesW.locals r.input.before.locals.1
    let raw ← Total.Decode.items .body r.input.raw
    let ⟨L', d⟩ ← Source.ItemsD.infer C L raw
    pure ⟨C.env, C.rets, C.inModifier, .body, Source.tysOf L, Source.tysOf L', d.toR⟩
  else none

/-- Exact stage receipts for the additive width-preserving producer. -/
theorem produceWidths_eq_some_iff {r s} : produceWidths r = some s ↔
    Policy r ∧ ∃ (C : Source.Ctx) (L : List (String × Source.STy))
      (raw : Source.Syn (.list (.item .body))) (L' : List (String × Source.STy))
      (d : Source.ItemsD C L raw L'),
      Total.Decode.context r = some C ∧
      Total.Decode.tablesW.locals r.input.before.locals.1 = some L ∧
      Total.Decode.items .body r.input.raw = some raw ∧
      Source.ItemsD.infer C L raw = some ⟨L', d⟩ ∧
      s = ⟨C.env, C.rets, C.inModifier, .body, Source.tysOf L, Source.tysOf L', d.toR⟩ := by
  unfold produceWidths
  split
  · rename_i policy
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq, policy, true_and]
    constructor
    · rintro ⟨C, hC, L, hL, raw, hr, ⟨L', d⟩, hd, rfl⟩
      exact ⟨C, L, raw, L', d, hC, hL, hr, hd, rfl⟩
    · rintro ⟨C, L, raw, L', d, hC, hL, hr, hd, rfl⟩
      exact ⟨C, hC, L, hL, raw, hr, ⟨L', d⟩, hd, rfl⟩
  · rename_i policy
    simp only [reduceCtorEq, policy, false_and]

/-- Width decoding preserves every local accepted by the original decoder. -/
private theorem local_width_preserves {t τ} (h : Total.Decode.localTy t = some τ) :
    Total.Decode.localTyW t = some τ := by
  cases t with
  | val p bits shape =>
    cases shape with
    | cons _ _ => simp [Total.Decode.localTy] at h
    | nil =>
      by_cases hb : bits = 256
      · subst bits
        cases p <;> simpa [Total.Decode.localTy, Total.Decode.localTyW,
          Total.Decode.primTy, Total.Decode.primElem, Source.Elem.ty,
          Source.Agreement.sourceTy, Source.IntTy.u256] using h
      · simp [Total.Decode.localTy, hb] at h
  | _ => simp [Total.Decode.localTy] at h

/-- The additive local decoder preserves successful full-width contexts,
including mixed primitives and repeated names. -/
theorem width_locals_preserve {Γ : ECtx} {L : List (String × Source.STy)}
    (h : Total.Decode.locals Γ = some L) : Total.Decode.tablesW.locals Γ = some L := by
  induction Γ generalizing L with
  | nil => simpa [Total.Decode.locals, Total.Decode.Tables.locals] using h
  | cons xt Γ ih =>
    rcases xt with ⟨x, t⟩
    simp only [Total.Decode.locals, Option.bind_eq_bind, Option.pure_def,
      Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨τ, ht, tail, htail, rfl⟩ := h
    change (Total.Decode.localTyW t >>= fun τ =>
      Total.Decode.tablesW.locals Γ >>= fun tail => pure ((x, τ) :: tail)) = _
    rw [local_width_preserves ht, ih htail]
    rfl

/-- Every success of the original checked producer survives unchanged in the
width-aware producer. This transfer theorem does not assert universal success. -/
theorem produceWidths_of_produce {r s} (h : produce r = some s) :
    produceWidths r = some s := by
  obtain ⟨policy, C, L, raw, L', d, hC, hL, hr, hd, hs⟩ := produce_eq_some_iff.mp h
  exact produceWidths_eq_some_iff.mpr
    ⟨policy, C, L, raw, L', d, hC, width_locals_preserve hL, hr, hd, hs⟩

/-- Local width decoding supplies alignment at the unchanged caller context. -/
theorem produceWidths_aligned {r s} (h : produceWidths r = some s) :
    ∃ m : ContextMap s.before r.context.ctx, Aligned m := by
  obtain ⟨policy, C, L, raw, L', d, _, hL, _, _, rfl⟩ := produceWidths_eq_some_iff.mp h
  obtain ⟨contract, input, callee⟩ := r
  have none : callee = none := policy.1
  subst none
  have names_eq : ∀ Γ : ECtx,
      (@ECtx.toNCtx productionNames Γ).ctx = (@ECtx.toNCtx input.names Γ).ctx := by
    intro Γ
    induction Γ with
    | nil => rfl
    | cons xt Γ ih => exact congrArg (List.cons xt.2.toLTy) ih
  change ∃ m : ContextMap (Source.tysOf L)
    (@ECtx.toNCtx input.names input.before.locals.1).ctx, Aligned m
  rw [← names_eq]
  exact width_locals_aligned hL

/-- The environment decoder is unchanged, so canonical storage evidence is retained. -/
theorem produceWidths_storageTyped {r s} (h : produceWidths r = some s) : StorageTyped s.env r.contract := by
  obtain ⟨_, C, L, raw, L', d, hC, _, _, _, rfl⟩ := produceWidths_eq_some_iff.mp h
  exact context_storageTyped hC

/-- Exact produced-body evidence for the shared successor owner. This does not
assert membership in the unchanged AssocV4 or any existing diagram. -/
theorem width_produced_body (b : Body) (u : Emitted) (loop : b.site = .loop)
    (production : @ProductionV2 productionNames b u) (accepted : Accepted u)
    (s : Total.SourceProgram) (produced : produceWidths (request b u) = some s) :
    ∃ b' : Body, b'.SameInput b ∧
      @ProductionV2 productionNames b' u ∧ Accepted u ∧
      ∃ m : ContextMap b'.ctx u.Γ, b'.site = .loop ∧
        u.Γ = (request b' u).context.ctx ∧
        u.output.names = (request b' u).context.names ∧
        Aligned m ∧ StorageTyped b'.E u.C ∧
        produceWidths (request b' u) = some s ∧ Reads b' s := by
  let b' : Body :=
    { E := s.env, returns := s.returns, modifier := s.modifier, control := s.control,
      ctx := s.before, input :=
        { raw := b.input.raw, resolved := .block s.items, returnSlots := b.input.returnSlots,
          scope := b.input.scope, before := b.input.before }, site := b.site }
  obtain ⟨m, aligned⟩ := produceWidths_aligned produced
  have placed : u.Γ = (request b u).context.ctx := by
    simpa only [ThreadedV2, loop, request, siteCallee, Total.Request.context,
      Option.map_none, Option.getD_none] using production.2.2.2.1
  have names : u.output.names = (request b u).context.names := by
    simpa only [ThreadedV2, loop, request, siteCallee, Total.Request.context,
      Option.map_none, Option.getD_none] using production.2.2.2.2
  have transport : ∀ Γ, Γ = (request b u).context.ctx →
      ∃ m : ContextMap b'.ctx Γ, Aligned m := by
    intro Γ eq
    subst Γ
    exact ⟨m, aligned⟩
  obtain ⟨m', aligned'⟩ := transport u.Γ placed
  exact ⟨b', ⟨rfl, rfl, rfl, rfl, rfl⟩, production, accepted, m', loop,
    placed, names, aligned', produceWidths_storageTyped produced, produced,
    s.after, s.items, rfl, rfl⟩

/-- Numeric locals retain sign and every valid Source integer width. -/
theorem integer_width_locals_decoded (ts : List (String × Source.IntTy)) :
    Total.Decode.tablesW.locals (ts.map (fun (x, t) =>
      (x, .val (Solidity.Lowering.V07.integerPrim t) t.bits []))) =
      some (ts.map (fun (x, t) => (x, Source.STy.int t))) := by
  induction ts with
  | nil => rfl
  | cons xt ts ih =>
    rcases xt with ⟨x, ⟨signed, bits, valid⟩⟩
    cases signed <;>
      simp [Total.Decode.Tables.locals, Total.Decode.tablesW, Total.Decode.localTyW,
        Total.Decode.primTy, Total.Decode.primElem, Solidity.Lowering.V07.integerPrim,
        Source.Elem.ty, valid, ih] at *

/-- A structural empty checked family with actual-width integer caller locals.
This is sufficient membership, never a restriction on universal accepted inputs. -/
def EmptyWidthInput (r : Total.Request) : Prop :=
  Policy r ∧ r.input.raw = [] ∧
  r.contract.transientRoots = [] ∧ r.contract.funs = [] ∧
  r.contract.enums = [] ∧ r.contract.ctor = none ∧
  r.contract.widths = [] ∧ r.contract.inits = [] ∧
  (∃ ps : List (Name × PrimTy),
    r.contract.vars = ps.map (fun (x, p) => (x, .prim p))) ∧
  ∃ ts : List (String × Source.IntTy),
    r.input.before.locals.1 = ts.map (fun (x, t) =>
      (x, .val (Solidity.Lowering.V07.integerPrim t) t.bits []))

/-- Producer success follows from structural fields, without spelling or success premises. -/
theorem EmptyWidthInput.produced {r} (h : EmptyWidthInput r) :
    ∃ s, produceWidths r = some s := by
  obtain ⟨policy, raw, transient, funs, enums, ctor, widths, inits,
    ⟨state, vars⟩, ⟨locals, hlocals⟩⟩ := h
  obtain ⟨C, hC⟩ := primitive_context_decoded transient funs enums ctor widths inits state vars
  let L := locals.map (fun (x, p) => (x, Source.STy.int p))
  refine ⟨_, produceWidths_eq_some_iff.mpr ⟨policy, C, L, .nil, L, .nil,
    hC, ?_, ?_, rfl, rfl⟩⟩
  · rw [hlocals]
    exact integer_width_locals_decoded locals
  · rw [raw]
    rfl


/-- A structural checked arithmetic family at every valid integer width.
Integer-only tails may shadow the head name. This sufficient family does not
exclude Boolean tails or any other input from the universal coverage goal. -/
def WidthArithmeticHeadInput (r : Total.Request) : Prop :=
  Policy r ∧ r.contract.transientRoots = [] ∧ r.contract.funs = [] ∧
  r.contract.enums = [] ∧ r.contract.ctor = none ∧
  r.contract.widths = [] ∧ r.contract.inits = [] ∧
  (∃ ps : List (Name × PrimTy),
    r.contract.vars = ps.map (fun (x, p) => (x, .prim p))) ∧
  ∃ (x : String) (t : Source.IntTy) (ts : List (String × Source.IntTy)) (op : BinOp),
    (op = .add ∨ op = .sub ∨ op = .mul) ∧
    r.input.before.locals.1 = ((x, t) :: ts).map (fun (y, q) =>
      (y, .val (Solidity.Lowering.V07.integerPrim q) q.bits [])) ∧
    r.input.raw = [.assign (.name x) (.binop op (.name x) (.name x))]

/-- Actual-width producer success is derived from structural input fields,
without a decoding, spelling, inference or producer-success premise. -/
theorem WidthArithmeticHeadInput.produced {r} (h : WidthArithmeticHeadInput r) :
    ∃ s, produceWidths r = some s := by
  obtain ⟨policy, transient, funs, enums, ctor, widths, inits,
    ⟨state, vars⟩, x, t, ts, op, hop, locals, raw⟩ := h
  obtain ⟨C, hC⟩ := primitive_context_decoded transient funs enums ctor widths inits state vars
  obtain ⟨b, d, hb, hd⟩ := width_arithmetic_head_items C
    (ts.map (fun (y, q) => (y, Source.STy.int q))) x t op hop
  refine ⟨_, produceWidths_eq_some_iff.mpr ⟨policy, C, _, b, _, d, hC, ?_, ?_, hd, rfl⟩⟩
  · rw [locals]
    exact integer_width_locals_decoded ((x, t) :: ts)
  · simpa only [raw] using hb

/-- Structural membership discharges producer success while actual loop
production and acceptance remain required and preserved. No diagram adoption
or nonempty partial-elaboration completeness is asserted. -/
theorem WidthArithmeticHeadInput.produced_body {b : Body} {u : Emitted}
    (loop : b.site = .loop) (h : WidthArithmeticHeadInput (request b u))
    (production : @ProductionV2 productionNames b u) (accepted : Accepted u) :
    ∃ (s : Total.SourceProgram) (b' : Body), b'.SameInput b ∧
      @ProductionV2 productionNames b' u ∧ Accepted u ∧
      ∃ m : ContextMap b'.ctx u.Γ, b'.site = .loop ∧
        u.Γ = (request b' u).context.ctx ∧
        u.output.names = (request b' u).context.names ∧
        Aligned m ∧ StorageTyped b'.E u.C ∧
        produceWidths (request b' u) = some s ∧ Reads b' s := by
  obtain ⟨s, produced⟩ := h.produced
  exact ⟨s, width_produced_body b u loop production accepted s produced⟩

/-- Structural scalar local shapes supported by width decoding. This is a
component domain, not an exclusion from accepted-input coverage. -/
def WidthLocalShape : LocalTy → Prop
  | .val .bool bits [] => bits = 256
  | .val .uint bits [] | .val .int bits [] => bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256
  | _ => False

/-- Structural local shapes derive decoding; no successful decoding is assumed. -/
theorem width_locals_decoded {Γ : ECtx}
    (h : ∀ q ∈ Γ, WidthLocalShape q.2) :
    ∃ L, Total.Decode.tablesW.locals Γ = some L := by
  induction Γ with
  | nil => exact ⟨[], rfl⟩
  | cons xt Γ ih =>
    rcases xt with ⟨x, t⟩
    have ht : WidthLocalShape t := h (x, t) (by simp)
    obtain ⟨L, hL⟩ := ih (fun q hq => h q (by simp [hq]))
    have decodedLocal : ∃ τ, Total.Decode.localTyW t = some τ := by
      cases t with
      | val p bits shape =>
        cases shape with
        | cons _ _ => cases p <;> cases ht
        | nil =>
          cases p <;> simp only [WidthLocalShape] at ht <;>
            simp [Total.Decode.localTyW, Total.Decode.primTy, Total.Decode.primElem, ht]
      | _ => cases ht
    obtain ⟨τ, hτ⟩ := decodedLocal
    refine ⟨(x, τ) :: L, ?_⟩
    change (Total.Decode.localTyW t >>= fun τ =>
      Total.Decode.tablesW.locals Γ >>= fun tail => pure ((x, τ) :: tail)) = _
    rw [hτ, hL]
    rfl

/-- Width decoding preserves actual first-binding position and type. -/
theorem width_local_index {Γ : ECtx} {L : List (String × Source.STy)}
    {rawTy : LocalTy} {sourceTy : Source.STy}
    (localDecoded : Total.Decode.localTyW rawTy = some sourceTy)
    (decoded : Total.Decode.tablesW.locals Γ = some L) {x : String}
    (first : (Γ.find? (fun q => q.1 == x)).map Prod.snd = some rawTy) :
    ∃ i, (L.map Prod.fst).idxOf? x = some i ∧ (L.map Prod.snd)[i]? = some sourceTy := by
  induction Γ generalizing L with
  | nil => cases first
  | cons yt Γ ih =>
    rcases yt with ⟨y, t⟩
    change (Total.Decode.localTyW t >>= fun τ =>
      Total.Decode.tablesW.locals Γ >>= fun tail => pure ((y, τ) :: tail)) = _ at decoded
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at decoded
    obtain ⟨τ, ht, tail, htail, rfl⟩ := decoded
    by_cases hy : y = x
    · subst y
      have eq : t = rawTy := by simpa [List.find?_cons] using first
      subst t
      have eq : τ = sourceTy := Option.some.inj (ht.symm.trans localDecoded)
      subst τ
      exact ⟨0, by simp [List.idxOf?_cons], rfl⟩
    · have hfirst : (Γ.find? (fun q => q.1 == x)).map Prod.snd =
          some rawTy := by simpa [List.find?_cons, hy] using first
      obtain ⟨i, hi, hb⟩ := ih htail hfirst
      exact ⟨i + 1, by simp only [List.map_cons, List.idxOf?_cons, beq_iff_eq,
        hy, ↓reduceIte, hi, Option.map_some], by simpa only [List.map_cons,
        List.getElem?_cons_succ] using hb⟩

private theorem width_boolean_index {Γ : ECtx} {L : List (String × Source.STy)}
    (decoded : Total.Decode.tablesW.locals Γ = some L) {x : String}
    (first : (Γ.find? (fun q => q.1 == x)).map Prod.snd = some (.val .bool 256 [])) :
    ∃ i, (L.map Prod.fst).idxOf? x = some i ∧ (L.map Prod.snd)[i]? = some .bool := by
  exact width_local_index (by rfl) decoded first

/-- Actual first-binding Boolean lookup survives width decoding, including
mixed narrow integers and repeated caller names. -/
theorem width_boolean_bound_names {Γ : ECtx} {L : List (String × Source.STy)}
    (C : Source.Ctx) (decoded : Total.Decode.tablesW.locals Γ = some L)
    (names : List String)
    (first : ∀ x ∈ names,
      (Γ.find? (fun q => q.1 == x)).map Prod.snd = some (.val .bool 256 [])) :
    Coverage.BooleanDomain.BoundNames (C.at L) names := by
  intro x hx
  obtain ⟨i, hi, ht⟩ := width_boolean_index decoded (first x hx)
  refine ⟨i, ?_, ?_⟩
  · simp only [Source.Ctx.resolve, Source.Env.resolve, Source.Ctx.at, hi]
  · simpa only [Source.Ctx.tys, Source.Ctx.at] using ht

/-- Boolean grammar with arbitrary structurally supported width-local shapes.
Only raw field shapes and raw first-binding lookup are required. -/
def WidthBooleanSequenceInput (r : Total.Request) : Prop :=
  Policy r ∧ r.contract.transientRoots = [] ∧ r.contract.funs = [] ∧
  r.contract.enums = [] ∧ r.contract.ctor = none ∧
  r.contract.widths = [] ∧ r.contract.inits = [] ∧
  (∃ ps : List (Name × PrimTy),
    r.contract.vars = ps.map (fun (x, p) => (x, .prim p))) ∧
  (∀ q ∈ r.input.before.locals.1, WidthLocalShape q.2) ∧
  ∃ names : List String, Coverage.BooleanDomain.Stmts names false r.input.raw ∧
    ∀ x ∈ names, (r.input.before.locals.1.find? (fun q => q.1 == x)).map Prod.snd =
      some (.val .bool 256 [])

/-- Fixed width-producer success follows from structural fields and the
existing Boolean grammar, with no decoder or producer-success premise. -/
theorem WidthBooleanSequenceInput.produced {r} (h : WidthBooleanSequenceInput r) :
    ∃ s, produceWidths r = some s := by
  obtain ⟨policy, transient, funs, enums, ctor, widths, inits,
    ⟨state, vars⟩, shapes, names, grammar, first⟩ := h
  obtain ⟨C, hC⟩ := primitive_context_decoded transient funs enums ctor widths inits state vars
  obtain ⟨L, hL⟩ := width_locals_decoded shapes
  obtain ⟨rawSource, spelled, inferred, _⟩ :=
    Coverage.BooleanDomain.Stmts.inferred_at
      (width_boolean_bound_names C hL names first) grammar
  obtain ⟨d, hd⟩ := inferred (rawSource.nodes.length + 1) (by omega)
  exact ⟨_, produceWidths_eq_some_iff.mpr ⟨policy, C, L, rawSource, L, d,
    hC, hL, Total.Spells.Items.decode spelled, hd, rfl⟩⟩

/-- Actual production/acceptance stay required and unchanged when structural
width-Boolean membership discharges the producer stage. -/
theorem WidthBooleanSequenceInput.produced_body {b : Body} {u : Emitted}
    (loop : b.site = .loop) (h : WidthBooleanSequenceInput (request b u))
    (production : @ProductionV2 productionNames b u) (accepted : Accepted u) :
    ∃ (s : Total.SourceProgram) (b' : Body), b'.SameInput b ∧
      @ProductionV2 productionNames b' u ∧ Accepted u ∧
      ∃ m : ContextMap b'.ctx u.Γ, b'.site = .loop ∧
        u.Γ = (request b' u).context.ctx ∧
        u.output.names = (request b' u).context.names ∧
        Aligned m ∧ StorageTyped b'.E u.C ∧
        produceWidths (request b' u) = some s ∧ Reads b' s := by
  obtain ⟨s, produced⟩ := h.produced
  exact ⟨s, width_produced_body b u loop production accepted s produced⟩

/-- Checked head arithmetic with any structurally supported scalar tail.
Later Boolean or integer bindings may repeat the head name. This is a sufficient
component family, never a restriction on universal accepted-input coverage. -/
def MixedWidthArithmeticHeadInput (r : Total.Request) : Prop :=
  Policy r ∧ r.contract.transientRoots = [] ∧ r.contract.funs = [] ∧
  r.contract.enums = [] ∧ r.contract.ctor = none ∧
  r.contract.widths = [] ∧ r.contract.inits = [] ∧
  (∃ ps : List (Name × PrimTy),
    r.contract.vars = ps.map (fun (x, p) => (x, .prim p))) ∧
  ∃ (x : String) (t : Source.IntTy) (tail : ECtx) (op : BinOp),
    (op = .add ∨ op = .sub ∨ op = .mul) ∧
    (∀ q ∈ tail, WidthLocalShape q.2) ∧
    r.input.before.locals.1 =
      (x, .val (Solidity.Lowering.V07.integerPrim t) t.bits []) :: tail ∧
    r.input.raw = [.assign (.name x) (.binop op (.name x) (.name x))]

private theorem width_integer_decoded (t : Source.IntTy) :
    Total.Decode.localTyW (.val (Solidity.Lowering.V07.integerPrim t) t.bits []) =
      some (.int t) := by
  rcases t with ⟨signed, bits, valid⟩
  cases signed <;> simp [Total.Decode.localTyW, Total.Decode.primTy,
    Total.Decode.primElem, Solidity.Lowering.V07.integerPrim, Source.Elem.ty, valid]

private theorem width_integer_head_decoded (x : String) (t : Source.IntTy)
    {tail : ECtx} {L : List (String × Source.STy)}
    (hL : Total.Decode.tablesW.locals tail = some L) :
    Total.Decode.tablesW.locals
      ((x, .val (Solidity.Lowering.V07.integerPrim t) t.bits []) :: tail) =
      some ((x, Source.STy.int t) :: L) := by
  change (Total.Decode.localTyW (.val (Solidity.Lowering.V07.integerPrim t) t.bits []) >>= fun τ =>
    Total.Decode.tablesW.locals tail >>= fun rest => pure ((x, τ) :: rest)) =
      some ((x, Source.STy.int t) :: L)
  rw [width_integer_decoded t, hL]
  rfl

/-- Mixed-tail shapes derive the actual local receipt; the shared arithmetic
inference proof keeps the first head binding and its exact integer width. -/
theorem MixedWidthArithmeticHeadInput.produced {r}
    (h : MixedWidthArithmeticHeadInput r) : ∃ s, produceWidths r = some s := by
  obtain ⟨policy, transient, funs, enums, ctor, widths, inits,
    ⟨state, vars⟩, x, t, tail, op, hop, shapes, locals, raw⟩ := h
  obtain ⟨C, hC⟩ := primitive_context_decoded transient funs enums ctor widths inits state vars
  obtain ⟨L, hL⟩ := width_locals_decoded shapes
  obtain ⟨b, d, hb, hd⟩ := width_arithmetic_head_items C L x t op hop
  refine ⟨_, produceWidths_eq_some_iff.mpr ⟨policy, C, _, b, _, d, hC, ?_, ?_, hd, rfl⟩⟩
  · rw [locals]
    exact width_integer_head_decoded x t hL
  · simpa only [raw] using hb

/-- Derived mixed-tail producer success is bound to the unchanged actual loop
production, acceptance, caller placement and same-input body evidence. -/
theorem MixedWidthArithmeticHeadInput.produced_body {b : Body} {u : Emitted}
    (loop : b.site = .loop) (h : MixedWidthArithmeticHeadInput (request b u))
    (production : @ProductionV2 productionNames b u) (accepted : Accepted u) :
    ∃ (s : Total.SourceProgram) (b' : Body), b'.SameInput b ∧
      @ProductionV2 productionNames b' u ∧ Accepted u ∧
      ∃ m : ContextMap b'.ctx u.Γ, b'.site = .loop ∧
        u.Γ = (request b' u).context.ctx ∧
        u.output.names = (request b' u).context.names ∧
        Aligned m ∧ StorageTyped b'.E u.C ∧
        produceWidths (request b' u) = some s ∧ Reads b' s := by
  obtain ⟨s, produced⟩ := h.produced
  exact ⟨s, width_produced_body b u loop production accepted s produced⟩

/-- Finite arithmetic updates may select different resolved numeric locals.
The exact ordered list is inferred with the same locals after each update. -/
theorem width_arithmetic_locals_items (C : Source.Ctx)
    (L : List (String × Source.STy)) (updates : List (String × Source.IntTy × BinOp))
    (bound : ∀ q ∈ updates,
      (q.2.2 = .add ∨ q.2.2 = .sub ∨ q.2.2 = .mul) ∧
      ∃ i, (C.at L).resolve q.1 = some (.loc i) ∧
        (C.at L).tys[i]? = some (.int q.2.1)) :
    ∃ raw : Source.Syn (.list (.item .body)),
      Total.Decode.items .body (updates.map (fun q =>
        RawStmt.assign (.name q.1) (.binop q.2.2 (.name q.1) (.name q.1)))) = some raw ∧
      Coverage.BooleanDomain.InfersItems C L raw := by
  induction updates with
  | nil =>
    refine ⟨.nil, rfl, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n => exact ⟨.nil, rfl⟩
  | cons q qs ih =>
    obtain ⟨allowed, i, resolved, typed⟩ := bound q (by simp)
    obtain ⟨stmt, decoded, inferred⟩ :=
      width_arithmetic_local_stmt C L q.1 q.2.1 q.2.2 allowed i resolved typed
    obtain ⟨rest, decodedRest, inferredRest⟩ := ih (fun q hq => bound q (by simp [hq]))
    refine ⟨.cons (.stmtItem stmt) rest, ?_, ?_⟩
    · simp only [List.map_cons, Total.Decode.items, decoded, decodedRest]
      rfl
    · intro n hn
      simp only [Source.Syn.nodes, List.length_cons, List.length_append] at hn
      cases n with
      | zero => omega
      | succ n =>
        obtain ⟨ds, hs⟩ := inferred.2 n (by omega)
        obtain ⟨dr, hr⟩ := inferredRest n (by omega)
        exact ⟨_, Total.Decode.SuccessfulStmt.inferItems_stmt hs hr⟩

/-- Every finite list of supported head updates has actual raw decoding and
Source inference at all sufficient node-count fuel, with locals unchanged. -/
theorem width_arithmetic_sequence_items (C : Source.Ctx)
    (L : List (String × Source.STy)) (x : String) (t : Source.IntTy)
    (ops : List BinOp) (allowed : ∀ op ∈ ops, op = .add ∨ op = .sub ∨ op = .mul) :
    ∃ raw : Source.Syn (.list (.item .body)),
      Total.Decode.items .body (ops.map (fun op =>
        RawStmt.assign (.name x) (.binop op (.name x) (.name x)))) = some raw ∧
      Coverage.BooleanDomain.InfersItems C ((x, Source.STy.int t) :: L) raw := by
  obtain ⟨raw, decoded, inferred⟩ := width_arithmetic_locals_items C
    ((x, .int t) :: L) (ops.map (fun op => (x, t, op))) (by
      intro q hq
      obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hq
      refine ⟨allowed op hop, 0, ?_, rfl⟩
      simp [Source.Ctx.at, Source.Ctx.resolve, Source.Env.resolve, List.idxOf?_cons])
  exact ⟨raw, by simpa only [List.map_map] using decoded, inferred⟩

/-- Finite checked arithmetic sequences at one numeric head with mixed
scalar tails. Length, order and repeated operations are unrestricted; this
sufficient structural family is not universal accepted-input coverage. -/
def WidthArithmeticSequenceInput (r : Total.Request) : Prop :=
  Policy r ∧ r.contract.transientRoots = [] ∧ r.contract.funs = [] ∧
  r.contract.enums = [] ∧ r.contract.ctor = none ∧
  r.contract.widths = [] ∧ r.contract.inits = [] ∧
  (∃ ps : List (Name × PrimTy),
    r.contract.vars = ps.map (fun (x, p) => (x, .prim p))) ∧
  ∃ (x : String) (t : Source.IntTy) (tail : ECtx) (ops : List BinOp),
    (∀ op ∈ ops, op = .add ∨ op = .sub ∨ op = .mul) ∧
    (∀ q ∈ tail, WidthLocalShape q.2) ∧
    r.input.before.locals.1 =
      (x, .val (Solidity.Lowering.V07.integerPrim t) t.bits []) :: tail ∧
    r.input.raw = ops.map (fun op =>
      RawStmt.assign (.name x) (.binop op (.name x) (.name x)))

/-- Structural sequence membership derives exact producer success at the
public inference fuel, without assuming decoding, spelling or success. -/
theorem WidthArithmeticSequenceInput.produced {r}
    (h : WidthArithmeticSequenceInput r) : ∃ s, produceWidths r = some s := by
  obtain ⟨policy, transient, funs, enums, ctor, widths, inits,
    ⟨state, vars⟩, x, t, tail, ops, allowed, shapes, locals, raw⟩ := h
  obtain ⟨C, hC⟩ := primitive_context_decoded transient funs enums ctor widths inits state vars
  obtain ⟨L, hL⟩ := width_locals_decoded shapes
  obtain ⟨b, hb, inferred⟩ := width_arithmetic_sequence_items C L x t ops allowed
  obtain ⟨d, hd⟩ := inferred (b.nodes.length + 1) (by omega)
  refine ⟨_, produceWidths_eq_some_iff.mpr ⟨policy, C, _, b, _, d, hC, ?_, ?_, hd, rfl⟩⟩
  · rw [locals]
    exact width_integer_head_decoded x t hL
  · simpa only [raw] using hb

/-- Finite sequence success feeds the existing body bridge; actual production
and acceptance remain required and all placement/typing receipts are retained. -/
theorem WidthArithmeticSequenceInput.produced_body {b : Body} {u : Emitted}
    (loop : b.site = .loop) (h : WidthArithmeticSequenceInput (request b u))
    (production : @ProductionV2 productionNames b u) (accepted : Accepted u) :
    ∃ (s : Total.SourceProgram) (b' : Body), b'.SameInput b ∧
      @ProductionV2 productionNames b' u ∧ Accepted u ∧
      ∃ m : ContextMap b'.ctx u.Γ, b'.site = .loop ∧
        u.Γ = (request b' u).context.ctx ∧
        u.output.names = (request b' u).context.names ∧
        Aligned m ∧ StorageTyped b'.E u.C ∧
        produceWidths (request b' u) = some s ∧ Reads b' s := by
  obtain ⟨s, produced⟩ := h.produced
  exact ⟨s, width_produced_body b u loop production accepted s produced⟩


/-- Supported scalar locals with ordered arithmetic updates selected by actual
first-binding raw lookup. This is a sufficient family, not a coverage exclusion. -/
def WidthArithmeticLocalsInput (r : Total.Request) : Prop :=
  Policy r ∧ r.contract.transientRoots = [] ∧ r.contract.funs = [] ∧
  r.contract.enums = [] ∧ r.contract.ctor = none ∧
  r.contract.widths = [] ∧ r.contract.inits = [] ∧
  (∃ ps : List (Name × PrimTy),
    r.contract.vars = ps.map (fun (x, p) => (x, .prim p))) ∧
  (∀ q ∈ r.input.before.locals.1, WidthLocalShape q.2) ∧
  ∃ updates : List (String × Source.IntTy × BinOp),
    (∀ q ∈ updates, (q.2.2 = .add ∨ q.2.2 = .sub ∨ q.2.2 = .mul) ∧
      (r.input.before.locals.1.find? (fun v => v.1 == q.1)).map Prod.snd =
        some (.val (Solidity.Lowering.V07.integerPrim q.2.1) q.2.1.bits [])) ∧
    r.input.raw = updates.map (fun q =>
      RawStmt.assign (.name q.1) (.binop q.2.2 (.name q.1) (.name q.1)))

/-- Actual raw first bindings and structural shapes derive the complete
producer receipt; no resolved-name or successful-inference premise is added. -/
theorem WidthArithmeticLocalsInput.produced {r}
    (h : WidthArithmeticLocalsInput r) : ∃ s, produceWidths r = some s := by
  obtain ⟨policy, transient, funs, enums, ctor, widths, inits,
    ⟨state, vars⟩, shapes, updates, bound, raw⟩ := h
  obtain ⟨C, hC⟩ := primitive_context_decoded transient funs enums ctor widths inits state vars
  obtain ⟨L, hL⟩ := width_locals_decoded shapes
  have actual : ∀ q ∈ updates,
      (q.2.2 = .add ∨ q.2.2 = .sub ∨ q.2.2 = .mul) ∧
      ∃ i, (C.at L).resolve q.1 = some (.loc i) ∧
        (C.at L).tys[i]? = some (.int q.2.1) := by
    intro q hq
    obtain ⟨allowed, first⟩ := bound q hq
    have localDecoded : Total.Decode.localTyW
        (.val (Solidity.Lowering.V07.integerPrim q.2.1) q.2.1.bits []) =
        some (.int q.2.1) := width_integer_decoded q.2.1
    obtain ⟨i, hi, ht⟩ := width_local_index localDecoded hL first
    refine ⟨allowed, i, ?_, ?_⟩
    · simp only [Source.Ctx.resolve, Source.Env.resolve, Source.Ctx.at, hi]
    · simpa only [Source.Ctx.tys, Source.Ctx.at] using ht
  obtain ⟨b, hb, inferred⟩ := width_arithmetic_locals_items C L updates actual
  obtain ⟨d, hd⟩ := inferred (b.nodes.length + 1) (by omega)
  exact ⟨_, produceWidths_eq_some_iff.mpr
    ⟨policy, C, L, b, _, d, hC, hL, by simpa only [raw] using hb, hd, rfl⟩⟩

/-- Derived multi-local success retains the original actual production and
same-input body boundary, including placement, alignment and storage typing. -/
theorem WidthArithmeticLocalsInput.produced_body {b : Body} {u : Emitted}
    (loop : b.site = .loop) (h : WidthArithmeticLocalsInput (request b u))
    (production : @ProductionV2 productionNames b u) (accepted : Accepted u) :
    ∃ (s : Total.SourceProgram) (b' : Body), b'.SameInput b ∧
      @ProductionV2 productionNames b' u ∧ Accepted u ∧
      ∃ m : ContextMap b'.ctx u.Γ, b'.site = .loop ∧
        u.Γ = (request b' u).context.ctx ∧
        u.output.names = (request b' u).context.names ∧
        Aligned m ∧ StorageTyped b'.E u.C ∧
        produceWidths (request b' u) = some s ∧ Reads b' s := by
  obtain ⟨s, produced⟩ := h.produced
  exact ⟨s, width_produced_body b u loop production accepted s produced⟩

end Solidity.Correctness.Lowering.Sim.CheckedOverflowV4
