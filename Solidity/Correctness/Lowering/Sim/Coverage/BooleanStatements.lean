import Solidity.Goals.ElabTotal
import Solidity.Correctness.Lowering.Sim.Expr.Operand
import Solidity.Correctness.Lowering.Sim.Coverage.BooleanStmtInference
import Solidity.Correctness.Lowering.Sim.Coverage.ProductionV2
import Solidity.Correctness.Lowering.Sim.Coverage.Alignment

/-! Coverage for singleton Boolean statements, using the existing Source
inference and decoder. The while-only and block entry points delegate here;
their narrower predicates remain available for existing callers. -/
namespace Solidity.Correctness.Lowering.Sim.Coverage

open Solidity.Goals.Shrink.Lowering

namespace BooleanStatements

/-- Any singleton statement of the existing Boolean grammar at the approved
plain caller boundary. Counter, memo and loop specifications are unrestricted. -/
def Input (b : Body) (u : Emitted) : Prop :=
  b.site = .loop ∧ u.C = { vars := [] } ∧ b.input.returnSlots = none ∧
  b.input.scope = { funs := [] } ∧
  ∃ (names : List String) (stmt : RawStmt),
    b.input.before.locals.1 = names.map (fun x => (x, .val .bool)) ∧
    b.input.raw = [stmt] ∧ BooleanDomain.Stmt names false stmt

/-- Singleton Boolean inputs in any checked caller scope with no overflow hook.
All other scope fields, the counter and memo are unrestricted. -/
def CheckedInput (b : Body) (u : Emitted) : Prop :=
  b.site = .loop ∧ u.C = { vars := [] } ∧ b.input.returnSlots = none ∧
  b.input.scope.unchecked = false ∧ b.input.scope.overflow = none ∧
  ∃ (names : List String) (stmt : RawStmt),
    b.input.before.locals.1 = names.map (fun x => (x, .val .bool)) ∧
    b.input.raw = [stmt] ∧ BooleanDomain.Stmt names false stmt

/-- Primitive state declarations with all other contract data at their defaults.
The contract's own well-formedness and unique-name proofs are retained. -/
def PrimitiveStateContract (C : Contract) : Prop :=
  (∃ ps : List (Name × PrimTy), C.vars = ps.map (fun (x, p) => (x, .prim p))) ∧
  C = { vars := C.vars, vars_ok := C.vars_ok, vars_nodup := C.vars_nodup }

/-- The checked singleton Boolean grammar in a primitive-state contract. -/
def PrimitiveStateInput (b : Body) (u : Emitted) : Prop :=
  b.site = .loop ∧ PrimitiveStateContract u.C ∧ b.input.returnSlots = none ∧
  b.input.scope.unchecked = false ∧ b.input.scope.overflow = none ∧
  ∃ (names : List String) (stmt : RawStmt),
    b.input.before.locals.1 = names.map (fun x => (x, .val .bool)) ∧
    b.input.raw = [stmt] ∧ BooleanDomain.Stmt names false stmt

/-- Full-width primitive locals; the grammar selects only names whose first
raw binding is Boolean. This predicate contains no inference or decoder premise. -/
def PrimitiveLocalsInput (b : Body) (u : Emitted) : Prop :=
  b.site = .loop ∧ PrimitiveStateContract u.C ∧ b.input.returnSlots = none ∧
  b.input.scope.unchecked = false ∧ b.input.scope.overflow = none ∧
  ∃ (ps : List (String × PrimTy)) (names : List String) (stmt : RawStmt),
    b.input.before.locals.1 = ps.map (fun (x, p) => (x, .val p 256 [])) ∧
    b.input.raw = [stmt] ∧ BooleanDomain.Stmt names false stmt ∧
    ∀ x ∈ names, (ps.find? (fun q => q.1 == x)).map Prod.snd = some .bool

/-- The prior Boolean-only caller context is included without producer hypotheses. -/
theorem PrimitiveStateInput.primitiveLocals {b u} (h : PrimitiveStateInput b u) :
    PrimitiveLocalsInput b u := by
  obtain ⟨site, contract, slots, checked, overflow, names, stmt, locals, raw, hs⟩ := h
  refine ⟨site, contract, slots, checked, overflow,
    names.map (fun x => (x, PrimTy.bool)), names, stmt, ?_, raw, hs, ?_⟩
  · simpa only [List.map_map, Function.comp_def] using locals
  · exact fun _ hx => BooleanDomain.boolean_first_binding hx

/-- The empty contract is the empty primitive declaration list. -/
theorem CheckedInput.primitiveState {b u} (h : CheckedInput b u) :
    PrimitiveStateInput b u := by
  obtain ⟨site, contract, rest⟩ := h
  refine ⟨site, ?_, rest⟩
  rw [contract]
  exact ⟨⟨[], rfl⟩, rfl⟩

private theorem primitive_state_decoded (ps : List (Name × PrimTy)) :
    ∃ parts, Total.Decode.stateVars (ps.map (fun (x, p) => (x, .prim p))) = some parts := by
  induction ps with
  | nil => exact ⟨_, rfl⟩
  | cons xp ps ih =>
    obtain ⟨parts, hparts⟩ := ih
    rcases xp with ⟨x, p⟩
    cases p <;> simp only [List.map_cons, Total.Decode.stateVars,
      Total.Decode.stateTy, hparts] <;> exact ⟨_, rfl⟩

private theorem PrimitiveStateContract.context {b u} (h : PrimitiveStateContract u.C) :
    ∃ C, Total.Decode.context (request b u) = some C := by
  obtain ⟨⟨ps, vars⟩, defaults⟩ := h
  obtain ⟨parts, hparts⟩ := primitive_state_decoded ps
  simp only [Total.Decode.context, request, Total.Decode.unit]
  rw [defaults]
  simp only [List.isEmpty_nil, Bool.true_and, Option.isNone_none, ite_true]
  rw [vars, hparts]
  exact ⟨_, rfl⟩

/-- The established default-scope domain is included without producer premises. -/
theorem Input.checked {b u} (h : Input b u) : CheckedInput b u := by
  obtain ⟨site, contract, slots, scope, rest⟩ := h
  exact ⟨site, contract, slots, by rw [scope], by rw [scope], rest⟩

/-- Inclusion of the while-only caller boundary, without production hypotheses. -/
theorem of_while {b u} (h : BooleanDomain.Input b u) : Input b u := by
  obtain ⟨site, contract, slots, scope, names, c, ss, locals, raw, hc, hs⟩ := h
  exact ⟨site, contract, slots, scope, names, _, locals, raw, .whileLoop hc hs⟩

private theorem locals_decoded (ps : List (String × PrimTy)) :
    Total.Decode.locals (ps.map (fun (x, p) => (x, .val p 256 []))) =
      some (ps.map (fun (x, p) => (x, Source.Agreement.sourceTy p))) := by
  induction ps with
  | nil => rfl
  | cons xp ps ih =>
    rcases xp with ⟨x, p⟩
    simp only [List.map_cons, Total.Decode.locals, Total.Decode.localTy, ih]
    rfl

/-- Completeness uses the actual Source inference and the existing decoder;
domain membership contains neither decoder success nor an association. -/
theorem PrimitiveLocalsInput.decoded_stmt {b u} (h : PrimitiveLocalsInput b u) :
    ∃ (C : Source.Ctx) (L : List (String × Source.STy)) (s : Source.Syn (.stmt .body))
      (d : Source.StmtD C L s L),
      Total.Decode.decode (request b u) = some (Total.SourceProgram.ofStmt d.toR) := by
  obtain ⟨site, contract, slots, checked, overflow, ps, names, stmt, locals, raw, hs, first⟩ := h
  obtain ⟨C, hC⟩ := contract.context (b := b)
  let L := ps.map (fun (x, p) => (x, Source.Agreement.sourceTy p))
  obtain ⟨s, spelled, inferred⟩ :=
    hs.inferred_at (C := C) (L := L) (BooleanDomain.primitive_bound_names rfl first)
  obtain ⟨d, hd⟩ := inferred.singleton
  have hp : Total.Decode.plain (request b u) = true := by
    simp only [Total.Decode.plain, request, site, siteCallee, slots, checked, overflow]
    rfl
  have hl : Total.Decode.locals (request b u).input.before.locals.1 = some L := by
    change Total.Decode.locals b.input.before.locals.1 = some L
    rw [locals]
    exact locals_decoded ps
  have ht : Total.Decode.items .body (request b u).input.raw =
      some (.cons (.stmtItem s) .nil) := by
    change Total.Decode.items .body b.input.raw = _
    rw [raw]
    exact Total.Spells.Items.decode (.stmt spelled .nil)
  refine ⟨C, L, s, d, ?_⟩
  unfold Total.Decode.decode
  rw [hp, hC, hl, ht]
  simp only [ite_true]
  dsimp only [Bind.bind, Option.bind]
  rw [hd]
  rfl

/-- A Boolean statement resolves with exactly the same production input. -/
theorem PrimitiveLocalsInput.associated {b u} (h : PrimitiveLocalsInput b u)
    (placed : ThreadedV2 b u) :
    ∃ b' : Body, b'.SameInput b ∧ ∃ m, diagram.Assoc b' u m := by
  obtain ⟨C, L, s, d, decoded⟩ := h.decoded_stmt
  let b' : Body :=
    { E := C.env, returns := C.rets, modifier := C.inModifier, control := .body,
      ctx := Source.tysOf L,
      input :=
        { raw := b.input.raw, resolved := d.toR, returnSlots := b.input.returnSlots,
          scope := b.input.scope, before := b.input.before },
      site := b.site }
  have spelled := Total.decode_spells decoded
  obtain ⟨m, aligned⟩ := spells_aligned spelled
  have transport : ∀ (Γ : Ctx), Γ = (request b u).context.ctx →
      ∃ m : Solidity.Lowering.V07.ContextMap b'.ctx Γ, Aligned m := by
    intro Γ same
    subst Γ
    exact ⟨m, aligned⟩
  obtain ⟨m', aligned'⟩ := transport u.Γ placed.2.1
  refine ⟨b', ⟨rfl, rfl, rfl, rfl, rfl⟩, m', placed.2.1, placed.2.2,
    aligned', Total.SourceProgram.ofStmt d.toR, spelled, ?_⟩
  simp only [Reads, b', h.1]

/-- Compatibility decoding for the Boolean-only primitive-state boundary. -/
theorem PrimitiveStateInput.decoded_stmt {b u} (h : PrimitiveStateInput b u) :
    ∃ (C : Source.Ctx) (L : List (String × Source.STy)) (s : Source.Syn (.stmt .body))
      (d : Source.StmtD C L s L),
      Total.Decode.decode (request b u) = some (Total.SourceProgram.ofStmt d.toR) :=
  h.primitiveLocals.decoded_stmt

/-- Compatibility association for the Boolean-only primitive-state boundary. -/
theorem PrimitiveStateInput.associated {b u} (h : PrimitiveStateInput b u)
    (placed : ThreadedV2 b u) :
    ∃ b' : Body, b'.SameInput b ∧ ∃ m, diagram.Assoc b' u m :=
  h.primitiveLocals.associated placed

/-- Compatibility decoding for the established empty-contract domain. -/
theorem CheckedInput.decoded_stmt {b u} (h : CheckedInput b u) :
    ∃ (C : Source.Ctx) (L : List (String × Source.STy)) (s : Source.Syn (.stmt .body))
      (d : Source.StmtD C L s L),
      Total.Decode.decode (request b u) = some (Total.SourceProgram.ofStmt d.toR) :=
  h.primitiveState.decoded_stmt

/-- Compatibility association for the established empty-contract domain. -/
theorem CheckedInput.associated {b u} (h : CheckedInput b u) (placed : ThreadedV2 b u) :
    ∃ b' : Body, b'.SameInput b ∧ ∃ m, diagram.Assoc b' u m :=
  h.primitiveState.associated placed

/-- Compatibility decoding at the default caller scope. -/
theorem Input.decoded_stmt {b u} (h : Input b u) :
    ∃ (C : Source.Ctx) (L : List (String × Source.STy)) (s : Source.Syn (.stmt .body))
      (d : Source.StmtD C L s L),
      Total.Decode.decode (request b u) = some (Total.SourceProgram.ofStmt d.toR) :=
  h.checked.decoded_stmt

/-- Compatibility association at the default caller scope. -/
theorem Input.associated {b u} (h : Input b u) (placed : ThreadedV2 b u) :
    ∃ b' : Body, b'.SameInput b ∧ ∃ m, diagram.Assoc b' u m :=
  h.checked.associated placed

end BooleanStatements

/-- Additive singleton-statement coverage under unchanged production and acceptance. -/
def BooleanStatementsTotal (D : Diagram) : Prop :=
  ∀ (b : Body) (u : Emitted), BooleanStatements.Input b u →
    @ProductionV2 productionNames b u → Accepted u →
    ∃ b' : Body, b'.SameInput b ∧ ∃ m, D.Assoc b' u m

/-- Coverage in checked scopes, with the existing production and acceptance contracts. -/
def CheckedBooleanStatementsTotal (D : Diagram) : Prop :=
  ∀ (b : Body) (u : Emitted), BooleanStatements.CheckedInput b u →
    @ProductionV2 productionNames b u → Accepted u →
    ∃ b' : Body, b'.SameInput b ∧ ∃ m, D.Assoc b' u m

/-- Coverage with primitive state declarations and unchanged production/acceptance. -/
def PrimitiveStateBooleanStatementsTotal (D : Diagram) : Prop :=
  ∀ (b : Body) (u : Emitted), BooleanStatements.PrimitiveStateInput b u →
    @ProductionV2 productionNames b u → Accepted u →
    ∃ b' : Body, b'.SameInput b ∧ ∃ m, D.Assoc b' u m

/-- Boolean control coverage among full-width primitive caller locals. -/
def PrimitiveLocalsBooleanStatementsTotal (D : Diagram) : Prop :=
  ∀ (b : Body) (u : Emitted), BooleanStatements.PrimitiveLocalsInput b u →
    @ProductionV2 productionNames b u → Accepted u →
    ∃ b' : Body, b'.SameInput b ∧ ∃ m, D.Assoc b' u m

theorem diagram_total_primitive_locals_boolean_statements :
    PrimitiveLocalsBooleanStatementsTotal diagram := by
  intro b u input production _accepted
  exact input.associated production.2.2

/-- Primitive state declarations coexist with the resolved Boolean caller statement. -/
theorem diagram_total_primitive_state_boolean_statements :
    PrimitiveStateBooleanStatementsTotal diagram := by
  intro b u input production accepted
  exact diagram_total_primitive_locals_boolean_statements b u input.primitiveLocals production accepted

/-- Every accepted singleton Boolean production in a checked scope is associated.
Unchecked scopes, overflow hooks and non-loop sites are outside this boundary. -/
theorem diagram_total_checked_boolean_statements : CheckedBooleanStatementsTotal diagram := by
  intro b u input production accepted
  exact diagram_total_primitive_state_boolean_statements b u input.primitiveState production accepted

/-- Every accepted production in the singleton Boolean-statement domain has a resolved association.
This restricted theorem does not prove unrestricted all-site Diagram.Total. -/
theorem diagram_total_boolean_statements : BooleanStatementsTotal diagram := by
  intro b u input production accepted
  exact diagram_total_checked_boolean_statements b u input.checked production accepted

/-! Shared actual elaboration receipts used by the coverage nonvacuity checks. -/
namespace BooleanReceipt

theorem synth_bool [FreshNames] (C : Contract) (Γ : NCtx) (b : Bool) :
    synth C Γ (.bool b) = .ok (.val .bool (.simple (.bool b))) := by
  rw [synth]
  rfl

theorem nctx_run [FreshNames] (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (nctx : ElabM NCtx) sc st memo = .ok ((ECtx.toNCtx st.1, st), memo) := rfl

theorem hoist_assign_bool [FreshNames] (C : Contract)
    (H : RawExpr → ElabM (SProg C × RawExpr)) (x : String) (b : Bool)
    (hx : H (.name x) = pure ([], .name x))
    (hb : H (.bool b) = pure ([], .bool b)) :
    hoistAssignWith C H (.name x) (.bool b) = pure ([], .assign (.name x) (.bool b)) := by
  change (show ElabM (SProg C × RawStmt) from do
    let (P, l, r) ← (do
      let (P, r) ← hoistTopWith C H (.bool b)
      let (P, r) ← do
        let Γ ← nctx
        let rec shape : RawExpr → RawExpr
          | .index e _ => .index (shape e) (.num 0)
          | .field e f => .field (shape e) f
          | e => e
        match synth C Γ (shape (.name x)), synth C Γ r with
        | .ok (.mpath (.ref _) (.loc _)), .ok (.path (.ref R) sp) =>
          match hm : (Ty.ref R).mapFree with
          | true =>
            let v ← captureRef C "mv" (.mem R) r
            pure (P ++ [SStmt.of Γ (.declMem R v (some (.copy sp hm)) rfl hm)], RawExpr.name (toString v))
          | false => throw "a copy into memory of a type that holds a mapping"
        | _, _ => pure (P, r)
      let (Pc, r) ← if (RawExpr.name x).hasIncDec then captureExpr C r else pure ([], r)
      let (Q, l) ← H (.name x)
      pure (P ++ Pc ++ Q, l, r))
    pure (P, RawStmt.assign l r)) = _
  have htop : hoistTopWith C H (.bool b) = H (.bool b) := rfl
  rw [htop, hb]
  have hi : (RawExpr.name x).hasIncDec = false := by
    unfold RawExpr.hasIncDec
    rw [RawExpr.any]
    rfl
  simp only [pure_bind, synth_bool, hx, hi, Bool.false_eq_true, if_false,
    List.nil_append, List.append_nil]
  funext sc st memo
  conv => lhs; whnf
  dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind]
  rw [nctx_run]
  dsimp only [Pure.pure, ReaderT.pure, StateT.pure, Except.pure]
  generalize hs : synth C (ECtx.toNCtx st.1) _ = q
  cases q with
  | error e => rfl
  | ok t =>
    cases t with
    | mpath T p => cases T <;> cases p <;> rfl
    | _ => rfl

theorem kernel_hoist_assign_bool [FreshNames] (hk : Solidity.Goals.elabKernelTotal)
    (C : Contract) (x : String) (b : Bool) :
    hoistAssign C (.name x) (.bool b) = pure ([], .assign (.name x) (.bool b)) := by
  have hh : hoist C = hoistWith C (elabRec C ()) := (hk.1 C).1.2.2.2.2.2
  change hoistAssignWith C (hoist C) (.name x) (.bool b) = _
  apply hoist_assign_bool
  · rw [hh]
    exact Solidity.Correctness.Lowering.Sim.hoist_name C (elabRec C ()) x
  · rw [hh]
    exact Solidity.Correctness.Lowering.Sim.hoist_bool C (elabRec C ()) b

theorem check_bool [FreshNames] (C : Contract) (Γ : NCtx) (b : Bool) :
    check C Γ .bool (.bool b) = .ok (.simple (.bool b)) := by
  rw [check, checkVia, synth_bool]
  all_goals first | rfl | (intros; contradiction)

/-- Two caller contexts used by the strict-extension receipts. -/
def assignmentLocals : Bool → ECtx
  | false => [("i", .val .bool)]
  | true => [("n", .val .uint), ("i", .val .bool)]

def assignmentIndex (mixed : Bool) :
    Idx (@ECtx.toNCtx productionNames (assignmentLocals mixed)).ctx (.val .bool) :=
  match mixed with
  | false => .here
  | true => .there .here

def assignmentProgram (C : Contract) (mixed : Bool) : SProg C :=
  [.of (@ECtx.toNCtx productionNames (assignmentLocals mixed))
    (.assignLocal (assignmentIndex mixed) (.simple (.bool true)))]

private theorem synth_assignment_local (C : Contract) (mixed : Bool) :
    @synth C productionNames (@ECtx.toNCtx productionNames (assignmentLocals mixed)) (.name "i") =
      .ok (.val .bool (.simple (.local (assignmentIndex mixed)))) := by
  cases mixed <;> rw [synth] <;> rfl

private theorem narrow_assignment (C : Contract) (mixed : Bool)
    (sc : ElabScope) (k : Nat) (memo : CallMemo) :
    @narrowPost C productionNames (.name "i") (.bool true) sc (assignmentLocals mixed, k) memo =
      .ok (([], (assignmentLocals mixed, k)), memo) := by cases mixed <;> rfl

/-- Shared assignment receipt for the default top-level and child scopes. -/
theorem boolean_assignment_write_with (hk : Solidity.Goals.elabKernelTotal)
    (C : Contract) (mixed top : Bool) (k : Nat) :
    @elabStmtP C productionNames (.assign (.name "i") (.bool true))
      { funs := [], top := top } (assignmentLocals mixed, k) {} =
      .ok ((assignmentProgram C mixed, (assignmentLocals mixed, k)), {}) := by
  cases mixed
  all_goals
    letI : FreshNames := productionNames
    have hp : elabStmtP C = elabStmtPWith C (elabRec C ()) :=
      (hk.1 C).1.2.2.1
    have ha : (elabRec C ()).hoistAssign (.name "i") (.bool true) =
        pure ([], .assign (.name "i") (.bool true)) :=
      kernel_hoist_assign_bool hk C "i" true
    rw [hp]
    conv => lhs; whnf
    simp only [RawStmt.mapExprsM, fnPure_other]
    conv => lhs; whnf
    simp only [bytesStmt, RawStmt.mapExprsM, bytesPure_other]
    conv => lhs; whnf
    simp only [RawStmt.exprs, List.map_cons, List.map_nil, List.forIn_cons, List.forIn_nil,
      Bool.false_eq_true, if_false, narrowWholeUse?_other, narrowWholeUse?_name]
    conv => lhs; whnf
    simp only [narrowPure_other]
    conv => lhs; whnf
    rw [(hk.1 C).1.2.2.2.2.1]
    unfold hoistStmtWith
    dsimp only
    rw [ha]
    dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind, Pure.pure,
      ReaderT.pure, StateT.pure, Except.pure]
    rw [nctx_run]
    conv => lhs; whnf
    dsimp only
    rw [(hk.1 C).1.2.2.2.1]
    unfold elabStmt1With
    dsimp only
    conv => lhs; whnf
    dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind]
    first | rw [narrow_assignment C false] | rw [narrow_assignment C true]
    dsimp only
    unfold synthM
    dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind]
    rw [nctx_run]
    dsimp only
    first | rw [synth_assignment_local C false] | rw [synth_assignment_local C true]
    dsimp only [ElabM.lift, StateT.lift, Bind.bind, ReaderT.bind, StateT.bind,
      Pure.pure, ReaderT.pure, StateT.pure, Except.bind, Except.pure]
    simp only [checkIn, check_bool]
    rfl

/-- Compatibility receipt for the original single Boolean local. -/
theorem boolean_assignment_write (hk : Solidity.Goals.elabKernelTotal)
    (C : Contract) (top : Bool) (k : Nat) :
    (((@elabStmtP C productionNames (.assign (.name "i") (.bool true))).run
      { funs := [], top := top }).run ([("i", .val .bool)], k)).run {} =
      .ok ((([.of (@ECtx.toNCtx productionNames [("i", .val .bool)])
        (.assignLocal .here (.simple (.bool true)))] : SProg C), ([("i", .val .bool)], k)), {}) :=
  boolean_assignment_write_with hk C false top k

end BooleanReceipt

end Solidity.Correctness.Lowering.Sim.Coverage

#print axioms Solidity.Correctness.Lowering.Sim.Coverage.diagram_total_boolean_statements

#print axioms Solidity.Correctness.Lowering.Sim.Coverage.diagram_total_checked_boolean_statements

#print axioms Solidity.Correctness.Lowering.Sim.Coverage.diagram_total_primitive_state_boolean_statements

#print axioms Solidity.Correctness.Lowering.Sim.Coverage.diagram_total_primitive_locals_boolean_statements
