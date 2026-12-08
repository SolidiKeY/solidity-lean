import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.PowerCaptureTransport
import Solidity.Correctness.Lowering.Sim.Coverage.LoweringReceipt
import Solidity.Correctness.Elab.Total
import Solidity.Syntax.Elab.UncheckedNegationProducerV2

/-! Typed local-power spelling for `Solidity.Goals.loweringBySimulationV3`.
The producer correspondence is a separate obligation: in particular, signed
casts can introduce target captures before the final assignment. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerPower
open Solidity.Lowering.G16.Arithmetic
open Solidity.Lowering.V07

/-- `unchecked { destination = base ** exponent; }`. Names may alias. -/
def sourceSyntax (destination base exponent : String) : Source.Syn (.list (.item .body)) :=
  .cons (.uncheckedItem (.block (.cons (.stmtItem (.simpleStmt
    (.exprStmt (.assign .assign (.ident destination)
      (.exp (.ident base) (.ident exponent)))))) .nil))) .nil

/-- The corresponding producer input uses the ordinary power token inside
an explicit unchecked region. -/
def raw (destination base exponent : String) : List RawStmt :=
  [.unchecked [.assign (.name destination) (.binop .pow (.name base) (.name exponent))]]

/-- Actual loop lowering preserves this fragment and both state layers,
including arbitrary counters and memo contents. -/
theorem lowered [FreshNames] (destination base exponent : String)
    (scope : ElabScope) (before : Checker.Snapshot) :
    (((Solidity.Goals.Shrink.Lowering.lowerAt none (raw destination base exponent)).run
      scope).run before.locals).run before.memo =
        .ok ((raw destination base exponent, before.locals), before.memo) := by
  exact Coverage.lowerAt_of_lowersTo ⟨5, rfl⟩

/-- Local lookup and type evidence for the three source operands. No distinctness
condition is imposed, so every type-compatible alias is retained. -/
structure Locals (C : Source.Ctx) (L : List (String × Source.STy))
    (t : Source.IntTy) (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (destination base exponent : String) where
  destIndex : Nat
  baseIndex : Nat
  exponentIndex : Nat
  destResolve : (C.at L).resolve destination = some (.loc destIndex)
  baseResolve : (C.at L).resolve base = some (.loc baseIndex)
  exponentResolve : (C.at L).resolve exponent = some (.loc exponentIndex)
  destType : (C.at L).tys[destIndex]? = some (.int t)
  baseType : (C.at L).tys[baseIndex]? = some (.int t)
  exponentType : (C.at L).tys[exponentIndex]? =
    some (.int (UnsignedNarrowing.ty bits valid))

variable {C : Source.Ctx} {L : List (String × Source.STy)}
  {t : Source.IntTy} {bits : Nat} {valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256}
  {destination base exponent : String}

/-- The actual typing constructors retain the base conversion and assignment
conversion for all supported widths and signs. -/
def Locals.derivation (h : Locals C L t bits valid destination base exponent) :
    Source.ItemsD C L (sourceSyntax destination base exponent) L := by
  have a : Source.Typed (C.at L) (.ident base) (.int t) :=
    .loc h.baseResolve h.baseType
  have b : Source.Typed (C.at L) (.ident exponent)
      (.int (UnsignedNarrowing.ty bits valid)) := .loc h.exponentResolve h.exponentType
  exact .unchecked (.stmt (.expr (.assign (.loc h.destResolve h.destType)
    (.exp rfl a b rfl rfl rfl)
      (by
        change t.implicit t = true
        simp only [Source.IntTy.implicit, beq_self_eq_true, Nat.le_refl,
          decide_true, Bool.true_and, Bool.true_or]) rfl)
      (by simp only [Source.Syn.isUnderscore, Bool.and_false])) .nil) .nil

/-- Resolution computes the same indices from the typing receipt, retaining
both conversions. This is a syntactic equality, with no execution premise. -/
theorem Locals.resolved (h : Locals C L t bits valid destination base exponent) :
    Source.RStmt.block (Locals.derivation h).toR =
      convertedPowerBlock t bits valid
        (Source.Idx.ofGet? _ h.destIndex h.destType)
        (Source.Idx.ofGet? _ h.baseIndex h.baseType)
        (Source.Idx.ofGet? _ h.exponentIndex h.exponentType) (.inr rfl) := rfl

/-- Actual unchecked respelling selects wrapping power for arbitrary local
names, including every compatible alias. -/
theorem uncheck_assignment (destination base exponent : String) :
    uncheckStmts [.assign (.name destination) (.binop .pow (.name base) (.name exponent))] =
      .ok [.assign (.name destination) (.binop .powW (.name base) (.name exponent))] := by
  have fuel (e : RawExpr) : RawExpr.mapMSlack + e.fuel =
      (4294967294 + e.fuel) + 2 := by
    simp only [RawExpr.mapMSlack]
    omega
  simp only [uncheckStmts, RawStmt.mapExprsM, RawExpr.uncheck, RawExpr.mapM, fuel]
  rfl

/-- The resolved, typed Source block agrees with the published intrinsic
capture program. This does not assert that public elaboration emits that
program: deriving its operand slots, names, counter and memo remains separate. -/
theorem Locals.capture_simulates (h : Locals C L t bits valid destination base exponent)
    {K : Contract} {Γ : Ctx} (G : Source.Glob C.env) (F : Source.Fr)
    (nps : Nat) (ph : Option (Source.Ph C.env))
    (src : Source.EMState C.env (Source.tysOf L)) (tgt : State K Γ)
    (m : ContextMap (Source.tysOf L) Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt)
    (frame : Solidity.Goals.Shrink.Lowering.FrameRel G F tgt)
    (out input : Idx Γ (.val (integerPrim t))) (exponentSlot : Idx Γ (.val .uint))
    (destMap : m.slot (Source.Idx.ofGet? _ h.destIndex h.destType) =
      ⟨.val (integerPrim t), out⟩)
    (baseMap : m.slot (Source.Idx.ofGet? _ h.baseIndex h.baseType) =
      ⟨.val (integerPrim t), input⟩)
    (exponentMap : m.slot (Source.Idx.ofGet? _ h.exponentIndex h.exponentType) =
      ⟨.val .uint, exponentSlot⟩)
    (x y : Int) (hx : t.lo ≤ x ∧ x ≤ t.hi)
    (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
    (readA : src.1.get (Source.Idx.ofGet? _ h.baseIndex h.baseType) = .int x hx)
    (readB : src.1.get (Source.Idx.ofGet? _ h.exponentIndex h.exponentType) = .int y hy)
    (baseName resultName : Var) :
    let run := fun n => (Source.execS G F n nps ph
      (Source.RStmt.block (Locals.derivation h).toR) src.1).run (.nil, src.2)
    let program := PowerCaptureTransport.captureProgram t baseName resultName out input exponentSlot
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m (PowerCaptureTransport.captureEmb t Γ)
        (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge → ∃ j,
      diagramV3.Final m (PowerCaptureTransport.captureEmb t Γ) (run j) (program.runF n tgt)) ∧
    (∀ n, ∃ post, program.runF n tgt = .ok post ∧
      Solidity.Goals.Shrink.Lowering.FrameRel G F post.st) := by
  rw [Locals.resolved]
  have result := PowerCaptureTransport.simulates (R := C.rets) (M := C.inModifier)
    G F nps ph src tgt m related glob frame t bits valid
    (Source.Idx.ofGet? _ h.destIndex h.destType)
    (Source.Idx.ofGet? _ h.baseIndex h.baseType)
    (Source.Idx.ofGet? _ h.exponentIndex h.exponentType)
    out input exponentSlot destMap baseMap exponentMap (.inr rfl)
    x y hx hy readA readB baseName resultName
  refine ⟨result.1, result.2.1, result.2.2, ?_⟩
  have ha := (integerFamily m src.1 tgt.env related t
    (fun _ : Unit => Source.Idx.ofGet? _ h.baseIndex h.baseType)
    (fun _ => input) (fun _ => baseMap)).read () x hx readA
  have hb := (integerFamily m src.1 tgt.env related (UnsignedNarrowing.ty bits valid)
    (fun _ : Unit => Source.Idx.ofGet? _ h.exponentIndex h.exponentType)
    (fun _ => exponentSlot) (fun _ => exponentMap)).read () y hy readB
  intro n
  obtain ⟨sign, width, widthValid⟩ := t
  cases sign with
  | true =>
    have ran := PowerCaptureTransport.signedPrefix_power_run G F src.2 tgt width widthValid
      bits valid baseName resultName out input exponentSlot x y hx hy ha hb
    exact ⟨_, ran, frame⟩
  | false =>
    have value := (TypedPower.transport G F 0 src tgt ⟨false, width, widthValid⟩ bits valid
      (Source.Idx.ofGet? _ h.baseIndex h.baseType)
      (Source.Idx.ofGet? _ h.exponentIndex h.exponentType)
      input exponentSlot x y hx hy readA readB ha hb).2.1
    let tv := integerValue ⟨false, width, widthValid⟩
      ((Source.IntTy.mk false width widthValid).wrap (x^y.toNat))
      ((Source.IntTy.mk false width widthValid).wrap_mem (x^y.toNat))
    have assigned : (Stmt.assignLocal out (TypedPower.value ⟨false, width, widthValid⟩
        (.simple (.local input)) (.simple (.local exponentSlot)))).run tgt =
        .ok (⟨tgt.setLocal out tv, List.prefix_refl _⟩ : Out K tgt.H Γ) := by
      change (do let v ← (TypedPower.value _ _ _).evalT tgt
                 pure (⟨tgt.setLocal out v, List.prefix_refl _⟩ : Out K tgt.H Γ)) = _
      rw [value]
      rfl
    refine ⟨⟨tgt.setLocal out tv, List.prefix_refl _⟩, ?_, frame⟩
    change (Prog.cons (.assignLocal out (TypedPower.value ⟨false, width, widthValid⟩
      (.simple (.local input)) (.simple (.local exponentSlot)))) .nil).run tgt = _
    rw [Prog.run_cons_ok assigned, Prog.run_nil]
    rfl

/-- Candidate scoped statements for the published capture program. This
constructs their named input contexts; it is not an elaboration receipt. -/
def captureParts {K : Contract} (names : NCtx) (t : Source.IntTy)
    (baseName resultName : Var) (out input : Idx names.ctx (.val (integerPrim t)))
    (exponentSlot : Idx names.ctx (.val .uint)) : SProg K :=
  match t with
  | ⟨false, width, valid⟩ =>
    [.of names (.assignLocal out (TypedPower.value ⟨false, width, valid⟩
      (.simple (.local input)) (.simple (.local exponentSlot))))]
  | ⟨true, width, _⟩ =>
    [.of names (.declLocal .uint baseName (some
      (.unop .toUint rfl rfl (.simple (.local input))))),
     .of ((baseName, .val .uint) :: names) (.declLocal .int resultName (some
      (PowerCaptureTransport.signedReadback width (.binop .powW rfl rfl
        (.simple (.local .here)) (.simple (.local (.there exponentSlot))))))),
     .of ((resultName, .val .int) :: (baseName, .val .uint) :: names)
       (.assignLocal (.there (.there out)) (.simple (.local .here)))]

/-- Actual chaining derives the order and final context of the candidate
parts, even with compatible aliases. Public selection of these parts is still
separate; no emitted-program or chaining equality is assumed here. -/
theorem capture_chain [FreshNames] {K : Contract} (names : NCtx) (t : Source.IntTy)
    (baseName resultName : Var) (out input : Idx names.ctx (.val (integerPrim t)))
    (exponentSlot : Idx names.ctx (.val .uint)) :
    SProg.chain names.names names.ctx
      (captureParts (K := K) names t baseName resultName out input exponentSlot) =
      .ok ⟨PowerCaptureTransport.captureCtx t names.ctx,
        PowerCaptureTransport.captureProgram t baseName resultName out input exponentSlot⟩ := by
  have named {Δ : Ctx} (ns : List Var) (p : PrimTy) (x : Var)
      (v : Option (Val K Δ p)) : (Stmt.declLocal p x v).outNames ns = x :: ns := rfl
  obtain ⟨sign, width, valid⟩ := t
  cases sign <;> simp only [captureParts, PowerCaptureTransport.captureProgram,
    SProg.chain, SStmt.place, SStmt.of, NCtx.ctx, NCtx.names, List.map_cons,
    named, and_self, dite_true, bind, Except.bind, pure, Except.pure]
  all_goals rfl

/-- Production obtains a local power's width and sign from its base lookup.
The exponent name is unrestricted, retaining all compatible aliases. -/
theorem local_power_type (K : Contract) (names : ECtx) (a b : String)
    (p : PrimTy) (width : Nat)
    (baseType : Semantics.lookupBy a names = some (.val p width)) :
    intTyOf K names (.binop .powW (.name a) (.name b)) = some (p, width) := by
  change (match Semantics.lookupBy a names with
    | some (.val p n _) => some (p, n)
    | some _ => some (.uint, 256)
    | none => match K.rootType a with
      | some (.prim p) => some (p, (Semantics.lookupBy a K.widths).getD 256)
      | _ => some (.uint, 256)) = _
  rw [baseType]

/-- The actual signed preprocessing inserts the base word cast and signed
result cast, without changing either operand name or imposing distinctness. -/
theorem narrow_signed_local_power (K : Contract) (names : ECtx) (a b : String)
    (width : Nat) (baseType : Semantics.lookupBy a names = some (.val .int width)) :
    narrowPure K true names (.binop .powW (.name a) (.name b)) =
      .ok (.call (tyName .int width)
        [.binop .powW (.call "uint" [.name a]) (.name b)]) := by
  have typed := local_power_type K names a b .int width baseType
  simp [narrowPure, narrowWrapNode, typed, RawExpr.litVal?,
    pure, Except.pure, bind, Except.bind]

/-- The actual unsigned preprocessing retains the operand order and selects
its modulus from the local base width, including the native-width case. -/
theorem narrow_unsigned_local_power (K : Contract) (names : ECtx) (a b : String)
    (width : Nat) (baseType : Semantics.lookupBy a names = some (.val .uint width)) :
    narrowPure K true names (.binop .powW (.name a) (.name b)) =
      .ok (if 256 ≤ width then .binop .powW (.name a) (.name b)
        else .binop .mod (.binop .powW (.name a) (.name b)) (.num (2 ^ width))) := by
  have typed := local_power_type K names a b .uint width baseType
  by_cases wide : 256 ≤ width <;>
    simp [narrowPure, narrowWrapNode, typed, wide,
      pure, Except.pure, bind, Except.bind]

open Solidity.Goals.Shrink.Lowering in
/-- Actual standalone lowering selects this raw power fragment and preserves
its full snapshot, including the counter and arbitrary memo contents. -/
theorem lowered_receipt [FreshNames] (b : Body) (u : Emitted)
    (destination base exponent : String) (site : b.site = .loop)
    (input : b.input.raw = raw destination base exponent) (receipt : Lowered b u) :
    u.output.raw = b.input.raw ∧ u.output.afterLower = b.input.before := by
  rw [Lowered, site] at receipt
  have run := receipt.2
  rw [input, lowered] at run
  obtain ⟨parts, memo⟩ := Prod.mk.inj (Except.ok.inj run)
  obtain ⟨output, locals⟩ := Prod.mk.inj parts
  refine ⟨output.symm.trans input.symm, ?_⟩
  change Checker.Snapshot.mk u.output.afterLower.locals u.output.afterLower.memo =
    Checker.Snapshot.mk b.input.before.locals b.input.before.memo
  rw [locals, memo]

open Solidity.Goals.Shrink.Lowering in
/-- The actual raw fragment spells the typed derivation's Source input for
any decoder table; ordinary power remains inside the explicit unchecked block. -/
theorem source_spelling (tables : Total.Decode.Tables) (destination base exponent : String) :
    Total.Spells.ItemsT tables .body (raw destination base exponent)
      (sourceSyntax destination base exponent) := by
  exact .unchecked (.stmt (.simple (.assign (.name destination)
    (.binop rfl (.name base) (.name exponent) rfl))) .nil) .nil


/-- Every typing derivation of the supported unchecked power syntax has the
same output locals and the same two conversion nodes; no resolved-program
identity is assumed. Names and compatible aliases remain unrestricted. -/
theorem Locals.resolved_of_derivation
    (h : Locals C L t bits valid destination base exponent)
    {L' : List (String × Source.STy)}
    (D : Source.ItemsD C L (sourceSyntax destination base exponent) L') :
    L' = L ∧ Source.RStmt.block D.toR =
      convertedPowerBlock t bits valid
        (Source.Idx.ofGet? _ h.destIndex h.destType)
        (Source.Idx.ofGet? _ h.baseIndex h.baseType)
        (Source.Idx.ofGet? _ h.exponentIndex h.exponentType) (.inr rfl) := by
  obtain ⟨sameLocals, sameProgram⟩ := Source.ItemsD.unique D h.derivation
  subst L'
  exact ⟨rfl, (congrArg Source.RStmt.block (eq_of_heq sameProgram)).trans h.resolved⟩

/-- The actual typed Source action, for any derivation of the supported syntax,
retains all state and errors at the exact conversion fuel offset. Both Source
pipeline orders and every supported base/exponent width are included. -/
theorem Locals.resolved_run
    (h : Locals C L t bits valid destination base exponent)
    {L' : List (String × Source.STy)}
    (D : Source.ItemsD C L (sourceSyntax destination base exponent) L')
    (G : Source.Glob C.env) (F : Source.Fr) (n nps : Nat)
    (ph : Option (Source.Ph C.env))
    (ls : Source.Locals C.env.layout (Source.tysOf L)) :
    Source.execS G F (n + 10) nps ph (.block D.toR) ls =
      Source.execS G F (n + 9) nps ph
        (powerBlock (R := C.rets) (M := C.inModifier) t bits valid
          (Source.Idx.ofGet? _ h.destIndex h.destType)
          (Source.Idx.ofGet? _ h.baseIndex h.baseType)
          (Source.Idx.ofGet? _ h.exponentIndex h.exponentType) (.inr rfl)) ls := by
  rw [(h.resolved_of_derivation D).2]
  exact converted_power_block_identity G F n nps ph ls t bits valid _ _ _ _

/-- A request with the actual raw power input and decoded complete contexts
spells this typed Source program. No inference-completeness or producer-output
premise is needed, and the decoder table is arbitrary. -/
theorem Locals.spells_request
    (h : Locals C L t bits valid destination base exponent)
    (tables : Total.Decode.Tables) (r : Total.Request)
    (plain : Total.Decode.plain r = true)
    (context : tables.context r = some C)
    (locals : tables.locals r.input.before.locals.1 = some L)
    (input : r.input.raw = raw destination base exponent) :
    Total.SpellsT tables r
      ⟨C.env, C.rets, C.inModifier, .body, Source.tysOf L, Source.tysOf L,
        h.derivation.toR⟩ := by
  refine ⟨plain, C, L, sourceSyntax destination base exponent, L, h.derivation,
    context, locals, ?_, rfl⟩
  rw [input]
  exact source_spelling tables destination base exponent

/-- Any Source program spelled by the actual request is the conversion-bearing
program above. This identifies the Source side only, not public elaboration. -/
theorem Locals.request_source
    (h : Locals C L t bits valid destination base exponent)
    (tables : Total.Decode.Tables) (r : Total.Request)
    (plain : Total.Decode.plain r = true)
    (context : tables.context r = some C)
    (locals : tables.locals r.input.before.locals.1 = some L)
    (input : r.input.raw = raw destination base exponent)
    (s : Total.SourceProgram)
    (spelled : Total.SpellsT tables r s) :
    s = ⟨C.env, C.rets, C.inModifier, .body, Source.tysOf L, Source.tysOf L,
      h.derivation.toR⟩ := by
  exact spelled.unique (h.spells_request tables r plain context locals input)

/-- The actual public hoister preserves named wrapping power and the complete
elaboration state. Both operand schedules and arbitrary names, including
aliases and parsed-name collisions, are covered without a producer premise. -/
theorem hoist_wrapping_local_power [FreshNames] (K : Contract)
    (names : ECtx) (base exponent : String) (scope : ElabScope)
    (counter : Nat) (memo : CallMemo) :
    hoist K (.binop .powW (.name base) (.name exponent)) scope (names, counter) memo =
      .ok ((([], .binop .powW (.name base) (.name exponent)), (names, counter)), memo) := by
  have leaf (x : String) : hoist K (.name x) = pure ([], .name x) := rfl
  have read_run {α : Type} (f : ElabScope → ElabM α) :
      ((read : ElabM ElabScope) >>= f) scope (names, counter) memo =
        f scope scope (names, counter) memo := rfl
  have ctx_run {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) scope (names, counter) memo = f names scope (names, counter) memo := rfl
  have hn (x : String) : hasNarrow K names (.name x) = false := by
    simp [hasNarrow, RawExpr.any, checkedNarrow?]
  rw [ElabHoist.hoist_structural_eq K _ rfl]
  change (do
    let (P, e) ← hoistBinopWith K (hoist K) .powW (.name base) (.name exponent)
    let (Q, e) ← narrowCapture K e
    pure (P ++ Q, e)) scope (names, counter) memo = _
  cases order : K.evalOrder.binaryLeftToRight <;>
    simp only [hoistBinopWith, hoistPairWith, order, Bool.false_eq_true, ↓reduceIte,
      leaf, pure_bind]
  all_goals
    simp [powerDataNeeded, captureBefore, hn, read_run, ctx_run,
      RawExpr.hasIncDec, RawExpr.any]
    cases ht : intTyOf K names (.binop .powW (.name base) (.name exponent)) with
    | none => simp [narrowCapture, ctx_run, checkedNarrow?, ht]; rfl
    | some pn =>
      rcases pn with ⟨p, n⟩
      simp [narrowCapture, ctx_run, checkedNarrow?, ht]
      rfl

/-- Unsigned readback also introduces no captures. This is the actual public
hoister on the existing low-bit spelling, for every width and either schedule;
it does not assert selection by the enclosing statement producer. -/
theorem hoist_unsigned_local_power [FreshNames] (K : Contract)
    (names : ECtx) (base exponent : String) (width : Nat) (scope : ElabScope)
    (counter : Nat) (memo : CallMemo) :
    hoist K (lowBits width (.binop .powW (.name base) (.name exponent)))
        scope (names, counter) memo =
      .ok ((([], lowBits width (.binop .powW (.name base) (.name exponent))),
        (names, counter)), memo) := by
  have power : hoist K (.binop .powW (.name base) (.name exponent)) =
      pure ([], .binop .powW (.name base) (.name exponent)) := by
    funext sc st m
    rcases st with ⟨Γ, k⟩
    exact hoist_wrapping_local_power K Γ base exponent sc k m
  have numeral (n : Nat) : hoist K (.num n) = pure ([], .num n) := by
    rw [ElabHoist.hoist_structural_eq K _ rfl]
    have fold : (RawExpr.num n).foldConst = pure (.num n) := by
      simp [RawExpr.foldConst, RawExpr.constRat?, pure, Except.pure]
    unfold hoistWith
    rw [fold]
    rfl
  have read_run {α : Type} (f : ElabScope → ElabM α) :
      ((read : ElabM ElabScope) >>= f) scope (names, counter) memo =
        f scope scope (names, counter) memo := rfl
  have ctx_run {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) scope (names, counter) memo = f names scope (names, counter) memo := rfl
  have hn (Γ : ECtx) : hasNarrow K Γ (.binop .powW (.name base) (.name exponent)) = false := by
    cases ht : intTyOf K Γ (.binop .powW (.name base) (.name exponent)) with
    | none => simp [hasNarrow, RawExpr.any, checkedNarrow?, ht]
    | some pn => rcases pn with ⟨p, n⟩; simp [hasNarrow, RawExpr.any, checkedNarrow?, ht]
  have hnnum (Γ : ECtx) (n : Nat) : hasNarrow K Γ (.num n) = false := by
    simp [hasNarrow, RawExpr.any, checkedNarrow?]
  unfold lowBits
  split
  · exact hoist_wrapping_local_power K names base exponent scope counter memo
  · rw [ElabHoist.hoist_structural_eq K _ rfl]
    change (do
      let (P, e) ← hoistBinopWith K (hoist K) .mod
        (.binop .powW (.name base) (.name exponent)) (.num (2 ^ width))
      let (Q, e) ← narrowCapture K e
      pure (P ++ Q, e)) scope (names, counter) memo = _
    cases order : K.evalOrder.binaryLeftToRight <;>
      simp only [hoistBinopWith, hoistPairWith, order, Bool.false_eq_true, ↓reduceIte,
        power, numeral, pure_bind]
    all_goals
      simp [powerDataNeeded, captureBefore, hn, hnnum, read_run, ctx_run,
        RawExpr.hasIncDec, RawExpr.hasIdxLen, RawExpr.hasCast, RawExpr.any]
      cases ht : intTyOf K names
          (.binop .mod (.binop .powW (.name base) (.name exponent)) (.num (2 ^ width))) with
      | none => simp [narrowCapture, ctx_run, checkedNarrow?, ht]; rfl
      | some pn =>
        rcases pn with ⟨p, n⟩
        simp [narrowCapture, ctx_run, checkedNarrow?, ht]
        rfl

private def isMemoryLocation {K : Contract} {Γ : Ctx} : Except String (TExpr K Γ) → Bool
  | .ok (.mpath (.ref _) (.loc _)) => true
  | _ => false

private theorem isMemoryLocation_bind {K : Contract} {Γ : Ctx} {α : Type}
    (result : Except String α) (next : α → Except String (TExpr K Γ))
    (absent : ∀ value, isMemoryLocation (next value) = false) :
    isMemoryLocation (result >>= next) = false := by
  cases result with
  | error err => rfl
  | ok value => exact absent value

/-- A named target is never a computed memory location. In particular, even a
failed lookup cannot activate the assignment helper's storage-to-memory copy. -/
private theorem named_target_not_location [FreshNames] (K : Contract)
    (Γ : NCtx) (destination : String) :
    isMemoryLocation (synth K Γ (.name destination)) = false := by
  cases lookup : Γ.lookupTy (Var.ofName destination) with
  | none =>
    rw [synth, lookup]
    dsimp only
    split
    · rfl
    · apply isMemoryLocation_bind
      intro value
      cases value with
      | none => rfl
      | some t =>
        apply isMemoryLocation_bind
        intro value
        rfl
  | some ty =>
    cases ty with
    | val p =>
      rw [synth, lookup]
      apply isMemoryLocation_bind
      intro value
      rfl
    | alias R =>
      rw [synth, lookup]
      apply isMemoryLocation_bind
      intro value
      rfl
    | mem R =>
      rw [synth, lookup]
      dsimp only
      split
      · apply isMemoryLocation_bind
        intro value
        rfl
      · rfl
    | old => rw [synth, lookup]; rfl
    | oldNet => rw [synth, lookup]; rfl
    | kint => rw [synth, lookup]; rfl

private theorem hoistTop_unsigned [FreshNames] (K : Contract) (names : ECtx)
    (base exponent : String) (width : Nat) (scope : ElabScope) (counter : Nat) (memo : CallMemo) :
    hoistTopWith K (hoist K) (lowBits width (.binop .powW (.name base) (.name exponent)))
        scope (names, counter) memo =
      .ok ((([], lowBits width (.binop .powW (.name base) (.name exponent))),
        (names, counter)), memo) := by
  have leaf (x : String) : hoist K (.name x) = pure ([], .name x) := rfl
  have power : hoist K (.binop .powW (.name base) (.name exponent)) =
      pure ([], .binop .powW (.name base) (.name exponent)) := by
    funext sc st m
    rcases st with ⟨Γ, k⟩
    exact hoist_wrapping_local_power K Γ base exponent sc k m
  have numeral (n : Nat) : hoist K (.num n) = pure ([], .num n) := by
    rw [ElabHoist.hoist_structural_eq K _ rfl]
    have fold : (RawExpr.num n).foldConst = pure (.num n) := by
      simp [RawExpr.foldConst, RawExpr.constRat?, pure, Except.pure]
    unfold hoistWith
    rw [fold]
    rfl
  have read_run {α : Type} (f : ElabScope → ElabM α) :
      ((read : ElabM ElabScope) >>= f) scope (names, counter) memo =
        f scope scope (names, counter) memo := rfl
  have ctx_run {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) scope (names, counter) memo = f names scope (names, counter) memo := rfl
  have hn (Γ : ECtx) (x : String) : hasNarrow K Γ (.name x) = false := by
    simp [hasNarrow, RawExpr.any, checkedNarrow?]
  have hnnum (Γ : ECtx) (n : Nat) : hasNarrow K Γ (.num n) = false := by
    simp [hasNarrow, RawExpr.any, checkedNarrow?]
  have hnPower (Γ : ECtx) : hasNarrow K Γ (.binop .powW (.name base) (.name exponent)) = false := by
    cases ht : intTyOf K Γ (.binop .powW (.name base) (.name exponent)) with
    | none => simp [hasNarrow, RawExpr.any, checkedNarrow?, ht]
    | some pn => rcases pn with ⟨p, n⟩; simp [hasNarrow, RawExpr.any, checkedNarrow?, ht]
  have foldPower : (liftM (RawExpr.binop .powW (.name base) (.name exponent)).foldConst :
      ElabM RawExpr) = pure (.binop .powW (.name base) (.name exponent)) := rfl
  have foldLow : (liftM (RawExpr.binop .mod (.binop .powW (.name base) (.name exponent))
      (.num (2 ^ width))).foldConst : ElabM RawExpr) =
      pure (.binop .mod (.binop .powW (.name base) (.name exponent)) (.num (2 ^ width))) := rfl
  unfold lowBits
  split
  all_goals
    simp only [hoistTopWith, foldPower, foldLow, pure_bind, read_run, ctx_run,
      BinOp.shortCircuits, Bool.false_or]
    cases order : K.evalOrder.binaryLeftToRight <;>
      simp only [hoistBinopWith, hoistPairWith, order, Bool.false_eq_true, ↓reduceIte,
        leaf, power, numeral, pure_bind]
    all_goals
      simp [powerDataNeeded, captureBefore, hn, hnnum, hnPower, read_run, ctx_run,
        RawExpr.hasIncDec, RawExpr.hasIdxLen, RawExpr.hasCast, RawExpr.any] <;> rfl

/-- Actual public assignment hoisting preserves unsigned local power, its
operand positions and the entire elaboration state. No successful synthesis,
freshness or separation of parsed names is assumed. -/
theorem hoist_unsigned_assignment [FreshNames] (K : Contract) (names : ECtx)
    (destination base exponent : String) (width : Nat) (scope : ElabScope)
    (counter : Nat) (memo : CallMemo) :
    hoistStmt K (.assign (.name destination)
        (lowBits width (.binop .powW (.name base) (.name exponent)))) scope (names, counter) memo =
      .ok ((([], .assign (.name destination)
        (lowBits width (.binop .powW (.name base) (.name exponent)))), (names, counter)), memo) := by
  have form : hoistStmt K (.assign (.name destination)
      (lowBits width (.binop .powW (.name base) (.name exponent)))) =
      (do let _ ← nctx
          hoistAssignWith K (hoist K) (.name destination)
            (lowBits width (.binop .powW (.name base) (.name exponent)))) := by
    unfold lowBits
    split <;> rfl
  rw [form]
  simp only [nctx, bind_assoc, pure_bind]
  unfold hoistAssignWith
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.Meta.deltaExpand (← goal.getType)
      (fun n => n.toString.endsWith ".hoistAssignPartsWith")
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
  have leaf (x : String) : hoist K (.name x) = pure ([], .name x) := rfl
  simp only [RawExpr.hasIncDec, RawExpr.any, ↓reduceIte, pure_bind, bind_assoc, leaf]
  have run_bind {α β : Type} (x : ElabM α) (f : α → ElabM β) sc st m :
      (x >>= f) sc st m = (do let ((v, st'), m') ← x sc st m; f v sc st' m') := rfl
  have get_run (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
      (get : ElabM (ECtx × Nat)) sc st m = .ok ((st, st), m) := rfl
  have nctx_run (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
      nctx sc st m = .ok ((st.1.toNCtx, st), m) := rfl
  have bind_ok {α β : Type} (x : α) (f : α → Except String β) :
      (Except.ok x >>= f) = f x := rfl
  simp only [run_bind, get_run, hoistTop_unsigned, nctx_run, bind_ok,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.Meta.deltaExpand (← goal.getType)
      (fun n => n.toString.endsWith ".hoistAssignPartsWith.shape")
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
  have noLocation := named_target_not_location K names.toNCtx destination
  dsimp only
  cases selected : synth K names.toNCtx (.name destination) with
  | error err => rfl
  | ok target =>
    cases target with
    | path T path => rfl
    | val p value => rfl
    | mpath T path =>
      cases T with
      | prim p => rfl
      | ref R =>
        cases path with
        | var index free => rfl
        | loc location => simp only [selected, isMemoryLocation, Bool.true_eq_false] at noLocation

open UncheckedQuotRemProducerV2 in
/-- Actual power checking selects the intrinsic slots returned by name lookup.
The slots may coincide; no correspondence with Source slots is assumed here. -/
theorem word_power_checks [FreshNames] (K : Contract) (names : NCtx)
    (base exponent : String) (input power : Idx names.ctx (.val .uint))
    (baseType : names.lookupTy (Var.ofName base) = some (.val .uint))
    (baseIndex : names.idx (Var.ofName base) (.val .uint) = .ok input)
    (exponentType : names.lookupTy (Var.ofName exponent) = some (.val .uint))
    (exponentIndex : names.idx (Var.ofName exponent) (.val .uint) = .ok power) :
    let word : Val K names.ctx .uint := .binop .powW rfl rfl
      (.simple (.local input)) (.simple (.local power))
    synth K names (.binop .powW (.name base) (.name exponent)) = .ok (.val .uint word) ∧
      check K names .uint (.binop .powW (.name base) (.name exponent)) = .ok word := by
  have sa := name_synth K names base .uint input baseType baseIndex
  have ca := name_check K names base .uint input baseType baseIndex
  have cb := name_check K names exponent .uint power exponentType exponentIndex
  have selected : synth K names (.binop .powW (.name base) (.name exponent)) =
      .ok (.val .uint (.binop .powW rfl rfl
        (.simple (.local input)) (.simple (.local power)))) := by
    rw [synth]
    simp [RawExpr.constRat?, RawExpr.isLit, sa, ca, cb,
      bind, Option.bind, Except.bind, TExpr.toVal?, pure, Except.pure,
      BinOp.accepts, BinOp.ret, BinOp.isArith]
    all_goals first | rfl | (intro h; cases h)
  exact ⟨selected, check_binary_value K names .uint .powW (.name base) (.name exponent)
    _ rfl rfl selected⟩

private theorem signedWord_readback {K : Contract} {Γ : Ctx} (width : Nat)
    (word : Val K Γ .uint) :
    UncheckedEntryV2.signedWord width word = PowerCaptureTransport.signedReadback width word := by
  by_cases narrow : width < 256 <;>
    simp only [UncheckedEntryV2.signedWord, UncheckedEntryV2.lowWord,
      PowerCaptureTransport.signedReadback, narrow, ↓reduceDIte]

/-- The existing raw readback formula checks to the retained power model's
signed readback for every width, without assuming an emitted program. -/
theorem signed_power_check [FreshNames] (K : Contract) (names : NCtx)
    (base exponent : String) (width : Nat) (input power : Idx names.ctx (.val .uint))
    (baseType : names.lookupTy (Var.ofName base) = some (.val .uint))
    (baseIndex : names.idx (Var.ofName base) (.val .uint) = .ok input)
    (exponentType : names.lookupTy (Var.ofName exponent) = some (.val .uint))
    (exponentIndex : names.idx (Var.ofName exponent) (.val .uint) = .ok power) :
    check K names .int (signedAt width (.binop .powW (.name base) (.name exponent))) =
      .ok (PowerCaptureTransport.signedReadback width (.binop .powW rfl rfl
        (.simple (.local input)) (.simple (.local power)))) := by
  obtain ⟨selected, checked⟩ := word_power_checks K names base exponent input power
    baseType baseIndex exponentType exponentIndex
  simpa only [signedWord_readback] using UncheckedNegationProducerV2.signedAt_check K names width
    (.binop .powW (.name base) (.name exponent)) _ rfl rfl selected checked

open UncheckedQuotRemProducerV2 in
/-- The actual second primitive cast emits the checked signed readback and
preserves the complete prior context and memo while incrementing the counter.
Freshness refusal remains executed. Raw metadata and intrinsic selection stay
separate, and this fact does not select the cast over the enum/call branches. -/
theorem capture_signed_readback [FreshNames] (K : Contract) (names : ECtx)
    (base exponent : String) (wordWidth width counter : Nat) (rows : List (String × Nat))
    (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (rawBase : Semantics.lookupBy base names = some (.val .uint wordWidth rows))
    (input power : Idx names.toNCtx.ctx (.val .uint))
    (baseType : names.toNCtx.lookupTy (Var.ofName base) = some (.val .uint))
    (baseIndex : names.toNCtx.idx (Var.ofName base) (.val .uint) = .ok input)
    (exponentType : names.toNCtx.lookupTy (Var.ofName exponent) = some (.val .uint))
    (exponentIndex : names.toNCtx.idx (Var.ofName exponent) (.val .uint) = .ok power)
    (scope : ElabScope) (memo : CallMemo) :
    castCapture K (tyName .int width) (.binop .powW (.name base) (.name exponent))
        scope (names, counter) memo = (do
      checkFresh K names (toString (Var.fresh "se" counter))
      pure ((([SStmt.of names.toNCtx (.declLocal .int (.fresh "se" counter)
        (some (PowerCaptureTransport.signedReadback width (.binop .powW rfl rfl
          (.simple (.local input)) (.simple (.local power))))))],
        .name (toString (Var.fresh "se" counter))),
        ((toString (Var.fresh "se" counter), .val .int width) :: names, counter + 1)), memo)) := by
  have typed : intTyOf K names (.binop .powW (.name base) (.name exponent)) =
      some (.uint, wordWidth) := by
    change intTyOf K names (.name base) = some (.uint, wordWidth)
    exact raw_name_type K names base .uint wordWidth rows rawBase
  have checked := signed_power_check K names.toNCtx base exponent width input power
    baseType baseIndex exponentType exponentIndex
  rw [castCapture_run]
  simp only [signed_cast_type width valid, typed, RawExpr.litVal?,
    show (PrimTy.uint == PrimTy.int) = false from rfl,
    show (PrimTy.int == PrimTy.int) = true from rfl,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, checked,
    bind, Except.bind, pure, Except.pure]

open UncheckedQuotRemProducerV2 in
/-- After the first word capture, the actual signed power cast uses the newly
captured base. A parsed-equal exponent selects that same head; otherwise its
original slot shifts once. Neither branch is excluded, and freshness executes. -/
theorem capture_signed_after_word [FreshNames] (K : Contract) (names : ECtx)
    (exponent : String) (width counter : Nat)
    (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (power : Idx names.toNCtx.ctx (.val .uint))
    (exponentType : names.toNCtx.lookupTy (Var.ofName exponent) = some (.val .uint))
    (exponentIndex : names.toNCtx.idx (Var.ofName exponent) (.val .uint) = .ok power)
    (scope : ElabScope) (memo : CallMemo) :
    let x := toString (Var.fresh "se" counter)
    let after : ECtx := (x, .val .uint 256) :: names
    let selected : Idx after.toNCtx.ctx (.val .uint) :=
      if Var.ofName x = Var.ofName exponent then .here else .there power
    castCapture K (tyName .int width) (.binop .powW (.name x) (.name exponent))
        scope (after, counter + 1) memo = (do
      checkFresh K after (toString (Var.fresh "se" (counter + 1)))
      pure ((([SStmt.of after.toNCtx (.declLocal .int (.fresh "se" (counter + 1))
        (some (PowerCaptureTransport.signedReadback width (.binop .powW rfl rfl
          (.simple (.local .here)) (.simple (.local selected))))))],
        .name (toString (Var.fresh "se" (counter + 1)))),
        ((toString (Var.fresh "se" (counter + 1)), .val .int width) :: after,
          counter + 1 + 1)), memo)) := by
  dsimp only
  let x := toString (Var.fresh "se" counter)
  have baseType : (ECtx.toNCtx ((x, .val .uint 256) :: names)).lookupTy
      (Var.ofName x) = some (.val .uint) := by
    rw [scalar_capture_lookup]
    simp only [↓reduceIte]
  have exponentType' : (ECtx.toNCtx ((x, .val .uint 256) :: names)).lookupTy
      (Var.ofName exponent) = some (.val .uint) := by
    rw [scalar_capture_lookup, exponentType]
    split <;> rfl
  have exponentIndex' : (ECtx.toNCtx ((x, .val .uint 256) :: names)).idx
      (Var.ofName exponent) (.val .uint) =
        .ok (if Var.ofName x = Var.ofName exponent then .here else .there power) := by
    by_cases same : Var.ofName x = Var.ofName exponent
    · simpa only [same, ↓reduceIte] using
        scalar_capture_idx_same names x exponent .uint 256 same
    · rw [scalar_capture_idx_ne names x exponent .uint .uint 256 same, exponentIndex]
      simp only [same, ↓reduceIte, Except.map]
  exact capture_signed_readback K ((x, .val .uint 256) :: names) x exponent
    256 width (counter + 1) [] valid (by simp [Semantics.lookupBy]) .here _ baseType
    (scalar_capture_idx_same names x x .uint 256 rfl) exponentType' exponentIndex' scope memo

/-- Sequential actual primitive casts for signed local power retain capture
order, both freshness checks, both contexts, the counter and arbitrary memo.
This binds the two actions, without asserting public hoisting selects them. -/
theorem capture_pair_run [FreshNames] (K : Contract) (names : ECtx)
    (base exponent : String) (width counter : Nat) (rows : List (String × Nat))
    (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (rawBase : Semantics.lookupBy base names = some (.val .int width rows))
    (input : Idx names.toNCtx.ctx (.val .int))
    (baseType : names.toNCtx.lookupTy (Var.ofName base) = some (.val .int))
    (baseIndex : names.toNCtx.idx (Var.ofName base) (.val .int) = .ok input)
    (power : Idx names.toNCtx.ctx (.val .uint))
    (exponentType : names.toNCtx.lookupTy (Var.ofName exponent) = some (.val .uint))
    (exponentIndex : names.toNCtx.idx (Var.ofName exponent) (.val .uint) = .ok power)
    (scope : ElabScope) (memo : CallMemo) :
    let x := toString (Var.fresh "se" counter)
    let y := toString (Var.fresh "se" (counter + 1))
    let after : ECtx := (x, .val .uint 256) :: names
    let selected : Idx after.toNCtx.ctx (.val .uint) :=
      if Var.ofName x = Var.ofName exponent then .here else .there power
    (do
      let (firstCode, word) ← castCapture K "uint" (.name base)
      let (secondCode, result) ← castCapture K (tyName .int width)
        (.binop .powW word (.name exponent))
      pure (firstCode ++ secondCode, result) : ElabM (SProg K × RawExpr))
        scope (names, counter) memo = (do
      checkFresh K names x
      checkFresh K after y
      pure ((([SStmt.of names.toNCtx (.declLocal .uint (.fresh "se" counter)
        (some (.unop .toUint rfl rfl (.simple (.local input))))),
        SStmt.of after.toNCtx (.declLocal .int (.fresh "se" (counter + 1))
          (some (PowerCaptureTransport.signedReadback width (.binop .powW rfl rfl
            (.simple (.local .here)) (.simple (.local selected))))))], .name y),
        ((y, .val .int width) :: after, counter + 1 + 1)), memo)) := by
  have run_two (f : ElabM (SProg K × RawExpr))
      (g : RawExpr → ElabM (SProg K × RawExpr)) :
      (do let (P, u) ← f
          let (Q, z) ← g u
          pure (P ++ Q, z) : ElabM (SProg K × RawExpr)) scope (names, counter) memo = (do
        let (((P, u), st), m) ← f scope (names, counter) memo
        let (((Q, z), st'), m') ← g u scope st m
        pure (((P ++ Q, z), st'), m')) := rfl
  rw [run_two (castCapture K "uint" (.name base))
    (fun word => castCapture K (tyName .int width) (.binop .powW word (.name exponent))),
    UncheckedNegationProducerV2.uint_capture K names base width counter rows
      rawBase input baseType baseIndex]
  dsimp only
  cases first : checkFresh K names (toString (Var.fresh "se" counter)) with
  | error err => rfl
  | ok success =>
    cases success
    simp only [bind, Except.bind, pure, Except.pure]
    rw [capture_signed_after_word K names exponent width counter valid power
      exponentType exponentIndex]
    cases checkFresh K ((toString (Var.fresh "se" counter), .val .uint 256) :: names)
      (toString (Var.fresh "se" (counter + 1))) <;> rfl

open UncheckedQuotRemProducerV2 in
/-- Place the two declarations computed by `capture_pair_run`, retaining its
actual exponent collision branch. No destination writeback is assumed. -/
theorem capture_pair_chain [FreshNames] (K : Contract) (names : ECtx)
    (exponent : String) (width counter : Nat)
    (input : Idx names.toNCtx.ctx (.val .int))
    (power : Idx names.toNCtx.ctx (.val .uint)) :
    let x := toString (Var.fresh "se" counter)
    let after : ECtx := (x, .val .uint 256) :: names
    let selected : Idx after.toNCtx.ctx (.val .uint) :=
      if Var.ofName x = Var.ofName exponent then .here else .there power
    let first : Val K names.toNCtx.ctx .uint :=
      .unop .toUint rfl rfl (.simple (.local input))
    let second : Val K after.toNCtx.ctx .int :=
      PowerCaptureTransport.signedReadback width (.binop .powW rfl rfl
        (.simple (.local .here)) (.simple (.local selected)))
    SProg.chain names.toNCtx.names names.toNCtx.ctx
      [SStmt.of names.toNCtx (.declLocal .uint (.fresh "se" counter) (some first)),
       SStmt.of after.toNCtx (.declLocal .int (.fresh "se" (counter + 1)) (some second))] =
      .ok ⟨.val .int :: .val .uint :: names.toNCtx.ctx,
        .cons (.declLocal .uint (.fresh "se" counter) (some first))
          (.cons (.declLocal .int (.fresh "se" (counter + 1)) (some second)) .nil)⟩ := by
  dsimp only
  simp only [ECtx.toNCtx, List.map_cons, LocalTy.toLTy]
  erw [UncheckedNegationProducerV2.se_identity counter]
  rw [chain_decl_prefix]
  have next := chain_decl_single K ((Var.fresh "se" counter, .val .uint) :: names.toNCtx)
    .int (Var.fresh "se" (counter + 1))
    (PowerCaptureTransport.signedReadback width (.binop .powW rfl rfl
      (.simple (.local .here)) (.simple (.local
        (if Var.fresh "se" counter = Var.ofName exponent then .here else .there power)))))
  dsimp only [NCtx.names, NCtx.ctx, List.map_cons] at next
  erw [next]
  rfl

open UncheckedQuotRemProducerV2 in
/-- Actual signed-result writeback at arbitrary raw widths retains the fit
check before every parsed-name collision branch. Freshness facts describe the
successful preceding allocations, not an admission restriction on the producer. -/
theorem writeback_after_signed_captures [FreshNames] (K : Contract) (names : ECtx)
    (destination x y : String) (destinationWidth resultWidth counter : Nat)
    (rows : List (String × Nat))
    (rawDestination : Semantics.lookupBy destination names = some (.val .int destinationWidth rows))
    (firstFresh : checkFresh K names x = .ok ())
    (secondFresh : checkFresh K ((x, .val .uint 256) :: names) y = .ok ())
    (out : Idx names.toNCtx.ctx (.val .int))
    (destinationType : names.toNCtx.lookupTy (Var.ofName destination) = some (.val .int))
    (destinationIndex : names.toNCtx.idx (Var.ofName destination) (.val .int) = .ok out)
    (rc : ElabRec K) (scope : ElabScope) (memo : CallMemo) :
    let after : ECtx := (y, .val .int resultWidth) :: (x, .val .uint 256) :: names
    elabStmt1With K rc (.assign (.name destination) (.name y)) scope (after, counter) memo = (do
      fitCheck K after .int destinationWidth (.name y)
      if Var.ofName y = Var.ofName destination then
        pure (([SStmt.of after.toNCtx (.assignLocal .here (.simple (.local .here)))],
          (after, counter)), memo)
      else if Var.ofName x = Var.ofName destination then
        .error "a int where a uint is expected"
      else pure (([SStmt.of after.toNCtx
        (.assignLocal (.there (.there out)) (.simple (.local .here)))], (after, counter)), memo)) := by
  dsimp only
  let after : ECtx := (y, .val .int resultWidth) :: (x, .val .uint 256) :: names
  have rawDestination' : Semantics.lookupBy destination after =
      some (.val .int destinationWidth rows) :=
    lookup_after_fresh K _ y destination _ _
      (lookup_after_fresh K names x destination _ _ rawDestination firstFresh) secondFresh
  have rawResult : Semantics.lookupBy y after = some (.val .int resultWidth) := by
    simp [after, Semantics.lookupBy]
  have resultType : after.toNCtx.lookupTy (Var.ofName y) = some (.val .int) := by
    simp only [after, scalar_capture_lookup, ↓reduceIte]
  have resultIndex : after.toNCtx.idx (Var.ofName y) (.val .int) = .ok .here :=
    scalar_capture_idx_same _ y y .int resultWidth rfl
  have run (p : PrimTy) (i : Idx after.toNCtx.ctx (.val p))
      (ht : after.toNCtx.lookupTy (Var.ofName destination) = some (.val p))
      (hi : after.toNCtx.idx (Var.ofName destination) (.val p) = .ok i) :=
    UncheckedNegationProducerV2.name_assignment_run K after destination y .int .int p
      destinationWidth resultWidth counter rows [] rawDestination' rawResult i ht hi rc scope memo
  by_cases latest : Var.ofName y = Var.ofName destination
  · simp only [latest, ↓reduceIte]
    rw [run .int .here (by simp only [after, scalar_capture_lookup, latest, ↓reduceIte])
      (scalar_capture_idx_same _ y destination .int resultWidth latest),
      name_check K after.toNCtx y .int .here resultType resultIndex]
    rfl
  · simp only [latest, ↓reduceIte]
    by_cases earlier : Var.ofName x = Var.ofName destination
    · simp only [earlier, ↓reduceIte]
      have ht : after.toNCtx.lookupTy (Var.ofName destination) = some (.val .uint) := by
        simp only [after, scalar_capture_lookup, latest, earlier, ↓reduceIte]
      have hi : after.toNCtx.idx (Var.ofName destination) (.val .uint) = .ok (.there .here) := by
        rw [scalar_capture_idx_ne _ y destination .int .uint resultWidth latest,
          scalar_capture_idx_same names x destination .uint 256 earlier]
        rfl
      rw [run .uint (.there .here) ht hi,
        name_check_other K after.toNCtx y .uint .int .here resultType resultIndex (by decide)]
      rfl
    · simp only [earlier, ↓reduceIte]
      have ht : after.toNCtx.lookupTy (Var.ofName destination) = some (.val .int) := by
        simp only [after, scalar_capture_lookup, latest, earlier, destinationType, ↓reduceIte]
      have hi : after.toNCtx.idx (Var.ofName destination) (.val .int) =
          .ok (.there (.there out)) := by
        rw [scalar_capture_idx_ne _ y destination .int .int resultWidth latest,
          scalar_capture_idx_ne names x destination .uint .int 256 earlier, destinationIndex]
        rfl
      rw [run .int (.there (.there out)) ht hi,
        name_check K after.toNCtx y .int .here resultType resultIndex]
      rfl

/-- Compose the actual two casts and signed writeback. Both freshness checks
and the width check execute in order; no successful allocation is assumed.
This equation does not identify this action with public producer selection. -/
theorem capture_writeback_run [FreshNames] (K : Contract) (names : ECtx)
    (destination base exponent : String) (width destinationWidth counter : Nat)
    (baseRows destinationRows : List (String × Nat))
    (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (rawBase : Semantics.lookupBy base names = some (.val .int width baseRows))
    (rawDestination : Semantics.lookupBy destination names = some (.val .int destinationWidth destinationRows))
    (input out : Idx names.toNCtx.ctx (.val .int))
    (baseType : names.toNCtx.lookupTy (Var.ofName base) = some (.val .int))
    (baseIndex : names.toNCtx.idx (Var.ofName base) (.val .int) = .ok input)
    (destinationType : names.toNCtx.lookupTy (Var.ofName destination) = some (.val .int))
    (destinationIndex : names.toNCtx.idx (Var.ofName destination) (.val .int) = .ok out)
    (power : Idx names.toNCtx.ctx (.val .uint))
    (exponentType : names.toNCtx.lookupTy (Var.ofName exponent) = some (.val .uint))
    (exponentIndex : names.toNCtx.idx (Var.ofName exponent) (.val .uint) = .ok power)
    (rc : ElabRec K) (scope : ElabScope) (memo : CallMemo) :
    let x := toString (Var.fresh "se" counter)
    let y := toString (Var.fresh "se" (counter + 1))
    let first : ECtx := (x, .val .uint 256) :: names
    let after : ECtx := (y, .val .int width) :: first
    let selected : Idx first.toNCtx.ctx (.val .uint) :=
      if Var.ofName x = Var.ofName exponent then .here else .there power
    let captures : SProg K :=
      [SStmt.of names.toNCtx (.declLocal .uint (.fresh "se" counter)
        (some (.unop .toUint rfl rfl (.simple (.local input))))),
       SStmt.of first.toNCtx (.declLocal .int (.fresh "se" (counter + 1))
        (some (PowerCaptureTransport.signedReadback width (.binop .powW rfl rfl
          (.simple (.local .here)) (.simple (.local selected))))))]
    (do
      let (captures, result) ← (do
        let (P, word) ← castCapture K "uint" (.name base)
        let (Q, result) ← castCapture K (tyName .int width)
          (.binop .powW word (.name exponent))
        pure (P ++ Q, result) : ElabM (SProg K × RawExpr))
      let writeback ← elabStmt1With K rc (.assign (.name destination) result)
      pure (captures ++ writeback) : ElabM (SProg K)) scope (names, counter) memo = (do
      checkFresh K names x
      checkFresh K first y
      fitCheck K after .int destinationWidth (.name y)
      if Var.ofName y = Var.ofName destination then
        pure ((captures ++ [SStmt.of after.toNCtx
          (.assignLocal .here (.simple (.local .here)))], (after, counter + 1 + 1)), memo)
      else if Var.ofName x = Var.ofName destination then
        .error "a int where a uint is expected"
      else pure ((captures ++ [SStmt.of after.toNCtx
        (.assignLocal (.there (.there out)) (.simple (.local .here)))],
          (after, counter + 1 + 1)), memo)) := by
  have run (f : ElabM (SProg K × RawExpr)) (g : RawExpr → ElabM (SProg K)) :
      (do let (P, r) ← f
          let Q ← g r
          pure (P ++ Q) : ElabM (SProg K)) scope (names, counter) memo = (do
        let (((P, r), st), m) ← f scope (names, counter) memo
        let ((Q, st'), m') ← g r scope st m
        pure ((P ++ Q, st'), m')) := rfl
  rw [run (do
      let (P, word) ← castCapture K "uint" (.name base)
      let (Q, result) ← castCapture K (tyName .int width)
        (.binop .powW word (.name exponent))
      pure (P ++ Q, result))
    (fun result => elabStmt1With K rc (.assign (.name destination) result)),
    capture_pair_run K names base exponent width counter baseRows valid
    rawBase input baseType baseIndex power exponentType exponentIndex]
  dsimp only
  cases firstFresh : checkFresh K names (toString (Var.fresh "se" counter)) with
  | error err => rfl
  | ok success =>
    cases success
    cases secondFresh : checkFresh K
        ((toString (Var.fresh "se" counter), .val .uint 256) :: names)
        (toString (Var.fresh "se" (counter + 1))) with
    | error err => rfl
    | ok success =>
      cases success
      simp only [bind, Except.bind, pure, Except.pure]
      rw [writeback_after_signed_captures K names destination
        (toString (Var.fresh "se" counter)) (toString (Var.fresh "se" (counter + 1)))
        destinationWidth width (counter + 1 + 1) destinationRows rawDestination
        firstFresh secondFresh out destinationType destinationIndex rc scope memo]
      cases fitCheck K ((toString (Var.fresh "se" (counter + 1)), .val .int width) ::
        (toString (Var.fresh "se" counter), .val .uint 256) :: names)
        .int destinationWidth (.name (toString (Var.fresh "se" (counter + 1)))) with
      | error err => rfl
      | ok success =>
        cases success
        by_cases latest : Var.ofName (toString (Var.fresh "se" (counter + 1))) =
            Var.ofName destination
        · simp only [latest, ↓reduceIte, bind, Except.bind, pure, Except.pure]
        · by_cases earlier : Var.ofName (toString (Var.fresh "se" counter)) = Var.ofName destination
          · simp only [latest, earlier, ↓reduceIte, bind, Except.bind]
          · simp only [latest, earlier, ↓reduceIte, bind, Except.bind, pure, Except.pure]

open UncheckedQuotRemProducerV2 in
/-- Place the three statements from successful capture/writeback composition.
The destination may be the latest capture or an original local beneath both
captures; placement imposes no extra name-separation premise. -/
theorem capture_writeback_chain [FreshNames] (K : Contract) (names : ECtx)
    (width counter : Nat) (exponent : String)
    (input : Idx names.toNCtx.ctx (.val .int))
    (power : Idx names.toNCtx.ctx (.val .uint))
    (destination : Idx (.val .int :: .val .uint :: names.toNCtx.ctx) (.val .int)) :
    let x := toString (Var.fresh "se" counter)
    let y := toString (Var.fresh "se" (counter + 1))
    let first : ECtx := (x, .val .uint 256) :: names
    let after : ECtx := (y, .val .int width) :: first
    let selected : Idx first.toNCtx.ctx (.val .uint) :=
      if Var.ofName x = Var.ofName exponent then .here else .there power
    let a : Val K names.toNCtx.ctx .uint := .unop .toUint rfl rfl (.simple (.local input))
    let b := PowerCaptureTransport.signedReadback width (.binop .powW rfl rfl
      (.simple (.local .here)) (.simple (.local selected)))
    SProg.chain names.toNCtx.names names.toNCtx.ctx
      [SStmt.of names.toNCtx (.declLocal .uint (.fresh "se" counter) (some a)),
       SStmt.of first.toNCtx (.declLocal .int (.fresh "se" (counter + 1)) (some b)),
       SStmt.of after.toNCtx (.assignLocal destination (.simple (.local .here)))] =
      .ok ⟨.val .int :: .val .uint :: names.toNCtx.ctx,
        .cons (.declLocal .uint (.fresh "se" counter) (some a))
          (.cons (.declLocal .int (.fresh "se" (counter + 1)) (some b))
            (.cons (.assignLocal destination (.simple (.local .here))) .nil))⟩ := by
  dsimp only
  simp only [ECtx.toNCtx, List.map_cons, LocalTy.toLTy]
  erw [UncheckedNegationProducerV2.se_identity counter,
    UncheckedNegationProducerV2.se_identity (counter + 1)]
  rw [chain_decl_prefix]
  have next := chain_decl_prefix K ((Var.fresh "se" counter, .val .uint) :: names.toNCtx)
    .int (Var.fresh "se" (counter + 1))
    (PowerCaptureTransport.signedReadback width (.binop .powW rfl rfl
      (.simple (.local .here)) (.simple (.local
        (if Var.fresh "se" counter = Var.ofName exponent then .here else .there power)))))
    [SStmt.of ((Var.fresh "se" (counter + 1), .val .int) ::
      (Var.fresh "se" counter, .val .uint) :: names.toNCtx)
      (.assignLocal destination (.simple (.local .here)))]
  dsimp only [NCtx.names, NCtx.ctx, List.map_cons] at next
  erw [next]
  simp only [SProg.chain, SStmt.place, SStmt.of, NCtx.ctx, NCtx.names, List.map_cons]
  rfl

/-- The transparent conversion arm, supplied with the actual public callback
record, preserves enum priority for the generated base-word call. This is not
an equation for the still-opaque public ordinary-call fallback. -/
theorem hoist_uint_name_arm [FreshNames] (K : Contract) (a : String)
    (scope : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hoistWith K (elabRecCore K ()) (.call "uint" [.name a]) scope st memo =
      (match Semantics.lookupBy "uint" K.enums with
      | some members => enumCapture K members.length (.name a)
      | none => castCapture K "uint" (.name a)) scope st memo := by
  have leaf : (elabRecCore K ()).hoist (.name a) = pure ([], .name a) := rfl
  have finish (act : ElabM (SProg K × RawExpr)) :
      (do let (P, e) ← act; pure (P, e) : ElabM (SProg K × RawExpr)) scope st memo =
        act scope st memo := by
    change (act >>= pure) scope st memo = _
    rw [bind_pure]
  have selected := UncheckedQuotRemProducerV2.select_uint K scope (.name a)
  cases enums : Semantics.lookupBy "uint" K.enums with
  | none =>
    rw [enums] at selected
    rw [ElabAgree.Conversion.hoistWith_conversion_single K (elabRecCore K ())
      scope st memo "uint" (.name a) .cast selected]
    simp only [leaf, pure_bind, ElabAgree.Conversion.Arm.capture, List.nil_append]
    exact finish _
  | some members =>
    rw [enums] at selected
    rw [ElabAgree.Conversion.hoistWith_conversion_single K (elabRecCore K ())
      scope st memo "uint" (.name a) (.enum members.length) selected]
    simp only [leaf, pure_bind, ElabAgree.Conversion.Arm.capture, List.nil_append]
    exact finish _

/-- The generated signed conversion's transparent arm hoists its operand
through the actual callback, then selects the existing enum or integer capture.
All supported widths and all enum tables remain; no selector premise is added. -/
theorem hoist_signed_conversion_arm [FreshNames] (K : Contract) (width : Nat)
    (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256) (operand : RawExpr)
    (scope : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hoistWith K (elabRecCore K ()) (.call (tyName .int width) [operand]) scope st memo =
      (do
        let (P, value) ← hoist K operand
        let (Q, result) ← match Semantics.lookupBy (tyName .int width) K.enums with
          | some members => enumCapture K members.length value
          | none => castCapture K (tyName .int width) value
        pure (P ++ Q, result) : ElabM (SProg K × RawExpr)) scope st memo := by
  have selected := UncheckedQuotRemProducerV2.select_signed_width K scope width valid operand
  cases enums : Semantics.lookupBy (tyName .int width) K.enums with
  | none =>
    rw [enums] at selected
    rw [ElabAgree.Conversion.hoistWith_conversion_single K (elabRecCore K ())
      scope st memo (tyName .int width) operand .cast selected]
    rfl
  | some members =>
    rw [enums] at selected
    rw [ElabAgree.Conversion.hoistWith_conversion_single K (elabRecCore K ())
      scope st memo (tyName .int width) operand (.enum members.length) selected]
    rfl

/-- Actual base conversion-arm receipt, including enum-name refusal before
allocation. Raw widths/metadata and intrinsic resolution remain separate facts. -/
theorem base_conversion_arm_run [FreshNames] (K : Contract) (names : ECtx)
    (base : String) (width counter : Nat) (rows : List (String × Nat))
    (rawBase : Semantics.lookupBy base names = some (.val .int width rows))
    (input : Idx names.toNCtx.ctx (.val .int))
    (baseType : names.toNCtx.lookupTy (Var.ofName base) = some (.val .int))
    (baseIndex : names.toNCtx.idx (Var.ofName base) (.val .int) = .ok input)
    (scope : ElabScope) (memo : CallMemo) :
    hoistWith K (elabRecCore K ()) (.call "uint" [.name base]) scope (names, counter) memo =
      (match Semantics.lookupBy "uint" K.enums with
      | some _ => .error "a int where a uint is expected"
      | none => do
        checkFresh K names (toString (Var.fresh "se" counter))
        pure ((([SStmt.of names.toNCtx (.declLocal .uint (.fresh "se" counter)
          (some (.unop .toUint rfl rfl (.simple (.local input)))))],
          .name (toString (Var.fresh "se" counter))),
          ((toString (Var.fresh "se" counter), .val .uint 256) :: names, counter + 1)), memo)) := by
  rw [hoist_uint_name_arm]
  cases enums : Semantics.lookupBy "uint" K.enums with
  | none =>
    exact UncheckedNegationProducerV2.uint_capture K names base width counter rows
      rawBase input baseType baseIndex scope memo
  | some members =>
    exact UncheckedQuotRemProducerV2.enumCapture_int_name_error K names base members.length
      counter input baseType baseIndex scope memo

/-- The signed result conversion arm hoists named wrapping power without
captures, then executes its actual enum-or-cast selection in the same full state. -/
theorem hoist_signed_power_arm [FreshNames] (K : Contract) (width : Nat)
    (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256) (base exponent : String)
    (scope : ElabScope) (names : ECtx) (counter : Nat) (memo : CallMemo) :
    hoistWith K (elabRecCore K ())
        (.call (tyName .int width) [.binop .powW (.name base) (.name exponent)])
        scope (names, counter) memo =
      (match Semantics.lookupBy (tyName .int width) K.enums with
      | some members => enumCapture K members.length (.binop .powW (.name base) (.name exponent))
      | none => castCapture K (tyName .int width) (.binop .powW (.name base) (.name exponent)))
        scope (names, counter) memo := by
  rw [hoist_signed_conversion_arm K width valid]
  have run (f : ElabM (SProg K × RawExpr))
      (g : RawExpr → ElabM (SProg K × RawExpr)) :
      (do let (P, v) ← f
          let (Q, r) ← g v
          pure (P ++ Q, r) : ElabM (SProg K × RawExpr)) scope (names, counter) memo = (do
        let (((P, v), st), m) ← f scope (names, counter) memo
        let (((Q, r), st'), m') ← g v scope st m
        pure (((P ++ Q, r), st'), m')) := rfl
  have run_leaf (f : ElabM (SProg K × RawExpr))
      (g : RawExpr → ElabM (SProg K × RawExpr)) (v : RawExpr)
      (hf : f scope (names, counter) memo = .ok ((([], v), (names, counter)), memo)) :
      (do let (P, v) ← f
          let (Q, r) ← g v
          pure (P ++ Q, r) : ElabM (SProg K × RawExpr)) scope (names, counter) memo =
        g v scope (names, counter) memo := by
    rw [run, hf]
    change (g v scope (names, counter) memo >>= pure) = _
    rw [bind_pure]
  cases Semantics.lookupBy (tyName .int width) K.enums with
  | none =>
    exact run_leaf _ (castCapture K (tyName .int width)) _
      (hoist_wrapping_local_power K names base exponent scope counter memo)
  | some members =>
    exact run_leaf _ (enumCapture K members.length) _
      (hoist_wrapping_local_power K names base exponent scope counter memo)

private theorem narrow_signed_power_metadata [FreshNames] (K : Contract) (names : ECtx)
    (base exponent : String) (width : Nat) (rows : List (String × Nat))
    (rawBase : Semantics.lookupBy base names = some (.val .int width rows)) :
    narrowPure K true names (.binop .powW (.name base) (.name exponent)) =
      .ok (.call (tyName .int width)
        [.binop .powW (.call "uint" [.name base]) (.name exponent)]) := by
  have typed : intTyOf K names (.binop .powW (.name base) (.name exponent)) =
      some (.int, width) :=
    UncheckedQuotRemProducerV2.raw_name_type K names base .int width rows rawBase
  simp [narrowPure, narrowWrapNode, typed, RawExpr.litVal?,
    pure, Except.pure, bind, Except.bind]

private theorem bytes_power_names [FreshNames] (K : Contract) (names : ECtx)
    (destination base exponent : String) :
    bytesStmt K names (.assign (.name destination) (.binop .powW (.name base) (.name exponent))) =
      .ok (.assign (.name destination) (.binop .powW (.name base) (.name exponent))) := by
  simp only [bytesStmt, RawStmt.mapExprsM, bytesPure_binop, bytesPure_other]
  change (do
    let r ← toBytesAt? K names (bytesOf? K names (.name destination))
      (.binop .powW (.name base) (.name exponent)) (.binop .powW (.name base) (.name exponent))
    pure (RawStmt.assign (.name destination) r)) = _
  cases bytesOf? K names (.name destination) <;> rfl

/-- The actual transparent statement body preprocesses local signed wrapping
power to its generated two-conversion tree, retaining the entire post-hoist
continuation. No hoist result, shape success or emitted program is assumed. -/
theorem preprocess_signed_power [FreshNames] (C : Contract) (rc : ElabRec C) (Γ : ECtx) (d a b : String) (m n bits : Nat)
    (rd ra rb : List (String × Nat))
    (k : Nat) (sc : ElabScope) (memo : CallMemo)
    (unc : sc.unchecked = true)
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra))
    (hb : Semantics.lookupBy b Γ = some (.val .uint bits rb)) :
    elabStmtPWith C rc (.assign (.name d) (.binop .powW (.name a) (.name b))) sc (Γ, k) memo =
      (do
        let (P, s) ← rc.hoistStmt (.assign (.name d)
          (.call (tyName .int n) [.binop .powW (.call "uint" [.name a]) (.name b)]))
        let Γ' ← ctx
        match s with
        | .declStorage T _ (some e) | .declMemory T _ (some e) =>
          ElabM.lift (shapeCheck C Γ' (← ElabM.lift (elabTyW C T)).2 e)
        | .assign l r =>
          if (widthPath? C Γ' l).any (fun (entry : List (String × Nat) × String × Ty) =>
              match entry with | (_,_,t) => t matches .ref _) then
            match synth C Γ'.toNCtx l with
            | .ok (.path (.ref _) (.loc _)) => ElabM.lift (storageCopyShape C Γ' (placeShape C Γ' l) r)
            | _ => ElabM.lift (shapeCheck C Γ' (placeShape C Γ' l) r)
        | _ => pure ()
        let P ← pure (P ++ (← rc.elabStmt1 s))
        match s with
        | .declStorage T x _ | .declMemory T x _ | .declStoragePush T x _ =>
          declareShape x (← ElabM.lift (elabTyW C T)).2
        | _ => pure ()
        pure P) sc (Γ, k) memo := by
  let raw := RawStmt.assign (.name d)
    (.binop .powW (.name a) (.name b))
  have fuel (e : RawExpr) : ∃ q, RawExpr.mapMSlack + e.fuel = (q + 1) + 1 := by
    refine ⟨RawExpr.mapMSlack + e.fuel - 2, ?_⟩
    unfold RawExpr.mapMSlack
    omega
  have on (fs : List (Name × FunDecl)) (x : String) :
      RawExpr.orderNamed fs (.name x) = .ok (.name x) := by
    unfold RawExpr.orderNamed RawExpr.mapM
    obtain ⟨q, hq⟩ := fuel (.name x)
    rw [hq]; rfl
  have ou (fs : List (Name × FunDecl)) :
      RawExpr.orderNamed fs (.binop .powW (.name a) (.name b)) = .ok (.binop .powW (.name a) (.name b)) := by
    unfold RawExpr.orderNamed RawExpr.mapM
    obtain ⟨q,hq⟩ := fuel (.binop .powW (.name a) (.name b))
    rw [hq]; rfl
  have ordered (fs : List (Name × FunDecl)) : raw.mapExprsM (RawExpr.orderNamed fs) = .ok raw := by
    simp only [raw, RawStmt.mapExprsM, on, ou]
    rfl
  have functions : raw.mapExprsM (fnPure C Γ) = .ok raw := by
    simp [raw, RawStmt.mapExprsM, fnPure_binop, fnPure_other]
    rfl
  have bytes : bytesStmt C Γ raw = .ok raw := bytes_power_names C Γ d a b
  let rewritten := RawStmt.assign (.name d)
    (.call (tyName .int n) [.binop .powW (.call "uint" [.name a]) (.name b)])
  have narrowed : raw.mapExprsM (narrowPure C sc.unchecked Γ) = .ok rewritten := by
    simp only [raw,rewritten,RawStmt.mapExprsM,unc,narrowPure_other,
      narrow_signed_power_metadata C Γ a b n ra ha,pure_bind]
    rfl
  have wp (x : String) (v : Nat) (rs : List (String × Nat))
      (hx : Semantics.lookupBy x Γ = some (.val .int v rs)) :
      widthPath? C Γ (.name x) = none := by simp [widthPath?, hx]
  have wd := wp d m rd hd
  have ua : narrowWhole C Γ (.name a) = false := by simp [narrowWhole, placeShape, wp a n ra ha]
  have wb : widthPath? C Γ (.name b) = none := by simp [widthPath?, hb]
  have ub : narrowWhole C Γ (.name b) = false := by simp [narrowWhole, placeShape, wb]
  have ud : narrowWhole C Γ (.name d) = false := by simp [narrowWhole, placeShape, wd]
  have read_run {α : Type} (f : ElabScope → ElabM α) :
      ((read : ElabM ElabScope) >>= f) sc (Γ, k) memo = f sc sc (Γ, k) memo := rfl
  have ctx_run {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) sc (Γ, k) memo = f Γ sc (Γ, k) memo := rfl
  have lift_ok {α : Type} (x : α) : ElabM.lift (.ok x) = (pure x : ElabM α) := rfl
  change elabStmtPWith C rc raw sc (Γ, k) memo = _
  unfold elabStmtPWith
  simp only [raw, pure_bind, Bool.false_eq_true, ↓reduceIte]
  dsimp only [raw] at ordered functions bytes narrowed
  simp only [read_run, ordered, lift_ok, pure_bind]
  simp only [read_run, ctx_run, pure_bind, functions, bytes, lift_ok, ite_self]
  simp only [Bool.false_eq_true, ↓reduceIte, ctx_run, wd, Option.any]
  simp only [RawStmt.exprs, List.map_cons, List.map_nil, List.forIn_cons,
    List.forIn_nil, Bool.false_eq_true, ↓reduceIte, narrowWholeUse?_name,
    narrowWholeUse?_binop, ud, ua, ub, Option.orElse, pure_bind,
    read_run, ctx_run, narrowed, lift_ok, bind_pure_comp]
  apply congrArg (fun action : ElabM (SProg C) => action sc (Γ,k) memo)
  apply congrArg (fun f => rc.hoistStmt rewritten >>= f)
  funext out
  rcases out with ⟨P,s⟩
  apply congrArg (fun f => ctx >>= f)
  funext next
  cases s <;> try rfl
  case assign l r =>
    dsimp only
    cases h : widthPath? C next l with
    | none => rfl
    | some row =>
      rcases row with ⟨rows,key,t⟩
      cases t <;> try rfl
      case ref R =>
        cases hs : synth C next.toNCtx l with
        | error e => rfl
        | ok e =>
          cases e <;> try rfl
          case path t path =>
            cases t <;> try rfl
            case ref R => cases path <;> rfl
  case declStorage T x init => cases init <;> rfl
  case declMemory T x init => cases init <;> rfl

/-- The actual public list entry hands this explicit region to its sole
public statement call, preserving both elaboration state layers. -/
theorem entry_raw [FreshNames] (K : Contract) (destination base exponent : String)
    (scope : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    Solidity.elabStmtsP K (raw destination base exponent) scope st memo =
      Solidity.elabStmtP K (.unchecked
        [.assign (.name destination) (.binop .pow (.name base) (.name exponent))])
        scope st memo := by
  simp only [raw, Solidity.elabStmtsP_cons, Solidity.elabStmtsP_nil, pure_bind,
    List.append_nil, bind_pure]

private theorem branch_single_run [FreshNames] (K : Contract)
    (stmt : RawStmt → ElabM (SProg K)) (s : RawStmt)
    (scope : ElabScope) (names : ECtx) (counter : Nat) (memo : CallMemo) :
    elabBranchWith K stmt [s] scope (names, counter) memo =
      (stmt s {scope with top := false} (names, counter) memo).map
        (fun ((code, st), m) => ((code, (names, st.2)), m)) := by
  have single : elabStmtsPWith K stmt [s] = stmt s := by
    simp only [elabStmtsPWith, pure_bind, List.append_nil, bind_pure]
  rw [elabBranchWith, single]
  change (do
    let ((code, st), m) ← stmt s {scope with top := false} (names, counter) memo
    pure ((code, (names, st.2)), m)) = _
  cases h : stmt s {scope with top := false} (names, counter) memo with
  | error err => rfl
  | ok out => rcases out with ⟨⟨code, after, next⟩, m⟩; rfl

/-- Actual unchecked-arm dispatch, retaining the supplied branch callback
and every scope field except the unchecked flag. -/
theorem unchecked_power_branch [FreshNames] (K : Contract) (rc : ElabRec K)
    (destination base exponent : String) (scope : ElabScope) (names : ECtx)
    (counter : Nat) (memo : CallMemo) :
    elabStmt1With K rc (.unchecked
      [.assign (.name destination) (.binop .pow (.name base) (.name exponent))])
      scope (names, counter) memo =
    rc.elabBranch [.assign (.name destination) (.binop .powW (.name base) (.name exponent))]
      {scope with unchecked := true} (names, counter) memo := by
  change (do
    let body ← ElabM.lift (uncheckStmts
      [.assign (.name destination) (.binop .pow (.name base) (.name exponent))])
    withReader (fun (sc : ElabScope) => {sc with unchecked := true})
      (rc.elabBranch body) : ElabM (SProg K)) scope (names, counter) memo = _
  rw [uncheck_assignment]
  rfl

/-- The transparent unchecked arm with the actual public callback record
respells power and restores caller locals on success. The body's counter and
memo are retained; all errors propagate. Its public statement call stays explicit. -/
theorem unchecked_power_arm [FreshNames] (K : Contract)
    (destination base exponent : String) (scope : ElabScope) (names : ECtx)
    (counter : Nat) (memo : CallMemo) :
    elabStmt1With K (elabRecCore K ()) (.unchecked
      [.assign (.name destination) (.binop .pow (.name base) (.name exponent))])
      scope (names, counter) memo =
    (Solidity.elabStmtP K
      (.assign (.name destination) (.binop .powW (.name base) (.name exponent)))
      {scope with unchecked := true, top := false} (names, counter) memo).map
      (fun ((code, st), m) => ((code, (names, st.2)), m)) := by
  rw [unchecked_power_branch]
  change elabBranchWith K (Solidity.elabStmtP K)
    [.assign (.name destination) (.binop .powW (.name base) (.name exponent))]
    {scope with unchecked := true} (names, counter) memo = _
  exact branch_single_run K _ _ _ _ _ _

private theorem signed_readback_eval {K : Contract} {Γ : Ctx} (state : State K Γ)
    (width : Nat) (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (word : Val K Γ .uint) :
    (PowerCaptureTransport.signedReadback width word).evalT state =
      (word.evalT state).map (fun value =>
        integerValue (SignedWidthCasts.ty width valid)
          ((SignedWidthCasts.ty width valid).wrap value.val)
          ((SignedWidthCasts.ty width valid).wrap_mem value.val)) := by
  cases evaluated : word.evalT state with
  | error halt =>
    by_cases narrow : width < 256 <;>
      simp only [PowerCaptureTransport.signedReadback, narrow, ↓reduceDIte,
        Val.evalT, evaluated, bind, Except.bind, Except.map]
  | ok value =>
    have bounds : Source.IntTy.u256.lo ≤ value.val ∧ value.val ≤ Source.IntTy.u256.hi := by
      have range : 0 ≤ value.val ∧ value.val < Semantics.uintBound :=
        of_decide_eq_true value.property
      change 0 ≤ value.val ∧ value.val ≤ Semantics.uintBound - 1
      omega
    have read : word.evalT state = .ok (integerValue .u256 value.val bounds) := evaluated
    exact PowerCaptureTransport.signedReadback_run state width valid word value.val bounds read

/-- The actual signed-readback checker followed by evaluation wraps the actual
word-power result at every supported signed width and propagates its exact halt.
No successful evaluation, emitted program or Source-slot agreement is assumed. -/
theorem signed_power_check_eval [FreshNames] (K : Contract) (names : NCtx)
    (base exponent : String) (width : Nat)
    (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (input power : Idx names.ctx (.val .uint))
    (baseType : names.lookupTy (Var.ofName base) = some (.val .uint))
    (baseIndex : names.idx (Var.ofName base) (.val .uint) = .ok input)
    (exponentType : names.lookupTy (Var.ofName exponent) = some (.val .uint))
    (exponentIndex : names.idx (Var.ofName exponent) (.val .uint) = .ok power)
    (state : State K names.ctx) :
    (check K names .int (signedAt width (.binop .powW (.name base) (.name exponent)))).map
      (fun value => value.evalT state) =
      .ok (((Val.binop .powW rfl rfl (.simple (.local input))
        (.simple (.local power))).evalT state).map (fun value =>
          integerValue (SignedWidthCasts.ty width valid)
            ((SignedWidthCasts.ty width valid).wrap value.val)
            ((SignedWidthCasts.ty width valid).wrap_mem value.val))) := by
  rw [signed_power_check K names base exponent width input power
    baseType baseIndex exponentType exponentIndex]
  exact congrArg Except.ok (signed_readback_eval state width valid _)

/-- Actual checking of unsigned power after width preprocessing selects the
existing TypedPower value at every supported width. Intrinsic operand slots may
alias; Source-to-slot correspondence is a separate obligation. -/
theorem unsigned_power_check [FreshNames] (K : Contract) (names : NCtx)
    (width : Nat) (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (base exponent : String) (input power : Idx names.ctx (.val .uint))
    (baseType : names.lookupTy (Var.ofName base) = some (.val .uint))
    (baseIndex : names.idx (Var.ofName base) (.val .uint) = .ok input)
    (exponentType : names.lookupTy (Var.ofName exponent) = some (.val .uint))
    (exponentIndex : names.idx (Var.ofName exponent) (.val .uint) = .ok power) :
    check K names .uint (if 256 ≤ width then .binop .powW (.name base) (.name exponent)
      else .binop .mod (.binop .powW (.name base) (.name exponent)) (.num (2^width))) =
      .ok (TypedPower.value (UnsignedNarrowing.ty width valid)
        (.simple (.local input)) (.simple (.local power))) := by
  have checked := word_power_checks K names base exponent input power
    baseType baseIndex exponentType exponentIndex
  change check K names .uint _ = .ok (UnsignedCasts.castValue width
    (.binop .powW rfl rfl (.simple (.local input)) (.simple (.local power))))
  by_cases narrow : width < 256
  · have hs := UncheckedQuotRemProducerV2.synth_uint_literal_op K names .mod
      (.binop .powW (.name base) (.name exponent)) _ (2^width)
      (UnsignedNarrowing.modulus_range width narrow) rfl (Or.inr (Or.inl rfl))
      rfl rfl checked.1 checked.2
    have hc := UncheckedQuotRemProducerV2.check_binary_value K names .uint .mod
      (.binop .powW (.name base) (.name exponent)) (.num (2^width)) _ rfl rfl hs
    simpa only [show ¬256 ≤ width by omega, ↓reduceIte,
      UnsignedCasts.castValue, narrow, ↓reduceDIte] using hc
  · simpa only [show 256 ≤ width by omega, ↓reduceIte,
      UnsignedCasts.castValue, narrow, ↓reduceDIte] using checked.2

/-- Actual unsigned power preprocessing and checking compose without assuming
either output. Raw base metadata and parsed intrinsic lookup are kept distinct. -/
theorem unsigned_power_preprocess_check [FreshNames] (K : Contract) (names : ECtx)
    (width : Nat) (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (rows : List (String × Nat)) (base exponent : String)
    (rawBase : Semantics.lookupBy base names = some (.val .uint width rows))
    (input power : Idx names.toNCtx.ctx (.val .uint))
    (baseType : names.toNCtx.lookupTy (Var.ofName base) = some (.val .uint))
    (baseIndex : names.toNCtx.idx (Var.ofName base) (.val .uint) = .ok input)
    (exponentType : names.toNCtx.lookupTy (Var.ofName exponent) = some (.val .uint))
    (exponentIndex : names.toNCtx.idx (Var.ofName exponent) (.val .uint) = .ok power) :
    (narrowPure K true names (.binop .powW (.name base) (.name exponent)) >>=
      check K names.toNCtx .uint) =
      .ok (TypedPower.value (UnsignedNarrowing.ty width valid)
        (.simple (.local input)) (.simple (.local power))) := by
  have typed : intTyOf K names (.binop .powW (.name base) (.name exponent)) =
      some (.uint, width) :=
    UncheckedQuotRemProducerV2.raw_name_type K names base .uint width rows rawBase
  have narrowed : narrowPure K true names (.binop .powW (.name base) (.name exponent)) =
      .ok (if 256 ≤ width then .binop .powW (.name base) (.name exponent)
        else .binop .mod (.binop .powW (.name base) (.name exponent)) (.num (2^width))) := by
    by_cases wide : 256 ≤ width <;>
      simp [narrowPure, narrowWrapNode, typed, wide,
        pure, Except.pure, bind, Except.bind]
  rw [narrowed]
  exact unsigned_power_check K names.toNCtx width valid base exponent input power
    baseType baseIndex exponentType exponentIndex

/-- Actual signed-readback checking evaluates the captured word's power to its
signed representative at every supported result and exponent width. Operand reads
identify actual intrinsic slots; no power-success or Source-slot equality is assumed. -/
theorem signed_power_check_result [FreshNames] {E : Source.Env}
    (G : Source.Glob E) (F : Source.Fr) (st : Source.St E)
    (K : Contract) (names : NCtx) (base exponent : String)
    (width : Nat) (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (bits : Nat) (exponentValid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (input power : Idx names.ctx (.val .uint))
    (baseType : names.lookupTy (Var.ofName base) = some (.val .uint))
    (baseIndex : names.idx (Var.ofName base) (.val .uint) = .ok input)
    (exponentType : names.lookupTy (Var.ofName exponent) = some (.val .uint))
    (exponentIndex : names.idx (Var.ofName exponent) (.val .uint) = .ok power)
    (state : State K names.ctx) (x y : Int)
    (hx : Source.IntTy.u256.lo ≤ x ∧ x ≤ Source.IntTy.u256.hi)
    (hy : (UnsignedNarrowing.ty bits exponentValid).lo ≤ y ∧
      y ≤ (UnsignedNarrowing.ty bits exponentValid).hi)
    (readBase : TEnv.get input state.env = integerValue .u256 x hx)
    (readExponent : TEnv.get power state.env =
      integerValue (UnsignedNarrowing.ty bits exponentValid) y hy) :
    (check K names .int (signedAt width (.binop .powW (.name base) (.name exponent)))).map
      (fun value => value.evalT state) =
      .ok (.ok (integerValue (SignedWidthCasts.ty width valid)
        ((SignedWidthCasts.ty width valid).wrap (x^y.toNat))
        ((SignedWidthCasts.ty width valid).wrap_mem (x^y.toNat)))) := by
  let operands : Source.EMState E [.int .u256, .int (UnsignedNarrowing.ty bits exponentValid)] :=
    (.cons (.int x hx) (.cons (.int y hy) .nil), st)
  have arithmetic := (TypedPower.transport G F 0 operands state .u256 bits exponentValid
    .here (.there .here) input power x y hx hy rfl rfl readBase readExponent).2.1
  change (Val.binop .powW rfl rfl (.simple (.local input))
    (.simple (.local power))).evalT state =
      .ok (integerValue .u256 (Source.IntTy.u256.wrap (x^y.toNat))
        (Source.IntTy.u256.wrap_mem (x^y.toNat))) at arithmetic
  have wrapped : (SignedWidthCasts.ty width valid).wrap
      (Source.IntTy.u256.wrap (x^y.toNat)) =
      (SignedWidthCasts.ty width valid).wrap (x^y.toNat) := by
    rw [SignedWidthCasts.wrap_eq, SignedWidthCasts.wrap_eq]
    have residue : Source.IntTy.u256.wrap (x^y.toNat) % ((2^width : Nat) : Int) =
        (x^y.toNat) % ((2^width : Nat) : Int) :=
      UnsignedNarrowing.word_then_narrow width valid.2.2 _
    rw [residue]
  rw [signed_power_check_eval K names base exponent width valid input power
    baseType baseIndex exponentType exponentIndex, arithmetic]
  exact congrArg Except.ok (congrArg Except.ok (Subtype.ext wrapped))

open UncheckedQuotRemProducerV2 in
/-- After a word capture, actual signed-readback checking evaluates either the
new head as exponent or the shifted caller slot, according to parsed-name lookup.
Both branches remain supported; this does not assert public capture selection. -/
theorem signed_readback_after_word [FreshNames] {E : Source.Env}
    (G : Source.Glob E) (F : Source.Fr) (st : Source.St E)
    (K : Contract) (names : ECtx) (exponent : String) (counter width bits : Nat)
    (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (exponentValid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (power : Idx names.toNCtx.ctx (.val .uint))
    (exponentType : names.toNCtx.lookupTy (Var.ofName exponent) = some (.val .uint))
    (exponentIndex : names.toNCtx.idx (Var.ofName exponent) (.val .uint) = .ok power)
    (state : State K names.toNCtx.ctx) (word y : Int)
    (hw : Source.IntTy.u256.lo ≤ word ∧ word ≤ Source.IntTy.u256.hi)
    (hy : (UnsignedNarrowing.ty bits exponentValid).lo ≤ y ∧
      y ≤ (UnsignedNarrowing.ty bits exponentValid).hi)
    (readExponent : TEnv.get power state.env =
      integerValue (UnsignedNarrowing.ty bits exponentValid) y hy) :
    let name := toString (Var.fresh "se" counter)
    let after : ECtx := (name, .val .uint 256) :: names
    let reached : State K after.toNCtx.ctx := state.push (t := .val .uint)
      (integerValue .u256 word hw)
    let selected := if Var.ofName name = Var.ofName exponent then word else y
    (check K after.toNCtx .int
      (signedAt width (.binop .powW (.name name) (.name exponent)))).map
      (fun value => value.evalT reached) =
      .ok (.ok (integerValue (SignedWidthCasts.ty width valid)
        ((SignedWidthCasts.ty width valid).wrap (word^selected.toNat))
        ((SignedWidthCasts.ty width valid).wrap_mem (word^selected.toNat)))) := by
  dsimp only
  let name := toString (Var.fresh "se" counter)
  have baseType : (ECtx.toNCtx ((name, .val .uint 256) :: names)).lookupTy
      (Var.ofName name) = some (.val .uint) := by
    rw [scalar_capture_lookup]
    simp only [↓reduceIte]
  have exponentType' : (ECtx.toNCtx ((name, .val .uint 256) :: names)).lookupTy
      (Var.ofName exponent) = some (.val .uint) := by
    rw [scalar_capture_lookup, exponentType]
    split <;> rfl
  by_cases same : Var.ofName name = Var.ofName exponent
  · dsimp only [name] at same
    simp only [same, ↓reduceIte]
    exact signed_power_check_result G F st K
      (ECtx.toNCtx ((name, .val .uint 256) :: names)) name exponent width valid 256 (by decide)
      .here .here baseType (scalar_capture_idx_same names name name .uint 256 rfl)
      exponentType' (scalar_capture_idx_same names name exponent .uint 256 same)
      _ word word hw hw rfl rfl
  · dsimp only [name] at same
    have shifted : (ECtx.toNCtx ((name, .val .uint 256) :: names)).idx
        (Var.ofName exponent) (.val .uint) = .ok (.there power) := by
      rw [scalar_capture_idx_ne names name exponent .uint .uint 256 same, exponentIndex]
      rfl
    simp only [same, ↓reduceIte]
    exact signed_power_check_result G F st K
      (ECtx.toNCtx ((name, .val .uint 256) :: names)) name exponent width valid bits exponentValid
      .here (.there power) baseType (scalar_capture_idx_same names name name .uint 256 rfl)
      exponentType' shifted _ word y hw hy rfl readExponent

end Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerPower
