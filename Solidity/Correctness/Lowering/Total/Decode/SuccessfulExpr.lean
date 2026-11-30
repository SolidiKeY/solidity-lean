import Solidity.Correctness.Lowering.Total.Decode.Calls
import Solidity.Correctness.Lowering.Total.ArgumentInference.Scalar
import Solidity.Source.ValueProgress
import Solidity.Syntax.Elab.CallMeasure
import Solidity.Correctness.Lowering.Total.Versions.Self

/-!
One-step facts for the actual Source inference procedure. Child equations are
explicit local obligations, not a completeness assumption for producer inputs.
The successful-producer composition must discharge them at the required fuel.
-/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr

open Source (Syn STy Ctx Typed LVal)

variable {Γ : Source.Ctx} {n : Nat} {a : Syn .expr} {τ : STy}
/-- Prefix increment reads a numeric lvalue at the recursive fuel. -/
theorem inferN_preInc {l : LVal Γ a τ}
    (h : LVal.inferN n Γ a = some ⟨τ, l⟩) (hn : τ.isNumeric = true) :
    Typed.inferN (n + 1) Γ (.unaryPrefix .inc a) =
      some ⟨τ, .incDec (Or.inl rfl) l hn⟩ :=
  show (LVal.inferN n Γ a >>= _) = _ from by simp [h, hn]
/-- Prefix decrement uses the same lvalue admission check. -/
theorem inferN_preDec {l : LVal Γ a τ}
    (h : LVal.inferN n Γ a = some ⟨τ, l⟩) (hn : τ.isNumeric = true) :
    Typed.inferN (n + 1) Γ (.unaryPrefix .dec a) =
      some ⟨τ, .incDec (Or.inr rfl) l hn⟩ :=
  show (LVal.inferN n Γ a >>= _) = _ from by simp [h, hn]
/-- Both suffix operations preserve the inferred numeric lvalue type. -/
theorem inferN_suffix (op : Source.SuffixOp) {l : LVal Γ a τ}
    (h : LVal.inferN n Γ a = some ⟨τ, l⟩) (hn : τ.isNumeric = true) :
    Typed.inferN (n + 1) Γ (.unarySuffix op a) =
      some ⟨τ, .incDecSuffix l hn⟩ :=
  show (LVal.inferN n Γ a >>= _) = _ from by simp [h, hn]
/-- A nonnumeric lvalue is refused, even if lvalue inference succeeds. -/
theorem inferN_suffix_refused (op : Source.SuffixOp) {l : LVal Γ a τ}
    (h : LVal.inferN n Γ a = some ⟨τ, l⟩) (hn : τ.isNumeric = false) :
    Typed.inferN (n + 1) Γ (.unarySuffix op a) = none :=
  show (LVal.inferN n Γ a >>= _) = _ from by simp [h, hn]
/-- Deletion retains both Source refusal guards. -/
theorem inferN_delete {l : LVal Γ a τ}
    (h : LVal.inferN n Γ a = some ⟨τ, l⟩)
    (hm : τ.isMapping = false) (hp : Γ.deleteRefused τ a = false) :
    Typed.inferN (n + 1) Γ (.unaryPrefix .delete a) =
      some ⟨_, .delete l hm hp⟩ :=
  show (LVal.inferN n Γ a >>= _) = _ from by simp [h, hm, hp]
/-- Assignment retains conversion and local-reference refusal checks. -/
theorem inferN_assign {b : Syn .expr} {σ : STy} {l : LVal Γ a τ} {d : Typed Γ b σ}
    (hl : LVal.inferN n Γ a = some ⟨τ, l⟩)
    (hr : Typed.inferN n Γ b = some ⟨σ, d⟩)
    (hi : σ.implicit Γ.isBase Γ.mapFree τ = true) (hm : Γ.assignRefused τ a = false) :
    Typed.inferN (n + 1) Γ (.assign .assign a b) = some ⟨τ, .assign l d hi hm⟩ :=
  show (LVal.inferN n Γ a >>= _) = _ from by simp [hl, hr, hi, hm]
/-- Copy assignment is reached only after implicit conversion fails. -/
theorem inferN_assignCopy {b : Syn .expr} {σ : STy} {l : LVal Γ a τ} {d : Typed Γ b σ}
    (hl : LVal.inferN n Γ a = some ⟨τ, l⟩)
    (hr : Typed.inferN n Γ b = some ⟨σ, d⟩)
    (hi : σ.implicit Γ.isBase Γ.mapFree τ = false)
    (hc : σ.copiesTo τ = true) (hn : Γ.namesLocal a = false) :
    Typed.inferN (n + 1) Γ (.assign .assign a b) = some ⟨τ, .assignCopy l d hc hn⟩ :=
  show (LVal.inferN n Γ a >>= _) = _ from by simp [hl, hr, hi, hc, hn]
/-- Every compound operator uses the existing operator-specific fit check. -/
theorem inferN_compound {b : Syn .expr} {σ : STy} {l : LVal Γ a τ} {d : Typed Γ b σ}
    (op : Source.AssignOp) (ho : op ≠ .assign)
    (hl : LVal.inferN n Γ a = some ⟨τ, l⟩)
    (hr : Typed.inferN n Γ b = some ⟨σ, d⟩)
    (hf : op.fits Γ.isBase Γ.mapFree σ τ = true) :
    Typed.inferN (n + 1) Γ (.assign op a b) = some ⟨τ, .compound l d hf⟩ := by
  cases op <;> first | exact False.elim (ho rfl) |
    (change (LVal.inferN n Γ a >>= _) = _; simp [hl, hr, hf])
/-- Array reads retain index-type and static-bound checks at every location. -/
theorem inferN_indexArray {i : Syn .expr} {l : Source.DataLoc} {len : Option Nat} {σ : STy}
    {da : Typed Γ a (.array l τ len)} {di : Typed Γ i σ}
    (ha : Typed.inferN n Γ a = some ⟨.array l τ len, da⟩)
    (hi : Typed.inferN n Γ i = some ⟨σ, di⟩)
    (hk : σ.isIndex = true) (hb : Source.inBounds σ len = true) :
    Typed.inferN (n + 1) Γ (.index a (.some i)) = some ⟨τ, .indexArray da di hk hb⟩ :=
  show (Typed.inferN n Γ a >>= _) = _ from by simp [ha, hi, hk, hb]
/-- Mapping reads retain the declared key-conversion check. -/
theorem inferN_indexMapping {i : Syn .expr} {κ σ : STy}
    {da : Typed Γ a (.mapping κ τ)} {di : Typed Γ i σ}
    (ha : Typed.inferN n Γ a = some ⟨.mapping κ τ, da⟩)
    (hi : Typed.inferN n Γ i = some ⟨σ, di⟩)
    (hk : σ.implicit Γ.isBase Γ.mapFree κ = true) :
    Typed.inferN (n + 1) Γ (.index a (.some i)) = some ⟨τ, .indexMapping da di hk⟩ := by show (Typed.inferN n Γ a >>= _) = _; simp [ha, hi, hk]
/-- Dynamic and fixed bytes retain index-type and static-bound checks. -/
theorem inferN_indexBytes {i : Syn .expr} {σ : STy} {da : Typed Γ a τ} {di : Typed Γ i σ}
    (ha : Typed.inferN n Γ a = some ⟨τ, da⟩)
    (hi : Typed.inferN n Γ i = some ⟨σ, di⟩)
    (hb : (match (generalizing := false) τ with | .bytes _ => true | .fixedBytes _ _ => true | _ => false) = true)
    (hk : σ.isIndex = true)
    (hr : Source.inBounds σ (match (generalizing := false) τ with | .fixedBytes k _ => some k | _ => none) = true) :
    Typed.inferN (n + 1) Γ (.index a (.some i)) =
      some ⟨.fixedBytes 1 (by decide), .indexBytes da hb di hk hr⟩ :=
  show (Typed.inferN n Γ a >>= _) = _ from by cases τ <;> dsimp at hb hr <;> cases hb <;> simp [ha, hi, hk, hr]
/-- Inline arrays keep the inferred common type and all element-fit checks. -/
theorem inferN_inlineArray {xs : Syn (.list .expr)} {τs : List STy} {σ : STy}
    {d : Typed Γ a τ} {ds : Source.TypedArgs Γ xs τs}
    (ha : Typed.inferN n Γ a = some ⟨τ, d⟩)
    (hs : Source.TypedArgs.inferN n Γ xs = some ⟨τs, ds⟩)
    (hc : STy.commonOf Γ.isBase Γ.mapFree τ τs = some σ)
    (hw : σ.oneWord = true)
    (hf : Source.argsFit Γ.isBase Γ.mapFree (τ :: τs)
      (List.replicate (τs.length + 1) σ) = true) :
    Typed.inferN (n + 1) Γ (.inlineArray a xs) =
      some ⟨_, .inlineArray d ds hc hw hf⟩ :=
  show (Typed.inferN n Γ a >>= _) = _ from by simp only [ha, hs, Option.bind_eq_bind, Option.bind_some]; split <;> rename_i h <;> have he := h.symm.trans hc <;> cases he <;> simp_all
/-- Allocation checks the decoded memory type before inferring its size. -/
theorem inferN_newArray {t : Syn .typeName} {σ : STy} {d : Typed Γ a σ}
    (ht : t.ty Γ.env Γ.scope .memory = some τ) (hn : τ.newable = true)
    (ha : Typed.inferN n Γ a = some ⟨σ, d⟩) (hi : σ.isIndex = true) :
    Typed.inferN (n + 1) Γ (.call (.new t) (.positional (.cons a .nil))) =
      some ⟨τ, .newArray ht hn d hi⟩ :=
  show (match ht' : t.ty Γ.env Γ.scope .memory with | some ρ => _ | none => none) = _ from by split <;> rename_i h <;> have he := h.symm.trans ht <;> cases he <;> simp_all
/-- Nonempty tuple tails use their inferred slot types, preserving mobility. -/
theorem inferN_tuple {b : Syn (.opt .expr)} {bs : Syn (.list (.opt .expr))}
    {σ : STy} {σs : List STy} {d : Typed Γ a τ}
    {ds : Source.TypedSlots Γ (.cons b bs) (σ :: σs)}
    (ha : Typed.inferN n Γ a = some ⟨τ, d⟩)
    (hs : Source.TypedSlots.inferN n Γ (.cons b bs) = some ⟨σ :: σs, ds⟩) :
    Typed.inferN (n + 1) Γ (.tuple (.some a) (.cons b bs)) =
      some ⟨_, .tuple d ds (List.cons_ne_nil σ σs)⟩ :=
  show (Typed.inferN n Γ a >>= _) = _ from by simp [ha, hs]
/-- Builtin environment-member dispatch retains its admission and msg.value context checks. These are resolution facts, not an inference assumption. -/
theorem tryMagic_of {g m feature : String} {b : Source.Builtin}
    (hr : Γ.resolve g = some (.builtin b))
    (hs : b.memberStatus m = some (.admitted feature)) (ht : b.memberTy m = some τ)
    (hv : (b == .msg && m == "value" && !Γ.msgValue) = false) :
    Source.tryMagic Γ g m = some ⟨τ, .magic hr hs ht hv⟩ := by
  unfold Source.tryMagic; split <;> grind
/-- The actual expression inference procedure takes the admitted magic-member branch before trying ordinary member access. -/
theorem inferN_magic {g m feature : String} {b : Source.Builtin}
    (hr : Γ.resolve g = some (.builtin b))
    (hs : b.memberStatus m = some (.admitted feature)) (ht : b.memberTy m = some τ)
    (hv : (b == .msg && m == "value" && !Γ.msgValue) = false) :
    Typed.inferN (n + 1) Γ (.member (.ident g) m) = some ⟨τ, .magic hr hs ht hv⟩ :=
  show (Source.tryMagic Γ g m).orElse _ = _ from by rw [tryMagic_of hr hs ht hv]; rfl
/-- A pushed binding is inferred at its type, before older locals or builtins. -/
theorem inferN_push (x : String) :
    ∃ d, Typed.inferN (n + 1) (Γ.push x τ) (.ident x) = some ⟨τ, d⟩ :=
  ⟨_, ArgumentInference.inferN_loc (i := 0) (by simp only [Ctx.resolve, Ctx.push, List.map_cons, Source.Env.resolve, List.idxOf?_cons, beq_self_eq_true, ↓reduceIte]) rfl⟩
/-- State reads use actual singleton declaration resolution and the declaration's variable type. -/
theorem inferN_state {x d} (hr : Γ.resolve x = some (.decls [d]))
    (ht : d.varTy Γ.env = some τ) :
    Typed.inferN (n + 1) Γ (.ident x) = some ⟨τ, .state hr ht⟩ :=
  show Option.orElse none _ = _ from by simp only [Option.orElse]; split <;> grind
/-- `this` inference uses actual builtin resolution and the current scope. -/
theorem inferN_this {c : String} (hr : Γ.resolve "this" = some (.builtin .this))
    (hc : Γ.scope = some c) :
    Typed.inferN (n + 1) Γ (.ident "this") = some ⟨_, .this hr hc⟩ :=
  show Option.orElse none _ = _ from by simp only [Option.orElse]; split <;> grind
/-- Infer the landed self-address spelling with its existing derivation. -/
theorem inferN_thisAddress {c : String} (hr : Γ.resolve "this" = some (.builtin .this))
    (hc : Γ.scope = some c) : Typed.inferN (n + 2) Γ thisAddress =
      some ⟨.address false, Version.Self.typedAddress Γ hr hc⟩ :=
  show (Typed.inferN (n + 1) Γ (.ident "this") >>= _) = _ from by rw [inferN_this hr hc]; rfl
/-- Infer the landed own-balance spelling with its existing derivation. -/
theorem inferN_thisBalance {c : String} (hr : Γ.resolve "this" = some (.builtin .this))
    (hc : Γ.scope = some c) : Typed.inferN (n + 3) Γ thisBalance =
      some ⟨.int Source.IntTy.u256, Version.Self.typedBalance Γ hr hc⟩ :=
  show (Typed.inferN (n + 2) Γ thisAddress >>= _) = _ from by rw [inferN_thisAddress hr hc]; rfl

open CallSpellExt ElabControlProof
/-- Spelling each residual argument constructs the registered decoder's list, including child calls claimed by its registry. -/
theorem exprs_of_each {T : Tables} {R : Registry} (es : List RawExpr)
    (h : ∀ e ∈ es, ∃ t, ExprX T R e t) :
    ∃ ts, ExprsX T R es ts ∧ Calls.exprs T R es = some ts := by
  induction es <;> first | exact ⟨_, .nil, rfl⟩ | (have := h _ (List.mem_cons_self ..); grind [→ ExprsX.cons, → Calls.of_spellings])
/-- The registered bytes spelling recognizes every numeral list without assuming decoding succeeds, including empty and non-byte-sized components. -/
theorem bytes_call {T : Tables} {R : Registry}
    (hr : R.lookup bytesLitName = some bytesSpelling) (bs : List Nat) :
    Calls.expr T R (.bytesLit bs) = some (BytesLiteral.spelling bs) := by
  simpa [RawExpr.bytesLit, Calls.expr, hr, bytesSpelling, BytesLiteral.decode, RawExpr.bytesLit?, List.mapM_map, Function.comp_def] using congrArg (Option.map BytesLiteral.spelling) (List.mapM_pure (m := Option) (l := bs) (f := id))
/-- Source infers the normalized registered literal as its string-literal type. Contextual conversion/range and value faithfulness remain separate obligations. -/
theorem inferN_bytes (bs : List Nat) :
    Typed.inferN (n + 1) Γ (BytesLiteral.spelling bs) =
      some ⟨_, .hexStr (BytesLiteral.bytes bs)⟩ := rfl

/-- Successful folding leaves the input or produces a spelling inferred at every positive fuel. -/
theorem foldConst_infers {T R e out} (h : RawExpr.foldConst e = .ok out) :
    out = e ∨ ∃ s τ, ∃ d : Typed Γ s τ, ExprX T R out s ∧
      ∀ n, Typed.inferN (n + 1) Γ s = some ⟨τ, d⟩ := (ElabHoist.foldConst_same_or_lit e out h).imp id fun h => by
  unfold RawExpr.isLit at h; split at h <;> cases h <;> exact ⟨_, _, .const rfl rfl rfl, (by first | exact .num _ | exact .neg (.num _)), fun _ => rfl⟩
variable {T : Tables} {R : Registry} (C : Contract) [FreshNames]
/-- Exact capture transition for every local type, retaining the actual freshness refusal. -/
theorem captureAs_run (base : String) (t : LocalTy) (sc : ElabScope) (Γ : ECtx) (k : Nat) (m : CallMemo) :
    captureAs C base t sc (Γ, k) m = (checkFresh C Γ (toString (Var.fresh base k))).map
      (fun _ => ((Var.fresh base k, ((toString (Var.fresh base k), t) :: Γ, k + 1)), m)) := by cases h : checkFresh C Γ (toString (Var.fresh base k)) <;> simp only [captureAs, freshCapture, declare, bind, pure, get, set, liftM, ReaderT.bind, StateT.bind, StateT.get, StateT.set, ReaderT.pure, StateT.pure, StateT.lift, Except.bind, Except.map, Except.pure, getThe, MonadStateOf.get, monadLift, MonadLift.monadLift, h]
/-- Reference capture reads metadata from the original context before allocating its binding. -/
theorem captureRef_run (base : String) (t : LocalTy) (e : RawExpr) (sc : ElabScope) (Γ : ECtx) (k : Nat) (m : CallMemo) :
    captureRef C base t e sc (Γ, k) m = captureAs C base (t.withShape (exprShape C Γ e)) sc (Γ, k) m := by simp only [captureRef, ctx, bind, ReaderT.bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, liftM, monadLift, MonadLift.monadLift]
omit [FreshNames] in /-- Metadata attachment preserves the counter and memo, including failure for an absent binding. -/
theorem declareShape_run (x : Name) (ws : List (String × Nat)) (sc : ElabScope) (Γ : ECtx) (k : Nat) (m : CallMemo) :
    declareShape x ws sc (Γ, k) m = (Γ.setShape x ws).map (fun Γ' => (((), (Γ', k)), m)) := by
  cases h : Γ.setShape x ws <;> simp only [declareShape, ElabM.lift, StateT.lift, bind, ReaderT.bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set, StateT.set, pure, StateT.pure, Except.pure, Except.bind, Except.map, liftM, monadLift, MonadLift.monadLift, h]
/-- Attaching metadata immediately after capture preserves the exact allocation and refusal. -/
theorem capture_shape (base : String) (t : LocalTy) (ws : List (String × Nat)) :
    (do let x ← captureAs C base t; declareShape (toString x) ws; pure x) =
      captureAs C base (t.withShape ws) := by
  funext sc ⟨Γ, k⟩ m
  cases h : checkFresh C Γ (toString (Var.fresh base k)) <;> simp only [bind, ReaderT.bind, StateT.bind, captureAs_run, h, Except.map, Except.bind, declareShape_run, ECtx.setShape, beq_self_eq_true, ↓reduceIte]; rfl
/-- Actual capture preserves spelling: its successful result is the original expression or a generated local name. No Source typing claim is made here. -/
theorem capture_spells {e : RawExpr} {t : Syn .expr} (he : ExprX T R e t) :
    ElabControlProof.Obs (captureExpr C e) (fun out => ∃ t, ExprX T R out.2 t) := fun sc st m out st' m' => (fun (h : out.2 = e ∨ ∃ x, out.2 = .name x) => show ∃ t, ExprX T R out.2 t from h.elim (fun h => h ▸ ⟨t, he⟩) (fun ⟨x, h⟩ => h ▸ ⟨_, .name x⟩)) ∘ ElabCallArgsGood.captureExpr_shape C e sc st m out st' m'
/-- Effect-aware capture uses the same two spelling-preserving result forms. -/
theorem captureBefore_spells {e : RawExpr} {t : Syn .expr} (later : List RawExpr)
    (he : ExprX T R e t) :
    ElabControlProof.Obs (captureBefore C e later) (fun out => ∃ t, ExprX T R out.2 t) := fun sc st m out st' m' => (fun (h : out.2 = e ∨ ∃ x, out.2 = .name x) => show ∃ t, ExprX T R out.2 t from h.elim (fun h => h ▸ ⟨t, he⟩) (fun ⟨x, h⟩ => h ▸ ⟨_, .name x⟩)) ∘ ElabCallArgsGood.captureBefore_shape C e later sc st m out st' m'
/-- Ordinary argument hoisting: the callback obligations concern its actual successful runs, at every state, rather than an assumed decoder result. -/
theorem hoistArgs_spells (H : RawExpr → ElabM (SProg C × RawExpr))
    (args : List RawExpr)
    (hh : ∀ a ∈ args, ElabControlProof.Obs (H a) (fun out => ∃ t, ExprX T R out.2 t)) :
    ElabControlProof.Obs (hoistArgsWith C H args)
      (fun out => ∃ ts, ExprsX T R out.2 ts ∧ Calls.exprs T R out.2 = some ts) := fun sc st m out st' m' => exprs_of_each _ ∘ ElabCallArgsGood.ordinary_good C _ (fun x => ⟨_, .name x⟩) H args hh sc st m out st' m'
/-- Full call argument preparation, including captures and late reference copies, composes the original-child and actual-callback spelling obligations. -/
theorem hoistCallArgs_spells (H : RawExpr → ElabM (SProg C × RawExpr))
    (stmt : RawStmt → ElabM (SProg C)) (f : String) (args : List RawExpr)
    (hin : ∀ a ∈ args, ∃ t, ExprX T R a t)
    (hh : ∀ a ∈ args, ElabControlProof.Obs (H a) (fun out => ∃ t, ExprX T R out.2 t)) :
    ElabControlProof.Obs (hoistCallArgsWith C H stmt f args)
      (fun out => ∃ ts, ExprsX T R out.2 ts ∧ Calls.exprs T R out.2 = some ts) := fun sc st m out st' m' => exprs_of_each _ ∘ ElabCallArgsGood.hoistCallArgsWith_preserves C _ (fun x => ⟨_, .name x⟩) H stmt f args hin hh sc st m out st' m'

/-- Successful named-struct hoisting enforces the existing member and effect order guards and runs its callback on exactly the declaration-ordered call. This is a producer fact, not a new Source spelling or typing premise. -/
theorem named_run (rc : ElabRec C) (f : String) (ns : List String) (args : List RawExpr)
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo) (out : SProg C × RawExpr)
    : hoistWith C rc (.named f ns args) sc st m = .ok ((out, st'), m') ↔
    let fs := (C.structFields f).map (·.1)
    fs.isEmpty = false ∧ (ns.length == fs.length && fs.all ns.contains) = true ∧
      (ns != fs && args.any (·.hasIncDec)) = false ∧
      rc.hoist (.call f (fs.map fun g => (Semantics.lookupBy g (ns.zip args)).getD (.num 0)))
        sc st m = .ok ((out, st'), m') := by
  change (if ((C.structFields f).map (fun p : Name × Ty => p.1)).isEmpty then throw _ else _ : ElabM (SProg C × RawExpr)) sc st m = _ ↔ _; dsimp only
  (repeat' split) <;> simp_all only [Bool.not_eq_true, Bool.false_eq_true, Bool.true_eq_false, and_self, true_and, false_and, iff_false, pure_bind] <;> (intro h; cases h)
/-- Draft operation tags: each tag changes only its own operator, never child evaluation. -/
inductive WrapOp where
  | add | sub | mul | pow
  deriving DecidableEq
def WrapOp.raw : WrapOp → Solidity.BinOp
  | .add => .addW | .sub => .subW | .mul => .mulW | .pow => .powW
/-- Syntax projection; the carrier, not this projection alone, retains wrapping. -/
def WrapOp.syntax : WrapOp → Syn .expr → Syn .expr → Syn .expr
  | .add => .addSub .add | .sub => .addSub .sub | .mul => .mulDivMod .mul | .pow => .exp
/-- Operands are already evaluated independently. Only this operation is unchecked;
power uses the existing Source exponent/amount semantics, including refusals. -/
def WrapOp.apply {D : Source.Layout} {τ σ : STy} (op : WrapOp)
    (x : Source.Val D τ) (y : Source.RVal D σ) : Source.R (Source.Val D τ) :=
  match op with
  | .pow => do Source.shiftVal false .exp (← y.amount) x
  | op => do
    let y ← y.get
    if h : σ = τ then
      Source.binVal false (match op with | .add => .add | .sub => .sub | _ => .mul) x (h ▸ y)
    else Source.stuck "operands of a binary operation"
/-- Draft original-input carrier. Indices retain the raw input, including names/order;
constructors retain operation tags and independent child carriers. This is not a
producer-completeness or evaluation theorem. Grammar closure, registered-call
decomposition (claimed arguments may hide wrapping), and annotated evaluation
remain obligations for the full successful domain. -/
inductive Input (T : Tables) (R : Registry) (C : Contract) : RawExpr → Syn .expr → Type where
  | existing {e t} : ExprX T R e t → Input T R C e t
  | field {e e'} (f : String) : Input T R C e e' → Input T R C (.field e f) (.member e' f)
  | index {e e' k k'} : Input T R C e e' → Input T R C k k' →
      Input T R C (.index e k) (.index e' (.some k'))
  | ternary {c a b c' a' b'} : Input T R C c c' →
      Input T R C a a' → Input T R C b b' →
      Input T R C (.ternary c a b) (.cond c' a' b')
  | binary {op f a b a' b'} : Decode.binop op = some f →
      Input T R C a a' → Input T R C b b' → Input T R C (.binop op a b) (f a' b')
  | call {args : List (RawExpr × Syn .expr)} (f : String) : R.claims f = false →
      (∀ i : Fin args.length, Input T R C (args[i]).1 (args[i]).2) →
      Input T R C (.call f (args.map Prod.fst)) (.call (.ident f) (.positional (args.foldr (fun p ts => .cons p.2 ts) .nil)))
  | tuple {a b a' b'} {args : List (RawExpr × Syn .expr)} : Input T R C a a' → Input T R C b b' →
      (∀ i : Fin args.length, Input T R C (args[i]).1 (args[i]).2) →
      Input T R C (.tuple (a :: b :: args.map Prod.fst)) (.tuple (.some a') (.cons (.some b') (args.foldr (fun p ts => .cons (.some p.2) ts) .nil)))
  | modular {a b k a' b' k'} (op : ModOp) : Input T R C a a' → Input T R C b b' → Input T R C k k' →
      Input T R C (.modular op a b k)
        (.call (.ident op.toStr) (.positional (.cons a' (.cons b' (.cons k' .nil)))))
  | neg {a a'} : Input T R C a a' → Input T R C (.unop .neg a) (.unaryPrefix .neg a')
  | not {a a'} : Input T R C a a' → Input T R C (.unop .not a) (.unaryPrefix .not a')
  | bnot {a a'} : Input T R C a a' → Input T R C (.unop .bnot a) (.unaryPrefix .bitNot a')
  | cast {a a'} (signed : Bool) : Input T R C a a' →
      Input T R C (.unop (if signed then .toInt else .toUint) a)
        (.call (.elemType (if signed then intElem else uintElem) (by cases signed <;> decide)) (.positional (.cons a' .nil)))
  | preInc {a a'} : Input T R C a a' → Input T R C (.incDec .preInc a) (.unaryPrefix .inc a')
  | preDec {a a'} : Input T R C a a' → Input T R C (.incDec .preDec a) (.unaryPrefix .dec a')
  | postInc {a a'} : Input T R C a a' → Input T R C (.incDec .postInc a) (.unarySuffix .inc a')
  | postDec {a a'} : Input T R C a a' → Input T R C (.incDec .postDec a) (.unarySuffix .dec a')
  | wrapping {a b a' b'} (op : WrapOp) : Input T R C a a' → Input T R C b b' →
      Input T R C (.binop op.raw a b) (op.syntax a' b')
  | assign {a b a' b'} : Input T R C a a' → Input T R C b b' → Input T R C (.assign a b) (.assign .assign a' b')
  | opAssign {op f a b a' b'} : Decode.assignOp op = some f →
      Input T R C a a' → Input T R C b b' → Input T R C (.opAssign op a b) (.assign f a' b')
  | newArr {U n t n'} : T.typeName U = some t → Input T R C n n' →
      Input T R C (.newArr U n) (.call (.new t) (.positional (.cons n' .nil)))
  | named {f ns args t} :
      ((C.structFields f).map (·.1)).isEmpty = false →
      (ns.length == ((C.structFields f).map (·.1)).length &&
        ((C.structFields f).map (·.1)).all ns.contains) = true →
      (ns != (C.structFields f).map (·.1) && args.any (·.hasIncDec)) = false →
      Input T R C (.call f (((C.structFields f).map (·.1)).map fun g =>
        (Semantics.lookupBy g (ns.zip args)).getD (.num 0))) t →
      Input T R C (.named f ns args) t

/-- Actual capture preserves original-input carrier existence, including wrapping children. -/
theorem Input.capture {e t} (he : Input T R C e t) :
    ElabControlProof.Obs (captureExpr C e) (fun out => ∃ s, Nonempty (Input T R C out.2 s)) := fun sc st m out st' m' run => show ∃ s, Nonempty (Input T R C out.2 s) from (ElabCallArgsGood.captureExpr_shape C e sc st m out st' m' run).elim (fun h => h ▸ ⟨t, ⟨he⟩⟩) (fun ⟨x, h⟩ => h ▸ ⟨_, ⟨.existing (.name x)⟩⟩)
/-- Effect-aware capture preserves the original-input carrier, whether or not capture is required. -/
theorem Input.captureBefore {e t} (later : List RawExpr) (he : Input T R C e t) :
    ElabControlProof.Obs (captureBefore C e later) (fun out => ∃ s, Nonempty (Input T R C out.2 s)) := fun sc st m out st' m' run => show ∃ s, Nonempty (Input T R C out.2 s) from (ElabCallArgsGood.captureBefore_shape C e later sc st m out st' m' run).elim (fun h => h ▸ ⟨t, ⟨he⟩⟩) (fun ⟨x, h⟩ => h ▸ ⟨_, ⟨.existing (.name x)⟩⟩)
/-- Successful named hoisting supplies the original carrier's guards; its ordered child remains explicit. -/
theorem Input.named_of_run {rc f ns args sc st st' m m' out t}
    (run : hoistWith C rc (.named f ns args) sc st m = .ok ((out, st'), m'))
    (child : Input T R C (.call f (((C.structFields f).map (·.1)).map fun g =>
      (Semantics.lookupBy g (ns.zip args)).getD (.num 0))) t) : Nonempty (Input T R C (.named f ns args) t) :=
  let h := (named_run C rc f ns args sc st st' m m' out).mp run; ⟨.named h.1 h.2.1 h.2.2.1 child⟩
omit [FreshNames] in /-- Wrapping arithmetic on integer values cannot fail; power has separate amount checks. -/
theorem WrapOp.arithmetic_total {D t} (op : WrapOp) (hp : op ≠ .pow)
    (x y : Source.Val D (.int t)) : ∃ z, op.apply x (.val y) = .ok z := by
  obtain ⟨a, ha, rfl⟩ := Source.Val.eq_int x; obtain ⟨b, hb, rfl⟩ := Source.Val.eq_int y
  cases op <;> simp_all [WrapOp.apply, Source.RVal.get] <;> dsimp [Source.binVal, Source.intBin, Source.intRes] <;> split <;> exact ⟨_, rfl⟩
omit [FreshNames] in /-- Admitted power operands cannot get stuck. -/
theorem WrapOp.power_notStuck {D t σ} (x : Source.Val D (.int t)) (y : Source.RVal D σ)
    (hy : σ.isAmount = true) : Source.NotStuckR (WrapOp.apply .pow x y) :=
  Source.NotStuckR.bind (Source.amount_ok hy y) fun k => Source.shiftVal_ok false k (Or.inr ⟨rfl, rfl⟩) x
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
