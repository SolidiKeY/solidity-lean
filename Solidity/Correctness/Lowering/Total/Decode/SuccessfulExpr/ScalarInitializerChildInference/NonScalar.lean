import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Base

/-! Scalar initializers whose root is a new-array allocation `new T[](n)`
(`RawExpr.newArr`), for `Solidity.Goals.lowerLoopsCorrect`. The case split is read
off the actual definitions, not assumed:

* scalar capture: `synth` throws on every `.newArr`, so the actual scalar capture
  `captureExpr` (the entry used by the sibling `Access` and `Conditional` steps)
  refuses it with that exact message at every scope, state and memo, so no
  successful capture exists (`capture_no_success`);
* declaration: in the statement producer a `.decl` initializer does not reach
  `captureExpr` as a `.newArr`; `hoistTop` falls through to the `.newArr` hoist arm
  (`Syntax/Elab/Arms.lean`), which allocates a fresh `mv` memory local and leaves
  its name. `check_mem_name_refused` proves that the declaration's `checkIn` of a
  scalar type then refuses any name bound to a memory local. Composing this with
  the hoist arm's exact output (fresh name, extended locals) is not proved here;
* Source: at the production context `S.at L`, canonical spelling
  `.call (.new t) (.positional (.cons n' .nil))` and predecessor fuel
  `fuel t n'`, the root infers exactly `.newArray` from the named length child
  equation `len`, and its type is always `newable`; a scalar declaration of any
  `Capture.ScalarKind` is therefore refused, whatever the length child infers.

No producer success that Source refuses was found, so no counterexample is
recorded. The array-typed declaration remains accepted (`decl_array`). The
target remains Unstated (H3285). -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.NonScalar

open Source (Syn STy Typed)
open CallSpellExt

variable {T : Tables} {R : Registry} (C : Contract)

/-- The canonical Source spelling of `new t[](n')`. -/
abbrev newSyn (t : Syn .typeName) (n' : Syn .expr) : Syn .expr :=
  .call (.new t) (.positional (.cons n' .nil))

/-- The production predecessor fuel: `Typed.infer` runs the root at `nodes.length + 1`. -/
abbrev fuel (t : Syn .typeName) (n' : Syn .expr) : Nat := (newSyn t n').nodes.length

/-- Every carrier spelling of a raw `new` is the canonical allocation call of the
table's type name and a spelling of the length; no `ExprX` spelling exists. -/
theorem spelling {U : RawTy} {n : RawExpr} {s : Syn .expr} (input : Input T R C (.newArr U n) s) :
    ∃ t n', s = newSyn t n' ∧ T.typeName U = some t ∧ Nonempty (Input T R C n n') := by
  cases input with
  | existing x => cases x
  | newArr ht hn => exact ⟨_, _, rfl, ht, ⟨hn⟩⟩

/-! ## Producer: scalar capture refuses -/

/-- The exact producer message: `new` is not a synthesizable value. -/
abbrev refusal : String := "`new` stands only on the right of `=`"

theorem synth_newArr [FreshNames] (Γ : NCtx) (U : RawTy) (n : RawExpr) :
    synth C Γ (.newArr U n) = .error refusal := by
  unfold synth; rfl

/-- The actual scalar capture refuses every new-array root with that message,
at every scope, local context, counter and memo. -/
theorem capture_refused [FreshNames] (U : RawTy) (n : RawExpr) (sc : ElabScope)
    (locals : ECtx) (next : Nat) (memo : CallMemo) :
    captureExpr C (.newArr U n) sc (locals, next) memo = .error refusal := by
  unfold captureExpr
  simp only [RawExpr.isLit, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get, pure,
    liftM, monadLift, MonadLift.monadLift, synth_newArr]
  rfl

/-- Hence no successful capture of a new-array root exists. -/
theorem capture_no_success [FreshNames] (U : RawTy) (n : RawExpr) (sc : ElabScope)
    (locals : ECtx) (next : Nat) (memo : CallMemo) {out : SProg C × RawExpr}
    {locals' : ECtx} {next' : Nat} {memo' : CallMemo} :
    captureExpr C (.newArr U n) sc (locals, next) memo ≠ .ok ((out, (locals', next')), memo') := by
  rw [capture_refused]; exact fun h => by cases h

/-- The declaration side of the producer: once hoisting has replaced the
allocation by a name bound to a memory local, the scalar check of that name is
refused at every primitive type. -/
theorem check_mem_name_refused [FreshNames] (Γ : NCtx) (p : PrimTy) (x : String) (R : RefTy)
    (bound : Γ.lookupTy (Var.ofName x) = some (.mem R)) (v : Val C Γ.ctx p) :
    check C Γ p (.name x) ≠ .ok v := by
  unfold check checkVia
  simp only [synth, bound]
  split
  · cases Γ.idx (Var.ofName x) (.mem R) <;>
      simp [bind, Except.bind, pure, Except.pure, TExpr.toVal?, throw, throwThe,
        MonadExceptOf.throw]
  · simp [bind, Except.bind]

/-! ## Source: root equation and scalar declaration refusal -/

section Infer
variable {Γ : Source.Ctx} {k : Nat} {t : Syn .typeName} {n' : Syn .expr} {τ σ : STy}

/-- An inferred allocation root always has a `newable` type. -/
theorem inferN_newable {d : Typed Γ (newSyn t n') τ}
    (root : Typed.inferN (k + 1) Γ (newSyn t n') = some ⟨τ, d⟩) : τ.newable = true := by
  revert root
  show (match ht : t.ty Γ.env Γ.scope .memory with | some ρ => _ | none => none) = _ → _
  split
  · rename_i ρ _
    split
    · rename_i hρ
      simp only [Option.bind_eq_bind]
      cases Typed.inferN k Γ n' with
      | none => intro h; cases h
      | some p =>
        simp only [Option.bind_some]
        split
        · intro h; cases h; exact hρ
        · intro h; cases h
    · intro h; cases h
  · intro h; cases h

/-- The production equation: the length enters only as the named child equation `len`. -/
theorem infer_newArr {d : Typed Γ n' σ}
    (ht : t.ty Γ.env Γ.scope .memory = some τ) (hn : τ.newable = true)
    (len : Typed.inferN (fuel t n') Γ n' = some ⟨σ, d⟩) (hi : σ.isIndex = true) :
    Typed.infer Γ (newSyn t n') = some ⟨τ, .newArray ht hn d hi⟩ :=
  inferN_newArray ht hn len hi

end Infer

/-- A newable type converts implicitly to no scalar declaration type. -/
theorem newable_not_scalar (B : Source.DeclName → Source.DeclName → Bool)
    (M : Source.DeclName → Bool) (kind : Capture.ScalarKind) {τ : STy}
    (hn : τ.newable = true) : τ.implicit B M kind.ty = false := by
  cases τ <;> simp only [STy.newable, reduceCtorEq] at hn <;>
    cases kind <;> first | rfl | (rename_i p; cases p <;> rfl)

/-- The scalar declaration `kind x = new t[](n')` is refused by Source,
whatever the length child infers: a refused root refuses the declaration, and
an accepted root fails the implicit conversion. -/
theorem decl_scalar_refused (S : Source.Ctx) (L : List (String × STy)) (x : String)
    (kind : Capture.ScalarKind) (t : Syn .typeName) (n' : Syn .expr) :
    Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem kind.elem) none x) (.some (newSyn t n'))) = none := by
  have hl : Source.locOK kind.ty none true = true := by
    cases kind with
    | address p => cases p <;> rfl
    | _ => rfl
  cases root : Typed.infer (S.at L) (newSyn t n') with
  | none =>
    simp only [Source.StmtD.inferSimple]
    split
    · split <;> simp only [root, Option.bind_none]
    · rfl
  | some p =>
    obtain ⟨τ, d⟩ := p
    exact Capture.infer_declInit_conversion_refused S L x rfl hl root
      (newable_not_scalar S.isBase S.mapFree kind (inferN_newable root))

/-- The matching array-typed declaration is accepted from the same named child
equation, so the refusal above is the scalar boundary and not a lost allocation. -/
theorem decl_array (S : Source.Ctx) (L : List (String × STy)) (x : String)
    {ta t : Syn .typeName} {n' : Syn .expr} {ρ τ σ : STy} {d : Typed (S.at L) n' σ}
    (hta : ta.ty S.env S.scope .memory = some ρ)
    (hl : Source.locOK ρ (some .memory) true = true)
    (ht : t.ty S.env S.scope .memory = some τ) (hn : τ.newable = true)
    (len : Typed.inferN (fuel t n') (S.at L) n' = some ⟨σ, d⟩) (hi : σ.isIndex = true)
    (conv : τ.implicit S.isBase S.mapFree ρ = true) :
    Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl ta (some .memory) x) (.some (newSyn t n'))) =
        some ⟨(x, ρ) :: L, .declInit hta hl (.newArray ht hn d hi) conv⟩ :=
  Capture.infer_declInit S L x (l := some .memory) hta hl
    (infer_newArr (Γ := S.at L) ht hn len hi) conv

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.NonScalar
