import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Normalize
import Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr.ExternalCall
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarConversion

/-! Source child inference for scalar initializers rooted in external calls.
For an unchanged scalar declaration `T z = a` whose initializer `a` is the canonical spelling
of a registered external call, the actual `Typed.infer` equation is derived at the
production-selected context `S.at L` and at `a`'s own predecessor fuel `a.nodes.length`.
Receiver, value and arguments enter only as explicit local child equations at that fuel
(`ExternalChildren`, `ExternalValueChildren`); the root equation, decoding and faithfulness
are never assumed. The children sit at the root's predecessor fuel, not at their own
`Typed.infer` fuel: an inductive caller lifts its hypotheses with an expression fuel-transport
lemma, which this module does not provide. Overload (both forms), payable, value-fit and
tuple-return (both forms) refusals are kept. The declaration's own conversion and the capture
run stay with their own steps.
The target `Solidity.Goals.lowerLoopsCorrect` remains Unstated. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference
open Source (Syn STy Typed TypedArgs)
open CallSpellExt
open Normalize (externalValueSpelling inferN_external inferN_externalValue)

/-- Canonical spelling of an ordinary external call `c.name(ts)`. -/
def externalSpelling (c : Syn .expr) (name : String) (ts : Syn (.list .expr)) : Syn .expr :=
  .call (.member c name) (.positional ts)

/-- Local child equations of `c.name(ts)` at the root's predecessor fuel in `Γ`. -/
structure ExternalChildren (Γ : Source.Ctx) (c : Syn .expr) (name : String)
    (ts : Syn (.list .expr)) {dn σs} (dc : Typed Γ c (.contract dn)) (da : TypedArgs Γ ts σs) : Prop where
  receiver : Typed.inferN (externalSpelling c name ts).nodes.length Γ c = some ⟨.contract dn, dc⟩
  arguments : TypedArgs.inferN (externalSpelling c name ts).nodes.length Γ ts = some ⟨σs, da⟩

/-- Local child equations of `c.name{value: v}(ts)` at the root's predecessor fuel in `Γ`. -/
structure ExternalValueChildren (Γ : Source.Ctx) (c : Syn .expr) (name : String) (v : Syn .expr)
    (ts : Syn (.list .expr)) {dn σ σs} (dc : Typed Γ c (.contract dn)) (dv : Typed Γ v σ)
    (da : TypedArgs Γ ts σs) : Prop where
  receiver : Typed.inferN (externalValueSpelling c name v ts).nodes.length Γ c = some ⟨.contract dn, dc⟩
  value : Typed.inferN (externalValueSpelling c name v ts).nodes.length Γ v = some ⟨σ, dv⟩
  arguments : TypedArgs.inferN (externalValueSpelling c name v ts).nodes.length Γ ts = some ⟨σs, da⟩

variable {S : Source.Ctx} {L : List (String × STy)}

/-- Ordinary external call with one result: the actual Source inference of the initializer
at `S.at L`, with the result type `r` itself (no tuple wrapper). -/
theorem infer_external {c name ts σs dn fd ps r}
    {dc : Typed (S.at L) c (.contract dn)} {da : TypedArgs (S.at L) ts σs}
    (children : ExternalChildren (S.at L) c name ts dc da)
    (selected : Source.extOverloads S.env S.isBase S.mapFree dn name σs = [fd])
    (signature : fd.fnSig S.env = some (ps, [r])) :
    Typed.infer (S.at L) (externalSpelling c name ts) =
      some ⟨r, .extCall dc da selected signature⟩ :=
  inferN_external children.receiver children.arguments selected signature

/-- Payable value-option call with one result, at the same context and fuel. -/
theorem infer_externalValue {c name v ts σs dn σ fd ps r}
    {dc : Typed (S.at L) c (.contract dn)} {dv : Typed (S.at L) v σ} {da : TypedArgs (S.at L) ts σs}
    (children : ExternalValueChildren (S.at L) c name v ts dc dv da)
    (fit : σ.implicit S.isBase S.mapFree (.int Source.IntTy.u256) = true)
    (selected : Source.extOverloads S.env S.isBase S.mapFree dn name σs = [fd])
    (signature : fd.fnSig S.env = some (ps, [r])) (payable : fd.fnMut = some .payable) :
    Typed.infer (S.at L) (externalValueSpelling c name v ts) =
      some ⟨r, .extCallValue dc dv fit da selected signature payable⟩ :=
  inferN_externalValue children.receiver children.value children.arguments fit selected signature payable

/-! ### Dispatch reductions -/

/-- Source's ordinary external dispatch after the receiver and arguments: a unique fitting
overload with a signature, else refusal. -/
def externalDispatch {Γ : Source.Ctx} {c name ts σs dn} (dc : Typed Γ c (.contract dn))
    (da : TypedArgs Γ ts σs) : Option (Source.Inferred Γ (externalSpelling c name ts)) :=
  match selected : Source.extOverloads Γ.env Γ.isBase Γ.mapFree dn name σs with
  | [d] => match signature : d.fnSig Γ.env with
    | some (_, _) => some ⟨_, .extCall dc da selected signature⟩
    | none => none
  | _ => none

/-- Source's value-option dispatch after receiver, value and arguments: value fit,
unique overload, signature and payability, else refusal. -/
def externalValueDispatch {Γ : Source.Ctx} {c name v ts σs dn σ} (dc : Typed Γ c (.contract dn))
    (dv : Typed Γ v σ) (da : TypedArgs Γ ts σs) :
    Option (Source.Inferred Γ (externalValueSpelling c name v ts)) :=
  if fit : σ.implicit Γ.isBase Γ.mapFree (.int Source.IntTy.u256) = true then
    match selected : Source.extOverloads Γ.env Γ.isBase Γ.mapFree dn name σs with
    | [d] => match signature : d.fnSig Γ.env, payable : d.fnMut with
      | some (_, _), some .payable => some ⟨_, .extCallValue dc dv fit da selected signature payable⟩
      | _, _ => none
    | _ => none
  else none

section Dispatch
variable {Γ : Source.Ctx}

/-- Source's first member-call alternative (`abi.decode`), with its callback fuel. -/
private def decodePrefix (Γ : Source.Ctx) (a : Syn .expr) (name : String)
    (ts : Syn (.list .expr)) (n : Nat) : Option (Source.Inferred Γ (.call (.member a name) (.positional ts))) :=
  match a, name, ts with
  | .ident g, "decode", .cons x (.cons types .nil) => Source.inferDecode Γ g x types (fun _ => Typed.inferN n Γ x)
  | _, _, _ => none

/-- Source's second member-call alternative (`abi.encode*`) after the arguments. -/
private def abiPrefix (Γ : Source.Ctx) (a : Syn .expr) (name : String)
    (ts : Syn (.list .expr)) (σs : List STy) (da : TypedArgs Γ ts σs) :
    Option (Source.Inferred Γ (.call (.member a name) (.positional ts))) :=
  match a with
  | .ident g =>
    match hr : Γ.resolve g, hk : Source.AbiKind.ofMember name with
    | some (.builtin .abi), some k =>
      if hok : k.argsOK Γ.isBase Γ.mapFree σs = true then some ⟨_, .abiEncode hr hk da hok⟩ else none
    | _, _ => none
  | _ => none

private theorem decodePrefix_none {a name ts n τ} (dc : Typed Γ a τ) :
    decodePrefix Γ a name ts n = none := by
  cases a <;> try rfl
  by_cases selected : name = "decode"
  · subst name
    cases ts with
    | nil => rfl
    | cons x rest =>
      cases rest with
      | nil => rfl
      | cons types tail =>
        cases tail with
        | cons _ _ => rfl
        | nil =>
          show Source.inferDecode Γ _ x types (fun _ => Typed.inferN n Γ x) = none
          unfold Source.inferDecode
          split
          · rename_i resolved
            cases Typed.ident_builtin resolved dc
          · rfl
  · unfold decodePrefix decodePrefix.match_1
    dsimp only
    rw [dif_neg selected]

private theorem abiPrefix_none {a name ts σs τ} (dc : Typed Γ a τ) (da : TypedArgs Γ ts σs) :
    abiPrefix Γ a name ts σs da = none := by
  unfold abiPrefix
  split
  · split
    · rename_i resolved _
      cases Typed.ident_builtin resolved dc
    · rfl
  · rfl

/-- Actual inference of `c.name(ts)` at fuel `n + 1` from the local child equations at `n`:
both ABI prefixes refuse a typed receiver, leaving exactly `externalDispatch`. -/
theorem inferN_external_dispatch {c name ts σs dn n}
    {dc : Typed Γ c (.contract dn)} {da : TypedArgs Γ ts σs}
    (receiver : Typed.inferN n Γ c = some ⟨.contract dn, dc⟩)
    (arguments : TypedArgs.inferN n Γ ts = some ⟨σs, da⟩) :
    Typed.inferN (n + 1) Γ (externalSpelling c name ts) = externalDispatch dc da := by
  show (decodePrefix Γ c name ts n).orElse _ = _
  rw [decodePrefix_none dc]
  change (TypedArgs.inferN n Γ ts >>= _) = _
  rw [arguments]
  change (abiPrefix Γ c name ts σs da).orElse _ = _
  rw [abiPrefix_none dc da]
  change (Typed.inferN n Γ c >>= _) = _
  rw [receiver]
  rfl

/-- Actual inference of `c.name{value: v}(ts)` from its three local child equations. -/
theorem inferN_externalValue_dispatch {c name v ts σs dn σ n}
    {dc : Typed Γ c (.contract dn)} {dv : Typed Γ v σ} {da : TypedArgs Γ ts σs}
    (receiver : Typed.inferN n Γ c = some ⟨.contract dn, dc⟩)
    (value : Typed.inferN n Γ v = some ⟨σ, dv⟩)
    (arguments : TypedArgs.inferN n Γ ts = some ⟨σs, da⟩) :
    Typed.inferN (n + 1) Γ (externalValueSpelling c name v ts) = externalValueDispatch dc dv da := by
  show (Typed.inferN n Γ c >>= _) = _
  rw [receiver]
  change (Typed.inferN n Γ v >>= _) = _
  rw [value]
  change (TypedArgs.inferN n Γ ts >>= _) = _
  rw [arguments]
  rfl
end Dispatch

/-! ### Original Source refusals -/

/-- Arity or argument-type mismatch: without a unique fitting overload Source refuses. -/
theorem infer_external_unselected {c name ts σs dn}
    {dc : Typed (S.at L) c (.contract dn)} {da : TypedArgs (S.at L) ts σs}
    (children : ExternalChildren (S.at L) c name ts dc da)
    (unselected : ∀ fd, Source.extOverloads S.env S.isBase S.mapFree dn name σs ≠ [fd]) :
    Typed.infer (S.at L) (externalSpelling c name ts) = none := by
  unfold Typed.infer
  rw [inferN_external_dispatch children.receiver children.arguments]
  unfold externalDispatch
  split
  · rename_i fd selected
    exact absurd selected (unselected fd)
  · rfl

/-- The value-option call refuses a value that does not implicitly convert to `uint256`. -/
theorem infer_externalValue_unfit {c name v ts σs dn σ}
    {dc : Typed (S.at L) c (.contract dn)} {dv : Typed (S.at L) v σ} {da : TypedArgs (S.at L) ts σs}
    (children : ExternalValueChildren (S.at L) c name v ts dc dv da)
    (unfit : σ.implicit S.isBase S.mapFree (.int Source.IntTy.u256) = false) :
    Typed.infer (S.at L) (externalValueSpelling c name v ts) = none := by
  unfold Typed.infer
  rw [inferN_externalValue_dispatch children.receiver children.value children.arguments]
  unfold externalValueDispatch
  exact dif_neg fun h => Bool.false_ne_true (unfit.symm.trans h)

/-- The value-option call refuses a selected overload that is not payable. -/
theorem infer_externalValue_unpayable {c name v ts σs dn σ fd}
    {dc : Typed (S.at L) c (.contract dn)} {dv : Typed (S.at L) v σ} {da : TypedArgs (S.at L) ts σs}
    (children : ExternalValueChildren (S.at L) c name v ts dc dv da)
    (selected : Source.extOverloads S.env S.isBase S.mapFree dn name σs = [fd])
    (unpayable : fd.fnMut ≠ some .payable) :
    Typed.infer (S.at L) (externalValueSpelling c name v ts) = none := by
  unfold Typed.infer
  rw [inferN_externalValue_dispatch children.receiver children.value children.arguments]
  unfold externalValueDispatch
  split
  · split
    · rename_i d actual
      cases List.singleton_inj.mp (actual.symm.trans selected)
      split
      · rename_i payable; exact absurd payable unpayable
      · rfl
    · rfl
  · rfl

/-- Value-option arity or argument-type mismatch: without a unique overload Source refuses. -/
theorem infer_externalValue_unselected {c name v ts σs dn σ}
    {dc : Typed (S.at L) c (.contract dn)} {dv : Typed (S.at L) v σ} {da : TypedArgs (S.at L) ts σs}
    (children : ExternalValueChildren (S.at L) c name v ts dc dv da)
    (unselected : ∀ fd, Source.extOverloads S.env S.isBase S.mapFree dn name σs ≠ [fd]) :
    Typed.infer (S.at L) (externalValueSpelling c name v ts) = none := by
  unfold Typed.infer
  rw [inferN_externalValue_dispatch children.receiver children.value children.arguments]
  unfold externalValueDispatch
  split
  · split
    · rename_i fd selected
      exact absurd selected (unselected fd)
    · rfl
  · rfl

private theorem ret_tuple {rs : List STy} (tuple : ∀ r, rs ≠ [r]) : STy.ret rs = .tuple rs := by
  cases rs with
  | nil => rfl
  | cons r rest => cases rest with
    | nil => exact absurd rfl (tuple r)
    | cons _ _ => rfl

/-- A tuple (non-single) return is inferred as a tuple, which no elementary scalar
declaration accepts: Source refuses `T z = c.name(ts)`. -/
theorem infer_external_tuple_refused (k : Capture.ScalarKind) (z : String) {c name ts σs dn fd ps rs}
    {dc : Typed (S.at L) c (.contract dn)} {da : TypedArgs (S.at L) ts σs}
    (children : ExternalChildren (S.at L) c name ts dc da)
    (selected : Source.extOverloads S.env S.isBase S.mapFree dn name σs = [fd])
    (signature : fd.fnSig S.env = some (ps, rs)) (tuple : ∀ r, rs ≠ [r]) :
    STy.ret rs = .tuple rs ∧
    Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem k.elem) none z) (.some (externalSpelling c name ts))) = none := by
  have ret := ret_tuple tuple
  refine ⟨ret, ?_⟩
  have child := inferN_external children.receiver children.arguments selected signature
  rcases k.decl_conversion_outcome S L z child with ⟨_, refused⟩ | ⟨accepted, _⟩
  · exact refused
  · rw [ret] at accepted
    rcases k with _ | _ | (_ | _) | _ <;> cases accepted

/-- The value-option form with a tuple return is refused by every elementary declaration. -/
theorem infer_externalValue_tuple_refused (k : Capture.ScalarKind) (z : String)
    {c name v ts σs dn σ fd ps rs}
    {dc : Typed (S.at L) c (.contract dn)} {dv : Typed (S.at L) v σ} {da : TypedArgs (S.at L) ts σs}
    (children : ExternalValueChildren (S.at L) c name v ts dc dv da)
    (fit : σ.implicit S.isBase S.mapFree (.int Source.IntTy.u256) = true)
    (selected : Source.extOverloads S.env S.isBase S.mapFree dn name σs = [fd])
    (signature : fd.fnSig S.env = some (ps, rs)) (payable : fd.fnMut = some .payable)
    (tuple : ∀ r, rs ≠ [r]) :
    Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem k.elem) none z) (.some (externalValueSpelling c name v ts))) = none := by
  have child := inferN_externalValue children.receiver children.value children.arguments fit selected
    signature payable
  rcases k.decl_conversion_outcome S L z child with ⟨_, refused⟩ | ⟨accepted, _⟩
  · exact refused
  · rw [ret_tuple tuple] at accepted
    rcases k with _ | _ | (_ | _) | _ <;> cases accepted

/-! ### Producer success and the annotated external-call root -/

private theorem selected_fit {Γ : Source.Ctx} {dn name σs fd ps rs}
    (selected : Source.extOverloads Γ.env Γ.isBase Γ.mapFree dn name σs = [fd])
    (signature : fd.fnSig Γ.env = some (ps, rs)) : Source.argsFit Γ.isBase Γ.mapFree σs ps = true := by
  have fits := Source.mem_of_filter_eq selected
  simp only [signature] at fits
  exact fits

open AnnotatedExpr in
/-- A registered raw call whose normalizer step succeeds and whose registry entry spells
`c.name(ts)` is a scalar initializer with the actual Source inference equation at `S.at L`.
The annotated root built by `Expr.externalCall` keeps the receiver in slot 0, the generated
zero payment in slot 1 and the actual converted-argument container in slot 2 with its own mode;
every argument path below slot 2 is that container's (`Expr.externalCall_at`). Its term is
exactly the resolved inferred derivation, and at zero fuel nothing runs
(`Expr.eval_externalCall`, applied to `built`, gives the full action at predecessor fuel). -/
theorem producer_external {T : Tables} {R : Registry} {funs f args es entry c name ts σs dn fd ps r}
    {dc : Typed (S.at L) c (.contract dn)} {da : TypedArgs (S.at L) ts σs}
    (step : Normalize.orderNamedStep funs (.call f args) = .ok (.call f args))
    (descend : args.mapM (RawExpr.mapMFuel (Normalize.orderNamedStep funs)
      (Normalize.orderNamedFuel (.call f args))) = .ok es)
    (registered : R.lookup f = some entry) (spelled : entry.spell es = some (externalSpelling c name ts))
    (children : ExternalChildren (S.at L) c name ts dc da)
    (selected : Source.extOverloads S.env S.isBase S.mapFree dn name σs = [fd])
    (signature : fd.fnSig S.env = some (ps, [r]))
    (targetMode argsMode : Mode) (ambient : Bool) :
    let target : Expr S.env (S.at L).tys (.contract dn) := ⟨dc.toR, targetMode⟩
    let value : Expr S.env (S.at L).tys (.int Source.IntTy.u256) :=
      (⟨.const (Source.Q.ofInt 0), fun _ => ambient⟩ : Expr S.env (S.at L).tys _).convert ambient
        (.inl (Source.zero_u256 _ _))
    let converted : ConvArgs S.env (S.at L).tys ps :=
      ⟨Source.RArgs.convert ps da.toR (selected_fit selected signature), argsMode⟩
    let built := Expr.externalCall ambient target fd signature value converted
    (.call f args : RawExpr).orderNamed funs = .ok (.call f es) ∧
      ExprX T R (.call f es) (externalSpelling c name ts) ∧
      Typed.infer (S.at L) (externalSpelling c name ts) = some ⟨r, .extCall dc da selected signature⟩ ∧
      built.term = (Typed.extCall dc da selected signature).toR ∧
      built.at [0] = some ⟨.contract dn, target⟩ ∧ built.at [1] = some ⟨.int Source.IntTy.u256, value⟩ ∧
      (Term.expr built.term).at [2] = some (.convArgs converted.term) ∧ built.mode.child 2 = argsMode ∧
      (∀ path, built.at (2 :: path) = converted.at path) ∧
      (∀ (G : Source.Glob S.env) (F : Source.Fr) (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F 0 plan known = Source.EM.halt .timeout) := by
  have run := Normalize.orderNamed_claimed_call (T := T) step descend registered spelled
  exact ⟨run.1, run.2, infer_external children selected signature, rfl,
    (Expr.externalCall_children ..).1, (Expr.externalCall_children ..).2,
    (Expr.externalCall_args ..).1, (Expr.externalCall_args ..).2, fun path => Expr.externalCall_at _ _ _ _ _ _ path, fun G F plan known =>
    Expr.eval_externalCall_zero G F _ _ _ _ _ _ plan known⟩

open AnnotatedExpr in
/-- Value-option form: the payment child is the independently annotated value under its real
implicit conversion, with the payable guard retained by inference. -/
theorem producer_externalValue {T : Tables} {R : Registry}
    {funs f args es entry c name v ts σs dn σ fd ps r}
    {dc : Typed (S.at L) c (.contract dn)} {dv : Typed (S.at L) v σ} {da : TypedArgs (S.at L) ts σs}
    (step : Normalize.orderNamedStep funs (.call f args) = .ok (.call f args))
    (descend : args.mapM (RawExpr.mapMFuel (Normalize.orderNamedStep funs)
      (Normalize.orderNamedFuel (.call f args))) = .ok es)
    (registered : R.lookup f = some entry) (spelled : entry.spell es = some (externalValueSpelling c name v ts))
    (children : ExternalValueChildren (S.at L) c name v ts dc dv da)
    (fit : σ.implicit S.isBase S.mapFree (.int Source.IntTy.u256) = true)
    (selected : Source.extOverloads S.env S.isBase S.mapFree dn name σs = [fd])
    (signature : fd.fnSig S.env = some (ps, [r])) (payable : fd.fnMut = some .payable)
    (targetMode valueMode argsMode : Mode) (ambient : Bool) :
    let target : Expr S.env (S.at L).tys (.contract dn) := ⟨dc.toR, targetMode⟩
    let paid : Expr S.env (S.at L).tys σ := ⟨dv.toR, valueMode⟩
    let value := paid.convert ambient (.inl fit)
    let converted : ConvArgs S.env (S.at L).tys ps :=
      ⟨Source.RArgs.convert ps da.toR (selected_fit selected signature), argsMode⟩
    let built := Expr.externalCall ambient target fd signature value converted
    (.call f args : RawExpr).orderNamed funs = .ok (.call f es) ∧
      ExprX T R (.call f es) (externalValueSpelling c name v ts) ∧
      Typed.infer (S.at L) (externalValueSpelling c name v ts) =
        some ⟨r, .extCallValue dc dv fit da selected signature payable⟩ ∧
      built.term = (Typed.extCallValue dc dv fit da selected signature payable).toR ∧
      built.at [0] = some ⟨.contract dn, target⟩ ∧ built.at [1, 0] = some ⟨σ, paid⟩ ∧
      (Term.expr built.term).at [2] = some (.convArgs converted.term) ∧ built.mode.child 2 = argsMode ∧
      (∀ path, built.at (2 :: path) = converted.at path) ∧
      (∀ (G : Source.Glob S.env) (F : Source.Fr) (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F 0 plan known = Source.EM.halt .timeout) := by
  have run := Normalize.orderNamed_claimed_call (T := T) step descend registered spelled
  exact ⟨run.1, run.2, infer_externalValue children fit selected signature payable, rfl,
    (Expr.externalCall_children ..).1, rfl, (Expr.externalCall_args ..).1, (Expr.externalCall_args ..).2,
    fun path => Expr.externalCall_at _ _ _ _ _ _ path, fun G F plan known => Expr.eval_externalCall_zero G F ..⟩

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference
