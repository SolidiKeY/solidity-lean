import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.Access
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarConversion
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.NameSelection

/-! Source child inference for scalar initializers rooted in a literal, an environment read
or an expression the producer constant-folds. The initializer enters scalar capture after the
producer's actual `RawExpr.foldConst`; the Source equation is derived at the production context
`S.at L`, both at the canonical spelling of the folded literal (`scalarInit_folded`) and at the
user's own spelling of the original tree (`scalarInit_folded_original`), with the wrapper's fuel
`a.nodes.length + 1` (`Typed.infer`, `infer_eq`). Literal and Boolean leaves bypass capture; environment
leaves keep the actual capture `Outcome`. Every declaration verdict is Source's own conversion
check (`ScalarKind.decl_result`); for integer kinds it is exactly `Q.FitsInt` of the folded
value, so oversized, fractional and negative-at-unsigned initializers stay refused. No
inference equation, `InferCompleteT`, faithfulness, decoding or the universal
rational-initializer execution obligation is assumed. The target
`Solidity.Goals.lowerLoopsCorrect` remains Unstated (H3285). -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference

open Source (Syn STy Typed)
open CallSpellExt Capture

variable {T : Tables} {R : Registry}

/-! ## The producer's folded literal and its canonical spelling -/

/-- The raw literal `foldConst` emits for an integer value. -/
def litRaw (k : Int) : RawExpr := if k < 0 then .unop .neg (.num k.natAbs) else .num k.toNat

/-- Its canonical Source spelling. -/
def litSyn : Int → Syn .expr
  | .ofNat n => Decode.num n
  | .negSucc n => .unaryPrefix .neg (Decode.num (n + 1))

theorem litRaw_ofNat (n : Nat) : litRaw (.ofNat n) = .num n := by
  simp [litRaw]

theorem litRaw_negSucc (n : Nat) : litRaw (.negSucc n) = .unop .neg (.num (n + 1)) := by
  simp only [litRaw, Int.negSucc_lt_zero, ↓reduceIte]; rfl

theorem spell_litRaw (k : Int) : ExprX T R (litRaw k) (litSyn k) := by
  cases k with
  | ofNat n => rw [litRaw_ofNat]; exact .num n
  | negSucc n => rw [litRaw_negSucc]; exact .neg (.num (n + 1))

theorem litSyn_const (k : Int) : (litSyn k).const = some (Source.Q.ofInt k) := by
  cases k with
  | ofNat n =>
    change some (Source.NumLit.dec n 0 0).value = _
    simp [Source.NumLit.value, Source.Q.ofInt]
  | negSucc n =>
    change (some (Source.NumLit.dec (n + 1) 0 0).value).map Source.Q.neg = _
    simp [Source.NumLit.value, Source.Q.neg, Source.Q.ofInt, Int.negSucc_eq]

/-- A folded literal is a rational constant at every positive fuel. -/
theorem inferN_litSyn {Γ : Source.Ctx} {n : Nat} (k : Int) :
    Typed.inferN (n + 1) Γ (litSyn k) =
      some ⟨.rational (Source.Q.ofInt k), .const (litSyn_const k) (by cases k <;> rfl)
        (by cases k <;> rfl)⟩ :=
  ArithmeticInference.inferN_const _ _ _

/-- The actual fold of a raw rational tree: refused unless integral, else the literal of
the exact quotient. -/
theorem foldConst_result {e out : RawExpr} {an ad : Int} (raw : e.constRat? = some (an, ad))
    (run : e.foldConst = .ok out) : ad ≠ 0 ∧ an % ad = 0 ∧ out = litRaw (an / ad) := by
  unfold RawExpr.foldConst at run
  rw [raw] at run
  dsimp only at run
  split at run
  · cases run
  · rename_i accepted
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, Decidable.not_not]
      at accepted
    exact ⟨accepted.1, accepted.2, (Except.ok.inj run).symm⟩

/-- A fractional raw constant is refused by the producer before capture. -/
theorem foldConst_fraction {e : RawExpr} {an ad : Int} (raw : e.constRat? = some (an, ad))
    (fraction : an % ad ≠ 0) : e.foldConst = .error "a non-integral rational constant" :=
  Normalize.foldConst_fraction_refused raw (by simp [fraction])

/-! ## Canonical spellings of the leaves -/

theorem spell_num {n : Nat} {a : Syn .expr} (h : ExprX T R (.num n) a) : a = Decode.num n := by
  cases h; rfl

theorem spell_bool {b : Bool} {a : Syn .expr} (h : ExprX T R (.bool b) a) :
    a = .lit (.bool b) := by
  cases h; rfl

theorem spell_env {k : EnvKey} {a : Syn .expr} (h : ExprX T R (.env k) a) : T.env k = some a := by
  cases h with
  | env h => exact h

theorem spell_litRaw_eq {k : Int} {a : Syn .expr} (h : ExprX T R (litRaw k) a) : a = litSyn k := by
  cases k with
  | ofNat n => rw [litRaw_ofNat] at h; cases h; rfl
  | negSucc n => rw [litRaw_negSucc] at h; cases h with | neg h => cases h; rfl

/-! ## Declaration verdicts -/

/-- A rational initializer converts to an integer kind exactly when its value fits: integral,
within the width's range (hence nonnegative at unsigned widths). -/
theorem rational_integer_verdict (S : Source.Ctx) (q : Source.Q) (i : Source.IntTy) :
    (STy.rational q).implicit S.isBase S.mapFree (ScalarKind.integer i).ty = decide (q.FitsInt i) :=
  rfl

/-- A fractional value fits no integer type. -/
theorem fraction_not_fits {q : Source.Q} {an ad : Int}
    (cross : q.num * ad = an * (q.den : Int)) (fraction : an % ad ≠ 0) (i : Source.IntTy) :
    ¬q.FitsInt i := by
  intro ⟨integral, _⟩
  apply fraction
  have den : (q.den : Int) ∣ q.num := Int.dvd_of_emod_eq_zero (by simpa [Source.Q.isInt] using integral)
  obtain ⟨c, hc⟩ := den
  have pos : (q.den : Int) ≠ 0 := by have := q.den_pos; omega
  have : an = c * ad := by
    apply Int.eq_of_mul_eq_mul_right pos
    rw [← cross, hc]; ac_rfl
  rw [this]; exact Int.mul_emod_left c ad

variable (C : Contract) [FreshNames] (S : Source.Ctx) (L : List (String × STy))
  {sc : ElabScope} {locals locals1 : ECtx} {next next1 : Nat} {memo memo1 : CallMemo}
  {out : SProg C × RawExpr}

/-! ## Literal and folded roots -/

/-- An initializer the producer folds (a numeral, a negated numeral or folded arithmetic):
the exact integral quotient of `constRat?`, capture bypass, the canonical spelling of the
folded literal, its rational `Typed.infer` equation and resolved constant, and Source's own
verdict at every scalar kind. -/
theorem scalarInit_folded {e lit : RawExpr} {an ad : Int} {a : Syn .expr}
    (raw : e.constRat? = some (an, ad)) (fold : e.foldConst = .ok lit)
    (spelled : ExprX T R lit a) (kind : ScalarKind) (z : String) :
    let q := Source.Q.ofInt (an / ad)
    let d : Typed (S.at L) (litSyn (an / ad)) (.rational q) :=
      .const (litSyn_const _) (by cases an / ad <;> rfl) (by cases an / ad <;> rfl)
    ad ≠ 0 ∧ an % ad = 0 ∧ lit = litRaw (an / ad) ∧
      captureExpr C lit sc (locals, next) memo = .ok ((([], lit), (locals, next)), memo) ∧
      a = litSyn (an / ad) ∧ Typed.infer (S.at L) (litSyn (an / ad)) = some ⟨_, d⟩ ∧
      d.toR = .const q ∧
      ScalarDeclResult kind S L z (litSyn (an / ad))
        ((STy.rational q).implicit S.isBase S.mapFree kind.ty) := by
  obtain ⟨nonzero, integral, rfl⟩ := foldConst_result raw fold
  refine ⟨nonzero, integral, rfl, capture_literal_eq C _ (by unfold litRaw; split <;> rfl) _ _ _ _,
    spell_litRaw_eq spelled, inferN_litSyn _, rfl, kind.decl_result S L z (inferN_litSyn _)⟩

omit [FreshNames] in
theorem litRaw_inj {j k : Int} (h : litRaw j = litRaw k) : j = k := by
  cases j <;> cases k <;> simp only [litRaw_ofNat, litRaw_negSucc] at h <;> cases h <;> rfl

omit [FreshNames] in
/-- The same folded initializer at the user's own spelling `s` of the original raw tree:
Source either refuses it (a bounded intermediate) or infers the producer's folded value
`an / ad` as a resolved constant, with Source's own verdict at every scalar kind. -/
theorem scalarInit_folded_original {e lit : RawExpr} {an ad : Int} {s : Syn .expr}
    (raw : e.constRat? = some (an, ad)) (fold : e.foldConst = .ok lit)
    (spelled : ExprX T R e s) (kind : ScalarKind) (z : String) :
    Typed.infer (S.at L) s = none ∨
      ∃ d : Typed (S.at L) s (.rational (Source.Q.ofInt (an / ad))),
        Typed.infer (S.at L) s = some ⟨_, d⟩ ∧ d.toR = .const (Source.Q.ofInt (an / ad)) ∧
        ScalarDeclResult kind S L z s
          ((STy.rational (Source.Q.ofInt (an / ad))).implicit S.isBase S.mapFree kind.ty) := by
  cases inferred : Typed.infer (S.at L) s with
  | none => exact .inl rfl
  | some r =>
    obtain ⟨τ, d⟩ := r
    obtain ⟨q, constant, rfl, erased⟩ := Normalize.constRat_typed_constant spelled raw d
    obtain ⟨_, _, output⟩ := foldConst_result raw fold
    have value : q = Source.Q.ofInt (an / ad) := by
      rcases Normalize.foldConst_source_value spelled constant fold with same | ⟨k, rfl, folded⟩
      · subst same
        cases (spell_litRaw_eq (output ▸ spelled))
        exact Option.some.inj (constant.symm.trans (litSyn_const _))
      · exact congrArg _ (litRaw_inj (folded.symm.trans output))
    subst value
    exact .inr ⟨d, rfl, eq_of_heq erased, kind.decl_result S L z inferred⟩

omit [FreshNames] in
/-- A fractional raw constant: the producer refuses it, and Source either refuses the
original spelling or infers a rational that no integer declaration accepts. -/
theorem scalarInit_fraction_refused {e : RawExpr} {an ad : Int} {s : Syn .expr}
    (raw : e.constRat? = some (an, ad)) (spelled : ExprX T R e s)
    (fraction : an % ad ≠ 0) (i : Source.IntTy) (z : String) :
    e.foldConst = .error "a non-integral rational constant" ∧
      Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl (.elem (ScalarKind.integer i).elem) none z) (.some s)) = none := by
  refine ⟨foldConst_fraction raw fraction, ?_⟩
  cases inferred : Typed.infer (S.at L) s with
  | none =>
    simp only [Source.StmtD.inferSimple]
    split <;> simp_all
  | some r =>
    obtain ⟨τ, d⟩ := r
    obtain ⟨q, constant, rfl, _⟩ := Normalize.constRat_typed_constant spelled raw d
    have cross := Normalize.constRat_source_cross spelled raw constant
    have verdict := (ScalarKind.integer i).decl_result S L z inferred
    rw [rational_integer_verdict, decide_eq_false (fraction_not_fits cross fraction i)]
      at verdict
    exact verdict.refused

/-- A Boolean literal bypasses capture and infers at `bool`. -/
theorem scalarInit_bool {b : Bool} {a : Syn .expr} (spelled : ExprX T R (.bool b) a)
    (kind : ScalarKind) (z : String) :
    captureExpr C (.bool b) sc (locals, next) memo = .ok ((([], .bool b), (locals, next)), memo) ∧
      a = .lit (.bool b) ∧ Typed.infer (S.at L) (.lit (.bool b)) = some ⟨.bool, .bool b⟩ ∧
      ScalarDeclResult kind S L z (.lit (.bool b)) (STy.bool.implicit S.isBase S.mapFree kind.ty) :=
  ⟨capture_bool_eq C b _ _ _ _, spell_bool spelled, rfl, kind.decl_result S L z rfl⟩

/-! ## Environment roots -/

/-- An environment read spelled as an admitted magic member (`msg.sender`, `msg.value`,
`block.timestamp`), with the live `msg.value` payability guard. -/
theorem scalarInit_envMagic {k : EnvKey} {a : Syn .expr} {g m feature} {b : Source.Builtin} {τ}
    (run : captureExpr C (.env k) sc (locals, next) memo = .ok ((out, (locals1, next1)), memo1))
    (spelled : ExprX T R (.env k) a) (table : T.env k = some (.member (.ident g) m))
    (resolved : (S.at L).resolve g = some (.builtin b))
    (admitted : b.memberStatus m = some (.admitted feature)) (type : b.memberTy m = some τ)
    (valueGuard : (b == .msg && m == "value" && !(S.at L).msgValue) = false)
    (kind : ScalarKind) (z : String) :
    (memo1 = memo ∧ Outcome C (.env k) locals next out locals1 next1) ∧
      a = .member (.ident g) m ∧
      Typed.infer (S.at L) (.member (.ident g) m) =
        some ⟨τ, .magic resolved admitted type valueGuard⟩ ∧
      ScalarDeclResult kind S L z (.member (.ident g) m) (τ.implicit S.isBase S.mapFree kind.ty) :=
  ⟨entry C run, Option.some.inj ((spell_env spelled).symm.trans table),
    inferN_magic resolved admitted type valueGuard,
    kind.decl_result S L z (inferN_magic resolved admitted type valueGuard)⟩

omit [FreshNames] in
/-- A builtin namespace other than `this` is no expression. -/
theorem inferN_msg_ident {Γ : Source.Ctx} {g : String} (n : Nat)
    (resolved : Γ.resolve g = some (.builtin .msg)) : Typed.inferN n Γ (.ident g) = none := by
  cases n with
  | zero => rfl
  | succ n =>
    show Option.orElse none _ = _
    simp only [Option.orElse]
    split <;> simp_all

omit [FreshNames] in
/-- The `msg.value` guard refuses the read outside a payable context. -/
theorem scalarInit_msgValue_refused {g : String}
    (resolved : (S.at L).resolve g = some (.builtin .msg)) (nonpayable : (S.at L).msgValue = false) :
    Typed.infer (S.at L) (.member (.ident g) "value") = none := by
  show (Source.tryMagic _ g "value").orElse _ = _
  unfold Source.tryMagic
  split
  · rename_i b hr
    cases resolved.symm.trans hr
    simp [nonpayable, inferN_msg_ident _ resolved]
    split <;> rfl
  · rename_i hr; exact absurd resolved (hr _)

/-- The own-address read `address(this)` inside a contract. -/
theorem scalarInit_selfAddress {k : EnvKey} {a : Syn .expr} {c : String}
    (run : captureExpr C (.env k) sc (locals, next) memo = .ok ((out, (locals1, next1)), memo1))
    (spelled : ExprX T R (.env k) a) (table : T.env k = some thisAddress)
    (resolved : (S.at L).resolve "this" = some (.builtin .this)) (scope : (S.at L).scope = some c)
    (kind : ScalarKind) (z : String) :
    (memo1 = memo ∧ Outcome C (.env k) locals next out locals1 next1) ∧ a = thisAddress ∧
      Typed.infer (S.at L) thisAddress =
        some ⟨.address false, Version.Self.typedAddress _ resolved scope⟩ ∧
      ScalarDeclResult kind S L z thisAddress
        ((STy.address false).implicit S.isBase S.mapFree kind.ty) :=
  ⟨entry C run, Option.some.inj ((spell_env spelled).symm.trans table),
    inferN_thisAddress resolved scope, kind.decl_result S L z (inferN_thisAddress resolved scope)⟩

/-- The own-balance read `address(this).balance` inside a contract. -/
theorem scalarInit_selfBalanceRead {k : EnvKey} {a : Syn .expr} {c : String}
    (run : captureExpr C (.env k) sc (locals, next) memo = .ok ((out, (locals1, next1)), memo1))
    (spelled : ExprX T R (.env k) a) (table : T.env k = some thisBalance)
    (resolved : (S.at L).resolve "this" = some (.builtin .this)) (scope : (S.at L).scope = some c)
    (kind : ScalarKind) (z : String) :
    (memo1 = memo ∧ Outcome C (.env k) locals next out locals1 next1) ∧ a = thisBalance ∧
      Typed.infer (S.at L) thisBalance =
        some ⟨.int Source.IntTy.u256, Version.Self.typedBalance _ resolved scope⟩ ∧
      ScalarDeclResult kind S L z thisBalance
        ((STy.int Source.IntTy.u256).implicit S.isBase S.mapFree kind.ty) :=
  ⟨entry C run, Option.some.inj ((spell_env spelled).symm.trans table),
    inferN_thisBalance resolved scope, kind.decl_result S L z (inferN_thisBalance resolved scope)⟩

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference
