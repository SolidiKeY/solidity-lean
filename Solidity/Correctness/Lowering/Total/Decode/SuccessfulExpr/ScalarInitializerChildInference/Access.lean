import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Base
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Normalize
import Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr.IndexedAccess
import Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr.Projections

/-! Source child inference for non-name scalar initializers rooted in indexed access or a
projection. The initializer enters the actual scalar capture unchanged; the Source equation
is derived at the production context `S.at L`, the canonical spelling and the wrapper's
predecessor fuel `a.nodes.length`. Child equations (`baseInfer`, `indexInfer`, `childInfer`)
are explicit local obligations at that fuel, discharged by the composing step. No root
equation, `InferCompleteT`, faithfulness, decoding or correspondence is assumed; the parent
declaration conversion is not described. The target `Solidity.Goals.lowerLoopsCorrect`
remains Unstated (H3285). -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference

open Source (Syn STy Typed)
open CallSpellExt Capture
open Normalize (memberMagic)

variable {T : Tables} {R : Registry} {Γ : Source.Ctx} {n : Nat}

/-! ## Canonical spelling and producer entry -/

/-- Raw index access has only the canonical `a[k]` spelling with spelled children. -/
theorem spell_index {b k : RawExpr} {a : Syn .expr} (h : ExprX T R (.index b k) a) :
    ∃ b' k', a = .index b' (.some k') ∧ ExprX T R b b' ∧ ExprX T R k k' := by
  cases h with
  | index hb hk => exact ⟨_, _, rfl, hb, hk⟩

/-- Raw field access, including `balance`, has only the canonical member spelling. -/
theorem spell_field {b : RawExpr} {f : String} {a : Syn .expr} (h : ExprX T R (.field b f) a) :
    ∃ b', a = .member b' f ∧ ExprX T R b b' := by
  cases h with
  | field _ hb => exact ⟨_, rfl, hb⟩

/-- The actual scalar-capture run fixes memo and the exact producer outcome. -/
theorem entry (C : Contract) [FreshNames] {e : RawExpr} {sc locals next memo out locals1 next1 memo1}
    (run : captureExpr C e sc (locals, next) memo = .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧ Outcome C e locals next out locals1 next1 :=
  let h := captureExpr_success C e sc locals next memo out locals1 next1 memo1 run
  ⟨h.1, h.2.1⟩

/-- The wrapper's fuel is the predecessor fuel plus one. -/
theorem infer_eq (a : Syn .expr) : Typed.infer Γ a = Typed.inferN (a.nodes.length + 1) Γ a := rfl

/-! ## Root inference steps -/

/-- A child inferred at a non-contract type is not a builtin namespace: magic is refused. -/
theorem magic_none {b : Syn .expr} {τ : STy} {d : Typed Γ b τ} (f : String)
    (child : Typed.inferN n Γ b = some ⟨τ, d⟩) (notContract : ∀ c, τ ≠ .contract c) :
    memberMagic Γ b f = none := by
  cases b <;> try rfl
  rename_i g
  cases n with
  | zero => cases child
  | succ n =>
    unfold memberMagic Source.tryMagic
    dsimp only
    split
    · rename_i b hr
      exfalso
      revert child
      show (Option.orElse none _) = _ → _
      simp only [Option.orElse]
      split <;> simp_all
      intro _
      split
      · intro h
        cases (Sigma.mk.inj (Option.some.inj h)).1
        exact notContract _ rfl
      · simp
    · rfl

theorem inferN_member {a : Syn .expr} {l dn f i τ} {da : Typed Γ a (.struct l dn)}
    (child : Typed.inferN n Γ a = some ⟨.struct l dn, da⟩)
    (field : Γ.env.fieldAt dn l f = some (i, τ)) :
    Typed.inferN (n + 1) Γ (.member a f) = some ⟨τ, .member da field⟩ := by
  show (memberMagic Γ a f).orElse _ = _
  rw [magic_none f child (fun _ h => by cases h), Option.orElse_none, child]
  dsimp only [bind, Option.bind, STy.lengthTy]
  split
  · rename_i j σ selected
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (selected.symm.trans field))
    rfl
  · rename_i failed
    cases failed.symm.trans field

theorem inferN_member_refused {a : Syn .expr} {l dn f} {da : Typed Γ a (.struct l dn)}
    (child : Typed.inferN n Γ a = some ⟨.struct l dn, da⟩)
    (field : Γ.env.fieldAt dn l f = none) :
    Typed.inferN (n + 1) Γ (.member a f) = none := by
  show (memberMagic Γ a f).orElse _ = _
  rw [magic_none f child (fun _ h => by cases h), Option.orElse_none, child]
  dsimp only [bind, Option.bind, STy.lengthTy]
  split
  · rename_i j σ selected
    cases selected.symm.trans field
  · rfl

theorem inferN_balance {a : Syn .expr} {p} {da : Typed Γ a (.address p)}
    (child : Typed.inferN n Γ a = some ⟨.address p, da⟩) :
    Typed.inferN (n + 1) Γ (.member a "balance") = some ⟨.int Source.IntTy.u256, .balance da⟩ := by
  show (memberMagic Γ a "balance").orElse _ = _
  rw [magic_none "balance" child (fun _ h => by cases h), Option.orElse_none, child]
  rfl

theorem inferN_payable {a : Syn .expr} {σ} {da : Typed Γ a σ}
    (child : Typed.inferN n Γ a = some ⟨σ, da⟩) (allowed : σ.isPayableArg = true) :
    Typed.inferN (n + 1) Γ (.payableConv (.positional (.cons a .nil))) =
      some ⟨.address true, .payable da allowed⟩ :=
  show (Typed.inferN n Γ a >>= _) = _ from by simp [child, allowed]

theorem inferN_payable_refused {a : Syn .expr} {σ} {da : Typed Γ a σ}
    (child : Typed.inferN n Γ a = some ⟨σ, da⟩) (refused : σ.isPayableArg = false) :
    Typed.inferN (n + 1) Γ (.payableConv (.positional (.cons a .nil))) = none :=
  show (Typed.inferN n Γ a >>= _) = _ from by simp [child, refused]

/-- A refused base or index child refuses every index root. -/
theorem inferN_index_child_refused {a i : Syn .expr}
    (child : Typed.inferN n Γ a = none ∨ Typed.inferN n Γ i = none) :
    Typed.inferN (n + 1) Γ (.index a (.some i)) = none := by
  show (Typed.inferN n Γ a >>= _) = _
  rcases child with h | h
  · simp [h]
  · cases ha : Typed.inferN n Γ a with
    | none => rfl
    | some r => simp [h]

/-- With no admitted magic member, a refused receiver refuses member and balance roots. -/
theorem inferN_member_child_refused {a : Syn .expr} {f : String}
    (magic : memberMagic Γ a f = none) (child : Typed.inferN n Γ a = none) :
    Typed.inferN (n + 1) Γ (.member a f) = none := by
  show (memberMagic Γ a f).orElse _ = _
  rw [magic, Option.orElse_none, child]; rfl

/-- A refused payable argument refuses the conversion. -/
theorem inferN_payable_child_refused {a : Syn .expr} (child : Typed.inferN n Γ a = none) :
    Typed.inferN (n + 1) Γ (.payableConv (.positional (.cons a .nil))) = none :=
  show (Typed.inferN n Γ a >>= _) = _ from by simp [child]

/-! ## Scalar initializers at the production context

Each theorem takes the actual capture run of the unchanged raw initializer, the spelled
children and their local inference equations at the parent's predecessor fuel. It returns the
producer entry, the canonical spelling, the root `Typed.infer` equation and the annotated root
assembled by the landed exports from the children's own modes; `Expr.eval_*` gives its
evaluation with both children run in Source order at predecessor fuel. -/

/-- Annotate a Source child derivation with its own evaluation modes. -/
abbrev ann {a : Syn .expr} {τ : STy} (d : Typed Γ a τ) (m : AnnotatedExpr.Mode) :
    AnnotatedExpr.Expr Γ.env Γ.tys τ := ⟨d.toR, m⟩

variable (C : Contract) [FreshNames] (S : Source.Ctx) (L : List (String × STy))
  {sc : ElabScope} {locals locals1 : ECtx} {next next1 : Nat} {memo memo1 : CallMemo}
  {out : SProg C × RawExpr}

/-- `b[k]` over an array keeps the index-type and static-bound checks. -/
theorem scalarInit_indexArray {b k : RawExpr} {b' k' : Syn .expr} {l len τ σ}
    {da : Typed (S.at L) b' (.array l τ len)} {di : Typed (S.at L) k' σ}
    (run : captureExpr C (.index b k) sc (locals, next) memo = .ok ((out, (locals1, next1)), memo1))
    (spellBase : ExprX T R b b') (spellIndex : ExprX T R k k')
    (baseInfer : Typed.inferN (Syn.index b' (.some k')).nodes.length (S.at L) b' = some ⟨_, da⟩)
    (indexInfer : Typed.inferN (Syn.index b' (.some k')).nodes.length (S.at L) k' = some ⟨σ, di⟩)
    (index : σ.isIndex = true) (bounds : Source.inBounds σ len = true)
    (checked : Bool) (ma mi : AnnotatedExpr.Mode) :
    let dt : Typed (S.at L) (.index b' (.some k')) τ := .indexArray da di index bounds
    (memo1 = memo ∧ Outcome C (.index b k) locals next out locals1 next1) ∧
      ExprX T R (.index b k) (.index b' (.some k')) ∧
      Typed.infer (S.at L) (.index b' (.some k')) = some ⟨τ, dt⟩ ∧
      (AnnotatedExpr.Expr.indexArray checked (ann da ma) (ann di mi) index).erase = dt.toR :=
  ⟨entry C run, .index spellBase spellIndex, inferN_indexArray baseInfer indexInfer index bounds, rfl⟩

omit [FreshNames] in
/-- Array refusal: a non-index key or a statically out-of-bounds key. -/
theorem scalarInit_indexArray_refused {b' k' : Syn .expr} {l len τ σ}
    {da : Typed (S.at L) b' (.array l τ len)} {di : Typed (S.at L) k' σ}
    (baseInfer : Typed.inferN (Syn.index b' (.some k')).nodes.length (S.at L) b' = some ⟨_, da⟩)
    (indexInfer : Typed.inferN (Syn.index b' (.some k')).nodes.length (S.at L) k' = some ⟨σ, di⟩)
    (refused : σ.isIndex = false ∨ Source.inBounds σ len = false) :
    Typed.infer (S.at L) (.index b' (.some k')) = none := by
  show (Typed.inferN _ _ b' >>= _) = _
  rcases refused with h | h <;> simp [baseInfer, indexInfer, h]

/-- `b[k]` over a mapping converts the key implicitly to the declared key type. -/
theorem scalarInit_indexMapping {b k : RawExpr} {b' k' : Syn .expr} {κ τ σ}
    {da : Typed (S.at L) b' (.mapping κ τ)} {di : Typed (S.at L) k' σ}
    (run : captureExpr C (.index b k) sc (locals, next) memo = .ok ((out, (locals1, next1)), memo1))
    (spellBase : ExprX T R b b') (spellIndex : ExprX T R k k')
    (baseInfer : Typed.inferN (Syn.index b' (.some k')).nodes.length (S.at L) b' = some ⟨_, da⟩)
    (indexInfer : Typed.inferN (Syn.index b' (.some k')).nodes.length (S.at L) k' = some ⟨σ, di⟩)
    (conversion : σ.implicit (S.at L).isBase (S.at L).mapFree κ = true)
    (checked : Bool) (ma mi : AnnotatedExpr.Mode) :
    let dt : Typed (S.at L) (.index b' (.some k')) τ := .indexMapping da di conversion
    (memo1 = memo ∧ Outcome C (.index b k) locals next out locals1 next1) ∧
      ExprX T R (.index b k) (.index b' (.some k')) ∧
      Typed.infer (S.at L) (.index b' (.some k')) = some ⟨τ, dt⟩ ∧
      (AnnotatedExpr.Expr.indexMapping checked (ann da ma)
        ((ann di mi).convert checked (.inl conversion))).erase = dt.toR :=
  ⟨entry C run, .index spellBase spellIndex, inferN_indexMapping baseInfer indexInfer conversion, rfl⟩

omit [FreshNames] in
/-- Mapping refusal: the key does not convert implicitly. -/
theorem scalarInit_indexMapping_refused {b' k' : Syn .expr} {κ τ σ}
    {da : Typed (S.at L) b' (.mapping κ τ)} {di : Typed (S.at L) k' σ}
    (baseInfer : Typed.inferN (Syn.index b' (.some k')).nodes.length (S.at L) b' = some ⟨_, da⟩)
    (indexInfer : Typed.inferN (Syn.index b' (.some k')).nodes.length (S.at L) k' = some ⟨σ, di⟩)
    (refused : σ.implicit (S.at L).isBase (S.at L).mapFree κ = false) :
    Typed.infer (S.at L) (.index b' (.some k')) = none := by
  show (Typed.inferN _ _ b' >>= _) = _
  simp [baseInfer, indexInfer, refused]

/-- `b[k]` over dynamic or fixed bytes keeps the index-type and static-bound checks. -/
theorem scalarInit_indexBytes {b k : RawExpr} {b' k' : Syn .expr} {τ σ}
    {da : Typed (S.at L) b' τ} {di : Typed (S.at L) k' σ}
    (run : captureExpr C (.index b k) sc (locals, next) memo = .ok ((out, (locals1, next1)), memo1))
    (spellBase : ExprX T R b b') (spellIndex : ExprX T R k k')
    (baseInfer : Typed.inferN (Syn.index b' (.some k')).nodes.length (S.at L) b' = some ⟨τ, da⟩)
    (indexInfer : Typed.inferN (Syn.index b' (.some k')).nodes.length (S.at L) k' = some ⟨σ, di⟩)
    (bytes : (match (generalizing := false) τ with
      | .bytes _ => true | .fixedBytes _ _ => true | _ => false) = true)
    (index : σ.isIndex = true)
    (bounds : Source.inBounds σ (match (generalizing := false) τ with
      | .fixedBytes k _ => some k | _ => none) = true)
    (checked : Bool) (ma mi : AnnotatedExpr.Mode) :
    let dt : Typed (S.at L) (.index b' (.some k')) (.fixedBytes 1 (by decide)) :=
      .indexBytes da bytes di index bounds
    (memo1 = memo ∧ Outcome C (.index b k) locals next out locals1 next1) ∧
      ExprX T R (.index b k) (.index b' (.some k')) ∧
      Typed.infer (S.at L) (.index b' (.some k')) = some ⟨_, dt⟩ ∧
      (AnnotatedExpr.Expr.indexBytes checked (ann da ma) (ann di mi) index).erase = dt.toR :=
  ⟨entry C run, .index spellBase spellIndex,
    inferN_indexBytes baseInfer indexInfer bytes index bounds, rfl⟩

omit [FreshNames] in
/-- Bytes refusal: a non-index key or a statically out-of-bounds fixed-bytes key. -/
theorem scalarInit_indexBytes_refused {b' k' : Syn .expr} {τ σ}
    {da : Typed (S.at L) b' τ} {di : Typed (S.at L) k' σ}
    (baseInfer : Typed.inferN (Syn.index b' (.some k')).nodes.length (S.at L) b' = some ⟨τ, da⟩)
    (indexInfer : Typed.inferN (Syn.index b' (.some k')).nodes.length (S.at L) k' = some ⟨σ, di⟩)
    (bytes : (match (generalizing := false) τ with
      | .bytes _ => true | .fixedBytes _ _ => true | _ => false) = true)
    (refused : σ.isIndex = false ∨ Source.inBounds σ (match (generalizing := false) τ with
      | .fixedBytes k _ => some k | _ => none) = false) :
    Typed.infer (S.at L) (.index b' (.some k')) = none := by
  show (Typed.inferN _ _ b' >>= _) = _
  cases τ <;> dsimp at bytes refused <;> cases bytes <;>
    rcases refused with h | h <;> simp [baseInfer, indexInfer, h]

/-- `b.f` on a struct receiver selects the declared field; magic cannot intervene. -/
theorem scalarInit_member {b : RawExpr} {b' : Syn .expr} {f : String} {l dn i τ}
    {da : Typed (S.at L) b' (.struct l dn)}
    (run : captureExpr C (.field b f) sc (locals, next) memo = .ok ((out, (locals1, next1)), memo1))
    (spellBase : ExprX T R b b')
    (baseInfer : Typed.inferN (Syn.member b' f).nodes.length (S.at L) b' = some ⟨_, da⟩)
    (field : (S.at L).env.fieldAt dn l f = some (i, τ)) (checked : Bool) (ma : AnnotatedExpr.Mode) :
    let dt : Typed (S.at L) (.member b' f) τ := .member da field
    (memo1 = memo ∧ Outcome C (.field b f) locals next out locals1 next1) ∧
      ExprX T R (.field b f) (.member b' f) ∧
      Typed.infer (S.at L) (.member b' f) = some ⟨τ, dt⟩ ∧
      (AnnotatedExpr.Expr.member checked (ann da ma) i
        (Source.Env.fieldTy?_of_fieldAt field)).erase = dt.toR :=
  ⟨entry C run, .field f spellBase, inferN_member baseInfer field, rfl⟩

omit [FreshNames] in
/-- Member refusal: the struct declares no such field. -/
theorem scalarInit_member_refused {b' : Syn .expr} {f : String} {l dn}
    {da : Typed (S.at L) b' (.struct l dn)}
    (baseInfer : Typed.inferN (Syn.member b' f).nodes.length (S.at L) b' = some ⟨_, da⟩)
    (field : (S.at L).env.fieldAt dn l f = none) :
    Typed.infer (S.at L) (.member b' f) = none :=
  inferN_member_refused baseInfer field

/-- `b.balance` on a payable or nonpayable address receiver. -/
theorem scalarInit_balance {b : RawExpr} {b' : Syn .expr} {p}
    {da : Typed (S.at L) b' (.address p)}
    (run : captureExpr C (.field b "balance") sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1))
    (spellBase : ExprX T R b b')
    (baseInfer : Typed.inferN (Syn.member b' "balance").nodes.length (S.at L) b' = some ⟨_, da⟩)
    (checked : Bool) (ma : AnnotatedExpr.Mode) :
    let dt : Typed (S.at L) (.member b' "balance") (.int Source.IntTy.u256) := .balance da
    (memo1 = memo ∧ Outcome C (.field b "balance") locals next out locals1 next1) ∧
      ExprX T R (.field b "balance") (.member b' "balance") ∧
      Typed.infer (S.at L) (.member b' "balance") = some ⟨_, dt⟩ ∧
      (AnnotatedExpr.Expr.balance checked (ann da ma)).erase = dt.toR :=
  ⟨entry C run, .field "balance" spellBase, inferN_balance baseInfer, rfl⟩

/-- The producer's only balance root, `address(this).balance`, spells as `thisBalance`;
its receiver `address(this)` enters as a local child equation. A raw `b.balance` on a
non-struct is refused by the producer and reaches `scalarInit_balance` only through
Source spelling. -/
theorem scalarInit_selfBalance {p} {da : Typed (S.at L) thisAddress (.address p)}
    (run : captureExpr C (.env .selfBalance) sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1))
    (spelled : T.env .selfBalance = some thisBalance)
    (childInfer : Typed.inferN thisBalance.nodes.length (S.at L) thisAddress = some ⟨_, da⟩)
    (checked : Bool) (ma : AnnotatedExpr.Mode) :
    let dt : Typed (S.at L) thisBalance (.int Source.IntTy.u256) := .balance da
    (memo1 = memo ∧ Outcome C (.env .selfBalance) locals next out locals1 next1) ∧
      ExprX T R (.env .selfBalance) thisBalance ∧
      Typed.infer (S.at L) thisBalance = some ⟨_, dt⟩ ∧
      (AnnotatedExpr.Expr.balance checked (ann da ma)).erase = dt.toR :=
  ⟨entry C run, .env spelled, inferN_balance childInfer, rfl⟩

/-- `payable(b)` through its registered spelling keeps the Source argument guard. -/
theorem scalarInit_payable {g : String} {args : List RawExpr} {entry' : CallSpelling} {b' : Syn .expr} {σ}
    {da : Typed (S.at L) b' σ}
    (run : captureExpr C (.call g args) sc (locals, next) memo = .ok ((out, (locals1, next1)), memo1))
    (registered : R.lookup g = some entry')
    (spelled : entry'.spell args = some (.payableConv (.positional (.cons b' .nil))))
    (childInfer : Typed.inferN (Syn.payableConv (.positional (.cons b' .nil))).nodes.length
      (S.at L) b' = some ⟨σ, da⟩)
    (allowed : σ.isPayableArg = true) (checked : Bool) (ma : AnnotatedExpr.Mode) :
    let dt : Typed (S.at L) (.payableConv (.positional (.cons b' .nil))) (.address true) :=
      .payable da allowed
    (memo1 = memo ∧ Outcome C (.call g args) locals next out locals1 next1) ∧
      ExprX T R (.call g args) (.payableConv (.positional (.cons b' .nil))) ∧
      Typed.infer (S.at L) (.payableConv (.positional (.cons b' .nil))) = some ⟨_, dt⟩ ∧
      (AnnotatedExpr.Expr.payable checked (ann da ma)).erase = dt.toR :=
  ⟨entry C run, .claimed registered spelled, inferN_payable childInfer allowed, rfl⟩

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference
