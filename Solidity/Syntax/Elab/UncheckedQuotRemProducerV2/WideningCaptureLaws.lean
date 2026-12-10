import Solidity.Syntax.Elab.UncheckedQuotRemProducerV2.CaptureLaws
/-! Reviewed widening capture computation laws. Raw and intrinsic queries remain
separate; parsed collisions, enum refusals and complete state tuples are retained.
These helpers do not establish Source preservation or a public receipt. -/
namespace Solidity.UncheckedQuotRemProducerV2
variable (C : Contract) [FreshNames]
/-- The second widening action derives its actual post-capture query, including
parsed-name collisions, and retains freshness refusal and the full result. -/
theorem castCapture_int_after_capture (Γ : ECtx) (capture b : String) (n k : Nat)
    (hn : n ≤ 256) (hb : Semantics.lookupBy b Γ = some (.val .int n))
    (ib : Idx Γ.toNCtx.ctx (.val .int))
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib)
    (sc : ElabScope) (memo : CallMemo) :
    let after : ECtx := (capture, .val .int 256) :: Γ
    let chosen : Idx after.toNCtx.ctx (.val .int) :=
      if Var.ofName capture = Var.ofName b then .here else .there ib
    castCapture C "int" (.name b) sc (after, k) memo = (do
      checkFresh C after (toString (Var.fresh "se" k))
      pure ((([SStmt.of after.toNCtx (.declLocal .int (.fresh "se" k)
        (some (.simple (.local chosen))))], .name (toString (Var.fresh "se" k))),
        ((toString (Var.fresh "se" k), .val .int 256) :: after, k + 1)), memo)) := by
  let after : ECtx := (capture, .val .int 256) :: Γ
  let width := if b = capture then 256 else n
  let chosen : Idx after.toNCtx.ctx (.val .int) :=
    if Var.ofName capture = Var.ofName b then .here else .there ib
  have bounded : width ≤ 256 := by dsimp [width]; split <;> omega
  have raw : Semantics.lookupBy b after = some (.val .int width) := by
    by_cases same : b = capture <;> simp [after, width, Semantics.lookupBy, same, hb]
  have typed : after.toNCtx.lookupTy (Var.ofName b) = some (.val .int) := by
    rw [int_capture_lookup]
    split <;> simp_all
  have indexed : after.toNCtx.idx (Var.ofName b) (.val .int) = .ok chosen := by
    rw [int_capture_idx]
    dsimp only [chosen]
    split
    · rfl
    · rw [hib]; rfl
  exact castCapture_int_name C after b width k [] bounded raw chosen typed indexed sc memo
/-- Actual positive-depth second widening dispatch, including enum precedence. -/
theorem hoistDepth_int_after_capture (stmt : RawStmt → ElabM (SProg C)) (depth : Nat)
    (Γ : ECtx) (capture b : String) (n k : Nat)
    (hn : n ≤ 256) (hb : Semantics.lookupBy b Γ = some (.val .int n))
    (ib : Idx Γ.toNCtx.ctx (.val .int))
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib)
    (sc : ElabScope) (memo : CallMemo) :
    let after : ECtx := (capture, .val .int 256) :: Γ
    let chosen : Idx after.toNCtx.ctx (.val .int) :=
      if Var.ofName capture = Var.ofName b then .here else .there ib
    hoistDepth C stmt (depth + 2) (.call "int" [.name b]) sc (after, k) memo =
      (match Semantics.lookupBy "int" C.enums with
      | some _ => .error "a int where a uint is expected"
      | none => do
        checkFresh C after (toString (Var.fresh "se" k))
        pure ((([SStmt.of after.toNCtx (.declLocal .int (.fresh "se" k)
          (some (.simple (.local chosen))))], .name (toString (Var.fresh "se" k))),
          ((toString (Var.fresh "se" k), .val .int 256) :: after, k + 1)), memo)) := by
  dsimp only
  rw [hoistDepth_int_name]
  cases he : Semantics.lookupBy "int" C.enums with
  | none => exact castCapture_int_after_capture C Γ capture b n k hn hb ib htb hib sc memo
  | some members =>
    have typed : (ECtx.toNCtx ((capture, .val .int 256) :: Γ)).lookupTy
        (Var.ofName b) = some (.val .int) := by
      rw [int_capture_lookup]
      split <;> simp_all
    have indexed := int_capture_idx Γ capture b
    rw [hib] at indexed
    by_cases same : Var.ofName capture = Var.ofName b
    · simp only [same, ↓reduceIte] at indexed
      exact enumCapture_int_name_error C ((capture, .val .int 256) :: Γ) b members.length k .here typed indexed sc memo
    · simp only [same, ↓reduceIte] at indexed
      exact enumCapture_int_name_error C ((capture, .val .int 256) :: Γ) b members.length k (.there ib) typed indexed sc memo
/-- Actual ordered widening-pair production, retaining parsed aliases and all refusals. -/
theorem hoistPair_int_names_run (stmt : RawStmt → ElabM (SProg C)) (depth : Nat)
    (Γ : ECtx) (a b : String) (n k : Nat) (hn : n ≤ 256)
    (ha : Semantics.lookupBy a Γ = some (.val .int n))
    (hb : Semantics.lookupBy b Γ = some (.val .int n))
    (ia ib : Idx Γ.toNCtx.ctx (.val .int))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib)
    (sc : ElabScope) (memo : CallMemo) :
    let x := toString (Var.fresh "se" k)
    let y := toString (Var.fresh "se" (k + 1))
    let after : ECtx := (x, .val .int 256) :: Γ
    let chosen : Idx after.toNCtx.ctx (.val .int) :=
      if Var.ofName x = Var.ofName b then .here else .there ib
    hoistPairWith C (hoistDepth C stmt (depth + 2))
      (.call "int" [.name a]) (.call "int" [.name b]) sc (Γ, k) memo =
      (match Semantics.lookupBy "int" C.enums with
      | some _ => .error "a int where a uint is expected"
      | none => do
        checkFresh C Γ x
        checkFresh C after y
        pure ((([SStmt.of Γ.toNCtx (.declLocal .int (.fresh "se" k)
            (some (.simple (.local ia)))),
          SStmt.of after.toNCtx (.declLocal .int (.fresh "se" (k + 1))
            (some (.simple (.local chosen))))], .name x, .name y),
          ((y, .val .int 256) :: after, k + 2)), memo)) := by
  dsimp only
  rw [hoistPair_int_names]
  simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure]
  rw [hoistDepth_int_name_run C stmt depth Γ a n k [] hn ha ia hta hia sc memo]
  cases he : Semantics.lookupBy "int" C.enums with
  | some members => rfl
  | none =>
    cases fresh : checkFresh C Γ (toString (Var.fresh "se" k)) with
    | error err => rfl
    | ok result =>
      cases result
      simp only [bind, pure, Except.bind, Except.pure]
      rw [hoistDepth_int_after_capture C stmt depth Γ
        (toString (Var.fresh "se" k)) b n (k + 1) hn hb ib htb hib sc memo]
      rw [he]
      cases second : checkFresh C
        ((toString (Var.fresh "se" k), .val .int 256) :: Γ)
        (toString (Var.fresh "se" (k + 1))) <;> rfl
/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistPair_int_names_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hoistPair_int_names_run
/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistDepth_int_after_capture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hoistDepth_int_after_capture
/-- info: 'Solidity.UncheckedQuotRemProducerV2.castCapture_int_after_capture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms castCapture_int_after_capture
end Solidity.UncheckedQuotRemProducerV2

namespace Solidity.UncheckedQuotRemProducerV2
variable (C : Contract) [FreshNames]
/-- The actual binary schedule emits both captures and keeps dividend/divisor positions. -/
theorem hoistBinop_int_quotient_run (stmt : RawStmt → ElabM (SProg C)) (depth : Nat)
    (Γ : ECtx) (a b : String) (n k : Nat) (hn : n ≤ 256)
    (ha : Semantics.lookupBy a Γ = some (.val .int n))
    (hb : Semantics.lookupBy b Γ = some (.val .int n))
    (ia ib : Idx Γ.toNCtx.ctx (.val .int))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib)
    (sc : ElabScope) (memo : CallMemo) :
    let ltr := C.evalOrder.binaryLeftToRight
    let first := if ltr then ia else ib
    let last := if ltr then ib else ia
    let lastName := if ltr then b else a
    let x := toString (Var.fresh "se" k)
    let y := toString (Var.fresh "se" (k + 1))
    let after : ECtx := (x, .val .int 256) :: Γ
    let chosen : Idx after.toNCtx.ctx (.val .int) :=
      if Var.ofName x = Var.ofName lastName then .here else .there last
    hoistBinopWith C (hoistDepth C stmt (depth + 2)) .div
      (.call "int" [.name a]) (.call "int" [.name b]) sc (Γ, k) memo =
      (match Semantics.lookupBy "int" C.enums with
      | some _ => .error "a int where a uint is expected"
      | none => do
        checkFresh C Γ x
        checkFresh C after y
        pure ((([SStmt.of Γ.toNCtx (.declLocal .int (.fresh "se" k)
            (some (.simple (.local first)))),
          SStmt.of after.toNCtx (.declLocal .int (.fresh "se" (k + 1))
            (some (.simple (.local chosen))))],
          .binop .div (.name (if ltr then x else y)) (.name (if ltr then y else x))),
          ((y, .val .int 256) :: after, k + 2)), memo)) := by
  dsimp only
  unfold hoistBinopWith
  cases order : C.evalOrder.binaryLeftToRight <;>
    simp only [Bool.false_eq_true, ↓reduceIte, bind, pure,
      ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure]
  · rw [hoistPair_int_names_run C stmt depth Γ b a n k hn hb ha ib ia htb hib hta hia sc memo]
    cases enums : Semantics.lookupBy "int" C.enums with
    | some members => rfl
    | none =>
      cases first : checkFresh C Γ (toString (Var.fresh "se" k)) <;>
        cases second : checkFresh C ((toString (Var.fresh "se" k), .val .int 256) :: Γ)
          (toString (Var.fresh "se" (k + 1))) <;> rfl
  · rw [hoistPair_int_names_run C stmt depth Γ a b n k hn ha hb ia ib hta hia htb hib sc memo]
    cases enums : Semantics.lookupBy "int" C.enums with
    | some members => rfl
    | none =>
      cases first : checkFresh C Γ (toString (Var.fresh "se" k)) <;>
        cases second : checkFresh C ((toString (Var.fresh "se" k), .val .int 256) :: Γ)
          (toString (Var.fresh "se" (k + 1))) <;> rfl
/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistBinop_int_quotient_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hoistBinop_int_quotient_run
end Solidity.UncheckedQuotRemProducerV2

namespace Solidity.UncheckedQuotRemProducerV2
variable [FreshNames]
/-- The existing fresh-name guarantee identifies each generated scalar capture. -/
theorem scalar_capture_parse (k : Nat) :
    Var.ofName (toString (Var.fresh "se" k)) = .fresh "se" k := by
  change (match FreshNames.parse (FreshNames.name "se" k) with
    | some (b, i) => Var.fresh b i | none => Var.user _) = _
  rw [FreshNames.roundTrip "se" (by simp) k]
/-- Consecutive generated scalar names are distinct, without assumptions on caller names. -/
theorem scalar_capture_names_ne (k : Nat) :
    toString (Var.fresh "se" (k + 1)) ≠ toString (Var.fresh "se" k) := by
  intro same
  have parsed := congrArg Var.ofName same
  rw [scalar_capture_parse, scalar_capture_parse] at parsed
  have indices := congrArg Var.idx parsed
  change k + 1 = k at indices
  omega
/-- The two widened capture results have their actual raw widths and intrinsic slots.
This concerns the generated names, not preservation of earlier caller-name lookups. -/
theorem widened_capture_pair_queries (Γ : ECtx) (k : Nat) :
    let a := toString (Var.fresh "se" k)
    let b := toString (Var.fresh "se" (k + 1))
    let after : ECtx := (b, .val .int 256) :: (a, .val .int 256) :: Γ
    Semantics.lookupBy a after = some (.val .int 256) ∧
    Semantics.lookupBy b after = some (.val .int 256) ∧
    after.toNCtx.lookupTy (Var.ofName a) = some (.val .int) ∧
    after.toNCtx.lookupTy (Var.ofName b) = some (.val .int) ∧
    after.toNCtx.idx (Var.ofName a) (.val .int) = .ok (.there .here) ∧
    after.toNCtx.idx (Var.ofName b) (.val .int) = .ok .here := by
  have ne := scalar_capture_names_ne k
  dsimp only
  simp only [int_capture_lookup, int_capture_idx]
  simp [Semantics.lookupBy, Ne.symm ne, scalar_capture_parse]
  rfl
/-- info: 'Solidity.UncheckedQuotRemProducerV2.scalar_capture_parse' depends on axioms: [propext] -/
#guard_msgs in
#print axioms scalar_capture_parse
/-- info: 'Solidity.UncheckedQuotRemProducerV2.scalar_capture_names_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms scalar_capture_names_ne
/-- info: 'Solidity.UncheckedQuotRemProducerV2.widened_capture_pair_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms widened_capture_pair_queries
end Solidity.UncheckedQuotRemProducerV2

namespace Solidity.UncheckedQuotRemProducerV2
variable (C : Contract) [FreshNames]
/-- The actual generated pair names make the quotient's final narrow-capture empty. -/
theorem narrowCapture_generated_pair (Γ : ECtx) (k : Nat) (ltr : Bool)
    (sc : ElabScope) (memo : CallMemo) :
    let x := toString (Var.fresh "se" k)
    let y := toString (Var.fresh "se" (k + 1))
    let after : ECtx := (y, .val .int 256) :: (x, .val .int 256) :: Γ
    let e := RawExpr.binop .div (.name (if ltr then x else y)) (.name (if ltr then y else x))
    narrowCapture C e sc (after, k + 2) memo = .ok ((([], e), (after, k + 2)), memo) := by
  have queries := widened_capture_pair_queries Γ k
  rcases queries with ⟨hx, hy, _⟩
  cases ltr with
  | false => exact narrowCapture_int256_quotient C _ _ _ (k + 2) [] [] hy hx sc memo
  | true => exact narrowCapture_int256_quotient C _ _ _ (k + 2) [] [] hx hy sc memo
/-- Actual quotient recursion adds no capture beyond the derived binary production. -/
theorem hoistDepth_int_quotient_run (stmt : RawStmt → ElabM (SProg C)) (depth : Nat)
    (Γ : ECtx) (a b : String) (n k : Nat) (hn : n ≤ 256)
    (ha : Semantics.lookupBy a Γ = some (.val .int n))
    (hb : Semantics.lookupBy b Γ = some (.val .int n))
    (ia ib : Idx Γ.toNCtx.ctx (.val .int))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib)
    (sc : ElabScope) (memo : CallMemo) :
    hoistDepth C stmt (depth + 2)
      (.binop .div (.call "int" [.name a]) (.call "int" [.name b])) sc (Γ, k) memo =
    hoistBinopWith C (hoistDepth C stmt (depth + 2)) .div
      (.call "int" [.name a]) (.call "int" [.name b]) sc (Γ, k) memo := by
  rw [hoistDepth_int_quotient C stmt (depth + 1) a b]
  simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure]
  simp only [hoistBinop_int_quotient_run C stmt depth Γ a b n k hn ha hb ia ib hta hia htb hib sc memo]
  cases enums : Semantics.lookupBy "int" C.enums with
  | some members => rfl
  | none =>
    cases first : checkFresh C Γ (toString (Var.fresh "se" k)) with
    | error err => rfl
    | ok result =>
      cases result
      simp only [bind, pure, Except.bind, Except.pure]
      cases second : checkFresh C ((toString (Var.fresh "se" k), .val .int 256) :: Γ)
        (toString (Var.fresh "se" (k + 1))) with
      | error err => rfl
      | ok result =>
        cases result
        dsimp only
        rw [narrowCapture_generated_pair C Γ k C.evalOrder.binaryLeftToRight sc memo]
        rfl
/-- info: 'Solidity.UncheckedQuotRemProducerV2.narrowCapture_generated_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms narrowCapture_generated_pair
/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistDepth_int_quotient_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hoistDepth_int_quotient_run
end Solidity.UncheckedQuotRemProducerV2
namespace Solidity.UncheckedQuotRemProducerV2
variable (C : Contract) [FreshNames]
/-- In the context with two widening bindings, outer capture checking is derived
from their generated names and slots, retaining every freshness refusal. -/
theorem narrow_capture_after_pair (Γ : ECtx) (k n : Nat) (reverse : Bool)
    (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256) (narrow : n < 256)
    (sc : ElabScope) (memo : CallMemo) :
    let a := toString (Var.fresh "se" k)
    let b := toString (Var.fresh "se" (k + 1))
    let after : ECtx := (b, .val .int 256) :: (a, .val .int 256) :: Γ
    let half : Val C after.toNCtx.ctx .uint := .simple (.lit ((2 ^ (n-1) : Nat) : Int)
      (PrimTy.inRange_uint_of_lt (Nat.pow_lt_pow_right (by decide) (by omega : n-1 < 256))))
    let modulus : Val C after.toNCtx.ctx .uint := .simple (.lit ((2 ^ n : Nat) : Int)
      (PrimTy.inRange_uint_of_lt (Nat.pow_lt_pow_right (by decide) narrow)))
    let value : Val C after.toNCtx.ctx .int := .unop .toInt rfl rfl (.binop .subW rfl rfl
      (.binop .mod rfl rfl (.binop .addW rfl rfl
        (.unop .toUint rfl rfl (.binop .div rfl rfl
          (.simple (.local (if reverse then .here else .there .here)))
          (.simple (.local (if reverse then .there .here else .here)))))
        half) modulus) half)
    castCapture C (tyName .int n) (.binop .div (.name (if reverse then b else a))
      (.name (if reverse then a else b))) sc (after, k + 2) memo =
      (do let x := Var.fresh "se" (k + 2)
          checkFresh C after (toString x)
          pure ((([SStmt.of after.toNCtx (.declLocal .int x (some value))], .name (toString x)),
            ((toString x, .val .int n) :: after, k + 3)), memo)) := by
  have queries := widened_capture_pair_queries Γ k
  rcases queries with ⟨ha, hb, hta, htb, hia, hib⟩
  cases reverse with
  | false =>
    exact castCapture_signed_quotient_checked C _ _ _ n (k + 2)
      valid narrow [] [] ha hb (.there .here) .here hta hia htb hib sc memo
  | true =>
    exact castCapture_signed_quotient_checked C _ _ _ n (k + 2)
      valid narrow [] [] hb ha .here (.there .here) htb hib hta hia sc memo
/-- info: 'Solidity.UncheckedQuotRemProducerV2.narrow_capture_after_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms narrow_capture_after_pair
end Solidity.UncheckedQuotRemProducerV2

namespace Solidity.UncheckedQuotRemProducerV2
variable (C : Contract) [FreshNames]
/-- A signed quotient retains the enum arm's exact unsigned-check refusal. -/
theorem int_quotient_uint_error (Γ : NCtx) (a b : String)
    (ia ib : Idx Γ.ctx (.val .int))
    (hta : Γ.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.idx (Var.ofName a) (.val .int) = .ok ia)
    (htb : Γ.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.idx (Var.ofName b) (.val .int) = .ok ib) :
    check C Γ .uint (.binop .div (.name a) (.name b)) =
      .error "a int where a uint is expected" := by
  have hs := int_quotient_synth C Γ a b ia ib hta hia htb hib
  rw [check, checkVia, hs]
  · rfl
  all_goals intros; contradiction
/-- The selected enum action fails before allocation, with no returned failure state. -/
theorem enumCapture_int_quotient_error (Γ : ECtx) (a b : String) (members k : Nat)
    (ia ib : Idx Γ.toNCtx.ctx (.val .int))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib)
    (sc : ElabScope) (memo : CallMemo) :
    enumCapture C members (.binop .div (.name a) (.name b)) sc (Γ, k) memo =
      .error "a int where a uint is expected" := by
  have hc := int_quotient_uint_error C Γ.toNCtx a b ia ib hta hia htb hib
  unfold enumCapture
  simp only [nctx, checkIn, hc, bind, pure, get, getThe, MonadStateOf.get,
    ReaderT.bind, StateT.bind, StateT.get, ReaderT.pure, StateT.pure,
    ElabM.lift, StateT.lift, liftM, monadLift, MonadLift.monadLift, Except.bind, Except.pure]
/-- info: 'Solidity.UncheckedQuotRemProducerV2.int_quotient_uint_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms int_quotient_uint_error
/-- info: 'Solidity.UncheckedQuotRemProducerV2.enumCapture_int_quotient_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms enumCapture_int_quotient_error
end Solidity.UncheckedQuotRemProducerV2

namespace Solidity.UncheckedQuotRemProducerV2
variable (C : Contract) [FreshNames]
/-- In the context with two widening bindings, outer capture checking is derived
from their generated names and slots, retaining every freshness refusal. -/
theorem outer_conversion_after_pair (Γ : ECtx) (k n : Nat) (reverse : Bool)
    (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256) (narrow : n < 256)
    (sc : ElabScope) (memo : CallMemo) :
    let a := toString (Var.fresh "se" k)
    let b := toString (Var.fresh "se" (k + 1))
    let after : ECtx := (b, .val .int 256) :: (a, .val .int 256) :: Γ
    let half : Val C after.toNCtx.ctx .uint := .simple (.lit ((2 ^ (n-1) : Nat) : Int)
      (PrimTy.inRange_uint_of_lt (Nat.pow_lt_pow_right (by decide) (by omega : n-1 < 256))))
    let modulus : Val C after.toNCtx.ctx .uint := .simple (.lit ((2 ^ n : Nat) : Int)
      (PrimTy.inRange_uint_of_lt (Nat.pow_lt_pow_right (by decide) narrow)))
    let value : Val C after.toNCtx.ctx .int := .unop .toInt rfl rfl (.binop .subW rfl rfl
      (.binop .mod rfl rfl (.binop .addW rfl rfl
        (.unop .toUint rfl rfl (.binop .div rfl rfl
          (.simple (.local (if reverse then .here else .there .here)))
          (.simple (.local (if reverse then .there .here else .here)))))
        half) modulus) half)
    (match Semantics.lookupBy (tyName .int n) C.enums with
      | some members => enumCapture C members.length
          (.binop .div (.name (if reverse then b else a)) (.name (if reverse then a else b)))
      | none => castCapture C (tyName .int n)
          (.binop .div (.name (if reverse then b else a)) (.name (if reverse then a else b))))
      sc (after, k + 2) memo =
      (match Semantics.lookupBy (tyName .int n) C.enums with
      | some _ => .error "a int where a uint is expected"
      | none => do
          let x := Var.fresh "se" (k + 2)
          checkFresh C after (toString x)
          pure ((([SStmt.of after.toNCtx (.declLocal .int x (some value))], .name (toString x)),
            ((toString x, .val .int n) :: after, k + 3)), memo)) := by
  dsimp only
  cases enums : Semantics.lookupBy (tyName .int n) C.enums with
  | none => exact narrow_capture_after_pair C Γ k n reverse valid narrow sc memo
  | some members =>
    have queries := widened_capture_pair_queries Γ k
    rcases queries with ⟨_, _, hta, htb, hia, hib⟩
    cases reverse with
    | false =>
      exact enumCapture_int_quotient_error C
        ((toString (Var.fresh "se" (k + 1)), .val .int 256) ::
          (toString (Var.fresh "se" k), .val .int 256) :: Γ) _ _ members.length (k + 2)
        (.there .here) .here hta hia htb hib sc memo
    | true =>
      exact enumCapture_int_quotient_error C
        ((toString (Var.fresh "se" (k + 1)), .val .int 256) ::
          (toString (Var.fresh "se" k), .val .int 256) :: Γ) _ _ members.length (k + 2)
        .here (.there .here) htb hib hta hia sc memo
/-- info: 'Solidity.UncheckedQuotRemProducerV2.outer_conversion_after_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms outer_conversion_after_pair
end Solidity.UncheckedQuotRemProducerV2

namespace Solidity.UncheckedQuotRemProducerV2
variable (C : Contract) [FreshNames]

/-- Complete generated widening-tree hoisting with all actual refusals retained. -/
theorem hoist_widening_tree_run (stmt : RawStmt → ElabM (SProg C))
    (Γ : ECtx) (a b : String) (n k : Nat) (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256) (narrow : n < 256)
    (ha : Semantics.lookupBy a Γ = some (.val .int n))
    (hb : Semantics.lookupBy b Γ = some (.val .int n))
    (ia ib : Idx Γ.toNCtx.ctx (.val .int))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib)
    (sc : ElabScope) (memo : CallMemo) :
    let ltr := C.evalOrder.binaryLeftToRight
    let first := if ltr then ia else ib
    let last := if ltr then ib else ia
    let lastName := if ltr then b else a
    let x := toString (Var.fresh "se" k)
    let y := toString (Var.fresh "se" (k + 1))
    let z := toString (Var.fresh "se" (k + 2))
    let after1 : ECtx := (x, .val .int 256) :: Γ
    let after2 : ECtx := (y, .val .int 256) :: after1
    let chosen : Idx after1.toNCtx.ctx (.val .int) :=
      if Var.ofName x = Var.ofName lastName then .here else .there last
    let half : Val C after2.toNCtx.ctx .uint := .simple (.lit ((2 ^ (n-1) : Nat) : Int)
      (PrimTy.inRange_uint_of_lt (Nat.pow_lt_pow_right (by decide) (by omega : n-1 < 256))))
    let modulus : Val C after2.toNCtx.ctx .uint := .simple (.lit ((2 ^ n : Nat) : Int)
      (PrimTy.inRange_uint_of_lt (Nat.pow_lt_pow_right (by decide) narrow)))
    let value : Val C after2.toNCtx.ctx .int := .unop .toInt rfl rfl (.binop .subW rfl rfl
      (.binop .mod rfl rfl (.binop .addW rfl rfl
        (.unop .toUint rfl rfl (.binop .div rfl rfl
          (.simple (.local (if ltr then .there .here else .here)))
          (.simple (.local (if ltr then .here else .there .here)))))
        half) modulus) half)
    hoist C stmt (.call (tyName .int n)
      [.binop .div (.call "int" [.name a]) (.call "int" [.name b])]) sc (Γ, k) memo =
      (match Semantics.lookupBy "int" C.enums with
      | some _ => .error "a int where a uint is expected"
      | none => do
        checkFresh C Γ x
        checkFresh C after1 y
        match Semantics.lookupBy (tyName .int n) C.enums with
        | some _ => .error "a int where a uint is expected"
        | none => do
          checkFresh C after2 z
          pure ((([SStmt.of Γ.toNCtx (.declLocal .int (.fresh "se" k)
              (some (.simple (.local first)))),
            SStmt.of after1.toNCtx (.declLocal .int (.fresh "se" (k + 1))
              (some (.simple (.local chosen)))),
            SStmt.of after2.toNCtx (.declLocal .int (.fresh "se" (k + 2)) (some value))],
            .name z), ((z, .val .int n) :: after2, k + 3)), memo)) := by
  dsimp only
  rw [hoist_outer_quotient C stmt n valid a b sc (Γ, k) memo]
  simp only [bind, pure, ReaderT.bind, StateT.bind]
  rw [hoistDepth_int_quotient_run C stmt 4 Γ a b n k valid.2.2 ha hb ia ib hta hia htb hib sc memo]
  rw [hoistBinop_int_quotient_run C stmt 4 Γ a b n k valid.2.2 ha hb ia ib hta hia htb hib sc memo]
  cases enums : Semantics.lookupBy "int" C.enums with
  | some members => rfl
  | none =>
    cases fresh1 : checkFresh C Γ (toString (Var.fresh "se" k)) with
    | error err => rfl
    | ok unit1 =>
      cases unit1
      simp only [bind, pure, Except.bind, Except.pure]
      cases fresh2 : checkFresh C ((toString (Var.fresh "se" k), .val .int 256) :: Γ)
          (toString (Var.fresh "se" (k + 1))) with
      | error err => rfl
      | ok unit2 =>
        cases unit2
        dsimp only
        have conversion := outer_conversion_after_pair C Γ k n
          (!C.evalOrder.binaryLeftToRight) valid narrow sc memo
        cases order : C.evalOrder.binaryLeftToRight <;>
          simp only [order, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at conversion ⊢
        all_goals
          cases outer : Semantics.lookupBy (tyName .int n) C.enums <;>
            simp only [outer] at conversion ⊢
          all_goals
            simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure]
            rw [conversion]
          all_goals
            cases fresh3 : checkFresh C
              ((toString (Var.fresh "se" (k + 1)), .val .int 256) ::
                (toString (Var.fresh "se" k), .val .int 256) :: Γ)
              (toString (Var.fresh "se" (k + 2))) <;> rfl
/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoist_widening_tree_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hoist_widening_tree_run
end Solidity.UncheckedQuotRemProducerV2

namespace Solidity.UncheckedQuotRemProducerV2
variable (C : Contract) [FreshNames]
/-- A generated scalar result is synthesized at the newly declared head, at every raw width. -/
theorem capture_name_synth (Γ : ECtx) (p : PrimTy) (n k : Nat) :
    let x := toString (Var.fresh "se" k)
    let after : ECtx := (x, .val p n) :: Γ
    synth C after.toNCtx (.name x) = .ok (.val p (.simple (.local .here))) := by
  dsimp only
  apply name_synth C (ECtx.toNCtx ((toString (Var.fresh "se" k), .val p n) :: Γ)) _ p .here
  · change (if Var.ofName (toString (Var.fresh "se" k)) =
        Var.ofName (toString (Var.fresh "se" k)) then some (LTy.val p) else Γ.toNCtx.lookupTy (Var.ofName (toString (Var.fresh "se" k)))) = _
    simp
  · change NCtx.idx ((Var.ofName (toString (Var.fresh "se" k)), .val p) :: Γ.toNCtx)
      (Var.ofName (toString (Var.fresh "se" k))) (.val p) = .ok .here
    simp [NCtx.idx, NCtx.find]
    rfl
/-- The actual top-level wrapper leaves a conversion call to the expression hoister. -/
theorem hoistTop_call (h : RawExpr → ElabM (SProg C × RawExpr))
    (f : String) (args : List RawExpr) :
    hoistTopWith C h (.call f args) = h (.call f args) := by
  have hf : (liftM (RawExpr.call f args).foldConst : ElabM RawExpr) =
      pure (.call f args) := rfl
  simp only [hoistTopWith, hf, pure_bind]
/-- Internal assignment factorization: a scalar RHS requires no memory-copy capture.
The actual RHS run is supplied here; this is not a public receipt premise. -/
theorem hoistAssign_scalar_result (stmt : RawStmt → ElabM (SProg C))
    (d : String) (rhs rhs' : RawExpr) (P : SProg C)
    (sc : ElabScope) (st st' : ECtx × Nat) (memo memo' : CallMemo)
    (p : PrimTy) (v : Val C st'.1.toNCtx.ctx p)
    (hrun : hoistTopWith C (hoist C stmt) rhs sc st memo = .ok (((P, rhs'), st'), memo'))
    (hs : synth C st'.1.toNCtx rhs' = .ok (.val p v)) :
    hoistAssignWith C (hoist C stmt) (.name d) rhs sc st memo =
      .ok (((P, .assign (.name d) rhs'), st'), memo') := by
  unfold hoistAssignWith
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.Meta.deltaExpand (← goal.getType)
      (fun n => n.toString.endsWith ".hoistAssignPartsWith")
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
  simp only [RawExpr.hasIncDec, RawExpr.any, ↓reduceIte, pure_bind, bind_assoc, hoist_name]
  have run_bind {α β : Type} (x : ElabM α) (f : α → ElabM β) sc st m :
      (x >>= f) sc st m = (do let ((v, st'), m') ← x sc st m; f v sc st' m') := rfl
  have hn (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
      nctx sc st m = .ok ((st.1.toNCtx, st), m) := rfl
  have bind_ok {α β : Type} (x : α) (f : α → Except String β) :
      (Except.ok x >>= f) = f x := rfl
  simp only [run_bind, hrun, hn, bind_ok, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.Meta.deltaExpand (← goal.getType)
      (fun n => n.toString.endsWith ".hoistAssignPartsWith.shape")
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
  simp only [hs]
  cases synth C st'.1.toNCtx (.name d) with
  | error err => simp [List.append_nil, pure, ReaderT.pure, StateT.pure, bind, Except.bind, Except.pure]
  | ok e =>
    cases e <;> simp [List.append_nil, pure, ReaderT.pure, StateT.pure, bind, Except.bind, Except.pure]
/-- A failing RHS stops assignment hoisting with exactly its original error. -/
theorem hoistAssign_rhs_error (stmt : RawStmt → ElabM (SProg C))
    (d : String) (rhs : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (err : String)
    (hrun : hoistTopWith C (hoist C stmt) rhs sc st memo = .error err) :
    hoistAssignWith C (hoist C stmt) (.name d) rhs sc st memo = .error err := by
  unfold hoistAssignWith
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.Meta.deltaExpand (← goal.getType)
      (fun n => n.toString.endsWith ".hoistAssignPartsWith")
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
  simp only [↓reduceIte, bind_assoc]
  have run_bind {α β : Type} (x : ElabM α) (f : α → ElabM β) sc st m :
      (x >>= f) sc st m = (do let ((v, st'), m') ← x sc st m; f v sc st' m') := rfl
  rw [run_bind, hrun]
  rfl
/-- The actual conversion-call result supplies scalar checking; no destination-query
or non-aliasing assumption is needed at this assignment-hoisting stage. -/
theorem hoistAssign_capture_result (stmt : RawStmt → ElabM (SProg C))
    (d f : String) (args : List RawExpr) (P : SProg C)
    (Γ' : ECtx) (p : PrimTy) (n fresh next : Nat)
    (sc : ElabScope) (st : ECtx × Nat) (memo memo' : CallMemo)
    (hrun : hoist C stmt (.call f args) sc st memo =
      .ok (((P, .name (toString (Var.fresh "se" fresh))),
        ((toString (Var.fresh "se" fresh), .val p n) :: Γ', next)), memo')) :
    hoistAssignWith C (hoist C stmt) (.name d) (.call f args) sc st memo =
      .ok (((P, .assign (.name d) (.name (toString (Var.fresh "se" fresh)))),
        ((toString (Var.fresh "se" fresh), .val p n) :: Γ', next)), memo') := by
  apply hoistAssign_scalar_result C stmt d (.call f args) _ P sc st
    (((toString (Var.fresh "se" fresh), .val p n) :: Γ'), next) memo memo' p
    (.simple (.local .here))
  · simpa only [hoistTop_call] using hrun
  · exact capture_name_synth C Γ' p n fresh

theorem callback_assignment_run (stmt : RawStmt → ElabM (SProg C))
    (d f : String) (args : List RawExpr) (Γ : ECtx) (k : Nat)
    (p : PrimTy) (id : Idx Γ.toNCtx.ctx (.val p))
    (hs : synth C Γ.toNCtx (.name d) = .ok (.val p (.simple (.local id))))
    (hc : (castTy? f).isSome = true) (sc : ElabScope) (memo : CallMemo) :
    (callbackRecord C (hoist C stmt) stmt).hoistStmt (.assign (.name d) (.call f args)) sc (Γ, k) memo =
      hoistAssignWith C (hoist C stmt) (.name d) (.call f args) sc (Γ, k) memo := by
  simp only [callbackRecord, elabRecWithProducers, elabRecWithCallbacks, hoistStmtWith]
  have run_bind {α β : Type} (x : ElabM α) (g : α → ElabM β) sc st m :
      (x >>= g) sc st m = (do let ((v, st'), m') ← x sc st m; g v sc st' m') := rfl
  have hn : nctx sc (Γ, k) memo = .ok ((Γ.toNCtx, (Γ, k)), memo) := rfl
  have hr : (read : ElabM ElabScope) sc (Γ, k) memo = .ok ((sc, (Γ, k)), memo) := rfl
  simp only [ReaderT.bind, StateT.bind, bind, pure, ReaderT.pure, StateT.pure,
    hn, hr, Except.bind, Except.pure, hs, hc, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
  cases sc.funs.find? (fun x => x.1 == f) <;> simp only [hs, hc, Bool.true_or, Bool.false_eq_true, ↓reduceIte,
    ReaderT.bind, StateT.bind, bind, pure, ReaderT.pure, StateT.pure, hn, hr, Except.bind, Except.pure]
  all_goals rfl

end Solidity.UncheckedQuotRemProducerV2

/-- info: 'Solidity.UncheckedQuotRemProducerV2.capture_name_synth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.capture_name_synth

/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistTop_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.hoistTop_call

/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistAssign_scalar_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.hoistAssign_scalar_result

/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistAssign_rhs_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.hoistAssign_rhs_error

/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistAssign_capture_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.hoistAssign_capture_result

/-- info: 'Solidity.UncheckedQuotRemProducerV2.callback_assignment_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.callback_assignment_run
