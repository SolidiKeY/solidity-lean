import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Statement
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings

/-! Whether the output relation can admit what the preprocessing makes of an expression, so that
`own` of `StmtBounds` could hold in full. No potential in `Nat` allows it if the relation is
transitive (`narrow_conflict`): `narrowPure` turns
`u +% v` at `uint8` into `(u +% v) % 256`, and running it again adds another `% 256`.

`bytesPure` grows in the same way: `m[s]` with a `string` key becomes `m[keccak256(s)]`, then
`m[keccak256(keccak256(s))]` (`key_hashed`). An operand of `c ? a : b` meets both passes twice: with
the conditional expression, then with the assignment its branch is lowered to. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabV2 ElabAgree StmtDecreases Correctness.Lowering.Total

variable {C : Contract} {p : Call → ElabScope → Nat}

/-- `u +% v` with `n` remainders by 256. -/
def wrapped : Nat → RawExpr
  | 0 => .binop .addW (.name "u") (.name "v")
  | n + 1 => .binop .mod (wrapped n) (.num 256)

private theorem mod_node [FreshNames] (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
    narrowWrapNode C unc Γ (.binop .mod a b) = pure (.binop .mod a b) := by
  unfold narrowWrapNode
  cases ty : intTyOf C Γ (.binop .mod a b) with
  | none => rfl
  | some t =>
    obtain ⟨p, n⟩ := t
    by_cases big : 256 ≤ n <;> cases p <;> cases unc <;> simp [big] <;> rfl

/-- **One more pass, one more remainder.** -/
theorem narrow_wrapped [FreshNames] (unc : Bool) (n : Nat) :
    narrowPure C unc byteCtx (wrapped n) = pure (wrapped (n + 1)) := by
  induction n with
  | zero =>
    rw [wrapped, narrowPure_binop]
    simp only [(narrowPure_other C unc byteCtx).2.1, pure_bind]
    have ty : intTyOf C byteCtx (.binop .addW (.name "u") (.name "v")) = some (.uint, 8) := rfl
    simp [narrowWrapNode, ty, RawExpr.litVal?, wrapped]
  | succ n ih =>
    rw [wrapped, narrowPure_binop]
    simp only [ih, (narrowPure_other C unc byteCtx).1, pure_bind, mod_node]
    rfl

private theorem order_wrapped (F : RawExpr → Except String RawExpr) (n : Nat) : ∀ m, n + 1 < m →
    (∀ e, (∀ f as, e ≠ .call f as) → (∀ f ns as, e ≠ .named f ns as) → F e = pure e) →
    RawExpr.mapMFuel F m (wrapped n) = pure (wrapped n) := by
  induction n with
  | zero =>
    rintro (_ | _ | m) h plain
    · cases h
    · omega
    · simp [wrapped, RawExpr.mapMFuel, plain]
  | succ n ih =>
    rintro (_ | _ | m) h plain
    · cases h
    · omega
    · rw [wrapped, RawExpr.mapMFuel_succ, plain _ (by simp) (by simp)]
      simp only [pure_bind, ih (m + 1) (by omega) plain, RawExpr.mapMFuel_succ F m (.num 256),
        plain (.num 256) (by simp) (by simp)]

/-- The other three passes and the effect test leave `x[wrapped n] == b` in place. -/
private theorem wrapped_quiet [FreshNames] (funs : List (Name × FunDecl)) (n : Nat) :
    (byteTest (wrapped n)).orderNamed funs = pure (byteTest (wrapped n)) ∧
    fnPure C byteCtx (wrapped n) = pure (wrapped n) ∧
    bytesPure C byteCtx (wrapped n) = pure (wrapped n) ∧ (wrapped n).hasIncDec = false := by
  refine ⟨?_, ?_⟩
  · have deep : n + 3 < RawExpr.mapMSlack + (byteTest (wrapped n)).fuel := by
      have : n < sizeOf (wrapped n) := by
        induction n with
        | zero => simp only [wrapped, RawExpr.binop.sizeOf_spec]; omega
        | succ n ih => simp only [wrapped, RawExpr.binop.sizeOf_spec]; omega
      have := (byteTest (wrapped n)).sizeOf_le_fuel
      simp only [byteTest, RawExpr.binop.sizeOf_spec, RawExpr.index.sizeOf_spec] at this
      unfold RawExpr.mapMSlack byteTest
      omega
    unfold RawExpr.orderNamed RawExpr.mapM
    generalize RawExpr.mapMSlack + _ = m at deep
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    simp only [byteTest, RawExpr.mapMFuel_succ _ _ (.binop ..), RawExpr.mapMFuel_succ _ _ (.index ..),
      RawExpr.mapMFuel_succ _ _ (.name _), pure_bind]
    rw [order_wrapped _ n _ (by omega)]
    · rfl
    · intro e call named
      cases e <;> first | rfl | exact absurd rfl (call _ _) | exact absurd rfl (named _ _ _)
  · induction n with
    | zero =>
      refine ⟨?_, ?_, by simp only [wrapped, RawExpr.hasIncDec, RawExpr.any]; rfl⟩
      · simp only [wrapped, fnPure_binop, (fnPure_other C byteCtx).2.1, pure_bind]
      · simp only [wrapped, bytesPure_binop, (bytesPure_other C byteCtx).2.1, pure_bind]; rfl
    | succ n ih =>
      refine ⟨?_, ?_, by simpa [wrapped, RawExpr.hasIncDec, RawExpr.any] using ih.2.2⟩
      · simp only [wrapped, fnPure_binop, ih, (fnPure_other C byteCtx).1, pure_bind]
      · simp only [wrapped, bytesPure_binop, ih, (bytesPure_other C byteCtx).1, pure_bind]; rfl

/-- **No measure bounds the weight and never rises under `narrowPure`.** Its value at `u +% v`
would bound the weight of every `wrapped n`. -/
theorem no_narrow_measure [FreshNames] (unc : Bool) (W : RawExpr → Nat) (low : ∀ e, weight C e ≤ W e) :
    ¬ ∀ e e', narrowPure C unc byteCtx e = .ok e' → W e' ≤ W e := by
  intro mono
  have flat (n : Nat) : W (wrapped n) ≤ W (wrapped 0) := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => exact Nat.le_trans (mono _ _ (narrow_wrapped unc n)) ih
  have grow (n : Nat) : n < weight C (wrapped n) := by
    induction n with
    | zero => exact weight_pos _
    | succ n ih =>
      have := four_le_binary (C := C) .mod
      simp only [wrapped, weight]
      omega
  have := grow (W (wrapped 0))
  have := low (wrapped (W (wrapped 0)))
  have := flat (W (wrapped 0))
  omega

/-- **No potential in `Nat` has `own` beside `MemberBounds`** at a transitive relation that admits
what `narrowPure` makes of an expression, as `W e' ≤ W e` does for every `W` that never rises under
the pass. The condition `x[u +% v] == b` of one conditional expression admits every
`x[wrapped n] == b`, so a potential would have to exceed every `n`. Whether production
can run such a chain is open, and a potential in `Nat × Nat` is not excluded. -/
theorem narrow_conflict [FreshNames] {R : RawExpr → RawExpr → Prop}
    (trans : ∀ a b c, R a b → R b c → R a c)
    (passes : ∀ e e', narrowPure C false byteCtx e = .ok e' → R e e')
    (m : MemberBounds C R p) : ¬ StmtBounds C p := by
  intro b
  let sc : ElabScope := { funs := [] }
  let body : List RawStmt := [.assign (.name "y") (.name "y")]
  have test (n : Nat) : R (byteTest (wrapped n)) (byteTest (wrapped (n + 1))) :=
    passes _ _ (by
      simp only [byteTest, narrowPure_binop, narrowPure_index, narrow_wrapped, narrowWrapNode_eqB,
        (narrowPure_other C false byteCtx).2.1, pure_bind]
      rfl)
  have reach (n : Nat) : R (byteTest (wrapped 0)) (byteTest (wrapped (n + 1))) := by
    induction n with
    | zero => exact test 0
    | succ n ih => exact trans _ _ _ ih (test _)
  let e : RawExpr := .ternary (byteTest (wrapped 0)) (.name "y") (.name "y")
  have own (n : Nat) : p (.hoist (byteAt (wrapped (n + 2)))) sc < p (.hoist e) sc :=
    have ⟨order, fn, bytes, plain⟩ := wrapped_quiet (C := C) sc.funs (n + 1)
    Nat.lt_trans
      (b.own _ _ byteCtx sc rfl
        (byteTest_prepared body body order fn bytes plain rfl (narrow_wrapped _ _))
        _ List.mem_cons_self rfl _ List.mem_cons_self)
      (m.statement _ _ _ (.conditional (reach n) (.copy "y") List.mem_cons_self))
  have down {a e : RawExpr} (h : a ∈ HoistBuiltinDecreases.operands e)
      (plain : ∀ f ns as, e ≠ .named f ns as) : p (.hoist a) sc < p (.hoist e) sc :=
    m.request _ _ _ (.operand h) fun _ _ _ e => absurd e (plain _ _ _)
  have grow (n : Nat) : n ≤ p (.hoist (wrapped n)) sc := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      exact Nat.lt_of_le_of_lt ih (down (e := wrapped (n + 1)) List.mem_cons_self (by simp [wrapped]))
  have deep (n : Nat) : p (.hoist (wrapped n)) sc < p (.hoist (byteAt (wrapped n))) sc :=
    Nat.lt_trans (down (e := .call bytesIndexName [.name "x", wrapped n, .num 32])
      (by simp [HoistBuiltinDecreases.operands]) (by simp))
      (down (by simp [HoistBuiltinDecreases.operands, byteAt]) (by simp [byteAt]))
  have := grow (p (.hoist e) sc + 2)
  have := own (p (.hoist e) sc)
  have := deep (p (.hoist e) sc + 2)
  omega

/-- A storage reference `m` to a `mapping(string => uint)`. -/
def keyCtx : ECtx := [("m", .alias (.mapping .uint (.prim .uint)) hashKeyRows)]

/-- The key `s` under `n` hashes. -/
def hashed : Nat → RawExpr
  | 0 => .name "s"
  | n + 1 => .call "keccak256" [hashed n]

private theorem hashed_pure [FreshNames] (free : lookupBy "keccak256" C.funs = none) (n : Nat) :
    bytesPure C keyCtx (hashed n) = pure (hashed n) := by
  induction n with
  | zero => exact (bytesPure_other C keyCtx).2.1 _
  | succ n ih =>
    have pre : "keccak256".startsWith "#bytesPrefix" = false :=
      (FunctionTypeParserLaws.Str.startsWith_mk "keccak256".data "#bytesPrefix".data).trans (by decide)
    have ty : bytesTy? "keccak256" = none :=
      if_neg (Bool.eq_false_iff.mp
        ((FunctionTypeParserLaws.Str.startsWith_mk "keccak256".data "bytes".data).trans (by decide)))
    have dyn : dynBytesTy "keccak256" = false := by decide
    have enc : encodeBuiltin "keccak256" = false := by decide
    rw [hashed, bytesPure_call _ _ _ _ (by decide)]
    simp [pre, ty, dyn, enc, free, ih]

/-- **One more pass, one more hash** of a `string` key. -/
theorem key_hashed [FreshNames] (free : lookupBy "keccak256" C.funs = none) (n : Nat) :
    bytesPure C keyCtx (.index (.name "m") (hashed n)) =
      pure (.index (.name "m") (hashed (n + 1))) := by
  rw [bytesPure_index, hashed_pure free, (bytesPure_other C keyCtx).2.1]
  rfl

end Solidity.ElabKnotLaws.RankPotential
