import Solidity.Correctness.Elab.HoistArithmeticCongruence
import Solidity.Correctness.Elab.CallBodyCut

/-! State-sensitive ordinary arithmetic congruences. The successful prefixes
retain context, fresh counter and memo; a refused prefix has no obligations. -/
namespace Solidity.ElabAgree.Arithmetic
open Solidity Semantics

/-- Agreement at one complete initial state. -/
def At {β : Type} (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo)
    (x y : ElabM β) : Prop := x sc st m = y sc st m

/-- Refine `agree_bind` by retaining the exact predecessor state and result. -/
theorem bind_at {β γ : Type} {sc : ElabScope} {st : ECtx × Nat} {m : CallMemo}
    {x y : ElabM β} {f g : β → ElabM γ}
    (hx : At sc st m x y)
    (hf : ∀ a s n, x sc st m = .ok ((a, s), n) → At sc s n (f a) (g a)) :
    At sc st m (x >>= f) (y >>= g) := by
  change (do let ((a, s), n) ← x sc st m; f a sc s n) =
    (do let ((a, s), n) ← y sc st m; g a sc s n)
  rw [← hx]
  cases he : x sc st m with
  | error err => rfl
  | ok v =>
    rcases v with ⟨⟨a, s⟩, n⟩
    exact hf a s n he

private theorem read_at {β : Type} {sc : ElabScope} {st : ECtx × Nat} {m : CallMemo}
    {f g : ElabScope → ElabM β} (h : At sc st m (f sc) (g sc)) :
    At sc st m (read >>= f) (read >>= g) := h

private theorem ctx_at {β : Type} {sc : ElabScope} {st : ECtx × Nat} {m : CallMemo}
    {f g : ECtx → ElabM β} (h : At sc st m (f st.1) (g st.1)) :
    At sc st m (ctx >>= f) (ctx >>= g) := h

variable (C : Contract) [FreshNames]

/-- The second operand is needed only after the actual first result and its
capture succeed, and only when production's post-capture guard requests it. -/
def PairNext (H K : RawExpr → ElabM (SProg C × RawExpr))
    (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) (first last : RawExpr) : Prop :=
  ∀ P x s n, H first sc st m = .ok (((P, x), s), n) →
  ∀ Pc y t q,
    (if powerDataNeeded C sc s.1 last then captureExpr C x else captureBefore C x [last])
      sc s n = .ok (((Pc, y), t), q) →
    (last.hasIncDec || last.hasIdxLen || last.hasCast || hasNarrow C t.1 last ||
      powerDataNeeded C sc s.1 last) = true → At sc t q (H last) (K last)

/-- Both scheduling directions use this same production pair, including
capture refusal and skipped second operands. -/
theorem pair_at (H K : RawExpr → ElabM (SProg C × RawExpr))
    (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) (first last : RawExpr)
    (hf : At sc st m (H first) (K first))
    (hl : PairNext C H K sc st m first last) :
    At sc st m (hoistPairWith C H first last) (hoistPairWith C K first last) := by
  unfold hoistPairWith
  apply bind_at hf
  rintro ⟨P, x⟩ s n hs
  apply read_at
  apply ctx_at
  dsimp only
  split <;> rename_i hpower
  all_goals
    apply bind_at rfl
    rintro ⟨Pc, y⟩ t q ht
    have hcap :
        (if powerDataNeeded C sc s.1 last then captureExpr C x else captureBefore C x [last])
          sc s n = .ok (((Pc, y), t), q) := by
      simpa only [hpower, ↓reduceIte] using ht
    apply ctx_at
    dsimp only
    split
    · rename_i hguard
      apply bind_at (hl P x s n hs Pc y t q hcap hguard)
      intros; rfl
    · rfl

/-- Refine `hoistBinopWith_agree`: only the selected evaluation order and
its reached states matter; operand positions remain unchanged. -/
theorem binop_at (H K : RawExpr → ElabM (SProg C × RawExpr))
    (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) (op : BinOp) (a b : RawExpr)
    (hf : let first := if C.evalOrder.binaryLeftToRight then a else b
      At sc st m (H first) (K first))
    (hl : let operands := if C.evalOrder.binaryLeftToRight then (a, b) else (b, a)
      PairNext C H K sc st m operands.1 operands.2) :
    At sc st m (hoistBinopWith C H op a b) (hoistBinopWith C K op a b) := by
  unfold hoistBinopWith
  dsimp only
  split <;> rename_i horder
  all_goals simp only [horder, ↓reduceIte] at hf hl
  · apply bind_at (pair_at C H K sc st m a b hf hl)
    intros; rfl
  · apply bind_at (pair_at C H K sc st m b a hf hl)
    intros; rfl

/-- The production ordinary arm, refining the all-state arithmetic congruence.
The narrow capture remains verbatim, including conversions and refusal. -/
theorem ordinary_at (rc rd : ElabRec C) (sc : ElabScope) (st : ECtx × Nat)
    (m : CallMemo) (e a b : RawExpr) (op : BinOp)
    (he : e.foldConst = .ok (.binop op a b))
    (hp : (op == .pow) = false) (hs : op.shortCircuits = false)
    (hb : At sc st m (rc.hoistBinop op a b) (rd.hoistBinop op a b)) :
    At sc st m (hoistWith C rc e) (hoistWith C rd e) := by
  have hf : (liftM e.foldConst : ElabM RawExpr) = pure (.binop op a b) := by
    rw [he]; rfl
  unfold hoistWith
  extract_lets
  rw [hf]
  simp -zeta only [pure_bind, hp, Bool.false_and, Bool.false_eq_true, if_false, hs]
  apply read_at
  dsimp only
  apply bind_at hb
  intros; rfl

omit [FreshNames] in
private theorem num_fold (n : Nat) : (RawExpr.num n).foldConst = .ok (.num n) := by
  simp [RawExpr.foldConst, RawExpr.constRat?, Int.not_lt.mpr (Int.natCast_nonneg n)]
  rfl

/-- Folded nonnegative constants do not invoke any callback. -/
theorem num_eq (rc : ElabRec C) (n : Nat) :
    hoistWith C rc (.num n) = pure ([], .num n) := by
  have hf : (liftM (RawExpr.num n).foldConst : ElabM RawExpr) = pure (.num n) := by
    rw [num_fold]; rfl
  unfold hoistWith
  extract_lets
  rw [hf]
  rfl

/-- The structural numeric child of a folded negative constant is closed. -/
theorem closed_num_eq (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (n : Nat) :
    (callBodyRec C k).hoist (.num n) = pure ([], .num n) := by
  change hoistWithCallbacks C _ _ _ (.num n) = _
  rw [hoistWithCallbacks, ElabHoist.namedStructural_eq]
  exact num_eq C _ n

/-- A fold refusal is independent of every callback. -/
theorem fold_error_at (rc rd : ElabRec C) (sc : ElabScope) (st : ECtx × Nat)
    (m : CallMemo) (e : RawExpr) (err : String) (he : e.foldConst = .error err) :
    At sc st m (hoistWith C rc e) (hoistWith C rd e) := by
  have hf : (liftM e.foldConst : ElabM RawExpr) = throw err := by rw [he]; rfl
  unfold hoistWith
  extract_lets
  rw [hf]
  rfl

section Cut
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

omit [FreshNames] in
/-- Direct recursive callbacks agree by the cut at their actual input and
scope. No equality is assumed, nor any requirement on other callbacks. -/
theorem callback_at (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (i : ElabV2.Call) (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo)
    (hlt : WellFoundedRelation.rel (μ i sc) cutoff) :
    At sc st m (ElabV2.cut μ cutoff k i) (k i) := by
  unfold At ElabV2.cut
  rw [if_pos hlt]
  rfl

/-- A source child that is a direct call needs a strict decrease. All other
children may use structural induction; the binary theorem below requests
this predicate only at its two strict source children and reached states. -/
def Child (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (e : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) : Prop :=
  match e with
  | .call f args => WellFoundedRelation.rel (μ (.hoist (.call f args)) sc) cutoff
  | _ => At sc st m ((callBodyRec C k).hoist e)
      ((callBodyRec C (ElabV2.cut μ cutoff k)).hoist e)

/-- Discharge direct recursive equality, rather than assuming it as a child IH. -/
theorem child_at (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (e : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo)
    (h : Child C μ cutoff k e sc st m) :
    At sc st m ((callBodyRec C k).hoist e)
      ((callBodyRec C (ElabV2.cut μ cutoff k)).hoist e) := by
  cases e <;> try exact h
  case call f args =>
    change At sc st m (hoistWithCallbacks C _ _ _ (.call f args))
      (hoistWithCallbacks C _ _ _ (.call f args))
    simp only [hoistWithCallbacks, ElabHoist.namedStructural_call]
    exact (callback_at C μ cutoff k (.hoist (.call f args)) sc st m h).symm

/-- Reachability premises for an ordered pair of source children. The full
run supplies the successful outputs, capture states and production guard. -/
def PairChildren (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) (first last : RawExpr) : Prop :=
  Child C μ cutoff k first sc st m ∧
  ∀ P x s n, (callBodyRec C k).hoist first sc st m = .ok (((P, x), s), n) →
  ∀ Pc y t q,
    (if powerDataNeeded C sc s.1 last then captureExpr C x else captureBefore C x [last])
      sc s n = .ok (((Pc, y), t), q) →
    (last.hasIncDec || last.hasIdxLen || last.hasCast || hasNarrow C t.1 last ||
      powerDataNeeded C sc s.1 last) = true → Child C μ cutoff k last sc t q

/-- Ordinary binary Hoist cut agreement, for any supported measure and cutoff.
Folding, order, captures, conversion, checks and refusals are production's.
Only an unchanged binary fold needs child premises. Calls use cut decreases;
other child premises are strictly smaller syntax, never this binary entry.
The complete successful output and both final state layers are identical. -/
theorem ordinary_cut_at (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (op : BinOp) (a b : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo)
    (hp : (op == .pow) = false) (hs : op.shortCircuits = false)
    (children : (RawExpr.binop op a b).foldConst = .ok (.binop op a b) →
      let operands := if C.evalOrder.binaryLeftToRight then (a, b) else (b, a)
      PairChildren C μ cutoff k sc st m operands.1 operands.2) :
    At sc st m (knotF C (ElabV2.cut μ cutoff k) (.hoist (.binop op a b)))
      (knotF C k (.hoist (.binop op a b))) := by
  suffices h : At sc st m (hoistWith C (callBodyRec C k) (.binop op a b))
      (hoistWith C (callBodyRec C (ElabV2.cut μ cutoff k)) (.binop op a b)) from h.symm
  cases hr : (RawExpr.binop op a b).constRat? with
  | none =>
    have hf : (RawExpr.binop op a b).foldConst = .ok (.binop op a b) := by
      simp only [RawExpr.foldConst, hr]; rfl
    apply ordinary_at C _ _ sc st m _ a b op hf hp hs
    apply binop_at C _ _ sc st m op a b
    · have h := (children hf).1
      split <;> rename_i horder
      all_goals simp only [horder, ↓reduceIte] at h ⊢
      all_goals exact child_at C μ cutoff k _ sc st m h
    · have h := (children hf).2
      split <;> rename_i horder
      all_goals simp only [horder, ↓reduceIte] at h ⊢
      all_goals
        intro P x s n hrun Pc y t q hcap hg
        exact child_at C μ cutoff k _ sc t q (h P x s n hrun Pc y t q hcap hg)
  | some v =>
    rcases v with ⟨n, d⟩
    by_cases bad : (d == 0 || n % d != 0) = true
    · apply fold_error_at C (err := "a non-integral rational constant")
      simp only [RawExpr.foldConst, hr, bad, ↓reduceIte]; rfl
    · by_cases neg : n / d < 0
      · have hf : (RawExpr.binop op a b).foldConst = .ok (.unop .neg (.num (n / d).natAbs)) := by
          simp only [RawExpr.foldConst, hr, bad, neg, ↓reduceIte]; rfl
        exact hoistWith_unop_agree C _ _ sc _ _ .neg hf
          (by rw [closed_num_eq, closed_num_eq]; exact agree_refl _ _) st m
      · have hf : (RawExpr.binop op a b).foldConst = (RawExpr.num (n / d).toNat).foldConst := by
          rw [num_fold]
          simp only [RawExpr.foldConst, hr, bad, neg, ↓reduceIte]; rfl
        rw [hoistWith_fold_congr C _ _ _ hf, hoistWith_fold_congr C _ _ _ hf,
          num_eq, num_eq]
        rfl

end Cut
end Solidity.ElabAgree.Arithmetic
