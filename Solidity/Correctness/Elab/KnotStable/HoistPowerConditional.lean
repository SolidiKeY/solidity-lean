import Solidity.Correctness.Elab.CallBodyCut
import Solidity.Correctness.Elab.HoistArithmeticCongruence

namespace Solidity.ElabAgree.HoistPowerConditional

open Semantics

variable (C : Contract) [FreshNames]
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- The selected syntax is extracted from the existing production-body witness. -/
def selectedBody (a b : RawExpr) (n : Nat) (r i : String) : List RawStmt :=
  let bodyOf {ss : List RawStmt} (_ : PowerBody a b ss) := ss
  bodyOf (PowerBody.intro n r i)

omit [FreshNames] in
theorem selectedBody_power (a b : RawExpr) (n : Nat) (r i : String) :
    PowerBody a b (selectedBody a b n r i) := .intro n r i

/-- Only reached statements need a decrease. A successful callback supplies the
complete entry state for the remaining list; errors impose no tail obligation. -/
def StatementsBelow (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope) :
    List RawStmt → (ECtx × Nat) → CallMemo → Prop
  | [], _, _ => True
  | s :: ss, st, memo =>
      WellFoundedRelation.rel (μ (.stmt s) sc) cutoff ∧
      ∀ P st' memo', k (.stmt s) sc st memo = .ok ((P, st'), memo') →
        StatementsBelow μ cutoff k sc ss st' memo'

omit [FreshNames] in
/-- Direct callback agreement is a consequence of the cut at its actual scope. -/
theorem callback_cut (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (entry : ElabV2.Call) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (decrease : WellFoundedRelation.rel (μ entry sc) cutoff) :
    k entry sc st memo = ElabV2.cut μ cutoff k entry sc st memo := by
  simp only [ElabV2.cut, if_pos decrease]
  rfl

omit [FreshNames] in
/-- Generated sequences preserve the whole result, including both state layers,
and stop asking for decreases as soon as the full callback fails. -/
theorem statements_cut (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope)
    (ss : List RawStmt) (st : ECtx × Nat) (memo : CallMemo)
    (below : StatementsBelow C μ cutoff k sc ss st memo) :
    elabStmtsPWith C (fun s => k (.stmt s)) ss sc st memo =
      elabStmtsPWith C (fun s => ElabV2.cut μ cutoff k (.stmt s)) ss sc st memo := by
  induction ss generalizing st memo with
  | nil => rfl
  | cons s ss ih =>
    change (do
      let ((P, st'), memo') ← k (.stmt s) sc st memo
      let ((Q, st''), memo'') ← elabStmtsPWith C (fun s => k (.stmt s)) ss sc st' memo'
      pure ((P ++ Q, st''), memo'')) = (do
      let ((P, st'), memo') ← ElabV2.cut μ cutoff k (.stmt s) sc st memo
      let ((Q, st''), memo'') ←
        elabStmtsPWith C (fun s => ElabV2.cut μ cutoff k (.stmt s)) ss sc st' memo'
      pure ((P ++ Q, st''), memo''))
    rw [← callback_cut C μ cutoff k (.stmt s) sc st memo below.1]
    cases hrun : k (.stmt s) sc st memo with
    | error err => rfl
    | ok out =>
      rcases out with ⟨⟨P, st'⟩, memo'⟩
      simp only [bind, Except.bind]
      rw [ih st' memo' (below.2 P st' memo' hrun)]

/-- The guarded path's decrease certificate refers to the actual eager output,
width read before it, and two fresh names allocated after it. -/
def PowerBelow (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (a b : RawExpr) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  ((sc.selfFrame || sc.retainFailureData) && !sc.unchecked && sc.overflow.isNone) = true →
  (intTyOf C st.1 a).all (fun (p, _) => p == .uint) = true →
  ∀ P first last st' memo',
    eagerArgsWith C (callBodyRec C k).hoist
      (if C.evalOrder.binaryLeftToRight then [a, b] else [b, a]) false
      [some .uint, some .uint] sc st memo = .ok (((P, [first, last]), st'), memo') →
    let operands := if C.evalOrder.binaryLeftToRight then (first, last) else (last, first)
    StatementsBelow C μ cutoff k sc
      (selectedBody operands.1 operands.2 (widthIn C st.1 a)
        (toString (Var.fresh "se" st'.2)) (toString (Var.fresh "se" (st'.2 + 1))))
      (st'.1, st'.2 + 2) memo'

omit [FreshNames] in
private theorem bind_ok {β γ : Type} (x : β) (f : β → Except String γ) :
    (Except.ok x >>= f) = f x := rfl

omit [FreshNames] in
private theorem run_bind {β γ : Type} (x : ElabM β) (f : β → ElabM γ)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (x >>= f) sc st memo = (do
      let ((a, st'), memo') ← x sc st memo
      f a sc st' memo') := rfl

omit [FreshNames] in
private theorem run_pure {β : Type} (a : β)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (pure a : ElabM β) sc st memo = .ok ((a, st), memo) := rfl

omit [FreshNames] in
private theorem run_read (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (read : ElabM ElabScope) sc st memo = .ok ((sc, st), memo) := rfl

omit [FreshNames] in
private theorem run_ctx (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ctx sc st memo = .ok ((st.1, st), memo) := rfl

omit [FreshNames] in
private theorem run_fresh (base : String) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) : freshCapture base sc st memo =
      .ok ((Var.fresh base st.2, (st.1, st.2 + 1)), memo) := rfl

/-- Changing only the statement producer isolates generated power bodies.
The ordinary fallthrough and every earlier refusal remain the same computation. -/
private theorem power_body_at (rc : ElabRec C) (stmt : List RawStmt → ElabM (SProg C))
    (sc : ElabScope) (a b : RawExpr) (st : ECtx × Nat) (memo : CallMemo)
    (body : ((sc.selfFrame || sc.retainFailureData) && !sc.unchecked && sc.overflow.isNone) = true →
      (intTyOf C st.1 a).all (fun (p, _) => p == .uint) = true →
      ∀ P first last st' memo',
        eagerArgsWith C rc.hoist
          (if C.evalOrder.binaryLeftToRight then [a, b] else [b, a]) false
          [some .uint, some .uint] sc st memo = .ok (((P, [first, last]), st'), memo') →
        let operands := if C.evalOrder.binaryLeftToRight then (first, last) else (last, first)
        let ss := selectedBody operands.1 operands.2 (widthIn C st.1 a)
          (toString (Var.fresh "se" st'.2)) (toString (Var.fresh "se" (st'.2 + 1)))
        rc.elabStmtsP ss sc (st'.1, st'.2 + 2) memo' =
          stmt ss sc (st'.1, st'.2 + 2) memo') :
    hoistWith C rc (.binop .pow a b) sc st memo =
      hoistWith C {rc with elabStmtsP := stmt} (.binop .pow a b) sc st memo := by
  have fold : (RawExpr.binop .pow a b).foldConst = .ok (.binop .pow a b) := by
    simp only [RawExpr.foldConst, RawExpr.constRat?]
    cases a.constRat? <;> cases b.constRat? <;> rfl
  have hlift : (liftM (RawExpr.binop .pow a b).foldConst : ElabM RawExpr) =
      pure (.binop .pow a b) := by rw [fold]; rfl
  unfold hoistWith
  rw [hlift, pure_bind, pure_bind]
  simp -zeta only [pure_bind, show BinOp.pow.shortCircuits = false from rfl,
    Bool.false_eq_true, if_false]
  simp only [run_bind, run_read, bind_ok]
  simp only [show (BinOp.pow == BinOp.pow) = true from rfl, Bool.true_and]
  split
  next hg =>
    simp only [run_bind, run_ctx, bind_ok]
    split
    next ht =>
      simp only [run_bind, run_ctx, bind_ok]
      cases hrun : eagerArgsWith C rc.hoist
          (if C.evalOrder.binaryLeftToRight then [a, b] else [b, a]) false
          [some .uint, some .uint] sc st memo with
      | error err => rfl
      | ok out =>
        rcases out with ⟨⟨⟨P, values⟩, st'⟩, memo'⟩
        simp only [bind_ok]
        cases values with
        | nil => rfl
        | cons first tail =>
          cases tail with
          | nil => rfl
          | cons last tail =>
            cases tail with
            | cons extra rest => rfl
            | nil =>
              simp only [run_bind, run_fresh, run_pure, bind_ok]
              have hb := body hg ht P first last st' memo' hrun
              dsimp only [selectedBody] at hb
              rw [hb]
    next ht => rfl
  next hg => rfl

/-- State-sensitive Hoist power cut agreement. Structural induction supplies
only the two smaller operand computations. Generated statements are discharged
from the cut and named decreases along their actual successful prefixes.
No stability, power equality, or generated-body callback equality is assumed. -/
theorem hoist_power_cut (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (a b : RawExpr) (st : ECtx × Nat) (memo : CallMemo)
    (ihA : Agree sc ((callBodyRec C k).hoist a)
      ((callBodyRec C (ElabV2.cut μ cutoff k)).hoist a))
    (ihB : Agree sc ((callBodyRec C k).hoist b)
      ((callBodyRec C (ElabV2.cut μ cutoff k)).hoist b))
    (below : PowerBelow C μ cutoff k sc a b st memo) :
    knotF C k (.hoist (.binop .pow a b)) sc st memo =
      knotF C (ElabV2.cut μ cutoff k) (.hoist (.binop .pow a b)) sc st memo := by
  let rc := callBodyRec C k
  let rd := callBodyRec C (ElabV2.cut μ cutoff k)
  let mixed := { rc with elabStmtsP := rd.elabStmtsP }
  change hoistWith C rc (.binop .pow a b) sc st memo =
    hoistWith C rd (.binop .pow a b) sc st memo
  apply Eq.trans (b := hoistWith C mixed (.binop .pow a b) sc st memo)
  · apply power_body_at
    intro hg ht P first last st' memo' hrun
    exact statements_cut C μ cutoff k sc _ _ _
      (below hg ht P first last st' memo' hrun)
  · apply hoistWith_pow_agree C mixed rd sc a b ihA ihB _ _ st memo
    · exact hoistBinopWith_agree C rc.hoist rd.hoist sc .pow a b ihA ihB
    · intro captured first last ss _ _
      exact fun _ => agree_refl _ _


omit [FreshNames] in
private theorem bind_at {β γ : Type} {x y : ElabM β} {f g : β → ElabM γ}
    {sc : ElabScope} {st : ECtx × Nat} {memo : CallMemo}
    (h : x sc st memo = y sc st memo)
    (next : ∀ a st' memo', x sc st memo = .ok ((a, st'), memo') →
      f a sc st' memo' = g a sc st' memo') :
    (x >>= f) sc st memo = (y >>= g) sc st memo := by
  simp only [run_bind]
  rw [← h]
  cases hx : x sc st memo with
  | error err => rfl
  | ok out =>
    rcases out with ⟨⟨a, st'⟩, memo'⟩
    exact next a st' memo' hx

/-- The second eager operand is compared only after the actual first hoist and
forcing (unsigned by default; untyped, `want := none`, for the signed power
arm) both succeed, at the complete returned state. -/
def EagerAt (H K : RawExpr → ElabM (SProg C × RawExpr))
    (sc : ElabScope) (first last : RawExpr) (st : ECtx × Nat) (memo : CallMemo)
    (want : Option PrimTy := some .uint) : Prop :=
  H first sc st memo = K first sc st memo ∧
  ∀ P x st₁ m₁, H first sc st memo = .ok (((P, x), st₁), m₁) →
    ∀ discard stD mD, canDiscardArg C x sc st₁ m₁ = .ok ((discard, stD), mD) →
    ∀ Pc held st₂ m₂, forceArg C x want sc stD mD =
      .ok (((Pc, held), st₂), m₂) → H last sc st₂ m₂ = K last sc st₂ m₂

private theorem eager_at (H K : RawExpr → ElabM (SProg C × RawExpr))
    (sc : ElabScope) (first last : RawExpr) (st : ECtx × Nat) (memo : CallMemo)
    (h : EagerAt C H K sc first last st memo) :
    eagerArgsWith C H [first, last] false [some .uint, some .uint] sc st memo =
      eagerArgsWith C K [first, last] false [some .uint, some .uint] sc st memo := by
  simp only [eagerArgsWith, List.zipIdx_cons, List.zipIdx_nil, List.forIn_cons,
    List.forIn_nil, bind_assoc, pure_bind, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  apply bind_at h.1
  intro ⟨P, x⟩ st₁ m₁ hx
  apply bind_at rfl
  intro discard stD mD hd
  apply bind_at rfl
  intro ⟨Pc, held⟩ st₂ m₂ hc
  apply bind_at (h.2 P x st₁ m₁ hx discard stD mD hd Pc held st₂ m₂ hc)
  intro out st₃ m₃ hout
  rfl

/-- The signed power arm's eager operands: no expected type is forced. -/
private theorem eager_at_none (H K : RawExpr → ElabM (SProg C × RawExpr))
    (sc : ElabScope) (first last : RawExpr) (st : ECtx × Nat) (memo : CallMemo)
    (h : EagerAt C H K sc first last st memo none) :
    eagerArgsWith C H [first, last] false [] sc st memo =
      eagerArgsWith C K [first, last] false [] sc st memo := by
  simp only [eagerArgsWith, List.zipIdx_cons, List.zipIdx_nil, List.forIn_cons,
    List.forIn_nil, bind_assoc, pure_bind, List.getElem?_nil, Option.getD_none,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  apply bind_at h.1
  intro ⟨P, x⟩ st₁ m₁ hx
  apply bind_at rfl
  intro discard stD mD hd
  apply bind_at rfl
  intro ⟨Pc, held⟩ st₂ m₂ hc
  apply bind_at (h.2 P x st₁ m₁ hx discard stD mD hd Pc held st₂ m₂ hc)
  intro out st₃ m₃ hout
  rfl

/-- Ordinary fallthrough compares the second operand only after successful
capture and its actual guard. The two context reads are intentionally distinct. -/
def PairAt (H K : RawExpr → ElabM (SProg C × RawExpr))
    (sc : ElabScope) (first last : RawExpr) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  H first sc st memo = K first sc st memo ∧
  ∀ P x st₁ m₁, H first sc st memo = .ok (((P, x), st₁), m₁) →
    let powerData := powerDataNeeded C sc st₁.1 last
    ∀ Pc held st₂ m₂,
      (if powerData then captureExpr C x else captureBefore C x [last]) sc st₁ m₁ =
        .ok (((Pc, held), st₂), m₂) →
      (last.hasIncDec || last.hasIdxLen || last.hasCast ||
        hasNarrow C st₂.1 last || powerData) = true →
      H last sc st₂ m₂ = K last sc st₂ m₂

private theorem pair_at (H K : RawExpr → ElabM (SProg C × RawExpr))
    (sc : ElabScope) (first last : RawExpr) (st : ECtx × Nat) (memo : CallMemo)
    (h : PairAt C H K sc first last st memo) :
    hoistPairWith C H first last sc st memo =
      hoistPairWith C K first last sc st memo := by
  unfold hoistPairWith
  apply bind_at h.1
  intro ⟨P, x⟩ st₁ m₁ hx
  simp only [run_bind, run_read, run_ctx, bind_ok]
  split <;> rename_i hp
  all_goals
    apply bind_at rfl
    intro ⟨Pc, held⟩ st₂ m₂ hc
    have hh := h.2 P x st₁ m₁ hx Pc held st₂ m₂
    simp only [hp, if_pos] at hh
    simp only [run_bind, run_ctx, bind_ok]
    split
    next hg => simp only [run_bind]; rw [hh hc (by simpa only [hp] using hg)]
    next => rfl


private theorem binop_at (H K : RawExpr → ElabM (SProg C × RawExpr))
    (sc : ElabScope) (a b : RawExpr) (st : ECtx × Nat) (memo : CallMemo)
    (h : PairAt C H K sc
      (if C.evalOrder.binaryLeftToRight then a else b)
      (if C.evalOrder.binaryLeftToRight then b else a) st memo) :
    hoistBinopWith C H .pow a b sc st memo =
      hoistBinopWith C K .pow a b sc st memo := by
  unfold hoistBinopWith
  cases ho : C.evalOrder.binaryLeftToRight <;>
    simp only [ho, Bool.false_eq_true, ↓reduceIte] at h ⊢
  all_goals
    apply bind_at (pair_at C H K sc _ _ st memo h)
    intro out st' m' hout
    rfl

/-- Only the branch selected by the production scope/type guards contributes
operand obligations. Both schedules retain their actual successful prefixes. -/
def PowerOperandsAt (H K : RawExpr → ElabM (SProg C × RawExpr))
    (sc : ElabScope) (a b : RawExpr) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  let first := if C.evalOrder.binaryLeftToRight then a else b
  let last := if C.evalOrder.binaryLeftToRight then b else a
  if ((sc.selfFrame || sc.retainFailureData) && !sc.unchecked && sc.overflow.isNone) = true ∧
      (intTyOf C st.1 a).all (fun (p, _) => p == .uint) = true then
    EagerAt C H K sc first last st memo
  else if ((sc.selfFrame || sc.retainFailureData) && !sc.unchecked && sc.overflow.isNone) = true ∧
      (intTyOf C st.1 a).any (fun (p, _) => p == .int) = true then
    EagerAt C H K sc first last st memo none
  else PairAt C H K sc first last st memo

private theorem power_operands_at (rc rd : ElabRec C)
    (hbinL : rc.hoistBinop = hoistBinopWith C rc.hoist)
    (hbinR : rd.hoistBinop = hoistBinopWith C rd.hoist)
    (hstmt : rc.elabStmtsP = rd.elabStmtsP)
    (sc : ElabScope) (a b : RawExpr) (st : ECtx × Nat) (memo : CallMemo)
    (operands : PowerOperandsAt C rc.hoist rd.hoist sc a b st memo) :
    hoistWith C rc (.binop .pow a b) sc st memo =
      hoistWith C rd (.binop .pow a b) sc st memo := by
  have fold : (RawExpr.binop .pow a b).foldConst = .ok (.binop .pow a b) := by
    simp only [RawExpr.foldConst, RawExpr.constRat?]
    cases a.constRat? <;> cases b.constRat? <;> rfl
  have hlift : (liftM (RawExpr.binop .pow a b).foldConst : ElabM RawExpr) =
      pure (.binop .pow a b) := by rw [fold]; rfl
  unfold hoistWith
  rw [hlift, pure_bind, pure_bind]
  simp -zeta only [pure_bind, show BinOp.pow.shortCircuits = false from rfl,
    Bool.false_eq_true, if_false]
  simp only [run_bind, run_read, bind_ok]
  simp only [show (BinOp.pow == BinOp.pow) = true from rfl, Bool.true_and]
  split
  next hg =>
    simp only [run_bind, run_ctx, bind_ok]
    split
    next ht =>
      simp only [run_bind, run_ctx, bind_ok]
      have hp : EagerAt C rc.hoist rd.hoist sc
          (if C.evalOrder.binaryLeftToRight then a else b)
          (if C.evalOrder.binaryLeftToRight then b else a) st memo := by
        simpa only [PowerOperandsAt, hg, ht, and_self, ↓reduceIte] using operands
      have he : eagerArgsWith C rc.hoist
          (if C.evalOrder.binaryLeftToRight then [a, b] else [b, a]) false
          [some .uint, some .uint] sc st memo =
        eagerArgsWith C rd.hoist
          (if C.evalOrder.binaryLeftToRight then [a, b] else [b, a]) false
          [some .uint, some .uint] sc st memo := by
        cases ho : C.evalOrder.binaryLeftToRight <;>
          simp only [ho, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        all_goals exact eager_at C rc.hoist rd.hoist sc _ _ st memo hp
      rw [he]
      cases eagerArgsWith C rd.hoist
          (if C.evalOrder.binaryLeftToRight then [a, b] else [b, a]) false
          [some .uint, some .uint] sc st memo with
      | error err => rfl
      | ok out =>
        rcases out with ⟨⟨⟨P, values⟩, st'⟩, m'⟩
        cases values with
        | nil => rfl
        | cons first tail =>
          cases tail with
          | nil => rfl
          | cons last tail => cases tail <;> simp only [hstmt] <;> rfl
    next ht =>
      simp only [run_bind, run_ctx, bind_ok]
      split
      next hs =>
        simp only [run_bind, run_ctx, bind_ok]
        have hp : EagerAt C rc.hoist rd.hoist sc
            (if C.evalOrder.binaryLeftToRight then a else b)
            (if C.evalOrder.binaryLeftToRight then b else a) st memo none := by
          simpa only [PowerOperandsAt, hg, ht, hs, and_self, and_false, ↓reduceIte]
            using operands
        have he : eagerArgsWith C rc.hoist
            (if C.evalOrder.binaryLeftToRight then [a, b] else [b, a]) false [] sc st memo =
          eagerArgsWith C rd.hoist
            (if C.evalOrder.binaryLeftToRight then [a, b] else [b, a]) false [] sc st memo := by
          cases ho : C.evalOrder.binaryLeftToRight <;>
            simp only [ho, Bool.false_eq_true, ↓reduceIte] at hp ⊢
          all_goals exact eager_at_none C rc.hoist rd.hoist sc _ _ st memo hp
        rw [he]
      next hs =>
        simp only [hbinL, hbinR]
        apply bind_at (binop_at C rc.hoist rd.hoist sc a b st memo
          (by simpa only [PowerOperandsAt, hg, ht, hs, and_false, ↓reduceIte] using operands))
        intro out st' m' hout
        rfl
  next hg =>
    simp only [hbinL, hbinR]
    apply bind_at (binop_at C rc.hoist rd.hoist sc a b st memo
      (by simpa only [PowerOperandsAt, hg, false_and, ↓reduceIte] using operands))
    intro out st' m' hout
    rfl

/-- Reached-prefix variant of `hoist_power_cut`. Structural operand IH is
needed only at actually reached states; failed prefixes and skipped fallthrough
operands impose no comparison. Generated callbacks still follow named decreases. -/
theorem hoist_power_cut_at (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (a b : RawExpr) (st : ECtx × Nat) (memo : CallMemo)
    (operands : PowerOperandsAt C (callBodyRec C k).hoist
      (callBodyRec C (ElabV2.cut μ cutoff k)).hoist sc a b st memo)
    (below : PowerBelow C μ cutoff k sc a b st memo) :
    knotF C k (.hoist (.binop .pow a b)) sc st memo =
      knotF C (ElabV2.cut μ cutoff k) (.hoist (.binop .pow a b)) sc st memo := by
  let rc := callBodyRec C k
  let rd := callBodyRec C (ElabV2.cut μ cutoff k)
  let mixed := { rc with elabStmtsP := rd.elabStmtsP }
  change hoistWith C rc (.binop .pow a b) sc st memo =
    hoistWith C rd (.binop .pow a b) sc st memo
  apply Eq.trans (b := hoistWith C mixed (.binop .pow a b) sc st memo)
  · apply power_body_at
    intro hg ht P first last st' memo' hrun
    exact statements_cut C μ cutoff k sc _ _ _
      (below hg ht P first last st' memo' hrun)
  · exact power_operands_at C mixed rd rfl rfl rfl sc a b st memo operands

end Solidity.ElabAgree.HoistPowerConditional
