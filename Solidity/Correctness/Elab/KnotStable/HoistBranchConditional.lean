import Solidity.Correctness.Elab.CallBodyCut
import Solidity.Correctness.Elab.HoistBranchCongruence

namespace Solidity.ElabAgree.HoistBranchConditional

open Solidity Semantics

/-- Agreement at the complete initial state; continuations are compared only
at the state and memo produced by this particular successful first stage. -/
theorem bind_at {α β : Type} (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (x y : ElabM α) (f g : α → ElabM β)
    (hx : x sc st memo = y sc st memo)
    (hnext : ∀ a st' memo', x sc st memo = .ok ((a, st'), memo') →
      f a sc st' memo' = g a sc st' memo') :
    (x >>= f) sc st memo = (y >>= g) sc st memo := by
  change (do let ((a, s), m) ← x sc st memo; f a sc s m) =
    (do let ((a, s), m) ← y sc st memo; g a sc s m)
  rw [← hx]
  cases hr : x sc st memo with
  | error err => rfl
  | ok v =>
    rcases v with ⟨⟨a, s⟩, m⟩
    exact hnext a s m hr

theorem read_bind_at {β : Type} (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (f g : ElabScope → ElabM β)
    (h : f sc sc st memo = g sc sc st memo) :
    (read >>= f) sc st memo = (read >>= g) sc st memo := h

theorem ctx_bind_at {β : Type} (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (f g : ECtx → ElabM β)
    (h : f st.1 sc st memo = g st.1 sc st memo) :
    (ctx >>= f) sc st memo = (ctx >>= g) sc st memo := h

theorem get_bind_at {β : Type} (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (f g : (ECtx × Nat) → ElabM β) (h : f st sc st memo = g st sc st memo) :
    (get >>= f) sc st memo = (get >>= g) sc st memo := h

theorem memo_bind_at {β : Type} (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (f g : CallMemo → ElabM β) (h : f memo sc st memo = g memo sc st memo) :
    (getThe CallMemo >>= f) sc st memo = (getThe CallMemo >>= g) sc st memo := h

theorem set_bind_at {β : Type} (sc : ElabScope) (st saved : ECtx × Nat) (memo : CallMemo)
    (f g : PUnit → ElabM β) (h : f ⟨⟩ sc saved memo = g ⟨⟩ sc saved memo) :
    (set saved >>= f) sc st memo = (set saved >>= g) sc st memo := h

theorem restoreMemo_bind_at {β : Type} (sc : ElabScope) (st : ECtx × Nat)
    (memo saved : CallMemo) (f g : PUnit → ElabM β)
    (h : f ⟨⟩ sc st saved = g ⟨⟩ sc st saved) :
    (modifyThe CallMemo (fun _ => saved) >>= f) sc st memo =
      (modifyThe CallMemo (fun _ => saved) >>= g) sc st memo := h

theorem ite_at {β : Type} (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (p : Prop) [Decidable p] (x y x' y' : ElabM β)
    (ht : p → x sc st memo = x' sc st memo) (hf : ¬p → y sc st memo = y' sc st memo) :
    (if p then x else y) sc st memo = (if p then x' else y') sc st memo := by
  split
  · exact ht ‹_›
  · exact hf ‹_›

/-- Save both state layers and compose two actual stages. The continuation
receives the saved layers and runs at the actual second-stage output state.
Refusals require no continuation proof; restoration stays explicit at use sites. -/
theorem savedStages_at {δ ε β : Type} (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (x y : ElabM δ) (probe : δ → ElabM ε)
    (f g : (ECtx × Nat) → CallMemo → δ → ε → ElabM β)
    (hxy : x sc st memo = y sc st memo)
    (hnext : ∀ a sa ma b sb mb, y sc st memo = .ok ((a, sa), ma) →
      probe a sc sa ma = .ok ((b, sb), mb) →
      f st memo a b sc sb mb = g st memo a b sc sb mb) :
    (do let saved ← get; let savedMemo ← getThe CallMemo
        let a ← x; let b ← probe a; f saved savedMemo a b) sc st memo =
    (do let saved ← get; let savedMemo ← getThe CallMemo
        let a ← y; let b ← probe a; g saved savedMemo a b) sc st memo := by
  apply get_bind_at
  apply memo_bind_at
  apply bind_at
  · exact hxy
  · intro a sa ma ha
    rw [hxy] at ha
    apply bind_at
    · rfl
    · intro b sb mb hb
      exact hnext a sa ma b sb mb ha hb

variable (C : Contract) [FreshNames]
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- Strict decreases for the statement callbacks actually reached in a list.
A refusal at a statement imposes no obligation on the remaining statements.
This describes the production list runner, not an alternative evaluator. -/
def StmtsBelow (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) : List RawStmt → ECtx × Nat → CallMemo → Prop
  | [], _, _ => True
  | s :: ss, st, memo =>
      WellFoundedRelation.rel (μ (.stmt s) sc) cutoff ∧
      ∀ P st' memo', k (.stmt s) sc st memo = .ok ((P, st'), memo') →
        StmtsBelow μ cutoff k sc ss st' memo'

omit [FreshNames] in
/-- Cut equality at one actual callback input and reader scope. No property
of the knot, its outputs, or the choice of well-founded measure is assumed. -/
theorem callback_at (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (i : ElabV2.Call)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (h : WellFoundedRelation.rel (μ i sc) cutoff) :
    ElabV2.cut μ cutoff k i sc st memo = k i sc st memo := by
  simp only [ElabV2.cut, if_pos h]
  rfl

/-- Generated statements retain exact refusals and the complete final result,
context, fresh-name counter and memo. Later decreases are needed only after
an actual successful earlier statement, at its produced state. -/
theorem stmts_at (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope)
    (body : List RawStmt) (st : ECtx × Nat) (memo : CallMemo)
    (h : StmtsBelow C μ cutoff k sc body st memo) :
    (callBodyRec C (ElabV2.cut μ cutoff k)).elabStmtsP body sc st memo =
      (callBodyRec C k).elabStmtsP body sc st memo := by
  change elabStmtsPWith C (fun s => ElabV2.cut μ cutoff k (.stmt s)) body sc st memo =
    elabStmtsPWith C (fun s => k (.stmt s)) body sc st memo
  induction body generalizing st memo with
  | nil => rfl
  | cons s ss ih =>
    rcases h with ⟨hlt, hnext⟩
    simp only [elabStmtsPWith]
    apply bind_at
    · exact callback_at C μ cutoff k (.stmt s) sc st memo hlt
    · intro P st' memo' hr
      rw [callback_at C μ cutoff k (.stmt s) sc st memo hlt] at hr
      apply bind_at
      · exact ih st' memo' (hnext P st' memo' hr)
      · intros
        rfl

/-- The production statement list for a short-circuit capture. -/
def shortCircuitBody (op : BinOp) (captured b : RawExpr) (x : String) : List RawStmt :=
  [.decl (.named "bool") x (some captured),
    .ite (if op == .and then .name x else .unop .not (.name x))
      [.assign (.name x) b] []]

section ShortCircuit
variable (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (op : BinOp) (a b : RawExpr) (hshort : op.shortCircuits = true)
    (ha : Agree sc ((callBodyRec C (ElabV2.cut μ cutoff k)).hoist a)
      ((callBodyRec C k).hoist a))
    (hbody : ∀ captured st₁ memo₁,
      (callBodyRec C k).hoist a sc st memo = .ok ((captured, st₁), memo₁) →
      (b.hasCall || b.hasIncDec || hasNarrow C st₁.1 b ||
        powerDataNeeded C sc st₁.1 b) = true →
      ∀ fresh st₂ memo₂,
      freshCapture "se" sc st₁ memo₁ = .ok ((fresh, st₂), memo₂) →
      StmtsBelow C μ cutoff k sc (shortCircuitBody op captured.2 b (toString fresh)) st₂ memo₂)
include hshort hbody
/-- Short-circuit agreement at an arbitrary complete entry state. The child
hypothesis is pointwise; every direct knot callback is justified by a strict
decrease, only after the actual left operand and fresh capture succeed. -/
theorem shortCircuit_reached_at
    (hleft : (callBodyRec C (ElabV2.cut μ cutoff k)).hoist a sc st memo =
      (callBodyRec C k).hoist a sc st memo) :
    knotF C (ElabV2.cut μ cutoff k) (.hoist (.binop op a b)) sc st memo =
      knotF C k (.hoist (.binop op a b)) sc st memo := by
  have ops : op = .and ∨ op = .or := by cases op <;> simp_all [BinOp.shortCircuits]
  have npow : (op == .pow) = false := by rcases ops with rfl | rfl <;> rfl
  have fold : (RawExpr.binop op a b).foldConst = .ok (.binop op a b) := by
    rcases ops with rfl | rfl <;> simp only [RawExpr.foldConst, RawExpr.constRat?] <;>
      cases a.constRat? <;> cases b.constRat? <;> rfl
  have hlift : (liftM (RawExpr.binop op a b).foldConst : ElabM RawExpr) =
      pure (.binop op a b) := by rw [fold]; rfl
  change hoistWith C (callBodyRec C (ElabV2.cut μ cutoff k)) (.binop op a b) sc st memo =
    hoistWith C (callBodyRec C k) (.binop op a b) sc st memo
  unfold hoistWith
  extract_lets
  rw [hlift]
  simp -zeta only [pure_bind, npow, Bool.false_and, Bool.false_eq_true, if_false, hshort, if_true]
  apply read_bind_at
  dsimp only
  apply bind_at
  · exact hleft
  · intro captured st₁ memo₁ hr
    rw [hleft] at hr
    rcases captured with ⟨P, captured⟩
    let needed := b.hasCall || b.hasIncDec || hasNarrow C st₁.1 b ||
      powerDataNeeded C sc st₁.1 b
    apply ctx_bind_at
    apply read_bind_at
    apply ctx_bind_at
    by_cases hn : needed = true
    · dsimp only [needed] at hn
      simp only [hn, if_true]
      apply bind_at
      · rfl
      · intro fresh st₂ memo₂ hf
        apply bind_at
        · exact stmts_at C μ cutoff k sc _ st₂ memo₂ (hbody _ _ _ hr hn _ _ _ hf)
        · intros
          rfl
    · dsimp only [needed] at hn
      simp only [hn, Bool.false_eq_true, if_false]

include ha in
theorem shortCircuit_at :
    knotF C (ElabV2.cut μ cutoff k) (.hoist (.binop op a b)) sc st memo =
      knotF C k (.hoist (.binop op a b)) sc st memo :=
  shortCircuit_reached_at C μ cutoff k sc st memo op a b hshort hbody (ha st memo)
end ShortCircuit

/-- The production effects test, evaluated in the post-condition context. -/
def conditionalEffects (sc : ElabScope) (Γ : ECtx) (a b : RawExpr) : Bool :=
  a.hasCall || b.hasCall || a.hasIncDec || b.hasIncDec ||
    (a matches .ternary ..) || (b matches .ternary ..) ||
    hasNarrow C Γ a || hasNarrow C Γ b ||
    powerDataNeeded C sc Γ a || powerDataNeeded C sc Γ b

/-- Actual successful hoist and synthesis stages of a type probe. This is an
observation of production runs, retaining both intermediate state layers. -/
def TypedRun (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (e : RawExpr)
    (typed : (Γ : NCtx) × TExpr C Γ.ctx) (w : Nat) : Prop :=
  ∃ captured stH memoH stT memoT,
    (callBodyRec C k).hoist e sc st memo = .ok ((captured, stH), memoH) ∧
    synthM C captured.2 sc stH memoH = .ok ((typed, stT), memoT) ∧
    w = widthIn C stT.1 captured.2

/-- The location bit read by the production reference probe. -/
def memoryEndpoint {Γ : Ctx} (t : TExpr C Γ) : Bool :=
  match t with | .mpath .. => true | _ => false

/-- The type and location observed before production restores the probe state. -/
def ProbeRun (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (e : RawExpr)
    (ty : Ty) (memory : Bool) : Prop :=
  ∃ typed w, TypedRun C k sc st memo e typed w ∧ ty = typed.2.ty ∧
    memory = memoryEndpoint C typed.2

/-- Exactly the successful checks preceding a reference destination allocation. -/
def ReferenceReady (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (a b : RawExpr) (R : RefTy) : Prop :=
  ∃ typed w ta ma tb mb,
    TypedRun C k sc st memo (if a.isLit then b else a) typed w ∧ typed.2.ty = .ref R ∧
    ProbeRun C k sc st memo a ta ma ∧ ProbeRun C k sc st memo b tb mb ∧
    (ta == .ref R && tb == .ref R && (ma || mb)) = true

/-- Reached conditional statement-list entries. Constructors record the actual
prefix runs, guards, captures and states; they require nothing of unselected
bodies. The copy entry follows the successful declaration and shape update. -/
inductive ConditionalReached (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (c a b : RawExpr) :
    List RawStmt → ECtx × Nat → CallMemo → Prop
  | string {fresh st' memo'} : (hoistWith.stringsOnly a && hoistWith.stringsOnly b) = true →
      freshCapture "mv" sc st memo = .ok ((fresh, st'), memo') →
      ConditionalReached k sc st memo c a b
        [.declMemory (.named "string") (toString fresh) none,
         .ite c [.assign (.name (toString fresh)) a] [.assign (.name (toString fresh)) b]] st' memo'
  | value {typed w p hp fresh st' memo'} :
      (hoistWith.stringsOnly a && hoistWith.stringsOnly b) ≠ true →
      conditionalEffects C sc st.1 a b = true →
      TypedRun C k sc st memo (if a.isLit then b else a) typed w →
      (∀ R, typed.2.ty ≠ .ref R) → typed.2.toVal? = some ⟨p, hp⟩ →
      freshCapture "se" sc st memo = .ok ((fresh, st'), memo') →
      ConditionalReached k sc st memo c a b
        [.decl (.named (tyName p w)) (toString fresh) none,
         .ite c [.assign (.name (toString fresh)) a] [.assign (.name (toString fresh)) b]] st' memo'
  | memory {R fresh stS memoS st' memo'} :
      (hoistWith.stringsOnly a && hoistWith.stringsOnly b) ≠ true →
      conditionalEffects C sc st.1 a b = true → ReferenceReady C k sc st memo a b R →
      ElabM.lift (shapeCheck C st.1 (exprShape C st.1 a) b) sc st memo = .ok (((), stS), memoS) →
      freshCapture "mv" sc stS memoS = .ok ((fresh, st'), memo') →
      ConditionalReached k sc st memo c a b
        [.declMemory (rawTyW (exprShape C st.1 a) (.ref R) "") (toString fresh) none] st' memo'
  | copy {R fresh stS memoS st' memo' D stD memoD stQ memoQ} :
      (hoistWith.stringsOnly a && hoistWith.stringsOnly b) ≠ true →
      conditionalEffects C sc st.1 a b = true → ReferenceReady C k sc st memo a b R →
      ElabM.lift (shapeCheck C st.1 (exprShape C st.1 a) b) sc st memo = .ok (((), stS), memoS) →
      freshCapture "mv" sc stS memoS = .ok ((fresh, st'), memo') →
      (callBodyRec C k).elabStmtsP
        [.declMemory (rawTyW (exprShape C st.1 a) (.ref R) "") (toString fresh) none]
        sc st' memo' = .ok ((D, stD), memoD) →
      declareShape (toString fresh) (exprShape C st.1 a) sc stD memoD = .ok (((), stQ), memoQ) →
      ConditionalReached k sc st memo c a b
        [.ite c [.assign (.name (toString fresh)) a] [.assign (.name (toString fresh)) b]] stQ memoQ

/-- Reached lists are precisely among the existing conditional body forms. -/
theorem ConditionalReached.body {k sc st memo c a b body st' memo'}
    (h : ConditionalReached C k sc st memo c a b body st' memo') :
    ConditionalBody c a b body := by cases h <;> constructor

section Conditional
variable (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (c a b : RawExpr)
    (hc : Agree sc ((callBodyRec C (ElabV2.cut μ cutoff k)).hoist c) ((callBodyRec C k).hoist c))
    (ha : Agree sc ((callBodyRec C (ElabV2.cut μ cutoff k)).hoist a) ((callBodyRec C k).hoist a))
    (hb : Agree sc ((callBodyRec C (ElabV2.cut μ cutoff k)).hoist b) ((callBodyRec C k).hoist b))
    (hbody : ∀ captured st₁ memo₁,
      (callBodyRec C k).hoist c sc st memo = .ok ((captured, st₁), memo₁) →
      ∀ body st' memo', ConditionalReached C k sc st₁ memo₁ captured.2 a b body st' memo' →
        StmtsBelow C μ cutoff k sc body st' memo')
include hbody
/-- Conditional cut agreement from reached child agreement and strict
statement decreases at the entries reached by the production continuation. -/
theorem conditional_reached_at
    (hcond : (callBodyRec C (ElabV2.cut μ cutoff k)).hoist c sc st memo =
      (callBodyRec C k).hoist c sc st memo)
    (hchildren : ∀ captured s m, (callBodyRec C k).hoist c sc st memo = .ok ((captured, s), m) →
      (hoistWith.stringsOnly a && hoistWith.stringsOnly b) ≠ true → conditionalEffects C sc s.1 a b = true →
      let eq := fun e => (callBodyRec C (ElabV2.cut μ cutoff k)).hoist e sc s m =
        (callBodyRec C k).hoist e sc s m
      eq (if a.isLit then b else a) ∧ ∀ typed w R,
        TypedRun C k sc s m (if a.isLit then b else a) typed w → typed.2.ty = .ref R →
        eq a ∧ ∀ ta ma, ProbeRun C k sc s m a ta ma → eq b) :
    knotF C (ElabV2.cut μ cutoff k) (.hoist (.ternary c a b)) sc st memo =
      knotF C k (.hoist (.ternary c a b)) sc st memo := by
  have hlift : (liftM (RawExpr.ternary c a b).foldConst : ElabM RawExpr) =
      pure (.ternary c a b) := rfl
  change hoistWith C (callBodyRec C (ElabV2.cut μ cutoff k)) (.ternary c a b) sc st memo =
    hoistWith C (callBodyRec C k) (.ternary c a b) sc st memo
  unfold hoistWith
  extract_lets
  rw [hlift]
  simp -zeta only [pure_bind]
  apply bind_at
  · exact hcond
  · intro captured st₁ memo₁ hr
    rw [hcond] at hr
    have bodies := hbody captured st₁ memo₁ hr
    have children := hchildren captured st₁ memo₁ hr
    rcases captured with ⟨P, captured⟩
    by_cases hs : (hoistWith.stringsOnly a && hoistWith.stringsOnly b) = true
    · simp only [hs, if_true]
      apply bind_at
      · rfl
      · intro fresh st₂ memo₂ hf
        apply bind_at
        · exact stmts_at C μ cutoff k sc _ st₂ memo₂ (bodies _ _ _ (.string hs hf))
        · intros
          rfl
    · simp only [hs, Bool.false_eq_true, if_false]
      apply ctx_bind_at
      apply ctx_bind_at
      apply read_bind_at
      apply ctx_bind_at
      apply read_bind_at
      apply ctx_bind_at
      change ((if conditionalEffects C sc st₁.1 a b then _ else _) : ElabM (SProg C × RawExpr))
          sc st₁ memo₁ =
        ((if conditionalEffects C sc st₁.1 a b then _ else _) : ElabM (SProg C × RawExpr)) sc st₁ memo₁
      by_cases he : conditionalEffects C sc st₁.1 a b = true
      · simp only [he, if_true]
        apply savedStages_at sc st₁ memo₁
          ((callBodyRec C (ElabV2.cut μ cutoff k)).hoist (if a.isLit then b else a))
          ((callBodyRec C k).hoist (if a.isLit then b else a)) (fun cap => synthM C cap.2)
        · exact (children hs he).1
        · intro capT stH memoH typed stT memoT hH hT
          have typedRun : TypedRun C k sc st₁ memo₁ (if a.isLit then b else a)
              typed (widthIn C stT.1 capT.2) := ⟨capT, stH, memoH, stT, memoT, hH, hT, rfl⟩
          rcases typed with ⟨Γ, t⟩
          apply ctx_bind_at
          apply set_bind_at
          apply restoreMemo_bind_at
          dsimp only
          cases hty : t.ty with
          | prim p₀ =>
            dsimp only
            cases hv : t.toVal? with
            | none => rfl
            | some v =>
              rcases v with ⟨p, hp⟩
              dsimp only
              apply bind_at
              · rfl
              · intro fresh st₂ memo₂ hf
                apply bind_at
                · apply stmts_at C μ cutoff k sc _ st₂ memo₂
                  exact bodies _ _ _ (.value hs he typedRun (by intro R; simp [hty]) hv hf)
                · intros
                  rfl
          | ref R =>
            have probes := (children hs he).2 _ _ R typedRun hty
            dsimp +zetaDelta only
            simp only [bind_assoc, pure_bind]
            apply savedStages_at sc st₁ memo₁
              ((callBodyRec C (ElabV2.cut μ cutoff k)).hoist a) ((callBodyRec C k).hoist a)
              (fun cap => synthM C cap.2)
            · exact probes.1
            · intro capA stAH memoAH typedA stAT memoAT hA hSA
              rcases typedA with ⟨ΓA, tA⟩
              have probeA : ProbeRun C k sc st₁ memo₁ a tA.ty (memoryEndpoint C tA) :=
                ⟨⟨ΓA, tA⟩, widthIn C stAT.1 capA.2,
                  ⟨capA, stAH, memoAH, stAT, memoAT, hA, hSA, rfl⟩, rfl, rfl⟩
              apply set_bind_at
              apply restoreMemo_bind_at
              dsimp only
              apply savedStages_at sc st₁ memo₁
                ((callBodyRec C (ElabV2.cut μ cutoff k)).hoist b) ((callBodyRec C k).hoist b)
                (fun cap => synthM C cap.2)
              · exact probes.2 _ _ probeA
              · intro capB stBH memoBH typedB stBT memoBT hB hSB
                rcases typedB with ⟨ΓB, tB⟩
                have probeB : ProbeRun C k sc st₁ memo₁ b tB.ty (memoryEndpoint C tB) :=
                  ⟨⟨ΓB, tB⟩, widthIn C stBT.1 capB.2,
                    ⟨capB, stBH, memoBH, stBT, memoBT, hB, hSB, rfl⟩, rfl, rfl⟩
                apply set_bind_at
                apply restoreMemo_bind_at
                dsimp only
                apply ite_at
                · intro hvv
                  have checked : (tA.ty == .ref R && tB.ty == .ref R &&
                      (memoryEndpoint C tA || memoryEndpoint C tB)) = true := by
                    cases tA <;> cases tB <;> exact hvv
                  have ready : ReferenceReady C k sc st₁ memo₁ a b R :=
                    ⟨⟨Γ, t⟩, widthIn C stT.1 capT.2, tA.ty, memoryEndpoint C tA,
                      tB.ty, memoryEndpoint C tB, typedRun, hty, probeA, probeB, checked⟩
                  apply ctx_bind_at
                  apply bind_at
                  · rfl
                  · intro u stS memoS hS
                    cases u
                    apply bind_at
                    · rfl
                    · intro fresh st₂ memo₂ hf
                      have declEq := stmts_at C μ cutoff k sc _ st₂ memo₂
                        (bodies _ _ _ (.memory hs he ready hS hf))
                      apply bind_at
                      · exact declEq
                      · intro D stD memoD hD
                        rw [declEq] at hD
                        apply bind_at
                        · rfl
                        · intro u stQ memoQ hQ
                          cases u
                          apply bind_at
                          · exact stmts_at C μ cutoff k sc _ stQ memoQ
                              (bodies _ _ _ (.copy hs he ready hS hf hD hQ))
                          · intros
                            rfl
                · intro _
                  rfl

      · simp only [he, Bool.false_eq_true, if_false]

include hc ha hb in
theorem conditional_at :
    knotF C (ElabV2.cut μ cutoff k) (.hoist (.ternary c a b)) sc st memo =
      knotF C k (.hoist (.ternary c a b)) sc st memo := by
  apply conditional_reached_at C μ cutoff k sc st memo c a b hbody (hc st memo)
  intro captured s m _ _ _
  refine ⟨?_, fun _ _ _ _ _ => ⟨ha s m, fun _ _ _ => hb s m⟩⟩
  split <;> first | exact ha s m | exact hb s m
end Conditional

end Solidity.ElabAgree.HoistBranchConditional
