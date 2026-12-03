import Solidity.Correctness.Elab.HoistEncodeCongruence
import Solidity.Syntax.Elab.MeasureV2
import Solidity.Syntax.Elab.Stmt

/-! Conditional cut agreement for the statement callbacks used by ABI encoding.
The predicates retain the actual state and memo of every reached callback;
failed prefixes impose no obligations on their unexecuted suffixes. -/
namespace Solidity.ElabAgree.HoistEncodeConditional
open Semantics

variable {C : Contract} {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- Strict decreases along the executed prefix of a generated statement list.
Only successful callback results advance to the next statement. -/
def StmtsBelow (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope) :
    List RawStmt → ECtx × Nat → CallMemo → Prop
  | [], _, _ => True
  | s :: ss, st, memo =>
    WellFoundedRelation.rel (μ (.stmt s) sc) level ∧
      ∀ P st' memo', k (.stmt s) sc st memo = .ok ((P, st'), memo') →
        StmtsBelow μ level k sc ss st' memo'

/-- Generated statements run identically over the cut, including failure and
complete final state, provided just the reached statement entries decrease. -/
theorem stmts_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope)
    (ss : List RawStmt) (st : ECtx × Nat) (memo : CallMemo)
    (hstmt : StmtsBelow μ level k sc ss st memo) :
    elabStmtsPWith C (fun s => ElabV2.cut μ level k (.stmt s)) ss sc st memo =
      elabStmtsPWith C (fun s => k (.stmt s)) ss sc st memo := by
  induction ss generalizing st memo with
  | nil => rfl
  | cons s ss ih =>
    rcases hstmt with ⟨hlt, htail⟩
    have hcut : ElabV2.cut μ level k (.stmt s) sc st memo =
        k (.stmt s) sc st memo := by
      simp only [ElabV2.cut, if_pos hlt]
      rfl
    change (do
      let ((P, st'), memo') ← ElabV2.cut μ level k (.stmt s) sc st memo
      let ((Q, st''), memo'') ←
        elabStmtsPWith C (fun s => ElabV2.cut μ level k (.stmt s)) ss sc st' memo'
      pure ((P ++ Q, st''), memo'')) = (do
      let ((P, st'), memo') ← k (.stmt s) sc st memo
      let ((Q, st''), memo'') ← elabStmtsPWith C (fun s => k (.stmt s)) ss sc st' memo'
      pure ((P ++ Q, st''), memo''))
    rw [hcut]
    cases hr : k (.stmt s) sc st memo with
    | error err => rfl
    | ok out =>
      rcases out with ⟨⟨P, st'⟩, memo'⟩
      dsimp only [Bind.bind, Except.bind]
      rw [ih st' memo' (htail P st' memo' hr)]

/-- Production callback categories; each final hypothesis names one category. -/
inductive Site where
  | selector | nestedBytes | nestedBody | dynamicBytes | dynamicLength
  | arrayLength | scalarWord | body

/-- A callback-parametric computation with a sufficient invocation footprint.
The constructors below track exact requests and successful prefix states.
The internal congruence is proved by the constructors, never assumed by the
production-facing cut contract. -/
structure EncodingM (C : Contract) (β : Type) where
  run : (RawStmt → ElabM (SProg C)) → ElabM β
  reaches : (RawStmt → ElabM (SProg C)) → ElabScope → ECtx × Nat → CallMemo →
    Site → RawStmt → ElabScope → ECtx × Nat → CallMemo → Prop
  congr : ∀ f g sc st memo,
    (∀ site s sc' st' memo', reaches f sc st memo site s sc' st' memo' →
      f s sc' st' memo' = g s sc' st' memo') →
    run f sc st memo = run g sc st memo

namespace EncodingM
variable {β γ : Type}

/-- Lift an unchanged elaborator action, which makes no recursive request. -/
def lift (x : ElabM β) : EncodingM C β where
  run := fun _ => x
  reaches := fun _ _ _ _ _ _ _ _ _ => False
  congr := by intros; rfl

/-- Return without making a recursive request. -/
def pure (a : β) : EncodingM C β := lift (Pure.pure a)

/-- A statement request records its exact scope, context, counter and memo. -/
def request (tag : Site) (t : RawStmt) : EncodingM C (SProg C) where
  run := fun f => f t
  reaches := fun _ sc st memo site s sc' st' memo' =>
    site = tag ∧ s = t ∧ sc' = sc ∧ st' = st ∧ memo' = memo
  congr := by
    intro f g sc st memo h
    exact h tag t sc st memo ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Continuation requests occur only after a successful prefix, at precisely
its resulting state and memo. -/
def bind (x : EncodingM C β) (next : β → EncodingM C γ) : EncodingM C γ where
  run := fun f sc st memo =>
    match x.run f sc st memo with
    | .error e => .error e
    | .ok ((a, sta), ma) => (next a).run f sc sta ma
  reaches := fun f sc st memo site s sc' st' memo' =>
    x.reaches f sc st memo site s sc' st' memo' ∨
      ∃ a sta ma, x.run f sc st memo = .ok ((a, sta), ma) ∧
        (next a).reaches f sc sta ma site s sc' st' memo'
  congr := by
    intro f g sc st memo h
    have hx := x.congr f g sc st memo
      (fun site s sc' st' memo' hr => h site s sc' st' memo' (Or.inl hr))
    rw [← hx]
    cases he : x.run f sc st memo with
    | error e => rfl
    | ok v =>
      rcases v with ⟨⟨a, sta⟩, ma⟩
      exact (next a).congr f g sc sta ma
        (fun site s sc' st' memo' hr =>
          h site s sc' st' memo' (Or.inr ⟨a, sta, ma, he, hr⟩))

instance : Monad (EncodingM C) where
  pure := EncodingM.pure
  bind := EncodingM.bind

instance : MonadLift ElabM (EncodingM C) where
  monadLift := lift

/-- Erasure of tracked bind is ordinary elaborator bind. -/
theorem run_bind (x : EncodingM C β) (next : β → EncodingM C γ)
    (f : RawStmt → ElabM (SProg C)) :
    (EncodingM.bind x next).run f = (x.run f >>= fun a => (next a).run f) := by
  funext sc st memo
  change (match x.run f sc st memo with
    | .error e => .error e
    | .ok ((a, sta), ma) => (next a).run f sc sta ma) = (do
      let ((a, sta), ma) ← x.run f sc st memo
      (next a).run f sc sta ma)
  cases x.run f sc st memo with
  | error e => rfl
  | ok v => rcases v with ⟨⟨a, sta⟩, ma⟩; rfl

/-- The cut preserves a tracked computation when every reached statement
strictly decreases. No callback equality or stability is a premise. -/
theorem cut_run (x : EncodingM C β)
    (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (hbelow : ∀ site s sc' st' memo',
      x.reaches (fun s => k (.stmt s)) sc st memo site s sc' st' memo' →
      WellFoundedRelation.rel (μ (.stmt s) sc') level) :
    x.run (fun s => ElabV2.cut μ level k (.stmt s)) sc st memo =
      x.run (fun s => k (.stmt s)) sc st memo := by
  symm
  apply x.congr
  intro site s sc' st' memo' hr
  simp only [ElabV2.cut, if_pos (hbelow site s sc' st' memo' hr)]
  rfl

/-- Erasure of a pure result retains both state layers unchanged. -/
theorem run_pure (a : β) (f : RawStmt → ElabM (SProg C)) :
    (Pure.pure a : EncodingM C β).run f = (Pure.pure a : ElabM β) := rfl

/-- Generated statements retain their source order and concatenated programs. -/
def statements (site : Site) : List RawStmt → EncodingM C (SProg C)
  | [] => pure []
  | s :: ss => do
    let P ← request site s
    let Q ← statements site ss
    pure (P ++ Q)

/-- The tracked list is exactly the production statement-list helper. -/
theorem run_statements (site : Site) (ss : List RawStmt)
    (f : RawStmt → ElabM (SProg C)) :
    (statements site ss).run f = elabStmtsPWith C f ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [statements, Bind.bind, run_bind, request, pure, lift, ih, elabStmtsPWith]

/-- Tracked iteration erases to the production list loop, including early exit. -/
theorem run_forIn {δ : Type} (xs : List δ) (init : β)
    (step : δ → β → EncodingM C (ForInStep β))
    (f : RawStmt → ElabM (SProg C)) :
    (forIn xs init step).run f = forIn xs init (fun a b => (step a b).run f) := by
  induction xs generalizing init with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.forIn_cons, Bind.bind, run_bind]
    congr 1
    funext r
    cases r <;> simp only [run_pure, ih]

variable [FreshNames]

/-- Byte capture retains the production memory-name fast path and otherwise
requests the declaration after allocating its fresh memory name. -/
def bytes (site : Site) (a : RawExpr) : EncodingM C (SProg C × String) := do
  if let .name x := a then
    if let .ok (.mpath ..) := synth C (← lift nctx) a then return ([], x)
  let x := toString (← lift (freshCapture "mv"))
  pure (← statements site [.declMemory (.named "bytes") x (some a)], x)

/-- Erasing the byte footprint gives the unchanged production implementation. -/
theorem run_bytes (site : Site) (a : RawExpr) (f : RawStmt → ElabM (SProg C)) :
    (bytes site a).run f = abiMemBytesWith C f a := by
  unfold bytes abiMemBytesWith
  cases a <;> simp only [Bind.bind, run_bind, run_pure, lift, pure, run_statements]
  congr 1
  funext Γ
  split <;> simp_all only [Bind.bind, run_bind, run_pure, run_statements]

/-- Byte capture cut agreement asks for strict decreases only at requests
reached by its unchanged production implementation. -/
theorem bytes_cut_run (site : Site) (a : RawExpr)
    (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (hcapture : ∀ tag s sc' st' memo',
      (bytes site a).reaches (fun s => k (.stmt s)) sc st memo tag s sc' st' memo' →
      WellFoundedRelation.rel (μ (.stmt s) sc') level) :
    abiMemBytesWith C (fun s => ElabV2.cut μ level k (.stmt s)) a sc st memo =
      abiMemBytesWith C (fun s => k (.stmt s)) a sc st memo := by
  rw [← run_bytes site a, ← run_bytes site a]
  exact cut_run _ μ level k sc st memo hcapture

end EncodingM
end Solidity.ElabAgree.HoistEncodeConditional
