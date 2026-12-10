import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.StraightExecution
import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.StraightPushTuple

/-! Relation-generic composition of exact straight executions. Each public form
normalizes its actual evaluators from local child results. `Cases` retains all
four success/failure pairings; `Agree` discharges only the mixed ones. Source
failures retain their own halt and post-state; intrinsic failures have no state
in `TRes`. Source push/pop representations remain the separate SC2 export gap. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Simulation.StraightCompose

open StraightExecution StraightPushTuple

/-- The four local obligations, including both mixed outcomes. -/
structure Cases {H A S B : Type} (s : Except H A × S) (i : TRes B)
    (Rel : (Except H A × S) → TRes B → Prop) : Prop where
  fail_fail : ∀ w after e, s = (.error w, after) → i = .error e →
    Rel (.error w, after) (.error e)
  fail_ok : ∀ w after o, s = (.error w, after) → i = .ok o →
    Rel (.error w, after) (.ok o)
  ok_fail : ∀ v after e, s = (.ok v, after) → i = .error e →
    Rel (.ok v, after) (.error e)
  ok_ok : ∀ v after o, s = (.ok v, after) → i = .ok o → Rel (.ok v, after) (.ok o)

/-- The four obligations cover every pair of outcomes. -/
theorem Cases.holds {H A S B : Type} {s : Except H A × S} {i : TRes B}
    {Rel : (Except H A × S) → TRes B → Prop} (h : Cases s i Rel) : Rel s i := by
  rcases s with ⟨r, after⟩
  cases r with
  | error w => cases i with
    | error e => exact h.fail_fail w after e rfl rfl
    | ok o => exact h.fail_ok w after o rfl rfl
  | ok v => cases i with
    | error e => exact h.ok_fail v after e rfl rfl
    | ok o => exact h.ok_ok v after o rfl rfl

/-- Exact, relation-free normalizations; no whole-statement equation is a premise
of the per-form constructors below. -/
structure ExactPair {H A S B : Type} (actualS : Except H A × S) (actualI : TRes B) where
  source : Except H A × S
  intrinsic : TRes B
  source_eq : actualS = source
  intrinsic_eq : actualI = intrinsic

namespace ExactPair
variable {H A S B : Type} {s : Except H A × S} {i : TRes B} (p : ExactPair s i)

/-- The full result relation type, with neither side decoded or projected. -/
abbrev Relation (_p : ExactPair s i) := (Except H A × S) → TRes B → Prop

/-- Local per-form agreement of the normalized outcomes. -/
def Agree : Prop := match p.source.1, p.intrinsic with
  | .error _, .error _ => True
  | .ok _, .ok _ => True
  | _, _ => False

/-- Exact paired failures with separate halts and the actual Source post-state. -/
theorem paired_fail {w after e} (hs : p.source = (.error w, after))
    (hi : p.intrinsic = .error e) : s = (.error w, after) ∧ i = .error e :=
  ⟨p.source_eq.trans hs, p.intrinsic_eq.trans hi⟩

/-- Exact paired successes, including the actual post-states in the two results. -/
theorem paired_ok {v after o} (hs : p.source = (.ok v, after))
    (hi : p.intrinsic = .ok o) : s = (.ok v, after) ∧ i = .ok o :=
  ⟨p.source_eq.trans hs, p.intrinsic_eq.trans hi⟩

/-- Carry an arbitrary result relation through all four normalized outcomes. -/
theorem compose_total (Rel : (Except H A × S) → TRes B → Prop)
    (h : Cases p.source p.intrinsic Rel) : Rel s i :=
  Eq.mpr (congrArg (fun x => Rel x i) p.source_eq)
    (Eq.mpr (congrArg (Rel p.source) p.intrinsic_eq) h.holds)

/-- Agreement removes the mixed obligations without identifying halts or states. -/
theorem compose (Rel : (Except H A × S) → TRes B → Prop) (ha : p.Agree)
    (hff : ∀ w after e, p.source = (.error w, after) → p.intrinsic = .error e →
      Rel (.error w, after) (.error e))
    (hoo : ∀ v after o, p.source = (.ok v, after) → p.intrinsic = .ok o →
      Rel (.ok v, after) (.ok o)) : Rel s i := by
  apply p.compose_total Rel
  refine ⟨hff, ?_, ?_, hoo⟩
  · intro w after o hs hi
    have h := ha; unfold Agree at h; rw [hs, hi] at h; exact h.elim
  · intro v after e hs hi
    have h := ha; unfold Agree at h; rw [hs, hi] at h; exact h.elim
end ExactPair

variable {C : Contract} {Γ Γ₁ Γ₂ : Ctx}

/-- Captured continuation after the named prefix result. -/
def captureFrom {H : HTy} (h : Ext Γ Γ₁) (write : TStep C Γ₁ Γ₁)
    (r : TRes (Solidity.Out C H Γ₁)) : TRes (Solidity.Out C H Γ) :=
  match r with
  | .error e => .error e
  | .ok o => (write o.st).map fun o' => ⟨o'.st.drop h, o.ext.trans o'.ext⟩

/-- Declaration continuation from named prefix and initializer results. -/
def declarationFrom {H : HTy} (p : PrimTy) (init : TRes p.Denote)
    (r : TRes (Solidity.Out C H Γ₁)) : TRes (Solidity.Out C H (.val p :: Γ₁)) :=
  match r with
  | .error e => .error e
  | .ok o => init.map fun x =>
      ⟨o.st.push (t := .val p) x, o.ext.trans (List.prefix_refl _)⟩

/-- Tuple sequence continuation after its first named result. -/
def sequenceFrom {H : HTy} (tail : TStep C Γ₁ Γ₂)
    (r : TRes (Solidity.Out C H Γ₁)) : TRes (Solidity.Out C H Γ₂) :=
  match r with
  | .error e => .error e
  | .ok o => (tail o.st).map fun o' => ⟨o'.st, o.ext.trans o'.ext⟩

/-- Source declaration continuation from named expression and conversion results. -/
def initializerFrom {E : Source.Env} {Γs : Source.RCtx} {σs τ : Source.STy}
    (outer : Source.Locals E.layout [])
    (r : Except (Source.AssumptionV2.Halt E) (Source.RVal E.layout σs)) (st1 : Source.St E)
    (rc : Except Source.Halt (Source.Val E.layout τ) × Source.AssumptionV2.State E Γs) :
    Except (Source.AssumptionV2.Halt E) (Source.Out E.layout Γs (τ :: Γs)) ×
      Source.AssumptionV2.State E [] :=
  match r with
  | .error w => (.error w, (outer, st1))
  | .ok _ => match rc with
    | (.ok v, (l2, st2)) => (.ok (.normal (.cons v l2)), (outer, st2))
    | (.error w, (_, st2)) => (.error (.source w), (outer, st2))

/-- Storage alias declaration from named capture-prefix and RHS results. -/
def storageFrom {H : HTy} (ρ : RefTy) (rr : TRes (Storage C × SRef C (.ref ρ)))
    (ri : TRes (Solidity.Out C H Γ₁)) : TRes (Solidity.Out C H (.alias ρ :: Γ₁)) :=
  match ri with
  | .error e => .error e
  | .ok o => rr.map fun p =>
      ⟨(o.st.withStorage p.1).push (t := .alias ρ) (some p.2), o.ext.trans (List.prefix_refl _)⟩
section Forms
open Solidity.Source Solidity.Source.AssumptionV2
variable {E : Env} {R : List STy} {M : Bool} {k : SCtx} {Γs : RCtx}
variable (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
  (ops : StatementCalls E) (path : List Nat) (calls : List Decl)
  (l : Locals E.layout Γs) (outer : Locals E.layout []) (st : St E)

section Declaration
variable (τ : STy) (pre : TStep C Γ Γ₁) (p : PrimTy) (σ : State C Γ)
  {ri : TRes (Solidity.Out C σ.H Γ₁)} (hpre : pre σ = ri)
local notation "src" => ExceptT.run (StatementStep.old (R := R) (M := M) (k := k) G F n nps ph ops path calls (RStmt.declVar τ) l) (outer, st)
local notation "tgt" => declCaptured pre p none σ

/-- `T x;`: zero evaluation on Source, capture and default declaration on intrinsic. -/
def declVar : ExactPair src tgt where
  source := match (zeroVal (E := E) (Γ := Γs) n τ).run (l, st) with
    | (.ok v, (l', st')) => (.ok (.normal (.cons v l')), (outer, st'))
    | (.error w, (_, st')) => (.error (.source w), (outer, st'))
  intrinsic := declarationFrom p (.ok (PrimTy.dflt p)) ri
  source_eq := declVar_run G F n nps ph ops path calls τ l outer st
  intrinsic_eq := by
    rw [declCaptured_run, hpre]; cases ri <;> rfl
local notation "pair" => declVar (R := R) (M := M) (k := k) G F n nps ph ops path calls l outer st τ pre p σ hpre
abbrev DeclVarAgree : Prop := (pair).Agree
theorem declVar_fail {w after e} (hs : (pair).source = (.error w, after))
    (hi : (pair).intrinsic = .error e) : src = (.error w, after) ∧ tgt = .error e :=
  (pair).paired_fail hs hi
theorem declVar_ok {v after o} (hs : (pair).source = (.ok v, after))
    (hi : (pair).intrinsic = .ok o) : src = (.ok v, after) ∧ tgt = .ok o :=
  (pair).paired_ok hs hi
theorem declVar_compose_total (Rel : (pair).Relation)
    (hcases : Cases (pair).source (pair).intrinsic Rel) : Rel src tgt :=
  (pair).compose_total Rel hcases
theorem declVar_compose (Rel : (pair).Relation) (ha : (pair).Agree)
    (hff : ∀ w after e, (pair).source = (.error w, after) → (pair).intrinsic = .error e →
      Rel (.error w, after) (.error e))
    (hoo : ∀ v after o, (pair).source = (.ok v, after) → (pair).intrinsic = .ok o →
      Rel (.ok v, after) (.ok o)) : Rel src tgt :=
  (pair).compose Rel ha hff hoo
end Declaration

section Initializer
variable {σs τ : STy} (e : RExpr E Γs σs) (fit : σs.implicit E.isBase E.mapFree τ = true)
  {r l1 st1} (hexpr : (ops.expression F (path ++ [0]) calls e).run (l, st) = (r, (l1, st1)))
  {rc} (hconv : ∀ rv, r = .ok rv →
    (convRV F n τ rv >>= getV : EM E Γs _).run (l1, st1) = rc)
  (pre : TStep C Γ Γ₁) (p : PrimTy) (init : Val C Γ₁ p) (σ : State C Γ)
  {ri : TRes (Solidity.Out C σ.H Γ₁)} (hpre : pre σ = ri) (rinit : TRes p.Denote)
  (hinit : ∀ o, ri = .ok o → init.evalT o.st = rinit)
local notation "src" => ExceptT.run (StatementStep.old (R := R) (M := M) (k := k) G F n nps ph ops path calls (RStmt.declInit e fit) l) (outer, st)
local notation "tgt" => declCaptured pre p (some init) σ

/-- `T x = e;`: named expression result, then the actual conversion and declaration.
No decoder, rational execution, or relation assumption is imposed on the initializer. -/
def declInit : ExactPair src tgt where
  source := initializerFrom outer r st1 rc
  intrinsic := declarationFrom p rinit ri
  source_eq := by
    rw [declInit_run G F n nps ph ops path calls e fit l outer st hexpr]
    cases hr : r with
    | error w => rfl
    | ok rv => simp only [initFrom, initializerFrom, hconv rv hr]; rfl
  intrinsic_eq := by
    rw [declCaptured_run, hpre]
    cases hr : ri with
    | error e => rfl
    | ok o => simp only [hinit o hr]; rfl
local notation "pair" => declInit (R := R) (M := M) (k := k) G F n nps ph ops path calls l outer st e fit hexpr hconv pre p init σ hpre rinit hinit
abbrev DeclInitAgree : Prop := (pair).Agree
theorem declInit_fail {w after e} (hs : (pair).source = (.error w, after))
    (hi : (pair).intrinsic = .error e) : src = (.error w, after) ∧ tgt = .error e :=
  (pair).paired_fail hs hi
theorem declInit_ok {v after o} (hs : (pair).source = (.ok v, after))
    (hi : (pair).intrinsic = .ok o) : src = (.ok v, after) ∧ tgt = .ok o :=
  (pair).paired_ok hs hi
theorem declInit_compose_total (Rel : (pair).Relation)
    (hcases : Cases (pair).source (pair).intrinsic Rel) : Rel src tgt :=
  (pair).compose_total Rel hcases
theorem declInit_compose (Rel : (pair).Relation) (ha : (pair).Agree)
    (hff : ∀ w after e, (pair).source = (.error w, after) → (pair).intrinsic = .error e →
      Rel (.error w, after) (.error e))
    (hoo : ∀ v after o, (pair).source = (.ok v, after) → (pair).intrinsic = .ok o →
      Rel (.ok v, after) (.ok o)) : Rel src tgt :=
  (pair).compose Rel ha hff hoo
end Initializer

section Expression
variable {τ : STy} (e : RExpr E Γs τ) {r l1 st1}
  (hexpr : (ops.expression F (path ++ [0]) calls e).run (l, st) = (r, (l1, st1)))
  (hc : Ext Γ Γ₁) (pre : TStep C Γ Γ₁) (write : TStep C Γ₁ Γ₁) (σ : State C Γ)
  {ri : TRes (Solidity.Out C σ.H Γ₁)} (hpre : pre σ = ri)
local notation "src" => ExceptT.run (StatementStep.old (R := R) (M := M) (k := k) G F n nps ph ops path calls (RStmt.expr e) l) (outer, st)
local notation "tgt" => captured hc pre write σ

/-- Expression statements, including plain/compound local/storage assignments:
`assign_run`/`compound_run` supply the named child result; every write halt is kept. -/
def expr : ExactPair src tgt where
  source := (r.map (fun _ => Source.Out.normal l1), (outer, st1))
  intrinsic := captureFrom hc write ri
  source_eq := expr_run G F n nps ph ops path calls e l outer st hexpr
  intrinsic_eq := by
    rw [captured_run, hpre]
    cases ri with
    | error e => rfl
    | ok o => dsimp only [captureFrom]; cases write o.st <;> rfl
local notation "pair" => expr (R := R) (M := M) (k := k) G F n nps ph ops path calls l outer st e hexpr hc pre write σ hpre
abbrev ExprAgree : Prop := (pair).Agree
theorem expr_fail {w after e} (hs : (pair).source = (.error w, after))
    (hi : (pair).intrinsic = .error e) : src = (.error w, after) ∧ tgt = .error e :=
  (pair).paired_fail hs hi
theorem expr_ok {v after o} (hs : (pair).source = (.ok v, after))
    (hi : (pair).intrinsic = .ok o) : src = (.ok v, after) ∧ tgt = .ok o :=
  (pair).paired_ok hs hi
theorem expr_compose_total (Rel : (pair).Relation)
    (hcases : Cases (pair).source (pair).intrinsic Rel) : Rel src tgt :=
  (pair).compose_total Rel hcases
theorem expr_compose (Rel : (pair).Relation) (ha : (pair).Agree)
    (hff : ∀ w after e, (pair).source = (.error w, after) → (pair).intrinsic = .error e →
      Rel (.error w, after) (.error e))
    (hoo : ∀ v after o, (pair).source = (.ok v, after) → (pair).intrinsic = .ok o →
      Rel (.ok v, after) (.ok o)) : Rel src tgt :=
  (pair).compose Rel ha hff hoo
end Expression

section Tuple
variable {σs : List STy} (slots : List (Option STy)) (e : RExpr E Γs (.tuple σs))
  (fit : slotsFit E.isBase E.mapFree slots σs = true) {r l1 st1}
  (hexpr : (ops.expression F (path ++ [0]) calls e).run (l, st) = (r, (l1, st1)))
  (first : TStep C Γ Γ₁) (tail : TStep C Γ₁ Γ₂) (σ : State C Γ)
  {ri : TRes (Solidity.Out C σ.H Γ₁)} (hpre : first σ = ri)
local notation "src" => ExceptT.run (StatementStep.old (R := R) (M := M) (k := k) G F n nps ph ops path calls (RStmt.declTuple slots e fit) l) (outer, st)
local notation "tgt" => TRun.seq first tail σ

/-- Tuple declarations: named tuple result, real splitting/conversion/binding,
paired with the actual intrinsic declaration/write sequence. -/
def declTuple : ExactPair src tgt where
  source := tupleFrom F n slots outer r l1 st1
  intrinsic := sequenceFrom tail ri
  source_eq := declTuple_run G F n nps ph ops path calls slots e fit l outer st hexpr
  intrinsic_eq := by
    cases hr : ri with
    | error e => exact seq_error tail (hpre.trans hr)
    | ok o => exact seq_ok tail (hpre.trans hr)
local notation "pair" => declTuple (R := R) (M := M) (k := k) G F n nps ph ops path calls l outer st slots e fit hexpr first tail σ hpre
abbrev TupleAgree : Prop := (pair).Agree
theorem declTuple_fail {w after e} (hs : (pair).source = (.error w, after))
    (hi : (pair).intrinsic = .error e) : src = (.error w, after) ∧ tgt = .error e :=
  (pair).paired_fail hs hi
theorem declTuple_ok {v after o} (hs : (pair).source = (.ok v, after))
    (hi : (pair).intrinsic = .ok o) : src = (.ok v, after) ∧ tgt = .ok o :=
  (pair).paired_ok hs hi
theorem declTuple_compose_total (Rel : (pair).Relation)
    (hcases : Cases (pair).source (pair).intrinsic Rel) : Rel src tgt :=
  (pair).compose_total Rel hcases
theorem declTuple_compose (Rel : (pair).Relation) (ha : (pair).Agree)
    (hff : ∀ w after e, (pair).source = (.error w, after) → (pair).intrinsic = .error e →
      Rel (.error w, after) (.error e))
    (hoo : ∀ v after o, (pair).source = (.ok v, after) → (pair).intrinsic = .ok o →
      Rel (.ok v, after) (.ok o)) : Rel src tgt :=
  (pair).compose Rel ha hff hoo
end Tuple
section StorageDeclaration
variable {σs τ : STy} (e : RExpr E Γs σs) (fit : σs.implicit E.isBase E.mapFree τ = true)
  {r l1 st1} (hexpr : (ops.expression F (path ++ [0]) calls e).run (l, st) = (r, (l1, st1)))
  {rc} (hconv : ∀ rv, r = .ok rv →
    (convRV F n τ rv >>= getV : EM E Γs _).run (l1, st1) = rc)
  (pre : TStep C Γ Γ₁) (ρ : RefTy) (rhs : ARhs C Γ₁ ρ) (σ : State C Γ)
  {ri : TRes (Solidity.Out C σ.H Γ₁)} (hpre : pre σ = ri)
  (rr : TRes (Storage C × SRef C (.ref ρ))) (hrhs : ∀ o, ri = .ok o → rhs.evalT o.st = rr)
local notation "src" => ExceptT.run (StatementStep.old (R := R) (M := M) (k := k) G F n nps ph ops path calls (RStmt.declInit e fit) l) (outer, st)
local notation "tgt" => TRun.seq pre (TRun.declStorage ρ (some rhs)) σ
/-- An initialized storage declaration, with arbitrary alias RHS and exact capture growth. -/
def storageInit : ExactPair src tgt where
  source := initializerFrom outer r st1 rc
  intrinsic := storageFrom ρ rr ri
  source_eq := by
    rw [declInit_run G F n nps ph ops path calls e fit l outer st hexpr]
    cases hr : r with
    | error w => rfl
    | ok rv => simp only [initFrom, initializerFrom, hconv rv hr]; rfl
  intrinsic_eq := by
    unfold TRun.seq
    rw [hpre]
    cases hr : ri with
    | error e => rfl
    | ok o =>
      dsimp only
      rw [declStorage_some_eq, hrhs o hr]
      cases rr <;> rfl
local notation "pair" => storageInit (R := R) (M := M) (k := k) G F n nps ph ops path calls l outer st e fit hexpr hconv pre ρ rhs σ hpre rr hrhs
abbrev StorageAgree : Prop := (pair).Agree

theorem storageInit_fail {w after e} (hs : (pair).source = (.error w, after))
    (hi : (pair).intrinsic = .error e) : src = (.error w, after) ∧ tgt = .error e :=
  (pair).paired_fail hs hi

theorem storageInit_ok {v after o} (hs : (pair).source = (.ok v, after))
    (hi : (pair).intrinsic = .ok o) : src = (.ok v, after) ∧ tgt = .ok o :=
  (pair).paired_ok hs hi

theorem storageInit_compose_total (Rel : (pair).Relation)
    (hcases : Cases (pair).source (pair).intrinsic Rel) : Rel src tgt :=
  (pair).compose_total Rel hcases

theorem storageInit_compose (Rel : (pair).Relation) (ha : (pair).Agree)
    (hff : ∀ w after e, (pair).source = (.error w, after) → (pair).intrinsic = .error e →
      Rel (.error w, after) (.error e))
    (hoo : ∀ v after o, (pair).source = (.ok v, after) → (pair).intrinsic = .ok o →
      Rel (.ok v, after) (.ok o)) : Rel src tgt :=
  (pair).compose Rel ha hff hoo
end StorageDeclaration
section StorageDefault
variable (τ : STy) (pre : TStep C Γ Γ₁) (ρ : RefTy) (σ : State C Γ)
  {ri : TRes (Solidity.Out C σ.H Γ₁)} (hpre : pre σ = ri)
local notation "src" => ExceptT.run (StatementStep.old (R := R) (M := M) (k := k) G F n nps ph ops path calls (RStmt.declVar τ) l) (outer, st)
local notation "tgt" => TRun.seq pre (TRun.declStorage ρ none) σ

/-- A declaration without an initializer beside an unbound storage alias.
Source zero initialization is evaluated exactly, including its own failure;
no default-value correspondence or Source success is assumed. -/
def storageVar : ExactPair src tgt where
  source := match (zeroVal (E := E) (Γ := Γs) n τ).run (l, st) with
    | (.ok v, (l', st')) => (.ok (.normal (.cons v l')), (outer, st'))
    | (.error w, (_, st')) => (.error (.source w), (outer, st'))
  intrinsic := ri.map fun o =>
    ⟨o.st.push (t := .alias ρ) none, o.ext.trans (List.prefix_refl _)⟩
  source_eq := declVar_run G F n nps ph ops path calls τ l outer st
  intrinsic_eq := by
    unfold TRun.seq
    rw [hpre]
    cases ri <;> rfl
local notation "pair" => storageVar (R := R) (M := M) (k := k) G F n nps ph ops path calls l outer st τ pre ρ σ hpre

/-- Local outcome agreement, without identifying a Source default and an alias. -/
abbrev StorageVarAgree : Prop := (pair).Agree

/-- Separate declaration failures, with the Source halt's exact post-state. -/
theorem storageVar_fail {w after e} (hs : (pair).source = (.error w, after))
    (hi : (pair).intrinsic = .error e) : src = (.error w, after) ∧ tgt = .error e :=
  (pair).paired_fail hs hi

/-- Exact successes, retaining the actual Source locals and intrinsic alias. -/
theorem storageVar_ok {v after o} (hs : (pair).source = (.ok v, after))
    (hi : (pair).intrinsic = .ok o) : src = (.ok v, after) ∧ tgt = .ok o :=
  (pair).paired_ok hs hi

/-- Both mixed pairings remain obligations, including Source failure/alias success. -/
theorem storageVar_compose_total (Rel : (pair).Relation)
    (hcases : Cases (pair).source (pair).intrinsic Rel) : Rel src tgt :=
  (pair).compose_total Rel hcases

/-- Agreement removes mixed outcomes only when the caller proves it locally. -/
theorem storageVar_compose (Rel : (pair).Relation)
    (ha : StorageVarAgree (R := R) (M := M) (k := k) G F n nps ph ops path calls
      l outer st τ pre ρ σ hpre)
    (hff : ∀ w after e, (pair).source = (.error w, after) → (pair).intrinsic = .error e →
      Rel (.error w, after) (.error e))
    (hoo : ∀ v after o, (pair).source = (.ok v, after) → (pair).intrinsic = .ok o →
      Rel (.ok v, after) (.ok o)) : Rel src tgt :=
  (pair).compose Rel ha hff hoo
end StorageDefault
end Forms

section Delete
open Solidity.Source Solidity.Source.AssumptionV2
variable {E : Env} {Γs : RCtx} (G : Glob E) (F : Fr) (n : Nat) (known : Bool)
  (calls : ExpressionCalls E) (path : List Nat) {τ : STy} (lv : RLVal E Γs τ)
  (s0 : AssumptionV2.State E Γs) {rl s1}
  (hloc : (calls.location (path ++ [0]) lv).run s0 = (rl, s1))
  {T : Ty} (loc : Loc C Γ T) (σ : State C Γ) {rli}
  (hresolve : loc.resolveT σ = rli)
local notation "src" => ExceptT.run (ExpressionStep.run G F n known calls path (RExpr.delete lv)) s0
local notation "tgt" => TRun.delete loc σ

/-- `delete l` at the actual expression evaluator. `expr` lifts this result to
its statement; no faithfulness of the recursive expression callback is assumed. -/
def delete : ExactPair src tgt where
  source := deleteFrom F n s1 rl
  intrinsic := do
    let ref ← rli
    let storage ← TRes.ofOpt (σ.storage.delete ref)
    pure ⟨σ.withStorage storage, List.prefix_refl _⟩
  source_eq := delete_run G F n known calls path lv s0 hloc
  intrinsic_eq := by rw [delete_eq, hresolve]
local notation "pair" => delete G F n known calls path lv s0 hloc loc σ hresolve

/-- Local agreement for deletion's normalized outcomes. -/
abbrev DeleteAgree : Prop := (pair).Agree

/-- Failed deletion retains each actual halt and the Source location/reset post-state. -/
theorem delete_fail {w after e} (hs : (pair).source = (.error w, after))
    (hi : (pair).intrinsic = .error e) : src = (.error w, after) ∧ tgt = .error e :=
  (pair).paired_fail hs hi

/-- Successful deletion is exact on both actual evaluators. -/
theorem delete_ok {v after o} (hs : (pair).source = (.ok v, after))
    (hi : (pair).intrinsic = .ok o) : src = (.ok v, after) ∧ tgt = .ok o :=
  (pair).paired_ok hs hi

/-- Deletion composition includes both mixed outcome pairings. -/
theorem delete_compose_total (Rel : (pair).Relation)
    (hcases : Cases (pair).source (pair).intrinsic Rel) : Rel src tgt :=
  (pair).compose_total Rel hcases

/-- Local deletion agreement removes only the mixed obligations. -/
theorem delete_compose (Rel : (pair).Relation) (ha : (pair).Agree)
    (hff : ∀ w after e, (pair).source = (.error w, after) → (pair).intrinsic = .error e →
      Rel (.error w, after) (.error e))
    (hoo : ∀ v after o, (pair).source = (.ok v, after) → (pair).intrinsic = .ok o →
      Rel (.ok v, after) (.ok o)) : Rel src tgt :=
  (pair).compose Rel ha hff hoo
end Delete
end Solidity.Correctness.Lowering.Total.Pipeline.Simulation.StraightCompose
