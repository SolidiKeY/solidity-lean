import Solidity.Correctness.Elab.KnotStable.CallDecreases

/-! **The Call arm's decreases, asked only where the arm may dispatch.**

`elabCallRetCore` invokes the memory, function-value and scalar dispatches only
for a call that is no constructor and whose callee is `callValueName` or no
function in scope. `ReachedDecreases` leaves this out, so it also constrains
calls that enter a body (`bounds_conflict`, in the examples of `ElabTotal`).
`ReachedDecreasesV2` is the same condition under that guard, hence weaker, and
is still enough for the cut agreement and for stability.

The guard is necessary for a dispatch, not sufficient. It leaves out the rest of
what the arm tests (`targets = false`, a function type for a callee not in scope,
an argument for `callValueName`), and it is one for all clauses: it does not
separate the function-value branch from the one of a callee not in scope. -/
namespace Solidity.ElabKnotLaws.CallArm
open Semantics ElabV2 ElabAgree
variable (C : Contract) [FreshNames]

/-- `rc` with the three dispatch callbacks of `rc'`. -/
def withDispatches {C : Contract} (rc rc' : ElabRec C) : ElabRec C :=
  { rc with
    fnDispatch := rc'.fnDispatch
    fnMemoryDispatch := rc'.fnMemoryDispatch
    callValue := rc'.callValue }

/-- The callee and flag for which `elabCallRetCore` may dispatch: without it no
dispatch runs (`elabCallRetCore_no_dispatch`), with it the arm may still refuse. -/
def Dispatches (sc : ElabScope) (f : String) (ctor : Bool) : Prop :=
  ctor = false ∧ (f = callValueName ∨ sc.funs.all (·.1 != f) = true)

instance (sc : ElabScope) (f : String) (ctor : Bool) : Decidable (Dispatches sc f ctor) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Outside `Dispatches`, the result of the arm does not depend on the three
dispatch callbacks of the record. -/
theorem elabCallRetCore_no_dispatch (rc rc' : ElabRec C) (sc : ElabScope) (f : String)
    (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (targets ctor resNew selfFrame : Bool) (hn : ¬ Dispatches sc f ctor) :
    Agree sc (elabCallRetCore C rc f args res w targets ctor resNew selfFrame)
      (elabCallRetCore C (withDispatches rc rc')
        f args res w targets ctor resNew selfFrame) := by
  have h₁ : (!ctor && f == callValueName) = false := by
    cases ctor <;> simp_all [Dispatches]
  have h₂ : (!ctor && sc.funs.all (·.1 != f)) = false := by
    cases ctor <;> simp_all [Dispatches]
  intro st memo
  unfold elabCallRetCore
  apply CallDispatchConditional.read_at
  rw [h₁, h₂]
  rfl

/-- `elabCallRetCore_agree` without its dispatch premises, for a call that does
not dispatch. The two body premises are those of that theorem. -/
theorem elabCallRetCore_agree_no_dispatch (rc rc' : ElabRec C) (sc : ElabScope) (f : String)
    (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (targets ctor resNew selfFrame : Bool) (hn : ¬ Dispatches sc f ctor)
    (hin : ∀ sc' body, sc'.top = false → sc'.recs = sc.recs →
      (ctor = true ∨ ∃ i, sc.funs.findIdx? (·.1 == f) = some i ∧ sc'.funs = sc.funs.take i) →
      Agree sc' (rc.elabStmtsP body) (rc'.elabStmtsP body))
    (hfr : isRecursiveC C f = true → sc.recs.find? (·.name == f) = none →
      ∀ (rf : RecFrame) (sc' : ElabScope) body, rf.name = f → sc'.top = false →
        sc'.recs = rf :: sc.recs → Agree sc' (rc.elabStmtsP body) (rc'.elabStmtsP body)) :
    Agree sc (elabCallRetCore C rc f args res w targets ctor resNew selfFrame)
      (elabCallRetCore C rc' f args res w targets ctor resNew selfFrame) := fun st memo =>
  (elabCallRetCore_no_dispatch C rc rc' sc f args res w targets ctor resNew selfFrame hn
    st memo).trans
    (elabCallRetCore_agree C (withDispatches rc rc') rc' sc f args res w targets ctor resNew selfFrame
      (fun _ _ _ _ => agree_refl _ _) (fun _ _ _ => agree_refl _ _) (fun _ => agree_refl _ _)
      hin hfr st memo)

variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- `ReachedDecreases`, asked only of a parent call that satisfies `Dispatches`. -/
def ReachedDecreasesV2 (p : Call → ElabScope → α) (k : Knot Call (Call.Res C))
    (sc : ElabScope) (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (w : Nat) (targets ctor resNew selfFrame : Bool) : Prop :=
  Dispatches sc f ctor → ReachedDecreases C p k sc f args res w targets ctor resNew selfFrame

variable {C} in
omit [DecidableRel (WellFoundedRelation.rel (α := α))] in
/-- The unguarded condition implies the guarded one. -/
theorem ReachedDecreases.toV2 {p : Call → ElabScope → α} {k : Knot Call (Call.Res C)}
    {sc : ElabScope} {f : String} {args : List RawExpr} {res : Option (Var × PrimTy)}
    {w : Nat} {targets ctor resNew selfFrame : Bool}
    (d : ReachedDecreases C p k sc f args res w targets ctor resNew selfFrame) :
    ReachedDecreasesV2 C p k sc f args res w targets ctor resNew selfFrame := fun _ => d

/-- Cut agreement of the Call arm of `knotF` from the guarded condition, at any
knot. A call that does not dispatch needs no decrease at all: its body entry
lowers the scope component (`callBody_cut_agree`). -/
theorem call_cut_agreeV2 (p : Call → ElabScope → α) (k : Knot Call (Call.Res C))
    (sc : ElabScope) (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (w : Nat) (targets ctor resNew selfFrame : Bool)
    (d : ReachedDecreasesV2 C p k sc f args res w targets ctor resNew selfFrame) :
    Agree sc (knotF C k (.callRet f args res w targets ctor resNew selfFrame))
      (knotF C (cut (ElabV3.weightedRank C p)
        (ElabV3.weightedRank C p (.callRet f args res w targets ctor resNew selfFrame) sc) k)
        (.callRet f args res w targets ctor resNew selfFrame)) := by
  by_cases hd : Dispatches sc f ctor
  · exact call_cut_agree C p k sc f args res w targets ctor resNew selfFrame (d hd)
  · apply elabCallRetWith_agree
    apply elabCallRetCore_agree_no_dispatch C _ _ sc f args res w targets ctor resNew selfFrame hd
    · intro sc' body ht hr hs
      exact callBody_cut_agree C p k sc sc' body f args res w targets ctor resNew selfFrame
        ht (.inl ⟨hr, hs⟩)
    · intro hrec hnone rf sc' body hn ht hr
      exact callBody_cut_agree C p k sc sc' body f args res w targets ctor resNew selfFrame
        ht (.inr ⟨hrec, hnone, rf, hn, hr⟩)

/-- The guarded condition from the reserve of the parents that satisfy `Dispatches`. -/
theorem reachedDecreasesV2 {p : Call → ElabScope → Nat} {k : Knot Call (Call.Res C)}
    {sc : ElabScope} {f : String} {args : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat}
    {targets ctor resNew selfFrame : Bool}
    (b : Dispatches sc f ctor → CallBounds C p sc f args res w resNew
      (p (.callRet f args res w targets ctor resNew selfFrame) sc)) :
    ReachedDecreasesV2 C p k sc f args res w targets ctor resNew selfFrame :=
  fun hd => reachedDecreases C (b hd)

/-- info: 'Solidity.ElabKnotLaws.CallArm.call_cut_agreeV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_cut_agreeV2

/-- info: 'Solidity.ElabKnotLaws.CallArm.reachedDecreasesV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reachedDecreasesV2

end Solidity.ElabKnotLaws.CallArm
