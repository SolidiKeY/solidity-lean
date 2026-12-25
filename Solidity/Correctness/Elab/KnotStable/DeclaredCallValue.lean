import Solidity.Correctness.Elab.KnotStable.RankCompose

/-!
# The Call arm at a declared `#callValue`

**This module does not prove `Solidity.Goals.elabKernelTotal`.** It reduces one
hypothesis of `elabKernelTotal_of_open_guarded`, `DeclaredCallValue C p`, to the
inequalities `CallValueBounds` on `p`, which stay open for the potential of the goal.

At `callValueName` without `ctor`, `elabCallRetCore` is `callValueEntry`: it takes the
callee `h` off the argument list and calls only `rc.callValue h rest` or
`rc.fnMemoryDispatch h ty rest`. It never reaches `rc.fnDispatch` or a body, whatever
the scope declares. So the parent `#callValue(h, rest…)` owes no decrease for a
dispatch on its own arguments, which `ReachedDecreases` asks in addition and which
opposes the statement arm (`reached_conflict`, in the examples of `ElabTotal`).

`p` may take values in any type with a well-founded relation, transitive or not.
`DeclaredCallValue/Witness.lean` meets the inequalities together with the decrease
from the calling statement.
-/
namespace Solidity.ElabKnotLaws.CallArm
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional
variable (C : Contract) [FreshNames]

/-- What `elabCallRetCore` does at `callValueName` without `ctor`. -/
def callValueEntry (rc : ElabRec C) (args : List RawExpr) (res : Option (Var × PrimTy))
    (w : Nat) (targets resNew : Bool) :
    ElabM (SProg C × Option (NCtx × RefTy × Var × Bool) × List (Var × LocalTy)) := do
  let h :: rest := args | throw "internal: a call through a value with no callee"
  if targets then throw s!"{h.toStr}(…): a call through a function value in a tuple assignment"
  if res.isNone && ((fnTyOfExpr C (← ctx) h).bind fnParts?).any (fun (_, rs, ext) =>
      !ext && (match rs with | [r] => fnMemRet C r | _ => false)) then
    let some ty := fnTyOfExpr C (← ctx) h | throw "missing memory function type"
    return ((← rc.fnMemoryDispatch h ty rest).1, none, [])
  return (← rc.callValue h rest res w resNew, none, [])

variable (rc rc' : ElabRec C) (sc : ElabScope) (args : List RawExpr)
  (res : Option (Var × PrimTy)) (w : Nat) (targets resNew selfFrame : Bool)

/-- The arm at `callValueName` is `callValueEntry`, in every scope. -/
theorem elabCallRetCore_callValue :
    Agree sc (elabCallRetCore C rc callValueName args res w targets false resNew selfFrame)
      (callValueEntry C rc args res w targets resNew) := by
  intro st memo
  unfold elabCallRetCore callValueEntry
  cases args <;> rfl

/-- **The arm at `callValueName` does not depend on `rc.fnDispatch`.** -/
theorem elabCallRetCore_callValue_no_fnDispatch :
    Agree sc (elabCallRetCore C rc callValueName args res w targets false resNew selfFrame)
      (elabCallRetCore C { rc with fnDispatch := rc'.fnDispatch }
        callValueName args res w targets false resNew selfFrame) := fun st memo =>
  (elabCallRetCore_callValue C rc sc args res w targets resNew selfFrame st memo).trans
    (elabCallRetCore_callValue C { rc with fnDispatch := rc'.fnDispatch }
      sc args res w targets resNew selfFrame st memo).symm

/-- Two records agree at `callValueName` once they agree on the two callbacks that
are reached there: both only without `targets`, the memory dispatch only without a
result, and each on the arguments after the callee. -/
theorem elabCallRetCore_callValue_agree
    (memory : ∀ h rest, args = h :: rest → targets = false → res = none → ∀ ty,
      Agree sc (rc.fnMemoryDispatch h ty rest) (rc'.fnMemoryDispatch h ty rest))
    (value : ∀ h rest, args = h :: rest → targets = false →
      Agree sc (rc.callValue h rest res w resNew) (rc'.callValue h rest res w resNew)) :
    Agree sc (elabCallRetCore C rc callValueName args res w targets false resNew selfFrame)
      (elabCallRetCore C rc' callValueName args res w targets false resNew selfFrame) := by
  suffices h : Agree sc (callValueEntry C rc args res w targets resNew)
      (callValueEntry C rc' args res w targets resNew) from fun st memo =>
    (elabCallRetCore_callValue C rc sc args res w targets resNew selfFrame st memo).trans
      ((h st memo).trans
        (elabCallRetCore_callValue C rc' sc args res w targets resNew selfFrame st memo).symm)
  unfold callValueEntry
  cases args with
  | nil => exact agree_refl _ _
  | cons h rest =>
    cases targets with
    | true => exact agree_refl _ _
    | false =>
      simp only [Bool.false_eq_true, if_false, pure_bind]
      refine agree_bind (agree_refl _ _) fun Γ _ => agree_ite (fun hc => ?_) fun _ => ?_
      · have none : res = none := by cases res <;> simp_all
        refine agree_bind (agree_refl _ _) fun Γ' _ => ?_
        split
        · exact agree_bind (memory h rest rfl rfl none _) fun _ _ => agree_refl _ _
        · exact agree_refl _ _
      · exact agree_bind (value h rest rfl rfl) fun _ _ => agree_refl _ _

/-! ## The inequalities -/

variable {α : Type} [WellFoundedRelation α]
local infix:50 " ≺ " => WellFoundedRelation.rel

/-- **What the parent `#callValue(h, rest…)` at `sc` asks of the potential `p`**, with
`bound` the parent's own potential: the statements and the call that `callValue` and
the memory dispatch may generate lie below it. Every generated call has the
arguments `rest`, or as many names. These are the clauses of `CallBounds` that are
reached here, at the shorter argument list; `candidate`, `address`, `selector`,
`receiver` and `selectorChain` belong to `fnDispatch` and are gone.

As in `CallBounds` the inequalities are asked at the parent's scope only, also where
the scope component of the rank falls by itself. -/
structure CallValueBounds (p : Call → ElabScope → α) (sc : ElabScope) (h : RawExpr)
    (rest : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat) (resNew : Bool)
    (bound : α) : Prop where
  /-- A parenthesised function name: the same call without its first argument. -/
  named : ∀ g, h = .name g → p (.callRet g rest res w false false resNew false) sc ≺ bound
  /-- The capture of the callee in a local of its function type. -/
  callee : ∀ ty y, p (.stmt (.decl (.named ty) y (some h))) sc ≺ bound
  /-- The call through that local, on the remaining arguments. -/
  captured : ∀ k, p (.stmt (candidateCall res rest (seName k))) sc ≺ bound
  /-- `r.g(…)`: the external call, on `r` or on the contract's own address. -/
  member : ∀ r r' g s, h = .field r g → (r' = r ∨ r' = .env .selfAddress) →
    GeneratedExtCall r' g rest s → p (.stmt s) sc ≺ bound
  /-- Memory dispatch: a captured operand. -/
  capture : res = none → ∀ s, Capture (Operand (h :: rest)) s → p (.stmt s) sc ≺ bound
  /-- Memory dispatch: the destination. -/
  destination : res = none → ∀ T y, p (.stmt (.declMemory T y none)) sc ≺ bound
  /-- Memory dispatch: the chain of tests, each calling a function in scope on as
  many names as `rest` has members. -/
  memoryChain : res = none → ∀ tag dst as cands fail, Operand (h :: rest) tag →
    DispatchNames as → as.length = rest.length →
    cands.length ≤ C.funs.length → (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) →
    (fail = .revert ∨ fail = panicRevert) →
    p (.stmt (memoryChain tag dst as fail cands)) sc ≺ bound

/-! ## The cut agreement -/

omit [FreshNames] in
/-- `weighted_lt` in any order, below a parent without `ctor`: a smaller potential at
the parent's scope is a smaller weighted rank there and with `top` cleared. -/
theorem weighted_rel {p : Call → ElabScope → α} {i : Call} {sc sc' : ElabScope}
    (hsc : sc' = sc ∨ sc' = { sc with top := false })
    (hi : ∀ sc, ElabV3.weightedRank C p i sc = (sc.callRank C, p i sc))
    {f args res w t rn sf} (h : p i sc ≺ p (.callRet f args res w t false rn sf) sc) :
    ElabV3.weightedRank C p i sc' ≺
      ElabV3.weightedRank C p (.callRet f args res w t false rn sf) sc := by
  rw [hi]
  rcases sc with ⟨funs, top⟩
  rcases hsc with rfl | rfl <;> cases top <;> first
    | exact Prod.Lex.right _ h
    | exact Prod.Lex.left _ _ (Prod.Lex.left _ _ Nat.zero_lt_one)

variable [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- **Cut agreement of the Call arm at `#callValue(…)`** from the inequalities of this
parent, at any knot, in any scope. Without arguments, and with `targets`, the arm
refuses and nothing is asked. -/
theorem callValue_cut_agree (p : Call → ElabScope → α) (k : Knot Call (Call.Res C))
    (b : ∀ h rest, args = h :: rest → targets = false → CallValueBounds C p sc h rest res w resNew
      (p (.callRet callValueName args res w targets false resNew selfFrame) sc)) :
    Agree sc (knotF C k (.callRet callValueName args res w targets false resNew selfFrame))
      (knotF C (cut (ElabV3.weightedRank C p)
        (ElabV3.weightedRank C p
          (.callRet callValueName args res w targets false resNew selfFrame) sc) k)
        (.callRet callValueName args res w targets false resNew selfFrame)) := by
  apply elabCallRetWith_agree
  apply elabCallRetCore_callValue_agree
  · intro h rest he ht hr ty st memo
    have b := b h rest he ht
    refine memory_cut C _ _ k sc h ty rest st memo fun d st₁ m₁ ho => ?_
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := memoryPrefix_out C ⟨st, memo, st₁, m₁, ho⟩
      (Operand (h :: rest)) (.inl (by simp)) (fun a ha => .inl (by simp [ha]))
      fun z => .inr ⟨z, rfl⟩
    refine ⟨statementsDecrease_of_mem (fun s hs => weighted_rel C (.inl rfl) (fun _ => rfl) ?_)
      _ _, fun _ _ _ _ => ⟨weighted_rel C (.inl rfl) (fun _ => rfl) ?_, fun _ _ _ _ => trivial⟩⟩
    · rcases List.mem_append.mp hs with hs | hs
      · exact b.capture hr s (h₁ s hs)
      · cases List.mem_singleton.mp hs; exact b.destination hr _ _
    · refine b.memoryChain hr d.tag d.dst d.actuals d.cands _ h₂ h₃ h₄ h₅.1 h₅.2 ?_
      split <;> first | exact .inr rfl | exact .inl rfl
  · intro h rest he ht st memo
    have b := b h rest he ht
    refine value_cut C _ _ k sc h rest res w resNew st memo fun out st₁ m₁ ho => ?_
    have shape := callValueSelect_out C ⟨st, memo, st₁, m₁, ho⟩
    cases out with
    | inl g => exact weighted_rel C (.inl rfl) (fun _ => rfl) (b.named g shape)
    | inr out =>
      refine statementsDecrease_of_mem (fun s hs => weighted_rel C (.inr rfl) (fun _ => rfl) ?_)
        _ _
      rcases shape with ⟨ty, j, hss⟩ | ⟨r, r', g, t, hf, hr, hg, hss⟩ <;> rw [hss] at hs
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact b.callee ty _
        · exact b.captured j
      · cases List.mem_singleton.mp hs; exact b.member r r' g _ hf hr hg

/-- **`DeclaredCallValue` from the inequalities** of the parents `#callValue(h, rest…)`
without `targets`, in the scopes that declare the name. The hypothesis stays open
for the potential of the goal. -/
theorem declaredCallValue_of_bounds {p : Call → ElabScope → α}
    (b : ∀ h rest res w rn sf sc, sc.funs.all (·.1 != callValueName) = false →
      CallValueBounds C p sc h rest res w rn
        (p (.callRet callValueName (h :: rest) res w false false rn sf) sc)) :
    RankCompose.DeclaredCallValue C p :=
  fun args res w t rn sf sc declared =>
    callValue_cut_agree C sc args res w t rn sf p _ fun h rest he ht => by
      subst he ht; exact b h rest res w rn sf sc declared

end Solidity.ElabKnotLaws.CallArm
