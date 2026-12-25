import Solidity.Correctness.Elab.KnotStable.CallDecreases.Bounds

/-! The reserve of one parent call, for a potential in any well-founded order.

`CallBoundsV2` has the clauses of `CallBounds` with every inequality stated by
`WellFoundedRelation.rel`. It is weaker in two places, where no dispatch needs more:

* the function-value branch and the scalar dispatches run with `top` cleared.
  From a scope at the top the scope component falls, so their own clauses ask
  for a smaller potential only at `sc.top = false`;
* the failure branch of a memory dispatch is the one that the scope selects.

A potential in `Nat` that meets `CallBounds` meets it (`CallBounds.toV2`). -/
namespace Solidity.ElabKnotLaws.CallArm
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional

variable {α : Type} [WellFoundedRelation α]

/-- The failure branch of a memory dispatch at `sc` (`MemoryDispatchInput.dispatch`). -/
def memoryFail (sc : ElabScope) : RawStmt :=
  if sc.selfFrame || sc.retainFailureData then panicRevert else .revert

/-- **The reserve of one parent call** `.callRet f args res w _ _ resNew _` at
`sc`, whose potential is `bound`, in the order of `α`. As in `CallBounds`,
declared types and the returns of an external call are arbitrary, and a chain
has at most one test per function of `C`.

`captured`, `member`, `candidate`, `address`, `selector`, `receiver` and
`selectorChain` are asked only at `sc.top = false`: their sites clear `top`.
`capture` is asked at every scope, since a memory dispatch captures at `sc` itself.
A constructor parent never needs a smaller potential, but `ctor` is no parameter here. -/
structure CallBoundsV2 (C : Contract) [FreshNames] (p : Call → ElabScope → α) (sc : ElabScope)
    (f : String) (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (resNew : Bool) (bound : α) : Prop where
  /-- A captured operand, declared as a value, in memory or as a storage alias. -/
  capture : ∀ e, Operand args e → ∀ T y,
    WellFoundedRelation.rel (p (.stmt (.decl T y (some e))) sc) bound ∧
      WellFoundedRelation.rel (p (.stmt (.declMemory T y (some e))) sc) bound ∧
      WellFoundedRelation.rel (p (.stmt (.declStorage T y (some e))) sc) bound
  /-- The destination of a memory dispatch. -/
  destination : ∀ T y, WellFoundedRelation.rel (p (.stmt (.declMemory T y none)) sc) bound
  /-- The test chain of a memory dispatch, with the failure branch
  of `sc` only: `MemoryDispatchInput.dispatch` selects it from the scope. -/
  memoryChain : ∀ tag dst as cands, Operand args tag →
    DispatchNames as → as.length ≤ args.length →
    cands.length ≤ C.funs.length → (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) →
    WellFoundedRelation.rel (p (.stmt (memoryChain tag dst as (memoryFail sc) cands)) sc) bound
  /-- A parenthesised function name: the same call without its first argument, at `sc`. -/
  named : ∀ g as, args = .name g :: as →
    WellFoundedRelation.rel (p (.callRet g as res w false false resNew false) sc) bound
  /-- The call through a captured function value. Below the top only: the site clears
  `top`, which lowers the scope component otherwise. -/
  captured : sc.top = false → ∀ h as k, args = h :: as →
    WellFoundedRelation.rel (p (.stmt (candidateCall res as (seName k))) sc) bound
  /-- `r.g(…)`: the external call, on `r` or on the contract's own address.
  Below the top only, as for `captured`. -/
  member : sc.top = false → ∀ r r' g as s, args = .field r g :: as →
    (r' = r ∨ r' = .env .selfAddress) → GeneratedExtCall r' g as s →
    WellFoundedRelation.rel (p (.stmt s) sc) bound
  /-- An internal candidate: a function in scope, called on generated names.
  Below the top only, as for `captured`. -/
  candidate : sc.top = false → ∀ g as, sc.funs.any (·.1 == g) = true → DispatchNames as →
    as.length = args.length →
    WellFoundedRelation.rel (p (.stmt (candidateCall res as g)) sc) bound
  /-- The address part of an external function value. Below the top only, as for
  `captured`. -/
  address : sc.top = false → ∀ T y, WellFoundedRelation.rel
    (p (.stmt (.decl T y (some (.binop .div (.name f) (.num selShift))))) sc) bound
  /-- The selector part of an external function value. Below the top only, as for
  `captured`. -/
  selector : sc.top = false → ∀ T y a, WellFoundedRelation.rel (p (.stmt (.decl T y
    (some (.binop .sub (.name f) (.binop .mul (.name a) (.num selShift)))))) sc) bound
  /-- The cleaned receiver address. Below the top only, as for
  `captured`. -/
  receiver : sc.top = false → ∀ T y a,
    WellFoundedRelation.rel (p (.stmt (.decl T y (some (.call "address" [.name a])))) sc) bound
  /-- The selector chain of an external dispatch. Below the top only, as for
  `captured`. -/
  selectorChain : sc.top = false → ∀ r sl as n s, (∀ a ∈ as, Operand args a) →
    as.length ≤ args.length → n ≤ C.funs.length → SelectorChain r sl as n s →
    WellFoundedRelation.rel (p (.stmt s) sc) bound

/-- For a potential in `Nat`, version 1 implies version 2. -/
theorem CallBounds.toV2 {C : Contract} [FreshNames] {p : Call → ElabScope → Nat}
    {sc : ElabScope} {f : String} {args : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat}
    {resNew : Bool} {bound : Nat} (b : CallBounds C p sc f args res w resNew bound) :
    CallBoundsV2 C p sc f args res w resNew bound where
  capture := b.capture
  destination := b.destination
  memoryChain tag dst as cands ht hn hl hc hs :=
    b.memoryChain tag dst as cands _ ht hn hl hc hs (by
      unfold memoryFail
      split
      · exact .inr rfl
      · exact .inl rfl)
  named := b.named
  captured _ := b.captured
  member _ := b.member
  candidate _ := b.candidate
  address _ := b.address
  selector _ := b.selector
  receiver _ := b.receiver
  selectorChain _ := b.selectorChain

/-- `weighted_lt` in any order: the weighted rank falls at the parent's scope
and with `top` cleared. The potential is asked to decrease only where `top` is
unchanged; otherwise clearing it lowers the scope component. For a constructor
parent the scope component falls in both cases, and `h` is not used. -/
theorem weighted_ltV2 {C : Contract} {p : Call → ElabScope → α} {i : Call} {sc sc' : ElabScope}
    (hsc : sc' = sc ∨ sc' = { sc with top := false })
    (hi : ∀ g as r w t c n s, i = .callRet g as r w t c n s → c = false)
    {f : String} {args : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat}
    {targets ctor resNew selfFrame : Bool}
    (h : sc'.top = sc.top → WellFoundedRelation.rel (p i sc)
      (p (.callRet f args res w targets ctor resNew selfFrame) sc)) :
    WellFoundedRelation.rel (ElabV3.weightedRank C p i sc')
      (ElabV3.weightedRank C p (.callRet f args res w targets ctor resNew selfFrame) sc) := by
  have hc : ElabV3.weightedRank C p i sc' = (sc'.callRank C, p i sc') := by
    cases i with
    | callRet g as r w t c n s => cases hi _ _ _ _ _ _ _ _ rfl; rfl
    | hoist e => rfl
    | stmt s => rfl
  rw [hc]
  rcases sc with ⟨funs, top⟩
  rcases hsc with rfl | rfl <;> cases top <;> cases ctor <;>
    first
      | exact Prod.Lex.right _ (h rfl)
      | exact Prod.Lex.left _ _ (Prod.Lex.left _ _ Nat.zero_lt_one)

/-- `weighted_ltV2` for a statement. -/
theorem weighted_stmt_ltV2 {C : Contract} {p : Call → ElabScope → α} {s : RawStmt}
    {sc sc' : ElabScope} (hsc : sc' = sc ∨ sc' = { sc with top := false })
    {f : String} {args : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat}
    {targets ctor resNew selfFrame : Bool}
    (h : sc'.top = sc.top → WellFoundedRelation.rel (p (.stmt s) sc)
      (p (.callRet f args res w targets ctor resNew selfFrame) sc)) :
    WellFoundedRelation.rel (ElabV3.weightedRank C p (.stmt s) sc')
      (ElabV3.weightedRank C p (.callRet f args res w targets ctor resNew selfFrame) sc) :=
  weighted_ltV2 hsc (fun _ _ _ _ _ _ _ _ e => by cases e) h

end Solidity.ElabKnotLaws.CallArm
