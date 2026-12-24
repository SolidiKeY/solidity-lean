import Solidity.Correctness.Elab.KnotStable.CallArmConditional
import Solidity.Correctness.Elab.CallDispatchCaptures

/-! The reserve a potential must grant one parent call. `CallBounds` compares
the parent's potential with those of the statements and calls that its
dispatches may generate, described as raw syntax over the parent's arguments.
It mentions no knot, run or reached state. -/
namespace Solidity.ElabKnotLaws.CallArm
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional

/-- What a capture reads: one of the parent's arguments, or a name (the
callee, or an alias generated before). -/
def Operand (args : List RawExpr) (e : RawExpr) : Prop := e ∈ args ∨ ∃ z, e = .name z

/-- The name `freshCapture "se"` returns at counter `k`. -/
abbrev seName [FreshNames] (k : Nat) : String := toString (Var.fresh "se" k)

/-- The nested test chain of a memory dispatch (`MemoryDispatchInput.dispatch`). -/
def memoryChain (tag : RawExpr) (dst : String) (as : List RawExpr) (fail : RawStmt)
    (cands : List (String × Nat)) : RawStmt :=
  cands.foldr (fun (g, t) rest =>
    .ite (.binop .eqB tag (.num t)) [.assign (.name dst) (.call g as)] [rest]) fail

/-- The bytes a memory dispatch reverts with when it keeps failure data. -/
def panicRevert : RawStmt :=
  .revertRaw (.bytesLit ((encodePanic 0x51).map UInt8.toNat))

/-- The external calls `extCallStmt` generates: every failure reverts, and
success at most copies one returned name. -/
inductive GeneratedExtCall (r : RawExpr) (g : String) (as : List RawExpr) : RawStmt → Prop
  | plain (rets) : GeneratedExtCall r g as
      (.tryCall r g as rets [] [.revert] none [.revert] [.revert])
  | result (rets x v) : GeneratedExtCall r g as
      (.tryCall r g as rets [.assign (.name x) (.name v)] [.revert] none [.revert] [.revert])

/-- The selector chain of an external dispatch, indexed by its number of tests. -/
inductive SelectorChain (r sl : String) (as : List RawExpr) : Nat → RawStmt → Prop
  | other {s} : GeneratedExtCall (.name r) "#selector" (.name sl :: as) s →
      SelectorChain r sl as 0 s
  | test {n rest s} (g : String) (sel : Nat) : SelectorChain r sl as n rest →
      GeneratedExtCall (.name r) g as s →
      SelectorChain r sl as (n + 1) (.ite (.binop .eqB (.name sl) (.num sel)) [s] [rest])

/-- **The reserve of one parent call** `.callRet f args res w _ _ resNew _` at
`sc`, whose potential is `bound`: everything its dispatches may generate has a
smaller potential at the same scope. No clause is needed for a changed scope,
since a dispatch only ever lowers the scope component or keeps the scope.
Three simplifications ask for slightly more than the runs need: the inequality
is required also where the scope component falls, and declared types and the
returns of an external call are arbitrary, so a potential must not charge for them.

The chains have at most one test per function of `C`. That bound is part of the
clauses because a potential in `Nat` that also decreases from an `if` to its
branches grows with the length of the chain. The `candidate` and `memoryChain`
callees are functions `sc` may call; `captured` calls a generated name. -/
structure CallBounds (C : Contract) [FreshNames] (p : Call → ElabScope → Nat) (sc : ElabScope)
    (f : String) (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (resNew : Bool) (bound : Nat) : Prop where
  /-- A captured operand, declared as a value, in memory or as a storage alias. -/
  capture : ∀ e, Operand args e → ∀ T y,
    p (.stmt (.decl T y (some e))) sc < bound ∧
      p (.stmt (.declMemory T y (some e))) sc < bound ∧
      p (.stmt (.declStorage T y (some e))) sc < bound
  /-- The destination of a memory dispatch. -/
  destination : ∀ T y, p (.stmt (.declMemory T y none)) sc < bound
  /-- The test chain of a memory dispatch. -/
  memoryChain : ∀ tag dst as cands fail, Operand args tag →
    DispatchNames as → as.length ≤ args.length →
    cands.length ≤ C.funs.length → (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) →
    (fail = .revert ∨ fail = panicRevert) →
    p (.stmt (memoryChain tag dst as fail cands)) sc < bound
  /-- A parenthesised function name: the same call without its first argument. -/
  named : ∀ g as, args = .name g :: as →
    p (.callRet g as res w false false resNew false) sc < bound
  /-- The call through a captured function value. -/
  captured : ∀ h as k, args = h :: as →
    p (.stmt (candidateCall res as (seName k))) sc < bound
  /-- `r.g(…)`: the external call, on `r` or on the contract's own address. -/
  member : ∀ r r' g as s, args = .field r g :: as → (r' = r ∨ r' = .env .selfAddress) →
    GeneratedExtCall r' g as s → p (.stmt s) sc < bound
  /-- An internal candidate: a function in scope, called on generated names. -/
  candidate : ∀ g as, sc.funs.any (·.1 == g) = true → DispatchNames as →
    as.length = args.length → p (.stmt (candidateCall res as g)) sc < bound
  /-- The address part of an external function value. -/
  address : ∀ T y, p (.stmt (.decl T y (some (.binop .div (.name f) (.num selShift))))) sc < bound
  /-- The selector part of an external function value. -/
  selector : ∀ T y a, p (.stmt (.decl T y
    (some (.binop .sub (.name f) (.binop .mul (.name a) (.num selShift)))))) sc < bound
  /-- The cleaned receiver address. -/
  receiver : ∀ T y a, p (.stmt (.decl T y (some (.call "address" [.name a])))) sc < bound
  /-- The selector chain of an external dispatch. -/
  selectorChain : ∀ r sl as n s, (∀ a ∈ as, Operand args a) → as.length ≤ args.length →
    n ≤ C.funs.length → SelectorChain r sl as n s → p (.stmt s) sc < bound

variable {C : Contract} [FreshNames]

omit [FreshNames] in
/-- A smaller potential at the parent's scope is a smaller weighted rank, at
that scope and with `top` cleared. With `sc.top = false` and no constructor the
scope component is unchanged and the potential is what decreases; otherwise
clearing `top` lowers the scope component. -/
theorem weighted_lt {p : Call → ElabScope → Nat} {i : Call} {sc sc' : ElabScope}
    (hsc : sc' = sc ∨ sc' = { sc with top := false })
    (hi : ∀ g as r w t c n s, i = .callRet g as r w t c n s → c = false)
    {f : String} {args : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat}
    {targets ctor resNew selfFrame : Bool}
    (h : p i sc < p (.callRet f args res w targets ctor resNew selfFrame) sc) :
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
      | exact Prod.Lex.right _ h
      | exact Prod.Lex.left _ _ (Prod.Lex.left _ _ Nat.zero_lt_one)

omit [FreshNames] in
/-- `weighted_lt` for a statement. -/
theorem weighted_stmt_lt {p : Call → ElabScope → Nat} {s : RawStmt} {sc sc' : ElabScope}
    (hsc : sc' = sc ∨ sc' = { sc with top := false })
    {f : String} {args : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat}
    {targets ctor resNew selfFrame : Bool}
    (h : p (.stmt s) sc < p (.callRet f args res w targets ctor resNew selfFrame) sc) :
    WellFoundedRelation.rel (ElabV3.weightedRank C p (.stmt s) sc')
      (ElabV3.weightedRank C p (.callRet f args res w targets ctor resNew selfFrame) sc) :=
  weighted_lt hsc (fun _ _ _ _ _ _ _ _ e => by cases e) h

omit [FreshNames] in
/-- A decrease at every member covers every executed prefix of a list. -/
theorem statementsDecrease_of_mem {α : Type} [WellFoundedRelation α]
    {μ : Call → ElabScope → α} {a : α} {k : Knot Call (Call.Res C)} {sc : ElabScope}
    {ss : List RawStmt} (h : ∀ s ∈ ss, WellFoundedRelation.rel (μ (.stmt s) sc) a)
    (st : ECtx × Nat) (memo : CallMemo) : StatementsDecrease C μ a k sc ss st memo := by
  induction ss generalizing st memo with
  | nil => trivial
  | cons s ss ih =>
    exact ⟨h s (by simp), fun _ st' m' _ => ih (fun t ht => h t (by simp [ht])) st' m'⟩

omit [FreshNames] in
/-- A site condition that holds at every member guards the whole loop. -/
theorem loopGuard_of_mem {β γ : Type} {step : β → γ → ElabM (ForInStep γ)}
    {site : β → γ → ECtx × Nat → CallMemo → Prop} {sc : ElabScope} {bs : List β}
    (h : ∀ b ∈ bs, ∀ acc st memo, site b acc st memo) (acc : γ)
    (st : ECtx × Nat) (memo : CallMemo) : LoopGuard step site sc bs acc st memo := by
  induction bs generalizing acc st memo with
  | nil => trivial
  | cons b bs ih =>
    exact ⟨h b (by simp) acc st memo,
      fun acc' st' m' _ => ih (fun c hc => h c (by simp [hc])) acc' st' m'⟩

end Solidity.ElabKnotLaws.CallArm
