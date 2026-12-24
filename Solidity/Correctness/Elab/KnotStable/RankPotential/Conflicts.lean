import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Bounds
import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreases.Bounds

/-! Which landed inequalities no potential meets together.

Every theorem here is about every potential `p`, every output relation and
every contract. None concerns a run of production, and none refutes
`Solidity.Goals.elabKernelTotal`: each names a clause that asks for more than
the production arm behind it requests. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabV2 ElabAgree

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → Nat}

/-- Where the reserved name `#callValue` is declared, `CallTailBounds.redirect`
drops one argument at a time, so the potential grows with the argument count.
A maximum of argument potentials alone, as in `ElabV3.exprPotential`, does not. -/
theorem redirect_growth (b : HoistCallTailDecreases.CallTailBounds C R p) {sc : ElabScope}
    (reserved : sc.funs.any (·.1 == callValueName) = true) (n : Nat) :
    n ≤ p (.hoist (.call callValueName (List.replicate n (.name callValueName)))) sc := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.lt_of_le_of_lt ih (b.redirect sc callValueName _ reserved)

/-- **`BuiltinBounds.request` and `CallTailBounds.redirect` conflict**, for every
potential, relation and contract. `Request.named` admits a call with any number
of repeated arguments below one named construction, while `redirect` makes the
potential grow with that number. The production arms are the `.named` arm of
`hoistWith`, which passes exactly one argument per member, and its `#callValue`
arm, which hoists `g(rest)` for a declared `g`. -/
theorem named_redirect_conflict (b : HoistBuiltinDecreases.BuiltinBounds R p)
    (t : HoistCallTailDecreases.CallTailBounds C R p) : False := by
  let sc : ElabScope := { funs := [(callValueName, { params := [], body := [] })] }
  let e : RawExpr := .named callValueName [] [.name callValueName]
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (redirect_growth t (sc := sc) (by simp [sc]) _)
    (b.request sc e _ (.named callValueName [] _ (List.replicate (p (.hoist e) sc) _)
      fun a h => .inl (by simp [List.eq_of_mem_replicate h]))))

/-- The bytes a memory dispatch reverts with when it keeps failure data. -/
abbrev panicBytes : RawExpr := .bytesLit ((encodePanic 0x51).map UInt8.toNat)

/-- **`CallTailBounds.dispatchTree` excludes the descent from `revertRaw m` to
`m`**, which `hoistStmtWith` takes, at every scope that does not declare
`#bytes`. The field reads the literal itself as a call through a local named
`#bytes`; `hoistWith` recognises the literal before its call tail. -/
theorem dispatch_literal_conflict (t : HoistCallTailDecreases.CallTailBounds C R p)
    {sc : ElabScope} (ordinary : sc.funs.all (·.1 != bytesLitName) = true) :
    ¬ p (.hoist panicBytes) sc < p (.stmt (.revertRaw panicBytes)) sc := by
  let nums : List RawExpr := ((encodePanic 0x51).map UInt8.toNat).map .num
  have := t.dispatchTree sc bytesLitName nums _ nums (.inr ⟨ordinary, rfl, rfl⟩) _ "x"
    (.revertRaw panicBytes) ((encodePanic 0x51).map fun _ => "x") []
    (.inl rfl) (by simp [nums]) (Nat.zero_le _) (fun _ h => nomatch h) (by simp)
  exact Nat.lt_asymm this

/-- **`CallTailBounds.callRet` excludes the Call arm's descent from
`#callValue(g, as…)` to `g(as…)`** at a scope declaring `#callValue`: `Prepared`
does not bound how many arguments it returns. -/
theorem prepared_length_conflict (t : HoistCallTailDecreases.CallTailBounds C R p)
    {sc : ElabScope} (reserved : sc.funs.any (·.1 == callValueName) = true) :
    ¬ ∀ g as, sc.funs.any (·.1 == g) = true →
      p (.callRet g as none 256 false false false false) sc <
        p (.callRet callValueName (.name g :: as) none 256 false false false false) sc := by
  intro named
  let args (n : Nat) : List RawExpr := List.replicate n (.name callValueName)
  have growth (n : Nat) :
      n ≤ p (.callRet callValueName (args n) none 256 false false false false) sc := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.lt_of_le_of_lt ih (named callValueName (args n) reserved)
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (growth _)
    (t.callRet sc callValueName (args 1) (args _) none 256 false
      fun a h => .inl (by simp [args, List.eq_of_mem_replicate h])))

/-- A named construction at the reserved `#callValue` requests no more arguments
than members. Other names are unrestricted: `redirect` counts arguments only there. -/
def MemberCount (C : Contract) (e a : RawExpr) : Prop :=
  ∀ ns args args', e = .named callValueName ns args → a = .call callValueName args' →
    args'.length ≤ (C.structFields callValueName).length

/-- `BuiltinBounds` with `request` asked under `MemberCount` only; `statement` is
unchanged. This is the largest part of it kept beside `CallTailBounds` here. -/
structure MemberBounds (C : Contract) (R : RawExpr → RawExpr → Prop)
    (p : Call → ElabScope → Nat) : Prop where
  request : ∀ sc e a, HoistBuiltinDecreases.Request e a → MemberCount C e a →
    p (.hoist a) sc < p (.hoist e) sc
  statement : ∀ sc e s, HoistBuiltinDecreases.Generated R e s → p (.stmt s) sc < p (.hoist e) sc

/-- The call that `hoistWith` builds from a named construction meets `MemberCount`. -/
theorem memberCount_named (C : Contract) (f : String) (ns : List String) (args : List RawExpr) :
    MemberCount C (.named f ns args) (.call f (((C.structFields f).map (·.1)).map fun g =>
      (lookupBy g (ns.zip args)).getD (.num 0))) := by
  intro _ _ _ he ha
  cases he; cases ha
  simp

end Solidity.ElabKnotLaws.RankPotential
