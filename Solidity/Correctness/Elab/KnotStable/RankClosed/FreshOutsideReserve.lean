import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.NestedCallValueOutside

/-!
# Reserved comparisons for an undeclared call-value parent

The three comparisons supply the memory chain, captured call and clash fields of
`NestedCallValueOutside.ReachedClauses` at `DispatchReserve.value`. For the raised
leading and payment schemes, take the two `Pays` proofs from
`(DispatchReserve.final_pays (K := K) sc callValueName).2`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.FreshOutsideReserve
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional CallArm
open DispatchReserve (Scheme Pays value callValue_stays)
open FreshCallValue (memoryCall Selects)
open NestedCallValueOutside (Dispatches Keep parent)

variable [FreshNames] {C : Contract} {sc : ElabScope} {e : RawExpr} {as : List RawExpr}
  {res : Option (Var × PrimTy)} {w : Nat} {rn sf : Bool} {A B : ElabScope → Scheme}
variable (leadingPays : Pays (A sc) sc callValueName) (paymentPays : Pays (B sc) sc callValueName)

include leadingPays paymentPays

/-- The selected memory chain stays within the leading and payment reserves. -/
theorem memoryChain (d : MemoryDispatchInput) (run : Dispatches C sc e as res d)
    (tag : Operand (e :: as) d.tag) (names : DispatchNames d.actuals)
    (length : d.actuals.length = as.length) (candidates : Candidates C sc d.cands) :
    Keep (value A) (value B) sc (value A (parent e as res w rn sf) sc)
      (value B (parent e as res w rn sf) sc)
      (.stmt (CallArm.memoryChain d.tag d.dst d.actuals (memoryFail sc) d.cands)) := by
  have noResult : res = none := by
    obtain ⟨_, _, _, _, _, guard, _, _⟩ := run
    cases res with
    | none => rfl
    | some _ => simp [memoryCall] at guard
  have fail : memoryFail sc = .revert ∨ memoryFail sc = panicRevert := by
    unfold memoryFail
    split
    · exact .inr rfl
    · exact .inl rfl
  have stays {S : ElabScope → Scheme} (pays : Pays (S sc) sc callValueName) :
      value S (.stmt (CallArm.memoryChain d.tag d.dst d.actuals (memoryFail sc) d.cands)) sc ≤
        value S (parent e as res w rn sf) sc :=
    Nat.le_of_lt_succ <|
      (callValue_stays (C := C) (h := e) (rest := as) (res := res)
        (w := w) (rn := rn) (sf := sf) pays).memoryChain
        noResult d.tag d.dst d.actuals d.cands (memoryFail sc) tag names length
        candidates.1 candidates.2 fail
  exact .inr ⟨stays leadingPays, stays paymentPays⟩

private theorem captured_keep (C : Contract) (n : Nat) :
    Keep (value A) (value B) sc (value A (parent e as res w rn sf) sc)
      (value B (parent e as res w rn sf) sc) (.stmt (candidateCall res as (seName n))) := by
  -- The captured bound covers the call and assignment forms of `candidateCall`.
  have stays {S : ElabScope → Scheme} (pays : Pays (S sc) sc callValueName) :
      value S (.stmt (candidateCall res as (seName n))) sc ≤ value S (parent e as res w rn sf) sc :=
    Nat.le_of_lt_succ <|
      (callValue_stays (C := C) (h := e) (rest := as) (res := res)
        (w := w) (rn := rn) (sf := sf) pays).captured n
  exact .inr ⟨stays leadingPays, stays paymentPays⟩

/-- The reached call through a captured name distinct from `#callValue`. -/
theorem captured (_top : sc.top = false)
    (_select : ∃ Γ ty, Selects C sc e res rn Γ ty ∧ memoryCall C Γ e res = false)
    (n : Nat) (_name : seName n ≠ callValueName) :
    Keep (value A) (value B) sc (value A (parent e as res w rn sf) sc)
      (value B (parent e as res w rn sf) sc) (.stmt (candidateCall res as (seName n))) :=
  captured_keep (C := C) (e := e) (as := as) (res := res) (w := w) (rn := rn) (sf := sf)
    leadingPays paymentPays n

/-- The reached call through a captured name that spells `#callValue`. -/
theorem clash (name : ∃ n, seName n = callValueName) (_top : sc.top = false)
    (_select : ∃ Γ ty, Selects C sc e res rn Γ ty ∧ memoryCall C Γ e res = false) :
    Keep (value A) (value B) sc (value A (parent e as res w rn sf) sc)
      (value B (parent e as res w rn sf) sc) (.stmt (candidateCall res as callValueName)) := by
  obtain ⟨n, spelling⟩ := name
  simpa only [spelling] using captured_keep (C := C) (e := e) (as := as)
    (res := res) (w := w) (rn := rn) (sf := sf) leadingPays paymentPays n

/-- info: 'Solidity.ElabKnotLaws.RankClosed.FreshOutsideReserve.memoryChain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms memoryChain
/-- info: 'Solidity.ElabKnotLaws.RankClosed.FreshOutsideReserve.captured' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms captured
/-- info: 'Solidity.ElabKnotLaws.RankClosed.FreshOutsideReserve.clash' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms clash

end Solidity.ElabKnotLaws.RankClosed.FreshOutsideReserve
