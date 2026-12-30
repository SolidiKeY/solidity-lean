import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPaymentV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.NestedCallValueOutside
import Solidity.Correctness.Elab.KnotStable.RankClosed.OrdinaryOutsideRefined

/-!
# The Outside cut agreement at a reserved rank

The rank is `pair (pair (value A) (value B)) (FreshCallValue.refined C)`, with `DispatchReserve.value`
at two scope-dependent schemes `A` and `B`. Every theorem is for all contracts and all `FreshNames`.

* `reached`: where `#callValue` pays at a scheme (`DispatchReserve.Pays`), its component does not rise
  at a call that the parent `#callValue(e, as…)` reaches. `kept` has the conditions of
  `NestedCallValueOutside` from this at both schemes. This includes the memory chain, the captured
  call and the clash, so no comparison is left as a hypothesis. `callValue_outside` is the
  agreement at the undeclared callee `#callValue`.
* `outsideAgree_of_shapes`: `OutsideAgree` from that and `OrdinaryShapes`, the bounds of
  `NestedOrdinaryOutside.Shapes` at every other undeclared callee.
* `outsideAgree_of_pays`: where every callee pays at both schemes, `OrdinaryShapes` holds
  (`ordinaryShapes_of_pays`), so `OutsideAgree` has no further hypothesis. `outsideAgree_raised` is the
  instance at `DispatchReserve.raised`, over `LeadingCount.lead` with reserve 1 and the charges of
  `LoopPaymentV2` with reserve 3, for any set `K` of names whose calls are reserved.
* At `DispatchReserve.leading` and `DispatchReserve.payment`, which reserve at `#callValue` only,
  `callValue_held` is the agreement at `#callValue`, but `OrdinaryShapes` is false in every contract
  (`held_shapes_fail`): the clause `candidate` fails at a call `f()` with a result, below the top,
  if a function in scope is charged by the payment, such as one named `#sliceCopy`
  (`held_candidate_fails`). `held_outsideAgree_iff` is the exact residual: `OutsideAgree` holds there if
  and only if the cut agreement holds at the ordinary callees where `Shapes` fails. The `#guard` runs
  one such parent, at a computable copy of the reserve (`copy_eq`): the measured knot returns a program
  and its cut an error. So by evaluation `OutsideAgree` is false for that contract, with the default
  fresh names; no theorem here states that.

The other hypotheses of `ScopedEntryRoute.stable_of_outsideAgree` are not treated, and nothing here
proves `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.OutsideClosed
open Semantics ElabV2 CallArm ElabAgree ElabAgree.CallDispatchConditional
open DispatchReserve (Scheme Pays value held raised scheme_call dispatch_iff scheme_light)
open FreshCallValue (CutAgrees Undeclared memoryCall refined)
open NestedCallValueOutside (AgreesUndeclared Dispatches Kept ReachedClauses keep_of_noRise parent)
open NestedOrdinaryOutside (NestedLow Shapes)
open StatementLexLift (pair)

variable [FreshNames] {C : Contract} {sc : ElabScope} {A B S : ElabScope → Scheme}

/-! ## The undeclared `#callValue` -/

/-- **One component does not rise at the reached calls**, at a scheme where `#callValue` pays. -/
theorem reached {e : RawExpr} {as : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat}
    {rn sf : Bool} (pays : Pays (S sc) sc callValueName) :
    ReachedClauses C sc e as res w rn
      (value S · sc ≤ value S (parent e as res w rn sf) sc) :=
  have low := DispatchReserve.callValue_stays (C := C) (h := e) (rest := as) (res := res) (w := w)
    (rn := rn) (sf := sf) pays
  have plain {d} (run : Dispatches C sc e as res d) : res = none := by
    obtain ⟨_, _, _, _, _, mem, -⟩ := run
    cases res <;> simp_all [memoryCall]
  { capture := fun _ run s _ hs => Nat.le_of_lt_succ (low.capture (plain run) s hs)
    destination := fun d run => Nat.le_of_lt_succ (low.destination (plain run) d.dstTy d.dst)
    memoryChain := fun d run ht hn hl hc => Nat.le_of_lt_succ <|
      low.memoryChain (plain run) d.tag d.dst d.actuals d.cands _ ht hn hl hc.1 hc.2 <| by
        unfold memoryFail; split <;> simp
    named := fun g _ he => Nat.le_of_lt_succ (low.named g he)
    callee := fun _ _ ty _ _ n => Nat.le_of_lt_succ (low.callee ty (seName n))
    member := fun _ s _ _ r r' g he hr hs => Nat.le_of_lt_succ (low.member r r' g s he hr hs)
    captured := fun _ _ n _ => Nat.le_of_lt_succ (low.captured n)
    clash := fun ⟨n, hn⟩ _ _ => hn ▸ Nat.le_of_lt_succ (low.captured n) }

/-- **The conditions of `NestedCallValueOutside` at two schemes where `#callValue` pays**, at every
reached call. -/
theorem kept {e : RawExpr} {as : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat} {rn sf : Bool}
    (a : Pays (A sc) sc callValueName) (b : Pays (B sc) sc callValueName) :
    Kept C (value A) (value B) sc e as res w rn sf :=
  keep_of_noRise (reached a) (reached b)

/-- **`OutsideAgree` at the callee `#callValue`**, where it pays at both schemes. -/
theorem callValue_outside (a : ∀ sc, Pays (A sc) sc callValueName)
    (b : ∀ sc, Pays (B sc) sc callValueName) :
    AgreesUndeclared C (pair (pair (value A) (value B)) (refined C)) :=
  NestedCallValueOutside.refined_outside fun _ _ _ _ _ _ sc _ => kept (a sc) (b sc)

/-! ## The other undeclared callees -/

/-- **`Shapes` holds with `NestedLow` at every undeclared callee other than `#callValue`.** -/
def OrdinaryShapes (C : Contract) (c m : Call → ElabScope → Nat) : Prop :=
  ∀ f args res w t rn sf sc, f ≠ callValueName → sc.funs.all (·.1 != f) = true →
    Shapes C sc f args res (NestedLow c m sc (c (.callRet f args res w t false rn sf) sc)
      (m (.callRet f args res w t false rn sf) sc))

/-- They hold where every callee pays at both schemes. -/
theorem ordinaryShapes_of_pays (a : ∀ sc f, Pays (A sc) sc f) (b : ∀ sc f, Pays (B sc) sc f) :
    OrdinaryShapes C (value A) (value B) := fun f _ _ _ _ _ _ sc _ _ =>
  NestedOrdinaryOutside.nested_of_leading (DispatchReserve.dispatch_noRise (a sc f))
    (DispatchReserve.dispatch_noRise (b sc f))

/-! ## Every undeclared callee -/

/-- **`OutsideAgree` at the reserved rank**, from the bounds at the ordinary callees. -/
theorem outsideAgree_of_shapes (a : ∀ sc, Pays (A sc) sc callValueName)
    (b : ∀ sc, Pays (B sc) sc callValueName) (ordinary : OrdinaryShapes C (value A) (value B)) :
    OutsideAgree C (pair (pair (value A) (value B)) (refined C)) :=
  NestedCallValueOutside.outsideAgree_of_ordinary
    (fun f args res w t rn sf sc hf h => OrdinaryOutsideRefined.nested_cut_agree _ ⟨rfl, h⟩ hf
      (ordinary f args res w t rn sf sc hf h))
    (callValue_outside a b)

/-- **`OutsideAgree` where every callee pays at both schemes.** -/
theorem outsideAgree_of_pays (a : ∀ sc f, Pays (A sc) sc f) (b : ∀ sc f, Pays (B sc) sc f) :
    OutsideAgree C (pair (pair (value A) (value B)) (refined C)) :=
  outsideAgree_of_shapes (a · _) (b · _) (ordinaryShapes_of_pays a b)

/-- **`OutsideAgree` at the raised leading count and payment**, for every set `K` of names whose
calls are reserved too. -/
theorem outsideAgree_raised (K : String → Prop) (C : Contract) :
    OutsideAgree C (pair (pair (value (raised K 1 LeadingCount.lead .leading))
      (value (raised K 3 (fun _ => LoopPaymentV2.charges) .payment))) (refined C)) :=
  outsideAgree_of_pays (fun sc f => (DispatchReserve.final_pays sc f).2.1)
    fun sc f => (DispatchReserve.final_pays sc f).2.2

/-! ## With a reserve at `#callValue` only -/

/-- **The agreement at `#callValue`** at `DispatchReserve.leading` and `DispatchReserve.payment`. -/
theorem callValue_held (C : Contract) : AgreesUndeclared C
    (pair (pair (value DispatchReserve.leading) (value DispatchReserve.payment)) (refined C)) :=
  callValue_outside (fun sc => (DispatchReserve.final_pays (K := fun _ => False) sc "").1.1)
    fun sc => (DispatchReserve.final_pays (K := fun _ => False) sc "").1.2

/-- **There `Shapes` fails at a call `f()` of an ordinary callee** with a result, below the top, if the
payment charges a function `g` in scope: the parent costs nothing at either component.
`DispatchReserve.held_dispatch_rises` is about one component; here a drop of the count is excluded too. -/
theorem held_candidate_fails {f g : String} (hf : f ≠ callValueName) (top : sc.top = false)
    (scope : sc.funs.any (·.1 == g) = true) (charged : 0 < (DispatchReserve.payment sc).w.call g)
    (x : Var × PrimTy) (w : Nat) (t rn sf : Bool) :
    ¬ Shapes C sc f [] (some x) (NestedLow (value DispatchReserve.leading)
      (value DispatchReserve.payment) sc
      (value DispatchReserve.leading (.callRet f [] (some x) w t false rn sf) sc)
      (value DispatchReserve.payment (.callRet f [] (some x) w t false rn sf) sc)) := fun low => by
  have none : DispatchNames [] := fun _ h => nomatch h
  rcases low.candidate top g [] scope none rfl with low | ⟨-, low⟩
  · have free : value DispatchReserve.leading (.callRet f [] (some x) w t false rn sf) sc = 0 := by
      simp [value, held, scheme_call, if_neg hf, ElabV3.exprPotentials]
    exact absurd (free ▸ low) (Nat.not_lt_zero _)
  · have := (dispatch_iff (scheme_light ..) none none x g).mp low
    simp only [held, scheme_call, if_neg hf] at this charged
    omega

/-- **`OrdinaryShapes` is false there, in every contract**: the scope, which need not come from `C`,
has a function named `#sliceCopy`. -/
theorem held_shapes_fail (C : Contract) :
    ¬ OrdinaryShapes C (value DispatchReserve.leading) (value DispatchReserve.payment) := fun low =>
  held_candidate_fails (g := "#sliceCopy") (by decide) rfl rfl (by
      simp only [held, scheme_call]
      exact Nat.lt_of_lt_of_le (by decide) (DispatchReserve.charge_le _ _).1)
    (.fresh "x" 0, .uint) 256 false false false
    (low "f" [] _ _ _ _ _ { funs := [("#sliceCopy", { params := [], body := [] })], top := false }
      (by decide) rfl)

/-- **What is left there, exactly**: the cut agreement at the ordinary callees where `Shapes` fails. -/
theorem held_outsideAgree_iff :
    let c := value DispatchReserve.leading
    let m := value DispatchReserve.payment
    let p := pair (pair c m) (refined C)
    OutsideAgree C p ↔ ∀ f args res w t rn sf sc, f ≠ callValueName →
      sc.funs.all (·.1 != f) = true →
      ¬ Shapes C sc f args res (NestedLow c m sc (c (.callRet f args res w t false rn sf) sc)
        (m (.callRet f args res w t false rn sf) sc)) →
      CutAgrees C p (knotWith (ElabV3.weightedRank C p) C) (.callRet f args res w t false rn sf) sc := by
  refine ⟨fun outside f args res w t rn sf sc _ h _ => outside f args res w t rn sf sc h, fun left =>
    NestedCallValueOutside.outsideAgree_of_ordinary (fun f args res w t rn sf sc hf h => ?_)
      (callValue_held C)⟩
  exact Classical.byCases (OrdinaryOutsideRefined.nested_cut_agree _ ⟨rfl, h⟩ hf)
    (left f args res w t rn sf sc hf h)

/-- `held`, computably. -/
private def copy (r : Nat) (u : ElabScope → String → Nat) (p : DispatchReserve.Part)
    (sc : ElabScope) : Scheme :=
  DispatchReserve.scheme (fun f => if f = callValueName then max (u sc f) r else u sc f)
    (fun f => if f = callValueName then max (u sc f) r else 0) p

omit [FreshNames] in
private theorem copy_eq (r : Nat) (u : ElabScope → String → Nat) (p : DispatchReserve.Part) :
    copy r u p = held r u p := by
  funext sc
  refine congrArg (DispatchReserve.scheme · _ p) (funext fun f => ?_)
  unfold DispatchReserve.charge; split <;> rfl

-- `x0 = f()` through a local `f` of function type, where the only candidate is named `#sliceCopy`: the
-- measured knot returns, and cut below this parent it does not. Named `g`, both return.
#guard
  let agrees (g : String) : Bool × Bool :=
    let d : FunDecl := { params := [], rets := [("r", .prim .uint)], body := [] }
    let C : Contract := { vars := [], funs := [(g, d)] }
    let μ := ElabV3.weightedRank C (pair (pair (value (copy 1 LeadingCount.lead .leading))
      (value (copy 3 (fun _ => LoopPaymentV2.charges) .payment))) (refined C))
    let sc : ElabScope := { funs := C.funs, top := false }
    let i : Call := .callRet "f" [] (some (.fresh "x" 0, .uint)) 256 false false false false
    let runs (k : DecodeKnot C) : Bool :=
      (knotF C k i sc ([("f", .val .uint 256 [("#" ++ (FunDecl.sigTy? C d).getD "", 1)]),
        ("x0", .val .uint 256 [])], 0) {}).isOk
    (runs (knotWith μ C), runs (cut μ (μ i sc) (knotWith μ C)))
  agrees "#sliceCopy" == (true, false) && agrees "g" == (true, true)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutsideClosed.callValue_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callValue_outside
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutsideClosed.outsideAgree_of_shapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outsideAgree_of_shapes
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutsideClosed.outsideAgree_of_pays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outsideAgree_of_pays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutsideClosed.outsideAgree_raised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outsideAgree_raised
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutsideClosed.held_shapes_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms held_shapes_fail
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutsideClosed.held_outsideAgree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms held_outsideAgree_iff

end Solidity.ElabKnotLaws.RankClosed.OutsideClosed
