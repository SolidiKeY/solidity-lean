import Solidity.Correctness.Elab.KnotStable.RankClosed.SlicePayment
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailDeclaredReached

/-!
# Loop payment at the declared tail result, at any charges of calls

`SlicePayment.paymentAt u` is the loop payment in which a call of `f` costs `u f`. From the hoist of
`f(args)`, with `f` declared, to the `callRet` on the prepared arguments, it does not rise, for
outputs `R` that do not raise `cost u` (`keep`, a hypothesis):

* `declaredResult`: at **every** `u`, under the guards of the field
  `TailDeclaredReached.Bounds.declaredResult`, for both shapes of the result.
* `result_reached`: at every `u`, for each `callRet` that a run of the arm reaches.

The arm also requests its arguments and a late copy. `bounds` states the three together, in the form
of the premise `chargeBounds` of `TailDeclaredReached.lexBelow`. Only its field `argument` needs
more: byte literals are free (`u bytesLitName = 0`), and `RequestsStay C R u`, the general form of
`LoopPayment.requests_stays`, which is a hypothesis.

`sliced_declaredResult` and `sliced_bounds` are the instances at `sliced hoistWeights.call`, which
also charges `#slice`: the condition on `u` is discharged, `RequestsStay` and `keep` are not.
`landed_declaredResult` and `landed_bounds` bound `LoopPayment.payment`; there `RequestsStay` is the
landed theorem. `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.TailDeclaredReachedPaymentCharges
open Semantics ElabV2 ElabV3 ElabAgree ElabControlProof HoistSlice HoistConditional
  HoistCallTailDecreases TailCodings StatementLexLift
open LoopPayment (hoistWeights payment OutputsKeep)
open SlicePayment (withCalls cost paymentAt paymentAt_landed sliced)
open TailDeclaredReached (Bounds)

variable {u : String → Nat} {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}
  {f : String} {args args' : List RawExpr}

/-! ## The result call -/

/-- Prepared arguments are charged no more than the source arguments: each is kept, a name, or a
hoisted value. -/
theorem prepared_cost (keep : ∀ e a, R e a → cost u a ≤ cost u e) (h : Prepared R args args') :
    exprPotentials (withCalls u) args' ≤ exprPotentials (withCalls u) args :=
  potentials_le _ _ _ fun b hb => by
    rcases h b hb with hb | ⟨a, ha, ⟨x, rfl⟩ | r⟩
    · exact argument_le _ hb
    · exact Nat.zero_le _
    · exact Nat.le_trans (keep a b r) (argument_le _ ha)

/-- **The declared result, at every charge `u` of calls**: the `callRet` on the prepared arguments
is charged no more than the hoist of `f(args)`. The guards are those of the field; the proof uses
`keep` and `prepared` alone. -/
theorem declaredResult (keep : ∀ e a, R e a → cost u a ≤ cost u e) (res : Option (Var × PrimTy))
    (w resNew) (_ : Dispatched C sc f args) (_ : f ≠ callValueName) (_ : Declared sc f)
    (_ : Aligned R args args') (prepared : Prepared R args args')
    (_ : args'.length ≤ args.length)
    (_ : res.isSome = true ∧ resNew = true ∨ res = none ∧ w = 256 ∧ resNew = false) :
    paymentAt u (.callRet f args' res w false false resNew false) sc ≤
      paymentAt u (.hoist (.call f args)) sc :=
  Nat.le_trans (prepared_cost keep prepared) (Nat.le_add_left _ _)

/-! ## The three requests of the arm -/

/-- **The general form of `LoopPayment.requests_stays`**, at one contract and output relation: where
byte literals are free, no request of an expression is charged more than the expression, for outputs
that do not raise `cost u`. A hypothesis, proved here at the landed charges only. -/
def RequestsStay (C : Contract) (R : RawExpr → RawExpr → Prop) (u : String → Nat) : Prop :=
  u bytesLitName = 0 → (∀ e a, R e a → cost u a ≤ cost u e) →
    ∀ (sc sc' : ElabScope) (e : RawExpr) (i : Call), Requests C R e i →
      Stays (paymentAt u) i sc' (paymentAt u (.hoist e) sc)

/-- At the landed charges it is the landed theorem. -/
theorem requestsStay_landed : RequestsStay C R hoistWeights.call := by
  intro _ keep sc sc' e i r
  rw [paymentAt_landed]
  exact LoopPayment.requests_stays keep r

/-- **The premise `chargeBounds` of `TailDeclaredReached.lexBelow` at `paymentAt u`.** The hypotheses
`requests` and `literal` serve the field `argument` alone. -/
theorem bounds (requests : RequestsStay C R u) (literal : u bytesLitName = 0)
    (keep : ∀ e a, R e a → cost u a ≤ cost u e) :
    Bounds C R sc f args
      (fun i => paymentAt u i sc ≤ paymentAt u (.hoist (.call f args)) sc) where
  argument a i _ _ ha r := Nat.le_trans (stays_nat_iff.mp (requests literal keep sc sc a i r))
    (part_potential_le (withCalls u) (.call f args) a ha)
  lateCopy _ _ _ _ _ _ _ := Nat.zero_le (cost u (.call f args))
  declaredResult _ res w resNew := declaredResult keep res w resNew

/-! ## The reached result call -/

/-- `paymentAt u` without the charge of statements. -/
private def calls (u : String → Nat) : Call → ElabScope → Nat
  | .stmt _, _ => 0
  | i, sc => paymentAt u i sc

/-- An expression requests no hoist that is charged more, at every `u`. -/
private theorem calls_le {a : RawExpr} {i : Call} (h : Requests C R a i) :
    calls u i sc ≤ cost u a := by
  induction h with
  | call => exact Nat.le_refl _
  | named f ns args =>
    have := named_selection_potential (withCalls u) ((C.structFields f).map (·.1)) ns args
    have atom : (withCalls u).atom = 0 := rfl
    simp only [calls, paymentAt, cost, exprPotential]
    omega
  | @operand e a _ ha _ ih =>
    exact Nat.le_trans ih (part_potential_le (withCalls u) e a (by
      cases e <;> first | exact ha | exact List.Mem.tail _ ha | cases ha))
  | generated => exact Nat.zero_le _

private theorem zero_total : ∀ es : List RawExpr, total (fun _ => 0) es = 0
  | [] => rfl
  | _ :: es => by simp only [total, zero_total es]

private theorem zero_count {D : String → Prop} : TailCount D (fun _ => 0) := by
  constructor <;> simp [zero_total]

/-- **Every result call that a run of the declared arm reaches** is charged no more than the hoist of
`f(args)`, at every `u`, for a knot whose hoisted outputs respect `R`. -/
theorem result_reached [FreshNames] {k : DecodeKnot C} {st : ECtx × Nat} {memo : CallMemo}
    (keep : ∀ e a, R e a → cost u a ≤ cost u e)
    (outputs : ∀ e, Obs ((callBodyRec C k).hoist e) (fun out => R e out.2))
    (call : Dispatched C sc f args) (ordinary : f ≠ callValueName)
    (site : DecodeSite) (reached : DecodeReached k
      (fun K => HoistCallResult.declaredCall C K f args) sc st memo site)
    {g : String} {as : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat} {a b c d : Bool}
    (result : site.entry = .callRet g as res w a b c d) :
    paymentAt u site.entry site.scope ≤ paymentAt u (.hoist (.call f args)) sc := by
  have t : TailCount (Declared sc) (fun _ => 0) := zero_count
  have keeps : Keeps (fun _ => 0) R := fun _ _ _ => Nat.le_refl _
  have low := TailDeclaredReached.additive (g := fun _ _ => 0) (charge := calls u)
    { argument := fun a i d n ha r => Nat.add_le_add (TailCodings.argument t keeps a i d n ha r).call
        (Nat.le_trans (calls_le r) (part_potential_le (withCalls u) (.call f args) a ha))
      lateCopy := fun T y x d n on known =>
        Nat.add_le_add (TailCodings.lateCopy t T y x d n on known).call (Nat.zero_le _)
      declaredResult := fun args' res w resNew d n known al p len shape =>
        Nat.add_le_add (TailCodings.declaredResult t keeps res w resNew d n known al len shape)
          (declaredResult keep res w resNew d n known al p len shape) }
    outputs call ordinary site reached
  rw [result] at low ⊢
  simpa only [value, calls, Nat.zero_add] using low

/-! ## With `#slice` charged as its copy -/

/-- `declaredResult` where `#slice` costs what `#sliceCopy` does. -/
theorem sliced_declaredResult
    (keep : ∀ e a, R e a → cost (sliced hoistWeights.call) a ≤ cost (sliced hoistWeights.call) e)
    (res : Option (Var × PrimTy)) (w resNew) (call : Dispatched C sc f args)
    (ordinary : f ≠ callValueName) (known : Declared sc f) (aligned : Aligned R args args')
    (prepared : Prepared R args args') (length : args'.length ≤ args.length)
    (shape : res.isSome = true ∧ resNew = true ∨ res = none ∧ w = 256 ∧ resNew = false) :
    paymentAt (sliced hoistWeights.call) (.callRet f args' res w false false resNew false) sc ≤
      paymentAt (sliced hoistWeights.call) (.hoist (.call f args)) sc :=
  declaredResult keep res w resNew call ordinary known aligned prepared length shape

/-- `bounds` at these charges, where byte literals are free. -/
theorem sliced_bounds (requests : RequestsStay C R (sliced hoistWeights.call))
    (keep : ∀ e a, R e a → cost (sliced hoistWeights.call) a ≤ cost (sliced hoistWeights.call) e) :
    Bounds C R sc f args (fun i => paymentAt (sliced hoistWeights.call) i sc ≤
      paymentAt (sliced hoistWeights.call) (.hoist (.call f args)) sc) :=
  bounds requests (by decide) keep

/-- `TailDeclaredReached.lexBelow` takes `sliced_bounds` as it stands. -/
example [FreshNames] {k : DecodeKnot C} {st : ECtx × Nat} {memo : CallMemo} {β : Type}
    [WellFoundedRelation β] {p : Call → ElabScope → β} {g : ElabScope → RawExpr → Nat}
    (count : TailCount (Declared sc) (g sc)) (keeps : Keeps (g sc) R)
    (requests : RequestsStay C R (sliced hoistWeights.call))
    (keep : ∀ e a, R e a → cost (sliced hoistWeights.call) a ≤ cost (sliced hoistWeights.call) e)
    (trailing : Bounds C R sc f args (Lowers p sc f args))
    (outputs : ∀ e, Obs ((callBodyRec C k).hoist e) (fun out => R e out.2))
    (call : Dispatched C sc f args) (ordinary : f ≠ callValueName)
    (site : DecodeSite) (reached : DecodeReached k
      (fun K => HoistCallResult.declaredCall C K f args) sc st memo site) :
    HoistBuiltinDecreases.LowerV2 C (TailLexLift.pair
      (fun i s => value (g s) i + paymentAt (sliced hoistWeights.call) i s) p)
      (.call f args) sc site.entry site.scope :=
  TailDeclaredReached.lexBelow count keeps (sliced_bounds requests keep) trailing outputs call
    ordinary site reached

/-! ## The landed charges -/

/-- `declaredResult` for `LoopPayment.payment`. -/
theorem landed_declaredResult (keep : OutputsKeep R) (res : Option (Var × PrimTy)) (w resNew)
    (call : Dispatched C sc f args) (ordinary : f ≠ callValueName) (known : Declared sc f)
    (aligned : Aligned R args args') (prepared : Prepared R args args')
    (length : args'.length ≤ args.length)
    (shape : res.isSome = true ∧ resNew = true ∨ res = none ∧ w = 256 ∧ resNew = false) :
    payment (.callRet f args' res w false false resNew false) sc ≤
      payment (.hoist (.call f args)) sc :=
  paymentAt_landed ▸ declaredResult (u := hoistWeights.call) keep res w resNew call ordinary known
    aligned prepared length shape

/-- `bounds` for `LoopPayment.payment`, with no hypothesis but `keep`. -/
theorem landed_bounds (keep : OutputsKeep R) :
    Bounds C R sc f args (fun i => payment i sc ≤ payment (.hoist (.call f args)) sc) :=
  paymentAt_landed ▸ bounds requestsStay_landed (by decide) keep

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDeclaredReachedPaymentCharges.declaredResult' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declaredResult
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDeclaredReachedPaymentCharges.bounds' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDeclaredReachedPaymentCharges.result_reached' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms result_reached
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDeclaredReachedPaymentCharges.sliced_declaredResult' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliced_declaredResult
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDeclaredReachedPaymentCharges.sliced_bounds' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliced_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDeclaredReachedPaymentCharges.landed_declaredResult' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_declaredResult
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDeclaredReachedPaymentCharges.landed_bounds' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_bounds

end Solidity.ElabKnotLaws.RankClosed.TailDeclaredReachedPaymentCharges
