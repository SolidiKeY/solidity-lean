import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPreparationPeak
import Solidity.Correctness.Elab.KnotStable.RankClosed.SlicePayment
import Solidity.Correctness.Elab.KnotStable.RankClosed.TryPushCodings

/-!
# The preprocessing passes do not raise the payment, at any charge of calls that suits them

`SlicePayment.cost u` charges an expression along its costliest path: one for `.pow`, and `u f`
for a call of `f` or a construction `f` with named members. The passes write no `.pow`, and the calls
that they write have fixed names, or those of types, marks and prefixes.
`FreeWrites u` asks that the names of the landed `TryPushCodings.Written` cost nothing, without
`bytesLitName`, which no pass writes. They include every call that the passes write, and more, such as
`tyName .bool 8`; the condition is sufficient and not shown necessary. Under it:

* `constructors`, `orderTerms` (both for any `u`), `functionTerms`, `byteCasts` and `byteTerms` are
  the premises of `LoopPreparationPeak.passesKeep`; `passes_keep` is its conclusion at every statement.
* `narrowNode_keep` and `narrowPure_keep` treat the narrowing pass, which `LoopPrepared` does not run,
  and `prepared_peak` covers the four passes of `Prepared`.
* `loop_drops` and `own_stays` are the two uses at the component `SlicePayment.paymentAt u`: it drops
  from a source loop to each statement that the loop is lowered to, and does not rise from a
  statement to what one of its prepared expressions requests (`requests_cost`, for any `u`).
  The second is `Stays`, a drop or equality. It is not the field `own` of `StmtBoundsV2`, which asks
  for a strict drop: where `paymentAt u` is equal, another component has to give it.

`sliced_free` shows the condition at `sliced hoistWeights.call`, where `#slice` costs what `#sliceCopy`
does; `sliced_keep`, `sliced_peak`, `sliced_loop` and `sliced_own` are the results there.
`TryPushCodings.prepared_le` does not apply to `cost u`: its `Conditions` make every operator free, and `.pow` is not.

`requests` is the list that the field `own` reads. The wider relation `Requests`, and the other bounds
of `LoopPayment` at these charges, are not treated. `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.PassPaymentCharges
open Semantics ElabV2 ElabV3 ElabAgree StmtDecreases ElabLoopMeasure
open LoopCodings LoopPayment LoopPreparationPeak StatementLexLift
open SlicePayment (withCalls cost paymentAt stmtCost sliced)
open TryPushCodings (Written)
open ElabNarrowBounds (Obs obs_pure obs_any)

/-! ## The condition on the charges -/

/-- **The condition on `u`**: these names cost nothing. They include every call that the passes
write. -/
structure FreeWrites (u : String → Nat) : Prop where
  free : ∀ f, Written f → f ≠ bytesLitName → u f = 0

/-- No primitive conversion has a name that starts with `#`. -/
private theorem primitive_first {T : String}
    (hT : (bytesTy? T).isSome ∨ (castTy? T).isSome ∨ T = "bool" ∨ T = "address") :
    T.get 0 ≠ '#' := fun hash => by
  have first (p : String) (hp : 0 < p.endPos.byteIdx) (ne : '#' ≠ p.get 0) :=
    HoistConditional.prefix_first_ne_export T p hp (hash ▸ ne)
  have narrow : narrowTy? T = none := by
    unfold narrowTy?; rw [first "uint" (by decide) (by decide), first "int" (by decide) (by decide)]; rfl
  have cast : castTy? T = none := by
    unfold castTy?; rw [narrow]; dsimp only
    split <;> first | rfl | exact absurd hash (by decide)
  have bytes : bytesTy? T = none := by
    unfold bytesTy?; rw [first "bytes" (by decide) (by decide)]; rfl
  rw [cast, bytes] at hT
  rcases hT with hT | hT | rfl | rfl <;> first | cases hT | exact absurd hash (by decide)

variable {u : String → Nat}

namespace FreeWrites
variable (h : FreeWrites u)
include h

private theorem primitive {T : String}
    (hT : (bytesTy? T).isSome ∨ (castTy? T).isSome ∨ T = "bool" ∨ T = "address") : u T = 0 :=
  h.free T (.primitive hT) fun eq => primitive_first hT (eq ▸ by decide)

private theorem type (p : PrimTy) (n : Nat) : u (tyName p n) = 0 :=
  h.free _ (.type p n) (by
    unfold tyName; split <;> cases p <;> simp [String.ext_iff, bytesLitName, PrimTy.toStr, toString])

private theorem marks (n : Nat) : u ("#bytesPrefix" ++ toString n) = 0 ∧ u (abiBytesMark n) = 0 :=
  ⟨h.free _ (.bytePrefix n) (by simp [String.ext_iff, bytesLitName, toString]),
    h.free _ (.mark n) (by simp [String.ext_iff, bytesLitName, abiBytesMark, toString])⟩

private theorem fixed : u "bytes24" = 0 ∧ u "uint8" = 0 ∧ u "uint" = 0 ∧ u "int" = 0 ∧
    u "bytes" = 0 ∧ u "keccak256" = 0 ∧ u bytesIndexName = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h.free _ (.fixed (by decide)) (by decide)

end FreeWrites

/-- Reduce charges to those of the variables, the written calls being free. -/
local macro "weigh" h:term : tactic => `(tactic| (
  simp only [cost, exprPotential, exprPotentials, withCalls, hoistWeights, FreeWrites.type $h,
    FreeWrites.marks $h, FreeWrites.fixed $h] at *
  try omega))

/-! ## The premises of `passesKeep` -/

private theorem args_le {as bs : List RawExpr} (le : ArgsLE (cost u) bs as) :
    exprPotentials (withCalls u) bs ≤ exprPotentials (withCalls u) as := by
  induction le <;> simp only [cost, exprPotentials] at * <;> omega

theorem constructors : Constructors (cost u) := by
  constructor
  case call | named | tuple =>
    intros; have := args_le ‹_›; simp only [cost, exprPotential]; omega
  all_goals intros; simp only [cost, exprPotential] at *; omega

theorem orderTerms : OrderTerms (cost u) where
  modular f op a b k _ := by
    simp only [cost, exprPotential, exprPotentials, withCalls, hoistWeights]; omega
  select f ns args ps := by
    have := named_selection_potential (withCalls u) ps ns args
    simp only [cost, exprPotential, withCalls, hoistWeights] at this ⊢; omega

variable [FreshNames] {C : Contract} {Γ : ECtx}

theorem functionTerms (h : FreeWrites u) : FunctionTerms C Γ (cost u) where
  receiver e r f hm := by
    unfold extMember? extRecv? at hm
    repeat' split at hm
    all_goals simp only [Option.map_some, Option.map_none, Option.some.injEq, Prod.mk.injEq,
      reduceCtorEq] at hm
    all_goals obtain ⟨rfl, rfl⟩ := hm; weigh h
  projectAddress _ _ := by weigh h
  project m e _ := by dsimp only; split <;> weigh h
  member _ _ _ := by weigh h
  bytes24 _ := by weigh h
  cast T a b run := by
    rcases FreshBounds.encodeCallArg_primitive run with rfl | ⟨rfl, hT⟩
    · exact Nat.le_refl _
    · have := h.primitive hT; weigh h
  singleton _ := by weigh h

omit [FreshNames] in
theorem byteCasts (h : FreeWrites u) : ByteCasts (cost u) where
  literal _ _ := Nat.zero_le _
  widen m n e _ := by unfold widenBytes; weigh h

theorem byteTerms (h : FreeWrites u) : ByteTerms C Γ (cost u) where
  wrap _ := by weigh h
  erase _ _ _ := by weigh h
  fixed f n o a out hf run := by
    refine Nat.le_trans (m := cost u a) ?_ (by weigh h)
    cases lit : o.bytesLit? with
    | some bs =>
      simp only [lit] at run
      obtain ⟨_, _, run⟩ := bind_ok run
      cases run; exact Nat.zero_le _
    | none =>
      simp only [lit, pure_bind] at run
      split at run <;> cases run
      · weigh h
      · repeat' split
        all_goals first | exact (byteCasts h).widen _ _ _ ‹_› | weigh h
  mark _ _ := by weigh h
  byteIndex n b i y run := by
    unfold bytesAt at run
    repeat' split at run
    all_goals cases run <;> weigh h
  hash _ := by weigh h
  complement _ _ := by weigh h

/-- **The passes before loop lowering**, at every statement. -/
theorem passes_keep (h : FreeWrites u) (sc : ElabScope) (s : RawStmt) :
    PassesKeep C (cost u) sc Γ s :=
  passesKeep constructors orderTerms (functionTerms h) (byteCasts h) (byteTerms h) sc s

/-! ## Narrowing -/

omit [FreshNames] in
private theorem obs_ite {α : Type} {c : Prop} [Decidable c] {x y : Except String α} {Q : α → Prop}
    (yes : Obs x Q) (no : Obs y Q) : Obs (if c then x else y) Q := by split <;> assumption

/-- Narrowing one node writes free operators and conversions only. -/
theorem narrowNode_keep (h : FreeWrites u) (unc : Bool) (e : RawExpr) :
    Obs (narrowWrapNode C unc Γ e) (cost u · ≤ cost u e) := by
  unfold narrowWrapNode
  dsimp only
  repeat' first
    | cases ‹RawExpr.binop _ _ _ = .binop .shl _ _›
    | with_reducible exact obs_pure (Nat.le_refl _)
    | (with_reducible refine obs_pure ?_; (repeat' split) <;> weigh h; done)
    | (intro _ run; cases run; done)
    | rw [pure_bind]
    | with_reducible refine obs_ite ?_ ?_
    | with_reducible refine obs_any fun _ => ?_
    | split

/-- The whole narrowing pass. -/
theorem narrowPure_keep (h : FreeWrites u) (unc : Bool) (e out : RawExpr)
    (run : narrowPure C unc Γ e = .ok out) : cost u out ≤ cost u e := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) (b : RawExpr) (hb : narrowPure C unc Γ a = .ok b) :=
    narrowPure_keep h unc a b hb
  have many (n : Nat) (hn : n < e.nodes) {as bs : List RawExpr} (small : RawExpr.nodesList as ≤ n)
      (hs : as.mapM (narrowPure C unc Γ) = .ok bs) :
      exprPotentials (withCalls u) bs ≤ exprPotentials (withCalls u) as := by
    induction as generalizing bs with
    | nil => cases hs; exact Nat.le_refl _
    | cons a as step =>
      simp only [RawExpr.nodesList] at small
      rw [List.mapM_cons] at hs
      obtain ⟨b, hb, rest⟩ := bind_ok hs
      obtain ⟨cs, tail, eq⟩ := bind_ok rest
      cases eq
      have : exprPotential (withCalls u) b ≤ exprPotential (withCalls u) a := ih a (by omega) b hb
      have := step (by omega) tail
      simp only [exprPotentials]; omega
  obtain ⟨num, name, bool, env, tuple, assign, opAssign⟩ := narrowPure_other C unc Γ
  cases e <;> simp only [RawExpr.nodes] at ih many
  all_goals simp only [num, name, bool, env, tuple, assign, opAssign, narrowPure_binop,
    narrowPure_unop, narrowPure_field, narrowPure_index, narrowPure_ternary, narrowPure_incDec,
    narrowPure_newArr, narrowPure_call, narrowPure_modular, narrowPure_named] at run
  case' index a k =>
    replace run : (do pure (RawExpr.index (← narrowPure C unc Γ a) (← narrowPure C unc Γ k))) =
        Except.ok out := by
      repeat' split at run
      · exact (bind_ok run).choose_spec.2
      all_goals simpa only [pure_bind] using run
  all_goals
    repeat' first
      | (obtain ⟨b, hb, run⟩ := bind_ok run; have := ih _ (by omega) b hb)
      | (obtain ⟨bs, hs, run⟩ := bind_ok run; have := many _ (by omega) (Nat.le_refl _) hs)
    first
      | (refine Nat.le_trans (narrowNode_keep h unc _ _ run) ?_
         simp only [cost, exprPotential] at *; omega)
      | (cases run; simp only [cost, exprPotential] at *; omega)
termination_by e.nodes
decreasing_by assumption

/-! ## All four passes -/

/-- **Preparing a statement, narrowing included, does not raise its largest charge.** -/
theorem prepared_peak (h : FreeWrites u) {sc : ElabScope} {s s' : RawStmt}
    (prep : Prepared C sc Γ s s') : peak (cost u) s' ≤ peak (cost u) s := by
  obtain ⟨s₁, s₂, s₃, h₁, h₂, h₃, run⟩ := prep
  refine Nat.le_trans ?_ (passes_keep h sc s s₃ ⟨s₁, s₂, h₁, h₂, h₃⟩)
  have low := peak_le.mp (Nat.le_refl (peak (cost u) s₃))
  refine peak_le.mpr ⟨fun e he => ?_, RawStmt.mapExprsM_blocks _ _ s' run ▸ low.2⟩
  simpa only [Nat.one_mul, Nat.add_zero] using
    RawStmt.mapExprsM_own_bound _ s₃ s' run e he (cost u) 1 0 _ (by decide) low.1
      (fun a b hb => by simpa only [Nat.one_mul, Nat.add_zero] using narrowPure_keep h _ a b hb)

/-! ## The component -/

/-- **The field `loop` at the component `paymentAt u`**: it drops from a source loop to
every statement that its prepared form is lowered to, by the count of source loops. This is
`LoopPayment.loop_drops` at the charges `u`, without its premise on the passes. -/
theorem loop_drops (h : FreeWrites u) {sc : ElabScope} {s s' : RawStmt} {ss : List RawStmt}
    (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss) :
    ∀ t ∈ ss, paymentAt u (.stmt t) sc < paymentAt u (.stmt s) sc := fun t ht => by
  have high : peak (cost u) t ≤ peak (cost u) s :=
    Nat.le_trans (lowers_peak (exprPotential_terms rfl rfl rfl rfl) low t ht) (passes_keep h sc s s' prep)
  obtain ⟨_, _, h₁, h₂, h₃⟩ := prep
  obtain ⟨_, _, _, _, run⟩ := low
  have control := (bytes_control h₃).trans ((mapExprs_control h₂).trans (mapExprs_control h₁))
  have root : rootCount s' = 1 := by
    cases s <;> cases s' <;> first | rfl | (cases control; done) | (cases source; done)
  have few := lowerLoops_single_count none s' sc _ _ _ _ ss run
  rw [← controlCount_eq s', control, controlCount_eq, root] at few
  have := (mem_le ht).1
  simp only [paymentAt, stmtCost]; omega

omit [FreshNames] in
/-- No request listed for an expression is charged more than it, at any `u`. -/
theorem requests_cost (e : RawExpr) : ∀ r ∈ requests C e, cost u r ≤ cost u e := by
  fun_induction requests C e <;> intro r hr
  case case1 => cases List.mem_singleton.mp hr; exact Nat.le_refl _
  case case2 f ns args =>
    cases List.mem_singleton.mp hr
    exact orderTerms.select f ns args _
  all_goals try simp only [List.mem_append, List.not_mem_nil] at hr
  all_goals simp only [cost, exprPotential] at *; grind

/-- **`paymentAt u` does not rise from a statement to what its prepared expressions request.** This
is weaker than the field `own` of `StmtBoundsV2`, which asks for a strict drop; it is what the
component contributes to it. It holds without the field's premises `ownHoisted` and `quiet`. -/
theorem own_stays (h : FreeWrites u) {sc : ElabScope} {s s' : RawStmt}
    (prep : Prepared C sc Γ s s') : ∀ e ∈ s'.exprs, ∀ r ∈ requests C e,
      Stays (paymentAt u) (.hoist r) sc (paymentAt u (.stmt s) sc) := fun e he r hr =>
  stays_nat_iff.mpr <| Nat.le_trans (requests_cost e r hr) <|
    Nat.le_trans ((peak_le.mp (prepared_peak h prep)).1 e he) (Nat.le_add_right _ _)

/-! ## At `sliced` -/

omit [FreshNames] in
/-- The charges with which `#slice` costs what `#sliceCopy` does meet the condition. -/
theorem sliced_free : FreeWrites (sliced hoistWeights.call) where
  free f w ne := by
    suffices f ≠ "#slice" ∧ f ≠ "#sliceCopy" by simp [sliced, hoistWeights, this]
    clear ne
    cases w with
    | primitive h => constructor <;> exact fun eq => primitive_first h (eq ▸ by decide)
    | fixed h => revert f; decide
    | type p n =>
      unfold tyName; split <;> cases p <;> simp [String.ext_iff, PrimTy.toStr, toString]
    | _ => simp [String.ext_iff, abiBytesMark, toString]

/-- `PassesKeep` at `sliced`, at every statement: the form of the premise `keep` of
`LoopPayment.loop_field`, which is stated at `hoistLoops`. -/
theorem sliced_keep (sc : ElabScope) (s : RawStmt) :
    PassesKeep C (cost (sliced hoistWeights.call)) sc Γ s := passes_keep sliced_free sc s

/-- `prepared_peak` at `sliced`: the form of the premise `passes` of `LoopPayment.own_stays`, which is
stated at `hoistLoops`. -/
theorem sliced_peak {sc : ElabScope} {s s' : RawStmt} (prep : Prepared C sc Γ s s') :
    peak (cost (sliced hoistWeights.call)) s' ≤ peak (cost (sliced hoistWeights.call)) s :=
  prepared_peak sliced_free prep

/-- `loop_drops` at `sliced`: the strict drop of the field `loop`, at this component. -/
theorem sliced_loop {sc : ElabScope} {s s' : RawStmt} {ss : List RawStmt}
    (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss) :
    ∀ t ∈ ss, WellFoundedRelation.rel (paymentAt (sliced hoistWeights.call) (.stmt t) sc)
      (paymentAt (sliced hoistWeights.call) (.stmt s) sc) := loop_drops sliced_free source prep low

/-- `own_stays` at `sliced`: a drop or equality, not the strict drop of the field `own`. -/
theorem sliced_own {sc : ElabScope} {s s' : RawStmt} (prep : Prepared C sc Γ s s') :
    ∀ e ∈ s'.exprs, ∀ r ∈ requests C e, Stays (paymentAt (sliced hoistWeights.call)) (.hoist r) sc
      (paymentAt (sliced hoistWeights.call) (.stmt s) sc) := own_stays sliced_free prep

/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassPaymentCharges.passes_keep' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms passes_keep
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassPaymentCharges.prepared_peak' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prepared_peak
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassPaymentCharges.loop_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassPaymentCharges.own_stays' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms own_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassPaymentCharges.sliced_loop' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliced_loop
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassPaymentCharges.sliced_own' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliced_own

end Solidity.ElabKnotLaws.RankClosed.PassPaymentCharges
