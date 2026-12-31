import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutsideAnyRank
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedEntry
import Solidity.Correctness.Elab.KnotStable.RankClosed.SelfCallHeads

/-! # The generated statements of an ordinary Outside call

The original dispatch shapes are quiet for custom-error and unchecked push-power
roots. Their base value retains the candidate call charge. The selector chain also
pays for every external self call, including the fallback with its selector argument.
The comparisons are at the parent's reader and leave strict descent to the last rank.
-/

namespace Solidity.ElabKnotLaws.RankClosed.OutsideGeneratedValue

open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional CallArm
open DispatchReserve
open EntryStatementValue (entryValue entryValue_eq errorRoots)
open NestedOrdinaryOutside (Shapes)
open SelfCallHeads (added external_added rootsV2 selfRoots valueV2 valueV2_eq weightV2_eq)
open LoopCodings (most_le)
open StatementLexLift (stays_nat_iff)

variable {C : Contract} {sc : ElabScope} {f : String} {args as : List RawExpr}
  {res : Option (Var × PrimTy)} {w : Nat} {t rn sf : Bool}
  {R : Scheme} {S : ElabScope → Scheme} {n : Nat}

/-- A reader of unchecked push-power roots is supported on push assignments
with exponentiation. It can apply further conditions at those nodes. -/
def PushPowerOnly (q : RawStmt → List RawExpr) : Prop :=
  ∀ s, (s matches .pushOpAssign .pow ..) = false → q s = []

private theorem memoryFail_cases :
    memoryFail sc = .revert ∨ memoryFail sc = panicRevert := by
  unfold memoryFail
  split <;> simp

private theorem leaf_noPower {q : RawStmt → List RawExpr} (only : PushPowerOnly q)
    {s : RawStmt} (plain : (s matches .pushOpAssign .pow ..) = false)
    (leaf : s.blocks = []) : s.flatMapDeep q = [] := by
  rw [RawStmt.flatMapDeep_eq, only s plain, leaf]
  rfl

private theorem selector_noPower {q : RawStmt → List RawExpr} (only : PushPowerOnly q)
    {r sl : String} {k : Nat} {s : RawStmt} (chain : SelectorChain r sl as k s) :
    s.flatMapDeep q = [] := by
  have revertLeaf := leaf_noPower only (s := .revert) rfl rfl
  have assignLeaf (l r : RawExpr) := leaf_noPower only (s := .assign l r) rfl rfl
  have external {r : RawExpr} {g : String} {xs : List RawExpr} {u : RawStmt}
      (h : GeneratedExtCall r g xs u) : u.flatMapDeep q = [] := by
    cases h <;> rw [RawStmt.flatMapDeep_eq, only _ rfl] <;>
      simp [RawStmt.blocks, revertLeaf, assignLeaf]
  induction chain with
  | other ext => exact external ext
  | test _ _ _ ext ih =>
    rw [RawStmt.flatMapDeep_eq, only _ rfl]
    simp [RawStmt.blocks, external ext, ih]

variable [FreshNames]

/-- Every ordinary generated shape is a statement with neither added error nor push-power roots. -/
theorem ordinary_none (q : RawStmt → List RawExpr) (only : PushPowerOnly q) :
    Shapes C sc f args res fun i => ∃ s, i = .stmt s ∧
      s.flatMapDeep errorRoots = [] ∧ s.flatMapDeep q = [] := by
  obtain ⟨errorCapture, errorDecl, errorCandidate, errorChain, _, errorSelector⟩ :=
    EntryStatementValue.dispatch_none
  have decl T y e : (RawStmt.decl T y e).flatMapDeep q = [] :=
    leaf_noPower only rfl rfl
  refine {
    capture := fun s hs => ⟨s, rfl, errorCapture _ _ hs, ?_⟩
    destination := fun T y => ⟨_, rfl, (errorDecl T y none).2, ?_⟩
    memoryChain := fun tag dst as cands _ _ _ hc =>
      ⟨_, rfl, (errorChain tag dst as _ [] cands memoryFail_cases).1, ?_⟩
    candidate := fun _ g as _ _ _ => ⟨_, rfl, errorCandidate res as g, ?_⟩
    address := fun _ T y => ⟨_, rfl, (errorDecl T y _).1, decl ..⟩
    selector := fun _ T y a => ⟨_, rfl, (errorDecl T y _).1, decl ..⟩
    receiver := fun _ T y a => ⟨_, rfl, (errorDecl T y _).1, decl ..⟩
    selectorChain := fun _ r sl as k s _ _ _ chain =>
      ⟨s, rfl, errorSelector r sl as k _ chain, selector_noPower only chain⟩ }
  · obtain ⟨_, _, _, _, rfl | rfl | rfl⟩ := hs <;> exact leaf_noPower only rfl rfl
  · exact leaf_noPower only rfl rfl
  · clear hc
    have fail : (memoryFail sc).flatMapDeep q = [] := by
      rcases memoryFail_cases (sc := sc) with h | h <;> rw [h] <;>
        exact leaf_noPower only rfl rfl
    induction cands with
    | nil => exact fail
    | cons c cs ih =>
      obtain ⟨g, sel⟩ := c
      change (RawStmt.ite (.binop .eqB tag (.num sel)) [.assign (.name dst) (.call g as)]
        [CallArm.memoryChain tag dst as (memoryFail sc) cs]).flatMapDeep q = []
      have assignLeaf := leaf_noPower only (s := .assign (.name dst) (.call g as)) rfl rfl
      rw [RawStmt.flatMapDeep_eq, only _ rfl]
      simp [RawStmt.blocks, assignLeaf, ih]
  · rcases res with _ | ⟨x, p⟩ <;> exact leaf_noPower only rfl rfl

omit [FreshNames] in
/-- Each test pays its external callee. The fallback pays `#selector` on
the actual longer list of arguments. -/
theorem selector_added_le {r sl : String} {k : Nat} {s : RawStmt} (chain : SelectorChain r sl as k s)
    (fallback : R.head "#selector" + exprPotentials R.w (.name sl :: as) ≤ n)
    (tests : ∀ g, 0 < k → R.head g + exprPotentials R.w as ≤ n) : added R s ≤ n := by
  induction chain with
  | other ext => rw [external_added ext]; exact fallback
  | test g _ _ ext ih =>
    rw [added, RawStmt.flatMapDeep_eq]
    simp only [selfRoots, RawStmt.blocks, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
    rw [most_le, List.forall_mem_append, ← most_le, ← most_le]
    refine ⟨?_, ih fun g h => tests g (Nat.lt_trans h (Nat.lt_succ_self _))⟩
    change added R _ ≤ _
    rw [external_added ext]
    exact tests g (Nat.succ_pos _)

private theorem ordinary_self_le (light : Light (S sc))
    (base : OutsideOrdinary.LeadingBounds C (value S) sc f args res n)
    (selectorFallback : sc.top = false → (S sc).head "#selector" + exprPotentials (S sc).w args ≤ n)
    (selectorTest : sc.top = false → ∀ g, 0 < C.funs.length → (S sc).head g + exprPotentials (S sc).w args ≤ n) :
    Shapes C sc f args res fun i => valueV2 S i sc ≤ n := by
  obtain ⟨noCapture, noDestination, noCandidate, noChain, _⟩ := SelfCallHeads.dispatch_none
  have keep {s : RawStmt} (none : s.flatMapDeep selfRoots = [])
      (low : value S (.stmt s) sc ≤ n) : valueV2 S (.stmt s) sc ≤ n := by
    rw [valueV2_eq (.stmt s) sc (by intro u eq; cases eq; exact none)]
    exact low
  have decl T y e : (RawStmt.decl T y (some e)).flatMapDeep selfRoots = [] :=
    noCapture (fun _ => True) _ ⟨e, T, y, trivial, .inl rfl⟩
  refine {
    capture := fun s hs => keep (noCapture _ _ hs) (base.capture s hs)
    destination := fun T y => keep (noDestination ..) (base.destination T y)
    memoryChain := fun tag dst as cands ht hn len hc => keep
      (noChain _ _ _ _ _ memoryFail_cases) (base.memoryChain tag dst as cands ht hn len hc)
    candidate := fun top g as hg hn len =>
      keep (noCandidate ..) (base.candidate top g as hg hn len)
    address := fun top T y => keep (decl ..) (base.address top T y)
    selector := fun top T y a => keep (decl ..) (base.selector top T y a)
    receiver := fun top T y a => keep (decl ..) (base.receiver top T y a)
    selectorChain := fun top r sl as k s ha len few chain => ?_ }
  have args_le : exprPotentials (S sc).w as ≤ exprPotentials (S sc).w args := by
    refine potentials_le _ _ _ fun e he => ?_
    let decl := RawStmt.decl (.named "uint") "" (some e)
    have capture : Capture (Operand args) decl := ⟨e, _, _, ha e he, .inl rfl⟩
    have low := Nat.le_trans (Nat.le_add_right _ _)
      (capture_le (S := S) (sc := sc) light capture)
    exact (weight_le.mp low).1 e (List.mem_singleton.mpr rfl)
  have count := (selectorChain_le (S := S) (sc := sc) light chain (Nat.le_refl _)).1
  have old := base.selectorChain top r sl as k s ha len few chain
  have self : added (S sc) s ≤ n := selector_added_le chain
    (by simpa only [exprPotentials, exprPotential, light.atom, Nat.zero_max] using
      Nat.le_trans (Nat.add_le_add_left args_le _) (selectorFallback top))
    (fun g pos => Nat.le_trans (Nat.add_le_add_left args_le _) (selectorTest top g (Nat.lt_of_lt_of_le pos few)))
  have weight : (S sc).weight s ≤ n := by
    simpa only [value, count, Nat.mul_zero, Nat.add_zero] using old
  rw [valueV2, weightV2_eq, count, Nat.mul_zero, Nat.add_zero]
  exact Nat.max_le.mpr ⟨weight, self⟩

local notation "parent" => Call.callRet f args res w t false rn sf

/-- At the original reader, an extension that agrees where push-power roots are
absent keeps the ordinary shape comparisons. The base comparisons include the
candidate's expression charge with a result and head charge without a result. -/
theorem ordinary {q : RawStmt → List RawExpr} {V : Call → ElabScope → Nat}
    (onlyPower : PushPowerOnly q)
    (statementValue : ∀ s, s.flatMapDeep q = [] →
      V (.stmt s) sc = entryValue rootsV2 S (.stmt s) sc)
    (parentValue : V parent sc = value S parent sc)
    (light : Light (S sc))
    (base : OutsideOrdinary.LeadingBounds C (value S) sc f args res (value S parent sc))
    (selectorFallback : sc.top = false → (S sc).head "#selector" ≤ (S sc).head f)
    (selectorTest : sc.top = false → ∀ g, 0 < C.funs.length → (S sc).head g ≤ (S sc).head f) :
    Shapes C sc f args res (OutsideAnyRank.Level V sc parent) := by
  have low := ordinary_self_le light base (fun top => Nat.add_le_add_right (selectorFallback top) _)
    (fun top g pos => Nat.add_le_add_right (selectorTest top g pos) _)
  refine (ordinary_none q onlyPower).map₂ low fun i quiet le => stays_nat_iff.mpr ?_
  obtain ⟨s, rfl, error, power⟩ := quiet
  have entry : entryValue rootsV2 S (.stmt s) sc = valueV2 S (.stmt s) sc :=
    entryValue_eq fun u eq => by cases eq; exact error
  rw [parentValue, statementValue s power, entry]
  exact le

/-- The ordinary comparison under the sufficient head payments of
`RaisedEntry.free_dispatch`. Scope calls and scope heads are separate because the candidate
uses one or the other according to whether it has a result. -/
theorem ordinary_of_payments {q : RawStmt → List RawExpr} {V : Call → ElabScope → Nat}
    (onlyPower : PushPowerOnly q)
    (statementValue : ∀ s, s.flatMapDeep q = [] →
      V (.stmt s) sc = entryValue rootsV2 S (.stmt s) sc)
    (parentValue : V parent sc = value S parent sc)
    (light : Light (S sc))
    (scopeCall : ∀ g, sc.funs.any (·.1 == g) = true → (S sc).w.call g ≤ (S sc).head f)
    (scopeHead : ∀ g, sc.funs.any (·.1 == g) = true → (S sc).head g ≤ (S sc).head f)
    (panicLiteral : (S sc).w.call bytesLitName ≤ (S sc).head f)
    (receiverCall : (S sc).w.call "address" ≤ (S sc).head f)
    (selectorFallback : sc.top = false → (S sc).head "#selector" ≤ (S sc).head f)
    (selectorTest : sc.top = false → ∀ g, 0 < C.funs.length → (S sc).head g ≤ (S sc).head f) :
    Shapes C sc f args res (OutsideAnyRank.Level V sc parent) :=
  ordinary onlyPower statementValue parentValue light
    (RaisedEntry.free_dispatch light (fun g hg => ⟨scopeCall g hg, scopeHead g hg⟩)
      panicLiteral receiverCall) selectorFallback selectorTest

omit [FreshNames] in
/-- On an empty argument list the fallback can be emitted even with zero tests.
Its cost is exactly the head of `#selector`, so the original length guards
alone cannot establish this comparison. -/
theorem selectorFallback_value (light : Light (S sc)) {r sl : String} {s : RawStmt}
    (ext : GeneratedExtCall (.name r) "#selector" [.name sl] s) :
    valueV2 S (.stmt s) sc = (S sc).head "#selector" := by
  have fit : Fits (S sc) 0 s := external_le light ext
    (by simp only [exprPotential, light.atom, Nat.le_refl])
    (by simp only [exprPotentials, exprPotential, light.atom, Nat.zero_max, Nat.le_refl])
  rw [valueV2, weightV2_eq, fit.1, external_added ext, Nat.le_zero.mp fit.2]
  simp only [exprPotentials, exprPotential, light.atom, Nat.zero_max, Nat.add_zero, Nat.mul_zero]

/-- With no parent arguments, the original below-top selector-chain clause
requires the fallback-head payment. -/
theorem fallback_needs_head (light : Light (S sc)) (top : sc.top = false)
    (low : OutsideOrdinary.LeadingBounds C (valueV2 S) sc f [] res
      (valueV2 S (.callRet f [] res w t false rn sf) sc)) :
    (S sc).head "#selector" ≤ (S sc).head f := by
  have ext := GeneratedExtCall.plain (r := .name "r") (g := "#selector") (as := [.name "sl"]) []
  have h := low.selectorChain top "r" "sl" [] 0 _ nofun (Nat.le_refl _) (Nat.zero_le _) (.other ext)
  rw [selectorFallback_value light ext] at h
  simpa only [valueV2, value, exprPotentials, Nat.add_zero] using h

/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutsideGeneratedValue.ordinary_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ordinary_none
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutsideGeneratedValue.selector_added_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms selector_added_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutsideGeneratedValue.ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ordinary
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutsideGeneratedValue.ordinary_of_payments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ordinary_of_payments
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutsideGeneratedValue.selectorFallback_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms selectorFallback_value
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutsideGeneratedValue.fallback_needs_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fallback_needs_head

end Solidity.ElabKnotLaws.RankClosed.OutsideGeneratedValue
