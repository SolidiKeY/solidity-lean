import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAbiDecodeTuples
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementSliceTuplesGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceRawOpenTransfer

/-!
# The reserved rank at tuple statements that decode

The right side is `abi.decode(…)` or `#sliceDecode(…)`. The values at `DispatchReserve.leading` and
`DispatchReserve.payment` are compared at one scope, from the statement as it is entered.

* Decode arm, where `abi.decode` is not declared: `payload_noRise`; the capture of the operand descends
  (`capture_saved`). `arm_decreases` is the selected-site decrease of `StatementAbiDecodeTuples` in
  front of a last component, for a right side that the passes turn into `abi.decode(d, (ts))`.
* Call path, where that arm is not selected: `request_saved`, `result_noRise`, `dispatch_noRise`. That
  the relation `R` of the outputs keeps the charges is the hypothesis `keep`.
* Slice form: `prelude_saved` and `resume_noRise`, for `Formed` views and under `RawOpenAgrees`;
  `prelude_decrease` is the premise `prelude` of `StatementSliceTuplesGeneralOrder`.

The lemmas before the last part hold at any charges `c` and `h` that read the scope. The descents of
`rank` are in the leading count, by the charge of the decoder, where the scope declares neither
decoder; a tuple statement has no source loop, so no loop unit drops. Where both components tie,
`arm_decreases` takes the descent of the last component as the hypothesis `last`.

Open: a dispatch with a candidate `#callValue`, or with `#slice` or `#sliceCopy` where a target has a
charged call or a decoder is declared (`payment_dispatch_rises` refutes `NoRise` for the last name,
and `dispatch_descends` covers its other cases); views that are not `Formed`; `RawOpenAgrees`; that
production requests on the call path only what `CallRequest`, `Target` and `chain` list; a last
component that descends where the writes, a dispatch or the resumed statement tie; and the premise
`ResumeDecrease` of the slice form.
**`Solidity.Goals.elabKernelTotal` is not proved here.**
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementTupleDecodeReserve
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional CallArm DispatchReserve
open ElabAgree.StmtDecreases (Prepared)
open ElabAgree.HoistCallTailDecreases (Requests powerBlock)
open LoopCodings (most most_le peak_le)
open ElabLoopMeasure (stmtCount)
open StatementLexLift (pair Stays stays_nat_iff)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)

/-! ## The two statements and what they write -/
/-- A tuple declaration or assignment, without its right side. -/
inductive Form
  | decl (vs : List (Option (RawTy × String)))
  | assign (ls : List (Option RawExpr))

namespace Form
def stmt : Form → RawExpr → RawStmt
  | .decl vs => .tupleDecl vs
  | .assign ls => .tupleAssign ls
def targets : Form → List RawExpr
  | .decl _ => []
  | .assign ls => ls.filterMap id
/-- The writes of the components `one i`, as in the production arm. -/
def writes (C : Contract) (one : Nat → RawExpr) : Form → List RawStmt
  | .decl vs => vs.zipIdx.filterMap fun (v, i) => v.map fun (T, y) =>
      match T with
      | .named t =>
        if dynBytesTy t || (C.structName? t).isSome then .declMemory T y (some (one i))
        else .decl T y (some (one i))
      | _ => .declMemory T y (some (one i))
  | .assign ls => ls.zipIdx.filterMap fun (l, i) => l.map fun l => .assign l (one i)
/-- **The payload of the decode arm**: the capture of `d`, unless it is a view, and the writes;
`decodeDecls` and `decodeAssigns` of `StatementAbiDecodeTuples` in one form. -/
def payload (C : Contract) (x : String) (d : RawExpr) (ts : List RawExpr) (F : Form) :
    List RawStmt :=
  (if d.isSliceView then [] else [.declMemory (.named "bytes") x (some d)]) ++
    F.writes C (abiDecodeHeads C x ts (if d.isSliceView then d else .name x)).2
end Form
/-- The two passes that run before the arm is selected. -/
def Passed [FreshNames] (C : Contract) (sc : ElabScope) (Γ : ECtx) (s s' : RawStmt) : Prop :=
  ∃ s₁, s.mapExprsM (RawExpr.orderNamed sc.funs) = .ok s₁ ∧ s₁.mapExprsM (fnPure C Γ) = .ok s'
variable {c h : ElabScope → String → Nat} {p : Part} {sc : ElabScope} {n : Nat} {F F' : Form}
  {e e' d view l : RawExpr} {ts args rest : List RawExpr} {f x t : String} {i j : Call}
  {C : Contract} {Γ : ECtx} {R : RawExpr → RawExpr → Prop} {v : SliceView} {pre : List RawStmt}

/-! ## Values -/
/-- The component with charges `c` of calls and `h` of heads, both of which may read the scope. -/
abbrev ranked (c h : ElabScope → String → Nat) (p : Part) : ElabScope → Scheme :=
  fun sc => scheme (c sc) (h sc) p
local notation "Val" => value (ranked c h p)
local notation "Pot" => exprPotential (Scheme.w (ranked c h p sc))
local notation "Pots" => exprPotentials (Scheme.w (ranked c h p sc))
/-- A statement without a loop, a block or a call statement costs its expressions. -/
private theorem flat_iff {s : RawStmt} (loops : stmtCount s = 0) (calls : roots s = [])
    (blocks : s.blocks = []) : Val (.stmt s) sc ≤ n ↔ ∀ e ∈ s.exprs, Pot e ≤ n := by
  rw [value, loops, Nat.mul_zero, Nat.add_zero, weight_le, calls, blocks]
  exact ⟨(·.1), fun h => ⟨h, Nat.zero_le _, nofun⟩⟩
private theorem exprs_iff (F : Form) (e : RawExpr) :
    Val (.stmt (F.stmt e)) sc ≤ n ↔ ∀ a ∈ (F.stmt e).exprs, Pot a ≤ n := by
  cases F <;> exact flat_iff rfl rfl rfl
/-- **A tuple statement costs its targets and its right side.** -/
theorem tuple_iff (F : Form) (e : RawExpr) :
    Val (.stmt (F.stmt e)) sc ≤ n ↔ (∀ l ∈ F.targets, Pot l ≤ n) ∧ Pot e ≤ n := by
  rw [exprs_iff]
  cases F <;> simp [Form.stmt, Form.targets, RawStmt.exprs, or_imp, forall_and]
private theorem free (c h : String → Nat) (p : Part) :
    (scheme c h p).w.atom = 0 ∧ (scheme c h p).w.tuple = 0 := by cases p <;> exact ⟨rfl, rfl⟩
private theorem name_le : Pot (.name x) ≤ n := Nat.le_trans (Nat.le_of_eq (free ..).1) (Nat.zero_le _)
private theorem call_le (F : Form) (f : String) (args : List RawExpr) :
    c sc f + Pots args ≤ Val (.stmt (F.stmt (.call f args))) sc :=
  Nat.le_trans (Nat.le_of_eq (by rw [(scheme_call f).1])) (statement_call (S := ranked c h p)
    (s := F.stmt (.call f args)) (by cases F <;> simp [Form.stmt, RawStmt.exprs]))

/-! ## The passes -/
/-- What the passes and the requests of an argument ask of a charge: the landed conditions. -/
def Supports (c : String → Nat) : Part → Prop
  | .payment => PassPaymentCharges.FreeWrites c ∧ c bytesLitName = 0
  | .leading => TryPushCodings.Conditions (OutputCodings.count c)
/-- **The two passes before the decode arm do not raise a tuple statement.** -/
theorem passed_le [FreshNames] (ok : Supports (c sc) p)
    (run : Passed C sc Γ (F.stmt e) (F'.stmt e')) :
    Val (.stmt (F'.stmt e')) sc ≤ Val (.stmt (F.stmt e)) sc := by
  obtain ⟨s₁, order, fn⟩ := run
  have pass (a b) (run : a.orderNamed sc.funs = .ok b ∨ fnPure C Γ a = .ok b) : Pot b ≤ Pot a := by
    cases p
    · open PassPaymentCharges LoopPreparationPeak in
      exact run.elim (orderNamed_keep constructors orderTerms _ _ _)
        (fnPure_keep constructors (byteCasts ok.1) (functionTerms ok.1) _ _)
    · exact run.elim (TryPushCodings.orderNamed_le ok _ _ _) (TryPushCodings.fnPure_le ok _ _)
  refine (exprs_iff F' e').mpr fun y hy => ?_
  have one x hx := RawStmt.mapExprsM_own_bound _ _ s₁ order x hx (Pot) 1 0 _ (Nat.le_refl 1)
    ((exprs_iff F e).mp (Nat.le_refl _)) (fun a b r => by simpa using pass a b (.inl r))
  simpa using RawStmt.mapExprsM_own_bound _ s₁ _ fn y hy (Pot) 1 0 _ (Nat.le_refl 1) one
    (fun a b r => by simpa using pass a b (.inr r))
/-- **All four passes**, which run where the decode arm is not selected, do not raise it either. -/
theorem prepared_le [FreshNames] (ok : Supports (c sc) p)
    (run : Prepared C sc Γ (F.stmt e) (F'.stmt e')) :
    Val (.stmt (F'.stmt e')) sc ≤ Val (.stmt (F.stmt e)) sc := by
  have top := (exprs_iff (c := c) (h := h) (p := p) (sc := sc) F e).mp (Nat.le_refl _)
  refine (exprs_iff F' e').mpr ?_
  cases p
  · exact (peak_le.mp (Nat.le_trans (PassPaymentCharges.prepared_peak ok.1 run)
      (peak_le.mpr ⟨top, by cases F <;> exact nofun⟩))).1
  · exact most_le.mp (Nat.le_trans (TryPushCodings.prepared_le ok run) (most_le.mpr top))

/-! ## The payload of the decode arm -/
/-- The statement that the decode arm handles. -/
abbrev decode (F : Form) (d : RawExpr) (ts : List RawExpr) : RawStmt :=
  F.stmt (.call "abi.decode" [d, .tuple ts])
/-- **The capture of the operand** saves the charge of `abi.decode`. -/
theorem capture_drops : Val (.stmt (.declMemory (.named "bytes") x (some d))) sc +
    c sc "abi.decode" ≤ Val (.stmt (decode F d ts)) sc := by
  have : _ ≤ Val (.stmt (decode F d ts)) sc := call_le F "abi.decode" [d, .tuple ts]
  have := capture_le (S := ranked c h p) (sc := sc) (scheme_light ..) (args := [d, .tuple ts])
    ⟨d, .named "bytes", x, .inl (.head _), .inr (.inl rfl)⟩
  omega
/-- **Each write** of the payload costs its target or its component. -/
theorem write_le {one : Nat → RawExpr} (hone : ∀ i, Pot (one i) ≤ n)
    (targets : ∀ l ∈ F.targets, Pot l ≤ n) : ∀ t ∈ F.writes C one, Val (.stmt t) sc ≤ n := by
  intro t ht
  cases F <;> simp only [Form.writes, List.mem_filterMap, Option.map_eq_some_iff] at ht <;>
    obtain ⟨⟨w, i⟩, hw, l, rfl, rfl⟩ := ht <;> have own := hone i
  · dsimp only
    repeat' split
    all_goals exact (flat_iff rfl rfl rfl).mpr fun e he => by cases List.mem_singleton.mp he; exact own
  · exact (flat_iff rfl rfl rfl).mpr (List.forall_mem_cons.mpr ⟨targets _ (List.mem_filterMap.mpr
      ⟨some l, (List.mem_zipIdx hw).2.2 ▸ List.getElem_mem _, rfl⟩), by simpa using own⟩)
/-- **No statement of the payload rises** above the statement that the arm handles, where the head
`#abiDecode` of the calls that decode the components costs at most what `abi.decode` does. -/
theorem payload_le (low : c sc abiDecodeName ≤ c sc "abi.decode") :
    ∀ t ∈ F.payload C x d ts, Val (.stmt t) sc ≤ Val (.stmt (decode F d ts)) sc := by
  intro t ht
  have call := call_le (c := c) (h := h) (p := p) (sc := sc) F "abi.decode" [d, .tuple ts]
  rcases List.mem_append.mp ht with ht | ht
  · split at ht
    · cases ht
    · cases List.mem_singleton.mp ht; exact Nat.le_trans (Nat.le_add_right _ _) capture_drops
  refine write_le (fun i => Nat.le_trans ?_ call) ((tuple_iff F _).mp (Nat.le_refl _)).1 t ht
  have ⟨atom, tuple⟩ := free (c sc) (h sc) p
  have elem : Pot ts[i]! ≤ Pots ts := by
    by_cases hi : i < ts.length
    · rw [getElem!_pos ts i hi]; exact argument_le _ (List.getElem_mem hi)
    · rw [getElem!_neg ts i hi]; exact name_le (x := "")
  simp only [abiDecodeHeads, exprPotential, exprPotentials, scheme_call, atom, tuple]
  split <;> (try simp only [exprPotential, atom]) <;> omega

/-! ## The ordinary call path -/
/-- **What the call path requests before the writes to the targets**, for the right side `f(args)`:
the empty declarations, the arguments, the copies that run last, the captures of a dispatch, and the
call with prepared arguments. -/
inductive CallRequest (C : Contract) (R : RawExpr → RawExpr → Prop) (f : String)
    (args : List RawExpr) : Call → Prop
  | declare (T x) : CallRequest C R f args (.stmt (.decl T x none))
  | argument {a i} : a ∈ args → Requests C R a i → CallRequest C R f args i
  | lateCopy (T y x) : CallRequest C R f args (.stmt (.declMemory T y (some (.name x))))
  | capture {s} : Capture (Operand args) s → CallRequest C R f args (.stmt s)
  | call {args'} : HoistCallTailDecreases.Prepared R args args' →
      CallRequest C R f args (.callRet f args' none 256 true false false false)
/-- An argument requests no call statement, so heads do not matter. -/
private theorem heads_unread (q : Requests C R e i) :
    Val i sc = value (fun _ => scheme (c sc) (fun _ => 0) p) i sc := by
  have rootless : (∃ a, i = .hoist a) ∨ ∃ s, i = .stmt s ∧ s.flatMapDeep roots = [] := by
    induction q with
    | call | named => exact .inl ⟨_, rfl⟩
    | operand _ _ ih => exact ih
    | generated g =>
      refine .inr ⟨_, rfl, ?_⟩
      cases g with
      | power _ _ _ _ _ hs | shortCircuit _ _ _ hs | ternary _ _ _ hs =>
        simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, roots, RawStmt.blocks]
      | _ => simp [RawStmt.flatMapDeep_eq, roots, RawStmt.blocks]
  rcases rootless with ⟨a, rfl⟩ | ⟨s, rfl, none⟩
  · cases p <;> rfl
  · simp only [value, Scheme.weight, none, most]; cases p <;> rfl
/-- **A request of an argument costs at most the argument.** -/
theorem argument_request (ok : Supports (c sc) p) (keep : ∀ e a, R e a → Pot a ≤ Pot e)
    (q : Requests C R e i) : Val i sc ≤ Pot e := by
  rw [heads_unread q]
  cases p
  · rw [value_payment]
    exact stays_nat_iff.mp (LoopPaymentCharges.requests_stays (sc := sc) (sc' := sc) ok.2 keep q)
  · exact Nat.le_trans (Nat.le_of_eq (value_count (fun _ => c sc) i sc))
      (TryPushCodings.requests_le ok keep q)
/-- **Every request before the writes saves the charge of the call**, where the head of `f` is free. -/
theorem request_drops (ok : Supports (c sc) p) (head : h sc f = 0)
    (keep : ∀ e a, R e a → Pot a ≤ Pot e) (q : CallRequest C R f args i) :
    Val i sc + c sc f ≤ Val (.stmt (F.stmt (.call f args))) sc := by
  have := call_le (c := c) (h := h) (p := p) (sc := sc) F f args
  suffices Val i sc ≤ Pots args by omega
  cases q with
  | declare => exact (flat_iff rfl rfl rfl).mpr nofun
  | argument ha q => exact Nat.le_trans (argument_request ok keep q) (argument_le _ ha)
  | lateCopy =>
    exact (flat_iff rfl rfl rfl).mpr fun e he => by cases List.mem_singleton.mp he; exact name_le
  | capture hs => exact capture_le (S := ranked c h p) (scheme_light ..) hs
  | call prep =>
    rw [value, (scheme_call f).2, head, Nat.zero_add]
    refine potentials_le _ _ _ fun b hb => ?_
    rcases prep b hb with hb | ⟨a, ha, ⟨x, rfl⟩ | hr⟩
    · exact argument_le _ hb
    · exact name_le
    · exact Nat.le_trans (keep _ _ hr) (argument_le _ ha)
/-- The writes use the targets of the statement, or declared names. -/
def Target (F : Form) (l : RawExpr) : Prop := l ∈ F.targets ∨ ∃ z, l = .name z
private theorem target_le (hl : Target F l) : Pot l ≤ Val (.stmt (F.stmt e)) sc :=
  hl.elim (((tuple_iff F e).mp (Nat.le_refl _)).1 l) fun ⟨_, eq⟩ => eq ▸ name_le
/-- **A write of a returned name** costs its target. -/
theorem result_le (hl : Target F l) :
    Val (.stmt (.assign l (.name x))) sc ≤ Val (.stmt (F.stmt e)) sc :=
  (flat_iff rfl rfl rfl).mpr (List.forall_mem_cons.mpr ⟨target_le hl, by simpa using name_le⟩)
/-- The chain of a tuple dispatch at the tag `z`: `StatementTupleDispatch.tree`. -/
abbrev chain (z : String) (ts : List (Option RawExpr)) (as : List RawExpr) (fail : RawStmt)
    (cands : List (String × Nat)) : RawStmt :=
  cands.foldr (fun (g, t) rest =>
    .ite (.binop .eqB (.name z) (.num t)) [.tupleAssign ts (.call g as)] [rest]) fail
/-- **The chain** costs at most a bound of its targets and of the charges of its candidates and of the
literal; `tupleChain_le` bounds every `Head` instead. -/
theorem chain_bound [FreshNames] {z : String} {fail : RawStmt} {as : List RawExpr}
    {cs : List (Option RawExpr)} {cands : List (String × Nat)} (lit : c sc bytesLitName ≤ n)
    (names : DispatchNames as) (targets : ∀ l ∈ cs.filterMap id, Pot l ≤ n)
    (low : ∀ g ∈ cands, c sc g.1 ≤ n) (hf : fail = .revert ∨ fail = panicRevert) :
    Val (.stmt (chain z cs as fail cands)) sc ≤ n :=
  chain_le (S := ranked c h p) (scheme_light ..) (body := fun g => .tupleAssign cs (.call g as))
    name_le cands (fun g hg => ⟨rfl, weight_le.mpr ⟨fun e he => by
      rcases List.mem_append.mp he with he | he
      · exact targets e he
      · cases List.mem_singleton.mp he
        have := low g hg
        rwa [exprPotential, (scheme_call _).1, show Pots as = 0 from Nat.le_zero.mp <|
          potentials_le _ _ _ fun a ha => (names a ha).elim fun _ eq => eq ▸ name_le],
      Nat.zero_le _, nofun⟩⟩) (fail_le (scheme_light ..) (by rwa [(scheme_call _).1]) hf)

/-! ## The slice form -/
open StatementSliceTuplesGeneralOrder (resumed) in
/-- **The resumed `abi.decode` statement** does not rise above the slice form. -/
theorem resume_le (opened : inlineSliceOpen t view = .ok (v, pre))
    (decode : c sc "abi.decode" + c sc sliceViewName ≤ c sc "#sliceDecode") :
    Val (.stmt (resumed F.stmt rest v)) sc ≤
      Val (.stmt (F.stmt (.call "#sliceDecode" (view :: rest)))) sc := by
  have call := call_le (c := c) (h := h) (p := p) (sc := sc) F "#sliceDecode" (view :: rest)
  have ends : Pot v.off ≤ Pot view ∧ Pot v.len ≤ Pot view := by
    cases p <;> first | exact SlicePayment.open_cost opened | exact SliceCodings.open_count opened
  refine (tuple_iff F _).mpr ⟨((tuple_iff F _).mp (Nat.le_refl _)).1, ?_⟩
  simp only [exprPotential, exprPotentials, scheme_call, (free (c sc) (h sc) p).1] at call ⊢
  omega
open SliceOpenBoundsV2 (NodeCharges Fit Flat) in
/-- **The statements of the opening** save the charge of `#sliceDecode`, at a view that fits. -/
theorem prelude_drops (agrees : SliceRawOpenTransfer.RawOpenAgrees) (nodes : NodeCharges (c sc))
    (fit : Fit (c sc) view) (opened : inlineSliceOpen t view = .ok (v, pre)) :
    ∀ s ∈ pre, Val (.stmt s) sc + c sc "#sliceDecode" ≤
      Val (.stmt (F.stmt (.call "#sliceDecode" (view :: rest)))) sc := by
  intro s hs
  have call := call_le (c := c) (h := h) (p := p) (sc := sc) F "#sliceDecode" (view :: rest)
  suffices Val (.stmt s) sc ≤ Pot view by simp only [exprPotentials] at call; omega
  rcases ElabCallHeight.inlineSliceOpen_cases t view v pre opened with ⟨_, rfl⟩ | ⟨b, i, j, rfl⟩
  · cases hs
  have flat : Flat (ranked c h p sc).w ∧ (ranked c h p sc).w.call = c sc := by
    cases p <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  cases SliceOpenBoundsV2.open_writes flat.1 (flat.2 ▸ nodes) (flat.2 ▸ fit)
      (agrees _ _ _ _ _ _ opened) s hs <;>
    exact (flat_iff rfl rfl rfl).mpr fun e he => by cases List.mem_singleton.mp he; assumption

/-! ## At the leading count and the payment -/
/-- The reserve of `#callValue` and the charges without it, at `DispatchReserve.leading` and
`DispatchReserve.payment`; then the charges of calls and of heads. -/
def raw : Part → Nat × (ElabScope → String → Nat)
  | .leading => (1, LeadingCount.lead)
  | .payment => (3, fun _ => sliced hoistWeights.call)
noncomputable def units (p : Part) (sc : ElabScope) : String → Nat :=
  charge (· = callValueName) (raw p).1 ((raw p).2 sc)
noncomputable def heads (p : Part) (sc : ElabScope) (f : String) : Nat :=
  if f = callValueName then max ((raw p).2 sc f) (raw p).1 else 0
/-- Both reserved components in one form. -/
noncomputable abbrev reserved (p : Part) : ElabScope → Scheme := ranked (units p) (heads p) p
/-- **Neither component rises** from `j` to `i`. -/
def NoRise (sc : ElabScope) (i j : Call) : Prop :=
  ∀ p, value (reserved p) i sc ≤ value (reserved p) j sc
/-- **The rank of the two components**, before any last component. -/
noncomputable abbrev rank : Call → ElabScope → Nat × Nat := pair (value leading) (value payment)
theorem NoRise.stays (low : NoRise sc i j) : Stays rank i sc (rank j sc) :=
  NestedOrdinaryOutside.stays_pair_iff.mpr (.inr ⟨low .leading, low .payment⟩)
private theorem units_other (hf : f ≠ callValueName) : units p sc f = (raw p).2 sc f := if_neg hf
private theorem units_lit (p : Part) : units p sc bytesLitName = 0 := (units_other (by decide)).trans <|
  match p with
  | .payment => (by simp [raw, sliced, hoistWeights, bytesLitName])
  | .leading => LeadingCount.lead_other (sc := sc) (f := bytesLitName) (by decide)
/-- Both charges support the passes and the requests of an argument. -/
theorem units_supports (sc : ElabScope) (p : Part) : Supports (units p sc) p := by
  have pass := reserved_passes (fun f w eq => callable_written f w (.inl eq)) sc
  cases p with | payment => exact ⟨pass.1, units_lit .payment⟩ | leading => exact pass.2
private theorem units_nodes (sc : ElabScope) (p : Part) :
    SliceOpenBoundsV2.NodeCharges (units p sc) ∧
      units p sc "abi.decode" + units p sc sliceViewName ≤ units p sc "#sliceDecode" := by
  have ⟨⟨_, _, _, _, _⟩, _⟩ : SliceOpenBoundsV2.NodeCharges ((raw p).2 sc) ∧ (raw p).2 sc "abi.decode" +
      (raw p).2 sc sliceViewName ≤ (raw p).2 sc "#sliceDecode" := by
    cases p
    · exact ⟨SliceOpenBoundsV2.sliced_nodes, by simp [raw, sliced, hoistWeights, sliceViewName]⟩
    · exact ⟨(SliceRawOpenTransfer.leading_nodes sc).1, (LeadingCount.slice_charges sc).decode⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> repeat rw [units_other (by decide)]
  all_goals assumption
private theorem coded (h : sc.funs.all (·.1 != f) = true) (mem : CallCodings.coders.contains f = true) :
    CallCodings.coding sc f = true := by rw [CallCodings.coding, h, mem]; rfl
/-- Where `abi.decode` is not declared, `#abiDecode` costs no more than it. -/
theorem units_decode (builtin : sc.funs.all (·.1 != "abi.decode") = true) (p : Part) :
    units p sc abiDecodeName ≤ units p sc "abi.decode" := by
  rw [units_other (by decide), units_other (by decide)]
  cases p
  · simp [raw, sliced, hoistWeights, abiDecodeName]
  · simp [raw, LeadingCount.lead, LeadingCount.counted, LeadingCount.shares, abiDecodeName,
      coded builtin (by decide)]
    cases CallCodings.coding sc "#abiDecode" <;> simp
/-- The scope declares neither decoder. -/
def Builtin (sc : ElabScope) : Prop :=
  sc.funs.all (·.1 != "abi.decode") = true ∧ sc.funs.all (·.1 != "#sliceDecode") = true
theorem decoder_one (b : Builtin sc) : ∀ f ∈ ["abi.decode", "#sliceDecode"], units .leading sc f = 1 := by
  simp [units, charge, raw, callValueName, LeadingCount.lead, LeadingCount.counted,
    LeadingCount.shares, coded b.1 (by decide), coded b.2 (by decide)]
/-- No component rises, and the rank descends where the scope declares neither decoder. -/
def Saved (sc : ElabScope) (i j : Call) : Prop :=
  NoRise sc i j ∧ (Builtin sc → WellFoundedRelation.rel (rank i sc) (rank j sc))
private theorem saved (hf : f ∈ ["abi.decode", "#sliceDecode"])
    (drop : ∀ p, value (reserved p) i sc + units p sc f ≤ value (reserved p) j sc) : Saved sc i j :=
  ⟨fun p => Nat.le_trans (Nat.le_add_right _ _) (drop p), fun b => Prod.Lex.left _ _ (by
    have := drop .leading; rw [decoder_one b f hf] at this; exact this)⟩
/-- **The ordinary form**: from the statement before the two passes to each statement of the payload. -/
theorem payload_noRise [FreshNames] (builtin : sc.funs.all (·.1 != "abi.decode") = true)
    (run : Passed C sc Γ (F.stmt e) (decode F' d ts)) :
    ∀ t ∈ F'.payload C x d ts, NoRise sc (.stmt t) (.stmt (F.stmt e)) := fun t ht p =>
  Nat.le_trans (payload_le (units_decode builtin p) t ht) (passed_le (units_supports sc p) run)
/-- **The decode arm decreases** in front of a last component `q` that descends where both components
tie: `payload_noRise` gives the comparisons that `StatementAbiDecodeTuples` asks for. -/
theorem arm_decreases [FreshNames] {q : Call → ElabScope → Nat} (F : Form) {st : ECtx × Nat}
    {memo : CallMemo} (noSlice : ∀ view rest, e ≠ .call "#sliceDecode" (view :: rest))
    (builtin : sc.funs.all (·.1 != "abi.decode") = true)
    (decodes : ∀ r₁ r₂, e.orderNamed sc.funs = .ok r₁ → fnPure C st.1 r₁ = .ok r₂ →
      ∃ d ts, r₂ = .call "abi.decode" [d, .tuple ts])
    (last : ∀ Γ F' d ts x, Passed C sc Γ (F.stmt e) (decode F' d ts) → ∀ t ∈ F'.payload C x d ts,
      rank (.stmt t) sc = rank (.stmt (F.stmt e)) sc → q (.stmt t) sc < q (.stmt (F.stmt e)) sc) :
    StmtArmConditional.StmtSelectedDecreasesAt C (pair rank q) (F.stmt e) sc st memo := by
  have low {Γ d ts x} {F' : Form} (run : Passed C sc Γ (F.stmt e) (decode F' d ts)) (t)
      (ht : t ∈ F'.payload C x d ts) := (NoRise.stays (payload_noRise builtin run t ht)).elim
    (fun drop => Prod.Lex.left _ _ drop)
    (fun tie => StatementLexLift.rel_iff.mpr (.inr ⟨tie, last _ _ _ _ _ run t ht tie⟩))
  cases F with
  | decl vs =>
    refine StatementAbiDecodeTuples.tupleDecl vs e sc st memo noSlice builtin decodes
      fun Γ r₁ d ts one two _ x s hs => low (Γ := Γ) (F' := .decl vs) ⟨.tupleDecl vs r₁, ?_, ?_⟩ s hs
    · simp only [Form.stmt, RawStmt.mapExprsM, one]; rfl
    · simp only [RawStmt.mapExprsM, two]; rfl
  | assign ls =>
    exact StatementAbiDecodeTuples.tupleAssign ls e sc st memo noSlice builtin decodes
      fun Γ r₁ ls₁ ls₂ d ts one two _ x s hs => low (F' := .assign ls₂) ⟨_, one, two⟩ s hs
/-- **The capture of the operand.** -/
theorem capture_saved [FreshNames] (run : Passed C sc Γ (F.stmt e) (decode F' d ts)) :
    Saved sc (.stmt (.declMemory (.named "bytes") x (some d))) (.stmt (F.stmt e)) :=
  saved (.head _) fun p =>
    Nat.le_trans capture_drops (passed_le (h := heads p) (units_supports sc p) run)
/-- **The call path before its writes**, at an output relation that raises neither charge. -/
theorem request_saved [FreshNames]
    (keep : ∀ p e a, R e a → exprPotential (reserved p sc).w a ≤ exprPotential (reserved p sc).w e)
    (run : Prepared C sc Γ (F.stmt e) (F'.stmt (.call "abi.decode" args)))
    (q : CallRequest C R "abi.decode" args i) : Saved sc i (.stmt (F.stmt e)) :=
  saved (.head _) fun p => Nat.le_trans
    (request_drops (units_supports sc p) (if_neg (by decide)) (keep p) q)
    (prepared_le (h := heads p) (units_supports sc p) run)
/-- **The writes of the call path.** -/
theorem result_noRise [FreshNames] (run : Prepared C sc Γ (F.stmt e) (F'.stmt e'))
    (hl : Target F' l) : NoRise sc (.stmt (.assign l (.name x))) (.stmt (F.stmt e)) :=
  fun p => Nat.le_trans (result_le hl) (prepared_le (units_supports sc p) run)
section Dispatch
variable [FreshNames] {z : String} {fail : RawStmt} {as : List RawExpr}
  {cs : List (Option RawExpr)} {cands : List (String × Nat)}
  (run : Prepared C sc Γ (F.stmt e) (F'.stmt (.call "abi.decode" args))) (names : DispatchNames as)
  (scope : ∀ g ∈ cands, sc.funs.any (·.1 == g.1) = true) (hf : fail = .revert ∨ fail = panicRevert)
include run names scope hf
/-- **The dispatch of the call path**, where the payment charges no candidate. -/
theorem dispatch_noRise (targets : ∀ l ∈ cs.filterMap id, Target F' l)
    (plain : ∀ g ∈ cands, g.1 ∉ [callValueName, "#slice", "#sliceCopy"]) :
    NoRise sc (.stmt (chain z cs as fail cands)) (.stmt (F.stmt e)) := fun p => by
  refine Nat.le_trans (chain_bound (by simp [units_lit]) names (fun l hl => target_le (targets l hl))
    (fun g hg => ?_) hf) (prepared_le (units_supports sc p) run)
  have ne := plain g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ne
  cases p
  · simp [units_other ne.1, raw, sliced, hoistWeights, ne]
  · simp [units_other ne.1, raw, LeadingCount.lead_declared (scope g hg)]
/-- **The rank descends at a dispatch**, also where the payment rises, if no target has a charged call,
no candidate is `#callValue` and the scope declares neither decoder. -/
theorem dispatch_descends (b : Builtin sc) (plain : ∀ g ∈ cands, g.1 ≠ callValueName)
    (targets : ∀ l ∈ cs.filterMap id, exprPotential (reserved .leading sc).w l = 0) :
    WellFoundedRelation.rel (rank (.stmt (chain z cs as fail cands)) sc) (rank (.stmt (F.stmt e)) sc) := by
  have zero := chain_bound (h := heads .leading) (p := .leading) (cands := cands) (z := z) (n := 0)
    (by simp [units_lit]) names (fun l hl => Nat.le_of_eq (targets l hl)) (fun g hg => by
      simp [units_other (plain g hg), raw, LeadingCount.lead_declared (scope g hg)]) hf
  have one := call_le (c := units .leading) (h := heads .leading) (p := .leading) (sc := sc) F'
    "abi.decode" args
  rw [decoder_one b _ (.head _)] at one
  exact Prod.Lex.left _ _ (Nat.lt_of_le_of_lt zero (Nat.le_trans (Nat.le_trans (Nat.le_add_right 1 _) one)
    (prepared_le (h := heads .leading) (units_supports sc .leading) run)))
end Dispatch
/-- **The residual of `dispatch_noRise`**: at `abi.decode()` a chain with the candidate `#sliceCopy`
raises the payment from zero to at least three. It refutes `NoRise`, not a descent of `rank`. -/
theorem payment_dispatch_rises {vs : List (Option (RawTy × String))} {cs : List (Option RawExpr)}
    {z : String} {m : Nat} {fail : RawStmt} :
    value payment (.stmt (.tupleDecl vs (.call "abi.decode" []))) sc = 0 ∧
      3 ≤ value payment (.stmt (chain z cs [] fail [("#sliceCopy", m)])) sc := by
  have paid (F) (g) (hg : g ≠ callValueName) (n) := (tuple_iff (n := n) (sc := sc) (p := .payment)
    (c := units .payment) (h := heads .payment) F (.call g [])).trans
      (and_congr_right' (iff_of_eq (congrArg (· + 0 ≤ n) (units_other (p := .payment) hg))))
  exact ⟨Nat.le_zero.mp ((paid (.decl vs) _ (by decide) 0).mpr ⟨nofun, by simp [raw, sliced, hoistWeights]⟩),
    Nat.le_trans ((paid (.assign cs) "#sliceCopy" (by decide) _).mp (Nat.le_refl _)).2
      (nested_le (S := payment) (.head _) (.head _) rfl)⟩
/-- **The statements that open the view** in the slice form, where the view is `Formed`. -/
theorem prelude_saved (agrees : SliceRawOpenTransfer.RawOpenAgrees)
    (formed : SliceOpenBoundsV2.Formed view) (opened : inlineSliceOpen t view = .ok (v, pre))
    {s : RawStmt} (hs : s ∈ pre) :
    Saved sc (.stmt s) (.stmt (F.stmt (.call "#sliceDecode" (view :: rest)))) :=
  saved (.tail _ (.head _)) fun p =>
    prelude_drops (h := heads p) agrees (units_nodes sc p).1 (.inr formed) opened s hs
/-- **The resumed statement of the slice form.** Its requests are those of the ordinary form. -/
theorem resume_noRise (opened : inlineSliceOpen t view = .ok (v, pre)) :
    NoRise sc (.stmt (StatementSliceTuplesGeneralOrder.resumed F.stmt rest v))
      (.stmt (F.stmt (.call "#sliceDecode" (view :: rest)))) :=
  fun p => resume_le opened (units_nodes sc p).2
/-- **The premise `prelude` of the general-order module** in front of any last component `q`. -/
theorem prelude_decrease [FreshNames] {q : Call → ElabScope → Nat} {st : ECtx × Nat}
    {memo : CallMemo} (agrees : SliceRawOpenTransfer.RawOpenAgrees)
    (formed : SliceOpenBoundsV2.Formed view) (b : Builtin sc) :
    StatementSliceTuplesGeneralOrder.PreludeDecrease C (pair rank q)
      (F.stmt (.call "#sliceDecode" (view :: rest))) view sc st memo := fun opened _ _ run s _ _ hs => by
  obtain ⟨_, _, eq⟩ := sliceDecodeOpen_origin sc view opened ⟨_, _, _, _, run⟩
  exact Prod.Lex.right _ (Prod.Lex.left _ _
    ((prelude_saved agrees formed eq (HoistBuiltinDecreases.decodeStmt_mem hs)).2 b))
-- `fnTupleDispatchWith` at `abi.decode()`: the chain has the candidate `#sliceCopy`.
#guard
  let d : FunDecl := { params := [], rets := [("a", .prim .uint), ("b", .prim .uint)], body := [] }
  let C : Contract := { vars := [], funs := [("#sliceCopy", d)] }
  let ty := (FunDecl.sigTy? C d).getD ""
  let Γ : ECtx := [("abi.decode", .val .uint 256 [("#" ++ ty, 1)])]
  let rc : PanicProducerRec C := {
    extDispatch := fun _ _ _ _ _ _ _ _ => throw "", elabCallRet := fun _ _ _ _ _ _ _ _ => throw "",
    elabScope := fun _ _ => throw "", elabStmtsP := fun ss => throw (if ss matches [.ite (.binop .eqB
      (.name _) (.num 1)) [.tupleAssign [none, none] (.call "#sliceCopy" [])] [.revert]] then "chain"
      else "other") }
  fnTyOf? C Γ "abi.decode" == some ty && fnTupleDispatchWith C rc [none, none] "abi.decode" ty []
    { funs := C.funs } (Γ, 0) {} matches .error "chain"
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleDecodeReserve.arm_decreases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms arm_decreases
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleDecodeReserve.dispatch_descends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatch_descends
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleDecodeReserve.payment_dispatch_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms payment_dispatch_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleDecodeReserve.prelude_decrease' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prelude_decrease
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleDecodeReserve.capture_saved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms capture_saved
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleDecodeReserve.request_saved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms request_saved
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleDecodeReserve.result_noRise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms result_noRise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleDecodeReserve.dispatch_noRise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatch_noRise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleDecodeReserve.resume_noRise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms resume_noRise
end Solidity.ElabKnotLaws.RankClosed.StatementTupleDecodeReserve
