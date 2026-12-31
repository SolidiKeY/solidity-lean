import Solidity.Correctness.Elab.KnotStable.RankCompose
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings

/-! The Call arm's dispatches at the landed `RankPotential.potential`, for the parent
calls that are `Outside`: no constructor, and no function in scope as callee.

* `callBounds_callValue`, `reached_callValue`: `CallBounds` and `ReachedDecreases` in full
  at the callee `#callValue`, for fresh names that never spell `#callValue`.
* At every other callee nine of the eleven clauses hold, one lemma each, but `named` fails
  (`named_fails`) and with it `ReachedDecreases` (`reached_fails`). Hence the hypothesis
  `dispatch` of `RankOpen.stable_guarded` and `elabKernelTotal_of_open_guarded` is **false**
  at this potential, in every contract (`dispatch_fails`). `captured` fails too at the
  callees of cost one, shown in a scope without functions (`captured_fails`).
* Production asks for those two clauses only in the arm `callValueWith`, which
  `elabCallRetCore` runs only for `#callValue`; `ReachedDecreases` asks for them at every
  callee. So `call_cut_agree_outside` proves what `dispatch` was used for, the cut agreement
  of the Call arm, at any knot and every callee, `#callValue` only for fresh names that
  never spell it (`outsideAgree` at the measured knot).
* `stable_of_outsideAgree`, `elabKernelTotal_of_outsideAgree`: the two theorems of
  `RankCompose` for any potential, with `OutsideAgree` in place of `dispatch`.
* A `FreshNames` whose `se0` is `#callValue` exists (`fresh_callValue`), and `captured` fails
  there at `#callValue` as well (`captured_fails_callValue`). The premise `fresh` excludes it;
  the default names meet it (`fresh_default`), but the public goal quantifies over all, so
  `OutsideAgree` stays open for the others.

The nine other clause lemmas are about `stmtCost` and use only `Room`: any bound with that
much room has them. `named` and `captured` are for `#callValue` and compare its reserve.
Nothing is proved unconditionally at parents that are not `Outside`, and nothing here proves
`Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankClosed
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional
open RankPotential RankCompose CallArm

variable {C : Contract} {sc : ElabScope} {args : List RawExpr} {n : Nat}

/-- Unfold the cost of a statement of known shape, with the given further equations. -/
local macro "cost" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [stmtCost, own, nested, nestedList, direct, ElabV3.statementCallExprs,
    RawStmt.exprs, Option.toList, charges, charge, $ls,*])

/-! ## The clauses, from the room they use -/

/-- The room of a parent call: `unit C` and its arguments, less one. -/
abbrev Room (C : Contract) (args : List RawExpr) (n : Nat) : Prop :=
  2 * C.funs.length + 15 + weights C args ≤ n

private theorem operand_weight_le {e : RawExpr} (h : Operand args e) :
    weight C e ≤ max 1 (weights C args) := by
  rcases h with h | ⟨z, rfl⟩
  · have := weight_le_weights (C := C) h; omega
  · simp only [weight]; omega

private theorem dispatchNames_weights {as : List RawExpr} (h : DispatchNames as) :
    weights C as ≤ 1 :=
  weights_le.mpr fun a ha => by obtain ⟨x, rfl⟩ := h a ha; exact Nat.le_refl _

/-- A captured operand, in each of its three forms. -/
theorem capture (room : Room C args n) {s : RawStmt} (h : Capture (Operand args) s) :
    stmtCost C sc s < n := by
  obtain ⟨e, T, y, he, rfl | rfl | rfl⟩ := h
  all_goals
    have := operand_weight_le (C := C) he
    have := hoistCost_le (C := C) e
    cost []
    omega

/-- The destination of a memory dispatch. -/
theorem destination (room : Room C args n) (T : RawTy) (y : String) :
    stmtCost C sc (.declMemory T y none) < n := by
  cost []
  omega

/-- A call of a declared function on generated names is charged at most nine. -/
private theorem candidate_charge {g : String} {as : List RawExpr}
    (hg : sc.funs.any (·.1 == g) = true) (hn : DispatchNames as) :
    charge C sc true (.call g as) ≤ 9 := by
  have := dispatchNames_weights (C := C) hn
  simp only [charge, root, hg, or_true, if_true]
  split <;> omega

private theorem name_charge (d : Bool) (x : String) : charge C sc d (.name x) = 1 := by
  cases d <;> rfl

private theorem charges_le_weights (d : Bool) (as : List RawExpr) :
    charges C sc d as ≤ weights C as :=
  charges_le.mpr fun a ha => Nat.le_trans (charge_le a) (weight_le_weights ha)

/-- A candidate call costs one more than its charge and its arguments. -/
private theorem candidateCall_cost [FreshNames] (res : Option (Var × PrimTy)) (y : String)
    (as : List RawExpr) : stmtCost C sc (candidateCall res as y) ≤
      1 + max 1 (max (charge C sc true (.call y as)) (weights C as)) := by
  have := charges_le_weights (C := C) (sc := sc) true as
  rcases res with _ | ⟨x, q⟩ <;>
    simp only [candidateCall, stmtCost, own, nested, direct, ElabV3.statementCallExprs,
      RawStmt.exprs, charges, name_charge] <;> omega

/-- One test of a dispatch chain: one level above its two branches. -/
private theorem test_cost (tag : RawExpr) (t : Nat) (s rest : RawStmt) :
    stmtCost C sc (.ite (.binop .eqB tag (.num t)) [s] [rest]) =
      1 + max (4 + max (weight C tag) 1) (max (stmtCost C sc s) (stmtCost C sc rest)) := by
  cost [hoistCost, weight, binary, BinOp.shortCircuits, Bool.false_eq_true, if_false, Nat.max_zero]

/-- By induction on the tests: one level each. -/
private theorem memoryChain_cost {tag : RawExpr} (dst : String) {as : List RawExpr}
    {fail : RawStmt} (ht : Operand args tag) (hn : DispatchNames as)
    (hf : fail = .revert ∨ fail = panicRevert) (cands : List (String × Nat))
    (hc : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) :
    stmtCost C sc (CallArm.memoryChain tag dst as fail cands) ≤
      10 + cands.length + weights C args := by
  induction cands with
  | nil =>
    rcases hf with rfl | rfl
    · cost [CallArm.memoryChain, List.foldr_nil]
      omega
    · have := bytes_cost (C := C) ((encodePanic 0x51).map UInt8.toNat)
      cost [CallArm.memoryChain, List.foldr_nil, panicRevert]
      omega
  | cons c cands ih =>
    have ih := ih fun d hd => hc d (by simp [hd])
    have := candidate_charge (C := C) (hc c (by simp)) hn
    have := operand_weight_le (C := C) ht
    have : stmtCost C sc (.assign (.name dst) (.call c.1 as)) ≤ 10 := by
      simp only [stmtCost, own, nested, direct, ElabV3.statementCallExprs, RawStmt.exprs, charges,
        name_charge]
      omega
    rw [CallArm.memoryChain, List.foldr_cons, test_cost, ← CallArm.memoryChain, List.length_cons]
    omega

/-- The test chain of a memory dispatch. -/
theorem memoryChain (room : Room C args n) {tag : RawExpr} (dst : String) {as : List RawExpr}
    {cands : List (String × Nat)} {fail : RawStmt} (ht : Operand args tag)
    (hn : DispatchNames as) (hl : cands.length ≤ C.funs.length)
    (hc : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true)
    (hf : fail = .revert ∨ fail = panicRevert) :
    stmtCost C sc (CallArm.memoryChain tag dst as fail cands) < n := by
  have := memoryChain_cost (C := C) dst ht hn hf cands hc
  omega

private theorem extCall_cost {r : RawExpr} {g : String} {as : List RawExpr} {s : RawStmt}
    (h : GeneratedExtCall r g as s) :
    stmtCost C sc s ≤ 3 + max (weight C r) (weights C as) := by
  have hr := hoistCost_le (C := C) r
  have name (x : String) : hoistCost C (.name x) = 1 := rfl
  have := charges_le_weights (C := C) (sc := sc) false as
  cases h <;> cost [name] <;> omega

/-- The external call `r.g(…)`. -/
theorem member (room : Room C args n) {r r' : RawExpr} {g : String} {as : List RawExpr}
    {s : RawStmt} (he : args = .field r g :: as) (hr : r' = r ∨ r' = .env .selfAddress)
    (h : GeneratedExtCall r' g as s) : stmtCost C sc s < n := by
  subst he
  have := extCall_cost (C := C) (sc := sc) h
  have : weight C r' ≤ weight C r + 1 := by
    rcases hr with rfl | rfl
    · omega
    · simp only [weight]; omega
  simp only [Room, weights, weight] at room
  omega

/-- An internal candidate, called on generated names. -/
theorem candidate (room : Room C args n) (res : Option (Var × PrimTy)) [FreshNames] {g : String}
    {as : List RawExpr} (hg : sc.funs.any (·.1 == g) = true) (hn : DispatchNames as) :
    stmtCost C sc (candidateCall res as g) < n := by
  have := candidate_charge (C := C) hg hn
  have := dispatchNames_weights (C := C) hn
  have := candidateCall_cost (C := C) (sc := sc) res g as
  omega

/-- The address part of an external function value. -/
theorem address (room : Room C args n) (f : String) (T : RawTy) (y : String) :
    stmtCost C sc (.decl T y (some (.binop .div (.name f) (.num selShift)))) < n := by
  cost [hoistCost, weight, binary, BinOp.shortCircuits, Bool.false_eq_true, if_false]
  omega

/-- The selector part of an external function value. -/
theorem selector (room : Room C args n) (f a : String) (T : RawTy) (y : String) :
    stmtCost C sc (.decl T y
      (some (.binop .sub (.name f) (.binop .mul (.name a) (.num selShift))))) < n := by
  cost [hoistCost, weight, binary, BinOp.shortCircuits, Bool.false_eq_true, if_false]
  omega

/-- The cleaned receiver address. -/
theorem receiver (room : Room C args n) (a : String) (T : RawTy) (y : String) :
    stmtCost C sc (.decl T y (some (.call "address" [.name a]))) < n := by
  cost [hoistCost, weights, weight, true_or, if_true]
  omega

/-- By induction on the tests: one level each. -/
private theorem selectorChain_cost {r sl : String} {as : List RawExpr} {m : Nat} {s : RawStmt}
    (ha : ∀ a ∈ as, Operand args a) (h : SelectorChain r sl as m s) :
    stmtCost C sc s ≤ 7 + m + weights C args := by
  have low : weights C as ≤ max 1 (weights C args) :=
    weights_le.mpr fun a h => operand_weight_le (ha a h)
  induction h with
  | other hs =>
    have := extCall_cost (C := C) (sc := sc) hs
    simp only [weights, weight] at this
    omega
  | test g sel _ hs ih =>
    have := extCall_cost (C := C) (sc := sc) hs
    simp only [weight] at this
    rw [test_cost, weight]
    omega

/-- The selector chain of an external dispatch. -/
theorem selectorChain (room : Room C args n) {r sl : String} {as : List RawExpr} {m : Nat}
    {s : RawStmt} (ha : ∀ a ∈ as, Operand args a) (hl : m ≤ C.funs.length)
    (h : SelectorChain r sl as m s) : stmtCost C sc s < n := by
  have := selectorChain_cost (C := C) (sc := sc) ha h
  omega

/-! ## The parents -/

private theorem undeclared {f : String} {c : Bool} (h : Outside sc f c) :
    sc.funs.any (·.1 == f) = false :=
  List.any_eq_false.mpr fun x hx => by have := List.all_eq_true.mp h.2 x hx; simp_all

/-- At a parent that is `Outside`, the potential is its weight less one. -/
theorem callCost_outside {f : String} {c : Bool} (h : Outside sc f c) (args : List RawExpr) :
    callCost C sc f args = weight C (.call f args) - 1 := by
  simp only [callCost, undeclared h, Bool.false_eq_true, and_false, if_false]

/-- A parent that is `Outside` has the room the clauses use. -/
theorem room_outside {f : String} {c : Bool} (h : Outside sc f c) (args : List RawExpr) :
    Room C args (callCost C sc f args) := by
  have := unit_le_reserve (C := C) f args.length
  rw [callCost_outside h, call_weight]
  unfold unit at this
  omega

private theorem cost_lt_callValue {g : String} (h : g ≠ callValueName) :
    ElabCallHeight.cost g ≤ 8 := by
  unfold ElabCallHeight.cost
  split <;> first | decide | exact absurd rfl h | (split <;> decide)

private theorem reserve_lt {g : String} (h : g ≠ callValueName) (m k : Nat) :
    callReserve C g m + 16 ≤ callReserve C callValueName k := by
  have : unit C * ElabCallHeight.cost g ≤ unit C * 8 :=
    Nat.mul_le_mul_left _ (cost_lt_callValue h)
  have : callReserve C callValueName k = unit C * 9 + k := by
    simp only [callReserve, if_true]; rfl
  simp only [callReserve, if_neg h] at *
  simp only [unit] at *
  omega

/-- `named` at a parent `#callValue(g, as…)`. -/
theorem named (h : Outside sc callValueName false) (g : String) (as : List RawExpr) :
    callCost C sc g as < callCost C sc callValueName (.name g :: as) := by
  rw [callCost_outside h]
  by_cases hg : g = callValueName
  · subst hg
    rw [callCost_outside h]
    have := unit_le_reserve (C := C) callValueName as.length
    simp only [weight, weights, callReserve, if_true, List.length_cons, unit] at *
    omega
  · have := reserve_lt (C := C) hg as.length (as.length + 1)
    simp only [callCost, weight, weights, List.length_cons]
    split <;> omega

/-- `captured` at a parent `#callValue(h, as…)`, for a capture not named `#callValue`. -/
theorem captured [FreshNames] (h : Outside sc callValueName false) (res : Option (Var × PrimTy))
    (e : RawExpr) (as : List RawExpr) {y : String} (hy : y ≠ callValueName) :
    stmtCost C sc (candidateCall res as y) < callCost C sc callValueName (e :: as) := by
  rw [callCost_outside h]
  have := reserve_lt (C := C) hy as.length (as.length + 1)
  have := charge_le (C := C) (sc := sc) (d := true) (.call y as)
  have := candidateCall_cost (C := C) (sc := sc) res y as
  simp only [weight, weights, List.length_cons] at *
  omega

variable [FreshNames]

/-- **The reserve of a parent `#callValue(…)`**, all eleven clauses, for fresh names that
never spell `#callValue`. -/
theorem callBounds_callValue (fresh : ∀ k, seName k ≠ callValueName)
    (res : Option (Var × PrimTy)) (w : Nat) (t c rn sf : Bool)
    (h : Outside sc callValueName c) :
    CallBounds C (potential C) sc callValueName args res w rn
      (potential C (.callRet callValueName args res w t c rn sf) sc) := by
  obtain ⟨rfl, _⟩ := id h
  have room := room_outside (C := C) h args
  exact {
    capture := fun e he T y => ⟨capture room ⟨e, T, y, he, .inl rfl⟩,
      capture room ⟨e, T, y, he, .inr (.inl rfl)⟩, capture room ⟨e, T, y, he, .inr (.inr rfl)⟩⟩
    destination := destination room
    memoryChain := fun _ dst _ _ _ ht hn _ hl hc hf => memoryChain room dst ht hn hl hc hf
    named := by rintro g as rfl; exact named h g as
    captured := by rintro e as k rfl; exact captured h res e as (fresh k)
    member := fun _ _ _ _ _ he hr hs => member room he hr hs
    candidate := fun _ _ hg hn _ => candidate room res hg hn
    address := address room _
    selector := fun T y a => selector room _ a T y
    receiver := fun T y a => receiver room a T y
    selectorChain := fun _ _ _ _ _ ha _ hl hs => selectorChain room ha hl hs }

/-- **The hypothesis `dispatch` of `RankOpen.stable_guarded` at the callee `#callValue`**, at
any knot, the measured one included, for fresh names that never spell `#callValue`. -/
theorem reached_callValue (fresh : ∀ k, seName k ≠ callValueName) {k : DecodeKnot C}
    (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat) (t c rn sf : Bool)
    (sc : ElabScope) (h : Outside sc callValueName c) :
    ReachedDecreases C (potential C) k sc callValueName args res w t c rn sf :=
  reachedDecreases C (callBounds_callValue fresh res w t c rn sf h)

/-! ## Where the clauses fail -/

omit [FreshNames] in
/-- `named` fails at every other callee: `f(f, x)` costs what `f(x)` costs. -/
theorem named_fails {f : String} {c : Bool} (h : Outside sc f c) (hf : f ≠ callValueName)
    (x : String) : callCost C sc f [.name x] = callCost C sc f [.name f, .name x] := by
  simp only [callCost_outside h, weight, weights, callReserve, if_neg hf]
  omega

omit [FreshNames] in
/-- A local whose shape carries the row of `function()` has a function type. -/
private theorem typed_local (C : Contract) (f : String) :
    (fnTyOf? C [(f, .val .uint 256 [("#function()", 1)])] f).isSome = true := by
  have row : "#function()".startsWith "#function(" = true :=
    (Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk
      "#function()".data "#function(".data).trans (by decide)
  simp [fnTyOf?, localFn?, lookupBy, LocalTy.shape, fnRow?, row]

/-- `ReachedDecreases` fails with it: it covers the context in which `f` is a function value. -/
theorem reached_fails {k : DecodeKnot C} {f : String} (h : Outside sc f false)
    (hf : f ≠ callValueName) (x : String) (res : Option (Var × PrimTy)) (w : Nat) (t rn sf : Bool) :
    ¬ ReachedDecreases C (potential C) k sc f [.name f, .name x] res w t false rn sf := by
  intro d
  let st : ECtx × Nat := ([(f, .val .uint 256 [("#function()", 1)])], 0)
  have typed : (fnTyOf? C st.1 f).isSome = true := typed_local C f
  have run : Returned (callValueSelect C (.name f) [.name x] res w rn) sc st {} (.inl f) st {} := by
    unfold Returned callValueSelect
    dsimp only
    refine (read_at (g := fun _ => pure (.inl f)) ?_).trans rfl
    change (if (sc.funs.any (·.1 == f) || (fnTyOf? C st.1 f).isSome) = true
      then pure (Sum.inl f) else _ : ElabM _) sc st {} = _
    rw [typed, Bool.or_true]
    rfl
  have low := d.valueNamed (.name f) [.name x] rfl st {} f st {} run
  have same : ElabV3.weightedRank C (potential C)
        (.callRet f [.name x] res w false false rn false) sc =
      ElabV3.weightedRank C (potential C) (.callRet f [.name f, .name x] res w t false rn sf) sc :=
    congrArg (Prod.mk (sc.callRank C)) (named_fails h hf x)
  rw [same] at low
  exact WellFoundedRelation.wf.induction
    (C := fun a => ¬WellFoundedRelation.rel a a) _ (fun a ih h => ih a h h) low

/-- **The hypothesis `dispatch` of `RankOpen.stable_guarded` is false at `potential`**,
in every contract. -/
theorem dispatch_fails (C : Contract) :
    ¬ ∀ f args res w t c rn sf sc, Outside sc f c → ReachedDecreases C (potential C)
      (knotWith (ElabV3.weightedRank C (potential C)) C) sc f args res w t c rn sf := fun d =>
  reached_fails (sc := { funs := [], top := false }) ⟨rfl, rfl⟩ (by decide) "x" none 256
    false false false (d "h" [.name "h", .name "x"] none 256 false false false false _
      ⟨rfl, rfl⟩)

private theorem seName_inj {i j : Nat} (h : seName i = seName j) : i = j := by
  have at' (k : Nat) := FreshNames.roundTrip "se" (by simp) k
  have h : FreshNames.name "se" i = FreshNames.name "se" j := h
  have := at' i
  rw [h, at' j] at this
  cases this
  rfl

/-- `captured` fails at every callee of cost one, in a scope without functions: `f(f, x)` leaves no room for the
call `se(x)` of the capture. -/
theorem captured_fails (C : Contract) {f : String} (hf : f ≠ callValueName)
    (low : ElabCallHeight.cost f = 1) (x : String) :
    ∃ k, ¬ stmtCost C { funs := [] } (candidateCall none [.name x] (seName k)) <
      callCost C { funs := [] } f [.name f, .name x] := by
  -- At most one index each spells the two callees that are charged less.
  have free : ∃ k, seName k ≠ "address" ∧ seName k ≠ bytesLitName := by
    false_or_by_contra
    rename_i none
    have hit (k : Nat) : seName k = "address" ∨ seName k = bytesLitName :=
      Classical.or_iff_not_imp_left.mpr fun a => Classical.byContradiction fun b => none ⟨k, a, b⟩
    rcases hit 0 with a | a <;> rcases hit 1 with b | b <;> rcases hit 2 with c | c <;>
      first
        | cases seName_inj (a.trans b.symm)
        | cases seName_inj (a.trans c.symm)
        | cases seName_inj (b.trans c.symm)
  obtain ⟨k, address, bytes⟩ := free
  refine ⟨k, ?_⟩
  have := unit_le_reserve (C := C) (seName k) 1
  simp [candidateCall, stmtCost, own, nested, direct, ElabV3.statementCallExprs, RawStmt.exprs,
    charges, charge, root, address, bytes, callCost, weight, weights, callReserve, hf, low] at *
  omega

/-- The laws of `FreshNames` do not exclude the callee's name: exchange it with `se0`. -/
theorem fresh_callValue : ∃ F : FreshNames, @seName F 0 = callValueName := by
  let y := seName 0
  let swap (s : String) := if s = y then callValueName else if s = callValueName then y else s
  have twice (s : String) : swap (swap s) = s := by
    simp only [swap]; split <;> (try split) <;> simp_all
  exact ⟨{
    name := fun b k => swap (FreshNames.name b k)
    parse := fun s => FreshNames.parse (swap s)
    roundTrip := fun b hb k => by rw [twice]; exact FreshNames.roundTrip b hb k }, if_pos rfl⟩

omit [FreshNames] in
/-- The default names never spell it. -/
theorem fresh_default (k : Nat) :
    @seName (.ofPrefixes "se" "sp" "ie" "mv") k ≠ callValueName := by
  intro h
  have := congrArg (·.data.head?) h
  change some 's' = some '#' at this
  cases this

/-- For such names `captured` fails at a parent `#callValue(e, x)` too. -/
theorem captured_fails_callValue (h : Outside sc callValueName false) {k : Nat}
    (clash : seName k = callValueName) (e x : String) :
    ¬ stmtCost C sc (candidateCall none [.name x] (seName k)) <
      callCost C sc callValueName [.name e, .name x] := by
  have address : callValueName ≠ "address" := by decide
  have bytes : callValueName ≠ bytesLitName := by decide
  rw [clash, callCost_outside h]
  simp only [candidateCall, stmtCost, own, nested, direct, ElabV3.statementCallExprs,
    RawStmt.exprs, charges, charge, root, address, bytes, undeclared h, weight, weights,
    callReserve, List.length_cons, List.length_nil, if_true, if_false, or_false,
    Bool.false_eq_true]
  omega

/-! ## The Call arm at every parent outside the scope -/

/-- `elabCallRetCore_agree` without its premise on `callValue`, which a callee of another
name does not reach. -/
private theorem core_agree (rc rc' : ElabRec C) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (t c rn sf : Bool) (hf : f ≠ callValueName)
    (hm : ∀ h ty as, (args = h :: as ∨ (h = .name f ∧ as = args)) →
      Agree sc (rc.fnMemoryDispatch h ty as) (rc'.fnMemoryDispatch h ty as))
    (hd : ∀ ty, Agree sc (rc.fnDispatch f ty args res w rn) (rc'.fnDispatch f ty args res w rn))
    (hin : ∀ sc' body, sc'.top = false → sc'.recs = sc.recs →
      (c = true ∨ ∃ i, sc.funs.findIdx? (·.1 == f) = some i ∧ sc'.funs = sc.funs.take i) →
      Agree sc' (rc.elabStmtsP body) (rc'.elabStmtsP body))
    (hfr : isRecursiveC C f = true → sc.recs.find? (·.name == f) = none →
      ∀ (rf : RecFrame) (sc' : ElabScope) body, rf.name = f → sc'.top = false →
        sc'.recs = rf :: sc.recs → Agree sc' (rc.elabStmtsP body) (rc'.elabStmtsP body)) :
    Agree sc (elabCallRetCore C rc f args res w t c rn sf)
      (elabCallRetCore C rc' f args res w t c rn sf) := by
  have skip : Agree sc (elabCallRetCore C rc f args res w t c rn sf)
      (elabCallRetCore C { rc with callValue := rc'.callValue } f args res w t c rn sf) := by
    have off : (!c && f == callValueName) = false := by simp [hf]
    intro st memo
    unfold elabCallRetCore
    apply read_at
    rw [off]
    rfl
  exact fun st memo => (skip st memo).trans (elabCallRetCore_agree C
    { rc with callValue := rc'.callValue } rc' sc f args res w t c rn sf hm
    (fun _ _ _ => agree_refl _ _) hd hin hfr st memo)

-- As in the modules of these factorizations: do not unfold the parsers.
attribute [local irreducible] fnParts? fnMemoryDispatchWith memoryDispatchPrefix fnDispatchWith
  extDispatchWith internalDispatchPrefix extDispatchPrefix

variable {f : String} {res : Option (Var × PrimTy)} {w : Nat} {t c rn sf : Bool}

/-- The parent's rank, at which its callbacks are cut. -/
private abbrev parentRank (C : Contract) (sc : ElabScope) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (t c rn sf : Bool) : (Nat × Nat × Nat) × Nat :=
  ElabV3.weightedRank C (potential C) (.callRet f args res w t c rn sf) sc

omit [FreshNames] in
private theorem below {s : RawStmt} {sc' : ElabScope} (hsc : sc' = sc ∨ sc' = { sc with top := false })
    (h : stmtCost C sc s < callCost C sc f args) :
    WellFoundedRelation.rel (ElabV3.weightedRank C (potential C) (.stmt s) sc')
      (parentRank C sc f args res w t c rn sf) :=
  weighted_stmt_lt (p := potential C) hsc h

private theorem memory_agree (k : DecodeKnot C)
    (room : Room C args (callCost C sc f args)) (e : RawExpr) (ty : String) (as : List RawExpr)
    (he : args = e :: as ∨ (e = .name f ∧ as = args)) :
    Agree sc ((rec C k).fnMemoryDispatch e ty as)
      ((rec C (cut (ElabV3.weightedRank C (potential C)) (parentRank C sc f args res w t c rn sf)
        k)).fnMemoryDispatch e ty as) := by
  intro st memo
  refine memory_cut C _ _ k sc e ty as st memo fun d st₁ m₁ hp => ?_
  obtain ⟨pre, tag, names, _, cands⟩ := memoryPrefix_out C ⟨_, _, _, _, hp⟩ (Operand args)
    (by rcases he with rfl | ⟨rfl, _⟩
        · exact .inl (by simp)
        · exact .inr ⟨f, rfl⟩)
    (by rcases he with rfl | ⟨_, rfl⟩
        · exact fun a ha => .inl (by simp [ha])
        · exact fun a ha => .inl ha) (fun z => .inr ⟨z, rfl⟩)
  refine ⟨statementsDecrease_of_mem (fun s hs => below (.inl rfl) ?_) _ _,
    fun _ _ _ _ => ⟨below (.inl rfl) ?_, fun _ _ _ _ => trivial⟩⟩
  · rcases List.mem_append.mp hs with hs | hs
    · exact capture room (pre s hs)
    · cases List.mem_singleton.mp hs
      exact destination room _ _
  · refine memoryChain room d.dst tag names cands.1 cands.2 ?_
    split
    · exact .inr rfl
    · exact .inl rfl

private theorem scalar_agree (k : DecodeKnot C)
    (room : Room C args (callCost C sc f args)) (ty : String) :
    Agree sc ((rec C k).fnDispatch f ty args res w rn)
      ((rec C (cut (ElabV3.weightedRank C (potential C)) (parentRank C sc f args res w t c rn sf)
        k)).fnDispatch f ty args res w rn) := by
  intro st memo
  have name (z : String) : Operand args (.name z) := .inr ⟨z, rfl⟩
  cases parts : fnParts? ty with
  | none =>
    change fnDispatchWith C _ f ty args res w rn sc st memo =
      fnDispatchWith C _ f ty args res w rn sc st memo
    unfold fnDispatchWith
    rw [parts]
  | some row =>
    obtain ⟨ps, rs, _ | _⟩ := row
    · refine internal_cut C _ _ k sc f ty ps rs args res w rn st memo parts
        fun cands pre tag as Γ₀ st₁ m₁ ho => ?_
      have hs := internalDispatchPrefix_bounds C sc f ty ps rs args res w rn _ ⟨_, _, _, _, ho⟩
      have hp := shape_captures hs.1 (Operand args) (name f) (fun _ => .inl) name
      have hc := internalPrefix_candidates C ⟨_, _, _, _, ho⟩
      exact ⟨statementsDecrease_of_mem (fun s h =>
          below (.inr rfl) (capture room (hp.1 s h))) _ _,
        fun _ _ _ _ _ _ _ _ => loopGuard_of_mem (fun cand h _ _ _ _ _ _ _ =>
          below (.inr rfl) (candidate room res (hc.2 cand h) hs.2.1)) _ _ _⟩
    · refine external_cut C _ _ k sc f ty ps rs args res w rn st memo parts
        fun pre disp Γ st₁ m₁ ho => ?_
      obtain ⟨hp, r, sl, as, n, s, rfl, ha, _, hn, chain⟩ := extPrefix_out C ⟨_, _, _, _, ho⟩
      refine statementsDecrease_of_mem (fun s hs => below (.inr rfl) ?_) _ _
      rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨T, y, e, rfl, rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | he⟩ := hp s hs
        · exact address room f T y
        · exact selector room f a T y
        · exact receiver room a T y
        · exact capture room ⟨e, T, y, .inl he, .inl rfl⟩
      · cases List.mem_singleton.mp hs
        exact selectorChain room ha hn chain

/-- **The Call arm at every parent that is `Outside`**, at any knot: the cut below the
parent's rank keeps its result, at `#callValue` for fresh names that never spell it. Unlike
`reached_callValue` this covers the other callees too, since it asks the two clauses of the function-value dispatch only at `#callValue`, where
`elabCallRetCore` selects it. -/
theorem call_cut_agree_outside (k : DecodeKnot C) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (t c rn sf : Bool) (h : Outside sc f c)
    (fresh : f = callValueName → ∀ k, seName k ≠ callValueName) :
    Agree sc (knotF C k (.callRet f args res w t c rn sf))
      (knotF C (cut (ElabV3.weightedRank C (potential C))
        (ElabV3.weightedRank C (potential C) (.callRet f args res w t c rn sf) sc) k)
        (.callRet f args res w t c rn sf)) := by
  by_cases hf : f = callValueName
  · subst hf
    exact call_cut_agree C _ k sc _ args res w t c rn sf
      (reached_callValue (fresh rfl) args res w t c rn sf sc h)
  have room := room_outside (C := C) h args
  apply elabCallRetWith_agree
  apply core_agree _ _ f args res w t c rn sf hf
  · exact memory_agree k room
  · exact scalar_agree k room
  · intro sc' body ht hr hs
    exact callBody_cut_agree C _ k sc sc' body f args res w t c rn sf ht (.inl ⟨hr, hs⟩)
  · intro hrec hnone rf sc' body hn ht hr
    exact callBody_cut_agree C _ k sc sc' body f args res w t c rn sf ht
      (.inr ⟨hrec, hnone, rf, hn, hr⟩)

/-- **The Call arm's cut agreement at the parents that are `Outside`**, in the form of
`DeclaredCallValue`: at every callee that no function in scope declares, `#callValue`
included. It takes the place of the hypothesis `dispatch`, which is false at the landed
potential (`dispatch_fails`). -/
def OutsideAgree {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (C : Contract)
    (p : Call → ElabScope → α) : Prop :=
  ∀ f args res w t rn sf sc, sc.funs.all (·.1 != f) = true →
    Agree sc (knotF C (knotWith (ElabV3.weightedRank C p) C)
        (.callRet f args res w t false rn sf))
      (knotF C (cut (ElabV3.weightedRank C p)
        (ElabV3.weightedRank C p (.callRet f args res w t false rn sf) sc)
        (knotWith (ElabV3.weightedRank C p) C)) (.callRet f args res w t false rn sf))

/-- `OutsideAgree` at the landed potential, for fresh names that never spell `#callValue`.
For a `FreshNames` with such a name (`fresh_callValue`) it stays open. -/
theorem outsideAgree (fresh : ∀ k, seName k ≠ callValueName) : OutsideAgree C (potential C) :=
  fun f args res w t rn sf _ h =>
    call_cut_agree_outside _ f args res w t false rn sf ⟨rfl, h⟩ fun _ => fresh

section General
open ElabAgree.HoistConditional ElabAgree.HoistBuiltinDecreases
variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → α}

/-- `RankOpen.stable_guarded` for any potential, with `OutsideAgree` in place of `dispatch`. -/
theorem stable_of_outsideAgree (o : RankOpen C R p) (trans : Transitive α)
    (outside : OutsideAgree C p) (declared : DeclaredCallValue C p) :
    Stable (ElabV3.weightedRank C p) (knotF C) (knotWith (ElabV3.weightedRank C p) C) :=
  stableOfArms C _
    (fun e sc => funext fun st => funext fun memo => hoist_cut_agreement _ _ e sc st memo
      (hoistEntryBelow trans o.bounds o.early o.outputs o.routes e sc st memo))
    (StmtArmConditional.stmtArm C p o.stmt)
    fun f args res w t c rn sf sc => funext fun st => funext fun memo => Eq.symm <|
      if d : CallArm.Dispatches sc f c then by
        obtain ⟨rfl, d⟩ := d
        cases all : sc.funs.all (·.1 != f) with
        | true => exact outside f args res w t rn sf sc all st memo
        | false =>
          obtain rfl : f = callValueName := d.resolve_right (by simp [all])
          exact declared args res w t rn sf sc all st memo
      else CallArm.call_cut_agreeV2 C p _ sc f args res w t c rn sf (fun hd => absurd hd d) st memo

omit [FreshNames] in
/-- **The public goal conditionally**, as `elabKernelTotal_of_open_guarded` for any potential,
with `OutsideAgree` in place of `dispatch`. No hypothesis is proved here. They range over
every `FreshNames`, while `outsideAgree` gives `outside` at the landed potential only under
`fresh`: the case where a fresh name is `#callValue` is open. -/
theorem elabKernelTotal_of_outsideAgree (trans : Transitive α)
    (p : Contract → Call → ElabScope → α)
    (R : ∀ [FreshNames], Contract → RawExpr → RawExpr → Prop)
    (parts : ∀ [FreshNames] (C : Contract), RankOpen C (R C) (p C))
    (outside : ∀ [FreshNames] (C : Contract), OutsideAgree C (p C))
    (declared : ∀ [FreshNames] (C : Contract), DeclaredCallValue C (p C))
    (record : ∀ [FreshNames] (C : Contract),
      elabRec C () = elabRecV2 (ElabV3.weightedRank C (p C)) C ())
    (call : ∀ [FreshNames] (C : Contract) f args res resW targets ctor resNew selfFrame,
      elabCallRet C f args res resW targets ctor resNew selfFrame =
        elabCallRetV2 (ElabV3.weightedRank C (p C)) C
          f args res resW targets ctor resNew selfFrame) :
    Goals.elabKernelTotal :=
  kernelTotalOfMeasured (fun C => ElabV3.weightedRank C (p C))
    (fun C => stable_of_outsideAgree (parts C) trans (outside C) (declared C)) record call

end General

/-- info: 'Solidity.ElabKnotLaws.RankClosed.reached_callValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reached_callValue

/-- info: 'Solidity.ElabKnotLaws.RankClosed.dispatch_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatch_fails

/-- info: 'Solidity.ElabKnotLaws.RankClosed.outsideAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outsideAgree

/-- info: 'Solidity.ElabKnotLaws.RankClosed.elabKernelTotal_of_outsideAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms elabKernelTotal_of_outsideAgree

end Solidity.ElabKnotLaws.RankClosed
