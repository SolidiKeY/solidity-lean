import Solidity.Correctness.Elab.KnotStable.RankClosed.BuiltinCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.DeclaredCallValueCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.PassCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementStructural
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailLexLift

/-!
# One leading count of calls for the final rank

`leading` is the first component of `pair (pair leading payment) (potential C)`. It counts, on
one path (`OutputCodings.count`), the calls of `CallCodings.coders` at the charge `lead sc`: the
encoders, the decoders, `ecrecover` and `erc7201` cost one, and a name that `sc` declares is free.

`abi.decode` and `#sliceDecode` are charged together: the second requests the first, and opening
a raw slice can write the second for the first (`SliceCodings.decode_eq`, under `RawOpens` and the
evaluated `DecodeArm`). So where `sc` declares one of the two, both are free, and `#abiDecode` is
free where `sc` declares `#sliceDecode`. No charge can do better for `abi.decode` there
(`decode_free`). No source program declares such a name, but the raw scopes of the count files
admit it; in them a call of `abi.decode` or `#abiDecode` pays for no strict drop.

A statement is valued by `LoopCodings.peak`, as `StatementCodings.Reads` asks. Bounds of
`EncoderCodings.stmtCount` carry over (`peak_le_stmtCount`).

* `lead_silent`, `outputs`: zero on silent names, so hoisting raises nothing.
* `slice_charges`, `slice_noRise`: the slice conditions. `SliceCodings.RawOpens` stays a hypothesis.
* `encoder_charges`, `encoder_statements`: a strict drop at an undeclared encoder.
* `tail_le`: the call tail. `try_conditions`: what the `try`, push and loop files ask
  (`TryPushCodings.push_bounds`, `PassCodings.count_loop_step`); `try_bounds` is the `try` route.
* `reads`, `statement_conditions`, `passes_keep`: what the statement fields ask. A `≤` gives
  `StatementLexLift.Stays` (`stays_nat_iff`), which `LoopPayment.middle_stays` and the pair take.
* `uncounted_iff`, `call_noRise`, `callValue_noRise`: the dispatches; that no generated name is
  charged stays a hypothesis, which the default names meet (`uncounted_default`).
* `recover`, `slot`, `builtin_charges`: where `sc` does not declare `ecrecover` or `erc7201`, their
  requests do not raise the count. It can tie, and then a later component has to drop. Where `sc`
  declares the name and not `abi.encode` the charges fail (`declared_fails`), at every charge that
  is free on declared names and not on `abi.encode` (`free_fails`).
* `bounds_fail`: so with `leading` in front `RankOpen.bounds`, which asks for `ecrecover` in
  every scope, is false, and `RankOpen.early` for `erc7201`. The scoped-entry route treats both.
* `landed_fail`: each of four landed charges misses a condition, and so does the combined one.
* `discarded_raises`: open for the statement route. Production hoists a discarded encoder call
  as an expression, and the statement is valued below that expression.

`et3r-rank-closed-builtin-routes`, `et3r-rank-closed-stmt` and `et3r-rank-open-discharge` use this
component. Nothing here proves `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.LeadingCount
open Semantics ElabV2 ElabAgree ElabAgree.HoistBuiltinDecreases
  ElabAgree.CallDispatchConditional RankPotential
open ElabV3 (statementCallExprs exprPotential exprPotentials argument_le potentials_le)
open OutputCodings (count callWeights codingCost Silent)
open CallCodings (coders coding)
open DeclaredCallValueCodings (namedTarget capturedCall)
open EncoderCodings (stmtCount)
open LoopCodings (peak peaks most most_le peak_le peaks_le)
open TryPushCodings (asked)
open StatementLexLift (pair)

/-! ## The charge -/

/-- The names whose declaration also frees `f`: the decoders that request one another. -/
def shares (f : String) : List String :=
  if f = "#sliceDecode" then ["abi.decode"]
  else if f = "abi.decode" ∨ f = abiDecodeName then ["#sliceDecode"] else []

/-- The names that count in `sc`. -/
def counted (sc : ElabScope) (f : String) : Bool :=
  coding sc f && (shares f).all (coding sc)

/-- **The charge**: one for a name of `coders` where `sc` declares neither it nor a partner. -/
def lead (sc : ElabScope) (f : String) : Nat := (counted sc f).toNat

/-- **The leading component**: the largest count of charged calls on one path. -/
def leading (i : Call) (sc : ElabScope) : Nat := asked (count (lead sc)) i

variable {sc : ElabScope} {f : String} {R : RawExpr → RawExpr → Prop} {C : Contract}

theorem lead_zero_iff : lead sc f = 0 ↔ counted sc f = false := by
  unfold lead; cases counted sc f <;> decide

theorem lead_uncoded (h : coding sc f = false) : lead sc f = 0 := by
  rw [lead_zero_iff, counted, h, Bool.false_and]

theorem lead_other (h : f ∉ coders) : lead sc f = 0 := lead_uncoded (by
  rw [coding, Bool.eq_false_iff.mpr (h <| List.contains_iff_mem.mp ·), Bool.false_and])

/-- **Every declared name is free.** -/
theorem lead_declared (h : sc.funs.any (·.1 == f) = true) : lead sc f = 0 := lead_uncoded (by
  rw [coding, show sc.funs.all (·.1 != f) = false by simpa using h, Bool.and_false])

/-- An undeclared name of `coders` costs one, unless it is a decoder with a declared partner. -/
theorem lead_one (h : f ∈ coders) (builtin : sc.funs.all (·.1 != f) = true)
    (partners : (shares f).all (coding sc) = true) : lead sc f = 1 := by
  rw [lead, counted, coding, List.contains_iff_mem.mpr h, builtin, partners]; rfl

/-- The seven encoders have no partner. -/
theorem lead_encoder (h : encodeBuiltin f = true) (builtin : sc.funs.all (·.1 != f) = true) :
    lead sc f = 1 := by
  have table : ∀ f ∈ ["abi.encode", "abi.encodePacked", "string.concat", "bytes.concat",
      "abi.encodeWithSelector", "abi.encodeWithSignature", "abi.encodeCall"],
      f ∈ coders ∧ shares f = [] := by decide
  have := table f (List.contains_iff_mem.mp h)
  exact lead_one this.1 builtin (by rw [this.2]; rfl)

/-- **Zero on the silent names.** -/
theorem lead_silent (sc : ElabScope) (f : String) (h : Silent f) : lead sc f = 0 := by
  rcases h with h | rfl | h
  · exact lead_other (PassCodings.coding_unwritten (.primitive (.inr (.inl h))))
  · exact lead_other (by decide)
  · exact lead_other (PassCodings.coding_unwritten (.primitive (.inl h)))

/-- **What hoisting returns counts no more**, at every measured knot. -/
theorem outputs [FreshNames] {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : Call → ElabScope → α) (C : Contract) :
    OutputsWithin (fun e a => (∀ sc, count (lead sc) a ≤ count (lead sc) e) ∧ Within C e a)
      (knotWith μ C) := SliceCodings.outputsWithin_count μ C lead_silent

/-! ## The two statement measures -/

/-- **`peak` is at most `TailCodings.statement`**, which also values a call statement's call. -/
theorem peak_le_statement (g : RawExpr → Nat) (s : RawStmt) :
    peak g s ≤ TailCodings.statement g s :=
  have low := TailCodings.statement_le.mp (Nat.le_refl (TailCodings.statement g s))
  peak_le.mpr ⟨fun e he => low.1 e (by
    unfold statementCallExprs; split <;> first | exact he | exact .tail _ he),
    fun b hb => peaks_le.mpr fun t ht => Nat.le_trans (peak_le_statement g t) (low.2 b hb t ht)⟩
termination_by stmtCost { vars := [] } { funs := [] } s
decreasing_by exact stmtCost_child hb ht

/-- **A bound of a statement by `stmtCount` holds for `leading`.** -/
theorem peak_le_stmtCount (u : String → Nat) (s : RawStmt) : peak (count u) s ≤ stmtCount u s :=
  peak_le_statement _ s

/-! ## Slices -/

/-- `abi.decode` and `#sliceDecode` cost the same in every scope. -/
theorem decode_same (sc : ElabScope) : lead sc "#sliceDecode" = lead sc "abi.decode" := by
  simp only [lead, counted, show shares "#sliceDecode" = ["abi.decode"] from rfl, List.all_nil,
    show shares "abi.decode" = ["#sliceDecode"] from rfl, List.all_cons, Bool.and_true]
  rw [Bool.and_comm]

/-- **The slice charges hold in every scope.** -/
theorem slice_charges (sc : ElabScope) : SliceCodings.Charges (lead sc) where
  element := by rw [lead_other (f := "#sliceIndex") (by decide)]; exact Nat.zero_le _
  decode := by rw [lead_other (f := sliceViewName) (by decide), decode_same]; exact Nat.le_refl _

/-- **The slice requests and statements do not rise**, given `RawOpens` in every scope. -/
theorem slice_noRise (raw : ∀ sc, SliceCodings.RawOpens (lead sc))
    (out : ∀ e a, R e a → ∀ sc, count (lead sc) a ≤ count (lead sc) e) :
    LexLift.NoRise (SliceRequest R) (SliceGenerated R) leading where
  request sc _ _ := SliceCodings.request_count (slice_charges sc) fun e a h => out e a h sc
  statement sc _ s h := Nat.le_trans (peak_le_stmtCount _ s)
    (SliceCodings.statement_count (raw sc) (fun e a h => out e a h sc) h)

/-! ## Encoders -/

/-- **The encoder charges hold at every encoder that `sc` does not declare.** -/
theorem encoder_charges (h : encodeBuiltin f = true) (builtin : sc.funs.all (·.1 != f) = true) :
    EncoderCodings.Charges (lead sc) f :=
  ⟨lead_other (by decide), lead_other (by decide), lead_encoder h builtin ▸ Nat.one_pos⟩

/-- **Every statement that an undeclared encoder writes is below its call in any rank that
`leading` leads**, at a knot whose outputs do not raise the count. -/
theorem encoder_statements [FreshNames] {p q : Call → ElabScope → Nat} {k : DecodeKnot C}
    {args : List RawExpr}
    (out : OutputsWithin (fun e a => count (lead sc) a ≤ count (lead sc) e) k)
    (h : encodeBuiltin f = true) (builtin : sc.funs.all (·.1 != f) = true) :
    EncoderCodings.StatementsBelow (ElabV3.weightedRank C (pair (pair leading p) q))
      (ElabV3.weightedRank C (pair (pair leading p) q) (.hoist (.call f args)) sc) k f args sc :=
  EncoderCodings.statements_drop out (encoder_charges h builtin) fun s low =>
    lowerV2_stmt (Prod.Lex.left _ _ (Prod.Lex.left _ _
      (Nat.lt_of_le_of_lt (peak_le_stmtCount _ s) low)))

/-! ## Tail, `try` and push -/

/-- **The conditions of the `try` and push files hold in every scope.** -/
theorem try_conditions (sc : ElabScope) : TryPushCodings.Conditions (count (lead sc)) :=
  PassCodings.coding_conditions fun _ => lead_other

private theorem most_exprs (u : String → Nat) (es : List RawExpr) :
    most (count u) es = exprPotentials (callWeights u) es := by
  induction es <;> simp_all [most, exprPotentials, count]

private theorem names_zero (u : String → Nat) {as : List RawExpr} (h : DispatchNames as) :
    exprPotentials (callWeights u) as = 0 :=
  Nat.le_zero.mp (potentials_le _ _ _ fun e he => by obtain ⟨_, rfl⟩ := h e he; exact Nat.le_refl 0)

private theorem operand_le {u : String → Nat} {m : Nat} {e : RawExpr} {args : List RawExpr}
    (h : (∃ z, e = .name z) ∨ e ∈ args) (parent : exprPotentials (callWeights u) args ≤ m) :
    count u e ≤ m := by
  rcases h with ⟨z, rfl⟩ | h
  · exact Nat.zero_le _
  · exact Nat.le_trans (argument_le _ h) parent

/-- A memory dispatch counts no more than the operands. -/
private theorem chain_le {m : Nat} {tag : RawExpr} {dst : String} {as args : List RawExpr}
    {fail : RawStmt} {cands : List (String × Nat)} (ht : (∃ z, tag = .name z) ∨ tag ∈ args)
    (parent : exprPotentials (callWeights (lead sc)) args ≤ m) (hn : DispatchNames as)
    (hc : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true)
    (hf : fail = .revert ∨ fail = CallArm.panicRevert) :
    peak (count (lead sc)) (CallArm.memoryChain tag dst as fail cands) ≤ m :=
  Nat.le_trans (peak_le_stmtCount _ _) (DeclaredCallValueCodings.memoryChain_le
    (operand_le ht parent) hn (fun c h => by rw [lead_declared (hc c h)]; exact Nat.zero_le _)
    (by rw [lead_other (f := bytesLitName) (by decide)]; exact Nat.zero_le _) hf)

open TailLexLift in
/-- **No request of the call tail rises**, at any contract and scope. -/
theorem tail_le [FreshNames] (out : ∀ e a, R e a → ∀ sc, count (lead sc) a ≤ count (lead sc) e)
    {args : List RawExpr} {i : Call} (r : TailRequest C R sc f args i) :
    leading i sc ≤ leading (.hoist (.call f args)) sc := by
  have c := try_conditions sc
  have sub := fun e a h => out e a h sc
  have top : ∀ f args, exprPotentials (callWeights (lead sc)) args ≤
      count (lead sc) (.call f args) := fun f args => Nat.le_add_left _ _
  have asks {a : RawExpr} {i : Call} (h : HoistCallTailDecreases.Requests C R a i) :
      leading i sc ≤ count (lead sc) a := TryPushCodings.requests_le c sub h
  have callee {f args h rest} (v : HoistCallTailDecreases.ValueCall C sc f args h rest)
      {e : RawExpr} (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) :
      (∃ z, e = .name z) ∨ e ∈ args := by
    rcases v.callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases he with rfl | he | he <;> simp_all
  cases r with
  | conversion _ _ h => exact Nat.le_trans (asks h) (operand_le (.inr (.head _)) (top _ _))
  | argument _ _ ha h => exact Nat.le_trans (asks h) (operand_le (.inr ha) (top _ _))
  | lateCopy | valueResult => first | exact Nat.zero_le _ | exact c.part (.call f args)
  | declaredResult _ _ _ prepared _ _ =>
    refine most_le.mpr fun b hb => ?_
    rcases prepared b hb with hb | ⟨a, ha, ⟨x, rfl⟩ | h⟩
    · exact operand_le (.inr hb) (top _ _)
    · exact Nat.zero_le _
    · exact Nat.le_trans (sub _ _ h) (operand_le (.inr ha) (top _ _))
  | structCapture y _ _ _ hm =>
    have := operand_le (.inr (List.of_mem_zip hm).2) (top f args)
    unfold ElabV3.StructLiterals.capture
    split <;> exact Nat.max_le.mpr ⟨this, Nat.zero_le _⟩
  | structWrite _ hv hs =>
    simp only [ElabV3.StructLiterals.writes, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨m, a⟩, hm, rfl⟩
    · exact Nat.zero_le _
    have ha := (List.of_mem_zip hm).2
    refine Nat.max_le.mpr ⟨Nat.zero_le _, Nat.max_le.mpr ⟨operand_le ?_ (top _ _), Nat.zero_le _⟩⟩
    exact hv.elim (fun h => .inr (h.2 ▸ ha)) fun ⟨_, ys, e⟩ => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp (e ▸ ha); exact .inl ⟨y, rfl⟩
  | base _ h =>
    exact Nat.le_trans (Nat.le_trans (asks h) (c.mem (e := .field _ "push") (.head _)))
      (operand_le (.inr (.head _)) (top _ _))
  | push T x _ h =>
    exact Nat.max_le.mpr ⟨Nat.le_trans (sub _ _ h) (Nat.le_trans
      (c.mem (e := .field _ "push") (.head _)) (operand_le (.inr (.head _)) (top _ _))),
      Nat.zero_le _⟩
  | @redirect g rest _ known =>
    refine Nat.le_trans ?_ (top _ _)
    change count (lead sc) (.call g rest) ≤ _
    rw [namedTarget, lead_declared known, Nat.zero_add]
    exact Nat.le_max_right _ _
  | dispatchCapture v he hs =>
    have := operand_le (callee v he) (top f args)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;>
      first | exact Nat.zero_le _ | exact Nat.max_le.mpr ⟨this, Nat.zero_le _⟩
  | dispatchTree dst v ht _ _ known =>
    exact chain_le (callee v ht) (top f args)
      (fun a ha => have ⟨y, _, h⟩ := List.mem_map.mp ha; ⟨y, h.symm⟩) known (by split <;> simp)

/-! ## Statements and loops -/

/-- **`leading` reads the count at statements and expressions**, and no reader changes it. -/
theorem reads : StatementCodings.Reads leading fun sc => count (lead sc) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- **The conditions of the statement fields hold in every scope.** -/
theorem statement_conditions (sc : ElabScope) : StatementCodings.Conditions (count (lead sc)) :=
  StatementCodings.count_conditions _

section Fresh
variable [FreshNames]

/-- **The passes raise nothing**: the hypothesis of the fields `own`, `clause` and `reason`. -/
theorem passes_keep (C : Contract) (sc : ElabScope) (Γ : ECtx) (s : RawStmt) :
    StatementCodings.PassesKeep C (count (lead sc)) sc Γ s := fun _ prep =>
  Nat.le_trans (TryPushCodings.prepared_le (try_conditions sc) prep)
    (most_le.mpr (peak_le.mp (Nat.le_refl _)).1)

/-- **Every field of `TryBounds`**, at the bound "at most the statement". -/
theorem try_bounds (out : ∀ e a, R e a → ∀ sc, count (lead sc) a ≤ count (lead sc) e)
    (e f args rets ok err code pnc other sc) :
    TryDecreases.TryBounds C R (fun i _ => leading i sc) e f args rets ok err code pnc other sc
      (leading (.stmt (.tryCall e f args rets ok err code pnc other)) sc + 1) :=
  TryPushCodings.try_bounds (try_conditions sc) (fun e a h => out e a h sc) ..

/-! ## Dispatches -/

/-- **`Uncounted` holds in every scope if no generated name is charged.** -/
theorem uncounted_iff : CallCodings.Uncounted counted sc ↔
    ∀ k, counted sc (CallArm.seName k) = false :=
  ⟨(·.generated), fun h => ⟨fun _ hg => lead_zero_iff.mp (lead_declared hg), h,
    lead_zero_iff.mp (lead_other (by decide)), fun _ => lead_zero_iff.mp (lead_other (by decide))⟩⟩

omit [FreshNames] in
/-- The default names are not charged, in any scope. -/
theorem uncounted_default :
    @CallCodings.Uncounted (.ofPrefixes "se" "sp" "ie" "mv") counted sc := by
  refine (@uncounted_iff sc (.ofPrefixes "se" "sp" "ie" "mv")).mpr fun k => ?_
  rw [counted, (@CallCodings.coding_default sc).generated k, Bool.false_and]

variable {args : List RawExpr} {res : Option (Var × PrimTy)} {w m : Nat} {rn : Bool}

private theorem candidate_le {u : String → Nat} {as : List RawExpr} {g : String} (free : u g = 0)
    (h : exprPotentials (callWeights u) as ≤ m) :
    peak (count u) (candidateCall res as g) ≤ m := by
  refine Nat.le_trans (peak_le_stmtCount _ _) ?_
  rwa [capturedCall, namedTarget, free, Nat.zero_add]

omit [FreshNames] in
private theorem extCall_le {u : String → Nat} {r : RawExpr} {g : String} {as : List RawExpr}
    {s : RawStmt} (h : CallArm.GeneratedExtCall r g as s) (hr : count u r ≤ m)
    (ha : ∀ a ∈ as, count u a ≤ m) : peak (count u) s ≤ m := by
  have := most_le.mpr ha
  cases h <;> simp only [peak, peaks, RawStmt.exprs, most, Nat.max_le, hr, this] <;>
    simp [count, exprPotential, callWeights]

/-- **No dispatch rises above a parent that has the arguments**, such as `.callRet f args …`. -/
theorem call_noRise (C : Contract) (names : CallCodings.Uncounted counted sc)
    (parent : exprPotentials (callWeights (lead sc)) args ≤ m) :
    CallLexLift.NoRise C leading sc f args res w rn m where
  capture e he T y :=
    have held := Nat.max_le.mpr ⟨operand_le (u := lead sc) (Or.symm he) parent, Nat.zero_le _⟩
    ⟨held, held, held⟩
  destination _ _ := Nat.zero_le _
  memoryChain tag dst as cands ht hn _ _ hc :=
    chain_le (Or.symm ht) parent hn hc (by unfold CallArm.memoryFail; split <;> simp)
  named g as h := by
    subst h
    exact Nat.le_trans (Nat.le_of_eq (most_exprs _ as)) (Nat.le_trans (Nat.le_max_right _ _) parent)
  captured _ e as k h := by
    subst h
    exact candidate_le (lead_zero_iff.mpr (names.generated k))
      (Nat.le_trans (Nat.le_max_right _ _) parent)
  member _ r r' g as s h hr hs := by
    subst h
    exact Nat.le_trans (peak_le_stmtCount _ s) (DeclaredCallValueCodings.member_le parent hr hs)
  candidate _ g as hg hn _ := candidate_le (lead_declared hg) (names_zero _ hn ▸ Nat.zero_le _)
  address _ _ _ := Nat.zero_le _
  selector _ _ _ _ := Nat.zero_le _
  receiver _ T y x := by
    change max (count (lead sc) (.call "address" [.name x])) 0 ≤ m
    rw [namedTarget, lead_other (by decide)]; exact Nat.zero_le _
  selectorChain _ r sl as k s ha _ hk hs := by
    clear hk
    have low : ∀ a ∈ as, count (lead sc) a ≤ m := fun a h => operand_le (Or.symm (ha a h)) parent
    change peak (count (lead sc)) s ≤ m
    induction hs with
    | other h => exact extCall_le h (Nat.zero_le _) (List.forall_mem_cons.mpr ⟨Nat.zero_le _, low⟩)
    | test _ _ _ h ih =>
      have := extCall_le h (Nat.zero_le _) low
      simp only [peak, peaks, Nat.max_zero, Nat.max_le]; exact ⟨Nat.zero_le _, this, ih⟩

/-- **The dispatches of a declared `#callValue` do not rise** above the operands. -/
theorem callValue_noRise {h : RawExpr} {rest : List RawExpr}
    (names : CallCodings.Uncounted counted sc)
    (parent : exprPotentials (callWeights (lead sc)) (h :: rest) ≤ m) :
    LexLift.CallValueNoRise C leading sc h rest res w rn m where
  named g _ := Nat.lt_succ_of_le <| Nat.le_trans (Nat.le_of_eq (most_exprs _ rest))
    (Nat.le_trans (Nat.le_max_right _ _) parent)
  callee _ _ := Nat.succ_le_succ (Nat.max_le.2 ⟨operand_le (.inr (.head _)) parent, Nat.zero_le _⟩)
  captured k := Nat.lt_succ_of_le <| candidate_le (lead_zero_iff.mpr (names.generated k))
    (Nat.le_trans (Nat.le_max_right _ _) parent)
  member r r' g s hh hr hs := Nat.lt_succ_of_le <| Nat.le_trans (peak_le_stmtCount _ s)
    (DeclaredCallValueCodings.member_le (by simpa only [hh] using parent) hr hs)
  capture _ s hs := Nat.lt_succ_of_le <| Nat.le_trans (peak_le_stmtCount _ s)
    (DeclaredCallValueCodings.capture_le parent hs)
  destination _ _ _ := Nat.succ_pos _
  memoryChain _ tag dst as cands fail ht hn _ _ hc hf :=
    Nat.lt_succ_of_le (chain_le (Or.symm ht) parent hn hc hf)

end Fresh

/-! ## Built-ins that request others -/

private theorem lead_le_one (sc : ElabScope) (f : String) : lead sc f ≤ 1 := Bool.toNat_le _

/-- **`BuiltinCodings.Charges.recover`** where `sc` does not declare `ecrecover`. -/
theorem recover (h : sc.funs.all (·.1 != "ecrecover") = true) :
    lead sc "abi.encode" ≤ lead sc "ecrecover" := by
  rw [lead_one (by decide) h rfl]; exact lead_le_one _ _

/-- **`BuiltinCodings.Charges.slot`** where `sc` does not declare `erc7201`. -/
theorem slot (h : sc.funs.all (·.1 != "erc7201") = true) :
    2 * lead sc "uint256" + 2 * lead sc "keccak256" + lead sc "abi.encode" ≤ lead sc "erc7201" := by
  rw [lead_one (f := "erc7201") (by decide) h rfl, lead_other (f := "uint256") (by decide),
    lead_other (f := "keccak256") (by decide)]
  have := lead_le_one sc "abi.encode"; omega

/-- **All the built-in charges** in a scope that declares neither name. -/
theorem builtin_charges (h : sc.funs.all (·.1 != "ecrecover") = true)
    (h' : sc.funs.all (·.1 != "erc7201") = true) : BuiltinCodings.Charges (lead sc) :=
  ⟨lead_other (by decide), fun _ _ => lead_other (PassCodings.coding_unwritten (.type _ _)),
    recover h, slot h'⟩

/-- One declared function of this name. -/
def declares (f : String) : ElabScope := { funs := [(f, { params := [], body := [] })] }

/-- **`recover` fails** where the scope declares `ecrecover` and not `abi.encode`, **and `slot`
fails** where it declares `erc7201` and not `abi.encode`. -/
theorem declared_fails : ¬ BuiltinCodings.Charges (lead (declares "ecrecover")) ∧
    ¬ BuiltinCodings.Charges (lead (declares "erc7201")) :=
  ⟨fun h => absurd h.recover (by decide), fun h => absurd h.slot (by decide)⟩

/-- **No charge that is free on declared names meets `BuiltinCodings.Charges`** where the scope
declares `ecrecover` or `erc7201` and `abi.encode` is charged. -/
theorem free_fails {u : String → Nat} (free : ∀ g, sc.funs.any (·.1 == g) = true → u g = 0)
    (declared : sc.funs.any (·.1 == "ecrecover") = true ∨ sc.funs.any (·.1 == "erc7201") = true)
    (charged : 0 < u "abi.encode") : ¬ BuiltinCodings.Charges u := fun h => by
  have := h.recover; have := h.slot; rcases declared with h | h <;> have := free _ h <;> omega

/-- A call of a higher leading count is not lower, whatever follows the count. -/
private theorem not_lower {p q : Call → ElabScope → Nat} {i j : Call}
    (rise : leading i sc < leading j sc) : ¬ WellFoundedRelation.rel
      (pair (pair leading p) q j sc) (pair (pair leading p) q i sc) := fun low => by
  rcases StatementLexLift.rel_iff.mp low with h | ⟨h, _⟩
  · exact (StatementLexLift.rel_iff.mp h).elim (Nat.lt_asymm rise) fun h => Nat.ne_of_gt rise h.1
  · exact Nat.ne_of_gt rise (congrArg Prod.fst h)

/-- **`RankOpen.bounds` (at `ecrecover`) and `.early` (at `erc7201`) fail with `leading` first.** -/
theorem bounds_fail {p q : Call → ElabScope → Nat} :
    ¬ BuiltinBoundsV2 (MemberRequest C) (Generated R) (pair (pair leading p) q) ∧
    ¬ BuiltinBoundsV2 EarlyRequest (EarlyGenerated R) (pair (pair leading p) q) :=
  ⟨fun B => not_lower (by decide) (B.request (declares "ecrecover") _ _ (.ecrecover [])),
    fun B => not_lower (by decide) (B.request (declares "erc7201") _ _ (.erc7201 (.name "x")))⟩

/-! ## What other charges miss -/

/-- **`abi.decode` cannot stay charged wherever it is undeclared**: where the scope declares
`#sliceDecode`, a charge free on declared names that meets the slice charges leaves it free. -/
theorem decode_free {u : String → Nat} (free : ∀ g, sc.funs.any (·.1 == g) = true → u g = 0)
    (declared : sc.funs.any (·.1 == "#sliceDecode") = true) (h : SliceCodings.Charges u) :
    u "abi.decode" = 0 := by
  have := h.decode; have := free _ declared; omega

/-- **Each of these landed charges misses a condition.** `codingCost` and its `settled` fail the
built-in charges where nothing is declared; `reserve` charges a declared `ecrecover`; `codingIn`,
free on declared names, fails the slice charges where `#sliceDecode` is declared; and with the
decoder `settled` it charges that declared name. -/
theorem landed_fail :
    ¬ BuiltinCodings.Charges (codingCost { funs := [] }) ∧
    ¬ BuiltinCodings.Charges (SliceCodings.settled (codingCost { funs := [] })) ∧
    BuiltinCodings.reserve (codingCost (declares "ecrecover")) "ecrecover" = 1 ∧
    ¬ SliceCodings.Charges (PassCodings.codingIn (declares "#sliceDecode")) ∧
    SliceCodings.settled (PassCodings.codingIn (declares "#sliceDecode")) "#sliceDecode" = 1 :=
  ⟨fun h => absurd h.recover (by decide), fun h => absurd h.recover (by decide), by decide,
    fun h => absurd h.decode (by decide), by decide⟩

/-- **Open for the statement route.** Production hoists a discarded `abi.encode();` as an
expression, whose count is one; the statement has `peak` zero. `StmtBounds` does not ask this. -/
theorem discarded_raises : leading (.stmt (.call (.name "abi.encode") [])) { funs := [] } <
    leading (.hoist (.call "abi.encode" [])) { funs := [] } := by decide

/-! ## The conditions together -/

/-- **The conditions of the count files on one component together**, in every scope; the dispatches
are `call_noRise` and `callValue_noRise`. -/
structure Component [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) : Prop where
  silent : ∀ sc f, Silent f → lead sc f = 0
  decoders : ∀ sc, SliceCodings.Charges (lead sc)
  slices : LexLift.NoRise (SliceRequest R) (SliceGenerated R) leading
  encoders : ∀ sc f, encodeBuiltin f = true → sc.funs.all (·.1 != f) = true →
    EncoderCodings.Charges (lead sc) f
  tail : ∀ sc f args i, TailLexLift.TailRequest C R sc f args i →
    leading i sc ≤ leading (.hoist (.call f args)) sc
  rewrites : ∀ sc, TryPushCodings.Conditions (count (lead sc))
  reads : StatementCodings.Reads leading fun sc => count (lead sc)
  statements : ∀ sc, StatementCodings.Conditions (count (lead sc))
  names : ∀ sc, CallCodings.Uncounted counted sc
  recover : ∀ sc : ElabScope, sc.funs.all (·.1 != "ecrecover") = true →
    lead sc "abi.encode" ≤ lead sc "ecrecover"
  slot : ∀ sc : ElabScope, sc.funs.all (·.1 != "erc7201") = true →
    2 * lead sc "uint256" + 2 * lead sc "keccak256" + lead sc "abi.encode" ≤ lead sc "erc7201"

/-- **`leading` meets them all**, given the opening of raw slices, outputs that do not raise the
count (`outputs`, at every measured knot) and generated names that are not charged. -/
theorem component [FreshNames] (C : Contract) (raw : ∀ sc, SliceCodings.RawOpens (lead sc))
    (out : ∀ e a, R e a → ∀ sc, count (lead sc) a ≤ count (lead sc) e)
    (names : ∀ sc k, counted sc (CallArm.seName k) = false) : Component C R :=
  ⟨lead_silent, slice_charges, slice_noRise raw out, fun _ _ => encoder_charges,
    fun _ _ _ _ => tail_le out, try_conditions, reads, statement_conditions,
    fun sc => uncounted_iff.mpr (names sc), fun _ => recover, fun _ => slot⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.LeadingCount.outputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outputs
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LeadingCount.encoder_statements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms encoder_statements
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LeadingCount.try_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms try_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LeadingCount.call_noRise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms call_noRise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LeadingCount.callValue_noRise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callValue_noRise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LeadingCount.component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms component

end Solidity.ElabKnotLaws.RankClosed.LeadingCount
