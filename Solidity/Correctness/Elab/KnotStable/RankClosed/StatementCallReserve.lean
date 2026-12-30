import Solidity.Correctness.Elab.KnotStable.RankClosed.AnyHoistV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementNamedCallGeneralOrder
import Solidity.Correctness.Elab.UncheckedNegationEntryV2

/-!
# Call statements at the reserved rank

`DispatchReserve` records two cases that its reserved form `held` does not cover. This file decides
whether a call statement, as the fields `callName`, `callMember` and `callValue` of
`StatementCasesV2.StatementFamilies` ask for it, reaches them. `Solidity.Goals.elabKernelTotal` is not
proved here.

* **A discarded built-in: reached, and the fields fail.** At `f(as);` with `f` a built-in that is not
  declared, production hoists the call `f(as)`. The statement charges the head of `f`, which is free at
  `held`; the hoist charges the call. So the hoist is covered exactly if `f` is free
  (`held_discarded_iff`). At `abi.encode();` it is not: production requests that hoist in both spellings
  (`encode_asks`), so for the leading count of `DispatchReserve` followed by any two components, in a
  contract that declares no `abi.encode`, the types of `callName` and `callMember` are false
  (`call_fields_fail`). The payment has the same defect at `#slice` and `#sliceCopy` as far as the
  values go; that production reaches it there is not shown. At `raised` the hoist is covered for every
  `f` (`raised_discarded`). `LeadingCount.discarded_raises` has the same rise
  without a reserve. A repair, not applied here: let the head of a discarded built-in cost in `held` what
  its call costs; by `discarded_iff` less does not cover the hoist.
* **A dispatch through another name than `#callValue`: only without a result**, as in the fields
  `ordinary` and `constructor` of `StatementNamedCallGeneralOrder.Comparisons`. The recorded failure
  `held_dispatch_rises` is at a call with a result. If byte literals and `address` are free, the bounds
  of a dispatch without one hold at `held` if no function in scope is `#callValue` or charged; at `f()`
  below the top level, in a contract with a function, this condition is exact (`held_dispatch`;
  `discarded_dispatch` for any scheme).

The passes before `hoistStmt` do not raise what an expression costs if the names in `TryPushCodings.Written`
are free (`passes_keep`); then a request of hoisting an expression costs no more than the expression, if
the output relation does not raise that cost either (`request_le`).
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementCallReserve
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional CallArm
open ElabV3 (exprPotential exprPotentials)
open ElabAgree.StmtArmConditional (StmtSelectedDecreasesAt)
open ElabAgree.StmtTraceExistence (DecodeTraceV2)
open StatementLexLift (pair rel_iff)
open OutsideOrdinary (LeadingBounds)
open DispatchReserve

/-! ## What a refusal shows -/

section Asked
variable [FreshNames] {C : Contract} {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))] {p : Call → ElabScope → α}

omit [FreshNames] in
private theorem irrefl {β : Type} [W : WellFoundedRelation β] (x : β) : ¬ W.rel x x :=
  W.wf.induction (C := fun x => ¬ W.rel x x) x fun x ih h => ih x h h

open Classical in
/-- **A callback whose refusal is the refusal of the statement is a site of every certificate**, so
the selected decrease holds only if the potential drops from the statement to it. -/
theorem asked_drops {s : RawStmt} {e : RawExpr} {sc : ElabScope} {st memo}
    (asks : ∀ (K : DecodeKnot C) err, (∀ st m, K (.hoist e) sc st m = .error err) →
      knotF C K (.stmt s) sc st memo = .error err)
    (h : StmtSelectedDecreasesAt C p s sc st memo) :
    WellFoundedRelation.rel (p (.hoist e) sc) (p (.stmt s) sc) := by
  obtain ⟨sites, trace, low⟩ := h
  refine Classical.byContradiction fun high => ?_
  let K (err : String) : DecodeKnot C := fun i sc' st m =>
    if i = .hoist e ∧ sc' = sc then .error err else knotWith (ElabV3.weightedRank C p) C i sc' st m
  have run (err) := (UncheckedNegationEntryV2.traceV2_agree_sites (other := K err) trace
    fun site hs => (if_neg fun ⟨same, scope⟩ => high (by
      have := low site hs
      rw [same, scope] at this
      cases this with
      | left _ _ h => exact absurd h (irrefl _)
      | right _ h => exact h)).symm).trans (asks (K err) err fun _ _ => if_pos ⟨rfl, rfl⟩)
  exact absurd (Except.error.inj ((run "a").symm.trans (run "b"))) (by decide)

omit [FreshNames] in
/-- A stage that reads no callback and keeps the state, in front of the rest. -/
private theorem pass {β γ : Type} {F : ElabM β} {G : β → ElabM γ} {sc st memo v out}
    (run : F sc st memo = .ok ((v, st), memo)) (rest : G v sc st memo = out) :
    (F >>= G) sc st memo = out := by
  change (F sc st memo >>= fun v => G v.1.1 sc v.1.2 v.2) = _
  rw [run]; exact rest

omit [FreshNames] in
private theorem lifted {β : Type} {x : Except String β} {v : β} (h : x = .ok v) (sc st memo) :
    ElabM.lift x sc st memo = .ok ((v, st), memo) := by rw [h]; rfl

omit [FreshNames] in
private theorem order_member (fs : List (Name × FunDecl)) (n g : String) :
    RawExpr.orderNamed fs (.field (.name n) g) = pure (.field (.name n) g) := by
  unfold RawExpr.orderNamed RawExpr.mapM
  cases h : RawExpr.mapMSlack + _ with
  | zero => simp [RawExpr.mapMSlack] at h
  | succ fuel => cases fuel with
    | zero => exact absurd h (by simp [RawExpr.mapMSlack, RawExpr.fuel]; try omega)
    | succ fuel => simp [RawExpr.mapMFuel]

private theorem bytes_encode (un : lookupBy "abi.encode" C.funs = none) (Γ : ECtx) :
    bytesPure C Γ (.call "abi.encode" []) = pure (.call "abi.encode" []) := by
  rw [bytesPure_call _ _ _ _ (by decide)]
  have hp : "abi.encode".startsWith "#bytesPrefix" = false :=
    Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk _ _
  have hb : "abi.encode".startsWith "bytes" = false :=
    Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk _ _
  simp [un, bytesTy?, dynBytesTy, encodeBuiltin, hp, hb]

private theorem narrow_encode (Γ : ECtx) : narrowWholeUse? C Γ (.call "abi.encode" []) = none := by
  rw [narrowWholeUse?]
  simp

/-- **Production hoists a discarded `abi.encode()` as a call**, in both spellings and in every
contract that declares no such function: a refusal of that hoist refuses the statement. -/
theorem encode_asks (undeclared : lookupBy "abi.encode" C.funs = none) {sc : ElabScope} {st memo}
    {s : RawStmt} (hs : s = .call (.name "abi.encode") [] ∨
      s = .call (.field (.name "abi") "encode") []) (K : DecodeKnot C) (err : String)
    (refuses : ∀ st m, K (.hoist (.call "abi.encode" [])) sc st m = .error err) :
    knotF C K (.stmt s) sc st memo = .error err := by
  have hc : (callBodyRec C K).hoist (.call "abi.encode" []) = K (.hoist (.call "abi.encode" [])) := by
    change hoistWithCallbacks C _ _ _ _ = _
    simp only [hoistWithCallbacks, ElabHoist.namedStructural_call]
  have prep (st memo) : (callBodyRec C K).hoistStmt (.eval [.call "abi.encode" []]) sc st memo = .error err := by
    rw [StmtConditional.statementPrepare_eq]
    simp only [hoistStmtWith, eagerArgsWith, hc, List.zipIdx, List.forIn_cons, bind_assoc]
    change (K (.hoist (.call "abi.encode" [])) sc st memo >>= _) = _
    rw [refuses]; rfl
  have b1 : byteBuiltin "abi.encode" = true := by decide
  have b2 : builtinMember "abi" "encode" = true := by decide
  have oN := (orderNamed_leaves sc.funs).2.1 "abi.encode"
  rw [StmtConditional.statementEntry_eq, elabStmtPClosedWith]
  rcases hs with rfl | rfl
  all_goals
    unfold elabStmtPWith
    iterate 3 refine pass (F := pure PUnit.unit) (v := PUnit.unit) rfl ?_
    refine pass (F := read) (v := sc) rfl ?_
    refine pass (lifted (v := RawStmt.call _ []) (by
      simp only [RawStmt.mapExprsM, oN, order_member]; rfl) _ _ _) ?_
    refine pass (F := read) (v := sc) rfl ?_
    iterate 3 refine pass (F := pure _) rfl ?_
    simp only [b1, b2, undeclared, Option.isNone_none, Bool.true_or, Bool.true_and, if_true]
    refine pass (F := ctx) (v := st.1) rfl ?_
    refine pass (lifted (v := RawStmt.eval [.call "abi.encode" []]) (by simp only [RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, fnPure_call_nil]; rfl) _ _ _) ?_
    refine pass (F := pure _) rfl ?_
    refine pass (F := ctx) (v := st.1) rfl ?_
    refine pass (lifted (v := RawStmt.eval [.call "abi.encode" []]) (by simp only [bytesStmt, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, bytes_encode undeclared]; rfl) _ _ _) ?_
    refine pass (F := read) (v := sc) rfl ?_
    dsimp only
    split
    all_goals
      refine pass (F := pure _) rfl ?_
      iterate 1 refine pass (F := pure _) rfl ?_
      refine pass (F := ctx) (v := st.1) rfl ?_
      iterate 2 refine pass (F := pure _) rfl ?_
      rw [if_neg (by decide)]
      refine pass (F := forIn _ _ _) (v := PUnit.unit) (by
        simp only [RawStmt.exprs, List.map, List.forIn_cons, List.forIn_nil, narrow_encode]; rfl) ?_
      refine pass (F := pure _) rfl ?_
      refine pass (F := read) (v := sc) rfl ?_
      refine pass (F := ctx) (v := st.1) rfl ?_
      refine pass (lifted (v := RawStmt.eval [.call "abi.encode" []]) (by simp only [RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, narrowPure_call]; rfl) _ _ _) ?_
      change ((callBodyRec C K).hoistStmt (.eval [.call "abi.encode" []]) sc st memo >>= _) = _
      rw [prep]; rfl

end Asked

/-! ## The two recorded gaps, at the values -/

section Values
variable {c h : ElabScope → String → Nat} {p : Part} {sc : ElabScope} {f : String}
  {as : List RawExpr}
local notation "V" => value fun sc => scheme (c sc) (h sc) p

/-- **A discarded built-in, exactly**: its hoist stays below the statement if and only if the call
costs no more than the head. -/
theorem discarded_iff : V (.hoist (.call f as)) sc ≤ V (.stmt (.call (.name f) as)) sc ↔
    c sc f ≤ h sc f := by
  rw [call_statement, (scheme_light ..).atom, Nat.zero_max]
  simp only [value, exprPotential, scheme_call]; omega

/-- The member spelling of a built-in costs what the name does. -/
theorem member_value {n m : String} (built : builtinMember n m = true) :
    V (.stmt (.call (.field (.name n) m) as)) sc = V (.stmt (.call (.name (n ++ "." ++ m)) as)) sc := by
  have shape : roots (.call (.field (.name n) m) as) = [.call (n ++ "." ++ m) as] := by
    simp only [roots, built, if_true]
  have free : exprPotential (scheme (c sc) (h sc) p).w (.field (.name n) m) = 0 := by cases p <;> rfl
  rw [call_statement, (scheme_light ..).atom, Nat.zero_max]
  have low : exprPotentials (scheme (c sc) (h sc) p).w as ≤
      h sc (n ++ "." ++ m) + exprPotentials (scheme (c sc) (h sc) p).w as := Nat.le_add_left _ _
  refine Nat.le_antisymm ?_ ?_
  · refine Fits.value (S := fun sc => scheme (c sc) (h sc) p) ⟨rfl, weight_le.mpr ⟨?_, ?_, nofun⟩⟩
    · simp only [RawStmt.exprs, List.forall_mem_cons, free, Nat.zero_le, true_and]
      exact fun a ha => Nat.le_trans (ElabV3.argument_le _ ha) (by simpa only [scheme_call] using low)
    · rw [shape]; exact Nat.le_of_eq (Nat.max_zero _)
  · refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    have := (weight_le.mp (Nat.le_refl ((scheme (c sc) (h sc) p).weight (.call (.field (.name n) m) as)))).2.1
    rw [shape] at this; exact Nat.le_trans (Nat.le_max_left _ _) this

/-- **A dispatch without a result**: at most the call of
`f` if the head of `f` covers the calls and the heads of the functions in scope. -/
theorem discarded_dispatch [FreshNames] {C : Contract} {w : Nat} {t rn sf : Bool}
    (literal : c sc bytesLitName = 0) (address : c sc "address" = 0)
    (scope : ∀ g, sc.funs.any (·.1 == g) = true → c sc g ≤ h sc f ∧ h sc g ≤ h sc f) :
    LeadingBounds C V sc f as none (V (.callRet f as none w t false rn sf) sc) := by
  have L := scheme_light (c sc) (h sc) p
  have low : exprPotentials (scheme (c sc) (h sc) p).w as ≤
      V (.callRet f as none w t false rn sf) sc := Nat.le_add_left _ _
  have head : h sc f ≤ V (.callRet f as none w t false rn sf) sc := by
    simp only [value, scheme_call]; omega
  have free {bs : List RawExpr} (names : DispatchNames bs) :
      exprPotentials (scheme (c sc) (h sc) p).w bs = 0 :=
    Nat.le_zero.mp <| ElabV3.potentials_le _ _ _ fun e he => by
      obtain ⟨_, rfl⟩ := names e he; exact Nat.le_of_eq L.atom
  have operand {e : RawExpr} (he : Operand as e) :
      exprPotential (scheme (c sc) (h sc) p).w e ≤ exprPotentials (scheme (c sc) (h sc) p).w as := by
    rcases he with he | ⟨z, rfl⟩
    · exact ElabV3.argument_le _ he
    · exact Nat.le_trans (Nat.le_of_eq L.atom) (Nat.zero_le _)
  have single {s : RawStmt} (count : ElabLoopMeasure.stmtCount s = 0) (none : roots s = [])
      (blocks : s.blocks = []) (own : ∀ e ∈ s.exprs, exprPotential (scheme (c sc) (h sc) p).w e = 0)
      (n : Nat) : V (.stmt s) sc ≤ n := by
    refine Fits.value (S := fun sc => scheme (c sc) (h sc) p) ⟨count, weight_le.mpr
      ⟨fun e he => by rw [own e he]; exact Nat.zero_le _, ?_, by rw [blocks]; nofun⟩⟩
    rw [none]; exact Nat.zero_le _
  constructor
  case capture => exact fun s hs => Nat.le_trans (capture_le L hs) low
  case destination => exact fun T y => single rfl rfl rfl (fun _ he => by cases he) _
  case memoryChain =>
    intro tag dst bs cands ht names _ hc
    refine chain_le L (body := fun g => .assign (.name dst) (.call g bs))
      (Nat.le_trans (operand ht) low) cands (fun g hg => ⟨rfl, weight_le.mpr ⟨?_, Nat.zero_le _, nofun⟩⟩)
      (fail_le (S := fun sc => scheme (c sc) (h sc) p) L
        (by rw [(scheme_call _).1, literal]; exact Nat.zero_le _) ?_)
    · have := (scope g.1 (hc.2 g hg)).1
      simp [RawStmt.exprs, exprPotential, L.atom, free names, scheme_call]; omega
    · unfold memoryFail; split <;> simp
  case candidate =>
    intro _ g bs hg names _
    rw [candidate_value L, free names, (scheme_call _).1, (scheme_call _).2]
    exact Nat.le_trans (scope g hg).2 head
  case selectorChain =>
    intro _ r sl bs k s ha _ _ chain
    exact (selectorChain_le (S := fun sc => scheme (c sc) (h sc) p) L chain
      (Nat.le_trans (ElabV3.potentials_le _ _ _ fun e he => operand (ha e he)) low)).value
  all_goals
    intros
    refine single rfl rfl rfl (fun e he => ?_) _
    simp only [RawStmt.exprs, Option.toList_some, List.mem_singleton] at he
    subst he
    simp only [exprPotential, exprPotentials, L.atom, L.binary .div nofun, L.binary .sub nofun,
      L.binary .mul nofun, (scheme_call _).1, address, Nat.max_self]

/-- **The condition is exact** at `f()`, below the top level, in a contract with a function. -/
theorem discarded_dispatch_iff [FreshNames] {C : Contract} {w : Nat} {t rn sf : Bool}
    (literal : c sc bytesLitName = 0) (address : c sc "address" = 0) (top : sc.top = false)
    (funs : C.funs ≠ []) :
    LeadingBounds C V sc f [] none (V (.callRet f [] none w t false rn sf) sc) ↔
      ∀ g, sc.funs.any (·.1 == g) = true → c sc g ≤ h sc f ∧ h sc g ≤ h sc f := by
  refine ⟨fun b g hg => ⟨?_, ?_⟩, discarded_dispatch literal address⟩
  · have := b.memoryChain (.name "") "" [] [(g, 0)] (.inr ⟨_, rfl⟩) nofun (Nat.le_refl _)
      ⟨List.length_pos_iff.mpr funs, fun _ h => by cases List.mem_singleton.mp h; exact hg⟩
    have := (weight_le.mp (Nat.le_trans (Nat.le_add_right _ _) this)).2.2 _ (.head _) _ (.head _)
    have := (weight_le.mp this).1 (.call g []) (.tail _ (.head _))
    simpa only [value, exprPotential, exprPotentials, scheme_call, Nat.add_zero] using this
  · have := b.candidate top g [] hg nofun rfl
    rw [candidate_value (scheme_light ..)] at this
    simpa [value, exprPotentials, scheme_call] using this

end Values

/-! ## At the reserved form -/

variable {r : Nat} {u : ElabScope → String → Nat} {p : Part} {sc : ElabScope} {f : String}
  {as : List RawExpr}

/-- **Gap 1 at the reserved form**: at another name than `#callValue`, so at every built-in, a discarded
call is covered by its statement if and only if it is free. -/
theorem held_discarded_iff (hf : f ≠ callValueName) :
    value (held r u p) (.hoist (.call f as)) sc ≤
      value (held r u p) (.stmt (.call (.name f) as)) sc ↔ u sc f = 0 := by
  refine discarded_iff.trans ?_
  simp [charge, hf]

/-- **At the raised form every discarded built-in is covered**, whatever it is charged. -/
theorem raised_discarded {K : String → Prop} : value (raised K r u p) (.hoist (.call f as)) sc ≤
    value (raised K r u p) (.stmt (.call (.name f) as)) sc := statement_hoist (raised_enter f).1

/-- **The original fields fail for the leading count at the reserved form**, whatever the components
behind it are, in every contract without a function `abi.encode`: the statement `abi.encode();` costs
nothing, and the hoist that its arm requests costs one. This holds for both spellings, so for the
types of `callName` and of `callMember` in `StatementCasesV2.StatementFamilies`. -/
theorem call_fields_fail [FreshNames] {C : Contract} (undeclared : lookupBy "abi.encode" C.funs = none)
    (q q' : Call → ElabScope → Nat) :
    (¬ ∀ f args, StatementCasesV2.Always C (pair (pair (value leading) q) q') (.call (.name f) args)) ∧
    ¬ ∀ b m args, m ≠ "push" → m ≠ "pop" → m ≠ "transfer" →
      StatementCasesV2.Always C (pair (pair (value leading) q) q') (.call (.field b m) args) := by
  let sc : ElabScope := { funs := [] }
  have one : value leading (.hoist (.call "abi.encode" [])) sc = 1 := by
    have : LeadingCount.lead sc "abi.encode" = 1 := LeadingCount.lead_encoder (by decide) rfl
    simp [value, leading, held, scheme_call, exprPotential, exprPotentials, charge, this,
      show "abi.encode" ≠ callValueName by decide]
  have none : value leading (.stmt (.call (.name "abi.encode") [])) sc = 0 := by
    rw [call_statement, show (leading sc).w.atom = 0 from rfl]
    simp [leading, held, scheme_call, exprPotentials, show "abi.encode" ≠ callValueName by decide]
  have none' : value leading (.stmt (.call (.field (.name "abi") "encode") [])) sc = 0 :=
    (member_value (n := "abi") (m := "encode") (by decide)).trans none
  have rises {s} (hs : s = .call (.name "abi.encode") [] ∨ s = .call (.field (.name "abi") "encode") [])
      (zero : value leading (.stmt s) sc = 0)
      (always : StatementCasesV2.Always C (pair (pair (value leading) q) q') s) : False := by
    have low := asked_drops (fun K err => encode_asks undeclared hs K err) (always sc ([], 0) {})
    rcases rel_iff.mp low with low | ⟨same, _⟩
    · rcases rel_iff.mp low with low | ⟨same, _⟩
      · have : value leading (.hoist (.call "abi.encode" [])) sc < value leading (.stmt s) sc := low
        omega
      · omega
    · have := (Prod.mk.inj same).1; omega
  exact ⟨fun all => rises (.inl rfl) none (all _ _), fun all =>
    rises (.inr rfl) none' (all _ _ _ (by decide) (by decide) (by decide))⟩

/-- **Gap 2 at the reserved form**, where `r` is positive and `f` another name than `#callValue`: the
dispatch of a discarded call is covered if no function in scope is `#callValue` or charged. The
condition is exact at `f()`, below the top level, in a contract with a function. Byte literals and `address` are
free. -/
theorem held_dispatch [FreshNames] {C : Contract} {w : Nat} {t rn sf : Bool} (hf : f ≠ callValueName)
    (pos : 0 < r) (literal : u sc bytesLitName = 0) (address : u sc "address" = 0) :
    ((∀ g, sc.funs.any (·.1 == g) = true → g ≠ callValueName ∧ u sc g = 0) →
      LeadingBounds C (value (held r u p)) sc f as none
        (value (held r u p) (.callRet f as none w t false rn sf) sc)) ∧
    (sc.top = false → C.funs ≠ [] → LeadingBounds C (value (held r u p)) sc f [] none
        (value (held r u p) (.callRet f [] none w t false rn sf) sc) →
      ∀ g, sc.funs.any (·.1 == g) = true → g ≠ callValueName ∧ u sc g = 0) := by
  have lit : charge (· = callValueName) r (u sc) bytesLitName = 0 := (if_neg (by decide)).trans literal
  have addr : charge (· = callValueName) r (u sc) "address" = 0 := (if_neg (by decide)).trans address
  have same (g : String) : (charge (· = callValueName) r (u sc) g ≤
        (if f = callValueName then max (u sc f) r else 0) ∧
      (if g = callValueName then max (u sc g) r else 0) ≤
        (if f = callValueName then max (u sc f) r else 0)) ↔ g ≠ callValueName ∧ u sc g = 0 := by
    by_cases hg : g = callValueName <;> simp [charge, hf, hg] <;> omega
  exact ⟨fun all => discarded_dispatch lit addr fun g hg => (same g).mpr (all g hg),
    fun top funs b g hg => (same g).mp ((discarded_dispatch_iff lit addr top funs).mp b g hg)⟩

/-! ## From a call statement to its requests -/

section Requests
open LoopCodings (most)
variable {c h : String → Nat} {p : Part}

/-- What an expression costs at the charges `c`; the heads do not enter. -/
abbrev price (c : String → Nat) (p : Part) : RawExpr → Nat :=
  exprPotential (scheme c (fun _ => 0) p).w

theorem price_eq (e : RawExpr) : exprPotential (scheme c h p).w e = price c p e := by cases p <;> rfl
theorem prices_eq (es : List RawExpr) :
    exprPotentials (scheme c h p).w es = most (price c p) es := by
  induction es <;> simp_all [exprPotentials, most, price_eq]

theorem list_keep {g : RawExpr → Nat} {F} (keep : LoopPreparationPeak.Keeps g F) {as bs : List RawExpr}
    (run : as.mapM F = .ok bs) : most g bs ≤ most g as :=
  (PassCodings.mapExprsM_kept (s := .eval as) (s' := .eval bs) keep
    (by simp only [RawStmt.mapExprsM, run]; rfl)).2

/-- **None of the four passes raises the price** if the names that they write are free. -/
theorem passes_keep [FreshNames] (free : ∀ f, TryPushCodings.Written f → c f = 0) (C : Contract) :
    (∀ fs, LoopPreparationPeak.Keeps (price c p) (RawExpr.orderNamed fs)) ∧ (∀ Γ, LoopPreparationPeak.Keeps (price c p) (fnPure C Γ)) ∧
    (∀ Γ, LoopPreparationPeak.Keeps (price c p) (bytesPure C Γ)) ∧ ∀ unc Γ, LoopPreparationPeak.Keeps (price c p) (narrowPure C unc Γ) := by
  cases p with
  | leading =>
    have K := TryPushCodings.count_conditions free
    exact ⟨fun _ e => TryPushCodings.orderNamed_le K _ e, fun _ e => TryPushCodings.fnPure_le K e,
      fun _ e => TryPushCodings.bytesPure_le K e, fun _ _ e => TryPushCodings.narrowPure_le K e⟩
  | payment =>
    have F : PassPaymentCharges.FreeWrites c := ⟨fun f h _ => free f h⟩
    have L := PassPaymentCharges.constructors (u := c)
    have B := PassPaymentCharges.byteCasts F
    exact ⟨LoopPreparationPeak.orderNamed_keep L PassPaymentCharges.orderTerms,
      fun _ => LoopPreparationPeak.fnPure_keep L B (PassPaymentCharges.functionTerms F),
      fun _ => LoopPreparationPeak.bytesPure_keep L B (PassPaymentCharges.byteTerms F),
      fun unc _ => PassPaymentCharges.narrowPure_keep F unc⟩

/-- The statements that a structural node writes hold no call statement. -/
theorem generated_roots {R : RawExpr → RawExpr → Prop} {e : RawExpr} {s : RawStmt}
    (q : HoistCallTailDecreases.Generated R e s) : s.flatMapDeep roots = [] := by
  cases q with
  | power _ _ _ _ _ hs =>
    simp only [HoistCallTailDecreases.powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots]
  | shortCircuit _ _ _ hs | ternary _ _ _ hs =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots]
  | assign | opAssign => simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots]

/-- **Every request of hoisting `e`** costs at most what `e` does, at any heads. -/
theorem request_le {C : Contract} {R : RawExpr → RawExpr → Prop} {S : ElabScope → Scheme}
    {sc : ElabScope} (at_sc : S sc = scheme c h p)
    (free : ∀ f, TryPushCodings.Written f → c f = 0)
    (out : ∀ a a', R a a' → price c p a' ≤ price c p a) {e : RawExpr} {i : Call}
    (q : HoistCallTailDecreases.Requests C R e i) : value S i sc ≤ price c p e := by
  have low : value (fun _ => scheme c (fun _ => 0) p) i sc ≤ price c p e := by
    cases p with
    | leading =>
      rw [value_count (fun _ => c)]
      exact TryPushCodings.requests_le (TryPushCodings.count_conditions free) out q
    | payment =>
      rw [value_payment]
      exact StatementLexLift.stays_nat_iff.mp
        (LoopPaymentCharges.requests_stays (sc := sc) (free _ (.fixed (by decide))) out q)
  refine Nat.le_trans ?_ low
  clear low
  have hoisted (e) : value S (.hoist e) sc = value (fun _ => scheme c (fun _ => 0) p) (.hoist e) sc := by
    simp only [value, at_sc, price_eq]
  induction q with
  | call | named => exact Nat.le_of_eq (hoisted _)
  | operand _ _ ih => exact ih
  | generated q =>
    have none := generated_roots q
    simp only [value, Scheme.weight, none, most, at_sc]
    cases p <;> exact Nat.le_refl _
end Requests

/-! ## The prepared statement -/

section Prepared
open LoopCodings (most)
variable [FreshNames] {C : Contract} {sc : ElabScope} {Γ : ECtx} {c h : String → Nat} {p : Part}
  {S : ElabScope → Scheme} {e : RawExpr} {as : List RawExpr}

/-- **The passes of production before `hoistStmt`**, at the reader and the context of the statement:
`entryPrefix`, which orders named arguments, routes the callee and reads function values, then bytes
and narrow types. -/
def Prepares (C : Contract) (sc : ElabScope) (Γ : ECtx) (s s' : RawStmt) : Prop :=
  ∃ s₂ s₃ n m, ∃ r : (ECtx × Nat) × CallMemo, entryPrefix C s sc (Γ, n) m = .ok ((s₂, r.1), r.2) ∧
    bytesStmt C Γ s₂ = .ok s₃ ∧ s₃.mapExprsM (narrowPure C sc.unchecked Γ) = .ok s'

omit [FreshNames] in
private theorem fuel_shape {F : RawExpr → Except String RawExpr}
    (own : ∀ e a, F e = .ok a → (∀ x, a = .name x → e = a) ∧ ∀ b m, a = .field b m → e = a)
    (k : Nat) {e w : RawExpr} (run : e.mapMFuel F k = .ok w) : (∀ x, w = .name x → e = .name x) ∧
      ∀ b m, w = .field b m → ∃ b₀, e = .field b₀ m ∧ ∀ n, b = .name n → b₀ = .name n := by
  induction k generalizing e w with
  | zero => cases run
  | succ k ih =>
    rw [RawExpr.mapMFuel_succ] at run
    obtain ⟨a, first, run⟩ := StmtDecreases.bind_ok run
    obtain ⟨name, field⟩ := own e a first
    cases a <;> dsimp only at run
    case name x => cases run; exact ⟨fun _ eq => (name x rfl).trans eq, nofun⟩
    case field b m =>
      obtain ⟨b', hb, eq⟩ := StmtDecreases.bind_ok run
      cases eq
      exact ⟨nofun, fun _ _ eq => by cases eq; exact ⟨b, field _ _ rfl, (ih hb).1⟩⟩
    all_goals
      repeat (obtain ⟨_, _, run⟩ := StmtDecreases.bind_ok run)
      cases run; exact ⟨nofun, nofun⟩

omit [FreshNames] in
/-- **Ordering named arguments makes neither a name nor a member.** -/
theorem ordered_shape {funs : List (Name × FunDecl)} {e w : RawExpr}
    (run : RawExpr.orderNamed funs e = .ok w) : (∀ x, w = .name x → e = .name x) ∧
      ∀ b m, w = .field b m → ∃ b₀, e = .field b₀ m ∧ ∀ n, b = .name n → b₀ = .name n := by
  unfold RawExpr.orderNamed RawExpr.mapM at run
  refine fuel_shape (fun e a first => ?_) _ run
  cases e <;> dsimp only at first
  case call | named =>
    refine ⟨fun x eq => ?_, fun b m eq => ?_⟩ <;> subst eq <;> repeat' split at first
    all_goals first
      | cases first
      | (repeat (obtain ⟨_, _, first⟩ := StmtDecreases.bind_ok first)
         cases first)
  all_goals cases first; exact ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

end Prepared

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementCallReserve.call_fields_fail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms call_fields_fail
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementCallReserve.held_discarded_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms held_discarded_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementCallReserve.held_dispatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms held_dispatch

end Solidity.ElabKnotLaws.RankClosed.StatementCallReserve
