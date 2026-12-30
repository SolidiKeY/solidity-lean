import Solidity.Correctness.Elab.KnotStable.RankClosed.AnyHoistV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementComputedCallGeneralOrder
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

Under that assumption (`Outputs`), and if a built-in that is discarded or hoisted whole is free (`Free`),
`value` does not rise at `leading` and `payment` from the statement to its requests:

* for a call of a name at every field of `StatementNamedCallGeneralOrder.Comparisons`
  (`named_comparisons`, where a last component has to drop if both tie);
* for any other callee but the members `push`, `pop` and `transfer`, at every field of
  `StatementComputedCallGeneralOrder.Comparisons` (`computed_comparisons`, likewise; it also assumes the bound
  `WithinV2` on the outputs, as `callMember` and `callValue` do).

`Free` fails at every name in `CallCodings.coders`, so at every built-in member, unless the scope declares
it or a name that shares its count (`coder_charged`); there both theorems give nothing for the built-in.
This is the first gap again. The payment also charges `#slice` and `#sliceCopy`.
Both values drop from a call of `#callValue` to its arguments (`named_drops`, `computed_stays`).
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
open StatementComputedCallGeneralOrder (PreparedCall)
variable [FreshNames] {C : Contract} {sc : ElabScope} {Γ : ECtx} {c h : String → Nat} {p : Part}
  {S : ElabScope → Scheme} {e : RawExpr} {as : List RawExpr}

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

omit [FreshNames] in
theorem price_call (f : String) (as : List RawExpr) :
    price c p (.call f as) = c f + most (price c p) as := by
  rw [price, exprPotential, (scheme_call f).1, prices_eq]

omit [FreshNames] in
theorem name_value (at_sc : S sc = scheme c h p) (f : String) (as : List RawExpr) :
    value S (.stmt (.call (.name f) as)) sc = h f + most (price c p) as := by
  rw [call_statement, at_sc, (scheme_light ..).atom, Nat.zero_max, (scheme_call f).2, prices_eq]

omit [FreshNames] in
theorem mapExprs_call {F : RawExpr → Except String RawExpr} {s' : RawStmt}
    (run : (RawStmt.call e as).mapExprsM F = .ok s') :
    ∃ e' as', s' = .call e' as' ∧ F e = .ok e' ∧ as.mapM F = .ok as' := by
  obtain ⟨e', he, run⟩ := StmtDecreases.bind_ok run
  obtain ⟨as', hs, run⟩ := StmtDecreases.bind_ok run
  cases run; exact ⟨e', as', rfl, he, hs⟩

omit [FreshNames] in
theorem mapExprs_eval {F : RawExpr → Except String RawExpr} {o : RawExpr} {s' : RawStmt}
    (run : (RawStmt.eval [o]).mapExprsM F = .ok s') : ∃ o', s' = .eval [o'] ∧ F o = .ok o' := by
  obtain ⟨os, hs, run⟩ := StmtDecreases.bind_ok run
  rw [List.mapM_cons] at hs
  obtain ⟨o', ho, hs⟩ := StmtDecreases.bind_ok hs
  cases hs; cases run; exact ⟨o', rfl, ho⟩

/-- The passes after the routes, on a discarded call. -/
theorem eval_passes (free : ∀ f, TryPushCodings.Written f → c f = 0) {o : RawExpr} {n m}
    {r : (ECtx × Nat) × CallMemo} {s₂ s₃ s'}
    (fn : entryFn C (.eval [o]) sc (Γ, n) m = .ok ((s₂, r.1), r.2)) (bytes : bytesStmt C Γ s₂ = .ok s₃)
    (narrow : s₃.mapExprsM (narrowPure C sc.unchecked Γ) = .ok s') :
    ∃ o', s' = .eval [o'] ∧ price c p o' ≤ price c p o := by
  obtain ⟨-, f, b, w⟩ := passes_keep (p := p) free C
  obtain ⟨o₁, rfl, h₁⟩ := mapExprs_eval (StmtDecreases.lift_ok (sc := sc) fn).1
  obtain ⟨s₄, run, eq⟩ := StmtDecreases.bind_ok bytes
  obtain ⟨o₂, rfl, h₂⟩ := mapExprs_eval run
  cases eq
  obtain ⟨o₃, rfl, h₃⟩ := mapExprs_eval narrow
  exact ⟨o₃, rfl, Nat.le_trans (w _ _ _ _ h₃) (Nat.le_trans (b _ _ _ h₂) (f _ _ _ h₁))⟩

/-- The function-value pass on the arguments of a named call keeps their price. -/
theorem fnArgs_keep (free : ∀ f, TryPushCodings.Written f → c f = 0) {f : String} {as' : List RawExpr}
    (run : StatementNamedCallGeneralOrder.fnArgs C Γ f as = .ok as') :
    most (price c p) as' ≤ most (price c p) as := by
  have k := (passes_keep (p := p) free C).2.1
  unfold StatementNamedCallGeneralOrder.fnArgs at run
  split at run
  · next hf =>
    cases beq_iff_eq.mp hf
    obtain ⟨out, hx, run⟩ := StmtDecreases.bind_ok run
    have low := k _ _ _ hx
    cases as with
    | nil => rw [fnPure_call_nil] at hx; cases hx; cases run; exact Nat.le_refl _
    | cons a as =>
      rw [fnPure_callValue _ _ _ _ _ (by decide)
        (by simp [show encodeBuiltin callValueName = false by decide]) (by decide)] at hx
      obtain ⟨bs, rfl⟩ : ∃ bs, out = .call callValueName bs := by
        dsimp only at hx; split at hx
        all_goals
          repeat (obtain ⟨_, _, hx⟩ := StmtDecreases.bind_ok hx)
          cases hx; exact ⟨_, rfl⟩
      cases run
      rw [price_call, price_call] at low; omega
  · exact list_keep (k _) run

/-- The passes after the routes, on a call through a value: `#callValue` stays. -/
theorem value_passes (free : ∀ f, TryPushCodings.Written f → c f = 0) {n m}
    {r : (ECtx × Nat) × CallMemo} {s₂ s₃ s'}
    (fn : entryFn C (.call (.name callValueName) as) sc (Γ, n) m = .ok ((s₂, r.1), r.2))
    (bytes : bytesStmt C Γ s₂ = .ok s₃) (narrow : s₃.mapExprsM (narrowPure C sc.unchecked Γ) = .ok s') :
    ∃ as', s' = .call (.name callValueName) as' ∧ most (price c p) as' ≤ most (price c p) as := by
  obtain ⟨-, -, b, w⟩ := passes_keep (p := p) free C
  obtain ⟨⟨_, _⟩, _⟩ := r
  obtain ⟨as₁, rfl, h₁⟩ : ∃ as₁, s₂ = .call (.name callValueName) as₁ ∧
      most (price c p) as₁ ≤ most (price c p) as := by
    change (ElabM.lift (fnPure C Γ (.call callValueName as)) sc (Γ, n) m >>= _) = _ at fn
    have keep (as₁) := fnArgs_keep (C := C) (Γ := Γ) (p := p) (f := callValueName) (as := as) (as' := as₁) free
    simp only [StatementNamedCallGeneralOrder.fnArgs, beq_self_eq_true, if_true] at keep
    cases hx : fnPure C Γ (.call callValueName as) with
    | error => rw [hx] at fn; cases fn
    | ok out =>
      rw [hx] at fn keep
      cases out <;> cases fn <;> exact ⟨_, rfl, keep _ rfl⟩
  obtain ⟨s₄, run, eq⟩ := StmtDecreases.bind_ok bytes
  obtain ⟨e₂, as₂, rfl, he, h₂⟩ := mapExprs_call run
  rw [(bytesPure_other C Γ).2.1] at he; cases he
  cases eq
  obtain ⟨e₃, as₃, rfl, he, h₃⟩ := mapExprs_call narrow
  rw [(narrowPure_other C sc.unchecked Γ).2.1] at he; cases he
  exact ⟨as₃, rfl, Nat.le_trans (list_keep (w _ _) h₃) (Nat.le_trans (list_keep (b _) h₂) h₁)⟩

/-- **What `hoistStmt` receives of a call statement whose callee is not a name**, and what that costs:
a discarded built-in member, or a call of `#callValue`. The receivers' members `push`, `pop` and
`transfer` belong to other families. A built-in member may cost no more than its head. -/
theorem prepared_call (at_sc : S sc = scheme c h p)
    (free : ∀ f, TryPushCodings.Written f → c f = 0) (other : ∀ x, e ≠ .name x)
    (kept : ∀ b m, e = .field b m → ["push", "pop", "transfer"].contains m = false)
    (member : ∀ n m, e = .field (.name n) m → builtinMember n m = true →
      c (n ++ "." ++ m) ≤ h (n ++ "." ++ m))
    {routed s' : RawStmt} (prep : PreparedCall C sc Γ (.call e as) routed s') :
    (∃ o, s' = .eval [o] ∧ price c p o ≤ value S (.stmt (.call e as)) sc) ∨
    ∃ as', s' = .call (.name callValueName) as' ∧
      h callValueName + most (price c p) as' ≤ value S (.stmt (.call e as)) sc := by
  obtain ⟨_, s₂, s₃, n, m, _, ordered, rfl, fn, bytes, narrow⟩ := prep
  obtain ⟨e₁, as₁, rfl, he, hs⟩ := mapExprs_call ordered
  obtain ⟨o, -⟩ := passes_keep (p := p) free C
  have low := list_keep (o _) hs
  have other₁ (x) : e₁ ≠ .name x := fun eq => other x ((ordered_shape he).1 x eq)
  have kept₁ (b m) (eq : e₁ = .field b m) : ["push", "pop", "transfer"].contains m = false := by
    subst eq
    obtain ⟨b₀, rfl, -⟩ := (ordered_shape he).2 _ _ rfl
    exact kept _ _ rfl
  have cost (i : Call) : value S i sc = value (fun _ => scheme c h p) i sc := by
    cases i <;> simp only [value, at_sc]
  by_cases builtin : ∃ n m, e₁ = .field (.name n) m ∧ builtinMember n m = true
  · obtain ⟨n, m, rfl, built⟩ := builtin
    obtain ⟨b₀, rfl, base⟩ := (ordered_shape he).2 _ _ rfl
    cases base n rfl
    simp only [entryBuiltin, built, if_true] at fn
    obtain ⟨o', rfl, le⟩ := eval_passes (p := p) (r := ((_, _), _)) free fn bytes narrow
    have := member n m rfl built
    rw [cost, member_value (c := fun _ => c) (h := fun _ => h) built, ← cost, name_value at_sc]
    rw [price_call] at le
    exact .inl ⟨o', rfl, by omega⟩
  have routed : entryValue (entryBuiltin C (.call e₁ as₁)) = .call (.name callValueName) (e₁ :: as₁) := by
    have stays : entryBuiltin C (.call e₁ as₁) = .call e₁ as₁ := by
      unfold entryBuiltin; split
      · next eq => cases eq; exact if_neg fun built => builtin ⟨_, _, rfl, built⟩
      · next eq => cases eq; exact absurd rfl (other₁ _)
      · rfl
    rw [stays]; unfold entryValue; split
    · next eq => cases eq; exact absurd rfl (other₁ _)
    · next eq => cases eq; exact if_neg (by rw [kept₁ _ _ rfl]; decide)
    · next eq => cases eq; rfl
    · next h => exact absurd rfl (h _ _)
  rw [routed] at fn
  obtain ⟨as', rfl, le⟩ := value_passes (p := p) (r := ((_, _), _)) free fn bytes narrow
  have whole := rewrite_eq (S := S) (sc := sc) (as := as) (at_sc ▸ scheme_light ..) other kept
    fun n m eq => by
      subst eq; rw [order_member] at he; cases he
      exact Bool.eq_false_iff.mpr fun built => builtin ⟨n, m, rfl, built⟩
  rw [← whole, name_value at_sc]
  have := o _ _ _ he
  exact .inr ⟨as', rfl, by simp only [most] at le ⊢; omega⟩
end Prepared

/-! ## The comparisons -/

section Comparisons
open LoopCodings (most)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open StatementNamedCallGeneralOrder (NamedPrepared DiscardPrepared Comparisons undeclared wholeBuiltin
  PreparesArgs)
open StatementComputedCallGeneralOrder (PreparedCall)
open HoistCallTailDecreases (Requests)
variable [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope} {Γ : ECtx}
  {c h : String → Nat} {p : Part} {S : ElabScope → Scheme} {i : Call} {n : Nat} {s' : RawStmt}

/-- **The requests after the passes**, of the statement `s'` that `hoistStmt` receives, with the guards
of `StatementNamedCallGeneralOrder.Comparisons`. -/
inductive Reached (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope) : RawStmt → Call → Prop
  | discard {e i} : Requests C R e i → Reached C R sc (.eval [e]) i
  | builtin {f as i} : undeclared sc f = true → wholeBuiltin f = true → Requests C R (.call f as) i →
      Reached C R sc (.call (.name f) as) i
  | modular {f op a b k i} : undeclared sc f = true → wholeBuiltin f = false → ModOp.ofName? f = some op →
      Requests C R (.modular op a b k) i → Reached C R sc (.call (.name f) [a, b, k]) i
  | argument {f as a i} : PreparesArgs sc f → a ∈ as → Requests C R a i →
      Reached C R sc (.call (.name f) as) i
  | lateCopy {f as} : PreparesArgs sc f → C.evalOrder.binaryLeftToRight = true →
      f = "constructor" ∨ sc.funs.any (·.1 == f) = true → ∀ T y x,
      Reached C R sc (.call (.name f) as) (.stmt (.declMemory T y (some (.name x))))
  | ordinary {f as as'} : PreparesArgs sc f → f ≠ "constructor" →
      HoistCallTailDecreases.Prepared R as as' → as'.length ≤ as.length →
      Reached C R sc (.call (.name f) as) (.callRet f as' none 256 false false false false)
  | constructor {as as'} : PreparesArgs sc "constructor" → sc.top = true →
      HoistCallTailDecreases.Prepared R as as' → as'.length ≤ as.length →
      Reached C R sc (.call (.name "constructor") as) (.callRet "constructor" as' none 256 true true false false)

/-- The requests of the arguments: these leave the head of the call behind. -/
inductive Argument (C : Contract) (R : RawExpr → RawExpr → Prop) (as : List RawExpr) : Call → Prop
  | operand {a i} : a ∈ as → Requests C R a i → Argument C R as i
  | copy (T : RawTy) (y x : String) : Argument C R as (.stmt (.declMemory T y (some (.name x))))

omit [FreshNames] in
/-- **Every argument stays below the call by its head.** -/
theorem argument_drop (at_sc : S sc = scheme c h p) (free : ∀ f, TryPushCodings.Written f → c f = 0)
    (out : ∀ a a', R a a' → price c p a' ≤ price c p a) {f : String} {as : List RawExpr}
    (q : Argument C R as i) : value S i sc + h f ≤ h f + most (price c p) as := by
  suffices value S i sc ≤ most (price c p) as by omega
  cases q with
  | operand ha q => exact Nat.le_trans (request_le at_sc free out q) (TryPushCodings.le_most ha)
  | copy T y x =>
    refine Fits.value ⟨rfl, weight_le.mpr ⟨fun e he => ?_, Nat.zero_le _, nofun⟩⟩
    cases List.mem_singleton.mp he
    rw [at_sc]; exact Nat.le_trans (Nat.le_of_eq (scheme_light ..).atom) (Nat.zero_le _)

omit [FreshNames] in
/-- **The dispatch costs no more than the call**, whatever its flags are. -/
theorem dispatch_le (at_sc : S sc = scheme c h p) (out : ∀ a a', R a a' → price c p a' ≤ price c p a)
    {f : String} {as as' : List RawExpr} (prep : HoistCallTailDecreases.Prepared R as as')
    (w : Nat) (t c₀ rn sf : Bool) :
    value S (.callRet f as' none w t c₀ rn sf) sc ≤ h f + most (price c p) as := by
  simp only [value, at_sc, (scheme_call _).2, prices_eq]
  refine Nat.add_le_add_left (LoopCodings.most_le.mpr fun b hb => ?_) _
  rcases prep b hb with hb | ⟨a, ha, ⟨x, rfl⟩ | o⟩
  · exact TryPushCodings.le_most hb
  · exact Nat.le_trans (Nat.le_of_eq (scheme_light ..).atom) (Nat.zero_le _)
  · exact Nat.le_trans (out _ _ o) (TryPushCodings.le_most ha)

omit [FreshNames] in
/-- **No request rises above `n`**, which bounds the prepared statement `s'`, if a built-in that is
hoisted whole costs no more than its head. -/
theorem reached_le (at_sc : S sc = scheme c h p) (free : ∀ f, TryPushCodings.Written f → c f = 0)
    (out : ∀ a a', R a a' → price c p a' ≤ price c p a) (q : Reached C R sc s' i)
    (enter : ∀ f as, s' = .call (.name f) as → undeclared sc f = true → wholeBuiltin f = true → c f ≤ h f)
    (bound : (∃ e, s' = .eval [e] ∧ price c p e ≤ n) ∨
      ∃ f as, s' = .call (.name f) as ∧ h f + most (price c p) as ≤ n) : value S i sc ≤ n := by
  have call {f as} (eq : s' = .call (.name f) as) : h f + most (price c p) as ≤ n := by
    rcases bound with ⟨_, eq', _⟩ | ⟨_, _, eq', le⟩ <;> rw [eq] at eq' <;> cases eq'; exact le
  cases q with
  | discard q =>
    rcases bound with ⟨_, eq, le⟩ | ⟨_, _, eq, _⟩ <;> cases eq
    exact Nat.le_trans (request_le at_sc free out q) le
  | builtin absent whole q =>
    have := request_le at_sc free out q
    rw [price_call] at this
    have := enter _ _ rfl absent whole; have := call rfl; omega
  | @modular f op a b k _ _ _ _ q =>
    have low := request_le at_sc free out q
    have : price c p (.modular op a b k) ≤ most (price c p) [a, b, k] := by
      have ternary : (scheme c (fun _ => 0) p).w.ternary = 0 := by cases p <;> rfl
      simp only [price, exprPotential, ternary, most]; omega
    have := call rfl; omega
  | @argument f _ _ _ _ ha q =>
    have := argument_drop at_sc free out (f := f) (.operand ha q); have := call rfl; omega
  | @lateCopy f as _ _ _ T y x =>
    have := argument_drop (C := C) (as := as) at_sc free out (f := f) (.copy T y x); have := call rfl; omega
  | ordinary _ _ prep | constructor _ _ prep =>
    exact Nat.le_trans (dispatch_le at_sc out prep ..) (call rfl)

/-- The successful passes on a named call keep its price below that of the statement: on the route that
keeps the name, and on the route that discards a built-in, if that costs no more than its head. -/
theorem named_bounds (at_sc : S sc = scheme c h p) (free : ∀ f, TryPushCodings.Written f → c f = 0)
    (f : String) (args : List RawExpr) :
    (∀ as, NamedPrepared C sc Γ f args as →
      h f + most (price c p) as ≤ value S (.stmt (.call (.name f) args)) sc) ∧
    ∀ e, DiscardPrepared C sc Γ f args e → c f ≤ h f →
      price c p e ≤ value S (.stmt (.call (.name f) args)) sc := by
  obtain ⟨o, k, b, w⟩ := passes_keep (p := p) free C
  rw [name_value at_sc]
  constructor
  · rintro as ⟨as₁, as₂, as₃, -, h₁, h₂, h₃, h₄⟩
    have := list_keep (o _) h₁; have := fnArgs_keep (p := p) free h₂; have := list_keep (b _) h₃; have := list_keep (w _ _) h₄
    omega
  · rintro e ⟨as₁, e₂, e₃, -, h₁, h₂, h₃, h₄⟩ low
    have := list_keep (o _) h₁; have := k _ _ _ h₂; have := b _ _ _ h₃; have := w _ _ _ _ h₄
    rw [price_call] at *; omega

/-! ## At the leading count and the payment -/

/-- The charge of the leading count with its reserve. -/
noncomputable abbrev leadCharge (sc : ElabScope) : String → Nat :=
  charge (· = callValueName) 1 (LeadingCount.lead sc)
/-- The charge of the payment with its reserve. -/
noncomputable abbrev payCharge : String → Nat := charge (· = callValueName) 3 (sliced hoistWeights.call)

omit [FreshNames] in
private theorem at_leading (sc : ElabScope) : leading sc = scheme (leadCharge sc)
    (fun f => if f = callValueName then max (LeadingCount.lead sc f) 1 else 0) .leading := rfl
omit [FreshNames] in
private theorem at_payment (sc : ElabScope) : payment sc = scheme payCharge
    (fun f => if f = callValueName then max (sliced hoistWeights.call f) 3 else 0) .payment := rfl

omit [FreshNames] in
/-- The names that the passes write are free at both charges, with the reserve at `#callValue`. -/
theorem written_free (sc : ElabScope) (f : String) (hf : TryPushCodings.Written f) :
    leadCharge sc f = 0 ∧ payCharge f = 0 := by
  have ne : f ≠ callValueName := fun eq => callable_written f hf (.inl eq)
  simp only [leadCharge, payCharge, charge, if_neg ne]
  refine ⟨LeadingCount.lead_other (PassCodings.coding_unwritten hf), ?_⟩
  by_cases lit : f = bytesLitName
  · subst lit; decide
  · exact PassPaymentCharges.sliced_free.free f hf lit

/-- Hoisting raises neither price: the assumption on the output relation. -/
structure Outputs (R : RawExpr → RawExpr → Prop) (sc : ElabScope) : Prop where
  leading : ∀ a a', R a a' → price (leadCharge sc) .leading a' ≤ price (leadCharge sc) .leading a
  payment : ∀ a a', R a a' → price payCharge .payment a' ≤ price payCharge .payment a

/-- **The condition of the first gap**: at both components the call of `f` is free, or `f` is
`#callValue`. -/
def Free (sc : ElabScope) (f : String) : Prop :=
  f = callValueName ∨ LeadingCount.lead sc f = 0 ∧ sliced hoistWeights.call f = 0

omit [FreshNames] in
theorem Free.enter {f : String} (free : Free sc f) :
    leadCharge sc f ≤ (if f = callValueName then max (LeadingCount.lead sc f) 1 else 0) ∧
    payCharge f ≤ (if f = callValueName then max (sliced hoistWeights.call f) 3 else 0) := by
  rcases free with rfl | ⟨a, b⟩
  · simp [leadCharge, payCharge, charge]
  · by_cases hf : f = callValueName <;> simp [leadCharge, payCharge, charge, hf, a, b]

omit [FreshNames] in
/-- **No coding built-in is free** where neither it nor a name that it shares its count with is declared. -/
theorem coder_charged {f : String} (coder : f ∈ CallCodings.coders)
    (builtin : sc.funs.all (·.1 != f) = true)
    (partners : (LeadingCount.shares f).all (CallCodings.coding sc) = true) : ¬ Free sc f := by
  rintro (rfl | ⟨free, -⟩)
  · exact absurd coder (by decide)
  · rw [LeadingCount.lead_one coder builtin partners] at free; cases free

omit [FreshNames] in
private theorem lead_free (f : String) (hf : TryPushCodings.Written f) : leadCharge sc f = 0 :=
  (written_free sc f hf).1
omit [FreshNames] in
private theorem pay_free (f : String) (hf : TryPushCodings.Written f) : payCharge f = 0 :=
  (written_free { funs := [] } f hf).2

/-- `value` at both components. -/
def Below₂ (i j : Call) (sc : ElabScope) : Prop :=
  value leading i sc ≤ value leading j sc ∧ value payment i sc ≤ value payment j sc

omit [FreshNames] in
theorem pair_falls {q : Call → ElabScope → Nat} {j : Call} (low : Below₂ i j sc)
    (tie : value leading i sc = value leading j sc → value payment i sc = value payment j sc →
      q i sc < q j sc) :
    WellFoundedRelation.rel (pair (pair (value leading) (value payment)) q i sc)
      (pair (pair (value leading) (value payment)) q j sc) := by
  refine rel_iff.mpr ?_
  rcases Nat.lt_or_eq_of_le low.1 with a | a
  · exact .inl (rel_iff.mpr (.inl a))
  · rcases Nat.lt_or_eq_of_le low.2 with b | b
    · exact .inl (rel_iff.mpr (.inr ⟨a, b⟩))
    · exact .inr ⟨Prod.ext a b, tie a b⟩

/-- **A call of a name**: `value` does not rise, for the leading count and for the payment, from the
statement to any request in `Reached` on the route that keeps the name, if the outputs of hoisting cost no
more and a built-in that is hoisted whole is free. -/
theorem named_stays (out : Outputs R sc) {f : String} {args as : List RawExpr}
    (prep : NamedPrepared C sc Γ f args as) (q : Reached C R sc (.call (.name f) as) i)
    (free : undeclared sc f = true → wholeBuiltin f = true → Free sc f) :
    Below₂ i (.stmt (.call (.name f) args)) sc :=
  ⟨reached_le (at_leading sc) lead_free out.leading q
      (fun _ _ eq a b => by cases eq; exact (free a b).enter.1)
      (.inr ⟨_, _, rfl, (named_bounds (at_leading sc) lead_free f args).1 as prep⟩),
    reached_le (at_payment sc) pay_free out.payment q
      (fun _ _ eq a b => by cases eq; exact (free a b).enter.2)
      (.inr ⟨_, _, rfl, (named_bounds (at_payment sc) pay_free f args).1 as prep⟩)⟩

/-- **A discarded built-in** that is free. -/
theorem discard_stays (out : Outputs R sc) {f : String} {args : List RawExpr} {e : RawExpr}
    (prep : DiscardPrepared C sc Γ f args e) (q : Requests C R e i) (free : Free sc f) :
    Below₂ i (.stmt (.call (.name f) args)) sc :=
  ⟨Nat.le_trans (request_le (at_leading sc) lead_free out.leading q)
      ((named_bounds (at_leading sc) lead_free f args).2 e prep free.enter.1),
    Nat.le_trans (request_le (at_payment sc) pay_free out.payment q)
      ((named_bounds (at_payment sc) pay_free f args).2 e prep free.enter.2)⟩

omit [FreshNames] in
/-- A bound on a prepared call of `#callValue` is strict at the requests of its arguments. -/
theorem value_drops (out : Outputs R sc) {as : List RawExpr} (q : Argument C R as i) {n m : Nat}
    (a : max (LeadingCount.lead sc callValueName) 1 + most (price (leadCharge sc) .leading) as ≤ n)
    (b : max (sliced hoistWeights.call callValueName) 3 + most (price payCharge .payment) as ≤ m) :
    value leading i sc < n ∧ value payment i sc < m := by
  have a' := argument_drop (at_leading sc) lead_free out.leading (f := callValueName) q
  have b' := argument_drop (at_payment sc) pay_free out.payment (f := callValueName) q
  simp only [if_true] at a' b'; omega

/-- **A call of `#callValue` by its name drops both components to its arguments.** -/
theorem named_drops (out : Outputs R sc) {args as : List RawExpr}
    (prep : NamedPrepared C sc Γ callValueName args as) (q : Argument C R as i) :
    value leading i sc < value leading (.stmt (.call (.name callValueName) args)) sc ∧
    value payment i sc < value payment (.stmt (.call (.name callValueName) args)) sc :=
  value_drops out q ((named_bounds (at_leading sc) lead_free _ args).1 as prep)
    ((named_bounds (at_payment sc) pay_free _ args).1 as prep)

/-- **The comparisons of `StatementNamedCallGeneralOrder.callName`** at the two reserved components
before a last one `q`, which has to drop only where both of them tie. -/
theorem named_comparisons {q : Call → ElabScope → Nat} (out : Outputs R sc) {f : String}
    {args : List RawExpr}
    (free : StatementNamedCallGeneralOrder.discardedBuiltin C f = true ∨
      undeclared sc f = true ∧ wholeBuiltin f = true → Free sc f)
    (tie : ∀ i, (∃ as, NamedPrepared C sc Γ f args as ∧ Reached C R sc (.call (.name f) as) i) ∨
        (∃ e, DiscardPrepared C sc Γ f args e ∧ Requests C R e i) →
      value leading i sc = value leading (.stmt (.call (.name f) args)) sc →
      value payment i sc = value payment (.stmt (.call (.name f) args)) sc →
      q i sc < q (.stmt (.call (.name f) args)) sc) :
    Comparisons C R (pair (pair (value leading) (value payment)) q) f args sc Γ := by
  have fall {i} (at_i : (∃ as, NamedPrepared C sc Γ f args as ∧ Reached C R sc (.call (.name f) as) i) ∨
      ∃ e, DiscardPrepared C sc Γ f args e ∧ Requests C R e i) :
      WellFoundedRelation.rel (pair (pair (value leading) (value payment)) q i sc)
        (pair (pair (value leading) (value payment)) q (.stmt (.call (.name f) args)) sc) := by
    have low : Below₂ i (.stmt (.call (.name f) args)) sc := by
      rcases at_i with ⟨as, prep, r⟩ | ⟨e, prep, r⟩
      · exact named_stays out prep r fun a b => free (.inr ⟨a, b⟩)
      · exact discard_stays out prep r (free (.inl prep.choose_spec.choose_spec.choose_spec.1))
    exact pair_falls low (tie i at_i)
  exact {
    discard := fun e prep i r => fall (.inr ⟨e, prep, r⟩)
    builtin := fun as prep a b i r => fall (.inl ⟨as, prep, .builtin a b r⟩)
    modular := fun op a b k prep x y mod i r => fall (.inl ⟨_, prep, .modular x y mod r⟩)
    argument := fun as prep x a ha i r => fall (.inl ⟨as, prep, .argument x ha r⟩)
    lateCopy := fun as prep a b c T y x => fall (.inl ⟨as, prep, .lateCopy a b c T y x⟩)
    ordinary := fun as prep a b as' r l => fall (.inl ⟨as, prep, .ordinary a b r l⟩)
    constructor := fun as prep a eq top as' r l => by
      subst eq; exact fall (.inl ⟨as, prep, .constructor a top r l⟩) }

/-- The requests of a call through another callee than a name, after its passes: those of
`StatementComputedCallGeneralOrder.Comparisons`. -/
inductive Indirect (C : Contract) (R : RawExpr → RawExpr → Prop) : RawStmt → Call → Prop
  | builtin {es e i} : e ∈ es → Requests C R e i → Indirect C R (.eval es) i
  | argument {as i} : Argument C R as i → Indirect C R (.call (.name callValueName) as) i
  | dispatch {as as'} : HoistCallTailDecreases.Prepared R as as' → as'.length ≤ as.length → Indirect C R
      (.call (.name callValueName) as) (.callRet callValueName as' none 256 false false false false)

/-- **A call through another callee than a name, `push`, `pop` or `transfer`**, under `Outputs`, and
`Free` at a built-in member: `value` does not rise from the statement to any request in `Indirect`, and
drops at both components to those of the arguments of `#callValue`. -/
theorem computed_stays (out : Outputs R sc) {e : RawExpr} {args : List RawExpr} {routed : RawStmt}
    (name : ∀ x, e ≠ .name x)
    (kept : ∀ b m, e = .field b m → ["push", "pop", "transfer"].contains m = false)
    (free : ∀ n m, e = .field (.name n) m → builtinMember n m = true → Free sc (n ++ "." ++ m))
    (prep : PreparedCall C sc Γ (.call e args) routed s') :
    (∀ i, Indirect C R s' i → Below₂ i (.stmt (.call e args)) sc) ∧
    ∀ as, s' = .call (.name callValueName) as → ∀ i, Argument C R as i →
      value leading i sc < value leading (.stmt (.call e args)) sc ∧
      value payment i sc < value payment (.stmt (.call e args)) sc := by
  have a := prepared_call (at_leading sc) lead_free name kept (fun n m eq b => (free n m eq b).enter.1) prep
  have b := prepared_call (at_payment sc) pay_free name kept (fun n m eq b => (free n m eq b).enter.2) prep
  rcases a with ⟨o, rfl, a⟩ | ⟨as, rfl, a⟩ <;> rcases b with ⟨_, eq, b⟩ | ⟨_, eq, b⟩ <;> cases eq
  · refine ⟨fun i q => ?_, nofun⟩
    cases q with
    | builtin mem q =>
      cases List.mem_singleton.mp mem
      exact ⟨Nat.le_trans (request_le (at_leading sc) lead_free out.leading q) a,
        Nat.le_trans (request_le (at_payment sc) pay_free out.payment q) b⟩
  · have drops {i} (q : Argument C R as i) := value_drops out q a b
    refine ⟨fun i q => ?_, fun _ eq i q => by cases eq; exact drops q⟩
    cases q with
    | argument q => exact ⟨Nat.le_of_lt (drops q).1, Nat.le_of_lt (drops q).2⟩
    | dispatch q _ => exact ⟨Nat.le_trans (dispatch_le (at_leading sc) out.leading q ..) a,
        Nat.le_trans (dispatch_le (at_payment sc) out.payment q ..) b⟩

/-- **The comparisons of `StatementComputedCallGeneralOrder.callMember` and `callValue`** at the two
reserved components before a last one `q`, which has to drop only where both of them tie. -/
theorem computed_comparisons {q : Call → ElabScope → Nat} (out : Outputs R sc)
    (within : AnyHoistV2.WithinV2 C R (pair (pair (value leading) (value payment)) q))
    {e : RawExpr} {args : List RawExpr} (name : ∀ x, e ≠ .name x)
    (kept : ∀ b m, e = .field b m → ["push", "pop", "transfer"].contains m = false)
    (free : ∀ n m, e = .field (.name n) m → builtinMember n m = true → Free sc (n ++ "." ++ m))
    (tie : ∀ i, (∃ routed ready, PreparedCall C sc Γ (.call e args) routed ready ∧ Indirect C R ready i) →
      value leading i sc = value leading (.stmt (.call e args)) sc →
      value payment i sc = value payment (.stmt (.call e args)) sc →
      q i sc < q (.stmt (.call e args)) sc) :
    StatementComputedCallGeneralOrder.Comparisons C R
      (pair (pair (value leading) (value payment)) q) (.call e args) sc Γ := by
  have fall {i routed ready} (prep : PreparedCall C sc Γ (.call e args) routed ready)
      (r : Indirect C R ready i) := pair_falls ((computed_stays out name kept free prep).1 i r)
    (tie i ⟨_, _, prep, r⟩)
  exact {
    builtin := fun _ _ prep _ mem _ r _ _ _ _ _ => fall prep (.builtin mem r)
    argument := fun _ _ prep _ mem _ r _ _ _ _ _ => fall prep (.argument (.operand mem r))
    lateCopy := fun _ _ prep T y x _ _ _ _ _ => fall prep (.argument (.copy T y x))
    dispatch := fun _ _ prep _ _ _ _ _ _ run => fall prep (.dispatch
      (HoistCallTailDecreases.prepared_of_outputs
        (fun e sc st m o st' m' run => within e sc o ⟨st, m, st', m', run⟩) _ _ _ _ _ _ _ _ _ run)
      (HoistCallTailDecreases.prepared_length _ _ _ _ _ _ _ _ _ _ run)) }
end Comparisons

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
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementCallReserve.named_comparisons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms named_comparisons
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementCallReserve.computed_comparisons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms computed_comparisons

end Solidity.ElabKnotLaws.RankClosed.StatementCallReserve
