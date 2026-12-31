import Solidity.Correctness.Elab.KnotStable.CallDecreases.Assembly
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTupleLast
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementClosed
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleClosed
import Solidity.Correctness.Elab.KnotStable.RankCompose
import Solidity.Correctness.Elab.UncheckedNegationEntryV2
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Leaves
import Solidity.Syntax.Elab.UncheckedQuotRemProducerV2.CaptureLaws

/-!
# Tuple calls of functions named like `bytesN`, `bytes`, `string` or `#callValue`

`EntryTupleLast.arm_bounds` asks that no function in scope has a `special` name. This module treats the special names, in the turn and the
last component only: the stays of the earlier components are hypotheses, and `bool8_rises` is not repeated.

| candidate | its tuple call | result |
|---|---|---|
| `bytes`, `string` | at names, becomes a name (`converted`), which no dispatch rewrites | a drop, `special_bounds` |
| `#callValue` | keeps its arguments (`value_keeps`); a dispatch passes on one less (`chain_next`) | a drop, `special_bounds` |
| `bytesN` | becomes `uintM(v)`, which a local named `uintM` dispatches again | no order: `never_ends`, `no_stmt` |

* **The drop.** `next t` puts a tier and an argument count between the turn and a base `t`. At `rank d (next t)`, `special_bounds` is
  `arm_bounds` with the weaker exclusion of `bytesN` alone. `next_carries` keeps the drops of `t` between calls without a tuple statement.
* **The endless run**, in the contract `demo` with a local `uint32` of type `function(uint)returns(uint,uint)`:
  `(a, b) = bytes4(z);`, then `if (uint32 == 1) { (a, b) = bytes4(se0); } else { revert(); }`, then `(a, b) = bytes4(se0);`, and so on. Each
  round declares one local and raises the counter by one; after the first round the scope stays the same. `never_ends` proves that each site
  `Asks` for the next, so that every certificate of a site, over a knot of production steps, contains the next one (`Asks.mem`).
* **What fails**, for every potential in every well-founded order. `no_stmt`: `StmtSelectedDecreases`, which is the field `stmt` of
  `RankOpen`, `RankDecreases` and `RankDecreasesV2`; so these three, and `StatementFamilies`. `no_tuple`: beside `out`, `branch` and `hoist`
  of `StatementClosed.families`, its input `Open` (by the field `tupleAssign`) and `StatementTupleClosed.Comparisons`. `no_potential`: no
  potential of whole sites drops wherever `Asks` holds, either.
* **What does not fail.** `Endless.stable`: the equation of `ElabV2.Stable` holds at these sites for every `p`, as the knot refuses there on
  both sides. So the run refutes the premise on ranks, not the stability, which is not proved here for the other sites.
  `Solidity.Goals.elabKernelTotal` is neither proved nor refuted here.
* **Elsewhere.** The `#guard`s run the calls for one value and the call statements, listed there: none goes on. A scalar `uintM(v)` is read as a
  conversion before a local of that name. The runs are examples, not a proof for every statement.

`bytes4` and `uint32` are reserved words of Solidity, so no source file declares them; `Contract` and `ECtx` admit both names.
**Conditional**: the theorems on `demo` assume `canonFnTy [] sig = sig`, as `canonFnTy` is `partial`; a `#guard` runs the equation.
They use the default names `se0`, `se1`, … of `FreshNames`; other choices of fresh names are not treated.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryTupleSpecial
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.StmtDecreases DispatchReserve CallDispatchConditional CallArm
open HoistCallTailDecreases (Requests)
open StatementLexLift (Stays)
open StatementTupleDispatch (tree DispatchBounds)
open StatementTupleCallTernary (ArmBounds)
open ReasonTrailing (Passes)
open EntryTupleLast
open StmtTraceExistence StmtArmConditional
open StatementCasesV2 (Always StatementFamilies)
open UncheckedNegationEntryV2 (traceV2_agree_sites)
open Correctness.Lowering.Total.FunctionTypeParserLaws (startsWith_lit)
open Correctness.Lowering.Total.FunctionTypeParserLaws.Str (drop_mk)
open Correctness.Lowering.Total.FunctionTypeRoundTrip (bytesTy?_mk)
variable {C : Contract} {sc : ElabScope} {r r' : RawExpr} {f g : String} {as bs actuals args : List RawExpr} {Γ : ECtx}
  {s s' : RawStmt} {i : Call} {ts : List (Option RawExpr)} {cands : List (String × Nat)}
  {α β : Type} [WellFoundedRelation α] [WellFoundedRelation β] {d : Call → ElabScope → α} {t : Call → ElabScope → β}


/-! ## The layer after the turn -/
section Drop
def isName : RawExpr → Bool | .name _ => true | _ => false
/-- What a right side may still become: 0 a call that no dispatch rewrites, namely of a settled name, or of `bytes` or `string` at names;
1 a call of a declared `#callValue`, which may be dispatched on its first argument; 2 any other. -/
def tier (sc : ElabScope) : RawExpr → Nat
  | .call g as =>
    if sc.funs.any (·.1 == g) then
      if dynBytesTy g then if as.all isName then 0 else 2
      else if g == callValueName then 1 else if special g then 2 else 0
    else 2
  | _ => 2
/-- The arguments of a call of `#callValue`: a dispatch on the first one passes on the others. -/
def count : RawExpr → Nat | .call g as => if g == callValueName then as.length else 0 | _ => 0
/-- **The component** over a base `t`: the largest tier and count of the tuple statements in a call, then `t`. -/
def next (t : Call → ElabScope → β) (i : Call) (sc : ElabScope) : (Nat × Nat) × β :=
  (match i with | .stmt s => (deep (tier sc) s, deep count s) | _ => (0, 0), t i sc)
private theorem deep_zero (h : RawExpr → Nat) (s : RawStmt) (z : deep (forks · + 1) s ≤ 0) : deep h s ≤ 0 := by
  have z := deep_le.mp z
  refine deep_le.mpr ⟨?_, fun b hb u hu => ?_⟩
  · cases e : source? s <;> simp [e] at z ⊢
  · have := (ElabV2.mem_le hu).2.2; have := (ElabV2.block_le hb).2.2
    exact deep_zero h u (z.2 b hb u hu)
termination_by CalleeKernel.stmtWeight s
omit [WellFoundedRelation β] in
/-- **What contains no tuple statement** has the least layer. -/
theorem next_free (free : turn i sc = (0, 0)) : next t i sc = ((0, 0), t i sc) := by
  cases i with
  | stmt s =>
    have zero h := Nat.le_zero.mp (deep_zero h s (Nat.le_of_eq (Prod.mk.inj free).1))
    simp [next, zero]
  | _ => rfl
/-- **From a call without a tuple statement to another**, a drop of `t` is one of the rank where `d` drops or ties. -/
theorem next_carries {j : Call} {sc' : ElabScope} (stay : Stays d i sc' (d j sc)) (hi : turn i sc' = (0, 0)) (hj : turn j sc = (0, 0))
    (low : WellFoundedRelation.rel (t i sc') (t j sc)) : WellFoundedRelation.rel (rank d (next t) i sc') (rank d (next t) j sc) := by
  refine Prod.lex_def.mpr (stay.imp_right (⟨·, Prod.lex_def.mpr (.inr ⟨hi.trans hj.symm, ?_⟩)⟩))
  show WellFoundedRelation.rel (next t i sc') (next t j sc); rw [next_free hi, next_free hj]; exact .right _ low
/-! ## The passes keep the special names -/
private theorem maps_length {A B : Type} {F : A → Except String B} {xs ys} (run : List.mapM F xs = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases run; rfl
  | cons a as ih =>
    rw [List.mapM_cons] at run; obtain ⟨b, _, run⟩ := bind_ok run; obtain ⟨cs, hs, run⟩ := bind_ok run; cases run; simp [ih hs]
private theorem maps_names {F : RawExpr → Except String RawExpr} (run : as.mapM F = .ok bs)
    (names : ∀ x b, F (.name x) = .ok b → isName b) (all : as.all isName) : bs.all isName := by
  induction as generalizing bs with
  | nil => cases run; rfl
  | cons a as ih =>
    rw [List.mapM_cons] at run; obtain ⟨b, hb, run⟩ := bind_ok run; obtain ⟨cs, hs, run⟩ := bind_ok run; cases run
    simp only [List.all_cons, Bool.and_eq_true] at all ⊢; refine ⟨?_, ih hs all.2⟩
    cases a <;> simp only [isName, Bool.false_eq_true, false_and] at all; exact names _ _ hb
private theorem order_keeps (scope : sc.funs.any (·.1 == g) = true) {e} (run : (RawExpr.call g as).orderNamed sc.funs = .ok e) :
    ∃ bs, e = .call g bs ∧ bs.length = as.length ∧ (as.all isName → bs.all isName) := by
  obtain ⟨n, fuel⟩ : ∃ n, RawExpr.mapMSlack + (RawExpr.call g as).fuel = n + 1 :=
    ⟨_, (Nat.sub_add_cancel (by simp only [RawExpr.mapMSlack]; omega)).symm⟩
  unfold RawExpr.orderNamed RawExpr.mapM at run; rw [fuel, RawExpr.mapMFuel_succ] at run
  obtain ⟨_, first, run⟩ := bind_ok run; dsimp only at first; rw [if_pos scope] at first; cases first
  obtain ⟨bs, many, run⟩ := bind_ok run; cases run; refine ⟨bs, rfl, maps_length many, maps_names many fun x b h => ?_⟩
  cases n with
  | zero => cases h
  | succ n => rw [RawExpr.mapMFuel_succ] at h; cases h; rfl
/-- The three names meet none of the special cases of the passes but their own. -/
private theorem quiet (h : g = callValueName ∨ g = "bytes" ∨ g = "string") : bytesTy? g = none ∧ (g == "abi.encodeCall") = false ∧
    encodeBuiltin g = false ∧ g ≠ "#array" ∧ g.startsWith "#bytesPrefix" = false ∧ (g == "string.concat") = false ∧
    (g == "bytes.concat") = false ∧ (g == "erc7201") = false := by
  rcases h with rfl | rfl | rfl <;>
    refine ⟨(bytesTy?_mk _).trans (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
variable [FreshNames]
/-- **A call of a declared `#callValue`** keeps its head and the number of its arguments. -/
theorem value_keeps (scope : sc.funs.any (·.1 == callValueName) = true) (pass : Passes C sc Γ (.call callValueName as) r') :
    ∃ bs, r' = .call callValueName bs ∧ bs.length = as.length := by
  obtain ⟨w₁, w₂, w₃, h₁, h₂, h₃, h₄⟩ := pass; obtain ⟨b1, rfl, l1, -⟩ := order_keeps scope h₁
  obtain ⟨e9, e1, e2, e4, e5, e6, e7, e8⟩ := quiet (g := callValueName) (.inl rfl)
  obtain ⟨b2, rfl, l2⟩ : ∃ bs, w₂ = RawExpr.call callValueName bs ∧ bs.length = b1.length := by
    cases b1 with
    | nil => rw [fnPure_call_nil] at h₂; cases h₂; exact ⟨_, rfl, rfl⟩
    | cons h b1 =>
      rw [fnPure_callValue C Γ _ h b1 (by simp [e1]) (by simp [e2]) (by decide)] at h₂
      split at h₂ <;> obtain ⟨_, _, h₂⟩ := bind_ok h₂ <;> obtain ⟨_, hs, h₂⟩ := bind_ok h₂
      · obtain ⟨_, hs, h₂⟩ := bind_ok h₂; cases h₂; exact ⟨_, rfl, by simp [maps_length hs]⟩
      · cases h₂; exact ⟨_, rfl, by simp [maps_length hs]⟩
  obtain ⟨b3, rfl, l3⟩ : ∃ bs, w₃ = RawExpr.call callValueName bs ∧ bs.length = b2.length := by
    rw [bytesPure_call C Γ _ b2 e4] at h₃
    simp only [e2, e5, e6, e7, e8, e9, show dynBytesTy callValueName = false by decide,
      Bool.false_and, Bool.false_eq_true, if_false, pure_bind] at h₃
    obtain ⟨cs, hs, h₃⟩ := bind_ok h₃; have l := maps_length hs; repeat' split at h₃
    · cases h₃; exact ⟨_, rfl, l⟩
    · obtain ⟨ds, hd, h₃⟩ := bind_ok h₃; cases h₃; rename_i d _ arity _
      exact ⟨_, rfl, (maps_length hd).trans (by simp only [List.length_zip]; simp at arity; omega)⟩
    · cases h₃; exact ⟨_, rfl, l⟩
  rw [narrowPure_call] at h₄; obtain ⟨b4, hs, h₄⟩ := bind_ok h₄; cases h₄; have := maps_length hs; exact ⟨_, rfl, by omega⟩
/-- **A declared `bytes` or `string` at names** becomes a name: the passes read the conversion, whatever the function is. -/
theorem converted (scope : sc.funs.any (·.1 == g) = true) (dyn : dynBytesTy g = true) (names : as.all isName = true)
    (pass : Passes C sc Γ (.call g as) r') : isName r' := by
  obtain ⟨w₁, w₂, w₃, h₁, h₂, h₃, h₄⟩ := pass; obtain ⟨b1, rfl, -, n1⟩ := order_keeps scope h₁; replace n1 := n1 names
  have either : g = "bytes" ∨ g = "string" := by simpa [dynBytesTy] using dyn
  obtain ⟨e9, e1, e2, e4, e5, e6, e7, e8⟩ := quiet (.inr either)
  obtain ⟨b2, rfl, n2⟩ : ∃ bs, w₂ = RawExpr.call g bs ∧ bs.all isName = true := by
    cases b1 with
    | nil => rw [fnPure_call_nil] at h₂; cases h₂; exact ⟨_, rfl, rfl⟩
    | cons h b1 =>
      rw [fnPure_call_cons C Γ _ h b1 (by simp [e1]) (by simp [e2]) (by rcases either with rfl | rfl <;> decide)] at h₂
      obtain ⟨b, hb, h₂⟩ := bind_ok h₂; obtain ⟨cs, hs, h₂⟩ := bind_ok h₂; cases h₂
      refine ⟨_, rfl, maps_names (as := h :: b1) (F := fnPure C Γ) ?_ (fun x b h => ?_) n1⟩
      · rw [List.mapM_cons, hb, hs]; rfl
      · rw [(fnPure_other C Γ).2.1] at h; cases h; rfl
  rw [bytesPure_call C Γ _ b2 e4] at h₃
  simp only [e2, e5, e6, e7, e8, e9, dyn, Bool.false_and, Bool.false_eq_true, if_false, if_true, pure_bind] at h₃
  obtain ⟨cs, hs, h₃⟩ := bind_ok h₃
  have n3 := maps_names hs (fun x b h => by rw [(bytesPure_other C Γ).2.1] at h; cases h; rfl) n2; split at h₃ <;> cases h₃
  simp only [List.all_cons, List.all_nil, Bool.and_true] at n3; cases w₃ <;> simp only [isName, Bool.false_eq_true] at n3
  rw [(narrowPure_other C _ Γ).2.1] at h₄; cases h₄; rfl
/-- What a prepared right side that can be dispatched came from. -/
private theorem remains (pass : Passes C sc Γ r (.call f args)) (via : sc.funs.any (·.1 == f) = false ∨ f = callValueName) :
    kind sc r = 1 ∧ (tier sc r = 2 ∨ tier sc r = 1 ∧ f = callValueName ∧ sc.funs.any (·.1 == f) = true ∧ args.length ≤ count r) := by
  cases r with
  | call g as =>
    by_cases scope : sc.funs.any (·.1 == g) = true
    case neg => exact ⟨by simp [kind, settledName, scope], .inl (by simp [tier, scope])⟩
    by_cases dyn : dynBytesTy g = true
    · refine ⟨by simp [kind, settledName, special, dyn], .inl ?_⟩
      by_cases names : as.all isName = true
      · cases converted scope dyn names pass
      · simp [tier, scope, dyn, names]
    by_cases value : g = callValueName
    · subst value; obtain ⟨_, eq, len⟩ := value_keeps scope pass; cases eq
      exact ⟨by simp [kind, settledName, special], .inr ⟨by simp [tier, scope, dyn], rfl, scope, by simp [count, len]⟩⟩
    by_cases other : special g = true
    · exact ⟨by simp [kind, settledName, other], .inl (by simp [tier, scope, dyn, value, other])⟩
    · obtain ⟨_, eq⟩ := head_keeps (by simp [settledName, scope, other]) pass; cases eq
      exact (via.elim (by simp [scope]) value).elim
  | _ => exact ⟨rfl, .inl rfl⟩
/-! ## The drop -/
omit [FreshNames] in
private theorem lex {a b x y : Nat} (h : a < x ∨ a ≤ x ∧ b < y) : WellFoundedRelation.rel (a, b) (x, y) :=
  Prod.lex_def.mpr (by show a < x ∨ a = x ∧ b < y; omega)
/-- **The chain of a dispatch**, of a name out of scope or of a function value, falls: the turn of `EntryTupleLast` does not rise, and
where it ties the tier and the count fall. No function in scope is named `bytesN`. -/
theorem chain_next (prep : Prepared C sc Γ s s') (hs : source? s = some r) (to : source? s' = some (.call f args))
    (via : sc.funs.any (·.1 == f) = false ∨ f = callValueName ∧ actuals.length < args.length) (names : DispatchNames actuals) (z : String)
    (scope : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) (plain : ∀ g, sc.funs.any (·.1 == g) = true → bytesTy? g = none) :
    WellFoundedRelation.rel (settled (next t) (.stmt (tree ts (.name z) actuals cands (StatementTupleDispatch.failure sc))) sc)
      (settled (next t) (.stmt s) sc) := by
  obtain ⟨_, eq, pass⟩ := prepared_source prep hs; cases to.symm.trans eq; obtain ⟨one, left⟩ := remains pass (via.imp_right And.left)
  have stop : StatementTupleDispatch.failure sc = .revert ∨ StatementTupleDispatch.failure sc = panicRevert := by
    unfold StatementTupleDispatch.failure; split <;> simp
  have all : actuals.all isName = true := List.all_eq_true.mpr fun a ha => by obtain ⟨_, rfl⟩ := names a ha; rfl
  generalize hu : tree ts (.name z) actuals cands (StatementTupleDispatch.failure sc) = u
  have f0 : deep (forks · + 1) u ≤ 1 := hu ▸ chain_deep (fun c _ => by
    have : forksList actuals ≤ 0 := forksList_le.2 fun a ha => by obtain ⟨_, rfl⟩ := names a ha; exact Nat.le_refl _
    simpa [forks] using this) stop
  have k0 : deep (kind sc) u ≤ 1 := hu ▸ chain_deep (fun c _ => by simp only [kind]; split <;> omega) stop
  have t0 : deep (tier sc) u ≤ 1 := hu ▸ chain_deep (fun c hc => by
    simp only [tier, scope c hc, all, special, plain _ (scope c hc)]; cases dynBytesTy c.1 <;> cases c.1 == callValueName <;> decide) stop
  have c0 : deep count u ≤ actuals.length := hu ▸ chain_deep (fun c _ => by simp only [count]; split <;> omega) stop
  have f1 := deep_own (forks · + 1) hs; have k1 := deep_own (kind sc) hs
  have t1 := deep_own (tier sc) hs; have c1 := deep_own count hs; dsimp only at f1
  have low : WellFoundedRelation.rel (deep (tier sc) u, deep count u) (deep (tier sc) s, deep count s) := lex (by
    rcases left with two | ⟨one, rfl, inside, len⟩; · exact .inl (by omega)
    rcases via with out | ⟨-, short⟩; · rw [out] at inside; cases inside
    exact .inr ⟨by omega, by omega⟩)
  by_cases tie : turn (.stmt u) sc = turn (.stmt s) sc
  · exact Prod.lex_def.mpr (.inr ⟨tie, .left _ _ low⟩)
  · refine Prod.lex_def.mpr (.inl (lex ?_)); simp only [turn, Prod.mk.injEq] at tie; omega
/-- **The premise `low`** of `StatementTupleCallTernary.tupleAssign` and `tupleDecl` where no function in scope is named `bytesN`; it
may be named `bytes`, `string` or `#callValue`, which `EntryTupleLast.arm_bounds` excludes. The stays of `d` stay hypotheses. -/
theorem special_bounds {R : RawExpr → RawExpr → Prop} (prep : Prepared C sc Γ s s') (hs : source? s = some r) (to : source? s' = some r')
    (form : r' matches .call .. | .ternary ..) (plain : ∀ g, sc.funs.any (·.1 == g) = true → bytesTy? g = none)
    (stay : ∀ i, Asked C R sc ts r' i → Stays d i sc (d (.stmt s) sc)) :
    ArmBounds C R sc ts (rank d (next t)) (rank d (next t) (.stmt s) sc) r' := by
  have free {i} (q : Asked C R sc ts r' i) (z : turn i sc = (0, 0)) := rank_falls (t := next t) (stay i q) (free_falls hs z)
  cases r' <;> try cases form
  case ternary c a b => exact .ternary (rank_falls (stay _ (.split c a b)) (split_falls prep hs to))
  case call f args =>
    have dispatch {h ty rest} (sub : ∀ a ∈ rest, a ∈ args)
        (via : sc.funs.any (·.1 == f) = false ∨ f = callValueName ∧ rest.length < args.length) :
        DispatchBounds C (rank d (next t)) (rank d (next t) (.stmt s) sc) sc ts h ty rest := by
      refine ⟨fun _ _ ho u hu => ?_, fun sig hc ho => ?_⟩
      · have cap := (shape_captures (dispatchCaptures_shape C sc _ _ _ _ _ ho) (Operand (.name h :: rest))
          (.inl (.head _)) (fun a ha => .inl (.tail _ ha)) fun z => .inr ⟨z, rfl⟩).1 u hu
        refine free (.capture sub cap) ?_; obtain ⟨_, _, _, _, rfl | rfl | rfl⟩ := cap <;> simp [turn, deep_flat, RawStmt.blocks, source?]
      · obtain ⟨_, _, _, tag, trace, _⟩ := dispatchCaptures_shape C sc _ _ _ _ _ ho
        have scope := (internalCandidates_out C hc).2; obtain ⟨names, len⟩ := trace.names_length
        obtain ⟨z, rfl⟩ : ∃ z, _ = RawExpr.name z := by
          unfold DispatchTag at tag; split at tag; · exact ⟨_, tag.choose_spec.2⟩
          exact ⟨_, tag.2⟩
        have := sig.arguments; have len : _ = rest.length := len.trans (by simp only [List.length_zip]; omega)
        exact Prod.lex_def.mpr ((stay _ (.chain z names scope)).imp_right (⟨·, chain_next prep hs to (len ▸ via) names z scope plain⟩))
    refine .call ⟨fun _ _ _ => ⟨fun a ha i q => free (.argument ha q) (requests_tie (sc := sc) q), fun _ _ T y x => free (.copy T y x) ?_,
      fun as p l => free (.result p l) rfl, fun rs _ l q u m => free (.write _ (List.of_mem_zip m).1) ?_⟩, ?_, ?_⟩
    iterate 2 simp [turn, deep_flat, RawStmt.blocks, source?]
    · rintro _ h rest ty rfl rfl _ n
      exact ⟨free (.callee _ _) (by simp [turn, deep_flat, RawStmt.blocks, source?]), dispatch (fun _ => .tail _) (.inr ⟨rfl, by simp⟩)⟩
    · exact fun _ ty _ no _ => dispatch (fun _ => id) (.inl (by simpa using no))
end Drop

section Route
open Correctness.Lowering.Total.FunctionTypeParserLaws UncheckedQuotRemProducerV2
/-- The type of the local `uint32` and of the function `bytes4`. -/
abbrev sig : String := "function(uint)returns(uint,uint)"
def bytes4 : FunDecl := { params := [("x", .prim .uint)], rets := [("r", .prim .uint), ("s", .prim .uint)], body := [] }
/-- **The contract**: `function bytes4(uint x) returns (uint r, uint s) {}` and nothing else. -/
def demo : Contract := { vars := [], funs := [("bytes4", bytes4)] }
abbrev targets : List (Option RawExpr) := [some (.name "a"), some (.name "b")]
/-- `(a, b) = bytes4(v);` -/
abbrev loop (v : String) : RawStmt := .tupleAssign targets (.call "bytes4" [.name v])
/-- `uint32 == 1`, the tag test of the only candidate. -/
def cond : RawExpr := .binop .eqB (.name "uint32") (.num 1)
/-- `if (uint32 == 1) { (a, b) = bytes4(v); } else { revert(); }`, what the dispatch hands to the elaborator. -/
def test (v : String) : RawStmt := .ite cond [loop v] [.revert]
/-- `uint s = v;`, the capture before it. -/
def decl (v s : String) : RawStmt := .decl (.named "uint") s (some (.name v))
/-- The facts about a value local that a round reads. -/
structure Local (Γ : ECtx) (x : String) (ws : List (String × Nat)) : Prop where
  look : lookupBy x Γ = some (.val .uint 256 ws)
  ty : Γ.toNCtx.lookupTy (.ofName x) = some (.val .uint)
  idx : ∃ ix, Γ.toNCtx.idx (.ofName x) (.val .uint) = .ok ix
/-- The local `uint32` of the function type. -/
abbrev Tagged (Γ : ECtx) : Prop := Local Γ "uint32" [("#" ++ sig, 0)]
/-- The scopes of the rounds: they differ in `top` alone. -/
structure Plain (sc : ElabScope) : Prop where
  funs : sc.funs = demo.funs
  checked : sc.unchecked = false
  self : sc.selfFrame = false
  data : sc.retainFailureData = false
variable {Γ : ECtx} {v x : String} {ws : List (String × Nat)} {sc : ElabScope} {n : Nat} {m : CallMemo} {K : DecodeKnot demo} {s e : String}
/-! ### Running the elaborator -/
section Runs
variable {β γ : Type} {F : ElabM β} {G : β → ElabM γ} {st st' : ECtx × Nat} {m' : CallMemo} {a : β}
private theorem run (h : F sc st m = .ok ((a, st'), m')) : (F >>= G) sc st m = G a sc st' m' := by
  change (F sc st m >>= fun r => G r.1.1 sc r.1.2 r.2) = _; rw [h]; rfl
private theorem fails (h : F sc st m = .error e) : (F >>= G) sc st m = .error e := by
  change (F sc st m >>= fun r => G r.1.1 sc r.1.2 r.2) = _; rw [h]; rfl
private theorem still (a : β) (h : F sc st m = .ok ((a, st), m)) : (F >>= G) sc st m = G a sc st m := run h
private theorem lifted {x : Except String β} (h : x = .ok a) : (ElabM.lift x >>= G) sc st m = G a sc st m := by subst h; rfl
private theorem stateRun {x : ElabM β} {P : SProg demo} (h : x sc st m = .ok ((a, st'), m')) :
    (liftM x : StateT (SProg demo) ElabM β).run P sc st m = .ok (((a, P), st'), m') := by
  change (x sc st m >>= fun r => _) = _; rw [h]; rfl
private theorem readerRun (f : ElabScope → ElabScope) (x : ElabM β) : (withReader f x) sc st m = x (f sc) st m := rfl
end Runs
local macro "go" : tactic => `(tactic| repeat refine (run rfl).trans ?_)
local macro "step" t:term : tactic => `(tactic| refine (run $t).trans ?_)
local macro "pass" t:term : tactic => `(tactic| refine (lifted $t).trans ?_)
private theorem final (s : RawStmt) : (callBodyRec demo K).elabStmt1 s sc (Γ, n) m = elabStmt1With demo (callBodyRec demo K) s sc (Γ, n) m :=
  congrFun (congrFun (congrFun (StmtConditional.statementFinal_eq demo K s) sc) (Γ, n)) m
/-! ### The passes on the three statements -/
private theorem ordered {r : RawExpr} (h : r = .name v ∨ r = .call "bytes4" [.name v]) : r.orderNamed demo.funs = .ok r := by
  have fuel (e : RawExpr) : RawExpr.mapMSlack + e.fuel = (4294967294 + e.fuel) + 2 := by simp only [RawExpr.mapMSlack]; omega
  rcases h with rfl | rfl <;> simp only [RawExpr.orderNamed, RawExpr.mapM, fuel] <;> rfl
private theorem Local.bytes (h : Local Γ x ws) (free : ws = [] ∨ ws = [("#" ++ sig, 0)]) : bytesOf? demo Γ (.name x) = none := by
  rw [bytesOf?_name]; simp only [localBytes?, h.look]; rcases free with rfl | rfl <;> rfl
private theorem casts (h : Local Γ v []) : bytesPure demo Γ (.call "bytes4" [.name v]) = .ok (.call "uint32" [.name v]) := by
  have e2 : bytesTy? "bytes4" = some 4 := (bytesTy?_mk _).trans (by decide)
  have dyn : dynamicBytesExpr demo Γ (.name v) = false := by simp only [dynamicBytesExpr, exprShape, placeShape, widthPath?, h.look]; decide +kernel
  rw [bytesPure_call demo Γ _ _ (by decide)]
  simp [show "bytes4".startsWith "#bytesPrefix" = false by decide +kernel, e2, show tyName .uint 32 = "uint32" by decide +kernel, dyn,
    h.bytes (.inl rfl), (bytesPure_other demo Γ).2.1 v, RawExpr.bytesLit?]; rfl
private theorem mapped {f : RawExpr → Except String RawExpr} (names : ∀ x, f (.name x) = .ok (.name x)) {r r'} (h : f r = .ok r') :
    (RawStmt.tupleAssign targets r).mapExprsM f = .ok (.tupleAssign targets r') := by
  simp only [RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, Option.mapM, names, h]; rfl
private theorem mapDecl {f : RawExpr → Except String RawExpr} (h : f (.name v) = .ok (.name v)) : (decl v s).mapExprsM f = .ok (decl v s) := by
  simp only [decl, RawStmt.mapExprsM, Option.mapM, h]; rfl
private theorem mapTest {f : RawExpr → Except String RawExpr} (h : f cond = .ok cond) : (test s).mapExprsM f = .ok (test s) := by
  simp only [test, RawStmt.mapExprsM, h]; rfl
/-- **The tuple statement** refuses where its last step on `uint32(v)` does. -/
private theorem entry (g : Plain sc) (h : Local Γ v [])
    (tail : (callBodyRec demo K).elabTuple targets (.call "uint32" [.name v]) false sc (Γ, n) m = .error e) :
    knotF demo K (.stmt (loop v)) sc (Γ, n) m = .error e := by
  have fn : fnPure demo Γ (.call "bytes4" [.name v]) = .ok (.call "bytes4" [.name v]) := by
    rw [fnPure_call_cons demo Γ _ _ _ (by decide) (by decide) (by decide)]; simp only [(fnPure_other demo Γ).2.1, pure_bind, List.mapM_nil]; rfl
  have low : narrowPure demo false Γ (.call "uint32" [.name v]) = .ok (.call "uint32" [.name v]) := by
    rw [narrowPure_call]; simp [(narrowPure_other demo false Γ).2.1]; rfl
  refine (elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _).trans ?_; unfold elabStmtPWith; go
  pass (mapped (fun _ => g.funs ▸ ordered (.inl rfl)) (g.funs ▸ ordered (.inr rfl))); go
  pass (mapped (fnPure_other demo Γ).2.1 fn); go
  pass (show _ = Except.ok (RawStmt.tupleAssign targets (.call "uint32" [.name v])) from ?_)
  · dsimp only [bytesStmt]; rw [mapped (bytesPure_other demo Γ).2.1 (casts h)]; rfl
  step rfl; dsimp only; rw [g.checked, if_neg (by simp)]; go; rw [g.checked]
  pass (mapped (narrowPure_other demo false Γ).2.1 low); go; exact fails ((final _).trans tail)
/-! ### The dispatch of `uint32(v)` -/
private theorem uintTy : narrowTy? "uint" = none ∧ fnCompTy? demo "uint" = some (.uint, 256) := by
  have none : narrowTy? "uint" = none := by
    unfold narrowTy?; rw [Str.startsWith_mk "uint".data "uint".data, if_pos (by decide), Str.drop_mk "uint".data 4]; rfl
  exact ⟨none, by unfold fnCompTy?; rw [none]; rfl⟩
private theorem dispatch (pr : PanicProducerRec demo) (canon : canonFnTy [] sig = sig) (g : Plain sc) :
    fnTupleDispatchWith demo pr targets "uint32" sig [.name v] sc (Γ, n) m =
      pr.elabStmtsP [decl v (toString (Var.fresh "se" n)), test (toString (Var.fresh "se" n))] sc (Γ, n + 1) m := by
  have ty : (fnCompTy? demo "uint").isNone = false := by rw [uintTy.2]; rfl
  have r1 : fnRefElem? demo "uint" = none ∧ fnRefStruct? demo "uint" = none := by decide +kernel
  have cand : (fnInternal demo "bytes4" && FunDecl.sigTy? demo bytes4 == some sig && fnReachable demo "bytes4") = true := by
    rw [show FunDecl.sigTy? demo bytes4 = some sig from congrArg some canon]; decide +kernel
  unfold fnTupleDispatchWith; rw [(fnParts?_mk sig.data).trans (by decide : _ = some (["uint"], ["uint", "uint"], false))]; dsimp only; go
  simp only [List.find?, ty, Bool.and_false, Bool.false_and]; go
  refine (still [("bytes4", 1)] ?_).trans ?_
  · change (forIn [(("bytes4", bytes4), 0)] _ _ : ElabM _) _ _ _ = _; rw [List.forIn_cons]
    refine (still (ForInStep.yield [("bytes4", 1)]) ?_).trans rfl; dsimp only; rw [if_pos cand, g.funs, if_pos (by decide)]; rfl
  dsimp only
  refine (run (a := ([decl v (toString (Var.fresh "se" n))], .name "uint32", [.name (toString (Var.fresh "se" n))]))
    (st' := (Γ, n + 1)) (m' := m) ?_).trans ?_
  · unfold dispatchCaptures; step rfl; dsimp only [List.zip, List.zipWith]; rw [List.forIn_cons]; dsimp only; rw [r1.1, r1.2]; rfl
  go; dsimp only; rw [g.self, g.data]; rfl
private theorem Local.synth (h : Local Γ x ws) :
    ∃ ix, synthM demo (.name x) sc (Γ, n) m = .ok ((⟨Γ.toNCtx, .val .uint (.simple (.local ix))⟩, (Γ, n)), m) := by
  obtain ⟨ix, hi⟩ := h.idx
  exact ⟨ix, (run rfl).trans ((lifted (name_synth demo Γ.toNCtx x .uint ix h.ty hi)).trans rfl)⟩
private theorem tuple (rc : ElabRec demo) (pr : PanicProducerRec demo) (canon : canonFnTy [] sig = sig) (g : Plain sc) (hu : Tagged Γ)
    (ha : Local Γ "a" []) (hb : Local Γ "b" []) : elabTupleWith demo rc pr targets (.call "uint32" [.name v]) false sc (Γ, n) m =
      fnTupleDispatchWith demo pr targets "uint32" sig [.name v] sc (Γ, n) m := by
  have fn : fnTyOf? demo Γ "uint32" = some sig := by
    have a : ("#" ++ sig).startsWith ("" ++ "#function(") = true := (startsWith_lit _ _).trans (by decide)
    have b : ("#" ++ sig).drop ("".length + 1) = sig := drop_mk ("#" ++ sig).data 1
    have row : fnRow? [("#" ++ sig, 0)] "" = some sig := by simp only [fnRow?, List.findSome?_cons, a, b, if_true]
    have e : localFn? Γ "uint32" = some sig := by simp only [localFn?, hu.look]; exact row
    simp only [fnTyOf?, hu.look, e, Option.map]; exact congrArg some canon
  unfold elabTupleWith; obtain ⟨ia, sa⟩ := ha.synth (sc := sc) (n := n) (m := m); obtain ⟨ib, sb⟩ := hb.synth (sc := sc) (n := n) (m := m)
  refine (still (⟨0, true⟩ : MProd Nat Bool) ?_).trans ?_
  · dsimp only [targets, List.filterMap, id]; rw [List.forIn_cons]
    refine (still (ForInStep.yield (⟨0, true⟩ : MProd Nat Bool)) ?_).trans ?_
    rotate_left; dsimp only; rw [List.forIn_cons]; refine (still (ForInStep.yield (⟨0, true⟩ : MProd Nat Bool)) ?_).trans rfl
    all_goals
      rw [if_neg (by simp [RawExpr.hasIncDec, RawExpr.any])]; step rfl; first | step sa; step rfl; step sa | step sb; step rfl; step sb
      step rfl; refine (still PUnit.unit ?_).trans rfl; simp [List.forIn_cons, RawExpr.mentions, RawExpr.any]; rfl
  dsimp only; step rfl; step rfl; rw [if_neg (by decide)]; step rfl; step rfl; dsimp only; rw [g.funs, if_pos (by decide)]; step rfl
  dsimp only; rw [fn]; dsimp only; rw [bind_pure]
/-! ### The capture and the tag test -/
private theorem Local.whole (h : Local Γ x ws) : narrowWholeUse? demo Γ (.name x) = none := by
  simp [narrowWholeUse?, narrowWhole, placeShape, widthPath?, h.look]
private theorem declared (g : Plain sc) (h : Local Γ v []) (hs : lookupBy s Γ = none) :
    ∃ P, knotF demo K (.stmt (decl v s)) sc (Γ, n) m = .ok ((P, ((s, .val .uint) :: Γ, n)), m) := by
  obtain ⟨ix, hi⟩ := h.idx; have hv : v ≠ s := fun e => by rw [← e, h.look] at hs; cases hs
  have fr : checkFresh demo Γ s = .ok () := by simp only [checkFresh, hs]; rfl
  have post := narrowPost_name_fullwidth demo ((s, .val .uint) :: Γ) s v .uint .uint n [] []
    (by simp [lookupBy]) (by simp [lookupBy, hv, h.look]) sc m
  have ty : elabDeclTy demo (.named "uint") = .ok (.uint, 256) := by
    unfold elabDeclTy; dsimp only; rw [uintTy.1, show bytesTy? "uint" = none from rfl]; dsimp only
    rw [show fnTy? "uint" = false from rfl, elabTy]; rfl
  refine ⟨[.of Γ.toNCtx (.declLocal .uint (Var.ofName s) (some (.simple (.local ix))))], ?_⟩
  refine (elabStmtPClosedWith_fallback _ _ _ _ (by simp [decl]) rfl _ _).trans ?_; unfold elabStmtPWith; go
  pass (mapDecl (g.funs ▸ ordered (.inl rfl))); go; pass (mapDecl ((fnPure_other demo Γ).2.1 v)); go
  pass (show _ = Except.ok (decl v s) from ?_)
  · dsimp only [bytesStmt]; rw [mapDecl ((bytesPure_other demo Γ).2.1 v)]; rfl
  step rfl; dsimp only; rw [g.checked, if_neg (by simp)]; go; dsimp only [decl]; rw [if_neg (by simp)]
  refine (still PUnit.unit ?_).trans ?_
  · dsimp only [RawStmt.exprs, Option.toList, List.map]; rw [List.forIn_cons]; dsimp only; rw [if_neg (by simp), h.whole]; rfl
  go; rw [g.checked]; pass (mapDecl ((narrowPure_other demo false Γ).2.1 v)); refine (still ([], decl v s) rfl).trans ?_; go
  refine (run (st' := ((s, .val .uint) :: Γ, n)) (m' := m) ((final _).trans ?_)).trans rfl; unfold elabStmt1With; dsimp only [decl]
  pass ty; step rfl; dsimp only [Option.mapM]; refine (still (some (.simple (.local ix))) ?_).trans ?_
  · change (some <$> ElabM.lift (check demo Γ.toNCtx .uint (.name v))) sc (Γ, n) m = _; rw [name_check demo Γ.toNCtx v .uint ix h.ty hi]; rfl
  refine (run (st' := ((s, .val .uint) :: Γ, n)) (m' := m) (a := ()) ?_).trans ?_
  · step rfl; exact (lifted fr).trans rfl
  pass (show bytesRowsOf demo (.named "uint") = .ok [] from rfl)
  refine (run (st' := ((s, .val .uint) :: Γ, n)) (m' := m) (a := ()) ?_).trans ?_
  · step rfl; exact (lifted (show ECtx.setShape s [] ((s, .val .uint) :: Γ) = .ok ((s, .val .uint) :: Γ) by simp [ECtx.setShape]; rfl)).trans rfl
  exact (run post).trans rfl
private theorem condition (h : Tagged Γ) : ∃ c, check demo Γ.toNCtx .bool cond = .ok c := by
  obtain ⟨ix, hi⟩ := h.idx; have hs := name_synth demo Γ.toNCtx "uint32" .uint ix h.ty hi
  have hc := name_check demo Γ.toNCtx "uint32" .uint ix h.ty hi; have lit := literal_check demo Γ.toNCtx .uint 1 (by decide)
  have : synth demo Γ.toNCtx cond = .ok (.val .bool (.binop .eqB rfl rfl (.simple (.local ix)) (.simple (.lit ((1 : Nat) : Int) (by decide))))) := by
    unfold cond; rw [synth]; simp_all [RawExpr.constRat?, bind, Option.bind, Except.bind, TExpr.toVal?, pure, Except.pure]
    all_goals first | rfl | (intro h; cases h)
  exact ⟨_, check_binary_value demo Γ.toNCtx .bool .eqB _ _ _ rfl rfl this⟩
private theorem hoisted (f st cr) : hoistWithCallbacks demo f st cr cond sc (Γ, n) m = .ok ((([], cond), (Γ, n)), m) := by
  unfold hoistWithCallbacks; rw [ElabHoist.namedStructural_eq]; unfold hoistWith
  pass (show cond.foldConst = .ok cond by simp [cond, RawExpr.foldConst, RawExpr.constRat?, pure, Except.pure])
  dsimp only [cond]; step rfl; rw [if_neg (by simp)]; step rfl; rw [if_neg (by decide)]; refine (still ([], cond) ?_).trans rfl
  dsimp only; unfold hoistBinopWith; rw [if_neg (by decide)]
  refine (still ([], .num 1, .name "uint32") ?_).trans rfl; unfold hoistPairWith; refine (still ([], .num 1) ?_).trans ?_
  · rw [ElabHoist.namedStructural_eq]; unfold hoistWith
    exact (lifted (show (RawExpr.num 1).foldConst = .ok (.num 1) by simp [RawExpr.foldConst, RawExpr.constRat?, pure, Except.pure])).trans rfl
  have inc : (RawExpr.name "uint32").hasIncDec = false := by simp [RawExpr.hasIncDec, RawExpr.any]
  have nar : hasNarrow demo Γ (.name "uint32") = false := by simp [hasNarrow, RawExpr.any, checkedNarrow?]
  go; dsimp only; rw [show powerDataNeeded demo sc Γ (.name "uint32") = false by simp [powerDataNeeded, RawExpr.any]]
  refine (still ([], .num 1) ?_).trans ?_
  · unfold captureBefore; go; simp [inc, nar]; rfl
  step rfl; dsimp only; rw [inc, nar, show (RawExpr.name "uint32").hasIdxLen = false by simp [RawExpr.hasIdxLen, RawExpr.any],
    show (RawExpr.name "uint32").hasCast = false by simp [RawExpr.hasCast, RawExpr.any]]; rfl
/-- **The conditional** refuses where its first branch does. -/
private theorem tested (g : Plain sc) (h : Tagged Γ) (low : K (.stmt (loop s)) {sc with top := false} (Γ, n) m = .error e) :
    knotF demo K (.stmt (test s)) sc (Γ, n) m = .error e := by
  refine (elabStmtPClosedWith_fallback _ _ _ _ (by simp [test]) rfl _ _).trans ?_; unfold elabStmtPWith; go
  pass (mapTest (by rw [cond, fnPure_binop, (fnPure_other demo Γ).2.1, (fnPure_other demo Γ).1]; rfl)); go
  pass (show _ = Except.ok (test s) from ?_)
  · have : bytesPure demo Γ cond = .ok cond := by
      rw [cond, bytesPure_binop, (bytesPure_other demo Γ).2.1, (bytesPure_other demo Γ).1, h.bytes (.inr rfl)]; rfl
    dsimp only [bytesStmt]; rw [mapTest this]; rfl
  step rfl; dsimp only; rw [g.checked, if_neg (by simp)]; go; dsimp only [test]; rw [if_neg (by simp)]; refine (still PUnit.unit ?_).trans ?_
  · dsimp only [RawStmt.exprs, List.map]; rw [List.forIn_cons]; dsimp only
    rw [if_neg (by simp), show narrowWholeUse? demo Γ cond = none by simp [cond, narrowWholeUse?, h.whole]]; rfl
  go; rw [g.checked]; pass (mapTest (by rw [cond, narrowPure_binop, (narrowPure_other demo false Γ).2.1, (narrowPure_other demo false Γ).1]; rfl))
  refine (still ([], test s) ?_).trans ?_
  · refine (congrFun (congrFun (congrFun (StmtConditional.statementPrepare_eq demo K (test s)) sc) (Γ, n)) m).trans ?_
    unfold hoistStmtWith test; dsimp only; go; simp only [RawStmt.mapExprsM, StateT.run_bind, bind_assoc]
    exact (run (stateRun (hoisted _ _ _))).trans rfl
  go; refine fails ((final _).trans ?_); unfold elabStmt1With; dsimp only [test]
  obtain ⟨c, hc⟩ := condition h; step rfl; pass hc; refine fails (fails ?_)
  exact (run rfl).trans (fails ((readerRun ..).trans (fails (F := K (.stmt (loop s))) low)))
/-! ## Requests that every certificate contains -/
section Asks
variable [FreshNames] {D : Contract}
/-- The answer of a knot at one site. -/
abbrev answer (K : DecodeKnot D) (a : DecodeSite) := K a.entry a.scope a.state a.memo
/-- **`a` asks for `b`**: over a knot that refuses `b` and otherwise takes a production step or refuses alike, `a` refuses alike. -/
def Asks (D : Contract) (a b : DecodeSite) : Prop :=
  ∀ (K : DecodeKnot D) e, (∀ c, c ≠ b → (∃ J : DecodeKnot D, answer K c = answer (knotF D J) c) ∨ answer K c = .error e) →
    answer K b = .error e → answer (knotF D K) a = .error e
/-- **Every certificate of `a` contains `b`**, over a knot of production steps. -/
theorem Asks.mem {a b : DecodeSite} (asks : Asks D a b) {k : DecodeKnot D} (steps : ∀ c, ∃ J : DecodeKnot D, answer k c = answer (knotF D J) c)
    {sites} (trace : DecodeTraceV2 D k (fun K => knotF D K a.entry) a.scope a.state a.memo sites) : b ∈ sites := by
  classical
  refine Classical.byContradiction fun out => ?_
  let K (e : String) : DecodeKnot D := fun i sc st m => if (⟨i, sc, st, m⟩ : DecodeSite) = b then .error e else k i sc st m
  have off e c (h : c ≠ b) : answer (K e) c = answer k c := if_neg h
  have err e : answer (knotF D k) a = .error e := (traceV2_agree_sites trace fun c h => (off e c fun eq => out (eq ▸ h)).symm).trans
    (asks (K e) e (fun c h => .inl ((steps c).imp fun _ s => (off e c h).trans s)) (if_pos rfl))
  simpa using (err "x").symm.trans (err "y")
/-- Site after site asks for the next one, without end. -/
def Endless (D : Contract) (at_ : Nat → DecodeSite) : Prop := ∀ i, Asks D (at_ i) (at_ (i + 1))
variable {α : Type} [WellFoundedRelation α] {at_ : Nat → DecodeSite}
omit [FreshNames] in
private theorem no_descent (f : Nat → α) (down : ∀ i, WellFoundedRelation.rel (f (i + 1)) (f i)) : False := by
  have never : ∀ x i, f i ≠ x := fun x => by
    induction x using (WellFoundedRelation.wf (α := α)).induction with
    | _ x ih => exact fun i e => ih _ (e ▸ down i) (i + 1) rfl
  exact never _ 0 rfl
/-- **No order helps**, not even for a potential that also reads the context, the counter and the memo. -/
theorem Endless.no_potential (h : Endless D at_) (q : DecodeSite → α) : ¬ ∀ a b, Asks D a b → WellFoundedRelation.rel (q b) (q a) :=
  fun falls => no_descent (q <| at_ ·) fun i => falls _ _ (h i)
variable [DecidableRel (WellFoundedRelation.rel (α := α))] {p : Call → ElabScope → α}
/-- The knot that the premises speak about, and the knot cut at the rank of `c`. -/
abbrev measured (D : Contract) (p : Call → ElabScope → α) : DecodeKnot D := knotWith (weightedRank D p) D
abbrev below (D : Contract) (p : Call → ElabScope → α) (c : DecodeSite) : DecodeKnot D :=
  cut (weightedRank D p) (weightedRank D p c.entry c.scope) (measured D p)
private theorem step_at (c : DecodeSite) : answer (measured D p) c = answer (knotF D (below D p c)) c :=
  congrFun (congrFun (fix_eq _ (knotF D) c.entry c.scope) c.state) c.memo
/-- **The premise fails somewhere on the way**: the certificates cannot all drop. -/
theorem Endless.no_rank (h : Endless D at_) {s : Nat → RawStmt} (stmt : ∀ i, (at_ i).entry = .stmt (s i))
    (down : ∀ i, StmtSelectedDecreasesAt D p (s i) (at_ i).scope (at_ i).state (at_ i).memo) : False :=
  no_descent (fun i => weightedRank D p (at_ i).entry (at_ i).scope) fun i => by
    obtain ⟨sites, trace, low⟩ := down i; rw [← stmt] at trace low; exact low _ ((h i).mem (fun c => ⟨_, step_at c⟩) trace)
private theorem cut_answer (a c : DecodeSite) :
    WellFoundedRelation.rel (weightedRank D p c.entry c.scope) (weightedRank D p a.entry a.scope) ∧
      answer (below D p a) c = answer (measured D p) c ∨ answer (below D p a) c = .error "" := by
  by_cases low : WellFoundedRelation.rel (weightedRank D p c.entry c.scope) (weightedRank D p a.entry a.scope)
  · exact .inl ⟨low, by unfold answer below cut; dsimp only; rw [if_pos low]; rfl⟩
  · exact .inr (by unfold answer below cut; dsimp only; rw [if_neg low]; rfl)
/-- **The measured knot refuses on the whole way**, whatever `p` is, with the message of a cut. -/
theorem Endless.refuses (h : Endless D at_) (i : Nat) : answer (measured D p) (at_ i) = .error "" := by
  have all : ∀ r, ∀ i, weightedRank D p (at_ i).entry (at_ i).scope = r → answer (measured D p) (at_ i) = .error "" := fun r => by
    induction r using (WellFoundedRelation.wf (α := (Nat × Nat × Nat) × α)).induction with
    | _ r ih =>
      rintro i rfl; refine (step_at _).trans (h i _ "" (fun c _ => (cut_answer _ c).imp_left fun e => ⟨_, e.2.trans (step_at c)⟩) ?_)
      exact (cut_answer _ _).elim (fun e => e.2.trans (ih _ e.1 (i + 1) rfl)) id
  exact all _ i rfl
/-- **The equation of `ElabV2.Stable` still holds at these sites**, for every `p`. So the way refutes the rank premise only. -/
theorem Endless.stable (h : Endless D at_) (i : Nat) : answer (knotF D (below D p (at_ i))) (at_ i) = answer (knotF D (measured D p)) (at_ i) :=
  ((step_at _).symm.trans (h.refuses i)).trans (h i _ "" (fun c _ => .inl ⟨_, step_at c⟩) (h.refuses (i + 1))).symm
end Asks
/-! ## The endless run -/
abbrev se (n : Nat) : String := toString (Var.fresh "se" n)
private theorem ofSe (n : Nat) : Var.ofName (se n) = .fresh "se" n := by
  simp only [se, toString, Var.ofName, FreshNames.roundTrip "se" (by simp) n]
private theorem user (h : Var.ofName x = .user x) (n : Nat) : Var.ofName (se n) ≠ Var.ofName x := by rw [ofSe, h]; intro e; cases e
private theorem Local.push (h : Local Γ x ws) (hx : Var.ofName x = .user x) : Local ((se n, .val .uint) :: Γ) x ws :=
  have ne : x ≠ se n := fun e => user hx n (by rw [← e])
  ⟨by simp only [lookupBy, if_neg ne, h.look], by rw [scalar_capture_lookup, if_neg (user hx n), h.ty], by
    obtain ⟨ix, e⟩ := h.idx; exact ⟨_, by rw [scalar_capture_idx_ne _ _ _ _ _ _ (user hx n), e]; rfl⟩⟩
/-- The state before round `n`, which assigns `bytes4(v)`. -/
private structure Ready (Γ : ECtx) (n : Nat) (v : String) : Prop where
  f : Tagged Γ
  a : Local Γ "a" []
  b : Local Γ "b" []
  v : Local Γ v []
  free : ∀ m, n ≤ m → lookupBy (se m) Γ = none
private theorem Ready.next (r : Ready Γ n v) : Ready ((se n, .val .uint) :: Γ) (n + 1) (se n) :=
  ⟨r.f.push rfl, r.a.push rfl, r.b.push rfl,
    ⟨by simp [lookupBy], by rw [scalar_capture_lookup, if_pos rfl], ⟨_, scalar_capture_idx_same _ _ _ _ _ rfl⟩⟩, fun m h => by
    have : se m ≠ se n := fun e => by have := congrArg Var.ofName e; rw [ofSe, ofSe] at this; cases this; omega
    simp only [lookupBy, if_neg this, r.free m (by omega)]⟩
private theorem tuple_asks (canon : canonFnTy [] sig = sig) (g : Plain sc) (r : Ready Γ n v) :
    Asks demo ⟨.stmt (loop v), sc, (Γ, n), m⟩ ⟨.stmt (test (se n)), sc, ((se n, .val .uint) :: Γ, n + 1), m⟩ := by
  intro K e steps bad
  refine entry g r.v ((tuple (callBodyRec demo K) _ canon g r.f r.a r.b).trans ((dispatch _ canon g).trans ?_))
  rcases steps ⟨.stmt (decl v (se n)), sc, (Γ, n + 1), m⟩ (by intro h; cases h) with ⟨J, hJ⟩ | failed
  case inr => exact fails (F := K (.stmt (decl v (se n)))) failed
  obtain ⟨P, hP⟩ := declared (K := J) (n := n + 1) (m := m) g r.v (r.free n (Nat.le_refl _))
  exact (run (F := K (.stmt (decl v (se n)))) (hJ.trans hP)).trans (fails (fails (F := K (.stmt (test (se n)))) bad))
/-- A local `uint32` of the type `sig`, and three numbers. -/
def start : ECtx := [("uint32", .val .uint 256 [("#" ++ sig, 0)]), ("a", .val .uint), ("b", .val .uint), ("z", .val .uint)]
def locals : Nat → ECtx | 0 => start | i + 1 => (se i, .val .uint) :: locals i
def value : Nat → String | 0 => "z" | i + 1 => se i
def reader : Nat → ElabScope | 0 => { funs := demo.funs } | _ + 1 => { funs := demo.funs, top := false }
/-- The requests: `(a, b) = bytes4(z);`, `if (uint32 == 1) { (a, b) = bytes4(se0); } …`, `(a, b) = bytes4(se0);`, and so on. -/
def request (j : Nat) : RawStmt := if j % 2 = 0 then loop (value (j / 2)) else test (se (j / 2))
/-- **The sites**, from the empty memo: each round declares one local and raises the counter by one; from round 1 on the scope is constant. -/
def endless (j : Nat) : DecodeSite := ⟨.stmt (request j), reader (j / 2), (locals ((j + 1) / 2), (j + 1) / 2), {}⟩
private theorem ready : ∀ i, Ready (locals i) i (value i)
  | 0 => by
    have at0 {x ws} (h : lookupBy x start = some (.val .uint 256 ws)) (t : (ECtx.toNCtx start).lookupTy (.ofName x) = some (.val .uint))
        (i : (match (ECtx.toNCtx start).idx (.ofName x) (.val .uint) with | .ok _ => true | .error _ => false) = true) : Local start x ws :=
      ⟨h, t, by split at i; exact ⟨_, ‹_›⟩; cases i⟩
    refine ⟨at0 rfl rfl rfl, at0 rfl rfl rfl, at0 rfl rfl rfl, at0 rfl rfl rfl, fun m _ => ?_⟩
    have ne {x : String} (h : Var.ofName x = .user x) : se m ≠ x := fun e => user h m (by rw [e])
    simp [locals, start, lookupBy, ne (x := "uint32") rfl, ne (x := "a") rfl, ne (x := "b") rfl, ne (x := "z") rfl]
  | i + 1 => (ready i).next
/-- **The run never ends.** `canon` says that `canonFnTy`, which is `partial`, keeps `sig`; the first `#guard` below runs it. -/
theorem never_ends (canon : canonFnTy [] sig = sig) : Endless demo endless := fun j => by
  have plain : ∀ i, Plain (reader i) := fun i => by cases i <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨i, rfl | rfl⟩ : ∃ i, j = 2 * i ∨ j = 2 * i + 1 := ⟨j / 2, by omega⟩
  · have := tuple_asks (m := {}) canon (plain i) (ready i)
    simpa only [endless, request, show 2 * i % 2 = 0 by omega, show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega,
      show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1 + 1) / 2 = i + 1 by omega, if_true, Nat.one_ne_zero, if_false, locals] using this
  · have : Asks demo ⟨.stmt (test (se i)), reader i, (locals (i + 1), i + 1), {}⟩
        ⟨.stmt (loop (se i)), reader (i + 1), (locals (i + 1), i + 1), {}⟩ := fun K _ _ bad => by
      cases i <;> exact tested (sc := reader _) (plain _) (ready _).next.f bad
    simpa only [endless, request, show (2 * i + 1) / 2 = i by omega, show (2 * i + 1 + 1) % 2 = 0 by omega,
      show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1 + 1) / 2 = i + 1 by omega, show (2 * i + 1 + 1 + 1) / 2 = i + 1 by omega,
      if_true, Nat.one_ne_zero, if_false] using this
/-! ## The premises that fail, for every potential in every well-founded order -/
section Premises
variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))] {p : Call → ElabScope → α}
  {R : RawExpr → RawExpr → Prop} (canon : canonFnTy [] sig = sig)
include canon
/-- **Both families of requests** cannot be selected: the tuple statement at each argument, and the conditional. -/
theorem no_pair (tuples : ∀ v, Always demo p (loop v)) (tests : ∀ c t e, Always demo p (.ite c t e)) : False :=
  (never_ends canon).no_rank (p := p) (s := request) (fun _ => rfl) fun i => by
    unfold request; split; · exact tuples _ _ _ _
    exact tests _ _ _ _ _ _
/-- **The premise `stmt`** of `RankCompose.RankOpen`, of `RankDecreases` and of `RankDecreasesV2`, so each of them; and `StatementFamilies`. -/
theorem no_stmt : ¬ StmtSelectedDecreases demo p ∧ ¬ RankCompose.RankOpen demo R p ∧ ¬ RankDecreases demo p ∧ ¬ RankDecreasesV2 demo p ∧
    ¬ StatementFamilies demo p :=
  have no : ¬ StmtSelectedDecreases demo p := fun h => no_pair canon (fun _ => h _) fun _ _ _ => h _
  ⟨no, fun h => no h.stmt, fun h => no h.stmt, fun h => no h.stmt, fun h => no (StatementCasesV2.selected h)⟩
/-- **The inputs of `StatementClosed`**: beside `out`, `branch` and `hoist`, which give the conditional, `Open` fails, by its field
`tupleAssign`; and so do the `Comparisons` of `StatementTupleClosed`, which would give that field. -/
theorem no_tuple (out : AnyHoistV2.WithinV2 demo R p) (branch : AnyHoistV2.BranchBoundsV2 demo p)
    (hoist : AnyHoistV2.HoistBoundsV2 demo R p StatementClosed.Chosen) :
    ¬ StatementClosed.Open demo p ∧ ¬ StatementTupleClosed.Comparisons demo p :=
  have tests := AnyHoistV2.conditional branch hoist out fun _ _ _ => trivial
  ⟨fun h => no_pair canon (fun _ => h.tupleAssign _ _ (by simp)) tests,
    fun h => no_pair canon (fun _ => StatementTupleClosed.tupleAssign h _ _ (by simp)) tests⟩
end Premises
end Route
/-! ## What production asks for -/
/-- A tuple statement or a conditional on one, with `top`, the counter and the number of locals. -/
private def label (i : Call) (sc : ElabScope) (st : ECtx × Nat) : String :=
  (match i with
    | .stmt (.tupleAssign _ r) => r.toStr
    | .stmt (.ite c [.tupleAssign _ r] _) => s!"if {c.toStr}: {r.toStr}"
    | _ => "") ++ s!" {sc.top} {st.2} {st.1.length}; "
/-- `k` nested runs of the elaborator: a refusal comes with the requests on its way, and with `…` where the runs are cut off. -/
private def way (C : Contract) [FreshNames] : Nat → DecodeKnot C
  | 0 => fun _ => throw "…"
  | k + 1 => fun i sc st m => match knotF C (way C k) i sc st m with | .ok r => .ok r | .error e => .error (label i sc st ++ e)
private def refusal (k : Nat) (funs : List (String × FunDecl)) (Γ : ECtx) (i : Call) : Option String :=
  match way { vars := [], funs := funs } k i { funs := funs } (Γ, 0) {} with | .ok _ => none | .error e => some e
/-- Whether 40 nested runs end, refuse or are cut off. -/
private def fate (funs : List (String × FunDecl)) (Γ : ECtx) (s : RawStmt) : String :=
  match refusal 40 funs Γ (.stmt s) with | none => "ends" | some e => if e.endsWith "…" then "goes on" else "refused"
private def fn (ps : List String) (rets : Nat) : FunDecl :=
  { params := ps.map fun T => ("p" ++ T, .prim .uint), rets := (List.range rets).map fun i => (s!"r{i}", .prim .uint), body := []
    widths := ps.filterMap fun T => if T == "uint" then none else some ("p" ++ T ++ "#" ++ T, 1) }
private def T1 := "function(uint)returns(uint)"
private def values (rows : List (String × String)) : ECtx :=
  rows.map (fun (x, T) => (x, .val .uint 256 [("#" ++ T, 1)])) ++ [("a", .val .uint), ("b", .val .uint), ("z", .val .uint)]
private def at_z (g : String) : RawExpr := .call g [.name "z"]
private def is1 : RawExpr := .binop .eqB (.name "z") (.num 1)
-- The hypothesis `canon`, and the sites of `endless`: a knot of nine levels asks for the first nine.
#guard canonFnTy [] sig == sig
#guard refusal 9 demo.funs start (endless 0).entry ==
  some (String.join ((List.range 9).map fun j => label (endless j).entry (endless j).scope (endless j).state) ++ "…")
-- Tuple statements that go on: the three forms, and `bytes32` with a local `uint`.
#guard [RawStmt.tupleAssign targets (at_z "bytes4"), .tupleAssign targets (.ternary is1 (at_z "bytes4") (at_z "bytes4")),
    .tupleDecl [some (.named "uint", "p"), some (.named "uint", "q")] (at_z "bytes4")].all
  (fate [("bytes4", fn ["uint"] 2)] (values [("uint32", sig)]) · == "goes on")
#guard fate [("bytes32", fn ["uint"] 2)] (values [("uint", sig)]) (.tupleAssign targets (at_z "bytes32")) == "goes on"
-- Candidates `bytes` and `string` are refused. Two candidates `#callValue`: each dispatch of a function value passes on one argument less.
#guard ["bytes", "string"].all fun g => [at_z "h", .call g [at_z "h"]].all fun r =>
  fate [(g, fn ["uint"] 2)] (values [("h", sig)]) (.tupleAssign targets r) == "refused"
private def nested : List (String × FunDecl) := [(callValueName, fn [sig, "uint"] 2), (callValueName, fn ["uint"] 2)]
#guard refusal 40 nested (values [("h", "function(" ++ sig ++ ",uint)returns(uint,uint)"), ("g", sig)])
  (.stmt (.tupleAssign targets (.call "h" [.name "g", .name "z"]))) ==
  some ("h(g, z) true 0 5; if h == 1: #callValue(se0, se1) true 2 7; #callValue(se0, se1) false 2 7; " ++
    "if se2 == 2: #callValue(se3) false 4 9; #callValue(se3) false 4 9;  false 4 9; " ++
    "se3(…): a call through a function value in a tuple assignment")
/-- The forms that evaluate a call of `g` for one value. -/
private def scalar (g : String) : List RawStmt :=
  [.assign (.name "a") (at_z g), .decl (.named "uint") "x" (some (at_z g)), .eval [at_z g], .require (.binop .eqB (at_z g) (.num 1)),
    .assign (.name "a") (.ternary is1 (at_z g) (.num 2)), .opAssign .add (.name "a") (at_z g), .tupleAssign targets (.tuple [at_z g, at_z g]),
    .ite is1 [.assign (.name "a") (at_z g)] []]
-- Outside: the forms of `scalar`, for each of the three names itself and for a function value `h` that may hold it, end; so do call statements.
#guard ["bytes4", "h"].all fun f => (scalar f).all (fate [("bytes4", fn ["uint"] 1)] (values [("uint32", T1), ("h", T1)]) · == "ends")
#guard ["bytes", "string"].all fun g => [g, "h"].all fun f => (scalar f).all (fate [(g, fn ["uint"] 1)] (values [("h", T1)]) · == "ends")
#guard ["bytes4", "bytes", "string"].all fun g => [g, "h", "uint32"].all fun f =>
  fate [(g, fn ["uint"] 0)] (values [("uint32", "function(uint)"), ("h", "function(uint)")]) (.call (.name f) [.name "z"]) == "ends"
-- With `#callValue` they are refused.
#guard (scalar "h").all (fate [(callValueName, fn ["uint"] 1)] (values [("h", T1)]) · == "refused") &&
  fate [(callValueName, fn ["uint"] 0)] (values [("h", "function(uint)")]) (.call (.name "h") [.name "z"]) == "refused"
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTupleSpecial.special_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms special_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTupleSpecial.next_carries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms next_carries
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTupleSpecial.Asks.mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Asks.mem
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTupleSpecial.Endless.no_potential' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Endless.no_potential
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTupleSpecial.Endless.stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Endless.stable
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTupleSpecial.never_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms never_ends
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTupleSpecial.no_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms no_pair
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTupleSpecial.no_stmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms no_stmt
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTupleSpecial.no_tuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms no_tuple

end Solidity.ElabKnotLaws.RankClosed.EntryTupleSpecial
