import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTupleLast
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Leaves

/-!
# Tuple calls of functions named like `bytes`, `string` or `#callValue`

`EntryTupleLast.arm_bounds` asks that no function in scope has a `special` name. Here a function may be named `bytes`, `string` or
`#callValue`, but not `bytesN`. Only the turn and the last component are treated: the stays of the earlier components are hypotheses.

* A call of `bytes` or `string` at names becomes a name (`converted`), which no dispatch rewrites.
* A call of a declared `#callValue` keeps its arguments in the passes (`value_keeps`); a dispatch on the first passes on the others.

`next t` puts a tier and an argument count between the turn and a base `t`. At `rank d (next t)`, `special_bounds` is `arm_bounds` with the
exclusion of `bytesN` alone. `next_carries` keeps the drops of `t` between calls without a tuple statement.
`Solidity.Goals.elabKernelTotal` is not proved here.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryTupleSpecial
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.StmtDecreases DispatchReserve CallDispatchConditional CallArm
open HoistCallTailDecreases (Requests)
open StatementLexLift (Stays)
open StatementTupleDispatch (tree DispatchBounds)
open StatementTupleCallTernary (ArmBounds)
open ReasonTrailing (Passes)
open EntryTupleLast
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

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTupleSpecial.special_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms special_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTupleSpecial.next_carries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms next_carries

end Solidity.ElabKnotLaws.RankClosed.EntryTupleSpecial
