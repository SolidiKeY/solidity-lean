import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementCasesV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementNamedCallGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementComputedCallGeneralOrder

/-!
# Call statements at the raised rank

The rank is `first`, then `second`, then a last component `q`: the leading count with a reserve of one
and the payment with a reserve of three, both `DispatchReserve.raised`. `callName`, `callMember` and
`callValue` give the fields of `StatementCasesV2.StatementFamilies` of these names, at one scope and
state. **They are conditional**: on `Premises`, on `WithinV2` for the output relation, and on what
`NamedLast` or `ComputedLast` leaves to `q`. `raised_named` and `raised_computed` say that, under the
former two, the comparisons of `StatementNamedCallGeneralOrder` and `StatementComputedCallGeneralOrder`
are equivalent to the latter. **`Solidity.Goals.elabKernelTotal` is not proved here** and stays open.

| step of the statement | first two components | lemma |
|---|---|---|
| a built-in read as `.eval [f(as)]`, or hoisted whole by the later dispatch | do not rise; tie only at a `Held` name | `discard_stays`, `builtin_stays`, `builtin_tie`; on the same arguments `DispatchReserve.statement_hoist` with `raised_enter` |
| an argument, the captured callee, a modular operation, a late copy | the first drops | `argument_drops`, `modular_drops`, `Reads.copy` in `named_iff`, `computed_iff` |
| the `.callRet` of a name, the constructor included | do not rise | `callRet_stays` |
| a member `n.m` that is a built-in | do not rise; tie only at a `Held` name, so never at `Callable` and `LeadingCount.lead` | `Meets.computed`, `member_tie`, `member_last` |
| any other callee, read as `#callValue`, and its `.callRet` | do not rise | `computed_stays`, `computed_iff` |
| the dispatch behind the `.callRet` | at most the statement, for charges within the reserve | `statement_dispatch`, `statement_callValue` |

The guards, the four passes and the refusals are those of the two imported modules, which add no
comparison at a refusal. The passes are followed by `Meets.named`, `Meets.discard` and `Meets.computed`.
The step from the hoist of `f(as)` to its `.callRet` is not used: `callRet_stays` starts from the
statement, so nothing is assumed about names outside `K`.

`K` and `u` are parameters. `Premises` asks that both avoid the names that the passes write, and that
outputs keep the two components; `callable_premises` leaves only the latter at `Callable` and
`LeadingCount.lead`. There `callable_builtin` leaves `erc7201` as the one discarded built-in that can be `Held`.

## Other roots

`named_iff` and `computed_iff` hold for any two components with `Reads` and `Meets`, the first with
positive heads, and do not look at the roots of a statement. For other roots or another `value` it is
enough to prove `Reads`; `reads_value`, on the section `Roots`, does it here. `statement_dispatch`,
`statement_callValue` and the failures below do use `value` and its roots.

## The last component `refined C`

`refined_named` gives `NamedLast` for a `Paid` name, where outputs are `Within` and the passes do not
raise the weight; `callName_refined` gives the field from this, `Premises` and `WithinV2`, and at
`erc7201` also needs that the reader does not declare it. An undeclared `#callValue`, the exceptional
parent of `RefinedPotential`, is `Paid`. With both first components tied, `refined C` does not drop:

* at a name that is not `Paid`, which is `address`, the byte literal, or a declared `#callValue`, on the
  unchanged arguments (`refined_unpaid`); the comparison is refuted at `f();` (`unpaid_fails`);
* at `f(x[y]);` with `x` a `bytes32` and `f` declared, which the byte pass makes heavier (`passes_fail`,
  and `passes_fail_raised` at this rank);
* **at a computed callee**, on the unchanged arguments: `refined C` does not charge `e(as);` for the call
  (`refined_computed`); the comparison is refuted at `(true ? f : f)();` (`computed_fails`). It pays at
  the rewriting `#callValue(e, as…);` where `#callValue` is undeclared (`refined_rewritten`), so it is
  enough there that a last component charges the statement at least what `refined C` charges its
  rewriting, and the `.callRet` the same, where the passes do not raise the weight (`rewritten_last`).
  Whether such a component keeps the other bounds of the rank is not treated.

Neither proved nor refuted: other statements that a pass makes heavier, a declared `erc7201`, and other
computed callees on changed arguments. The failures refute the comparisons, not a run of production:
whether a preparer returns the arguments of `passes_fail` is not claimed. `computed_fails` does use a
run of the preparer.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.StmtDecreases
open ElabAgree.HoistCallTailDecreases (Requests Generated Output powerBlock)
open DispatchReserve
open LoopPreparationPeak (Keeps)
open LoopCodings (most most_le peak_le)
open StatementLexLift (pair)
open SlicePayment (sliced)
open LoopPayment (hoistWeights)
open Correctness.Lowering.Total.FunctionTypeParserLaws (startsWith_lit)
open StatementNamedCallGeneralOrder (NamedPrepared DiscardPrepared PreparesArgs undeclared wholeBuiltin
  fnArgs discardedBuiltin)
open StatementComputedCallGeneralOrder (PreparedCall)

variable {S : ElabScope → Scheme} {sc : ElabScope} {f m : String} {as args : List RawExpr}
  {e b : RawExpr} {C : Contract} {R : RawExpr → RawExpr → Prop} {i : Call} {s : RawStmt}

/-! ## The uses of `roots` -/
section Roots

/-- The callees that the entry of the `Stmt` arm rewrites to `#callValue`. -/
def Rewritten (e : RawExpr) : Prop := (∀ x, e ≠ .name x) ∧
  (∀ b m, e = .field b m → ["push", "pop", "transfer"].contains m = false) ∧
  ∀ n m, e = .field (.name n) m → builtinMember n m = false

/-- **A statement `e(as);` with a rewritten callee covers the head of `#callValue`, `e` and `as`.** -/
theorem computed_covers (L : Light (S sc)) (h : Rewritten e) :
    (S sc).head callValueName + exprPotentials (S sc).w (e :: as) ≤ value S (.stmt (.call e as)) sc := by
  rw [← rewrite_eq L h.1 h.2.1 h.2.2]
  exact statement_callRet (res := none) (w := 256) (t := false) (c₀ := false)
    (rn := false) (sf := false)

/-- **A built-in member statement `n.m(as);` covers the head of the built-in and `as`.** -/
theorem member_covers {n : String} (h : builtinMember n m = true) :
    (S sc).head (n ++ "." ++ m) + exprPotentials (S sc).w as ≤
      value S (.stmt (.call (.field (.name n) m) as)) sc := by
  have := (weight_le.mp (Nat.le_refl ((S sc).weight (.call (.field (.name n) m) as)))).2.1
  simp only [roots, h, if_true, most, Scheme.root, Nat.max_le] at this
  exact Nat.le_trans this.1 (Nat.le_add_right _ _)

/-- **The statements that a hoist requests make no call of their own**, so their value does not
depend on the heads. -/
theorem request_rootless (h : Requests C R e (.stmt s)) : s.flatMapDeep roots = [] := by
  generalize hi : Call.stmt s = i at h
  induction h with
  | call | named => cases hi
  | operand _ _ ih => exact ih hi
  | generated g =>
    cases hi
    cases g with
    | power T r i _ _ hs =>
      simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, roots, RawStmt.blocks]
    | shortCircuit x _ _ hs | ternary T x _ hs =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, roots, RawStmt.blocks]
    | assign | opAssign => simp [RawStmt.flatMapDeep_eq, roots, RawStmt.blocks]

/-- A hoist requests no `.callRet` itself. -/
private theorem no_callRet {res : Option (Var × PrimTy)} {w : Nat} {t c rn sf : Bool}
    (h : Requests C R e (.callRet f as res w t c rn sf)) : False := by
  generalize hi : Call.callRet f as res w t c rn sf = i at h
  induction h with
  | operand _ _ ih => exact ih hi
  | _ => cases hi

/-- A statement without a call statement in it costs the same whatever the heads are. -/
theorem rootless_value (c h : String → Nat) (p : Part) (none : s.flatMapDeep roots = []) :
    value (fun _ => scheme c h p) (.stmt s) sc = value (fun _ => scheme c (fun _ => 0) p) (.stmt s) sc := by
  simp only [value, Scheme.weight, none, most]
  cases p <;> rfl

/-- The late copy of a reference argument is free. -/
theorem copy_free (L : Light (S sc)) (T : RawTy) (x y : String) :
    value S (.stmt (.declMemory T y (some (.name x)))) sc = 0 := by
  refine Nat.le_zero.mp (Nat.le_trans (capture_le L (args := [.name x])
    ⟨.name x, T, y, .inl (.head _), .inr (.inl rfl)⟩) ?_)
  simp [exprPotentials, exprPotential, L.atom]
end Roots

/-! ## What the comparisons ask of a component -/
section Component

/-- **What is read off a component `V`** with the charges `S`, at the scope `sc`: what a `.callRet`
costs, what the parents cover, and that requests and late copies cost no more than what is hoisted.
`named_iff` and `computed_iff` know a component by these fields and `Meets` alone; `reads_value` proves
them for `value`. -/
structure Reads (C : Contract) (R : RawExpr → RawExpr → Prop) (S : Scheme)
    (V : Call → ElabScope → Nat) (sc : ElabScope) : Prop where
  callRet : ∀ f as res w t c rn sf,
    V (.callRet f as res w t c rn sf) sc = S.head f + exprPotentials S.w as
  named : ∀ f as, S.head f + exprPotentials S.w as ≤ V (.stmt (.call (.name f) as)) sc
  computed : ∀ e as, Rewritten e →
    S.head callValueName + exprPotentials S.w (e :: as) ≤ V (.stmt (.call e as)) sc
  member : ∀ n m as, builtinMember n m = true →
    S.head (n ++ "." ++ m) + exprPotentials S.w as ≤ V (.stmt (.call (.field (.name n) m) as)) sc
  copy : ∀ T x y, V (.stmt (.declMemory T y (some (.name x)))) sc = 0
  request : ∀ e i, Requests C R e i → V i sc ≤ exprPotential S.w e

/-- **The premises on a scheme**, at the scope `sc`: light atoms, a call that costs at most its head,
and passes and outputs that keep the charge of an expression. -/
structure Meets [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (S : Scheme)
    (sc : ElabScope) : Prop where
  light : Light S
  enter : ∀ f, S.w.call f ≤ S.head f
  order : Keeps (exprPotential S.w) (RawExpr.orderNamed sc.funs)
  fn : ∀ Γ, Keeps (exprPotential S.w) (fnPure C Γ)
  bytes : ∀ Γ, Keeps (exprPotential S.w) (bytesPure C Γ)
  narrow : ∀ Γ, Keeps (exprPotential S.w) (narrowPure C sc.unchecked Γ)
  modular : ∀ op a b k, exprPotential S.w (.modular op a b k) ≤ exprPotentials S.w [a, b, k]
  output : ∀ a a', R a a' → exprPotential S.w a' ≤ exprPotential S.w a

/-- **`value` is read so**, where its requests cost no more than what is hoisted. -/
theorem reads_value {S : ElabScope → Scheme} (L : Light (S sc))
    (request : ∀ e i, Requests C R e i → value S i sc ≤ exprPotential (S sc).w e) :
    Reads C R (S sc) (value S) sc where
  callRet _ _ _ _ _ _ _ _ := rfl
  named _ _ :=
    statement_callRet (res := none) (w := 256) (t := false) (c₀ := false) (rn := false) (sf := false)
  computed _ _ := computed_covers L
  member _ _ _ := member_covers
  copy := copy_free L
  request := request

variable {K : String → Prop} {r : Nat}

/-- **The leading component of the rank meets the premises** where the charges `u` are free at the
names that the passes write, `K` holds none of these, and outputs keep the count. -/
theorem leading_meets [FreshNames] {u : ElabScope → String → Nat}
    (out : ∀ f, TryPushCodings.Written f → ¬ K f) (free : ∀ f, TryPushCodings.Written f → u sc f = 0)
    (keep : ∀ a a', R a a' → OutputCodings.count (charge K r (u sc)) a' ≤
      OutputCodings.count (charge K r (u sc)) a) :
    Meets C R (raised K r u .leading sc) sc ∧
      Reads C R (raised K r u .leading sc) (value (raised K r u .leading)) sc :=
  have cond : TryPushCodings.Conditions (OutputCodings.count (charge K r (u sc))) :=
    TryPushCodings.count_conditions fun f h => (if_neg (out f h)).trans (free f h)
  ⟨{ light := scheme_light ..
     enter := fun f => (raised_enter f).1
     order := fun a b h => TryPushCodings.orderNamed_le cond _ a b h
     fn := fun _ a b h => TryPushCodings.fnPure_le cond a b h
     bytes := fun _ a b h => TryPushCodings.bytesPure_le cond a b h
     narrow := fun _ a b h => TryPushCodings.narrowPure_le cond a b h
     modular := fun op a b k => by
      simp [raised, scheme, OutputCodings.callWeights, exprPotential, exprPotentials]
     output := keep },
   reads_value (S := raised K r u .leading) (scheme_light ..) fun e i h => by
    refine Nat.le_trans (Nat.le_of_eq ?_) (TryPushCodings.requests_le cond keep h)
    cases i with
    | hoist => rfl
    | callRet => exact (no_callRet h).elim
    | stmt s => exact (rootless_value _ _ _ (request_rootless h)).trans <|
        value_count (fun _ => charge K r (u sc)) (.stmt s) sc⟩

/-- **The payment component of the rank meets the premises** where `K` holds no name that the passes
write, the charges are free at these names, and outputs keep the payment. -/
theorem payment_meets [FreshNames] {u : String → Nat} (out : ∀ f, TryPushCodings.Written f → ¬ K f)
    (free : ∀ f, TryPushCodings.Written f → u f = 0)
    (keep : LoopPaymentCharges.OutputsKeep (charge K r u) R) :
    Meets C R (raised K r (fun _ => u) .payment sc) sc ∧
      Reads C R (raised K r (fun _ => u) .payment sc) (value (raised K r (fun _ => u) .payment)) sc :=
  open PassPaymentCharges LoopPreparationPeak in
  have zero f (h : TryPushCodings.Written f) : charge K r u f = 0 := (if_neg (out f h)).trans (free f h)
  have writes : FreeWrites (charge K r u) := ⟨fun f h _ => zero f h⟩
  ⟨{ light := scheme_light ..
     enter := fun f => (raised_enter f).1
     order := orderNamed_keep constructors orderTerms _
     fn := fun _ => fnPure_keep constructors (byteCasts writes) (functionTerms writes)
     bytes := fun _ => bytesPure_keep constructors (byteCasts writes) (byteTerms writes)
     narrow := fun _ => narrowPure_keep writes _
     modular := fun op a b k => by
      simp [raised, scheme, SlicePayment.withCalls, LoopPayment.hoistWeights, exprPotential, exprPotentials]
     output := keep },
   reads_value (S := raised K r (fun _ => u) .payment) (scheme_light ..) fun e i h => by
    refine Nat.le_trans (Nat.le_of_eq ?_) (StatementLexLift.stays_nat_iff.mp
      (LoopPaymentCharges.requests_stays (sc := sc) (sc' := sc) (zero _ (.fixed (by decide))) keep h))
    cases i with
    | hoist => rfl
    | callRet => exact (no_callRet h).elim
    | stmt s => exact (rootless_value _ _ _ (request_rootless h)).trans <|
        congrFun (congrFun (value_payment (charge K r u)) (.stmt s)) sc⟩

variable [FreshNames] {S : Scheme} {w : ExprWeights} {Γ : ECtx}

omit [FreshNames] in
private theorem mapM_length {α β : Type} {F : α → Except String β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM F = .ok ys → ys.length = xs.length
  | [], _, run => by cases run; rfl
  | x :: xs, _, run => by
    rw [List.mapM_cons] at run
    obtain ⟨y, _, run⟩ := bind_ok run
    obtain ⟨ys, hs, run⟩ := bind_ok run
    cases run
    simp [mapM_length hs]

omit [FreshNames] in
private theorem maps_le {F : RawExpr → Except String RawExpr} (keep : Keeps (exprPotential w) F) :
    ∀ {xs ys : List RawExpr}, xs.mapM F = .ok ys → exprPotentials w ys ≤ exprPotentials w xs
  | [], _, run => by cases run; exact Nat.le_refl _
  | x :: xs, _, run => by
    rw [List.mapM_cons] at run
    obtain ⟨y, hy, run⟩ := bind_ok run
    obtain ⟨ys, hs, run⟩ := bind_ok run
    cases run
    have := keep _ _ hy
    have := maps_le keep hs
    simp only [exprPotentials]; omega

/-- The function-value pass keeps the name of a call, and the number of its arguments at
`#callValue`. -/
theorem fnPure_head {f : String} {as : List RawExpr} {e : RawExpr}
    (run : fnPure C Γ (.call f as) = .ok e) :
    ∃ xs, e = .call f xs ∧ (f = callValueName → xs.length = as.length) := by
  cases as with
  | nil => rw [fnPure_call_nil] at run; cases run; exact ⟨_, rfl, fun _ => rfl⟩
  | cons h as =>
    by_cases h₁ : (f == "abi.encodeCall") = true
    · rw [fnPure_encodeCall C Γ f h as h₁] at run
      have ne : f ≠ callValueName := by rw [beq_iff_eq.mp h₁]; decide
      dsimp only at run
      repeat' first
        | (cases run; done)
        | (cases run; exact ⟨_, rfl, fun h => absurd h ne⟩)
        | split at run
        | obtain ⟨_, _, run⟩ := bind_ok run
    · by_cases h₂ : (encodeBuiltin f && (lookupBy f C.funs).isNone) = true
      · rw [fnPure_encodeBuiltin C Γ f h as h₁ h₂] at run
        obtain ⟨_, _, run⟩ := bind_ok run
        cases run; exact ⟨_, rfl, fun h => by subst h; exact absurd h₂ (by simp [show encodeBuiltin callValueName = false by decide])⟩
      · by_cases h₃ : (f == callValueName) = true
        · rw [fnPure_callValue C Γ f h as h₁ h₂ h₃] at run
          dsimp only at run
          repeat' first
            | (cases run; exact ⟨_, rfl, fun _ => by simp [mapM_length ‹_›]⟩)
            | split at run
            | obtain ⟨_, _, run⟩ := bind_ok run
        · rw [fnPure_call_cons C Γ f h as h₁ h₂ h₃] at run
          obtain ⟨_, _, run⟩ := bind_ok run
          obtain ⟨_, _, run⟩ := bind_ok run
          cases run; exact ⟨_, rfl, fun h => absurd (beq_iff_eq.mpr h) h₃⟩

/-- **The passes keep the number of arguments** of a named call. -/
theorem named_length {actuals : List RawExpr} (prep : NamedPrepared C sc Γ f args actuals) :
    actuals.length = args.length := by
  obtain ⟨ordered, typed, _, _, h₁, h₂, h₃, h₄⟩ := prep
  have fn : typed.length = ordered.length := by
    unfold fnArgs at h₂
    split at h₂
    · rename_i self
      obtain ⟨v, hv, run⟩ := bind_ok h₂
      obtain ⟨xs, rfl, len⟩ := fnPure_head hv
      cases run; exact len (beq_iff_eq.mp self)
    · exact mapM_length h₂
  rw [mapM_length h₄, mapM_length h₃, fn, mapM_length h₁]

variable (M : Meets C R S sc)
include M

private theorem fn_args {ordered typed : List RawExpr} (run : fnArgs C Γ f ordered = .ok typed) :
    exprPotentials S.w typed ≤ exprPotentials S.w ordered := by
  unfold fnArgs at run
  split at run
  · obtain ⟨v, hv, run⟩ := bind_ok run
    obtain ⟨xs, rfl, _⟩ := fnPure_head hv
    cases run
    have := M.fn Γ _ _ hv
    simp only [exprPotential] at this; omega
  · exact maps_le (M.fn Γ) run

/-- **The prepared arguments of a named call** cost no more than the source ones. -/
theorem Meets.named {actuals : List RawExpr} (prep : NamedPrepared C sc Γ f args actuals) :
    exprPotentials S.w actuals ≤ exprPotentials S.w args := by
  obtain ⟨_, _, _, _, h₁, h₂, h₃, h₄⟩ := prep
  exact Nat.le_trans (maps_le (M.narrow Γ) h₄) <| Nat.le_trans (maps_le (M.bytes Γ) h₃) <|
    Nat.le_trans (fn_args M h₂) (maps_le M.order h₁)

/-- **The operand of a discarded built-in** costs no more than the call. -/
theorem Meets.discard {e : RawExpr} (prep : DiscardPrepared C sc Γ f args e) :
    exprPotential S.w e ≤ S.w.call f + exprPotentials S.w args := by
  obtain ⟨_, _, _, _, h₁, h₂, h₃, h₄⟩ := prep
  have := M.narrow Γ _ _ h₄; have := M.bytes Γ _ _ h₃; have := M.fn Γ _ _ h₂
  have := maps_le M.order h₁
  simp only [exprPotential] at *; omega

/-- **The arguments that the preparer returns** cost no more than those it was given. -/
theorem Meets.hoisted {actuals prepared : List RawExpr}
    (prep : HoistCallTailDecreases.Prepared R actuals prepared) :
    exprPotentials S.w prepared ≤ exprPotentials S.w actuals :=
  potentials_le _ _ _ fun b hb => by
    rcases prep b hb with h | ⟨a, ha, ⟨x, rfl⟩ | h⟩
    · exact argument_le _ h
    · rw [exprPotential, M.light.atom]; exact Nat.zero_le _
    · exact Nat.le_trans (M.output _ _ h) (argument_le _ ha)
end Component

/-! ## A computed callee through the entry -/
section Computed

private theorem fuel_shape {F : RawExpr → Except String RawExpr}
    (name : ∀ e x, F e = .ok (.name x) → e = .name x) (leaf : ∀ x, F (.name x) = .ok (.name x))
    (field : ∀ e b m, F e = .ok (.field b m) → e = .field b m) (n : Nat) (e : RawExpr) :
    (∀ x, e.mapMFuel F n = .ok (.name x) → e = .name x) ∧
    ∀ b' m, e.mapMFuel F n = .ok (.field b' m) → ∃ b, e = .field b m ∧ ∀ x, b' = .name x ↔ b = .name x := by
  induction n generalizing e with
  | zero => exact ⟨nofun, nofun⟩
  | succ n ih =>
    rw [RawExpr.mapMFuel_succ]
    refine ⟨fun x run => ?_, fun b' m run => ?_⟩ <;> obtain ⟨mid, hm, run⟩ := bind_ok run
    · cases mid <;> simp only [] at run
      all_goals
        repeat' obtain ⟨_, _, run⟩ := bind_ok run
        cases run
      exact name _ _ hm
    · cases mid <;> simp only [] at run
      case field b m' =>
        obtain ⟨c, hc, run⟩ := bind_ok run
        cases run
        refine ⟨b, field _ _ _ hm, fun x => ⟨fun hx => (ih b).1 x (hx ▸ hc), fun hx => ?_⟩⟩
        subst hx
        cases n with
        | zero => cases hc
        | succ n => rw [RawExpr.mapMFuel_succ, leaf] at hc; cases hc; rfl
      all_goals
        repeat' obtain ⟨_, _, run⟩ := bind_ok run
        cases run

/-- **Named arguments put in order neither make nor lose a name or a member as the callee.** -/
theorem order_shape {funs : List (Name × FunDecl)} {e e' : RawExpr}
    (run : e.orderNamed funs = .ok e') : (∀ x, e' = .name x → e = .name x) ∧
    ∀ b' m, e' = .field b' m → ∃ b, e = .field b m ∧ ∀ x, b' = .name x ↔ b = .name x := by
  obtain ⟨F, n, eq, name, leaf, field⟩ : ∃ F n, e.orderNamed funs = e.mapMFuel F n ∧
      (∀ e x, F e = .ok (.name x) → e = .name x) ∧ (∀ x, F (.name x) = .ok (.name x)) ∧
      ∀ e b m, F e = .ok (.field b m) → e = .field b m := by
    refine ⟨_, _, rfl, ?_, fun _ => rfl, ?_⟩
    all_goals
      intro e
      cases e <;> intros <;> rename_i h <;> dsimp only at h
      all_goals
        repeat' first
          | (cases h; done)
          | (cases h; rfl)
          | split at h
          | obtain ⟨_, _, h⟩ := bind_ok h
  rw [eq] at run
  have shape := fuel_shape name leaf field n e
  exact ⟨fun x h => shape.1 x (h ▸ run), fun b' m h => shape.2 b' m (h ▸ run)⟩

variable [FreshNames] {Γ : ECtx} {routed ready : RawStmt}

private theorem eval_bytes {es : List RawExpr} (run : bytesStmt C Γ (.eval es) = .ok s) :
    (RawStmt.eval es).mapExprsM (bytesPure C Γ) = .ok s := by
  obtain ⟨_, inner, eq⟩ := bind_ok run
  obtain ⟨_, _, same⟩ := bind_ok inner
  cases same; cases eq; exact inner

private theorem call_bytes {as : List RawExpr}
    (run : bytesStmt C Γ (.call (.name f) as) = .ok s) :
    ∃ bs, s = .call (.name f) bs ∧ as.mapM (bytesPure C Γ) = .ok bs := by
  unfold bytesStmt at run
  obtain ⟨_, inner, eq⟩ := bind_ok run
  simp only [RawStmt.mapExprsM, (bytesPure_other C Γ).2.1, pure_bind] at inner
  obtain ⟨_, h, same⟩ := bind_ok inner
  cases same; cases eq; exact ⟨_, rfl, h⟩

omit [FreshNames] in
private theorem eval_one {F : RawExpr → Except String RawExpr} {x : RawExpr}
    (run : (RawStmt.eval [x]).mapExprsM F = .ok s) : ∃ y, s = .eval [y] ∧ F x = .ok y := by
  simp only [RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc] at run
  obtain ⟨y, h, eq⟩ := bind_ok run
  cases eq; exact ⟨y, rfl, h⟩

/-- **The two routes of a call statement whose callee is not a name**, with the charges of what they
reach: a built-in member is read as one discarded operand, any other callee is rewritten to
`#callValue`, with itself as the first argument. -/
theorem Meets.computed {S : Scheme} (M : Meets C R S sc) (name : ∀ x, e ≠ .name x)
    (kept : ∀ b m, e = .field b m → ["push", "pop", "transfer"].contains m = false)
    (prep : PreparedCall C sc Γ (.call e args) routed ready) :
    (∃ n m x, e = .field (.name n) m ∧ builtinMember n m = true ∧ ready = .eval [x] ∧
      exprPotential S.w x ≤ S.w.call (n ++ "." ++ m) + exprPotentials S.w args) ∨
    (∃ as', ready = .call (.name callValueName) as' ∧ Rewritten e ∧
      exprPotentials S.w as' ≤ exprPotentials S.w (e :: args) ∧ as'.length = args.length + 1) := by
  obtain ⟨_, _, _, _, _, _, h₁, path, h₂, h₃, h₄⟩ := prep
  obtain ⟨e', he, h₁⟩ := bind_ok h₁
  obtain ⟨args', ha, h₁⟩ := bind_ok h₁
  cases h₁
  obtain ⟨names, fields⟩ := order_shape he
  have low := maps_le M.order ha
  have first := M.order _ _ he
  have indirect (rw : Rewritten e)
      (path : routed = .call (.name callValueName) (e' :: args')) :
      ∃ as', ready = .call (.name callValueName) as' ∧ Rewritten e ∧
        exprPotentials S.w as' ≤ exprPotentials S.w (e :: args) ∧ as'.length = args.length + 1 := by
    subst path
    unfold entryFn at h₂
    simp only [beq_self_eq_true, if_true] at h₂
    change ((ElabM.lift (fnPure C Γ (.call callValueName (e' :: args'))) >>= fun v =>
      match v with
      | .call _ xs => pure (.call (.name callValueName) xs)
      | _ => pure (.call (.name callValueName) (e' :: args'))) : ElabM RawStmt) sc _ _ = _ at h₂
    cases hv : fnPure C Γ (.call callValueName (e' :: args')) with
    | error _ => rw [hv] at h₂; cases h₂
    | ok v =>
      obtain ⟨xs, rfl, len⟩ := fnPure_head hv
      have fn := M.fn Γ _ _ hv
      rw [hv] at h₂; cases h₂
      obtain ⟨bs, rfl, hb⟩ := call_bytes h₃
      simp only [RawStmt.mapExprsM, (narrowPure_other C _ Γ).2.1, pure_bind] at h₄
      obtain ⟨cs, hc, h₄⟩ := bind_ok h₄
      cases h₄
      have := maps_le (M.bytes Γ) hb; have := maps_le (M.narrow Γ) hc
      refine ⟨cs, rfl, rw, ?_, by
        rw [mapM_length hc, mapM_length hb, len rfl, List.length_cons, mapM_length ha]⟩
      simp only [exprPotential, exprPotentials] at *; omega
  by_cases member : ∃ n m, e' = .field (.name n) m ∧ builtinMember n m = true
  · obtain ⟨n, m, rfl, builtin⟩ := member
    obtain ⟨b, rfl, same⟩ := fields _ _ rfl
    cases (same n).mp rfl
    simp only [entryBuiltin, builtin, if_true, entryValue] at path
    subst path
    obtain ⟨h₂, _⟩ := lift_ok (sc := sc) h₂
    obtain ⟨x₁, rfl, k₁⟩ := eval_one h₂
    obtain ⟨x₂, rfl, k₂⟩ := eval_one (eval_bytes h₃)
    obtain ⟨x₃, rfl, k₃⟩ := eval_one h₄
    have := M.fn Γ _ _ k₁; have := M.bytes Γ _ _ k₂; have := M.narrow Γ _ _ k₃
    refine .inl ⟨n, m, x₃, rfl, builtin, rfl, ?_⟩
    simp only [exprPotential] at *; omega
  · refine .inr (indirect ⟨name, kept, fun n m h => ?_⟩ ?_)
    · subst h
      obtain ⟨e'', rfl⟩ := orderNamed_field he
      obtain ⟨_, same, iff⟩ := fields _ _ rfl
      cases same
      cases (iff n).mpr rfl
      exact Bool.eq_false_iff.mpr fun builtin => member ⟨n, m, rfl, builtin⟩
    · rw [← path]
      cases e' with
      | name x => exact absurd (names x rfl) (name x)
      | field b' m =>
        obtain ⟨b, rfl, _⟩ := fields _ _ rfl
        have kept := kept b m rfl
        cases b' with
        | name n =>
          have : builtinMember n m = false :=
            Bool.eq_false_iff.mpr fun builtin => member ⟨n, m, rfl, builtin⟩
          simp only [entryBuiltin, this, entryValue, kept, Bool.false_eq_true, if_false]
        | _ => simp only [entryBuiltin, entryValue, kept, Bool.false_eq_true, if_false]
      | _ => rfl
end Computed

/-! ## The comparisons at the first two components -/
section Rank

/-- The rank: the component `V`, then `W`, then a last component `q`. -/
abbrev rank (V W q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  pair (pair V W) q

/-- **The double tie**: neither `V` nor `W` separates the request from the parent. -/
def Tie (V W : Call → ElabScope → Nat) (i j : Call) (sc : ElabScope) : Prop :=
  V i sc = V j sc ∧ W i sc = W j sc

variable {V W q : Call → ElabScope → Nat} {j : Call} {A B : Scheme}

/-- **Where neither component rises**, the rank falls exactly if `q` drops at the double tie. -/
theorem rank_iff (v : V i sc ≤ V j sc) (w : W i sc ≤ W j sc) :
    WellFoundedRelation.rel (rank V W q i sc) (rank V W q j sc) ↔
      (Tie V W i j sc → q i sc < q j sc) := by
  change Prod.Lex (Prod.Lex _ _) _ _ _ ↔ _
  simp only [Prod.lex_def, Tie, Prod.mk.injEq]
  change ((V i sc < V j sc ∨ _ ∧ W i sc < W j sc) ∨ _ ∧ q i sc < q j sc) ↔ _
  omega

/-- A drop of the first component is enough. -/
theorem rank_first (v : V i sc < V j sc) :
    WellFoundedRelation.rel (rank V W q i sc) (rank V W q j sc) :=
  Prod.lex_def.mpr (.inl (Prod.lex_def.mpr (.inl v)))

variable [FreshNames] {Γ : ECtx}

/-- **What is left of a named call statement for the last component**: at a double tie `q` has to drop
from the statement to the hoist of a discarded built-in and to the `.callRet`. -/
structure NamedLast (C : Contract) (R : RawExpr → RawExpr → Prop) (V W q : Call → ElabScope → Nat)
    (f : String) (args : List RawExpr) (sc : ElabScope) (Γ : ECtx) : Prop where
  discard : ∀ e, DiscardPrepared C sc Γ f args e → ∀ i, Requests C R e i →
    Tie V W i (.stmt (.call (.name f) args)) sc → q i sc < q (.stmt (.call (.name f) args)) sc
  builtin : ∀ actuals, NamedPrepared C sc Γ f args actuals →
    undeclared sc f = true → wholeBuiltin f = true → ∀ i, Requests C R (.call f actuals) i →
    Tie V W i (.stmt (.call (.name f) args)) sc → q i sc < q (.stmt (.call (.name f) args)) sc
  ordinary : ∀ actuals, NamedPrepared C sc Γ f args actuals → PreparesArgs sc f → f ≠ "constructor" →
    ∀ prepared, HoistCallTailDecreases.Prepared R actuals prepared → prepared.length ≤ actuals.length →
    Tie V W (.callRet f prepared none 256 false false false false) (.stmt (.call (.name f) args)) sc →
    q (.callRet f prepared none 256 false false false false) sc < q (.stmt (.call (.name f) args)) sc
  constructor : ∀ actuals, NamedPrepared C sc Γ f args actuals → PreparesArgs sc f →
    f = "constructor" → sc.top = true →
    ∀ prepared, HoistCallTailDecreases.Prepared R actuals prepared → prepared.length ≤ actuals.length →
    Tie V W (.callRet "constructor" prepared none 256 true true false false)
      (.stmt (.call (.name f) args)) sc →
    q (.callRet "constructor" prepared none 256 true true false false) sc <
      q (.stmt (.call (.name f) args)) sc

section One
variable (M : Meets C R A sc) (Q : Reads C R A V sc)
include M Q

/-- A discarded built-in, hoisted whole, costs no more than its statement. -/
theorem discard_stays {e : RawExpr} (prep : DiscardPrepared C sc Γ f args e) (h : Requests C R e i) :
    V i sc + A.head f ≤ V (.stmt (.call (.name f) args)) sc + A.w.call f := by
  have := Q.request _ _ h; have := M.discard prep; have := Q.named f args; omega

theorem builtin_stays {actuals : List RawExpr} (prep : NamedPrepared C sc Γ f args actuals)
    (h : Requests C R (.call f actuals) i) :
    V i sc + A.head f ≤ V (.stmt (.call (.name f) args)) sc + A.w.call f := by
  have := Q.request _ _ h; have := M.named prep; have := Q.named f args
  simp only [exprPotential] at *; omega

/-- **The arguments of the call pay the head of `f`**, a modular operation as well. -/
theorem argument_drops {actuals : List RawExpr} (prep : NamedPrepared C sc Γ f args actuals)
    {a : RawExpr} (ha : a ∈ actuals) (h : Requests C R a i) :
    V i sc + A.head f ≤ V (.stmt (.call (.name f) args)) sc := by
  have := Q.request _ _ h; have := M.named prep; have := Q.named f args
  have := argument_le A.w ha; omega

theorem modular_drops {op : ModOp} {a b k : RawExpr} (prep : NamedPrepared C sc Γ f args [a, b, k])
    (h : Requests C R (.modular op a b k) i) :
    V i sc + A.head f ≤ V (.stmt (.call (.name f) args)) sc := by
  have := Q.request _ _ h; have := M.named prep; have := Q.named f args
  have := M.modular op a b k; omega

/-- **The `.callRet` on the prepared arguments costs no more than the statement.** No inequality from
the head to the call is asked, so no name has to be in `K`. -/
theorem callRet_stays {actuals prepared : List RawExpr} (prep : NamedPrepared C sc Γ f args actuals)
    (hoisted : HoistCallTailDecreases.Prepared R actuals prepared)
    (res : Option (Var × PrimTy)) (w : Nat) (t c rn sf : Bool) :
    V (.callRet f prepared res w t c rn sf) sc ≤ V (.stmt (.call (.name f) args)) sc := by
  have := M.hoisted hoisted; have := M.named prep; have := Q.named f args
  rw [Q.callRet]; omega

variable (name : ∀ x, e ≠ .name x)
  (kept : ∀ b m, e = .field b m → ["push", "pop", "transfer"].contains m = false)
include name kept

/-- **A computed callee on the evaluation route is a built-in member**, whose hoist costs no more than
the statement. -/
theorem member_stays {es es' : List RawExpr} {x : RawExpr}
    (p : PreparedCall C sc Γ (.call e args) (.eval es) (.eval es')) (hx : x ∈ es')
    (h : Requests C R x i) : ∃ n m, e = .field (.name n) m ∧ builtinMember n m = true ∧
      V i sc + A.head (n ++ "." ++ m) ≤ V (.stmt (.call e args)) sc + A.w.call (n ++ "." ++ m) := by
  obtain ⟨n, m, y, rfl, b, eq, low⟩ | ⟨_, eq, _⟩ := M.computed name kept p <;> cases eq
  cases List.mem_singleton.mp hx
  have := Q.request _ _ h; have := Q.member n m args b
  exact ⟨n, m, rfl, b, by omega⟩

/-- **On the other route it is `Rewritten`**, and the statement covers the head of `#callValue` with the
prepared arguments, the captured callee among them. -/
theorem computed_stays {as as' : List RawExpr} (p : PreparedCall C sc Γ (.call e args)
    (.call (.name callValueName) as) (.call (.name callValueName) as')) : Rewritten e ∧
      A.head callValueName + exprPotentials A.w as' ≤ V (.stmt (.call e args)) sc := by
  obtain ⟨_, _, _, _, _, eq, _⟩ | ⟨_, eq, rw, low, _⟩ := M.computed name kept p <;> cases eq
  have := Q.computed e args rw
  exact ⟨rw, by omega⟩
end One

variable (M : Meets C R A sc) (N : Meets C R B sc) (P : Reads C R A V sc) (Q : Reads C R B W sc)
  (pos : ∀ f, 0 < A.head f)
include M N P Q pos

/-- **The comparisons of a named call statement at the rank are exactly those of `NamedLast`.** The
arguments, a modular operation and the late copies pay in the first component. -/
theorem named_iff : StatementNamedCallGeneralOrder.Comparisons C R (rank V W q) f args sc Γ ↔
    NamedLast C R V W q f args sc Γ := by
  have pos := pos f
  have ea := M.enter f
  have eb := N.enter f
  have discard {e i} (p : DiscardPrepared C sc Γ f args e) (h : Requests C R e i) :=
    rank_iff (q := q) (Nat.le_of_add_le_add_right (Nat.le_trans (discard_stays M P p h) (Nat.add_le_add_left ea _)))
      (Nat.le_of_add_le_add_right (Nat.le_trans (discard_stays N Q p h) (Nat.add_le_add_left eb _)))
  have builtin {as i} (p : NamedPrepared C sc Γ f args as) (h : Requests C R (.call f as) i) :=
    rank_iff (q := q) (Nat.le_of_add_le_add_right (Nat.le_trans (builtin_stays M P p h) (Nat.add_le_add_left ea _)))
      (Nat.le_of_add_le_add_right (Nat.le_trans (builtin_stays N Q p h) (Nat.add_le_add_left eb _)))
  have result {as bs} (p : NamedPrepared C sc Γ f args as) (h : HoistCallTailDecreases.Prepared R as bs)
      (t c) := rank_iff (q := q) (callRet_stays M P p h none 256 t c false false)
        (callRet_stays N Q p h none 256 t c false false)
  constructor
  · intro c
    exact ⟨fun e p i h => (discard p h).mp (c.discard e p i h),
      fun as p u w i h => (builtin p h).mp (c.builtin as p u w i h),
      fun as p r ne bs h n => (result p h _ _).mp (c.ordinary as p r ne bs h n),
      fun as p r eq top bs h n => by
        subst eq; exact (result p h _ _).mp (c.constructor as p r rfl top bs h n)⟩
  · intro l
    refine ⟨fun e p i h => (discard p h).mpr (l.discard e p i h),
      fun as p u w i h => (builtin p h).mpr (l.builtin as p u w i h),
      fun op a b k p _ _ _ i h => rank_first ?_, fun as p _ a ha i h => rank_first ?_,
      fun as p _ _ _ T y x => rank_first ?_,
      fun as p r ne bs h n => (result p h _ _).mpr (l.ordinary as p r ne bs h n),
      fun as p r eq top bs h n => by
        subst eq; exact (result p h _ _).mpr (l.constructor as p r rfl top bs h n)⟩
    · change V i sc < V (.stmt (.call (.name f) args)) sc
      have := modular_drops M P p h; omega
    · change V i sc < V (.stmt (.call (.name f) args)) sc
      have := argument_drops M P p ha h; omega
    · change _ < V (.stmt (.call (.name f) args)) sc
      have := P.named f args; rw [P.copy]; omega

/-- **What is left of a computed call statement for the last component**: at a double tie `q` has to
drop to the hoist of a built-in member and to the `.callRet` of `#callValue`. -/
structure ComputedLast (C : Contract) [FreshNames] (R : RawExpr → RawExpr → Prop)
    (V W q : Call → ElabScope → Nat) (s : RawStmt) (sc : ElabScope) (Γ : ECtx) : Prop where
  builtin : ∀ es es', PreparedCall C sc Γ s (.eval es) (.eval es') → ∀ e ∈ es', ∀ i, Requests C R e i →
    ∀ st memo next nextMemo, StmtTraceExistence.DecodeReachedV2 (knotWith (weightedRank C (rank V W q)) C)
      (fun K => eagerArgsWith C (callBodyRec C K).hoist es' true) sc st memo ⟨i, sc, next, nextMemo⟩ →
    Tie V W i (.stmt s) sc → q i sc < q (.stmt s) sc
  dispatch : ∀ as as', PreparedCall C sc Γ s (.call (.name callValueName) as)
      (.call (.name callValueName) as') → ∀ st memo P actual next nextMemo,
    (callBodyRec C (knotWith (weightedRank C (rank V W q)) C)).hoistCallArgs callValueName as' sc st memo =
      .ok (((P, actual), next), nextMemo) →
    Tie V W (.callRet callValueName actual none 256 false false false false) (.stmt s) sc →
    q (.callRet callValueName actual none 256 false false false false) sc < q (.stmt s) sc

/-- **The comparisons of a statement `e(as);` with a computed callee are exactly those of
`ComputedLast`**, for `e` no name and no `push`, `pop` or `transfer`. The captured callee is the first
argument of `#callValue`, so its requests pay in the first component as those of the others do. -/
theorem computed_iff (out : AnyHoistV2.WithinV2 C R (rank V W q)) (name : ∀ x, e ≠ .name x)
    (kept : ∀ b m, e = .field b m → ["push", "pop", "transfer"].contains m = false) :
    StatementComputedCallGeneralOrder.Comparisons C R (rank V W q) (.call e args) sc Γ ↔
      ComputedLast C R V W q (.call e args) sc Γ := by
  have pos := pos callValueName
  have builtin {es es' x i} (p : PreparedCall C sc Γ (.call e args) (.eval es) (.eval es'))
      (hx : x ∈ es') (h : Requests C R x i) :
      WellFoundedRelation.rel (rank V W q i sc) (rank V W q (.stmt (.call e args)) sc) ↔
        (Tie V W i (.stmt (.call e args)) sc → q i sc < q (.stmt (.call e args)) sc) := by
    obtain ⟨n, m, same, _, a⟩ := member_stays M P name kept p hx h
    obtain ⟨_, _, same', _, b⟩ := member_stays N Q name kept p hx h
    cases same.symm.trans same'
    have := M.enter (n ++ "." ++ m); have := N.enter (n ++ "." ++ m)
    exact rank_iff (by omega) (by omega)
  have low {as as'} (p : PreparedCall C sc Γ (.call e args) (.call (.name callValueName) as)
      (.call (.name callValueName) as')) :=
    And.intro (computed_stays M P name kept p).2 (computed_stays N Q name kept p).2
  have dispatch {as as'} (p : PreparedCall C sc Γ (.call e args) (.call (.name callValueName) as)
      (.call (.name callValueName) as')) {st memo P' actual next nextMemo}
      (run : (callBodyRec C (knotWith (weightedRank C (rank V W q)) C)).hoistCallArgs callValueName as'
        sc st memo = .ok (((P', actual), next), nextMemo)) :
      WellFoundedRelation.rel (rank V W q (.callRet callValueName actual none 256 false false false false) sc)
        (rank V W q (.stmt (.call e args)) sc) ↔
        (Tie V W (.callRet callValueName actual none 256 false false false false) (.stmt (.call e args)) sc →
          q (.callRet callValueName actual none 256 false false false false) sc <
            q (.stmt (.call e args)) sc) := by
    have prep := HoistCallTailDecreases.prepared_of_outputs
      (fun e sc st m o st' m' run => out e sc o ⟨st, m, st', m', run⟩) _ _ as' _ _ _ _ _ _ run
    have low := low p
    have a : exprPotentials A.w actual ≤ _ := M.hoisted prep
    have b : exprPotentials B.w actual ≤ _ := N.hoisted prep
    exact rank_iff (by rw [P.callRet]; omega) (by rw [Q.callRet]; omega)
  constructor
  · intro c
    exact ⟨fun es es' p x hx i h st memo n nm run => (builtin p hx h).mp (c.builtin es es' p x hx i h st memo n nm run),
      fun as as' p st memo P' actual n nm run => (dispatch p run).mp (c.dispatch as as' p st memo P' actual n nm run)⟩
  · intro l
    refine ⟨fun es es' p x hx i h st memo n nm run => (builtin p hx h).mpr (l.builtin es es' p x hx i h st memo n nm run),
      fun as as' p x hx i h _ _ _ _ _ => rank_first ?_, fun as as' p T y x _ _ _ _ _ => rank_first ?_,
      fun as as' p st memo P' actual n nm run => (dispatch p run).mpr (l.dispatch as as' p st memo P' actual n nm run)⟩
    · have := (low p).1; have := P.request _ _ h; have := argument_le A.w hx; omega
    · have := (low p).1; rw [P.copy]; omega
end Rank

/-! ## The fields at the raised rank -/
section Fields

/-- The leading component: the charges `u` with a reserve of one. -/
noncomputable abbrev first (K : String → Prop) (u : ElabScope → String → Nat) :=
  value (raised K 1 u .leading)
/-- The payment with a reserve of three. -/
noncomputable abbrev second (K : String → Prop) :=
  value (raised K 3 (fun _ => sliced hoistWeights.call) .payment)

variable [FreshNames] {K : String → Prop} {u : ElabScope → String → Nat} {q : Call → ElabScope → Nat}
  {st : ECtx × Nat} {memo : CallMemo} {j : Call}

/-- **The premises of the fields**, at the scope `sc`: the passes write no name of `K` and none that
`u` charges, and outputs keep the count and the payment. -/
structure Premises (R : RawExpr → RawExpr → Prop) (K : String → Prop)
    (u : ElabScope → String → Nat) (sc : ElabScope) : Prop where
  out : ∀ f, TryPushCodings.Written f → ¬ K f
  free : ∀ f, TryPushCodings.Written f → u sc f = 0
  count : ∀ a a', R a a' →
    OutputCodings.count (charge K 1 (u sc)) a' ≤ OutputCodings.count (charge K 1 (u sc)) a
  payment : LoopPaymentCharges.OutputsKeep (charge K 3 (sliced hoistWeights.call)) R

omit [FreshNames] in
private theorem sliced_written (f : String) (h : TryPushCodings.Written f) :
    sliced hoistWeights.call f = 0 := by
  by_cases lit : f = bytesLitName
  · subst lit; decide
  · exact PassPaymentCharges.sliced_free.free f h lit

omit [FreshNames] in
/-- **At `Callable` and `LeadingCount.lead` only the two facts on outputs are left.** -/
theorem callable_premises
    (count : ∀ a a', R a a' → OutputCodings.count (charge Callable 1 (LeadingCount.lead sc)) a' ≤
      OutputCodings.count (charge Callable 1 (LeadingCount.lead sc)) a)
    (payment : LoopPaymentCharges.OutputsKeep (charge Callable 3 (sliced hoistWeights.call)) R) :
    Premises R Callable LeadingCount.lead sc :=
  ⟨callable_written, fun _ h => LeadingCount.lead_other (PassCodings.coding_unwritten h), count, payment⟩

omit [FreshNames] in
private theorem head_pos (f : String) : 0 < (raised K 1 u .leading sc).head f := by
  simp only [raised, scheme_call]; omega

/-- **The comparisons at the raised rank are exactly the last component's**, for a named call. -/
theorem raised_named (H : Premises R K u sc) {Γ : ECtx} :
    StatementNamedCallGeneralOrder.Comparisons C R (rank (first K u) (second K) q) f args sc Γ ↔
      NamedLast C R (first K u) (second K) q f args sc Γ :=
  have a := leading_meets (C := C) H.out H.free H.count
  have b := payment_meets (C := C) (sc := sc) H.out sliced_written H.payment
  named_iff a.1 b.1 a.2 b.2 head_pos

/-- The same for a computed callee. -/
theorem raised_computed (H : Premises R K u sc) {Γ : ECtx}
    (out : AnyHoistV2.WithinV2 C R (rank (first K u) (second K) q)) (name : ∀ x, e ≠ .name x)
    (kept : ∀ b m, e = .field b m → ["push", "pop", "transfer"].contains m = false) :
    StatementComputedCallGeneralOrder.Comparisons C R (rank (first K u) (second K) q)
      (.call e args) sc Γ ↔ ComputedLast C R (first K u) (second K) q (.call e args) sc Γ :=
  have a := leading_meets (C := C) H.out H.free H.count
  have b := payment_meets (C := C) (sc := sc) H.out sliced_written H.payment
  computed_iff a.1 b.1 a.2 b.2 head_pos out name kept

/-- **`StatementFamilies.callName` at the raised rank**, at one scope and state, from what `NamedLast`
leaves to the last component. -/
theorem callName (H : Premises R K u sc) (out : AnyHoistV2.WithinV2 C R (rank (first K u) (second K) q))
    (last : NamedLast C R (first K u) (second K) q f args sc st.1) :
    StmtArmConditional.StmtSelectedDecreasesAt C (rank (first K u) (second K) q)
      (.call (.name f) args) sc st memo :=
  StatementNamedCallGeneralOrder.callName out f args sc st memo ((raised_named H).mpr last)

/-- **`StatementFamilies.callMember` at the raised rank**, likewise. -/
theorem callMember (H : Premises R K u sc) (out : AnyHoistV2.WithinV2 C R (rank (first K u) (second K) q))
    (push : m ≠ "push") (pop : m ≠ "pop") (transfer : m ≠ "transfer")
    (last : ComputedLast C R (first K u) (second K) q (.call (.field b m) args) sc st.1) :
    StmtArmConditional.StmtSelectedDecreasesAt C (rank (first K u) (second K) q)
      (.call (.field b m) args) sc st memo :=
  StatementComputedCallGeneralOrder.callMember b m args push pop transfer sc st memo out <|
    (raised_computed H out (fun _ h => by cases h) fun _ _ h => by cases h; simp [push, pop, transfer]).mpr last

/-- **`StatementFamilies.callValue` at the raised rank**, likewise. -/
theorem callValue (H : Premises R K u sc) (out : AnyHoistV2.WithinV2 C R (rank (first K u) (second K) q))
    (name : ∀ g, e ≠ .name g) (member : ∀ b m, e ≠ .field b m)
    (last : ComputedLast C R (first K u) (second K) q (.call e args) sc st.1) :
    StmtArmConditional.StmtSelectedDecreasesAt C (rank (first K u) (second K) q)
      (.call e args) sc st memo :=
  StatementComputedCallGeneralOrder.callValue e args name member sc st memo out <|
    (raised_computed H out name fun b m h => absurd h (member b m)).mpr last

/-! ### Where a double tie is possible -/

/-- A name whose call costs what its head does, in both components. -/
abbrev Held (K : String → Prop) (u : ElabScope → String → Nat) (sc : ElabScope) (f : String) : Prop :=
  K f ∨ 1 ≤ u sc f ∧ 3 ≤ sliced hoistWeights.call f

omit [FreshNames] in
private theorem held_of {f : String}
    (a : (raised K 1 u .leading sc).head f ≤ (raised K 1 u .leading sc).w.call f)
    (b : (raised K 3 (fun _ => sliced hoistWeights.call) .payment sc).head f ≤
      (raised K 3 (fun _ => sliced hoistWeights.call) .payment sc).w.call f) : Held K u sc f := by
  have := (raised_enter f).2.mp a
  have := (raised_enter f).2.mp b
  by_cases h : K f
  · exact .inl h
  · exact .inr ⟨by simp_all, by simp_all⟩

/-- **A built-in hoisted whole ties in both components only at a `Held` name**: elsewhere the hoist
drops, whatever the last component is. -/
theorem builtin_tie (H : Premises R K u sc) {Γ : ECtx}
    (tie : Tie (first K u) (second K) i (.stmt (.call (.name f) args)) sc)
    (made : (∃ e, DiscardPrepared C sc Γ f args e ∧ Requests C R e i) ∨
      ∃ as, NamedPrepared C sc Γ f args as ∧ Requests C R (.call f as) i) : Held K u sc f := by
  have a := leading_meets (C := C) H.out H.free H.count
  have b := payment_meets (C := C) (sc := sc) H.out sliced_written H.payment
  obtain ⟨l, r⟩ := tie
  change value _ _ _ = value _ _ _ at l r
  rcases made with ⟨e, p, h⟩ | ⟨as, p, h⟩
  · have := discard_stays a.1 a.2 p h; have := discard_stays b.1 b.2 p h
    exact held_of (by omega) (by omega)
  · have := builtin_stays a.1 a.2 p h; have := builtin_stays b.1 b.2 p h
    exact held_of (by omega) (by omega)

omit [FreshNames] in
private theorem kept_field {n : String} (kept : ["push", "pop", "transfer"].contains m = false) (b : RawExpr)
    (m' : String) (h : RawExpr.field (.name n) m = .field b m') :
    ["push", "pop", "transfer"].contains m' = false := by cases h; exact kept

/-- The same for a built-in member. -/
theorem member_tie (H : Premises R K u sc) {Γ : ECtx} {n : String} {es : List RawExpr} {x : RawExpr}
    (prep : PreparedCall C sc Γ (.call (.field (.name n) m) args) (.eval es) (.eval [x]))
    (kept : ["push", "pop", "transfer"].contains m = false) (h : Requests C R x i)
    (tie : Tie (first K u) (second K) i (.stmt (.call (.field (.name n) m) args)) sc) :
    Held K u sc (n ++ "." ++ m) := by
  have a := leading_meets (C := C) H.out H.free H.count
  have b := payment_meets (C := C) (sc := sc) H.out sliced_written H.payment
  obtain ⟨l, r⟩ := tie
  change value _ _ _ = value _ _ _ at l r
  have keep := kept_field (n := n) kept
  obtain ⟨_, _, same, _, a⟩ := member_stays a.1 a.2 (fun _ h => by cases h) keep prep (.head _) h
  obtain ⟨_, _, same', _, b⟩ := member_stays b.1 b.2 (fun _ h => by cases h) keep prep (.head _) h
  cases same; cases same'
  exact held_of (by omega) (by omega)

/-- **At `Callable` no built-in on bytes and no slice is `Held`**, so among the discarded built-ins
only `erc7201` can tie. -/
theorem callable_builtin (h : byteBuiltin f = true ∨ f.startsWith "#slice" = true) :
    ¬ Held Callable LeadingCount.lead sc f := by
  have paid : 3 ≤ sliced hoistWeights.call f → f = "#slice" ∨ f = "#sliceCopy" := by
    simp only [sliced, hoistWeights]; repeat' split
    all_goals simp_all
  rintro (c | ⟨one, three⟩)
  · rcases c with rfl | ⟨hash, plain, _⟩
    · exact absurd h (by rw [startsWith_lit]; decide)
    · rcases h with h | h
      · simp [plain] at h
      · exact absurd h (by rw [HoistConditional.prefix_first_ne_export f "#slice" (by decide) hash]; decide)
  · have := LeadingCount.lead_other (sc := sc) (f := f) (by rcases paid three with rfl | rfl <;> decide)
    omega

/-- **A built-in member statement, such as `abi.encode(as);`, leaves nothing to the last component** at
`Callable` and `LeadingCount.lead`: with `callMember` this is its field at the rank, for every `q`. -/
theorem member_last (H : Premises R Callable LeadingCount.lead sc) {Γ : ECtx} {n : String}
    (builtin : builtinMember n m = true) : ComputedLast C R (first Callable LeadingCount.lead)
      (second Callable) q (.call (.field (.name n) m) args) sc Γ := by
  have ⟨bytes, kept⟩ : byteBuiltin (n ++ "." ++ m) = true ∧
      ["push", "pop", "transfer"].contains m = false := by
    simp only [builtinMember, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
      List.mem_cons, List.not_mem_nil, or_false] at builtin
    rcases builtin with ⟨rfl, rfl | rfl | rfl | rfl | rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ <;> decide
  have a := leading_meets (C := C) H.out H.free H.count
  have keep := kept_field (n := n) kept
  refine ⟨fun es es' p x hx i h _ _ _ _ _ tie => ?_, fun as as' p _ _ _ _ _ _ _ _ => ?_⟩
  · obtain ⟨_, _, y, _, _, eq, _⟩ | ⟨_, eq, _⟩ := a.1.computed (fun _ h => by cases h) keep p <;> cases eq
    cases List.mem_singleton.mp hx
    exact absurd (member_tie H p kept h tie) (callable_builtin (.inl bytes))
  · rw [(computed_stays a.1 a.2 (fun _ h => by cases h) keep p).1.2.2 n m rfl] at builtin; cases builtin

/-! ### What the call reaches from there -/

/-- **A dispatch through a name `f` of function type stays below the statement `f(args);`**, in both
components, where the charges are at most the reserve and the preparer returned `actuals`. -/
theorem statement_dispatch {r : Nat} {v : ElabScope → String → Nat} {p : Part}
    {res : Option (Var × PrimTy)} (low : ∀ g, v sc g ≤ r) :
    OutsideOrdinary.LeadingBounds C (value (raised K r v p)) sc f args res
      (value (raised K r v p) (.stmt (.call (.name f) args)) sc) := by
  have bounds := dispatch_noRise (C := C) (args := args) (res := res) (w := 256) (t := false)
    (rn := false) (sf := false) (raised_pays (K := K) (p := p) low f)
  have up := statement_callRet (S := raised K r v p) (sc := sc) (f := f) (as := args) (res := res)
    (w := 256) (t := false) (c₀ := false) (rn := false) (sf := false)
  exact {
    capture := fun s h => Nat.le_trans (bounds.capture s h) up
    destination := fun T y => Nat.le_trans (bounds.destination T y) up
    memoryChain := fun t d as c h₁ h₂ h₃ h₄ => Nat.le_trans (bounds.memoryChain t d as c h₁ h₂ h₃ h₄) up
    candidate := fun h g as h₁ h₂ h₃ => Nat.le_trans (bounds.candidate h g as h₁ h₂ h₃) up
    address := fun h T y => Nat.le_trans (bounds.address h T y) up
    selector := fun h T y a => Nat.le_trans (bounds.selector h T y a) up
    receiver := fun h T y a => Nat.le_trans (bounds.receiver h T y a) up
    selectorChain := fun h a b c d e h₁ h₂ h₃ h₄ =>
      Nat.le_trans (bounds.selectorChain h a b c d e h₁ h₂ h₃ h₄) up }

/-- **The captures, the candidates and the chains of a computed callee `e` stay below `e(args);`**, in
both components. -/
theorem statement_callValue {r : Nat} {v : ElabScope → String → Nat} {p : Part}
    {res : Option (Var × PrimTy)} {w : Nat} {rn : Bool} (low : ∀ g, v sc g ≤ r) (h : Rewritten e) :
    RankPotential.LexLift.CallValueNoRise C (value (raised K r v p)) sc e args res w rn
      (value (raised K r v p) (.stmt (.call e args)) sc) :=
  callValue_noRise (raised_pays low _) (computed_covers (scheme_light ..) h)

end Fields

/-! ## The last component `refined C` -/
section Refined
open RankPotential FreshCallValue RefinedPotential

/-- **The names whose call statement pays for its `.callRet` in `refined C`**: a declared function other
than `#callValue`, an undeclared `#callValue`, and an undeclared name but `address` and the byte literal. -/
def Paid (sc : ElabScope) (f : String) : Prop :=
  if f = callValueName then Undeclared sc
  else sc.funs.any (·.1 == f) = true ∨ f ≠ "address" ∧ f ≠ bytesLitName

private theorem call_own : RawExpr.call f args ∈ ElabV3.statementCallExprs (.call (.name f) args) := by
  simp [ElabV3.statementCallExprs]

private theorem callCost_le {as : List RawExpr} (low : weights C as ≤ weights C args)
    (len : as.length ≤ args.length) : callCost C sc f as ≤ callCost C sc f args := by
  simp only [callCost, call_weight, callReserve]; repeat' split
  all_goals omega

/-- An undeclared call costs less than its statement, but at the two names charged for their arguments. -/
private theorem weight_lt (known : sc.funs.any (·.1 == f) = false) (address : f ≠ "address")
    (literal : f ≠ bytesLitName) : weight C (.call f args) < stmtCost C sc (.call (.name f) args) := by
  refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) (charge_lt_stmtCost (call_own (f := f) (args := args)))
  change _ = RankPotential.charge C sc true (.call f args)
  simp [RankPotential.charge, address, literal, root, known]

/-- **From the statement to its `.callRet`, at a double tie**: `refined C` drops where the call is
`Paid` and the prepared arguments are no heavier and no more than the source ones. The exceptional
parent, an undeclared `#callValue`, is included. -/
theorem refined_callRet (paid : Paid sc f) {as : List RawExpr} (low : weights C as ≤ weights C args)
    (len : as.length ≤ args.length) (res : Option (Var × PrimTy)) (w : Nat) (t c rn sf : Bool) :
    refined C (.callRet f as res w t c rn sf) sc < refined C (.stmt (.call (.name f) args)) sc := by
  have cost := callCost_le (C := C) (sc := sc) (f := f) low len
  unfold Paid at paid
  split at paid
  · subst f; exact (self_pays (i := .callRet callValueName as res w t c rn sf) paid cost).2 _ rfl
  · rename_i other
    refine transfer_stmt (by simp [selfCall?, other]) (Nat.lt_of_le_of_lt cost ?_)
    by_cases known : sc.funs.any (·.1 == f) = true
    · exact potential_callStatement C f args res w t c rn sf other known rfl call_own
    · have ⟨address, literal⟩ := paid.resolve_left known
      have := weight_lt (C := C) (args := args) (Bool.eq_false_iff.mpr known) address literal
      simp only [potential, callCost, known, and_false, if_false, Bool.false_eq_true]; omega

/-- **`Paid` is exact**: elsewhere the `.callRet` on the source arguments costs at least the statement. -/
theorem refined_unpaid (unpaid : ¬ Paid sc f) (res : Option (Var × PrimTy)) (w : Nat)
    (t c rn sf : Bool) :
    refined C (.stmt (.call (.name f) args)) sc ≤ refined C (.callRet f args res w t c rn sf) sc := by
  have reserve := unit_le_reserve (C := C) f args.length
  have big := sixteen_le_unit (C := C)
  have cheap (h : RankPotential.charge C sc true (.call f args) ≤ 8 + weights C args) :
      stmtCost C sc (.call (.name f) args) ≤ 9 + weights C args := by
    have : charges C sc true (ElabV3.statementCallExprs (.call (.name f) args)) ≤ 8 + weights C args := by
      refine charges_le.mpr fun e he => ?_
      simp only [ElabV3.statementCallExprs, RawStmt.exprs, List.mem_cons] at he
      rcases he with rfl | rfl | he
      · exact h
      · have := charge_le (C := C) (sc := sc) (d := true) (.name f)
        simp only [weight] at this; omega
      · have := charge_le (C := C) (sc := sc) (d := true) e
        have := weight_le_weights (C := C) he; omega
    simp only [stmtCost, own, direct, nested]; omega
  unfold Paid at unpaid
  split at unpaid
  · subst f
    have declared : sc.funs.any (·.1 == callValueName) = true := by
      simpa [Undeclared] using unpaid
    have := cheap (by simp only [RankPotential.charge, root, declared, show callValueName ≠ "address" by decide,
      show callValueName ≠ bytesLitName by decide]; simp)
    simp only [refined, selfCall?, if_true, if_neg unpaid, callCost, call_weight, ne_eq, not_true,
      false_and, if_false]
    omega
  · rename_i other
    obtain ⟨absent, special⟩ := not_or.mp unpaid
    have special : f = "address" ∨ f = bytesLitName :=
      Decidable.byContradiction fun h => special (not_or.mp h)
    have := cheap (by simp [RankPotential.charge, special])
    simp only [refined, selfCall?, other, if_false, callCost, call_weight, absent, Bool.false_eq_true,
      and_false]
    omega

/-- **From the statement to the hoist of a discarded built-in**: the hoist requests `refined C` drops
where the operand is no heavier than the call. -/
theorem refined_builtin (absent : undeclared sc f = true) (self : f ≠ callValueName)
    (address : f ≠ "address") (literal : f ≠ bytesLitName) {e : RawExpr}
    (low : weight C e ≤ weight C (.call f args)) (h : Requests C (Within C) e i) :
    refined C i sc < refined C (.stmt (.call (.name f) args)) sc := by
  refine transfer_stmt (by simp [selfCall?, self]) ?_
  have := (ReceiverPush.request_cost (sc := sc) h).1
  have := hoistCost_le (C := C) e
  have known : sc.funs.any (·.1 == f) = false :=
    List.any_eq_false.mpr fun x hx => by have := List.all_eq_true.mp absent x hx; simp_all
  have := weight_lt (C := C) (args := args) known address literal
  change potential C i sc < stmtCost C sc _; omega

/-- **`NamedLast` holds at `refined C`**, behind any two components, for a `Paid` name, where outputs
are `Within`, the passes do not raise the weight, and a discarded built-in that ties is not declared by
the reader. -/
theorem refined_named [FreshNames] {Γ : ECtx} {V W : Call → ElabScope → Nat}
    (within : ∀ a b, R a b → Within C a b) (paid : Paid sc f)
    (light : ∀ as, NamedPrepared C sc Γ f args as → weights C as ≤ weights C args)
    (whole : ∀ e i, DiscardPrepared C sc Γ f args e → Requests C R e i →
      Tie V W i (.stmt (.call (.name f) args)) sc →
      undeclared sc f = true ∧ weight C e ≤ weight C (.call f args)) :
    NamedLast C R V W (refined C) f args sc Γ := by
  have plain (h : byteBuiltin f = true ∨ f = "erc7201" ∨ f.startsWith "#slice" = true) :
      f ≠ callValueName ∧ f ≠ "address" ∧ f ≠ bytesLitName := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;>
      exact absurd h (by rw [startsWith_lit]; decide)
  refine ⟨fun e p i h tie => ?_, fun as p absent w i h _ => ?_, fun as p _ _ bs h len _ => ?_,
    fun as p _ eq _ bs h len _ => ?_⟩
  · obtain ⟨_, _, _, d, _⟩ := id p
    obtain ⟨self, address, literal⟩ := plain (by
      simp only [discardedBuiltin, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, or_assoc] at d
      exact d.1)
    exact refined_builtin (whole e i p h tie).1 self address literal (whole e i p h tie).2
      (TailLexLift.requests_mono within h)
  · obtain ⟨self, address, literal⟩ := plain (by
      simp only [wholeBuiltin, Bool.or_eq_true, beq_iff_eq] at w
      exact w.elim .inl (.inr ∘ .inl))
    refine refined_builtin absent self address literal ?_ (TailLexLift.requests_mono within h)
    have := (light as p)
    simp only [call_weight, callReserve, self, if_false]; omega
  · exact refined_callRet paid (Nat.le_trans (ReceiverPush.prepared_weights (TailLexLift.prepared_mono within h)) (light as p))
      (named_length p ▸ len) ..
  · subst eq
    exact refined_callRet paid (Nat.le_trans (ReceiverPush.prepared_weights (TailLexLift.prepared_mono within h)) (light as p))
      (named_length p ▸ len) ..

/-- **`StatementFamilies.callName` at `Callable`, `LeadingCount.lead` and `refined C`**, at one scope and
state. Besides the outputs, a `Paid` name and passes that do not raise the weight are assumed; that the
reader does not declare a discarded built-in only for `erc7201`. -/
theorem callName_refined [FreshNames] {st : ECtx × Nat} {memo : CallMemo}
    (H : Premises R Callable LeadingCount.lead sc)
    (out : AnyHoistV2.WithinV2 C R (rank (first Callable LeadingCount.lead) (second Callable) (refined C)))
    (within : ∀ a b, R a b → Within C a b) (paid : Paid sc f)
    (light : ∀ as, NamedPrepared C sc st.1 f args as → weights C as ≤ weights C args)
    (whole : f = "erc7201" → undeclared sc f = true ∧
      ∀ e, DiscardPrepared C sc st.1 f args e → weight C e ≤ weight C (.call f args)) :
    StmtArmConditional.StmtSelectedDecreasesAt C
      (rank (first Callable LeadingCount.lead) (second Callable) (refined C))
      (.call (.name f) args) sc st memo :=
  callName H out <| refined_named within paid light fun e i p h tie => by
    have held := builtin_tie H tie (.inl ⟨e, p, h⟩)
    obtain ⟨_, _, _, d, _⟩ := id p
    simp only [discardedBuiltin, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, or_assoc] at d
    rcases d.1 with b | eq | b
    · exact absurd held (callable_builtin (.inl b))
    · exact ⟨(whole eq).1, (whole eq).2 e p⟩
    · exact absurd held (callable_builtin (.inr b))

/-! ### Computed callees -/

/-- **At its rewriting the statement pays**: `refined C` drops from `#callValue(e, as…);`, which an
undeclared `#callValue` makes exceptional, to the `.callRet` that the statement `e(as);` makes. -/
theorem refined_rewritten (fresh : Undeclared sc) {actual : List RawExpr}
    (low : weights C actual ≤ weights C (e :: args)) (len : actual.length ≤ args.length + 1) :
    refined C (.callRet callValueName actual none 256 false false false false) sc <
      refined C (.stmt (.call (.name callValueName) (e :: args))) sc :=
  refined_callRet (by rw [Paid, if_pos rfl]; exact fresh) low len ..

/-- **A last component `q` that charges `e(as);` at least what `refined C` charges its rewriting, and a
`.callRet` as `refined C` does, meets `ComputedLast`**, where `#callValue` is undeclared, outputs are
`Within` and the passes do not raise the weight of `e` and `as`. -/
theorem rewritten_last [FreshNames] {Γ : ECtx} {V W q : Call → ElabScope → Nat} {A : Scheme}
    (M : Meets C R A sc) (out : AnyHoistV2.WithinV2 C R (rank V W q))
    (within : ∀ a b, R a b → Within C a b) (fresh : Undeclared sc) (h : Rewritten e)
    (light : ∀ as as', PreparedCall C sc Γ (.call e args) (.call (.name callValueName) as)
      (.call (.name callValueName) as') →
        weights C as' ≤ weights C (e :: args))
    (reads : refined C (.stmt (.call (.name callValueName) (e :: args))) sc ≤ q (.stmt (.call e args)) sc)
    (same : ∀ as, q (.callRet callValueName as none 256 false false false false) sc =
      refined C (.callRet callValueName as none 256 false false false false) sc) :
    ComputedLast C R V W q (.call e args) sc Γ := by
  refine ⟨fun es es' p x hx i _ _ _ _ _ _ _ => ?_, fun as as' p st memo P actual _ _ run _ => ?_⟩
  · obtain ⟨n, m, _, eq, b, _⟩ | ⟨_, eq, _⟩ := M.computed h.1 h.2.1 p
    · rw [h.2.2 n m eq] at b; cases b
    · cases eq
  · have prep := HoistCallTailDecreases.prepared_of_outputs
      (fun e sc st m o st' m' run => out e sc o ⟨st, m, st', m', run⟩) _ _ as' _ _ _ _ _ _ run
    have count : actual.length ≤ as'.length :=
      HoistCallTailDecreases.prepared_length _ _ _ as' _ _ _ _ _ _ run
    have len : as'.length = args.length + 1 := by
      obtain ⟨_, _, _, _, _, eq, _⟩ | ⟨_, eq, _, _, len⟩ := M.computed h.1 h.2.1 p <;> cases eq
      exact len
    rw [same]
    exact Nat.lt_of_lt_of_le (refined_rewritten fresh (Nat.le_trans (ReceiverPush.prepared_weights (TailLexLift.prepared_mono within prep)) (light as as' p))
      (len ▸ count)) reads

/-- **The statement as written does not pay**, whatever is declared: `statementCallExprs` charges
`e(as);` for `e` and `as`, and not for the call. -/
theorem refined_computed (name : ∀ x, e ≠ .name x) (res : Option (Var × PrimTy)) (w : Nat)
    (t c rn sf : Bool) : refined C (.stmt (.call e args)) sc <
      refined C (.callRet callValueName (e :: args) res w t c rn sf) sc := by
  have reserve := unit_le_reserve (C := C) callValueName (e :: args).length
  have big := sixteen_le_unit (C := C)
  have exprs : ElabV3.statementCallExprs (.call e args) = e :: args := by
    cases e <;> first | rfl | exact absurd rfl (name _)
  have self : selfCall? (.call e args) = none := by
    cases e <;> first | rfl | exact absurd rfl (name _)
  have own : charges C sc true (e :: args) ≤ weights C (e :: args) := charges_le.mpr fun x hx =>
    Nat.le_trans (charge_le x) (weight_le_weights hx)
  simp only [refined, self, stmtCost, RankPotential.own, direct, exprs, nested, callCost, call_weight,
    ne_eq, not_true, false_and, if_false]
  omega
end Refined

/-! ## Where the comparisons fail at `refined C` -/
section Failures
open RankPotential FreshCallValue RefinedPotential
variable [FreshNames] {T : ElabScope → Scheme} {Γ : ECtx}

omit [FreshNames] in
private theorem named_tie (L : Light (S sc)) : value S (.callRet f as none 256 false false false false) sc =
    value S (.stmt (.call (.name f) as)) sc := by
  rw [call_statement, L.atom, Nat.zero_max]; rfl

/-- **`f();` at an unpaid name**: `address`, the byte literal, or a declared `#callValue`. Both first
components tie and `refined C` does not drop, so the comparison `ordinary` fails, for any output
relation and any two light schemes. -/
theorem unpaid_fails (L : Light (S sc)) (M : Light (T sc)) (unpaid : ¬ Paid sc f) :
    ¬ NamedLast C R (value S) (value T) (refined C) f [] sc Γ := fun last => by
  have special : f = callValueName ∨ f = "address" ∨ f = bytesLitName := by
    unfold Paid at unpaid; split at unpaid
    · exact .inl ‹_›
    · exact .inr (Decidable.byContradiction fun h => unpaid (.inr (not_or.mp h)))
  have plain : discardedBuiltin C f = false ∧ wholeBuiltin f = false ∧ ModOp.ofName? f = none ∧
      f ≠ "constructor" := by
    have : (byteBuiltin f || f == "erc7201") = false ∧ wholeBuiltin f = false ∧
        ModOp.ofName? f = none ∧ f ≠ "constructor" := by rcases special with rfl | rfl | rfl <;> decide
    have slice : f.startsWith "#slice" = false := by
      rcases special with rfl | rfl | rfl <;> exact (startsWith_lit _ _).trans (by decide)
    exact ⟨by simp only [discardedBuiltin, this.1, slice, Bool.or_self, Bool.false_and], this.2⟩
  have prep : NamedPrepared C sc Γ f [] [] := by
    refine ⟨[], [], [], plain.1, rfl, ?_, rfl, rfl⟩
    unfold fnArgs; split
    · rw [fnPure_call_nil]; rfl
    · rfl
  have := last.ordinary [] prep (.inr ⟨plain.2.1, plain.2.2.1⟩) plain.2.2.2 [] (fun _ h => nomatch h)
    (Nat.le_refl _) ⟨named_tie L, named_tie M⟩
  exact Nat.not_lt.mpr (refined_unpaid unpaid ..) this

/-- `x[y]` on a `bytes32` and what the byte pass makes of it. -/
private theorem byte_pass : bytesPure C byteCtx (.index (.name "x") (.name "y")) =
    pure (byteAt (.name "y")) := by
  have x : bytesOf? C byteCtx (.name "x") = some 32 := by
    rw [bytesOf?_name]; simp [localBytes?, byteCtx, lookupBy, LocalTy.shape]
  rw [bytesPure_index]
  have plain : (RawExpr.name "y").hasIncDec = false := by simp only [RawExpr.hasIncDec, RawExpr.any]; rfl
  simp only [(bytesPure_other C byteCtx).2.1, x, plain, pure_bind]
  rfl

/-- **`f(x[y]);` of a declared `f`, with `x` a `bytes32`**: the byte pass makes the argument heavier,
`f` owes its arguments only, and `refined C` does not drop, though the first components tie. -/
theorem passes_fail (L : Light (S sc)) (M : Light (T sc)) (declared : sc.funs.any (·.1 == "f") = true)
    (free : ∀ g, g = "uint8" ∨ g = bytesIndexName → (S sc).w.call g = 0 ∧ (T sc).w.call g = 0)
    (unary : (S sc).w.unary = 0 ∧ (T sc).w.unary = 0) :
    ¬ NamedLast C R (value S) (value T) (refined C) "f" [.index (.name "x") (.name "y")] sc byteCtx :=
    fun last => by
  have prep : NamedPrepared C sc byteCtx "f" [.index (.name "x") (.name "y")] [byteAt (.name "y")] := by
    refine ⟨[.index (.name "x") (.name "y")], [.index (.name "x") (.name "y")], [byteAt (.name "y")],
      ?_, rfl, ?_, ?_, ?_⟩
    · simp only [discardedBuiltin, show (byteBuiltin "f" || "f" == "erc7201") = false by decide,
        show "f".startsWith "#slice" = false from (startsWith_lit _ _).trans (by decide), Bool.or_self,
        Bool.false_and]
    · simp only [fnArgs, show ("f" == callValueName) = false by decide, Bool.false_eq_true, if_false,
        List.mapM_cons, List.mapM_nil, fnPure_index, (fnPure_other C byteCtx).2.1, pure_bind]; rfl
    · simp only [List.mapM_cons, List.mapM_nil, byte_pass, pure_bind]; rfl
    · simp only [List.mapM_cons, List.mapM_nil, byteAt, narrowPure_call,
        (narrowPure_other C sc.unchecked byteCtx).1, (narrowPure_other C sc.unchecked byteCtx).2.1,
        pure_bind]; rfl
  have tie {S : ElabScope → Scheme} (L : Light (S sc)) (free : ∀ g, g = "uint8" ∨ g = bytesIndexName →
      (S sc).w.call g = 0) (unary : (S sc).w.unary = 0) :
      value S (.callRet "f" [byteAt (.name "y")] none 256 false false false false) sc =
        value S (.stmt (.call (.name "f") [.index (.name "x") (.name "y")])) sc := by
    rw [call_statement]
    simp [value, byteAt, exprPotential, exprPotentials, L.atom, free _ (.inl rfl), free _ (.inr rfl), unary]
  have undeclared' : undeclared sc "f" = false := by
    obtain ⟨x, hx, eq⟩ := List.any_eq_true.mp declared
    exact List.all_eq_false.mpr ⟨x, hx, by simp_all⟩
  have low := last.ordinary _ prep (.inl undeclared') (by decide) _ (fun _ h => .inl h) (Nat.le_refl _)
    ⟨tie L (fun g h => (free g h).1) unary.1, tie M (fun g h => (free g h).2) unary.2⟩
  have low := (stmt_iff (by simp [selfCall?, callValueName])).mp low
  have big := sixteen_le_unit (C := C)
  have heavy : weight C (byteAt (.name "y")) = unit C * 1 + 0 + (unit C * 6 + 0 + 1) := rfl
  simp only [potential, callCost, weights, heavy, slack, stmtCost, own, direct, nested,
    ElabV3.statementCallExprs, RawStmt.exprs, charges, RankPotential.charge, root, declared, weight, hoistCost,
    show "f" ≠ callValueName by decide, show "f" ≠ "address" by decide,
    show "f" ≠ bytesLitName by decide, ne_eq, not_false_eq_true, and_self, or_true, or_self, if_true, if_false] at low
  omega

/-- **It fails so at the raised rank**, under the premises of the fields. -/
theorem passes_fail_raised {K : String → Prop} {u : ElabScope → String → Nat} (H : Premises R K u sc)
    (declared : sc.funs.any (·.1 == "f") = true) : ¬ NamedLast C R (first K u) (second K) (refined C) "f"
      [.index (.name "x") (.name "y")] sc byteCtx :=
  passes_fail (scheme_light ..) (scheme_light ..) declared
    (fun g h => by
      have wr : TryPushCodings.Written g := .fixed (by rcases h with rfl | rfl <;> decide)
      exact ⟨(if_neg (H.out g wr)).trans (H.free g wr), (if_neg (H.out g wr)).trans (sliced_written g wr)⟩)
    ⟨rfl, rfl⟩

/-- A callee that is no name, and a local of function type. -/
private def pointer : RawExpr := .ternary (.bool true) (.name "f") (.name "f")
private def pointerCtx : ECtx := [("f", .val .uint 256 [("#function()", 1)])]

/-- **`(true ? f : f)();` through a function value**: the run of the preparer returns the captured call
`#callValue(true ? f : f)`, both first components tie, and `refined C` does not drop, whatever the
reader declares. So the comparison `dispatch`, which `callValue` uses, fails at this statement. -/
theorem computed_fails (L : Light (S sc)) (M : Light (T sc)) :
    ¬ ComputedLast C R (value S) (value T) (refined C) (.call pointer []) sc pointerCtx := fun last => by
  have typed : (fnTyOfExpr C pointerCtx pointer).isSome = true := by
    have row : "#function()".startsWith "#function(" = true :=
      (Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk
        "#function()".data "#function(".data).trans (by decide)
    simp [pointer, pointerCtx, fnTyOfExpr, fnTyOf?, localFn?, lookupBy, LocalTy.shape, fnRow?, row]
  have fn : fnPure C pointerCtx (.call callValueName [pointer]) = pure (.call callValueName [pointer]) := by
    rw [fnPure_callValue _ _ _ _ _ (by decide) (by simp [show encodeBuiltin callValueName = false by decide])
      (by decide)]
    simp only [pointer, extMember?, fnPure_ternary, (fnPure_other C pointerCtx).2.1,
      (fnPure_other C pointerCtx).2.2, List.mapM_nil, pure_bind]
  have prep : PreparedCall C sc pointerCtx (.call pointer []) (.call (.name callValueName) [pointer])
      (.call (.name callValueName) [pointer]) := by
    refine ⟨.call pointer [], .call (.name callValueName) [pointer], .call (.name callValueName) [pointer],
      0, {}, {}, rfl, rfl, ?_, ?_, ?_⟩
    · unfold entryFn
      simp only [beq_self_eq_true, if_true]
      change ((ElabM.lift (fnPure C pointerCtx (.call callValueName [pointer])) >>= fun v =>
        match v with
        | .call _ xs => pure (.call (.name callValueName) xs)
        | _ => pure (.call (.name callValueName) [pointer])) : ElabM RawStmt) sc _ _ = _
      rw [fn]; rfl
    · simp only [bytesStmt, RawStmt.mapExprsM, (bytesPure_other C pointerCtx).2.1, List.mapM_cons,
        List.mapM_nil, pointer, bytesPure_ternary, (bytesPure_other C pointerCtx).2.2, pure_bind]; rfl
    · simp only [RawStmt.mapExprsM, (narrowPure_other C _ pointerCtx).2.1, List.mapM_cons,
        List.mapM_nil, pointer, narrowPure_ternary, (narrowPure_other C _ pointerCtx).2.2, pure_bind]; rfl
  have run (k : DecodeKnot C) : (callBodyRec C k).hoistCallArgs callValueName [pointer] sc (pointerCtx, 0) {} =
      .ok ((([], [pointer]), (pointerCtx, 0)), {}) := by
    change hoistCallArgsWith C _ _ callValueName [pointer] sc (pointerCtx, 0) {} = _
    have r₁ {β} (f : ElabScope → ElabM β) : ((read : ElabM ElabScope) >>= f) sc (pointerCtx, 0) {} =
      f sc sc (pointerCtx, 0) {} := rfl
    have r₂ {β} (f : ECtx → ElabM β) : ((ctx : ElabM ECtx) >>= f) sc (pointerCtx, 0) {} =
      f pointerCtx sc (pointerCtx, 0) {} := rfl
    unfold hoistCallArgsWith
    rw [r₁]
    dsimp only
    rw [r₂]
    by_cases h : (callValueName != "constructor" && sc.funs.all (·.1 != callValueName) &&
        (fnTyOf? C pointerCtx callValueName).isSome) = true
    · rw [if_pos h]; rfl
    · rw [if_neg h, pure_bind]
      refine (r₂ _).trans ?_
      rw [if_pos (by simp only [List.head?_cons, Option.bind_some, typed]; decide)]
      rfl
  have rw' : Rewritten pointer :=
    ⟨fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  have tie {S : ElabScope → Scheme} (L : Light (S sc)) :
      value S (.callRet callValueName [pointer] none 256 false false false false) sc =
        value S (.stmt (.call pointer [])) sc :=
    (named_tie L).trans (rewrite_eq L rw'.1 rw'.2.1 rw'.2.2)
  have low := last.dispatch _ _ prep _ _ _ _ _ _ (run _) ⟨tie L, tie M⟩
  exact Nat.lt_asymm low (refined_computed (fun _ h => by cases h) none 256 false false false false)
end Failures

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.named_iff' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms named_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.computed_iff' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms computed_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.leading_meets' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms leading_meets
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.payment_meets' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms payment_meets
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.callName' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callName
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.callMember' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callMember
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.callValue' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callValue
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.member_last' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms member_last
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.statement_dispatch' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms statement_dispatch
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.statement_callValue' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms statement_callValue
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.callName_refined' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callName_refined
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.rewritten_last' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rewritten_last
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.unpaid_fails' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unpaid_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.passes_fail' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms passes_fail
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.passes_fail_raised' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms passes_fail_raised
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.computed_fails' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms computed_fails

end Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls
