import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.WithExpr
import Solidity.Correctness.Lowering.Total.CalleeInference

/-!
Registered-call decomposition and inference in the live Source context.
The registry is unrestricted: only the outer name must be unclaimed for the
ordinary-call branch, and children may contain registered calls. Successful
argument producers supply spelling; child inference and live overload selection
remain explicit local obligations. These facts do not assert request coverage,
registry faithfulness, or the outstanding `lowerLoopsCorrect` statement.
-/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.RegisteredCalls

open Source (Syn STy Typed TypedArgs)
open CallSpellExt

variable {T : Tables} {R : Registry} {f : String} {args : List RawExpr}

/-- The canonical spelling exposes exactly the registry's first-match dispatch.
A claimed call does not recursively spell its raw arguments. -/
theorem call_cases {t : Syn .expr} (h : ExprX T R (.call f args) t) :
    (∃ c, R.lookup f = some c ∧ c.spell args = some t) ∨
    (R.lookup f = none ∧ ∃ ts, ExprsX T R args ts ∧
      t = .call (.ident f) (.positional ts)) := by
  have hd := Calls.of_spelling h
  cases hr : R.lookup f with
  | some c => exact Or.inl ⟨c, rfl, by simpa only [Calls.expr, hr] using hd⟩
  | none =>
    simp only [Calls.expr, hr, Option.map_eq_some_iff] at hd
    obtain ⟨ts, hs, ht⟩ := hd
    exact Or.inr ⟨rfl, ts, Calls.exprs_spellsX _ _ hs, ht.symm⟩

/-- Only the outer name is unclaimed; registered children retain their v2 spelling. -/
theorem ordinary_spelling {ts : Syn (.list .expr)}
    (hr : R.lookup f = none) (hs : ExprsX T R args ts) :
    ExprX T R (.call f args) (.call (.ident f) (.positional ts)) ∧
    Calls.expr T R (.call f args) = some (.call (.ident f) (.positional ts)) := by
  have h : ExprX T R (.call f args) (.call (.ident f) (.positional ts)) :=
    .call f (by simp only [Registry.claims, hr, Option.isSome_none]) hs
  exact ⟨h, Calls.of_spelling h⟩

/-- A claimed spelling's refusal cannot fall back to ordinary-call decoding. -/
theorem claimed_refused {c : CallSpelling}
    (hr : R.lookup f = some c) (hs : c.spell args = none) :
    Calls.expr T R (.call f args) = none ∧
    ¬ ∃ t, ExprX T R (.call f args) t := by
  have hn : Calls.expr T R (.call f args) = none := by
    simp only [Calls.expr, hr, hs]
  refine ⟨hn, ?_⟩
  rintro ⟨t, ht⟩
  have he := Calls.of_spelling ht
  rw [hn] at he
  cases he

variable {Γ : Source.Ctx} {n : Nat} {ts : Syn (.list .expr)}
  {σs ps rs : List STy} {d : Source.Decl}

/-- Canonical registered spelling and actual inference select the declaration
from the live context, with the argument equation at the implementation's fuel. -/
theorem inferN_live_call {da : TypedArgs Γ ts σs}
    (hr : R.lookup f = none) (hs : ExprsX T R args ts)
    (ha : TypedArgs.inferN n Γ ts = some ⟨σs, da⟩)
    (hf : (Γ.functions f).filter (CalleeSelection.fits Γ σs) = [d])
    (hd : d.fnSig Γ.env = some (ps, rs)) :
    ExprX T R (.call f args) (.call (.ident f) (.positional ts)) ∧
    Calls.expr T R (.call f args) = some (.call (.ident f) (.positional ts)) ∧
    Typed.inferN (n + 1) Γ (.call (.ident f) (.positional ts)) =
      some ⟨STy.ret rs, CalleeSelection.typedCall da hf hd⟩ :=
  ⟨(ordinary_spelling hr hs).1, (ordinary_spelling hr hs).2,
    CalleeInference.inferN_call_selected ha hf hd⟩

/-- A binding added after spelling hides the callee. Inference uses that live
binding, even when the same spelling was callable in an earlier context. -/
theorem inferN_shadowed {τ : STy} {da : TypedArgs (Γ.push f τ) ts σs}
    (hr : R.lookup f = none) (hs : ExprsX T R args ts)
    (ha : TypedArgs.inferN n (Γ.push f τ) ts = some ⟨σs, da⟩) :
    Calls.expr T R (.call f args) = some (.call (.ident f) (.positional ts)) ∧
    Typed.inferN (n + 1) (Γ.push f τ) (.call (.ident f) (.positional ts)) = none := by
  refine ⟨(ordinary_spelling hr hs).2, CalleeInference.local_inferN (i := 0) ha ?_⟩
  simp only [Source.Ctx.push, List.map_cons, List.idxOf?_cons, beq_self_eq_true,
    ↓reduceIte]

variable (C : Contract) [FreshNames]

/-- Scalar argument preparation consults the live reader's first binding,
not the contract's global function list. The full model-to-Source declaration
correspondence is not asserted by this dispatch equation. -/
theorem hoistCallArgs_scalar_binding
    (H : RawExpr → ElabM (SProg C × RawExpr)) (stmt : RawStmt → ElabM (SProg C))
    (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) (fd : FunDecl)
    (hc : (f == "constructor") = false) (hv : (f == callValueName) = false)
    (hd : Semantics.lookupBy f sc.funs = some fd)
    (hp : fd.params.any (fun (_, T) => T matches .ref _) = false) :
    hoistCallArgsWith C H stmt f args sc st m = hoistArgsWith C H args sc st m := by
  have hn : sc.funs.all (fun p => p.1 != f) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hm := List.all_eq_true.mp h (f, fd) (Semantics.lookupBy_eq_some_mem hd)
    simp only [bne_self_eq_false, Bool.false_eq_true] at hm
  unfold hoistCallArgsWith
  extract_lets P0 prepared0 late copies0 finish
  clear_value finish
  have hr {α : Type} (k : ElabScope → ElabM α) :
      ((read : ElabM ElabScope) >>= k) sc st m = k sc sc st m := rfl
  rw [hr]
  extract_lets selected ordinary value
  have hs : selected = some fd := by
    simp only [selected, hc, Bool.false_eq_true, if_false, hd]
  have ho (u : PUnit) : ordinary u = hoistArgsWith C H args := by
    dsimp -zeta -zetaHave only [ordinary]
    rw [hs]
    dsimp -zeta -zetaHave only
    extract_lets loop checked
    clear_value loop checked
    simp only [bind_pure]
    split
    · rename_i h
      obtain ⟨⟨x, t⟩, hm, ht⟩ := List.any_eq_true.mp h
      have hf := List.any_eq_false.mp hp (x, t) hm
      cases t <;> simp_all only [Bool.false_eq_true, not_true_eq_false]
    · rfl
  have hx {α : Type} (k : ECtx → ElabM α) :
      (ctx >>= k) sc st m = k st.1 sc st m := rfl
  have hv' (u : PUnit) : value u sc st m = hoistArgsWith C H args sc st m := by
    simp only [value, hv, Bool.false_and, Bool.false_eq_true, if_false, pure_bind, hx, ho]
  simp only [hn, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false, pure_bind, hx, hv']

/-- Successful argument preparation supplies the canonical residual call,
including reference captures and registered calls within its children. -/
theorem hoistCallArgs_spelling (H : RawExpr → ElabM (SProg C × RawExpr))
    (stmt : RawStmt → ElabM (SProg C))
    (hr : R.lookup f = none)
    (hin : ∀ a ∈ args, ∃ t, ExprX T R a t)
    (hh : ∀ a ∈ args, ElabControlProof.Obs (H a) (fun out => ∃ t, ExprX T R out.2 t)) :
    ElabControlProof.Obs (hoistCallArgsWith C H stmt f args)
      (fun out => ∃ ts, ExprsX T R out.2 ts ∧
        ExprX T R (.call f out.2) (.call (.ident f) (.positional ts)) ∧
        Calls.expr T R (.call f out.2) = some (.call (.ident f) (.positional ts)) ∧
        Tables.WithExpr.stmt T (Calls.expr T R) .body (.ret (some (.call f out.2))) =
          some (.returnStmt (.some (.call (.ident f) (.positional ts))))) := by
  intro sc st m out st' m' h
  obtain ⟨ts, hs, _⟩ := hoistCallArgs_spells C H stmt f args hin hh sc st m out st' m' h
  refine ⟨ts, hs, (ordinary_spelling hr hs).1, (ordinary_spelling hr hs).2, ?_⟩
  simp only [Tables.WithExpr.stmt, (ordinary_spelling hr hs).2, Option.map_some]

/-- On an actual successful producer run, individual residual-child equations
at their decreasing fuels and selection in the live context yield Source's
actual inference result. No whole-expression inference premise is used. -/
theorem hoistCallArgs_infer (H : RawExpr → ElabM (SProg C × RawExpr))
    (stmt : RawStmt → ElabM (SProg C))
    (hr : R.lookup f = none)
    (hin : ∀ a ∈ args, ∃ t, ExprX T R a t)
    (hh : ∀ a ∈ args, ElabControlProof.Obs (H a) (fun out => ∃ t, ExprX T R out.2 t))
    {sc st m out st' m'}
    (run : hoistCallArgsWith C H stmt f args sc st m = .ok ((out, st'), m'))
    (fuel : ∀ ts, ExprsX T R out.2 ts → (CalleeInference.argExprs ts).length < n)
    (lengths : ∀ ts, ExprsX T R out.2 ts → σs.length = (CalleeInference.argExprs ts).length)
    (children : ∀ ts, ExprsX T R out.2 ts → ∀ i e σ,
      (CalleeInference.argExprs ts)[i]? = some e → σs[i]? = some σ →
      ∃ de, Typed.inferN (n - 1 - i) Γ e = some ⟨σ, de⟩)
    (hf : (Γ.functions f).filter (CalleeSelection.fits Γ σs) = [d])
    (hd : d.fnSig Γ.env = some (ps, rs)) :
    ∃ ts, ∃ da : TypedArgs Γ ts σs,
      ExprX T R (.call f out.2) (.call (.ident f) (.positional ts)) ∧
      Calls.expr T R (.call f out.2) = some (.call (.ident f) (.positional ts)) ∧
      Typed.inferN (n + 1) Γ (.call (.ident f) (.positional ts)) =
        some ⟨STy.ret rs, CalleeSelection.typedCall da hf hd⟩ := by
  obtain ⟨ts, hs, _⟩ := hoistCallArgs_spells C H stmt f args hin hh sc st m out st' m' run
  obtain ⟨da, ha⟩ := CalleeInference.argsN_of_each (fuel ts hs) (lengths ts hs) (children ts hs)
  exact ⟨ts, da, inferN_live_call hr hs ha hf hd⟩

omit [FreshNames] in
/-- Registered expressions do not bypass the existing request decoder's callee
refusal. Full callee-body coverage remains a separate obligation. -/
theorem callee_request_refused {r : Request} {c : CalleeRequest}
    (hc : r.callee = some c) : Calls.decode T R r = none := by
  simp only [Calls.decode, WithExpr.decode, plain, hc, Option.isNone_some,
    Bool.false_and, Bool.false_eq_true, if_false]

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.RegisteredCalls
