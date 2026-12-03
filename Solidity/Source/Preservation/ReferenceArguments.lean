import Solidity.Source.Preservation.AllocatingFragment


namespace Solidity.Source.Preservation
open EM

inductive ExactArgs {E : Env} (A : Decl → Prop) {Γ : RCtx} :
    {ts : List STy} → RConvArgs E Γ ts → Prop
  | nil : ExactArgs A .nil
  | cons {τ : STy} {ts : List STy} {e : RExpr E Γ τ} {es : RConvArgs E Γ ts}
      (h : τ.implicit E.isBase E.mapFree τ = true) :
      AllocatingExpr A e → ExactArgs A es → ExactArgs A (.cons e h es)


example {E : Env} {Γ : RCtx} {τ : STy} (v : RVal E.layout τ) (s : EMState E Γ) :
    (getV v : EM E Γ _).run s = (v.get, s) := by
  unfold getV EM.lift
  cases v.get <;> rfl

example {E : Env} {Γ : RCtx} {τ : STy} (v : RVal E.layout τ) (s : EMState E Γ)
    (h : ∀ x : Val E.layout τ, v ≠ .val x) :
    (getV v : EM E Γ _).run s = (.error (.stuck "not a plain value"), s) := by
  cases v with
  | val x => exact (h x rfl).elim
  | const _ | strLit _ | hex _ _ | tuple _ => rfl

theorem getV_ref_mem {E : Env} {Γ : RCtx} {τ : STy} (v : RVal E.layout τ) (H : HeapTy) :
    Hoare (fun y => MemOK E H y ∧ RValOK E y.2.heap.ty v) (getV (Γ := Γ) v)
      (fun x y => MemOK E H y ∧ x.RefOK E y.2.heap.ty) (fun _ y => MemOK E H y) := by
  refine Hoare.lift' ?_
  intro y h
  cases v with
  | val x => exact h
  | const _ | strLit _ | hex _ _ | tuple _ => exact h.1


example {E : Env} {Γ : RCtx} {σ τ : STy} {ts : List STy} (G : Glob E) (F : Fr) (n : Nat)
    (e : RExpr E Γ σ) (h : σ.implicit E.isBase E.mapFree τ = true) (es : RConvArgs E Γ ts)
    (plan : FailureExecution.RuntimePlan) (known : Bool) :
    evalConvArgs (plan := plan) (calldataKnown := known) G F (n+1) (.cons e h es) = (do
      let v ← getV (← convRV F n τ (← evalE (plan := plan) (calldataKnown := known) G F n e))
      pure (.cons v (← evalConvArgs (plan := plan) (calldataKnown := known) G F n es))) := by
  exact evalConvArgs.eq_3 G F plan known n σ τ ts e h es

example {E : Env} {Γ : RCtx} {ts : List STy} (G : Glob E) (F : Fr) (es : RConvArgs E Γ ts)
    (plan : FailureExecution.RuntimePlan) (known : Bool) :
    evalConvArgs (plan := plan) (calldataKnown := known) G F 0 es = halt .timeout := by
  exact evalConvArgs.eq_1 G F es plan known

example {E : Env} {Γ : RCtx} (G : Glob E) (F : Fr) (n : Nat)
    (plan : FailureExecution.RuntimePlan) (known : Bool) :
    evalConvArgs (plan := plan) (calldataKnown := known) G F (n+1) (.nil : RConvArgs E Γ []) = pure .nil := by
  exact evalConvArgs.eq_2 G F plan known n

theorem eval_exact_args_mem {E : Env} {A : Decl → Prop} {G : Glob E} {c : String}
    (calls : CallsOK A G c) (F : Fr) (contract : F.contract = c) :
    ∀ n {Γ : RCtx} {ts : List STy} (es : RConvArgs E Γ ts), ExactArgs A es → ∀ H,
      Hoare (MemOK E H) (evalConvArgs G F n es)
        (fun vs y => MemOK E H y ∧ RValsOK E y.2.heap.ty vs.toR) (fun _ y => MemOK E H y)
  | 0, _, _, _, _, _ => by rw [evalConvArgs.eq_1]; exact Hoare.halt' (fun _ h => h)
  | n+1, _, _, _, admitted, H => by
    cases admitted with
    | nil =>
      rw [evalConvArgs.eq_2]
      exact Hoare.pure' (fun _ h => ⟨h, trivial⟩)
    | @cons τ ts e es same head tail =>
      rw [evalConvArgs.eq_3]
      refine Hoare.bind (eval_allocating_mem calls F contract n e head H) (fun v => ?_)
      rw [convRV_identity, pure_bind]
      refine Hoare.bind (getV_ref_mem v H) (fun x => ?_)
      refine Hoare.bind (Hoare.memGrow (R := fun H' => x.RefOK E H')
        (fun H' => eval_exact_args_mem calls F contract n es tail H')) (fun vs => ?_)
      refine Hoare.pure' (fun y h => ?_)
      rcases h.2.2 with ⟨H', hx, growth⟩
      exact ⟨h.1, Val.RefOK.mono growth hx, h.2.1⟩

#print axioms getV_ref_mem
#print axioms eval_exact_args_mem
end Solidity.Source.Preservation
