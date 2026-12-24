import Solidity.Calculus.CloseFrame
import Solidity.Examples.SumInvariants.Operations
import Solidity.Examples.SumInvariants.RefundEscrow

/-!
# Rules for runs with callbacks, for any contract

What `RefundEscrow.lean`'s `AfterC` and the `After` rules beside it lack for a marketplace: guards that revert, a call in `try`
form, a low-level payment, a call with results, structs in memory and `delete`.
-/

namespace Solidity.Examples.Stress.NftMarketplace
open MappingSum Lifetime Solidity.Examples.SumInvariants Operations
attribute [local irreducible] bsum
attribute [local semireducible] Path.append Path.index
variable {C : Contract} {Γ Δ Γ₁ Ξ : Ctx} {σ : State C Γ} {J : StateInv C} {Q : State C Δ → Prop}
/-- `if (c) thn` whose branch never commits: the run goes on where `c` is false. -/
theorem AfterC.guard {c : Val C Γ .bool} {thn : Prog C Γ Γ₁} {P : Prog C Γ Δ}
    (stop : AfterC J σ thn fun _ => False) (h : c.evalT σ = .ok false → AfterC J σ P Q) :
    AfterC J σ (.cons (.ite c thn .nil) P) Q := by
  apply AfterC.cons; intro o he
  cases he with
  | det hf => cases hf
  | iteHalt => trivial
  | iteThen hc hp => rename_i o; have := stop _ hp; cases o <;> first | exact this.elim | exact this
  | iteElse hc hp => cases hp; exact h hc
/-- A call in the `try` form or as a statement, to other contracts: `J` is owed when control
leaves; any storage and balance with `J` may come back, and a failure clause reverts. -/
theorem AfterC.tryCall {ρ κ Γ₂ Γ₃ Γ₄ ps Γf : Ctx} {call : ExtCall C Γ} {rets : Binders ρ}
    {ok : Prog C (ρ ++ Γ) Γ₁} {err : Prog C Γ Γ₂} {code : CodeBinder κ} {pnc : Prog C (κ ++ Γ) Γ₃}
    {other : Prog C Γ Γ₄} {sargs : Args C Γ ps} {sbody : Prog C (ρ ++ ps) Γf} {P : Prog C Γ Δ}
    (leaves : J.at σ)
    (back : ∀ st nt sb r, J.at (σ.havoc st nt sb) →
      AfterC J ((σ.havoc st nt sb).withEnv (TEnv.append ρ r σ.env)) ok fun t =>
        AfterC J (t.drop ((Ext.append Γ ρ).trans ok.ext)) P Q)
    (he : AfterC J σ err fun _ => False) (hp : ∀ e, AfterC J (σ.withEnv e) pnc fun _ => False)
    (ho : AfterC J σ other fun _ => False) :
    AfterC J σ (.cons (.tryCall call rets ok err code pnc other sargs sbody false) P) Q := by
  apply AfterC.cons; intro o h
  cases h with
  | det h => cases h
  | tryRevert => trivial
  | tryDecode => trivial
  | tryViolated h => exact h leaves
  | tryOk _ hj _ hr _ =>
    rename_i o _ _; have := back _ _ _ _ hj _ hr; cases o <;> exact this
  | tryError _ hr =>
    rename_i o _; have := he _ hr; cases o <;> first | exact this.elim | exact this
  | tryPanic _ hr =>
    rename_i o _; have := hp _ _ hr; cases o <;> first | exact this.elim | exact this
  | tryOther _ hr =>
    rename_i o _; have := ho _ hr; cases o <;> first | exact this.elim | exact this
/-- `(bool ok, ) = r.call{value: a}("");`: `J` is owed after the payment and all that comes back. -/
theorem AfterC.send {pv : Idx Γ (.val .bool)} {r a : Val C Γ .uint} {P : Prog C Γ Δ}
    (exit : After σ (TRun.transfer r a) J.at)
    (paid : ∀ t : State C Γ, J.at t → AfterC J (t.setLocal pv (true : Bool)) P Q)
    (failed : AfterC J (σ.setLocal pv (false : Bool)) P Q) :
    AfterC J σ (.cons (.send pv r a true) P) Q := by
  apply AfterC.cons; intro o h
  cases h with
  | det h => cases hp : J.pay <;> simp [Stmt.forksIn, hp] at h
  | sendHalt => trivial
  | sendFailed => exact failed
  | sendRefused => exact failed
  | sendViolated _ hr hj => exact hj (exit _ hr)
  | sendResume _ _ _ hj => exact paid _ hj
/-- A branch that only reverts, with callbacks. -/
theorem AfterC.reverts {P : Prog C Γ Δ} : AfterC J σ (.cons .revert P) Q :=
  AfterC.det rfl fun _ h => by cases h

/-! ## Calls and locals -/
/-- A call with callbacks: the caller's locals are forgotten. -/
theorem AfterC.call {Q : State C Δ → Prop} {ps rs Γf : Ctx} {f : Name} {args : Args C Γ ps} {ret : CallRet Γ rs Ξ}
    {body : Prog C (rs ++ ps) Γf} {P : Prog C Ξ Δ}
    (h : ∀ a, args.evalT σ = .ok a → AfterC J (ret.enterT (σ.withEnv a)).st body fun t =>
      ∀ e, AfterC J (t.withEnv e) P Q) :
    AfterC J σ (.cons (.call f args ret body) P) Q := by
  apply AfterC.cons; intro o he
  rcases he.call_cases with ⟨_, _, rfl⟩ | ⟨a, o', ha, hb, rfl⟩
  · trivial
  have := h a ha _ hb
  cases o' <;> first | exact this _ | exact this
/-- A call for a value, bound to a local of the caller. -/
theorem callVal {R : State C Γ → Prop} {ps Γf : Ctx} {p : PrimTy} {x : Var} {i : Idx Γ (.val p)} {args : Args C Γ ps}
    {ext : Ext ([.val p] ++ ps) Γf} {body : TStep C ([.val p] ++ ps) Γf}
    (h : ∀ a, args.evalT σ = .ok a → After ((σ.withEnv a).push (t := .val p) (PrimTy.dflt p)) body fun t =>
      ∀ e : σ.H <+: t.H, R (t.withEnv (TEnv.set i (TEnv.take [.val p] (TEnv.drop ext t.env)).1 (TEnv.wk e Γ σ.env)))) :
    After σ (TRun.call args (.val p x (some i)) ext body) R := by
  intro o hr; obtain ⟨a, ha, hr⟩ := tbind_ok_inv hr
  obtain ⟨o', hb, he⟩ := tbind_ok_inv hr; cases he; exact h a ha o' hb _
/-- `x = e;`, as `PaymentSplitter.assignLocal`, whose file would bring its whole contract. -/
theorem localVal {R : State C Γ → Prop} {p : PrimTy} {i : Idx Γ (.val p)} {e : Val C Γ p}
    (h : ∀ v, e.evalT σ = .ok v → R (σ.setLocal i v)) : After σ (TRun.assignLocal i e) R := by
  intro o hr; obtain ⟨v, hv, he⟩ := tbind_ok_inv hr; cases he; exact h v hv
/-- `S memory x = p;`, a struct copied from storage. -/
theorem declCopy {S : Name} {p : SPath C Γ (.ref (.struct S))} {h₁ h₂} {Q : State C (.mem (.struct S) :: Γ) → Prop}
    (h : ∀ r sv, p.resolveT σ = .ok r → σ.storage.find r = some sv →
      Q ((σ.copyStToMG sv h₂).st.push (t := .mem (.struct S)) (some (σ.copyStToMG sv h₂).val))) :
    After σ (TRun.declMem (.struct S) (some (.copy p h₁)) h₂) Q := by
  intro o hr; obtain ⟨g, hg, he⟩ := tbind_ok_inv hr; cases he
  obtain ⟨r, h₃, hg⟩ := tbind_ok_inv hg; obtain ⟨sv, h₄, hg⟩ := tbind_ok_inv hg; cases hg
  exact h r sv h₃ (TRes.ofOpt_ok h₄)
/-- `delete l;`, keeping the value it resets. -/
theorem deletes {R : State C Γ → Prop} {T : Ty} {l : Loc C Γ T}
    (h : ∀ r x t, l.resolveT σ = .ok r → σ.storage.find r = some x → σ.storage.save r x.defaultOf = some t →
      R (σ.withStorage t)) : After σ (TRun.delete l) R := by
  intro o hr; obtain ⟨r, h₁, hr⟩ := tbind_ok_inv hr; obtain ⟨t, h₂, he⟩ := tbind_ok_inv hr; cases he
  obtain ⟨x, h₃, h₄⟩ := Storage.delete_save (TRes.ofOpt_ok h₂); exact h r x t h₁ h₃ h₄
/-- An index path's root is its base's. -/
theorem index_root {K : PrimTy} {V : Ty} {l : Loc C Γ (.ref (.mapping K V))} {i : Val C Γ K} {r}
    (h : (Loc.index .map (.loc l) i).resolveT σ = .ok r) : ∃ r', l.resolveT σ = .ok r' ∧ r.root = r'.root := by
  obtain ⟨r', h₁, h⟩ := tbind_ok_inv h; obtain ⟨_, _, h⟩ := tbind_ok_inv h; obtain ⟨_, _, h⟩ := tbind_ok_inv h
  cases h; exact ⟨r', h₁, rfl⟩
theorem index_root' {K : PrimTy} {V : RefTy} {l : Loc C Γ (.ref (.mapping K (.ref V)))} {i : Val C Γ K} {r}
    (h : (SPath.loc (Loc.index .map (.loc l) i)).resolveT σ = .ok r) : ∃ r', l.resolveT σ = .ok r' ∧ r.root = r'.root := by
  unfold SPath.resolveT at h; exact index_root h

/-! ## Structs in memory -/
/-- `p.f = e;` in memory. -/
theorem memField {R : State C Γ → Prop} {S f : Name} {p : PrimTy} {i : Idx Γ (.mem (.struct S))} {hm} {hf : Semantics.lookupBy f (Semantics.structDef S) = some (.prim p)}
    {e : Val C Γ p} (h : ∀ r v hp, (TEnv.get i σ.env : Option (HRef σ.H _)) = some r → e.evalT σ = .ok v →
      σ.heap.writeAddr (T := .prim p) (.field r hf) v = some hp → R (σ.withHeap hp)) :
    After σ (TRun.assignMem (.field (.var i hm) f hf) (.val e)) R := by
  intro o hr; obtain ⟨v, hv, hr⟩ := tbind_ok_inv hr; obtain ⟨a, ha, hr⟩ := tbind_ok_inv hr
  obtain ⟨hp, h₁, he⟩ := tbind_ok_inv hr; cases he
  obtain ⟨r, h₂, he⟩ := tbind_ok_inv ha; cases he
  refine h r v hp ?_ hv (TRes.ofOpt_ok h₁)
  unfold MPath.mvalT at h₂; split at h₂ <;> cases h₂; assumption
/-- `l = p;`, a struct copied from memory. -/
theorem fromMem {R : State C Γ → Prop} {S : Name} {i : Idx Γ (.mem (.struct S))} {hm} {l : Loc C Γ (.ref (.struct S))}
    (h : ∀ m r t, (TEnv.get i σ.env : Option (HRef σ.H _)) = some m → l.resolveT σ = .ok r →
      ∀ x : SVal _, σ.storage.save r (x.overlay (MVal.copyMToSt σ.heap (T := .ref (.struct S)) m)) = some t → R (σ.withStorage t)) :
    After σ (TRun.assignFromMem l (.var i hm)) R := by
  intro o hr; obtain ⟨m, h₁, hr⟩ := tbind_ok_inv hr; obtain ⟨r, h₂, hr⟩ := tbind_ok_inv hr
  obtain ⟨t, h₃, he⟩ := tbind_ok_inv hr; cases he
  have h₃ := TRes.ofOpt_ok h₃; rw [Storage.write_eq_bind] at h₃
  obtain ⟨w, hw, hs⟩ := Option.bind_eq_some_iff.1 h₃
  rw [CloseS.writeVal_ref] at hw; obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.1 hw
  refine h m r t ?_ h₂ x hs
  unfold MPath.mvalT at h₁; split at h₁ <;> cases h₁; assumption

/-- Take the next statement, which runs no foreign code, by its rule. -/
scoped macro "step " rule:term : tactic =>
  `(tactic| (refine AfterC.det rfl ?_; simp only [Stmt.runC, Prog.runC]; apply $rule))
/-- Pass a guard that reverts. -/
scoped macro "guarded" : tactic => `(tactic| (
  refine AfterC.guard (by repeat (step decl; intro _)
                          exact AfterC.reverts) ?_
  intro _))

end Solidity.Examples.Stress.NftMarketplace
