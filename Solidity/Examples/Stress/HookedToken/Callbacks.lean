import Solidity.Examples.SumInvariants.Burnable

/-!
# A storage invariant through runs with callbacks

Composition rules over the callback runs (`ExecS`, `ExecP`) for an invariant `I` of the
storage alone, used by `HookedToken/Sum.lean`. `callee I` is the premise the calculus
offers: an external call may leave any storage, ledger and balance in which `I` holds, and
control may leave only where `I` holds. `Stays I P` says that `P`, entered with `I`, never
lets control leave with `I` broken and ends with `I`.
-/

namespace Solidity.Examples.Stress.HookedToken.Callbacks
open Solidity MappingSum SumInvariants SumInvariants.Accounting SumInvariants.Operations
variable {C : Contract} {Γ Δ Ξ : Ctx} {I : Storage C → Prop}

/-- Any external code that leaves a storage satisfying `I`. -/
abbrev callee (I : Storage C → Prop) : StateInv C := ⟨fun τ => I τ.storage, true⟩
/-- `P` entered with `I` keeps it at every exit. -/
def Stays (I : Storage C → Prop) (P : Prog C Γ Δ) : Prop :=
  ∀ σ : State C Γ, I σ.storage → AfterC (callee I) σ P (I ·.storage)
/-- The same of a statement. -/
def StaysS (I : Storage C → Prop) (s : Stmt C Γ Δ) : Prop :=
  ∀ σ : State C Γ, I σ.storage → ∀ o, ExecS (callee I) σ s o → Commits (I ·.storage) o

theorem commits_map {H H' : HTy} {o : COut C H Γ} {f : Out C H Γ → Out C H' Δ}
    (h : Commits (I ·.storage) o) (hf : ∀ u, (f u).st.storage = u.st.storage) :
    Commits (I ·.storage) (o.map f) := by
  cases o with
  | ok u => show I (f u).st.storage; rw [hf]; exact h
  | halt => trivial
  | violated => exact h

namespace Stays
theorem nil : Stays I (.nil : Prog C Γ Γ) := fun _ h => AfterC.nil h
theorem cons {s : Stmt C Γ Ξ} {P : Prog C Ξ Δ} (hs : StaysS I s) (hP : Stays I P) :
    Stays I (.cons s P) := fun σ h => AfterC.cons fun o ho => by
  have := hs σ h o ho
  cases o with
  | ok u => exact hP _ this
  | halt => trivial
  | violated => exact this
/-- The branch taken keeps it. -/
theorem ite {c : Val C Γ .bool} {a : Prog C Γ Δ} {b : Prog C Γ Ξ} (ha : Stays I a)
    (hb : Stays I b) : StaysS I (.ite c a b) := fun σ h o ho => by
  cases ho with
  | det hf => cases hf
  | iteHalt => trivial
  | iteThen _ hr => exact commits_map (ha σ h _ hr) fun _ => rfl
  | iteElse _ hr => exact commits_map (hb σ h _ hr) fun _ => rfl
/-- An internal call. -/
theorem call {f : Name} {ps rs Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Ξ}
    {body : Prog C (rs ++ ps) Γf} (he : ∀ τ : State C ps, (ret.enterT τ).st.storage = τ.storage)
    (hb : Stays I body) : StaysS I (.call f args ret body) := fun σ h o ho => by
  rcases ho.call_cases with ⟨_, _, rfl⟩ | ⟨a, u, _, hr, rfl⟩
  · trivial
  · exact commits_map (hb _ (by rw [he]; exact h) u hr) fun _ => rfl
/-- **An external call, the callee possibly re-entering**: control leaves with `I`, and `I`
is all that is known of the storage when the success clause starts. -/
theorem external {ρ κ Γ₁ Γ₂ Γ₃ Γ₄ ps Γf : Ctx} {call : ExtCall C Γ} {rets : Binders ρ}
    {ok : Prog C (ρ ++ Γ) Γ₁} {err : Prog C Γ Γ₂} {code : CodeBinder κ}
    {pnc : Prog C (κ ++ Γ) Γ₃} {other : Prog C Γ Γ₄} {sargs : Args C Γ ps}
    {sbody : Prog C (ρ ++ ps) Γf} (hok : Stays I ok) (herr : Stays I err)
    (hpnc : Stays I pnc) (hother : Stays I other) :
    StaysS I (.tryCall call rets ok err code pnc other sargs sbody false) := fun σ h o ho => by
  cases ho with
  | det hf => cases hf
  | tryRevert | tryDecode => trivial
  | tryViolated hj => exact hj h
  | tryOk _ hj _ hr => exact commits_map (hok ((σ.havoc _ _ _).withEnv _) hj _ hr) fun _ => rfl
  | tryError _ hr => exact commits_map (herr _ h _ hr) fun _ => rfl
  | tryPanic _ hr => exact commits_map (hpnc (σ.withEnv _) h _ hr) fun _ => rfl
  | tryOther _ hr => exact commits_map (hother _ h _ hr) fun _ => rfl
end Stays

/-! ## Balances and supply -/
variable {hm : C.rootType "balanceOf" = some MapTy}
  {hp : C.rootType "totalSupply" = some (.prim .uint)} {σ : State C Γ}

attribute [local irreducible] bsum
/-- Whether a modifies set is known and misses both roots. -/
def misses : Option (List Name) → Bool
  | some L => !L.contains "balanceOf" && !L.contains "totalSupply"
  | none => false

/-- Code that calls nobody and writes neither root keeps the equation (`Prog.run_keeps`). -/
theorem Stays.quiet {P : Prog C Γ Δ} (hc : P.callsBack true = false)
    (hw : misses P.storeAt = true) : Stays (conserved hm hp) P := fun σ h o ho => by
  rw [Prog.eq_run (callee _) P hc ho]
  cases hr : Prog.run σ P with
  | error => trivial
  | ok u =>
    have hk := Prog.run_keeps P hr
    cases hL : P.storeAt with
    | none => rw [hL] at hw; cases hw
    | some L =>
      rw [hL] at hk hw
      simp only [misses, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at hw
      have same (p : SRef C (.prim .uint)) (hr : p.root ∉ L) :
          readWord u.st.storage p = readWord σ.storage p := by
        unfold readWord; rw [Storage.Framed.find_eq hk.1 hr]
      show (balances hm).sum u.st.storage = _
      rw [same _ hw.2, ← show (balances hm).sum σ.storage = _ from h]
      unfold MapSlot.sum; congr 2; funext k; exact same ((balances hm).cell _) hw.1
/-- The same of a statement. -/
theorem Stays.quietS {s : Stmt C Γ Δ} (hc : s.callsBack true = false)
    (hw : misses (Prog.storeAt (.cons s .nil)) = true) : StaysS (conserved hm hp) s :=
  fun σ h o ho => by
    have hq := Stays.quiet (hm := hm) (hp := hp) (P := .cons s .nil)
      (by rw [Prog.callsBack_cons, hc]; rfl) hw σ h
    cases o with
    | ok u => exact hq _ (.cons ho .nil)
    | halt => trivial
    | violated => exact hq _ (.violated ho)
/-- No run of `P` ends normally. -/
def Halts (P : Prog C Γ Δ) : Prop := ∀ τ, After τ P.runC fun _ => False
theorem Halts.revert {P : Prog C Γ Δ} : Halts (.cons .revert P) := fun _ => seq fun _ h => nomatch h
theorem Halts.cons {s : Stmt C Γ Ξ} {P : Prog C Ξ Δ} (h : Halts P) : Halts (.cons s P) :=
  fun _ => seq fun _ _ => h _
/-- An `if` whose branch only reverts is passed where its condition is false. -/
theorem guarded {J : StateInv C} {c : Val C Γ .bool} {thn : Prog C Γ Ξ} {P : Prog C Γ Δ}
    {Q : State C Δ → Prop} (hc : thn.callsBack J.pay = false)
    (ht : Halts thn)
    (h : c.evalT σ = .ok (false : Bool) → AfterC J σ P Q) :
    AfterC J σ (.cons (.ite c thn .nil) P) Q := AfterC.cons fun o ho => by
  rw [Stmt.eq_run J _ (by show (thn.callsBack J.pay || false) = false; rw [hc]; rfl) ho,
    show Stmt.run σ (.ite c thn .nil) = _ from congrFun (Stmt.runR_eq _) σ]
  cases hr : Stmt.runC (.ite c thn .nil) σ with
  | error => trivial
  | ok u =>
    obtain ⟨v, hv, hr⟩ := tbind_ok_inv hr
    split at hr <;> obtain ⟨x, hx, rfl⟩ := tmap_ok_inv hr
    · exact (ht _ x hx).elim
    · cases hx; cases v with
      | false => exact h hv
      | true => exact absurd rfl ‹_›
/-- A `bytes` argument copied to a local of the caller. -/
theorem Stays.alias {R : RefTy} {x : Var} {i : Idx Γ (.mem R)} {h₁ h₂ h₃} :
    StaysS I (.declMem R x (some (.alias (.var i h₁))) h₂ h₃ : Stmt C Γ _) := fun σ h o ho => by
  rw [ho.eq_run_of_forksIn rfl]
  cases hr : Stmt.run σ (.declMem R x (some (.alias (.var i h₁))) h₂ h₃) with
  | error => trivial
  | ok u =>
    obtain ⟨g, hg, hr⟩ := tbind_ok_inv hr; cases hr
    obtain ⟨m, _, hg⟩ := tbind_ok_inv hg; cases hg; exact h

/-! ## The writes -/
section Core
attribute [local semireducible] Path.append Path.index
variable {i j k : Idx Γ (.val .uint)} {x : Var} {thn : Prog C (.val .uint :: Γ) Ξ}
  {ha₁ hq₁ ha₂ hq₂ ha₃ hq₃}

/-- `balanceOf[k]` of the caller's local `k`. -/
abbrev bal (hm : C.rootType "balanceOf" = some MapTy) (k : Idx Γ (.val .uint)) :
    Loc C Γ (.prim .uint) := .index .map (.loc (.root "balanceOf" hm)) (.simple (.local k))

/-- `uint256 b = balanceOf[i]; if (b < j) revert …; unchecked { balanceOf[i] = b - j; }`:
the amount is covered and the debit is exact. -/
theorem debited {J : StateInv C} {P : Prog C (.val .uint :: Γ) Δ} {Q : State C Δ → Prop}
    (hc : thn.callsBack J.pay = false) (ht : Halts thn)
    (hP : (Simple.evalT σ (.local j)).val ≤
        readWord σ.storage ((balances hm).cell (Simple.evalT σ (.local i))) →
      ∀ (b v : Word) t,
      v.val = (readWord σ.storage ((balances hm).cell (Simple.evalT σ (.local i))) -
        (Simple.evalT σ (.local j)).val) % Semantics.uintBound →
      σ.storage.save ((balances hm).cell (Simple.evalT σ (.local i))) (.prim v) = some t →
      AfterC J ((σ.push (t := .val .uint) b).withStorage t) P Q) :
    AfterC J σ
      (.cons (.declLocal .uint x (some (.read (bal hm i))))
        (.cons (.ite (.binop .lt ha₁ hq₁ (.simple (.local .here)) (.simple (.local (.there j)))) thn .nil)
          (.cons (.assign (bal hm (.there i)) (.val (.binop .subW ha₂ hq₂ (.simple (.local .here))
            (.simple (.local (.there j)))))) P))) Q := by
  apply AfterC.det rfl; apply Burnable.declValue; intro b hb
  have hb := Burnable.read_value (p := (balances hm).cell (Simple.evalT σ (.local i)))
    (by exact rfl) hb
  apply guarded hc ht; intro hg
  have hg : decide (b.val < (Simple.evalT σ (.local j)).val) = false := Except.ok.inj hg
  have hg := of_decide_eq_false hg
  apply AfterC.det rfl
  refine Burnable.assignSubW (p := (balances hm).cell (Simple.evalT σ (.local i))) rfl ?_
  intro v t hv hs
  exact hP (by omega) b v t (by rw [← hb]; exact hv) hs

/-- The debit, then `unchecked { balanceOf[k] += j; }`: a transfer keeps the equation, also
where `i` and `k` are the same account. -/
theorem moved {P : Prog C (.val .uint :: Γ) Δ} (hc : thn.callsBack true = false)
    (ht : Halts thn) (hP : Stays (conserved hm hp) P) :
    Stays (conserved hm hp)
      (.cons (.declLocal .uint x (some (.read (bal hm i))))
        (.cons (.ite (.binop .lt ha₁ hq₁ (.simple (.local .here)) (.simple (.local (.there j)))) thn .nil)
          (.cons (.assign (bal hm (.there i)) (.val (.binop .subW ha₂ hq₂ (.simple (.local .here))
            (.simple (.local (.there j))))))
            (.cons (.assign (bal hm (.there k)) (.val (.binop .addW ha₃ hq₃ (.read (bal hm (.there k)))
              (.simple (.local (.there j)))))) P)))) := fun σ h => by
  refine debited hc ht fun hle b v t hv hs => ?_
  have hv : v.val = readWord σ.storage ((balances hm).cell (Simple.evalT σ (.local i))) +
      -(Simple.evalT σ (.local j)).val := by
    have := bounds σ.storage ((balances hm).cell (Simple.evalT σ (.local i)))
    have := PrimTy.uint_nonneg (Simple.evalT σ (.local j))
    rw [hv, Int.emod_eq_of_lt (by omega) (by omega)]; omega
  apply AfterC.det rfl
  refine wrapping (p := (balances hm).cell (Simple.evalT σ (.local k))) rfl (Or.inl rfl) ?_
  intro w u hw hu
  exact hP _ (credit (balanceFirst h hv hs) (Or.inr rfl) hw hu)

/-- The debit, then `unchecked { totalSupply -= j; }`: a burn keeps the equation. -/
theorem burnt {P : Prog C (.val .uint :: Γ) Δ} (hc : thn.callsBack true = false)
    (ht : Halts thn) (hP : Stays (conserved hm hp) P) :
    Stays (conserved hm hp)
      (.cons (.declLocal .uint x (some (.read (bal hm i))))
        (.cons (.ite (.binop .lt ha₁ hq₁ (.simple (.local .here)) (.simple (.local (.there j)))) thn .nil)
          (.cons (.assign (bal hm (.there i)) (.val (.binop .subW ha₂ hq₂ (.simple (.local .here))
            (.simple (.local (.there j))))))
            (.cons (.assign (.root "totalSupply" hp) (.val (.binop .subW ha₃ hq₃
              (.read (.root "totalSupply" hp)) (.simple (.local (.there j)))))) P)))) := fun σ h => by
  refine debited hc ht fun hle b v t hv hs => ?_
  apply AfterC.det rfl
  refine wrapping (p := supply hp) rfl (Or.inr rfl) ?_
  intro w u hw hu
  exact hP _ ((Burnable.Burned.of_writes (m := balances hm) (p := supply hp)
    (by exact (by decide : "balanceOf" ≠ "totalSupply")) hle hv hs
    (checked hw) hu).keeps h)

/-- `totalSupply += j; unchecked { balanceOf[k] += j; }`: a mint keeps the equation. -/
theorem minted {P : Prog C Γ Δ} (hP : Stays (conserved hm hp) P) :
    Stays (conserved hm hp)
      (.cons (.opAssign .add ha₁ hq₁ (.root "totalSupply" hp) (.simple (.local j)))
        (.cons (.assign (bal hm k) (.val (.binop .addW ha₂ hq₂ (.read (bal hm k))
          (.simple (.local j))))) P)) := fun σ h => by
  apply AfterC.det rfl; apply rootOp; intro v t hv hs
  apply AfterC.det rfl
  refine wrapping (p := (balances hm).cell (Simple.evalT σ (.local k))) rfl (Or.inl rfl) ?_
  intro w u hw hu
  exact hP _ (credit (mintSupply h hv hs) (Or.inr rfl) hw hu)
end Core
end Solidity.Examples.Stress.HookedToken.Callbacks
