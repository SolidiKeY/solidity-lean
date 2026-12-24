import Solidity.Calculus.ExactRun
import Solidity.Examples.Benchmark.Defi.ERC4626.Shares

/-!
# Step rules for callback runs that keep the caller's locals

Additions to `MappingSum.AfterC` (`Benchmark/Defi/ERC4626/Shares.lean`) that name no contract: an
internal call whose caller keeps its locals, a `try` with any success clause, the fact that
`if (c) revert E();` leaves, and the way from a run to a `spec!` obligation (`box`, `snapshot`).
-/

namespace Solidity.Examples.Stress.AmmRouter.Rules
open MappingSum CallPatterns
variable {C : Contract} {Γ Δ Ξ : Ctx} {J : StateInv C} {σ : State C Γ} {Q : State C Δ → Prop}
/-- Weaken what a run is known to leave. -/
theorem mono {P : Prog C Γ Δ} {R : State C Δ → Prop} (h : AfterC J σ P Q) (i : ∀ t, Q t → R t) :
    AfterC J σ P R := by
  intro o he; have := h o he
  cases o <;> first | exact i _ this | exact this | trivial
/-- A statement that calls nobody back, an `if` or a call included, by its `After` rule. -/
theorem step {s : Stmt C Γ Ξ} {P : Prog C Ξ Δ} (hf : s.callsBack J.pay = false)
    (h : After σ s.runC (fun t => AfterC J t P Q)) : AfterC J σ (.cons s P) Q := by
  apply AfterC.cons; intro o he; rw [he.eq_run hf]
  cases hr : s.run σ <;> first | trivial | exact h _ (by rw [← hr, ← Stmt.runR_eq])
/-- A declaration with its value. -/
theorem declVal {p : PrimTy} {x : Var} {e : Val C Γ p} {P : Prog C (.val p :: Γ) Δ}
    (h : ∀ v, e.evalT σ = .ok v → AfterC J (σ.push (t := .val p) v) P Q) :
    AfterC J σ (.cons (.declLocal p x (some e)) P) Q := by
  refine step rfl fun o hr => ?_; obtain ⟨v, hv, he⟩ := tbind_ok_inv hr; cases he; exact h v hv
/-- `if (c) revert E();`: past it `c` was false. -/
theorem guard {c : Val C Γ .bool} {thn : Prog C Γ Ξ} {P : Prog C Γ Δ}
    (hf : (Stmt.ite c thn .nil).callsBack J.pay = false) (no : ∀ o, thn.runC σ ≠ .ok o)
    (h : c.evalT σ = .ok false → AfterC J σ P Q) : AfterC J σ (.cons (.ite c thn .nil) P) Q := by
  refine step hf fun o hr => ?_; obtain ⟨v, hv, h'⟩ := tbind_ok_inv hr
  cases v
  · cases h'; exact h hv
  · obtain ⟨x, hx, _⟩ := tmap_ok_inv h'; exact (no x hx).elim
/-- An internal call; the caller keeps its locals (`AfterC.inline` forgets them). -/
theorem call {ps rs Γf : Ctx} {f : Name} {args : Args C Γ ps} {ret : CallRet Γ rs Ξ}
    {body : Prog C (rs ++ ps) Γf} {P : Prog C Ξ Δ}
    (h : ∀ a, args.evalT σ = .ok a → AfterC J (ret.enterT (σ.withEnv a)).st body fun u =>
      ∀ e : TEnv C u.H Γ, (∀ p (i : Idx Γ (.val p)), TEnv.get i e = TEnv.get i σ.env) →
        (∀ i : Idx Γ .old, (TEnv.get i e : Storage C) = TEnv.get i σ.env) →
        AfterC J (u.withEnv (ret.leaveT e (TEnv.take rs (TEnv.drop body.ext u.env)))) P Q) :
    AfterC J σ (.cons (.call f args ret body) P) Q := by
  apply AfterC.cons; intro o he
  rcases he.call_cases with ⟨_, _, rfl⟩ | ⟨a, o', ha, hb, rfl⟩
  · trivial
  have := h a ha _ hb
  cases o' <;> first
    | exact this _ (fun p i => TEnv.get_wk _ i _) fun i => TEnv.get_wk _ i _ | exact this | trivial
/-- `call`, with only `R` known of the callee's final state. -/
theorem callR {ps rs Γf : Ctx} {f : Name} {args : Args C Γ ps} {ret : CallRet Γ rs Ξ}
    {body : Prog C (rs ++ ps) Γf} {P : Prog C Ξ Δ} (R : State C Γf → Prop)
    (h : ∀ a, args.evalT σ = .ok a → AfterC J (ret.enterT (σ.withEnv a)).st body R)
    (rest : ∀ u, R u → ∀ (e : TEnv C u.H Γ) (r : TEnv C u.H rs),
      (∀ p (i : Idx Γ (.val p)), TEnv.get i e = TEnv.get i σ.env) →
        (∀ i : Idx Γ .old, (TEnv.get i e : Storage C) = TEnv.get i σ.env) →
        AfterC J (u.withEnv (ret.leaveT e r)) P Q) :
    AfterC J σ (.cons (.call f args ret body) P) Q :=
  call fun a ha => mono (h a ha) fun u hu e he ho => rest u hu e _ he ho
/-- `try … returns (…) { ok } catch { revert(); }` for any clause `ok` (`AfterC.tokenCall` has
`require(ok);` only): `J` is owed at the exit and is all that is known at the return. -/
theorem tryStop {ρ Γ₁ : Ctx} {call : ExtCall C Γ} {rets : Binders ρ} {ok : Prog C (ρ ++ Γ) Γ₁}
    {P : Prog C Γ Δ} (exit : J.at σ)
    (h : ∀ st nt sb r, J.at (σ.havoc st nt sb) →
      AfterC J ((σ.havoc st nt sb).withEnv (TEnv.append ρ r σ.env)) ok fun t =>
        AfterC J (t.drop ((Ext.append Γ ρ).trans ok.ext)) P Q) :
    AfterC J σ (.cons (.tryCall call rets ok SafeCall.revertProg .none SafeCall.revertProg
      SafeCall.revertProg .nil .nil false) P) Q := by
  refine AfterC.cons fun o he => ?_
  generalize hs : Stmt.tryCall call rets ok SafeCall.revertProg .none SafeCall.revertProg
      SafeCall.revertProg .nil .nil false = s at he
  cases he <;> (try cases hs) <;> (try (rename_i hf; simp [Stmt.forksIn] at hf; done))
  case tryRevert => trivial
  case tryDecode => trivial
  case tryViolated hJ => exact hJ exit
  case tryOk =>
    rename_i st nt sb _ _ _ resumed r o _ hp _
    have := h st nt sb r resumed _ hp
    cases o <;> first | exact this | trivial
  case tryError hp _ | tryPanic hp _ | tryOther hp _ => rw [SafeCall.execP_revert hp]; trivial
/-- A declaration, its value forgotten. -/
theorem decl {p : PrimTy} {x : Var} {e : Option (Val C Γ p)} {P : Prog C (.val p :: Γ) Δ}
    (h : ∀ v : p.Denote, AfterC J (σ.push (t := .val p) v) P Q) :
    AfterC J σ (.cons (.declLocal p x e) P) Q := step rfl (MappingSum.decl h)
/-- A local written, its value forgotten. -/
theorem localWrite {p : PrimTy} {i : Idx Γ (.val p)} {e : Val C Γ p} {P : Prog C Γ Δ}
    (h : ∀ v : p.Denote, AfterC J (σ.setLocal i v) P Q) :
    AfterC J σ (.cons (.assignLocal i e) P) Q := step rfl (MappingSum.localWrite h)
/-- Nothing commits past `revert();`. -/
theorem revert {P : Prog C Γ Δ} : AfterC J σ (.cons .revert P) Q := step rfl (fun _ h => nomatch h)
/-- A local written, with its value. -/
theorem localVal {p : PrimTy} {i : Idx Γ (.val p)} {e : Val C Γ p} {P : Prog C Γ Δ}
    (h : ∀ v, e.evalT σ = .ok v → AfterC J (σ.setLocal i v) P Q) :
    AfterC J σ (.cons (.assignLocal i e) P) Q := by
  refine step rfl fun o hr => ?_; obtain ⟨v, hv, he⟩ := tbind_ok_inv hr; cases he; exact h v hv
/-- Both branches of an `if`. -/
theorem branch {c : Val C Γ .bool} {thn : Prog C Γ Ξ} {Λ : Ctx}
    {els : Prog C Γ Λ} {P : Prog C Γ Δ}
    (yes : AfterC J σ thn fun t => AfterC J (t.drop thn.ext) P Q)
    (no : AfterC J σ els fun t => AfterC J (t.drop els.ext) P Q) :
    AfterC J σ (.cons (.ite c thn els) P) Q := by
  refine AfterC.cons fun o he => ?_
  cases he with
  | det hf => cases hf
  | iteHalt => trivial
  | iteThen _ hp => rename_i o _; have := yes _ hp; cases o <;> first | trivial | exact this
  | iteElse _ hp => rename_i o _; have := no _ hp; cases o <;> first | trivial | exact this
/-- The value of a `uint256` local. -/
abbrev uintAt (t : State C Γ) (i : Idx Γ (.val .uint)) : Int :=
  Subtype.val (show PrimTy.uint.Denote from TEnv.get i t.env)
/-- `a < b` was false. -/
theorem least {a b : Idx Γ (.val .uint)} {h₁ : BinOp.lt.accepts .uint = true}
    {h₂ : BinOp.lt.ret .uint = .bool}
    (h : (Val.binop .lt h₁ h₂ (.simple (.local a)) (.simple (.local b))).evalT σ = .ok false) :
    uintAt σ b ≤ uintAt σ a := Int.not_lt.1 (of_decide_eq_false (Except.ok.inj h))
/-- `block.timestamp > a` was false. -/
theorem inTime {a : Idx Γ (.val .uint)} {h₁ : BinOp.gt.accepts .uint = true}
    {h₂ : BinOp.gt.ret .uint = .bool} {h₃ : PrimTy.uint = .uint}
    (h : (Val.binop .gt h₁ h₂ (.simple (.env .timestamp h₃)) (.simple (.local a))).evalT σ
      = .ok false) : σ.tx.timestamp.1 ≤ uintAt σ a := Int.not_lt.1 (of_decide_eq_false (Except.ok.inj h))
/-- `a == 0` was false. -/
theorem positive {a : Idx Γ (.val .uint)} {h₁ : BinOp.eqB.accepts .uint = true}
    {h₂ : BinOp.eqB.ret .uint = .bool} {h₃ : PrimTy.uint.inRange 0 = true}
    (h : (Val.binop .eqB h₁ h₂ (.simple (.local a)) (.simple (.lit 0 h₃))).evalT σ = .ok false) :
    0 < uintAt σ a := by
  have ne : uintAt σ a ≠ 0 := of_decide_eq_false (Except.ok.inj h)
  have := (show PrimTy.uint.Denote from TEnv.get a σ.env).2
  simp only [PrimTy.inRange, decide_eq_true_eq] at this; exact Int.lt_iff_le_and_ne.2 ⟨this.1, Ne.symm ne⟩
/-- `unchecked { ++x; }`. -/
theorem bumped {a : Val C Γ .uint} {h₁ : BinOp.addW.accepts .uint = true}
    {h₂ : BinOp.addW.ret .uint = .uint} {h₃ : PrimTy.uint.inRange 1 = true}
    {w w' : PrimTy.uint.Denote} (ha : a.evalT σ = .ok w')
    (h : (Val.binop .addW h₁ h₂ a (.simple (.lit 1 h₃))).evalT σ = .ok w) :
    w.1 = (w'.1 + 1) % Semantics.uintBound := by
  obtain ⟨x, hx, h⟩ := tbind_ok_inv h
  cases hx.symm.trans ha
  exact Examples.SumInvariants.Accounting.checked (TRes.ofOpt_ok h)
/-- A box over a program without `assert` is a fact about its committed runs without callbacks. -/
theorem box {C : Contract} {Γ Δ : Ctx} {σ : State C Γ} {P : Prog C Γ Δ} {φ : Fml C Δ}
    (ha : Prog.asserts P = false) (h : ∀ o, Prog.run σ P = .ok o → holds o.st φ) :
    holds σ (.modal .box P .nil φ) := by
  rw [holds_modal_iff]; unfold Prog.runSt
  have hn := Prog.run_noPanic P ha σ
  cases hr : Prog.run σ P with
  | error e => exact ⟨trivial, fun hp => hn (hr.trans (by cases hp; rfl))⟩
  | ok o => exact ⟨h o hr, nofun⟩
/-- `{ old := storage } φ`, the snapshot a `spec!` obligation opens with. -/
theorem snapshot {C : Contract} {Γ : Ctx} {τ : State C Γ} {x : Var} {φ : Fml C (.old :: Γ)}
    (h : holds (τ.push (t := .old) τ.storage) φ) :
    holds τ (.upd .box (Upd.nil.decl x (.store (.app0 .storage))) φ) := fun _ hl =>
  (Upd.lands_decl (Upd.lands_nil τ) x (r := .store (.app0 .storage)) (v := τ.storage) rfl).eq hl ▸ h
end Solidity.Examples.Stress.AmmRouter.Rules
