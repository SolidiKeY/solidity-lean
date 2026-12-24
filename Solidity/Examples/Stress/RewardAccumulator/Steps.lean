import Solidity.Examples.Stress.RewardAccumulator.Property
import Solidity.Calculus.Sum.Rules
import Solidity.Calculus.Sum.Syntax
import Solidity.Examples.SumInvariants.Accounting

/-! # Walking a run, statement by statement

Continuation rules beside `Calculus/Sum/Rules.lean`: those keep only an
invariant, these also keep the values a statement read and wrote. -/
namespace Solidity.Examples.Stress.RewardAccumulator
open MappingSum
open Solidity.Examples.SumInvariants.Accounting (checked)
attribute [local semireducible] Path.append Path.index
attribute [local irreducible] bsum
variable {Γ : Ctx} {σ : State RA Γ}

section
variable {C : Contract} {Γ Δ Ξ : Ctx} {σ : State C Γ}
/-! ## Value-tracking continuation rules (beside `Calculus/Sum/Rules.lean`, which forgets values) -/
theorem declV {p : PrimTy} {e : Val C Γ p} {Q : State C (.val p :: Γ) → Prop}
    (h : ∀ v : p.Denote, e.evalT σ = .ok v → Q (σ.push (t := .val p) v)) :
    After σ (TRun.declLocal p (some e)) Q := by
  intro o hr; obtain ⟨v, hv, he⟩ := tbind_ok_inv hr; cases he; exact h v hv
/-- A storage pointer, with the place it names. -/
theorem declRef {R : RefTy} {p : SPath C Γ (.ref R)} {Q : State C (.alias R :: Γ) → Prop}
    (h : ∀ r, p.resolveT σ = .ok r → Q (σ.push (t := .alias R) (some r))) :
    After σ (TRun.declStorage R (some (.path p))) Q := by
  intro o hr; obtain ⟨⟨st, r⟩, hv, he⟩ := tbind_ok_inv hr
  obtain ⟨r', hr', hx⟩ := tbind_ok_inv hv; cases hx; cases he; exact h r hr'
/-- An assignment to a word local. -/
theorem localV {p : PrimTy} {i : Idx Γ (.val p)} {e : Val C Γ p} {R : State C Γ → Prop}
    (h : ∀ v : p.Denote, e.evalT σ = .ok v → R (σ.setLocal i v)) : After σ (TRun.assignLocal i e) R := by
  intro o hr; obtain ⟨v, hv, he⟩ := tbind_ok_inv hr; cases he; exact h v hv
/-- A branch, with the value of its condition. -/
theorem iteV {c : Val C Γ .bool} {a : Ext Γ Δ} {b : Ext Γ Ξ} {P : TStep C Γ Δ} {P' : TStep C Γ Ξ}
    {R : State C Γ → Prop} (yes : c.evalT σ = .ok true → After σ P (fun t => R (t.drop a)))
    (no : c.evalT σ = .ok false → After σ P' (fun t => R (t.drop b))) :
    After σ (TRun.ite c a P b P') R := by
  intro o hr; obtain ⟨v, hv, h⟩ := tbind_ok_inv hr
  cases v
  · obtain ⟨x, hx, rfl⟩ := tmap_ok_inv h; exact no hv x hx
  · obtain ⟨x, hx, rfl⟩ := tmap_ok_inv h; exact yes hv x hx
/-- A run that halts has no state to speak of. -/
theorem halts {R : State C Δ → Prop} {e : THalt} : After σ (fun _ => .error e) R := fun _ h => nomatch h
/-- An assignment to the state cell `p`. -/
theorem assignV {P : PrimTy} {l : Loc C Γ (.prim P)} {e : Val C Γ P} {p : SRef C (.prim P)}
    {R : State C Γ → Prop} (hl : l.resolveT σ = .ok p)
    (h : ∀ v t, e.evalT σ = .ok v → σ.storage.save p (.prim v) = some t → R (σ.withStorage t)) :
    After σ (TRun.assign l (.val e)) R := by
  intro o hr; obtain ⟨x, hx, hr⟩ := tbind_ok_inv hr
  obtain ⟨r, hr', hr⟩ := tbind_ok_inv hr; rw [hl] at hr'; cases hr'
  obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he
  obtain ⟨v, hv, he⟩ := tbind_ok_inv hx; cases he; exact h v t hv (TRes.ofOpt_ok ht)
/-- An invariant of the body is an invariant of the loop. -/
theorem loopV {c : Val C Γ .bool} {a : Ext Γ Δ} {P : TStep C Γ Δ} {R : State C Γ → Prop} (h0 : R σ)
    (h : ∀ τ, R τ → After τ P fun t => R (t.drop a)) : After σ (TRun.loop c a P) R := by
  intro o hr; unfold TRun.loop at hr
  refine TLoop.run_induct (P := fun x : Out C σ.H Γ => R x.st) (Q := fun r => ∀ o, r = .ok o → R o.st) h0
    (fun τ hτ => ?_) (fun _ h => nomatch h) o hr
  unfold TLoop.step; dsimp only
  cases c.evalT τ.st with
  | error => dsimp only; intro _ h; cases h
  | ok v =>
    cases v with
    | false => dsimp only; intro _ h; cases h; exact hτ
    | true =>
      dsimp only
      cases e : P τ.st with
      | error => dsimp only [Except.map]; intro _ h; cases h
      | ok x => dsimp only [Except.map]; exact h _ hτ x e
/-- A call keeps the arguments' values and the caller's locals. -/
theorem callV {ps rs Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Δ}
    {ext : Ext (rs ++ ps) Γf} {body : TStep C (rs ++ ps) Γf} {Q : State C Δ → Prop}
    (h : ∀ a, args.evalT σ = .ok a → After (ret.enterT (σ.withEnv a)).st body fun u =>
      ∀ e : σ.H <+: u.H, Q (u.withEnv (ret.leaveT (TEnv.wk e Γ σ.env) (TEnv.take rs (TEnv.drop ext u.env))))) :
    After σ (TRun.call args ret ext body) Q := by
  intro o hr; obtain ⟨a, ha, hr⟩ := tbind_ok_inv hr
  obtain ⟨x, hx, he⟩ := tbind_ok_inv hr; cases he; exact h a ha x hx _
/-! ## Reading expressions back -/
theorem readV {l : Loc C Γ (.prim .uint)} {p : SRef C (.prim .uint)} {v : Word}
    (h : (Val.read l).evalT σ = .ok v) (hl : l.resolveT σ = .ok p) : v.val = readWord σ.storage p := by
  obtain ⟨r, hr, h⟩ := tbind_ok_inv h; rw [hl] at hr; cases hr
  obtain ⟨w, hw, h⟩ := tbind_ok_inv h; cases h
  unfold readWord; rw [TRes.ofOpt_ok hw]; cases w; rfl
/-- The operands of an arithmetic result. -/
theorem numV {op : BinOp} {ha : op.accepts .uint = true} {hq : op.ret .uint = .uint} {a b : Val C Γ .uint}
    {v : Word} (hop : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨ op = .addW ∨ op = .subW)
    (h : (Val.binop op ha hq a b).evalT σ = .ok v) :
    ∃ x y, a.evalT σ = .ok x ∧ b.evalT σ = .ok y ∧ compoundT op .uint x.val y.val = some v := by
  obtain ⟨x, hx, h⟩ := tbind_ok_inv h
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · obtain ⟨y, hy, h⟩ := tbind_ok_inv h
    exact ⟨x, y, hx, hy, TRes.ofOpt_ok h⟩
/-- A division that returned had a divisor. -/
theorem divV {x y v : Word} (h : compoundT .div .uint x.val y.val = some v) : y.val ≠ 0 ∧ v.val = x.val / y.val := by
  unfold compoundT BinOp.arithInt at h; dsimp only at h
  split at h
  · cases h
  · exact ⟨‹_›, by rw [← Int.tdiv_eq_ediv_of_nonneg (PrimTy.uint_nonneg x)]
                   exact Solidity.Examples.SumInvariants.Accounting.checked h⟩
end
theorem weaken {Δ : Ctx} {P : TStep RA Γ Δ} {Q R : State RA Δ → Prop} (h : After σ P Q) (w : ∀ t, Q t → R t) :
    After σ P R := fun o ho => w _ (h o ho)
/-- A compound assignment to a state variable. -/
theorem opRoot {op : BinOp} {r h} {e : Val RA Γ .uint} {R : State RA Γ → Prop}
    (k : ∀ (x v : Word) t, e.evalT σ = .ok x → compoundT op .uint (readWord σ.storage (.ofRoot r h)) x.val = some v →
      σ.storage.save (.ofRoot r h) (.prim v) = some t → R (σ.withStorage t)) :
    After σ (TRun.opAssign op (.root r h) e) R := by
  intro o hr; obtain ⟨x, hx, hr⟩ := tbind_ok_inv hr
  exact Solidity.Examples.SumInvariants.Operations.store (fun v t h1 h2 => k x v t hx h1 h2) o hr
/-- A compound assignment to a struct member. -/
theorem opField {op : BinOp} {n} {b : SPath RA Γ (.ref (.struct n))} {f h p} {e : Val RA Γ .uint}
    {R : State RA Γ → Prop} (hl : (Loc.field (T := .prim .uint) b f h).resolveT σ = .ok p)
    (k : ∀ (x v : Word) t, e.evalT σ = .ok x → compoundT op .uint (readWord σ.storage p) x.val = some v →
      σ.storage.save p (.prim v) = some t → R (σ.withStorage t)) :
    After σ (TRun.opAssign op (.field b f h) e) R := by
  intro o hr; obtain ⟨x, hx, hr⟩ := tbind_ok_inv hr
  obtain ⟨q, hq, hr⟩ := tbind_ok_inv hr; rw [hl] at hq; cases hq
  exact Solidity.Examples.SumInvariants.Operations.store (fun v t h1 h2 => k x v t hx h1 h2) o hr
def poolRef (p : Word) : SRef RA (.ref (.struct poolName)) := ⟨"pools", rfl, .at p .nil⟩
/-- The place `pools[i]` names. -/
theorem poolV {h i r} (hr : (SPath.loc (Loc.index (.arr .dyn) (.loc (.root "pools" h)) (.simple i))).resolveT σ
    = .ok r) : r = poolRef (i.evalT σ) := by
  obtain ⟨_, h1, hr⟩ := tbind_ok_inv hr; cases h1
  obtain ⟨_, h1, hr⟩ := tbind_ok_inv hr; cases h1
  obtain ⟨_, _, hr⟩ := tbind_ok_inv hr; cases hr; rfl
/-- The guard `pid >= pools.length`, passed. -/
theorem lenV {h hp ha} {hq : BinOp.ret .ge .uint = .bool} {x : Simple RA Γ .uint} (hc : (Val.binop (C := RA) .ge ha hq (.simple x) (.len (E := .ref (.struct poolName)) (.loc (.root "pools" h)) hp)).evalT σ
    = .ok (false : Bool)) : (x.evalT σ).val < count σ.storage := by
  obtain ⟨_, h1, hc⟩ := tbind_ok_inv hc; cases h1
  obtain ⟨y, h1, hc⟩ := tbind_ok_inv hc
  obtain ⟨_, h2, h1⟩ := tbind_ok_inv h1; cases h2
  obtain ⟨m, h2, h1⟩ := tbind_ok_inv h1; cases h1
  have h2 := TRes.ofOpt_ok h2; have hc := TRes.ofOpt_ok hc
  unfold count; change ((σ.storage.len poolsRef).map _).getD 0 > _
  rw [show σ.storage.len poolsRef = some m from h2]
  have : decide (m.val ≤ (x.evalT σ).val) = false := Option.some.inj hc
  simp only [decide_eq_false_iff_not, Int.not_le] at this; exact this
theorem count_frame {T : Ty} {s t : St} {r : SRef RA T} {v} (h : s.save r v = some t)
    (hd : Theory.diverges r.labels (poolsRef.labels ++ [Theory.lengthSeg]) = true) : count t = count s := by
  unfold count; rw [Storage.len_save_frame hd h]
/-- Two cells of `pools` that differ in index or member. -/
theorem pool_apart {p q : Word} {f g : Name} {hf hg} (h : p ≠ q ∨ f ≠ g) :
    Theory.diverges (poolCell p f hf).labels (poolCell q g hg).labels = true := by
  unfold SRef.labels; change Theory.diverges [.root "pools", .idx p, .field f] [.root "pools", .idx q, .field g] = true
  by_cases e : p = q <;> simp_all [Theory.diverges]
/-- Two cells of `positions` that differ in a key or the member. -/
theorem position_apart {p q a b : Word} {f g : Name} {hf hg} (h : p ≠ q ∨ a ≠ b ∨ f ≠ g) :
    Theory.diverges (positionCell p a f hf).labels (positionCell q b g hg).labels = true := by
  unfold SRef.labels
  change Theory.diverges [.root "positions", .key ⟨.uint, p⟩, .key ⟨.uint, a⟩, .field f]
    [.root "positions", .key ⟨.uint, q⟩, .key ⟨.uint, b⟩, .field g] = true
  by_cases e : p = q <;> by_cases e' : a = b <;> simp_all [Theory.diverges]
/-- Two cells of different state variables. -/
theorem root_apart {T : Ty} {r : SRef RA T} {q : SRef RA (.prim .uint)} (h : r.root ≠ q.root) :
    Theory.diverges r.labels q.labels = true := by
  rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
  simp only [Semantics.Selector.root.injEq]; exact h
theorem count_root {T : Ty} {s t : St} {r : SRef RA T} {v} (h : s.save r v = some t)
    (hr : r.root ≠ "pools") : count t = count s := by
  apply count_frame h; rw [SRef.labels_eq, SRef.labels_eq, List.cons_append, Theory.diverges, if_neg]
  simp only [Semantics.Selector.root.injEq]; exact hr
theorem count_pool {s t : St} {p f hf v} (h : s.save (poolCell p f hf) v = some t) : count t = count s := by
  apply count_frame h; unfold SRef.labels
  change Theory.diverges [.root "pools", .idx p, .field f] [.root "pools", Theory.lengthSeg] = true
  simp [Theory.diverges, Theory.lengthSeg]
/-- Writes to `lastRewardTime`, `_entered` and the like move nothing the property reads. -/
theorem Inv.congr {n s t} (h : Inv n s) (h1 : acc t = acc s) (h2 : staked t = staked s) (h3 : amount t = amount s)
    (h4 : debt t = debt s) (h5 : emitted t = emitted s) (h6 : paid t = paid s) (h7 : count t = count s) : Inv n t := by
  have e : owed t = owed s := by funext p a; unfold owed; rw [h1, h3, h4]
  exact ⟨by rw [h3, h2]; exact h.amounts, by rw [h2, h7]; exact h.fresh, by rw [e]; exact h.solvent,
    by rw [e, h5, h6]; exact h.total⟩
/-- A part of a program: a number drops that many statements, `body` enters the call that then comes first. -/
scoped syntax "part%[" term "]" (num <|> &"body")* : term
open Lean Meta Elab Term in
elab_rules : term
  | `(part%[$t] $steps*) => do
    let mut e ← whnf (← elabTerm t none)
    let cons (e : Expr) : MetaM Expr := do
      unless e.isAppOf ``Prog.cons do throwError "not a statement list: {e}"
      return e
    for s in steps do
      match s.raw.isNatLit? with
      | some k => for _ in [0:k] do e ← whnf (← cons e).appArg!
      | none => e ← whnf (← whnf (← cons e).appFn!.appArg!).appArg!
    return e
end Solidity.Examples.Stress.RewardAccumulator
