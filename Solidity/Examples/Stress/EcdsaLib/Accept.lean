import Solidity.Examples.Stress.EcdsaLib
import Solidity.Calculus.TheoryRead

/-!
# EcdsaLib: the specifications of `recoverCompact`, `messageHash`, `accept` and `acceptCompact`

Each is valid in every state, proved from the run as `recover_spec` is. `Returns.accepts`
composes what the library call guarantees with `_accept_spec`, the derivation of the last call:
`accept` and `acceptCompact` return only when not paused, for a low `s`, and then mark a digest
that was unused, changing nothing but that mark and the counter.
-/
namespace Solidity.Examples.Stress.EcdsaLib
open Taclets.LoopRun Taclets.Remaining.ComposedCallReceiver Solidity.Decide
open scoped Scoped
noncomputable section
/-- secp256k1n / 2, the contract's `HALF_ORDER`. -/
local notation "HALF" => (57896044618658097711785492504343953926418782139537452191302581570759080747168 : Int)
local instance : InContract := ⟨EcdsaLib⟩
local notation "TOP" => (57896044618658097711785492504343953926634992332820282019728792003956564819968 : Int)

/-- The state a specification's box starts from: the storage is kept as `old`. -/
theorem old_eq {Γ : Ctx} {σ : State EcdsaLib Γ} {τ g x} (h : Upd.Lands σ (.decl .nil x (.store (.app0 .storage))) g τ) :
    τ = σ.push (t := .old) σ.storage :=
  Upd.Lands.eq h (Upd.lands_decl (Upd.lands_nil _) _ rfl)
theorem compactReturns (d r vs : W) : Returns (ps := Words 3) compactBody (fun _ => (vs, r, d, ()))
    fun y => vs.1 % TOP ≤ HALF ∧ y.1 ≠ 0 := fun _ σ _ h =>
  callCompact_ok (σ := σ.withEnv (Δ := []) ()) ((callCompact_eq _ d r vs).trans (congrArg _ h))
theorem mod_le {vs m b : W} (hm : m.1 = vs.1 % TOP) (h : m.1 ≤ b.1) :
    ((BinOp.evalT .mod (p := .uint) rfl vs (U 57896044618658097711785492504343953926634992332820282019728792003956564819968)).bind fun x =>
      BinOp.evalT .le (p := .uint) rfl x b) = some true := by
  have : BinOp.evalT .mod (p := .uint) rfl vs (U 57896044618658097711785492504343953926634992332820282019728792003956564819968) = some m :=
    ofInt_eq (z := Int.tmod vs.1 TOP) (by rw [Int.tmod_eq_emod_of_nonneg (word_bounds vs).1, hm])
  rw [this]
  exact congrArg some (decide_eq_true h)
theorem recoverCompact_spec : Fml.Valid (spec!{ recoverCompact } : Fml EcdsaLib []) := by
  intro σ d r vs _ old hold
  obtain rfl : old = (σ.withEnv (Δ := .old :: Words 3) (σ.storage, vs, r, d, ())) := old_eq hold
  refine (compactReturns d r vs).holds (σ := σ.withEnv (Δ := .old :: Words 3) (σ.storage, vs, r, d, ()))
    (ps := Words 3) (a := (vs, r, d, ())) (by kernel_eq) (by decide +kernel) (by rfl) (by rfl)
    fun y H e hp nt sb tx hy => ?_
  refine ⟨⟨?_, fun h => hy.2 (congrArg Subtype.val (Option.some.inj h))⟩, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  obtain ⟨m, hm⟩ := exists_word (z := vs.1 % TOP) (by have := word_bounds vs; omega)
  exact mod_le (m := m) (b := U 57896044618658097711785492504343953926418782139537452191302581570759080747168) hm (by rw [hm]; exact hy.1)
def hashBody := callee_of% EcdsaLib.messageHash
theorem messageHash_spec : Fml.Valid (spec!{ messageHash } : Fml EcdsaLib []) := by
  intro σ d _ old hold
  obtain rfl : old = (σ.withEnv (Δ := .old :: Words 1) (σ.storage, d, ())) := old_eq hold
  exact Returns.holds (P := hashBody) (a' := fun _ => (d, ())) (R := fun _ => True) (fun _ _ _ _ => trivial)
    (σ := σ.withEnv (Δ := .old :: Words 1) (σ.storage, d, ()))
    (ps := Words 1) (a := (d, ())) (by kernel_eq) (by decide +kernel) (by rfl) (by rfl)
    fun y H e hp nt sb tx _ => ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-! ## `accept` and `acceptCompact` -/
/-- The formula after the box of a specification. -/
elab "post_of% " t:term : term => do
  let e ← Lean.instantiateMVars (← Lean.Elab.Term.elabTermAndSynthesize t none)
  let some m := e.find? (·.isAppOf ``Fml.modal) | throwError "no modality"
  return m.appArg!
def acceptedPost := post_of% (spec!{ _accept } : Fml EcdsaLib [])
/-- A call without results that ends a body. -/
theorem run_last {Γ ps Γf : Ctx} {σ : State EcdsaLib Γ} {f : Name} {args : Args EcdsaLib Γ ps}
    {ret : CallRet Γ [] Γ} {B : Prog EcdsaLib ps Γf} {a : TEnv EcdsaLib σ.H ps}
    (hr : ret = .none ∨ ret = .rets .nil) (h : args.evalT σ = .ok a) :
    Prog.run σ (.cons (.call f args ret B) .nil) = (Prog.run (σ.withEnv a) B).map fun o =>
      ⟨o.st.withEnv (TEnv.wk o.ext Γ σ.env), o.ext⟩ := by
  rcases hr with rfl | rfl <;> refine (run_call (rs := []) h .nil).trans ?_ <;>
    (change Except.bind (Prog.run (σ.withEnv a) B) _ = _; cases Prog.run (σ.withEnv a) B <;> rfl)
theorem bounds (w : W) : some (decide ((0 : Int) ≤ w.1)) = some true ∧ some (decide (w.1 ≤
    115792089237316195423570985008687907853269984665640564039457584007913129639935)) = some true := by
  have := word_bounds w
  exact ⟨congrArg some (decide_eq_true this.1), congrArg some (decide_eq_true (by omega))⟩
theorem _accept_run {σ : State EcdsaLib (Words 2)} (hv : σ.tx.msgValue = PrimTy.dflt .uint) {o}
    (h : Prog.run σ EcdsaLib._accept = .ok o) :
    holds (o.st.withEnv (Δ := .old :: Words 2) (σ.storage, TEnv.wk o.ext _ σ.env)) acceptedPost := by
  obtain ⟨st, H, hp, ⟨y, d, ⟨⟩⟩, nt, sb, tx⟩ := σ
  have k := (holds_modal_iff _ _ _ _).1 (_accept_spec.sound ⟨st, H, hp, (), nt, sb, tx⟩ d y
    ⟨bounds d, bounds y, bounds _, fun _ => trivial, congrArg some hv⟩ _
    (Upd.lands_decl (Upd.lands_nil _) _ rfl))
  unfold Prog.runSt at k
  rw [run_last (ps := Words 2) (a := (y, d, ())) (.inr rfl) (by rfl)] at k
  change Modality.box.afterRunTR _ (Except.bind (Except.map _ (Except.map _ (Prog.run
    (⟨st, H, hp, (y, d, ()), nt, sb, tx⟩ : State EcdsaLib (Words 2)) EcdsaLib._accept))) _) at k
  rw [h] at k
  exact k.1

/-- A call that sets the newest local and returned, then the rest of the body. -/
theorem lib_ok {Γ Γ' ps Γf : Ctx} {τ : State EcdsaLib (.val .uint :: Γ)} {f : Name} {r : Var}
    {args : Args EcdsaLib (.val .uint :: Γ) ps} {Q : Prog EcdsaLib (.val .uint :: ps) Γf}
    {P : Prog EcdsaLib (.val .uint :: Γ) Γ'} {a : TEnv EcdsaLib τ.H ps} (h : args.evalT τ = .ok a) {o}
    (hr : Prog.run τ (.cons (.call f args (.val .uint r (some .here)) Q) P) = .ok o) :
    ∃ o₁, Prog.run (τ.withEnv (Δ := .val .uint :: ps) (PrimTy.dflt .uint, a)) Q = .ok o₁ ∧
      ∃ o₂, Prog.run (o₁.st.withEnv (Δ := .val .uint :: Γ)
          ((TEnv.drop Q.ext o₁.st.env).1, TEnv.wk o₁.ext Γ τ.env.2)) P = .ok o₂ ∧
        o = ⟨o₂.st, o₁.ext.trans o₂.ext⟩ := by
  rw [run_call (rs := [.val .uint]) h] at hr
  change Except.bind (Prog.run (τ.withEnv (Δ := .val .uint :: ps) (PrimTy.dflt .uint, a)) Q) _ = _ at hr
  cases h₁ : Prog.run (τ.withEnv (Δ := .val .uint :: ps) (PrimTy.dflt .uint, a)) Q with
  | error e => rw [h₁] at hr; cases hr
  | ok o₁ =>
    rw [h₁] at hr
    change Except.map _ (Prog.run (o₁.st.withEnv (Δ := .val .uint :: Γ)
      ((TEnv.drop Q.ext o₁.st.env).1, TEnv.wk o₁.ext Γ τ.env.2)) P) = _ at hr
    refine ⟨o₁, rfl, ?_⟩
    cases h₂ : Prog.run (o₁.st.withEnv (Δ := .val .uint :: Γ)
        ((TEnv.drop Q.ext o₁.st.env).1, TEnv.wk o₁.ext Γ τ.env.2)) P with
    | error e => rw [h₂] at hr; cases hr
    | ok o₂ => rw [h₂] at hr; cases hr; exact ⟨o₂, rfl, rfl⟩
theorem map_ok {ε α β : Type} {x : Except ε α} {f : α → β} {y : β} (h : x.map f = .ok y) :
    ∃ z, x = .ok z ∧ f z = y := by
  cases x with
  | error e => cases h
  | ok z => exact ⟨z, rfl, Except.ok.inj h⟩
theorem Returns.accepts {Γ ps ps' Γf : Ctx} {σ : State EcdsaLib Γ} {x x' r : Var} {f f' f₂ : Name}
    {args : Args EcdsaLib Γ ps} {ret : CallRet Γ [] Γ} {c : Val EcdsaLib ps .bool}
    {dig : Val EcdsaLib ps .uint} {args' : Args EcdsaLib (.val .uint :: .val .uint :: ps) ps'}
    {P Q : Prog EcdsaLib (.val .uint :: ps') Γf} {B : Prog EcdsaLib (Words 2) (Words 2)}
    {args₂ : Args EcdsaLib (.val .uint :: .val .uint :: ps) (Words 2)}
    {a : TEnv EcdsaLib σ.H ps} {a' R} {d : W} {φ : Fml EcdsaLib Γ} (hP : Returns P a' R)
    (hQ : (fun τ => Prog.run τ Q) = fun τ => Prog.run τ P)
    (hB : (fun τ => Prog.run τ B) = fun τ => Prog.run τ EcdsaLib._accept)
    (hp : Q.withinW .view = true ∧ ps'.memFree = true ∧ Q.asserts = false ∧ B.asserts = false)
    (hv : σ.tx.msgValue = PrimTy.dflt .uint) (hr : ret = .none ∨ ret = .rets .nil)
    (h : args.evalT σ = .ok a) (hd : dig.evalT (σ.withEnv a) = .ok d)
    (h' : args'.evalT (σ.withEnv (Δ := .val .uint :: .val .uint :: ps) (PrimTy.dflt .uint, d, a)) =
      .ok (a' σ.H))
    (h₂ : ∀ τ : State EcdsaLib (.val .uint :: .val .uint :: ps),
      args₂.evalT τ = .ok (τ.env.1, τ.env.2.1, ()))
    (hφ : ∀ (y : W) (st : Storage EcdsaLib) (H : HTy) (e : σ.H <+: H) (hp : Heap H) (nt : Ledger)
      (sb : W) (tx : TTx), R y → c.evalT (σ.withEnv a) = .ok false →
      Solidity.holds (⟨st, H, hp, (σ.storage, y, d, ()), nt, sb, tx⟩ :
        State EcdsaLib (.old :: Words 2)) acceptedPost →
      Solidity.holds (⟨st, H, hp, TEnv.wk e Γ σ.env, nt, sb, tx⟩ : State EcdsaLib Γ) φ) :
    Solidity.holds σ (.modal .box (.cons (.call f args ret
      (.cons (.ite c (.cons .revert .nil) .nil) (.cons (.declLocal .uint x (some dig))
        (.cons (.declLocal .uint x' none) (.cons (.call f' args' (.val .uint r (some .here)) Q)
          (.cons (.call f₂ args₂ .none B) .nil)))))) .nil) .nil φ) := by
  rw [holds_modal_iff]
  unfold Prog.runSt
  rw [run_last hr h]
  generalize hI : (Prog.cons (.ite c _ _) _ : Prog EcdsaLib ps _) = I
  have hn : I.asserts = false := by subst hI; simp [Prog.asserts, Stmt.asserts, hp.2.2.1, hp.2.2.2]
  cases hr : Prog.run (σ.withEnv a) I with
  | error e =>
    have hn := Prog.run_ne_panic hn (σ.withEnv a)
    rw [hr] at hn
    exact ⟨trivial, fun h => hn (by cases h; rfl)⟩
  | ok o =>
    refine ⟨?_, nofun⟩
    subst hI
    obtain ⟨hc, hr⟩ := run_guard (e := .revert) rfl hr
    rw [run_decl hd, run_decl0] at hr
    obtain ⟨o₁, h₁, o₂, h₃, rfl⟩ := lib_ok (by exact h') hr
    rw [run_last (.inl rfl) (h₂ _)] at h₃
    have hk := view_keeps (σ := σ) hp.1 hp.2.1 (by exact h₁)
    have hy := hP σ o₁ ((congrFun hQ _).symm.trans h₁)
    rw [Subsingleton.elim P.ext Q.ext] at hy
    rw [congrFun hB] at h₃
    obtain ⟨o₃, h₄, rfl⟩ := map_ok h₃
    have k := _accept_run (by exact hk.2 ▸ hv) h₄
    exact hφ _ _ _ (o₁.ext.trans o₃.ext) o₃.st.heap o₃.st.net o₃.st.selfBalance o₃.st.tx hy hc
      (hk.1 ▸ k)
/-- `paused`, read as `false` before the call and unchanged by it. -/
theorem unpaused {Γ : Ctx} {τ : State EcdsaLib Γ} {h}
    (hc : (Val.read (.root "paused" h) : Val EcdsaLib Γ .bool).evalT τ = .ok false) {b : Option Bool}
    (hb : b = some ((Storage.obs τ.storage).word (.ref (SRef.ofRoot (T := .prim .bool) "paused" h)))) :
    b ≠ some true := by
  rw [hb, obs_word_ref_find]
  intro h
  cases (Option.some.inj h).symm.trans (Except.ok.inj hc)
theorem accept_spec : Fml.Valid (spec!{ accept } : Fml EcdsaLib []) := by
  intro σ d v r s hpre old hold
  obtain rfl : old = (σ.withEnv (Δ := .old :: Words 4) (σ.storage, s, r, v, d, ())) := old_eq hold
  refine (recovers d v r s).accepts (σ := σ.withEnv (Δ := .old :: Words 4) (σ.storage, s, r, v, d, ()))
    (ps := Words 4) (a := (s, r, v, d, ())) (d := d) (by kernel_eq) (by kernel_eq) (by decide +kernel)
    (Option.some.inj hpre.2.2.2.2.2.2) (.inr rfl) (by rfl) (by rfl) (by rfl) (fun _ => by rfl)
    fun y st H e hp nt sb tx hy hc k => ?_
  exact ⟨⟨congrArg some (decide_eq_true hy.1), fun hn => hy.2.1.elim
      (fun h => hn.1 (congrArg some (Subtype.ext h))) (fun h => hn.2 (congrArg some (Subtype.ext h)))⟩,
    ⟨⟨unpaused hc k.2.2.2.1, k.1.1.2⟩, k.1.2⟩, k.2⟩
theorem acceptCompact_spec : Fml.Valid (spec!{ acceptCompact } : Fml EcdsaLib []) := by
  intro σ d r vs hpre old hold
  obtain rfl : old = (σ.withEnv (Δ := .old :: Words 3) (σ.storage, vs, r, d, ())) := old_eq hold
  refine (compactReturns d r vs).accepts (σ := σ.withEnv (Δ := .old :: Words 3) (σ.storage, vs, r, d, ()))
    (ps := Words 3) (a := (vs, r, d, ())) (d := d) (by kernel_eq) (by kernel_eq) (by decide +kernel)
    (Option.some.inj hpre.2.2.2.2.2) (.inr rfl) (by rfl) (by rfl) (by rfl) (fun _ => by rfl)
    fun y st H e hp nt sb tx hy hc k => ?_
  obtain ⟨m, hm⟩ := exists_word (z := vs.1 % TOP) (by have := word_bounds vs; omega)
  exact ⟨mod_le (m := m) (b := U 57896044618658097711785492504343953926418782139537452191302581570759080747168) hm (by rw [hm]; exact hy.1),
    ⟨⟨unpaused hc k.2.2.2.1, k.1.1.2⟩, k.1.2⟩, k.2⟩
/-- info: 'Solidity.Examples.Stress.EcdsaLib.recoverCompact_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recoverCompact_spec
/-- info: 'Solidity.Examples.Stress.EcdsaLib.messageHash_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms messageHash_spec
/-- info: 'Solidity.Examples.Stress.EcdsaLib.accept_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms accept_spec
/-- info: 'Solidity.Examples.Stress.EcdsaLib.acceptCompact_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms acceptCompact_spec
end
end Solidity.Examples.Stress.EcdsaLib
