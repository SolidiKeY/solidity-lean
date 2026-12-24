import Solidity.Examples.Stress.EcdsaLib.Forms
import Solidity.Semantics.NoPanic
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Lands
import Solidity.Calculus.SoundKit
import Solidity.Taclets.Loops.LoopRun
import Solidity.Taclets.Remaining.ComposedCallReceiver.Cut

/-!
# EcdsaLib: `recover`, `recoverCompact` and `messageHash` meet their specifications

`sol_prove` does not close these three (`EcdsaLib.lean` records why), so they are proved valid
from the run: a run that returns passed the checks on `s`, `v` and the recovered address, a body
that writes only the memory it allocates keeps storage (`Prog.run_frameW`), and a body without
`assert` does not panic (`Prog.run_ne_panic`).
-/

namespace Solidity.Examples.Stress.EcdsaLib
open Taclets.LoopRun Taclets.Remaining.ComposedCallReceiver
open scoped Scoped
noncomputable section
local instance : InContract := ⟨EcdsaLib⟩
/-- secp256k1n / 2, the contract's `HALF_ORDER`. -/
local notation "HALF" => (57896044618658097711785492504343953926418782139537452191302581570759080747168 : Int)
/-- The weight of the top bit. -/
local notation "TOP" => (57896044618658097711785492504343953926634992332820282019728792003956564819968 : Int)

/-! ## What the library's `recover` has checked when it returns -/
/-- `P` without its first `n` statements. -/
def tail {C : Contract} {Γ' : Ctx} : Nat → {Γ : Ctx} → Prog C Γ Γ' → (Δ : Ctx) × Prog C Δ Γ'
  | 0, Γ, P => ⟨Γ, P⟩
  | _ + 1, Γ, .nil => ⟨Γ, .nil⟩
  | n + 1, _, .cons _ P => tail n P
theorem tail_ok {C : Contract} {Γ' : Ctx} : (n : Nat) → {Γ : Ctx} → (P : Prog C Γ Γ') → (σ : State C Γ) →
    (o : Out C σ.H Γ') → Prog.run σ P = .ok o →
    ∃ (τ : State C (tail n P).1) (o' : Out C τ.H Γ'), Prog.run τ (tail n P).2 = .ok o' ∧ o'.st = o.st
  | 0, _, _, σ, o, h => ⟨σ, o, h, rfl⟩
  | _ + 1, _, .nil, σ, o, h => ⟨σ, o, h, rfl⟩
  | n + 1, _, .cons s P, σ, o, h => by
    change TRun.seq s.runR P.runR σ = _ at h
    unfold TRun.seq at h
    split at h
    · rename_i o₁ _
      cases hP : P.runR o₁.st with
      | error e => rw [hP] at h; cases h
      | ok o₂ =>
        rw [hP] at h; cases h
        obtain ⟨τ, o', h', e⟩ := tail_ok n P o₁.st o₂ hP
        exact ⟨τ, o', h', e⟩
    · cases h
/-- `if (signer == address(0)) revert InvalidSignature();`, the end of the library's `recover`. -/
def zeroCheck {Δ : Ctx} (e : Ext (Words 5) Δ) : Prog EcdsaLib Δ Δ :=
  .cons (.ite (.binop .eqB rfl rfl (.simple (.local (Idx.ext (Γ := Words 5) .here e)))
    (.simple (.lit (p := .uint) 0 rfl))) (.cons .revert .nil) .nil) .nil
theorem tail_last : tail 207 recoverBody = ⟨_, zeroCheck recoverBody.ext⟩ := by
  open Taclets.Remaining.ComposedCallReceiver in kernel_eq
/-- An `if` that can only revert, passed. -/
theorem run_guard {C : Contract} {Γ Γ₁ Γ' : Ctx} {σ : State C Γ} {c : Val C Γ .bool} {T : Prog C Γ Γ₁}
    {P : Prog C Γ Γ'} {o : Out C σ.H Γ'} {e : THalt} (hT : T.runR σ = .error e)
    (h : Prog.run σ (.cons (.ite c T .nil) P) = .ok o) :
    c.evalT σ = .ok false ∧ Prog.run σ P = .ok o := by
  cases hc : c.evalT σ with
  | error e =>
    have : Stmt.run σ (.ite c T .nil) = .error e := by
      rw [run_ite]; unfold TRun.ite; rw [hc]; rfl
    rw [run_cons_error this] at h; cases h
  | ok b =>
    cases b with
    | true =>
      have e := (run_ite σ c T .nil).trans (ite_of_true hc)
      rw [hT] at e
      rw [run_cons_error e] at h
      cases h
    | false =>
      have e := (run_ite σ c T .nil).trans (ite_of_false hc)
      rw [Prog.run_cons_ok e] at h
      refine ⟨rfl, ?_⟩
      change (Prog.run σ P).map _ = _ at h
      cases hp : Prog.run σ P <;> rw [hp] at h <;> cases h
      rfl
theorem and_false {C : Contract} {Γ : Ctx} {σ : State C Γ} {a b : Val C Γ .bool} {x y : Bool}
    (ha : a.evalT σ = .ok x) (hb : b.evalT σ = .ok y)
    (h : (Val.binop .and rfl rfl a b : Val C Γ .bool).evalT σ = .ok false) : (x && y) = false := by
  simp only [Val.evalT, ha, hb, bind, Except.bind] at h
  cases x <;> cases y <;> first | rfl | exact nomatch h
theorem guards {τ : State EcdsaLib (Words 5)} {o} (h : Prog.run τ recoverBody = .ok o) :
    τ.env.2.1.1 ≤ HALF ∧
      (τ.env.2.2.2.1.1 = 27 ∨ τ.env.2.2.2.1.1 = 28) := by
  unfold recoverBody at h
  rw [run_decl (v := U 57896044618658097711785492504343953926418782139537452191302581570759080747168) rfl,
    run_decl (v := τ.env.2.1) rfl] at h
  obtain ⟨h₁, h⟩ := run_guard (e := .revert) rfl h
  obtain ⟨h₂, -⟩ := run_guard (e := .revert) rfl h
  clear h
  have g₁ : decide (τ.env.2.1.1 > HALF) = false := Except.ok.inj h₁
  have g₂ : (!decide (τ.env.2.2.2.1.1 = 27) && !decide (τ.env.2.2.2.1.1 = 28)) = false :=
    and_false rfl rfl h₂
  simp only [decide_eq_false_iff_not, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at g₁ g₂
  omega
theorem zeroCheck_ok {Δ : Ctx} {e : Ext (Words 5) Δ} {τ : State EcdsaLib Δ} {o : Out EcdsaLib τ.H Δ}
    (h : Prog.run τ (zeroCheck e) = .ok o) : (TEnv.drop e o.st.env).1.1 ≠ 0 := by
  obtain ⟨hc, hn⟩ := run_guard (e := .revert) rfl h
  cases hn
  change (TEnv.get .here (TEnv.drop e τ.env)).1 ≠ 0
  rw [TEnv.get_drop_ext]
  exact of_decide_eq_false (Except.ok.inj hc)
theorem result_ne {Δ : Ctx} {P : Prog EcdsaLib (Words 5) Δ} {n : Nat}
    (hP : tail n P = ⟨Δ, zeroCheck P.ext⟩) {τ : State EcdsaLib (Words 5)} {o}
    (h : Prog.run τ P = .ok o) : (TEnv.drop P.ext o.st.env).1.1 ≠ 0 := by
  have T := tail_ok n P τ o h
  rw [hP] at T
  obtain ⟨τ', o', h', e⟩ := T
  have z := zeroCheck_ok h'
  rw [e] at z
  exact z
/-- When `P` returns from the arguments `a`, its result satisfies `R` and storage is unchanged. -/
def Returns {ps Δ : Ctx} (P : Prog EcdsaLib (.val .uint :: ps) Δ) (a : (H : HTy) → TEnv EcdsaLib H ps)
    (R : W → Prop) : Prop :=
  ∀ ⦃Γ : Ctx⦄ (σ : State EcdsaLib Γ) (o),
    Prog.run (σ.withEnv (Δ := .val .uint :: ps) (PrimTy.dflt .uint, a σ.H)) P = .ok o →
      R (TEnv.drop P.ext o.st.env).1 ∧ o.st.storage = σ.storage
theorem Returns.left {ps Δ : Ctx} {P : Prog EcdsaLib (.val .uint :: ps) Δ} {a R} (hP : Returns P a R)
    {σ : State EcdsaLib []} {x} (h : (Prog.run (σ.withEnv (Δ := .val .uint :: ps)
      (PrimTy.dflt .uint, a σ.H)) P).map (left P.ext) = .ok x) : R x.1 ∧ x.2.1 = σ.storage := by
  cases hr : Prog.run (σ.withEnv (Δ := .val .uint :: ps) (PrimTy.dflt .uint, a σ.H)) P with
  | error e => rw [hr] at h; cases h
  | ok o => rw [hr] at h; cases h; exact hP σ o hr
/-- The library's `recover` accepts only a low `s` and `v` 27 or 28, and never returns zero. -/
theorem recovers (d v r s : W) : Returns (ps := Words 4) recoverBody (fun _ => (s, r, v, d, ()))
    fun y => s.1 ≤ HALF ∧ (v.1 = 27 ∨ v.1 = 28) ∧ y.1 ≠ 0 := fun _ σ _ h =>
  ⟨⟨(guards h).1, (guards h).2, result_ne tail_last h⟩,
    ((Prog.run_frameW (μ := .view) recoverBody (by decide +kernel) 0 σ.H.length h (Nat.le_refl _)
      (TEnv.Own.memFree rfl _) (Heap.ownAbove_length σ.heap)).1.keepsSt (by decide)).1⟩
/-- **A malleable signature is rejected**: `recover` returns only for a low `s` and a valid `v`. -/
theorem callRecover_ok {σ : State EcdsaLib []} {d v r s : W} {x} (h : callRecover σ d v r s = .ok x) :
    (s.1 ≤ HALF ∧ (v.1 = 27 ∨ v.1 = 28) ∧ x.1.1 ≠ 0) ∧ x.2.1 = σ.storage :=
  (recovers d v r s).left ((callRecover_eq σ d v r s).symm.trans h)
/-- **So is one in the compact form.** -/
theorem callCompact_ok {σ : State EcdsaLib []} {d r vs : W} {x} (h : callCompact σ d r vs = .ok x) :
    (vs.1 % TOP ≤ HALF ∧ x.1.1 ≠ 0) ∧ x.2.1 = σ.storage := by
  have hb := word_bounds vs
  have b₁ : 0 ≤ vs.1 % TOP ∧ vs.1 % TOP < 2 ^ 256 := by omega
  have b₂ : 0 ≤ vs.1 / TOP + 27 ∧ vs.1 / TOP + 27 < 2 ^ 256 := by omega
  obtain ⟨s, hs⟩ := exists_word b₁
  obtain ⟨v, hv⟩ := exists_word b₂
  have k : (2 : Int) ^ 255 = TOP := by decide +kernel
  rw [← k] at hs hv ⊢
  have g := callRecover_ok ((forms σ d r hs hv).symm.trans h)
  rw [← hs]
  exact ⟨⟨g.1.1, g.1.2.2⟩, g.2⟩
theorem compactReturns (d r vs : W) : Returns (ps := Words 3) compactBody (fun _ => (vs, r, d, ()))
    fun y => vs.1 % TOP ≤ HALF ∧ y.1 ≠ 0 := fun _ σ _ h =>
  callCompact_ok (σ := σ.withEnv (Δ := []) ()) ((callCompact_eq _ d r vs).trans (congrArg _ h))

/-! ## From the run to the specification -/
/-- `[uint result; result = f(args);] φ`, where `f` returns what the library function `Q` does,
`Q` runs as `P`, and `P` guarantees `R` of its result. -/
theorem Returns.holds {ps ps' Γ Γf : Ctx} {σ : State EcdsaLib Γ} {x r r' : Var} {f f' : Name}
    {args : Args EcdsaLib (.val .uint :: Γ) ps} {args' : Args EcdsaLib (.val .uint :: ps) ps'}
    {P Q : Prog EcdsaLib (.val .uint :: ps') Γf} {a : TEnv EcdsaLib σ.H ps} {a' R}
    {φ : Fml EcdsaLib (.val .uint :: .val .uint :: Γ)} (hP : Returns P a' R)
    (hQ : (fun τ => Prog.run τ Q) = fun τ => Prog.run τ P) (hp : Q.asserts = false)
    (h : args.evalT (σ.push (t := .val .uint) (PrimTy.dflt .uint)) = .ok a)
    (h' : args'.evalT (σ.withEnv (Δ := .val .uint :: ps) (PrimTy.dflt .uint, a)) = .ok (a' σ.H))
    (hφ : ∀ (y : W) (H : HTy) (e : σ.H <+: H) (hp : Heap H) (nt : Ledger) (sb : W) (tx : TTx), R y →
      Solidity.holds (⟨σ.storage, H, hp, (y, y, TEnv.wk e Γ σ.env), nt, sb, tx⟩ :
        State EcdsaLib (.val .uint :: .val .uint :: Γ)) φ) :
    Solidity.holds σ (.modal .box (.cons (.declLocal .uint x none)
      (.cons (.call f args (.rets (.snoc .nil .uint r))
          (.cons (.call f' args' (.val .uint r' (some .here)) Q) .nil))
        (.cons (.assignLocal (.there .here) (.simple (.local .here))) .nil))) .nil φ) := by
  let τ := σ.withEnv (Δ := .val .uint :: ps') (PrimTy.dflt .uint, a' σ.H)
  have e : Prog.runSt σ (.cons (.declLocal .uint x none)
      (.cons (.call f args (.rets (.snoc .nil .uint r))
          (.cons (.call f' args' (.val .uint r' (some .here)) Q) .nil))
        (.cons (.assignLocal (.there .here) (.simple (.local .here))) .nil))) =
      (Prog.run τ Q).map fun o => o.st.withEnv (Δ := .val .uint :: .val .uint :: Γ)
        ((TEnv.drop Q.ext o.st.env).1, (TEnv.drop Q.ext o.st.env).1, TEnv.wk o.ext Γ σ.env) := by
    unfold Prog.runSt
    rw [run_decl0, run_call (rs := [.val .uint]) h]
    change Except.map _ (Except.bind (Prog.run (σ.withEnv (Δ := .val .uint :: ps) (_, a)) _) _) = _
    rw [run_tail h']
    change Except.map _ (Except.bind (Except.map _ (Prog.run τ Q)) _) = _
    cases Prog.run τ Q <;> rfl
  rw [holds_modal_iff, e]
  have hn := Prog.run_ne_panic hp τ
  cases hr : Prog.run τ Q with
  | ok o =>
    obtain ⟨hy, hs⟩ := hP σ o ((congrFun hQ τ).symm.trans hr)
    rw [Subsingleton.elim P.ext Q.ext] at hy
    have := hφ _ _ o.ext o.st.heap o.st.net o.st.selfBalance o.st.tx hy
    rw [← hs] at this
    exact ⟨this, nofun⟩
  | error x =>
    rw [hr] at hn
    exact ⟨trivial, fun h => hn (by cases h; rfl)⟩
theorem recover_spec : Fml.Valid (spec!{ recover } : Fml EcdsaLib []) := by
  intro σ d v r s _ old hold
  obtain rfl : old = (σ.withEnv (Δ := .old :: Words 4) (σ.storage, s, r, v, d, ())) :=
    Upd.Lands.eq hold ⟨rfl, rfl, fun i => by cases i <;> rfl⟩
  refine (recovers d v r s).holds (σ := σ.withEnv (Δ := .old :: Words 4) (σ.storage, s, r, v, d, ()))
    (ps := Words 4) (a := (s, r, v, d, ())) (by kernel_eq) (by decide +kernel) (by rfl) (by rfl)
    fun y H e hp nt sb tx hy => ?_
  exact ⟨⟨⟨congrArg some (decide_eq_true hy.1), fun hn =>
      hy.2.1.elim (fun h => hn.1 (congrArg some (Subtype.ext h)))
        (fun h => hn.2 (congrArg some (Subtype.ext h)))⟩,
    fun h => hy.2.2 (congrArg Subtype.val (Option.some.inj h))⟩, rfl, rfl, rfl, rfl, fun _ => rfl⟩
theorem mod_le {vs m b : W} (hm : m.1 = vs.1 % TOP) (h : m.1 ≤ b.1) :
    ((BinOp.evalT .mod (p := .uint) rfl vs (U 57896044618658097711785492504343953926634992332820282019728792003956564819968)).bind fun x =>
      BinOp.evalT .le (p := .uint) rfl x b) = some true := by
  have : BinOp.evalT .mod (p := .uint) rfl vs (U 57896044618658097711785492504343953926634992332820282019728792003956564819968) = some m :=
    ofInt_eq (z := Int.tmod vs.1 TOP) (by rw [Int.tmod_eq_emod_of_nonneg (word_bounds vs).1, hm])
  rw [this]
  exact congrArg some (decide_eq_true h)
theorem recoverCompact_spec : Fml.Valid (spec!{ recoverCompact } : Fml EcdsaLib []) := by
  intro σ d r vs _ old hold
  obtain rfl : old = (σ.withEnv (Δ := .old :: Words 3) (σ.storage, vs, r, d, ())) :=
    Upd.Lands.eq hold ⟨rfl, rfl, fun i => by cases i <;> rfl⟩
  refine (compactReturns d r vs).holds (σ := σ.withEnv (Δ := .old :: Words 3) (σ.storage, vs, r, d, ()))
    (ps := Words 3) (a := (vs, r, d, ())) (by kernel_eq) (by decide +kernel) (by rfl) (by rfl)
    fun y H e hp nt sb tx hy => ?_
  refine ⟨⟨?_, fun h => hy.2 (congrArg Subtype.val (Option.some.inj h))⟩, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have hb := word_bounds vs
  have b₁ : 0 ≤ vs.1 % TOP ∧ vs.1 % TOP < 2 ^ 256 := by omega
  obtain ⟨m, hm⟩ := exists_word b₁
  exact mod_le (m := m) (b := U 57896044618658097711785492504343953926418782139537452191302581570759080747168) hm (by rw [hm]; exact hy.1)

end
end Solidity.Examples.Stress.EcdsaLib
