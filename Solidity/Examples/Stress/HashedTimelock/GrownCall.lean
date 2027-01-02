import Solidity.Calculus.CloseScoped.Leaf
import Solidity.Calculus.MemContract
import Solidity.Calculus.Recursion
import Solidity.Calculus.RewritePast.Apply
import Solidity.Calculus.StatePartsScoped
import Solidity.Calculus.Symex

/-!
# A call that only allocates, read by its contract

`HashedTimelock.claim` calls `hashOf`, which returns
`sha256(abi.encodePacked(preimage))`: it writes no storage, but the encoding
allocates and is lowered to 32 one-byte writes. The repository's rule for a value
result (`useContractC_of_valid`) wants a body that allocates nothing. Here:
`holds_callGrown`, a rule for bodies that do; `grow_valid`, which drops the grown
heap behind hypotheses that neither read nor write memory; and `sol_call`, which
walks to a call and applies both. `Blockers.lean` checks that `hashOf` meets the
rule's side conditions. No function is proved here, `claim` included.

`viewCall_valid` in `PaymentChannel/Paths.lean` is the sibling for a call without a
result. It and this rule belong in `Calculus/MemContract.lean`; this stress test
leaves `Calculus/` unchanged.
-/

namespace Solidity.Examples.Stress.HashedTimelock.GrownCall

open Semantics

variable {C : Contract} {Γ Δ ps Γf Γ₂ Γ₀ : Ctx}

/-! ## The rule -/

/-- What is left to prove after a call read by its contract: the arguments
evaluated, then over any grown heap and any result `r` that meets `ens`, the
rest of the program. -/
def callGrown (args : Args C Γ ps) (p : PrimTy) (r : Var) (j : Idx Γ (.val p))
    (ens : Fml C (.val p :: ps)) (ω : Prog C Γ Γ₂) (κ : Frames C Γ₂ Γ₀) (φ : Fml C Γ₀) :
    Fml C Γ :=
  .modal .box (args.declsThen .nil) .nil
    (.grow (.all r p (.imp (ens.wkD (Thin.atop (.val p :: ps) Γ))
      (.modal .box (CallRet.resultC ps (some j))
        (.pop .block (Ext.append Γ (.val p :: ps)) (.seq ω κ)) φ))))

/-- **A value-returning call read by its contract**, for a body that writes no
storage but may allocate memory: `ens` holds of the parameters and the result
(`hc`), so the caller goes on with any such result, over any grown heap. For the
box, and a body that asserts nothing, writes only memory it allocates
(`withinW .view`), takes no memory parameter and assigns no parameter.
`useContractC_of_valid` is the rule for a body that allocates nothing. -/
theorem holds_callGrown {f : Name} {args : Args C Γ ps} {p : PrimTy} {r : Var}
    {j : Idx Γ (.val p)} {body : Prog C (.val p :: ps) Γf} {ω : Prog C Γ Γ₂}
    {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀} {ens : Fml C (.val p :: ps)}
    (hc : ∀ (σ : State C ps) (o), Prog.run (σ.push (t := .val p) (PrimTy.dflt p)) body = .ok o →
      holds (o.st.drop body.ext) ens)
    (hp : body.asserts = false) (hμ : Prog.withinW .view body = true)
    (hw : writesRets 1 body = true) (hpm : Ctx.memFree ps = true) {σ : State C Γ}
    (hpost : holds σ (callGrown args p r j ens ω κ φ)) :
    holds σ (.modal .box (.cons (.call f args (.val p r (some j)) body) ω) κ φ) := by
  rw [holds_modal_iff, Prog.runSt_cons]
  show Modality.box.afterRunTR _ ((((TRun.call args (.val p r (some j)) body.ext body.runR σ).map
    (·.st)).bind _).bind _)
  rw [TRun.call_eq]
  cases hA : args.evalT σ with
  | error e =>
    have hpe := (holds_declsThen hpost).1 e hA
    exact ⟨hpe.1, fun hp => hpe.2 (by cases hp; rfl)⟩
  | ok a =>
    show Modality.box.afterRunTR _ (((Except.map (·.st) (TRun.callFrom (.val p r (some j)) body.ext
      body.runR σ ((CallRet.val (Γ := Γ) p r (some j)).enterT (σ.withEnv a)))).bind _).bind _)
    unfold TRun.callFrom
    have hnp := Prog.run_ne_panic hp ((CallRet.val (Γ := Γ) p r (some j)).enterT (σ.withEnv a)).st
    cases hB : body.runR ((CallRet.val (Γ := Γ) p r (some j)).enterT (σ.withEnv a)).st with
    | error e =>
      rw [show Prog.run _ body = body.runR _ from rfl, hB] at hnp
      exact ⟨trivial, fun hp => hnp (by cases hp; rfl)⟩
    | ok o =>
      have hens := hc (σ.withEnv a) o hB
      obtain ⟨he₁, hh₁, hb₁⟩ := CallRet.enterT_own (b := σ.H.length)
        (CallRet.val (Γ := Γ) p r (some j)) (σ.withEnv a) (Nat.le_refl _)
        (TEnv.Own.memFree hpm a) (Heap.ownAbove_length σ.heap)
      obtain ⟨hg, hag, -, -⟩ := Prog.run_frameW body hμ 0 σ.H.length hB hb₁ he₁ hh₁
      have e₀ : σ.H <+: o.st.H :=
        ((CallRet.val (Γ := Γ) p r (some j)).enterT (σ.withEnv a)).ext.trans o.ext
      have hfr : TGFrameM .view σ o.st e₀ := TGFrameW.toM
        (((TGFrameW.ofM (TGFrameM.env σ a (List.prefix_refl _))).trans
          (TGFrameW.ofM (CallRet.enterT_frameM (μ := .view) (CallRet.val (Γ := Γ) p r (some j))
            (σ.withEnv a)))
          ((CallRet.val (Γ := Γ) p r (some j)).enterT (σ.withEnv a)).ext).trans hg e₀)
      obtain ⟨hst, hnet⟩ := hfr.keepsSt (by decide)
      have hsb := hfr.selfBalance (by decide)
      have hY := (holds_declsThen hpost).2 a hA ⟨e₀, o.st.heap, ()⟩ hfr.keeps
        (TEnv.drop body.ext o.st.env).1
      have hps : (TEnv.drop body.ext o.st.env : TEnv C o.st.H (.val p :: ps)).2 =
          TEnv.wk e₀ ps a := by
        apply TEnv.ext
        intro t i
        have hni : (t, (Idx.there (u := .val p) i).toNat - 0) ∉ Prog.writesAt 0 body := by
          intro hm
          have h := List.all_eq_true.1 hw _ hm
          simp only [decide_eq_true_eq, Nat.sub_zero] at h
          exact absurd h (by show ¬ (i.toNat + 1 < 1); omega)
        rw [TEnv.get_wk]
        exact hag t (.there i) (Nat.zero_le _) hni
      have hM := hY (holds_wkD (Thin.atop (.val p :: ps) Γ) ens _ (by
        refine cast (congrArg (holds · ens) ?_) hens
        refine State.ext' hst rfl HEq.rfl (heq_of_eq ?_) hnet hsb hfr.tx
        show TEnv.drop body.ext o.st.env = ((TEnv.drop body.ext o.st.env).1,
          TEnv.thin (Thin.atop ps Γ) (TEnv.wk e₀ (ps ++ Γ) (TEnv.append ps a σ.env)))
        rw [TEnv.append_wk, TEnv.thin_atop_append, ← hps]; rfl))
      rw [holds_modal_iff] at hM
      dsimp only [bind, Except.bind, Except.map, pure, Except.pure]
      have hT : State.drop (Ext.append Γ (.val p :: ps))
          ((((σ.withEnv (TEnv.append ps a σ.env)).adopt
            (⟨e₀, o.st.heap, ()⟩ : Grown σ.H fun _ => Unit)).1.push (t := .val p)
              (TEnv.drop body.ext o.st.env).1).setLocal (j.under ps).there
                (TEnv.drop body.ext o.st.env).1) =
          o.st.withEnv (CallRet.leaveT (TEnv.wk e₀ Γ σ.env) (CallRet.val p r (some j))
            (TEnv.take [.val p] (TEnv.drop body.ext o.st.env))) := by
        refine State.ext' hst.symm rfl HEq.rfl (heq_of_eq ?_) hnet.symm hsb.symm hfr.tx.symm
        show TEnv.drop (Ext.append Γ (.val p :: ps))
          (TEnv.set (j.under (.val p :: ps)) _ _) = _
        rw [TEnv.drop_set_under]
        show TEnv.set j _ (TEnv.drop (Ext.append Γ ps)
          (TEnv.wk e₀ (ps ++ Γ) (TEnv.append ps a σ.env))) = _
        rw [TEnv.append_wk, TEnv.drop_append]; rfl
      have hs : Prog.runSt (((σ.withEnv (TEnv.append ps a σ.env)).adopt
          (⟨e₀, o.st.heap, ()⟩ : Grown σ.H fun _ => Unit)).1.push (t := .val p)
            (TEnv.drop body.ext o.st.env).1) (CallRet.resultC ps (some j)) =
          .ok ((((σ.withEnv (TEnv.append ps a σ.env)).adopt
            (⟨e₀, o.st.heap, ()⟩ : Grown σ.H fun _ => Unit)).1.push (t := .val p)
              (TEnv.drop body.ext o.st.env).1).setLocal (j.under ps).there
                (TEnv.drop body.ext o.st.env).1) := rfl
      simp only [hs, Except.bind, Frames.runSt_pop, Frames.runSt_seq, hT] at hM
      exact hM

/-! ## The grown heap dropped -/

/-- A term that reads no memory. -/
def quietT : {s : Srt} → Tm C Γ s → Bool
  | _, .app0 o => o.memFree
  | _, .app1 _ x | _, .netOf _ x => quietT x
  | _, .app2 _ x y => quietT x && quietT y
  | _, .app3 _ x y z => quietT x && quietT y && quietT z
  | _, _ => true

/-- A right-hand side that reads no memory. -/
def quietR : {t : LTy} → Rhs C Γ t → Bool
  | _, .val t | _, .path t | _, .mref t | _, .store t | _, .zint t => quietT t
  | _, _ => true

/-- An update of a local or the storage that reads no memory. -/
def quietE : UpdElem C Γ Δ → Bool
  | .local _ r => quietR r
  | .storage s => quietT s
  | _ => false

/-- An update made of such elements. -/
def quietU : {Δ : Ctx} → Upd C Γ Δ → Bool
  | _, .nil => true
  | _, .snoc U e => quietU U && quietE e
  | _, .decl U _ r => quietU U && quietR r
  | _, .pop U _ | _, .drop U _ => quietU U

/-- A formula that reads no memory: equations, connectives, quantifiers. -/
def quietA : {Γ : Ctx} → Fml C Γ → Bool
  | _, .tt => true
  | _, .eq a b => quietT a && quietT b
  | _, .not φ | _, .all _ _ φ => quietA φ
  | _, .and φ ψ | _, .imp φ ψ => quietA φ && quietA ψ
  | _, _ => false

/-- Hypotheses that neither read nor write memory: conditions, updates of locals
and storage, and bindings. No other kind passes. -/
def quietH : {Γ : Ctx} → Hyps C [] Γ → Bool
  | _, .nil => true
  | _, .pre H a => quietH H && quietA a
  | _, .upd H _ U => quietH H && quietU U
  | _, .all H _ _ | _, .bind H _ _ _ => quietH H
  | _, _ => false

theorem grow_rest {σ τ : State C Γ} (h : σ.GrowOf τ) : σ.glob.SameRest τ.glob := by
  obtain ⟨g, _, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩

theorem grow_getV {σ τ : State C Γ} (h : σ.GrowOf τ) {t : LTy} (i : Idx Γ t) :
    τ.getV i = σ.getV i := by
  obtain ⟨g, _, rfl⟩ := h; exact congrFun (congrFun (State.locV_adopt σ g) t) i

theorem eval_grow {σ τ : State C Γ} (h : σ.GrowOf τ) : {s : Srt} → (t : Tm C Γ s) →
    quietT t = true → Srt.SameO s (t.eval σ) (t.eval τ)
  | _, .pvV i, _ => Srt.sameO_val.2 (congrArg some (grow_getV h i).symm)
  | _, .pvP i, _ => Srt.sameO_path.2 (grow_getV h i).symm
  | _, .pvS i, _ => Srt.sameO_st.2 (congrArg some (grow_getV h i).symm)
  | _, .pvZ i, _ => Srt.sameO_kint.2 (congrArg some (grow_getV h i).symm)
  | _, .pvI i, _ => Srt.sameO_ident.2 (grow_getV h i).symm
  | _, .netOf i a, hq => Srt.sameO_kint.2 (by
      have ha := Srt.sameO_val.1 (eval_grow h a hq)
      have hi : (TEnv.get i τ.env : Ledger) = TEnv.get i σ.env := grow_getV h i
      show (a.eval σ).bind _ = (a.eval τ).bind _
      rw [ha, hi])
  | _, .app0 o, hq => o.eval_sameP (grow_rest h) (.inl (by obtain ⟨g, _, rfl⟩ := h; rfl)) (.inr hq)
  | _, .app1 o x, hq => o.eval_sameP (grow_rest h) (.inl (by obtain ⟨g, _, rfl⟩ := h; rfl))
      (eval_grow h x hq)
  | _, .app2 o x y, hq => by
    simp only [quietT, Bool.and_eq_true] at hq
    exact o.eval_sameP (grow_rest h) (.inl (by obtain ⟨g, _, rfl⟩ := h; rfl))
      (eval_grow h x hq.1) (eval_grow h y hq.2)
  | _, .app3 o x y z, hq => by
    simp only [quietT, Bool.and_eq_true] at hq
    exact o.eval_sameP (eval_grow h x hq.1.1) (eval_grow h y hq.1.2) (eval_grow h z hq.2)

theorem rhs_grow {σ τ : State C Γ} (h : σ.GrowOf τ) : {t : LTy} → (r : Rhs C Γ t) →
    quietR r = true → r.eval τ = r.eval σ
  | _, .val t, hq => (Srt.sameO_val.1 (eval_grow h t hq)).symm
  | _, .path t, hq => by
    show (t.eval τ).bind _ = (t.eval σ).bind _
    rw [Srt.sameO_path.1 (eval_grow h t hq)]
  | _, .mref t, hq => by
    show (t.eval τ).bind _ = (t.eval σ).bind _
    rw [Srt.sameO_ident.1 (eval_grow h t hq)]
  | _, .store t, hq => by
    show (t.eval τ).bind _ = (t.eval σ).bind _
    rw [Srt.sameO_st.1 (eval_grow h t hq)]
  | _, .zint t, hq => (Srt.sameO_kint.1 (eval_grow h t hq)).symm
  | _, .unset, _ => rfl
  | _, .saveNet, _ => by obtain ⟨g, _, rfl⟩ := h; rfl
  | _, .saveNetMt, _ => rfl

/-- Two global parts that differ from `a` and `b` alike, their heaps kept. -/
def Alike (a b a' b' : State C []) : Prop :=
  ∃ st n w, a' = { a with storage := st, net := n, selfBalance := w } ∧
    b' = { b with storage := st, net := n, selfBalance := w }

theorem elem_grow {σ τ : State C Γ} (h : σ.GrowOf τ) (e : UpdElem C Γ Δ) (hq : quietE e = true)
    {g : GlobT C σ.H} {g₂ : GlobT C τ.H} (ha : Alike σ.glob τ.glob g.1 g₂.1) {ℓ : LocsV C Δ} {q}
    (hu : e.applyV σ g ℓ = some q) :
    ∃ q₂, e.applyV τ g₂ ℓ = some q₂ ∧ q₂.2 = q.2 ∧ Alike σ.glob τ.glob q.1.1 q₂.1.1 := by
  rw [UpdElem.applyV_eq_applyVM] at hu ⊢
  obtain ⟨st, n, w, h₁, h₂⟩ := ha
  cases e with
  | «local» i r =>
    simp only [UpdElem.applyVM, Option.bind_eq_some_iff, Option.some.injEq] at hu ⊢
    obtain ⟨v, hv, rfl⟩ := hu
    exact ⟨_, ⟨v, (rhs_grow h r hq).trans hv, rfl⟩, rfl, st, n, w, h₁, h₂⟩
  | storage s =>
    simp only [UpdElem.applyVM, UpdElem.globT, Option.bind_eq_some_iff, Option.some.injEq] at hu ⊢
    obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hu
    refine ⟨_, ⟨_, ⟨v, (Srt.sameO_st.1 (eval_grow h s hq)).symm.trans hv, rfl⟩, rfl⟩, rfl, v, n, w, ?_, ?_⟩
    · show ({ g.1 with storage := v } : State C []) = _; rw [h₁]
    · show ({ g₂.1 with storage := v } : State C []) = _; rw [h₂]
  | _ => cases hq

theorem upd_grow {σ τ : State C Γ} (h : σ.GrowOf τ) : {Δ : Ctx} → (U : Upd C Γ Δ) →
    quietU U = true → {q : _} → U.applyV σ = some q →
    ∃ q₂, U.applyV τ = some q₂ ∧ q₂.2 = q.2 ∧ Alike σ.glob τ.glob q.1.1 q₂.1.1
  | _, .nil, _, _, hu => by
    cases hu
    refine ⟨_, rfl, ?_, σ.storage, σ.net, σ.selfBalance, rfl, ?_⟩
    · obtain ⟨g, _, rfl⟩ := h; exact State.locV_adopt σ g
    · obtain ⟨g, _, rfl⟩ := h; rfl
  | _, .snoc U e, hq, q, hu => by
    simp only [quietU, Bool.and_eq_true] at hq
    obtain ⟨p, hp, hu⟩ := Option.bind_eq_some_iff.1 (show (U.applyV σ).bind _ = some q from hu)
    obtain ⟨p₂, hp₂, hl, ha⟩ := upd_grow h U hq.1 hp
    obtain ⟨q₂, hq₂, hl₂, ha₂⟩ := elem_grow h e hq.2 ha hu
    refine ⟨q₂, ?_, hl₂, ha₂⟩
    show (U.applyV τ).bind _ = _
    rw [hp₂, Option.bind_some, hl, hq₂]
  | _, .decl U _ r, hq, q, hu => by
    simp only [quietU, Bool.and_eq_true] at hq
    obtain ⟨p, hp, hu⟩ := Option.bind_eq_some_iff.1 (show (U.applyV σ).bind _ = some q from hu)
    obtain ⟨p₂, hp₂, hl, ha⟩ := upd_grow h U hq.1 hp
    obtain ⟨v, hv, hu⟩ := Option.bind_eq_some_iff.1 hu
    cases hu
    refine ⟨(p₂.1, p₂.2.push v), ?_, by rw [hl], ha⟩
    show (U.applyV τ).bind _ = _
    rw [hp₂, Option.bind_some, rhs_grow h r hq.2, hv]; rfl
  | _, .pop U hx, hq, q, hu => by
    obtain ⟨p, hp, hu⟩ := Option.bind_eq_some_iff.1 (show (U.applyV σ).bind _ = some q from hu)
    obtain ⟨p₂, hp₂, hl, ha⟩ := upd_grow h U hq hp
    cases hu
    refine ⟨(p₂.1, p₂.2.drop hx), ?_, by rw [hl], ha⟩
    show (U.applyV τ).bind _ = _
    rw [hp₂]; rfl
  | _, .drop U hx, hq, q, hu => by
    obtain ⟨p, hp, hu⟩ := Option.bind_eq_some_iff.1 (show (U.applyV σ).bind _ = some q from hu)
    obtain ⟨p₂, hp₂, hl, ha⟩ := upd_grow h U hq hp
    cases hu
    refine ⟨(p₂.1, p₂.2.thin hx), ?_, by rw [hl], ha⟩
    show (U.applyV τ).bind _ = _
    rw [hp₂]; rfl

theorem grow_refl (σ : State C Γ) : σ.GrowOf σ :=
  ⟨⟨List.prefix_refl _, σ.heap, ()⟩, Heap.Keeps.refl _, by
    show σ = { σ with env := TEnv.wk _ Γ σ.env }
    rw [TEnv.wk_self]⟩

/-- An update that neither reads nor writes memory lands from a grown heap too. -/
theorem lands_grow {σ : State C Γ} {U : Upd C Γ Δ} (hq : quietU U = true) {g : GlobT C σ.H}
    {σ' τ' : State C Δ} (hl : U.Lands σ g σ') (hg : σ'.GrowOf τ') :
    ∃ τ g₂, σ.GrowOf τ ∧ U.Lands τ g₂ τ' := by
  obtain ⟨ℓ, hu, hσ, hi⟩ := Upd.lands_iff_applyV.1 hl
  obtain ⟨k, hk, rfl⟩ := hg
  obtain ⟨q₀, -, -, st₀, n₀, w₀, h₀, -⟩ := upd_grow (grow_refl σ) U hq hu
  obtain ⟨st', H', hp', env', n', w', tx'⟩ := σ'
  have hs := hσ.trans h₀
  injection hs with e₁ e₂ e₃ e₄ e₅ e₆ e₇
  dsimp only at e₁ e₂ e₃ e₅ e₆ e₇ hk k
  subst e₂
  cases e₃
  have hG : σ.GrowOf (σ.adopt k).1 := ⟨k, hk, rfl⟩
  obtain ⟨q₂, hq₂, hl₂, st, n, w, h₁, h₂⟩ := upd_grow hG U hq hu
  refine ⟨_, q₂.1, hG, Upd.lands_iff_applyV.2 ⟨ℓ, hq₂.trans (congrArg some (Prod.ext rfl hl₂)), ?_,
    fun i => ?_⟩⟩
  · rw [h₂]
    have hs := hσ.trans h₁
    injection hs with f₁ _ _ _ f₅ f₆ _
    dsimp only at f₁ f₅ f₆
    subst f₁ f₅ f₆ e₇
    rfl
  · exact (congrFun (congrFun (State.locV_adopt (Γ := Δ) _ k) _) i).trans (hi i)

theorem denote_grow {σ τ : State C Γ} (h : σ.GrowOf τ) : {s : Srt} → (t : Tm C Γ s) →
    quietT t = true → t.denote σ = t.denote τ
  | _, .pvV i, _ | _, .pvZ i, _ => congrArg some (grow_getV h i).symm
  | _, .pvP i, _ => by rw [Tm.denote_pvP, Tm.denote_pvP, grow_getV h i]
  | _, .pvS i, _ => congrArg Storage.obs (grow_getV h i).symm
  | _, .pvI _, _ => rfl
  | _, .netOf i a, hq => by
    have hi : (TEnv.get i τ.env : Ledger) = TEnv.get i σ.env := grow_getV h i
    simp only [Tm.denote, denote_grow h a hq, hi]
  | _, .app0 o, _ =>
    o.denote_congrP (grow_rest h) (.inl (by obtain ⟨g, _, rfl⟩ := h; rfl))
  | _, .app1 o x, hq => by
    simp only [Tm.denote, denote_grow h x hq]
    exact o.denote_congrP (grow_rest h) (.inl (by obtain ⟨g, _, rfl⟩ := h; rfl)) _
  | _, .app2 o x y, hq => by
    simp only [quietT, Bool.and_eq_true] at hq
    simp only [Tm.denote, denote_grow h x hq.1, denote_grow h y hq.2]
    exact o.denote_congrP (grow_rest h) (eval_grow h x hq.1) (eval_grow h y hq.2) _ _
  | _, .app3 o x y z, hq => by
    simp only [quietT, Bool.and_eq_true] at hq
    simp only [Tm.denote, denote_grow h x hq.1.1, denote_grow h y hq.1.2, denote_grow h z hq.2]

theorem cond_grow : {Γ : Ctx} → {σ τ : State C Γ} → σ.GrowOf τ → (a : Fml C Γ) →
    quietA a = true → (holds σ a ↔ holds τ a)
  | _, _, _, _, .tt, _ => Iff.rfl
  | _, _, _, h, .eq a b, hq => by
    simp only [quietA, Bool.and_eq_true] at hq
    rw [holds_eq, holds_eq, denote_grow h a hq.1, denote_grow h b hq.2]
  | _, _, _, h, .not φ, hq => not_congr (cond_grow h φ hq)
  | _, _, _, h, .and φ ψ, hq => by
    simp only [quietA, Bool.and_eq_true] at hq
    exact and_congr (cond_grow h φ hq.1) (cond_grow h ψ hq.2)
  | _, _, _, h, .imp φ ψ, hq => by
    simp only [quietA, Bool.and_eq_true] at hq
    exact imp_congr (cond_grow h φ hq.1) (cond_grow h ψ hq.2)
  | _, σ, _, ⟨g, hk, rfl⟩, .all _ p φ, hq => forall_congr' fun v =>
    cond_grow (σ := σ.push (t := .val p) v) (τ := (σ.adopt g).1.push (t := .val p) v)
      ⟨g, hk, rfl⟩ φ hq

/-- If `φ` in every state with a grown heap gives `ψ`, so it does behind
hypotheses that neither read nor write memory. -/
theorem wrap_grow : {Γ : Ctx} → (H : Hyps C [] Γ) → quietH H = true → (φ ψ : Fml C Γ) →
    (∀ σ, (∀ τ, State.GrowOf σ τ → holds τ φ) → holds σ ψ) →
    ∀ σ, (∀ τ, State.GrowOf σ τ → holds τ (H.wrap φ)) → holds σ (H.wrap ψ)
  | _, .nil, _, _, _, h => h
  | _, .pre H a, hq, φ, ψ, h => by
    simp only [quietH, Bool.and_eq_true] at hq
    exact wrap_grow H hq.1 (.imp a φ) (.imp a ψ) fun σ hφ ha =>
      h σ fun τ hτ => hφ τ hτ ((cond_grow hτ a hq.2).1 ha)
  | _, .upd H m U, hq, φ, ψ, h => by
    simp only [quietH, Bool.and_eq_true] at hq
    exact wrap_grow H hq.1 (.upd m U φ) (.upd m U ψ) fun σ hφ =>
      Upd.afterT_introX (fun he => Upd.afterT.of_none (hφ σ (grow_refl σ)) he)
        fun g σ' hl => h σ' fun τ' hτ' => by
          obtain ⟨τ, g₂, hG, hL⟩ := lands_grow hq.2 hl hτ'
          exact Upd.afterT.of_lands (hφ τ hG) hL
  | _, .all H x p, hq, φ, ψ, h =>
    wrap_grow H hq (.all x p φ) (.all x p ψ) fun σ hφ v => h _ fun τ hτ => by
      obtain ⟨g, hk, rfl⟩ := hτ
      exact hφ (σ.adopt g).1 ⟨g, hk, rfl⟩ v
  | _, .bind H m x t, hq, φ, ψ, h =>
    wrap_grow H hq (.bind m x t φ) (.bind m x t ψ) fun σ hφ v => h _ fun τ hτ => by
      obtain ⟨g, hk, rfl⟩ := hτ
      exact hφ (σ.adopt g).1 ⟨g, hk, rfl⟩ (LTy.TDenote.wk g.ext t v)

/-- To prove `{grow} φ` behind such hypotheses, prove `φ`. -/
theorem grow_valid {H : Hyps C [] Γ} {φ : Fml C Γ} (h : Fml.Valid (H.wrap φ))
    (hq : quietH H = true) : Fml.Valid (H.wrap (.grow φ)) := fun σ =>
  wrap_grow H hq φ (.grow φ) (fun _ hφ g hk => hφ _ ⟨g, hk, rfl⟩) σ fun τ _ => h τ

/-! ## The tactic -/

/-- `holds_callGrown` behind hypotheses, its side conditions decided. -/
theorem callGrown_valid {H : Hyps C [] Γ} {f : Name} {args : Args C Γ ps} {p : PrimTy} {r : Var}
    {j : Idx Γ (.val p)} {body : Prog C (.val p :: ps) Γf} {ω : Prog C Γ Γ₂}
    {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀} {ens : Fml C (.val p :: ps)}
    (hc : ∀ (σ : State C ps) (o), Prog.run (σ.push (t := .val p) (PrimTy.dflt p)) body = .ok o →
      holds (o.st.drop body.ext) ens)
    (h : Fml.Valid (H.wrap (callGrown args p r j ens ω κ φ)))
    (hp : body.asserts = false) (hμ : Prog.withinW .view body = true)
    (hw : writesRets 1 body = true) (hpm : Ctx.memFree ps = true) :
    Fml.Valid (H.wrap (.modal .box (.cons (.call f args (.val p r (some j)) body) ω) κ φ)) :=
  fun σ => H.wrap_mono (fun _ => holds_callGrown hc hp hμ hw hpm) σ (h σ)

section Tactic
open Lean Elab Tactic Meta

/-- The goal's hypotheses and what they lead to, a folded `H.wrap φ` read too. -/
def peelGoal : TacticM (Expr × Expr) := do
  let some (C, φ) ← Symex.validGoal? (← getMainGoal) | throwError "expected a goal `⊨ᶠ φ`"
  let start := if φ.isAppOfArity ``Hyps.wrap 5 then (φ.getArg! 3, φ.getArg! 2, φ.getArg! 4)
    else (mkApp2 (mkConst ``Hyps.nil) C (ctxE []), ctxE [], φ)
  let (H, _, χ) ← Contract.peel C start.1 start.2.1 start.2.2
  return (H, χ)

/-- Drop the reverting branches in front of the goal's modality. -/
partial def dropReverts : TacticM Unit := withMainContext do
  let (H, χ) ← peelGoal
  unless χ.isAppOf ``Fml.and do return
  let (H', _, _) ← Contract.peel (χ.getArg! 0) H (χ.getArg! 1) (χ.getArg! 2)
  let HS ← Term.exprToSyntax H
  let HS' ← Term.exprToSyntax H'
  evalTactic (← `(tactic| refine valid_wrap_and (H := $HS)
    (Hyps.wrap_valid $HS' (φ := .tt) rfl fun _ => trivial) ?_))
  dropReverts

/-- `n` steps of the strategy on `⊨ᶠ φ`. -/
def steps (n : Nat) : TacticM Unit := do
  replaceMainGoal [← Symex.applyValid "sol_call" (← getMainGoal)
    (mkApp2 (mkConst ``symexS_valid) (← mkFreshExprMVar (mkConst ``Contract)) (toExpr n))]

/-- The hypotheses in front of the innermost `{grow}`. -/
partial def beforeGrow (H : Expr) : MetaM Expr := do
  if H.isAppOf ``Hyps.grow then return H.appArg!
  let some H' := H.getAppArgs.find? (·.getAppFn.constName?.any (`Solidity.Hyps).isPrefixOf)
    | throwError "no grown heap in the hypotheses"
  beforeGrow H'

/-- `sol_call n k ens`: walk `n` steps to a call, drop the branches that
reverted on the way, read the call by `callGrown_valid` (`k` steps bind its
parameters) and drop the grown heap (`grow_valid`).  Goals: `hc`, the contract
`ens`, and `post`, a sequent. -/
elab "sol_call " n:num ppSpace k:num ppSpace e:term:max : tactic => withMainContext do
  steps n.getNat
  dropReverts
  let HS ← Term.exprToSyntax (← peelGoal).1
  evalTactic (← `(tactic| refine callGrown_valid (H := $HS) (ens := $e) ?hc ?post
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rfl)))
  let [hc, post] ← getUnsolvedGoals | throwError "sol_call: expected two goals"
  setGoals [post]
  steps k.getNat
  let HS ← Term.exprToSyntax (← beforeGrow (← peelGoal).1)
  evalTactic (← `(tactic| refine grow_valid (H := $HS) ?_ (by decide +kernel)))
  let HS ← Term.exprToSyntax (← peelGoal).1
  evalTactic (← `(tactic| refine Proves.sound (R := .all) (H := $HS) ?_))
  let [post] ← getUnsolvedGoals | throwError "sol_call: expected one goal"
  post.setTag `post
  setGoals [hc, post]
end Tactic

/--
info: 'Solidity.Examples.Stress.HashedTimelock.GrownCall.holds_callGrown' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms holds_callGrown
/--
info: 'Solidity.Examples.Stress.HashedTimelock.GrownCall.grow_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms grow_valid

end Solidity.Examples.Stress.HashedTimelock.GrownCall
