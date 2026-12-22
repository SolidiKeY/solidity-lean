import Solidity.Calculus.CallFrames.ReadsStmts

/-!
# A checked callee reads its location set only

Dafny's `reads` for a function: `reads R body` (`CallFrames/Check.lean`) says
the callee writes nothing and reads the locations `R` only.  Then its run is
the same from any two storages that agree on `R` (`reads_sound`): it halts
the same way or returns the same values.  An effectful callee whose
`assignable` set shares no storage with `R` leaves such a storage
(`AgreeOn.ofFrame`), so `getOwner()` returns after `deposit(v);` what it
returned before (`reads_framed`).
-/

namespace Solidity.CallFrames

open Semantics (Selector lookupBy structDef)

variable {C : Contract} {ps : Ctx}

section Progs

variable {σ₀ : State C ps} {R : List (Sym C ps)} {st' : Storage C}

mutual

/-- **A statement checked against `reads R`** runs the same from a storage
that agrees on `R`. -/
theorem Stmt.reads_run : {Γ Γ' : Ctx} → (s : Stmt C Γ Γ') → {α : AbsEnv C ps Γ} →
    {β : AbsEnv C ps Γ'} → Stmt.flow [] (some R) s α = some β → {σ : State C Γ} → Sync σ₀ σ →
    Agree σ₀ Γ α σ.env → AgreeOn (shapesOf σ₀ R) σ.storage st' →
    s.run (σ.withStorage st') = (s.run σ).map (swap st')
  | _, _, .assignLocal i r, α, β, hf, σ, hs, ha, hr => by
    obtain ⟨hc, _⟩ := check_some hf
    change TRun.assignLocal i r (σ.withStorage st') = (TRun.assignLocal i r σ).map _
    simp only [TRun.assignLocal, readsV_sound hs ha hr r hc]
    cases r.evalT σ <;> rfl
  | _, _, .declLocal p _ init, α, β, hf, σ, hs, ha, hr => by
    change TRun.declLocal p init (σ.withStorage st') = (TRun.declLocal p init σ).map _
    cases init with
    | none => rfl
    | some e =>
      obtain ⟨hc, _⟩ := check_some hf
      simp only [TRun.declLocal, readsV_sound hs ha hr e hc]
      cases e.evalT σ <;> rfl
  | _, _, .rebind i r, α, β, hf, σ, hs, ha, hr => by
    change TRun.rebind i r (σ.withStorage st') = (TRun.rebind i r σ).map _
    obtain ⟨y, hy, _⟩ := Option.map_eq_some_iff.1
      (show (flowRhs [] (some R) α r).map _ = some β from hf)
    cases r with
    | path p =>
      obtain ⟨hc, _⟩ := check_some hy
      simp only [TRun.rebind, ARhs.evalT, readsP_sound hs ha hr p hc]
      cases p.resolveT σ <;> rfl
    | push b _ => obtain ⟨hc, _⟩ := check_some hy; exact (no_write hc).elim
  | _, _, .declStorage T _ init, α, β, hf, σ, hs, ha, hr =>
    declStorage_swap hs ha hr T _ init hf
  | _, _, .opAssign op _ _ l r, α, β, hf, σ, hs, ha, hr =>
    opAssign_swap hs ha hr op l r hf
  | _, _, .incDec op _ l, α, β, hf, σ, hs, ha, hr => by
    change TRun.incDec op l (σ.withStorage st') = (TRun.incDec op l σ).map _
    simp only [TRun.incDec, bump_swap op l hf]
    cases l.bumpT σ op <;> rfl
  | _, _, .assignIncDec i op _ l _, α, β, hf, σ, hs, ha, hr => by
    change TRun.assignIncDec i op l (σ.withStorage st') = (TRun.assignIncDec i op l σ).map _
    obtain ⟨γ, hg, _⟩ := Option.map_eq_some_iff.1 (show (flowO [] α l).map _ = some β from hf)
    simp only [TRun.assignIncDec, bump_swap op l hg]
    cases l.bumpT σ op <;> rfl
  | _, _, .ite c thn els, α, β, hf, σ, hs, ha, hr => by
    obtain ⟨hc, hf⟩ := check_some hf
    obtain ⟨β₁, h₁, hf⟩ := Option.bind_eq_some_iff.1 hf
    obtain ⟨β₂, h₂, _⟩ := Option.map_eq_some_iff.1 hf
    change TRun.ite c thn.ext thn.runR els.ext els.runR (σ.withStorage st') =
      (TRun.ite c thn.ext thn.runR els.ext els.runR σ).map _
    simp only [TRun.ite, readsV_sound hs ha hr c hc]
    cases c.evalT σ with
    | error => rfl
    | ok v =>
      simp only [ok_bind]
      split
      · rw [show thn.runR (σ.withStorage st') = _ from Prog.reads_run thn h₁ hs ha hr]
        show _ = Except.map _ (Except.map _ (Prog.run σ thn))
        cases Prog.run σ thn <;> rfl
      · rw [show els.runR (σ.withStorage st') = _ from Prog.reads_run els h₂ hs ha hr]
        show _ = Except.map _ (Except.map _ (Prog.run σ els))
        cases Prog.run σ els <;> rfl
  | _, _, .require c, α, β, hf, σ, hs, ha, hr => by
    obtain ⟨hc, _⟩ := check_some hf
    change TRun.require c (σ.withStorage st') = (TRun.require c σ).map _
    simp only [TRun.require, readsV_sound hs ha hr c hc]
    cases c.evalT σ with
    | error => rfl
    | ok v => simp only [ok_bind]; split <;> rfl
  | _, _, .assert c, α, β, hf, σ, hs, ha, hr => by
    obtain ⟨hc, _⟩ := check_some hf
    change TRun.assert c (σ.withStorage st') = (TRun.assert c σ).map _
    simp only [TRun.assert, readsV_sound hs ha hr c hc]
    cases c.evalT σ with
    | error => rfl
    | ok v => simp only [ok_bind]; split <;> rfl
  | _, _, .revert, _, _, _, _, _, _, _ | _, _, .assumeFalse, _, _, _, _, _, _, _ => rfl
  | _, _, .call _ args ret body, α, β, hf, σ, hs, ha, hr => by
    obtain ⟨hc, hf⟩ := check_some hf
    rw [Bool.and_eq_true] at hc
    obtain ⟨β', hb, _⟩ := Option.map_eq_some_iff.1 hf
    exact call_swap hs ha hr args ret body hc.1 hc.2 (Prog.reads_run body hb)
  | _, _, .callRec _ _ args ret body, α, β, hf, σ, hs, ha, hr => by
    obtain ⟨hc, hf⟩ := check_some hf
    rw [Bool.and_eq_true] at hc
    obtain ⟨β', hb, _⟩ := Option.map_eq_some_iff.1 hf
    exact call_swap hs ha hr args ret (body ()) hc.1 hc.2 (Prog.reads_run (body ()) hb)
  | Γ, _, .loop _ c body, α, β, hf, σ, hs, ha, hr =>
    loop_swap hs ha hr _ c body (Prog.reads_run body) hf
  | _, _, .block body, α, β, hf, σ, hs, ha, hr => by
    obtain ⟨β', hb, _⟩ := Option.map_eq_some_iff.1 hf
    change (body.runR (σ.withStorage st')).map _ = ((Prog.run σ body).map _).map _
    rw [show body.runR (σ.withStorage st') = _ from Prog.reads_run body hb hs ha hr]
    cases Prog.run σ body <;> rfl
  | _, _, .assign l r, _, _, hf, _, _, _, _ => by
    obtain ⟨hc, _⟩ := check_some hf; exact (no_write hc).elim
  | _, _, .delete l, _, _, hf, _, _, _, _ => by
    obtain ⟨hc, _⟩ := check_some hf; exact (no_write hc).elim
  | _, _, .assignLocalPush i b, _, _, hf, _, _, _, _ => by
    obtain ⟨hc, _⟩ := check_some hf; exact (no_write hc).elim
  | _, _, .push b _ _, _, _, hf, _, _, _, _ => by
    obtain ⟨hc, _⟩ := check_some hf; exact (no_write hc).elim
  | _, _, .pop b, _, _, hf, _, _, _, _ => by
    obtain ⟨hc, _⟩ := check_some hf; exact (no_write hc).elim
  | _, _, .pushOpAssign .., _, _, hf, _, _, _, _ => by
    obtain ⟨hc, _⟩ := check_some hf; exact (no_write hc).elim
  | _, _, .pushIncDec .., _, _, hf, _, _, _, _ => by
    obtain ⟨hc, _⟩ := check_some hf; exact (no_write hc).elim
  | _, _, .revertData _, _, _, hf, _, _, _, _ => by cases hf
  | _, _, .transfer .., _, _, hf, _, _, _, _ | _, _, .send .., _, _, hf, _, _, _, _
  | _, _, .declMem .., _, _, hf, _, _, _, _ | _, _, .rebindMem .., _, _, hf, _, _, _, _
  | _, _, .assignFromMem .., _, _, hf, _, _, _, _
  | _, _, .assignMem .., _, _, hf, _, _, _, _
  | _, _, .deleteMem .., _, _, hf, _, _, _, _ | _, _, .assignNew .., _, _, hf, _, _, _, _
  | _, _, .tryCall .., _, _, hf, _, _, _, _ | _, _, .callReceiver .., _, _, hf, _, _, _, _
  | _, _, .callReceiverPush .., _, _, hf, _, _, _, _
  | _, _, .catchData .., _, _, hf, _, _, _, _ => by cases hf
where
  bump_swap {Γ : Ctx} {α β : AbsEnv C ps Γ} {σ : State C Γ} (op : IncDec) {p : PrimTy}
      (l : OpLoc C Γ p) (hf : flowO [] α l = some β) :
      l.bumpT (σ.withStorage st') op = (l.bumpT σ op).map fun x => (swap st' x.1, x.2) := by
    cases l with
    | «local» i =>
      simp only [OpLoc.bumpT]
      show (TRes.ofOpt (Solidity.bumpT op _ (PrimTy.key (TEnv.get i σ.env))) >>= _) = _
      cases Solidity.bumpT op _ (PrimTy.key (TEnv.get i σ.env)) <;> rfl
    | root | field | index =>
      unfold flowO at hf
      obtain ⟨hc, _⟩ := check_some hf; exact (no_write hc).elim
    | mfield | mindex => cases hf

theorem Prog.reads_run : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → {α : AbsEnv C ps Γ} →
    {β : AbsEnv C ps Γ'} → Prog.flow [] (some R) P α = some β → {σ : State C Γ} → Sync σ₀ σ →
    Agree σ₀ Γ α σ.env → AgreeOn (shapesOf σ₀ R) σ.storage st' →
    Prog.run (σ.withStorage st') P = (Prog.run σ P).map (swap st')
  | _, _, .nil, _, _, _, _, _, _, _ => rfl
  | _, _, .cons s P, α, β, hf, σ, hs, ha, hr => by
    obtain ⟨γ, hg, hf⟩ := Option.bind_eq_some_iff.1 hf
    change TRun.seq s.runR P.runR (σ.withStorage st') = (TRun.seq s.runR P.runR σ).map _
    unfold TRun.seq
    rw [show s.runR (σ.withStorage st') = _ from Stmt.reads_run s hg hs ha hr]
    change _ = Except.map _ (match Stmt.run σ s with
      | .ok o => (P.runR o.st).map _
      | .error e => .error e)
    cases h₁ : Stmt.run σ s with
    | error => rfl
    | ok o =>
      obtain ⟨hk, hag⟩ := Stmt.flow_sound s hg hs ha h₁
      show (P.runR (o.st.withStorage st')).map _ = ((Prog.run o.st P).map _).map _
      rw [show P.runR (o.st.withStorage st') = _ from
        Prog.reads_run P hf (hk.sync hs) hag (hr.keep hk.storage)]
      cases Prog.run o.st P <;> rfl

end

end Progs

/-- **A callee checked against `reads R` depends on `R` only**: entered from a
storage that agrees on `R` it starts the same but for the storage, and then it
runs the same, halting the same way or leaving the same locals, its return
values among them.  `function getOwner() reads owner;` returns the same
whatever `balances` holds. -/
theorem reads_sound {R : LocSet C ps} {rs Γf Γ Γ' : Ctx} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} (hc : reads R body = true) (hm : ret.noMem = true)
    (σ : State C ps) {st' : Storage C} (h : AgreeOn (R.shapes σ) σ.storage st') :
    ret.enterT (σ.withStorage st') = swap st' (ret.enterT σ) ∧
      Prog.run ((ret.enterT σ).st.withStorage st') body =
        (Prog.run (ret.enterT σ).st body).map (swap st') := by
  obtain ⟨β, hf⟩ := Option.isSome_iff_exists.1 hc
  obtain ⟨hk, hag⟩ := enterT_sound (σ₀ := σ) ret hm σ []
  exact ⟨enterT_swap ret hm σ,
    Prog.reads_run body hf (hk.sync ⟨rfl, rfl⟩) (hag (Agree.self σ)) (h.keep hk.storage)⟩

/-- **A call framed by `S` keeps what a function disjoint from it returns**:
`getOwner()` after `deposit(v);`, framed by `balances[*]`. -/
theorem reads_framed {R : LocSet C ps} {rs Γf Γ Γ' : Ctx} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} (hc : reads R body = true) (hm : ret.noMem = true)
    (σ : State C ps) {S : List Shape} {st' : Storage C} (hd : DisjointShapes S (R.shapes σ))
    (h : FramedBy S σ.storage st') :
    ret.enterT (σ.withStorage st') = swap st' (ret.enterT σ) ∧
      Prog.run ((ret.enterT σ).st.withStorage st') body =
        (Prog.run (ret.enterT σ).st body).map (swap st') :=
  reads_sound hc hm σ (.ofFrame hd h)

end Solidity.CallFrames
