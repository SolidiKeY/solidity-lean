import Solidity.Examples.Stress.SignatureMultisig.Digest

/-!
# `execute` runs only what the owners signed
-/

namespace Solidity.SignatureMultisig
noncomputable section
set_option maxRecDepth 20000

abbrev Γpaid : Ctx := B :: B :: B :: U :: U :: U :: U :: B :: U :: U :: U :: Γexec
abbrev v8 {Γ : Ctx} {a b c d e f g h : LTy} {t} : Idx (a :: b :: c :: d :: e :: f :: g :: h :: t :: Γ) t := .there v7
abbrev Bl : LTy := .val .bool

/-- The program returns only in the storage it started in. -/
def KeepsStore {C : Contract} {Γ Δ : Ctx} (P : Prog C Γ Δ) : Prop :=
  ∀ (σ : State C Γ) (o : Out C σ.H Δ), Prog.run σ P = .ok o → o.st.storage = σ.storage

theorem try_store {C : Contract} {Γ Γ₁ Γ₂ Γ₃ Γ₄ ps Γf : Ctx} {c : ExtCall C Γ}
    {ok : Prog C Γ Γ₁} {err : Prog C Γ Γ₂} {pnc : Prog C Γ Γ₃} {oth : Prog C Γ Γ₄} {sargs : Args C Γ ps}
    {body : Prog C ps Γf} {self : Bool} (h₁ : KeepsStore ok) (h₂ : KeepsStore err) (h₃ : KeepsStore pnc)
    (h₄ : KeepsStore oth) (hb : KeepsStore body) {σ : State C Γ} {o : Out C σ.H Γ}
    (h : Stmt.run σ (.tryCall c .nil ok err .none pnc oth sargs body self) = .ok o) : o.st.storage = σ.storage := by
  have fin : ∀ {Δ : Ctx} {P : Prog C Γ Δ} (_ : KeepsStore P) {x : Out C σ.H Δ → Out C σ.H Γ}
      (_ : ∀ q, (x q).st.storage = q.st.storage), (Prog.run σ P).map x = .ok o → o.st.storage = σ.storage := by
    intro Δ P hP x hx h
    obtain ⟨q, hq, rfl⟩ := tmap_ok_inv h
    exact (hx q).trans (hP _ _ hq)
  change TRun.tryCall c .nil ok.ext ok.runR err.ext err.runR .none pnc.ext pnc.runR oth.ext oth.runR sargs
    body.ext body.runR self σ = .ok o at h
  unfold TRun.tryCall at h
  split at h
  · cases h
  · split at h
    · split at h
      · rename_i o₁ hc
        obtain ⟨q, hq, rfl⟩ := tmap_ok_inv h
        obtain ⟨a, ha, hc⟩ := tbind_ok_inv hc
        obtain ⟨ob, hob, hc⟩ := tbind_ok_inv hc
        obtain rfl := Except.ok.inj hc
        exact (h₁ _ _ hq).trans (hb _ _ hob)
      · exact fin h₄ (fun _ => rfl) h
      · split at h
        · exact fin h₂ (fun _ => rfl) h
        · split at h
          · exact fin h₃ (fun _ => rfl) h
          · exact fin h₄ (fun _ => rfl) h
      · exact fin h₃ (fun _ => rfl) h
      · cases h
    · split at h
      · cases h
      · obtain ⟨r, hr, h⟩ := tbind_ok_inv h
        cases hr
        exact fin h₁ (fun _ => rfl) h
      · exact fin h₂ (fun _ => rfl) h
      · exact fin h₃ (fun _ => rfl) h
      all_goals first | cases h | exact fin h₄ (fun _ => rfl) h

theorem keeps_set {C : Contract} {Γ : Ctx} {p : PrimTy} {i : Idx Γ (.val p)} {e : Val C Γ p} :
    KeepsStore (.cons (.assignLocal i e) .nil) := fun σ o h => by
  obtain ⟨v, -, p, h, q⟩ := run_set h
  cases h; rw [q]; rfl
theorem keeps_nil {C : Contract} {Γ : Ctx} : KeepsStore (.nil : Prog C Γ Γ) := fun σ o h => by cases h; rfl

theorem exec_tail : ∃ (Γ₁ Γ₂ : Ctx) (T : Prog Port (Bl :: Bl :: Γpaid) Γ₁) (A : Prog Port (Bl :: Bl :: Γpaid) Γ₂)
    (r a : Val Port (Bl :: Bl :: Γpaid) .uint) (g : Bool), KeepsStore T ∧ ends A = true ∧
    (after 16 execBody).2 =
    .cons (.assign (.root "nonce" rfl) (.val (.binop (p := .uint) .addW rfl rfl (.simple (.local (.there (.there (.there v7)))))
      (.simple (.lit 1 (by decide : PrimTy.uint.inRange 1 = true))))))
    (.cons (.declLocal .bool (.fresh "se" 17) none)
    (.cons (.declLocal .bool (.fresh "se" 590) (some (.binop (p := .uint) .eqB rfl rfl
      (.simple (.local (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there v8)))))))))))) (.simple (.env .selfAddress rfl)))))
    (.cons (.ite (.simple (.local .here)) T (.cons (.send (.there .here) r a g) .nil))
    (.cons (.ite (.unop .not rfl rfl (.simple (.local (.there .here)))) A .nil)
    (.cons (.assign (.root "locked" rfl) (.val (.simple (.bool false)))) .nil))))) := 
  ⟨_, _, _, _, _, _, _, fun σ o h => by
    obtain ⟨o₁, h₁, o₂, h₂, q⟩ := run_cons_inv h
    cases h₂
    exact (congrArg (·.storage) q).trans (try_store keeps_set keeps_set keeps_set keeps_set keeps_nil h₁),
    rfl, rfl⟩
end
end Solidity.SignatureMultisig

namespace Solidity.SignatureMultisig
noncomputable section
set_option maxRecDepth 20000

theorem Reads.write {st st' : Storage Port} {p : PrimTy} {x : Name} {hx} {v : p.Denote}
    (h : st.write (SRef.ofRoot (C := Port) x hx) (.prim v) = some st') {q : PrimTy} {r : SRef Port (.prim q)}
    (hr : x ≠ r.root) {n : q.Denote} : Reads st' r n ↔ Reads st r n := by
  unfold Reads; rw [write_other h r hr]

theorem Reads.self {st st' : Storage Port} {p : PrimTy} {x : Name} {hx} {v : p.Denote}
    (h : st.write (SRef.ofRoot (C := Port) x hx) (.prim v) = some st') : Reads st' (SRef.ofRoot x hx) v :=
  ⟨.prim v, Storage.find_save_same (show st.save _ _ = _ from h), rfl⟩

/-- From the nonce's write to the end: the nonce is one more, whoever was paid. -/
theorem tail_nonce {σ : State Port Γpaid} {o : Out Port σ.H Γbody}
    (h : Prog.run σ (after 16 execBody).2 = .ok o) : ∃ m : PrimTy.uint.Denote,
      Reads o.st.storage (SRef.ofRoot (C := Port) "nonce" rfl) m ∧
      m.val = ((TEnv.get (.there (.there (.there v7))) σ.env : PrimTy.uint.Denote).val + 1) % 2 ^ 256 := by
  obtain ⟨_, _, T, A, r, a, g, hT, hA, e⟩ := exec_tail
  rw [e] at h
  obtain ⟨m, st, hm, hst, p₁, h, q₁⟩ := run_store h
  obtain ⟨p₂, h, q₂⟩ := run_none h
  obtain ⟨b, hb, p₃, h, q₃⟩ := run_val h
  obtain ⟨p₄, h₄, p₅, h, q₅⟩ := run_cons_inv h
  have hs : p₄.st.storage = st := by
    obtain ⟨c, hc, h₄⟩ := tbind_ok_inv (show TRun.ite _ T.ext T.runR _ _ _ = _ from h₄)
    cases c with
    | true =>
      obtain ⟨q, hq, rfl⟩ := tmap_ok_inv h₄
      exact hT _ q hq
    | false =>
      obtain ⟨q, hq, rfl⟩ := tmap_ok_inv h₄
      obtain ⟨o₁, h₁, o₂, h₂, q'⟩ := run_cons_inv (show Prog.run _ (.cons (.send _ r a g) .nil) = .ok q from hq)
      cases h₂
      obtain ⟨x, hx, h₁⟩ := tbind_ok_inv (show TRun.send _ r a _ = _ from h₁)
      obtain ⟨y, hy, h₁⟩ := tbind_ok_inv h₁
      cases h₁
      exact congrArg (·.storage) q'
  obtain ⟨-, p₆, h, q₆⟩ := run_guard hA h
  obtain ⟨b, st', hb, hst', p₇, h, q₇⟩ := run_store h
  cases h
  refine ⟨m, ?_, inc_inv hm⟩
  rw [q₁.trans (q₂.trans (q₃.trans (q₅.trans (q₆.trans q₇))))]
  refine (Reads.write hst' (by decide)).2 ?_
  rw [hs]
  exact Reads.self hst

theorem Approved.unlocked {st st' : Storage Port} {b : PrimTy.bool.Denote}
    (h : st.write (SRef.ofRoot (C := Port) "locked" rfl) (.prim b) = some st') {d v r s l}
    (ha : Approved st' d v r s l) : Approved st d v r s l := by
  obtain ⟨⟨t, ht, hl⟩, h₁, h₂, h₃, h₄, h₅, h₆⟩ := ha
  refine ⟨⟨t, (Reads.write h (by decide)).1 ht, hl⟩, h₁, h₂, h₃, h₄, fun a hm => ⟨(h₅ a hm).1, ?_⟩, h₆⟩
  exact (Reads.write (q := .bool) h (by exact (by decide : ("locked" : Name) ≠ "isOwner"))).1 (h₅ a hm).2

theorem body_signed {σ : State Port Γexec} {o : Out Port σ.H Γbody} (h : Prog.run σ execBody = .ok o)
    {vs rs ss data : List Int} (hv : Arr σ v2 vs) (hr : Arr σ (.there .here) rs) (hs : Arr σ .here ss) (hd : Arr σ v4 data) :
    ∃ (n d m : PrimTy.uint.Denote) (st : Storage Port) (signers : List PrimTy.uint.Denote),
      Reads (p := .bool) σ.storage (SRef.ofRoot (C := Port) "locked" rfl) false ∧
      σ.tx.timestamp.val ≤ (TEnv.get v3 σ.env : PrimTy.uint.Denote).val ∧
      Reads (p := .uint) σ.storage (SRef.ofRoot (C := Port) "nonce" rfl) n ∧
      σ.storage.write (SRef.ofRoot (C := Port) "locked" rfl) (.prim (p := .bool) true) = some st ∧
      IsDigest st σ.tx (TEnv.get (.there v5) σ.env) (TEnv.get v5 σ.env) data n (TEnv.get v3 σ.env) d ∧
      Approved σ.storage d.val vs rs ss signers ∧
      Reads (p := .uint) o.st.storage (SRef.ofRoot (C := Port) "nonce" rfl) m ∧ m.val = (n.val + 1) % 2 ^ 256 := by
  obtain ⟨st, n, rd, hst, hl, ht, hn, hrd, o₁, h₁, q₁⟩ := exec_enter h
  rw [exec_mid] at h₁
  obtain ⟨rd', hrd', hd⟩ := hd
  obtain rfl : rd = rd' := Option.some.inj (hrd.symm.trans hrd')
  obtain ⟨ω, ⟨ob, hob, hdig⟩, hωs, hωv, hωa, o₂, h₂, q₂⟩ := digest_call digest_fresh h₁
  have dig := digest_of (τ := digestParams (atDigest σ st n rd)) hob ⟨rd, rfl, hd⟩
  rw [← hdig] at dig
  obtain ⟨⟨signers, happ⟩, ω', hω's, hω'v, o₃, h₃, q₃⟩ := check_call h₂
    (hωa _ _ (show Arr (atDigest σ st n rd) (.there (.there v7)) vs from hv))
    (hωa _ _ (show Arr (atDigest σ st n rd) (.there v7) rs from hr))
    (hωa _ _ (show Arr (atDigest σ st n rd) v7 ss from hs))
  obtain ⟨m, hm, hmn⟩ := tail_nonce h₃
  rw [hωs] at happ
  refine ⟨n, TEnv.get .here ω.env, m, st, signers, hl, ht, (Reads.write hst (by decide)).1 hn, hst, dig, happ.unlocked hst, ?_, ?_⟩
  · rw [q₁.trans (q₂.trans q₃)]; exact hm
  · rw [hmn]
    have : TEnv.get (.there (.there (.there v7))) ω'.env = n :=
      (hω'v (.there v5)).trans (hωv v5)
    rw [this]
end
end Solidity.SignatureMultisig

namespace Solidity.SignatureMultisig
noncomputable section
set_option maxRecDepth 20000

theorem args_exec {τ : State Port (B :: B :: B :: U :: B :: U :: U :: Γexec)} {a} (ha : Args.evalT τ
      (((((((Args.nil.snoc .uint (.fresh "se" 8) (.simple (.local (.there v5)))).snoc
      .uint (.fresh "se" 9) (.simple (.local v5))).snocMemory bytesR (.fresh "mv" 10) (.var v4 rfl)).snoc
      .uint (.fresh "se" 11) (.simple (.local v3))).snocMemory bytesR (.fresh "mv" 12) (.var v2 rfl)).snocMemory
      bytesR (.fresh "mv" 13) (.var (.there .here) rfl)).snocMemory bytesR (.fresh "mv" 14) (.var .here rfl)) = .ok a) :
    a = (TEnv.get .here τ.env, TEnv.get (.there .here) τ.env, TEnv.get v2 τ.env, TEnv.get v3 τ.env,
      TEnv.get v4 τ.env, TEnv.get v5 τ.env, TEnv.get (.there v5) τ.env, ()) := by
  obtain ⟨a₁, r₁, h₁, e₁, rfl⟩ := snoc_mem ha
  obtain ⟨a₂, r₂, h₂, e₂, rfl⟩ := snoc_mem h₁
  obtain ⟨a₃, r₃, h₃, e₃, rfl⟩ := snoc_mem h₂
  obtain ⟨a₄, h₄, rfl⟩ := snoc_val h₃
  obtain ⟨a₅, r₅, h₅, e₅, rfl⟩ := snoc_mem h₄
  obtain ⟨a₆, h₆, rfl⟩ := snoc_val h₅
  obtain ⟨a₇, h₇, rfl⟩ := snoc_val h₆
  rw [e₁, e₂, e₃, e₅]; rfl

abbrev execEnv (σ : State Port Γexec) : TEnv Port σ.H Γexec :=
  (TEnv.get .here σ.env, TEnv.get (.there .here) σ.env, TEnv.get v2 σ.env, TEnv.get v3 σ.env,
    TEnv.get v4 σ.env, TEnv.get v5 σ.env, TEnv.get (.there v5) σ.env, ())
abbrev execParams (σ : State Port Γexec) : State Port Γexec := σ.withEnv (execEnv σ)

theorem outer_params {σ : State Port Γexec} {rs rr rv rd : HRef σ.H bytesR}
    (hs : TEnv.get .here σ.env = some rs) (hr : TEnv.get (.there .here) σ.env = some rr)
    (hv : TEnv.get v2 σ.env = some rv) (hd : TEnv.get v4 σ.env = some rd) :
    execEnv σ = (some rs, some rr, some rv, TEnv.get v3 σ.env, some rd,
      TEnv.get v5 σ.env, TEnv.get (.there v5) σ.env, ()) := by
  unfold execEnv; rw [hs, hr, hv, hd]

/-- The public wrapper copies its parameters and runs the body, whatever the body `Q` is. -/
theorem outer_run {Δ : Ctx} {Q : Prog Port Γexec Δ} {σ : State Port Γexec}
    {o : Out Port σ.H (B :: B :: B :: U :: B :: U :: U :: Γexec)}
    (h : Prog.run σ (.cons (.declLocal .uint (.fresh "se" 1) (some (.simple (.local (.there v5)))))
    (.cons (.declLocal .uint (.fresh "se" 2) (some (.simple (.local (.there v5)))))
    (.cons (.declMem bytesR (.fresh "mv" 3) (some (.alias (.var (.there v5) rfl))) rfl rfl)
    (.cons (.declLocal .uint (.fresh "se" 4) (some (.simple (.local (.there v5)))))
    (.cons (.declMem bytesR (.fresh "mv" 5) (some (.alias (.var (.there v5) rfl))) rfl rfl)
    (.cons (.declMem bytesR (.fresh "mv" 6) (some (.alias (.var (.there v5) rfl))) rfl rfl)
    (.cons (.declMem bytesR (.fresh "mv" 7) (some (.alias (.var (.there v5) rfl))) rfl rfl)
    (.cons (.call "execute" (((((((Args.nil.snoc .uint (.fresh "se" 8) (.simple (.local (.there v5)))).snoc
      .uint (.fresh "se" 9) (.simple (.local v5))).snocMemory bytesR (.fresh "mv" 10) (.var v4 rfl)).snoc
      .uint (.fresh "se" 11) (.simple (.local v3))).snocMemory bytesR (.fresh "mv" 12) (.var v2 rfl)).snocMemory
      bytesR (.fresh "mv" 13) (.var (.there .here) rfl)).snocMemory bytesR (.fresh "mv" 14) (.var .here rfl)) .none Q)
    .nil)))))))) = .ok o) :
    (∃ rs rr rv rd, TEnv.get .here σ.env = some rs ∧ TEnv.get (.there .here) σ.env = some rr ∧
      TEnv.get v2 σ.env = some rv ∧ TEnv.get v4 σ.env = some rd) ∧
    ∃ ob : Out Port σ.H Δ, Prog.run (σ.withEnv (execEnv σ)) Q = .ok ob ∧ o.st.storage = ob.st.storage := by
  obtain ⟨p₁, h, q₁⟩ := run_copy h
  obtain ⟨p₂, h, q₂⟩ := run_copy h
  obtain ⟨rd, hrd, p₃, h, q₃⟩ := run_alias h
  obtain ⟨p₄, h, q₄⟩ := run_copy h
  obtain ⟨rv, hrv, p₅, h, q₅⟩ := run_alias h
  obtain ⟨rr, hrr, p₆, h, q₆⟩ := run_alias h
  obtain ⟨rs, hrs, p₇, h, q₇⟩ := run_alias h
  obtain ⟨a, ha, ob, hob, o', h, q⟩ := run_call h
  obtain rfl := args_exec ha
  cases h
  refine ⟨⟨rs, rr, rv, rd, hrs, hrr, hrv, hrd⟩, ?_⟩
  rw [outer_params (σ := σ) hrs hrr hrv hrd]
  exact ⟨ob, hob, congrArg (·.storage) (q₁.trans (q₂.trans (q₃.trans (q₄.trans (q₅.trans (q₆.trans (q₇.trans q)))))))⟩

/-- `execute` succeeds only with `threshold` valid signatures by distinct owners over the digest of
its arguments and the current nonce; the nonce is then one more. -/
theorem execute_signed {σ : State Port Γexec} {o : Out Port σ.H (B :: B :: B :: U :: B :: U :: U :: Γexec)}
    (h : Prog.run σ SignatureMultisigPort.execute = .ok o) :
    ∃ (vs rs ss data : List Int) (n d m : PrimTy.uint.Denote) (st : Storage Port) (signers : List PrimTy.uint.Denote),
      Arr σ v2 vs ∧ Arr σ (.there .here) rs ∧ Arr σ .here ss ∧ Arr σ v4 data ∧
      Reads (p := .bool) σ.storage (SRef.ofRoot (C := Port) "locked" rfl) false ∧
      σ.tx.timestamp.val ≤ (TEnv.get v3 σ.env : PrimTy.uint.Denote).val ∧
      Reads (p := .uint) σ.storage (SRef.ofRoot (C := Port) "nonce" rfl) n ∧
      σ.storage.write (SRef.ofRoot (C := Port) "locked" rfl) (.prim (p := .bool) true) = some st ∧
      IsDigest st σ.tx (TEnv.get (.there v5) σ.env) (TEnv.get v5 σ.env) data n (TEnv.get v3 σ.env) d ∧
      Approved σ.storage d.val vs rs ss signers ∧
      Reads (p := .uint) o.st.storage (SRef.ofRoot (C := Port) "nonce" rfl) m ∧ m.val = (n.val + 1) % 2 ^ 256 := by
  rw [exec_outer] at h
  obtain ⟨⟨rs, rr, rv, rd, hs, hr, hv, hd⟩, ob, hob, e⟩ := outer_run h
  obtain ⟨n, d, m, st, signers, hl, ht, hn, hst, hd', happ, hm, hmn⟩ :=
    body_signed hob ⟨rv, hv, rfl⟩ ⟨rr, hr, rfl⟩ ⟨rs, hs, rfl⟩ ⟨rd, hd, rfl⟩
  exact ⟨_, _, _, _, n, d, m, st, signers, ⟨rv, hv, rfl⟩, ⟨rr, hr, rfl⟩, ⟨rs, hs, rfl⟩, ⟨rd, hd, rfl⟩,
    hl, ht, hn, hst, hd', happ, e ▸ hm, hmn⟩
end
end Solidity.SignatureMultisig
