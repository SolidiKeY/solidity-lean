import Solidity.Examples.Stress.SignatureMultisig.Approval

/-!
# `execute` up to the signature check
-/

namespace Solidity.SignatureMultisig
noncomputable section
set_option maxRecDepth 20000

/-- The locals of `execute`, newest first: `s`, `r`, `v`, `deadline`, `data`, `value`, `to`. -/
abbrev Γexec : Ctx := [B, B, B, U, B, U, U]
abbrev Γdigest : Ctx := [U, U, U, B, U, U]
abbrev v3 {Γ : Ctx} {a b c : LTy} {t} : Idx (a :: b :: c :: t :: Γ) t := .there v2
abbrev v4 {Γ : Ctx} {a b c d : LTy} {t} : Idx (a :: b :: c :: d :: t :: Γ) t := .there v3
abbrev v7 {Γ : Ctx} {a b c d e f g : LTy} {t} : Idx (a :: b :: c :: d :: e :: f :: g :: t :: Γ) t := .there (.there v5)

/-- `transactionDigest`'s body after its return local. -/
abbrev publicDigest := (after 1 SignatureMultisigPort.transactionDigest).2

/-- The digest code inlined in `execute` runs as the contract's own `transactionDigest`. -/
theorem digest_same {τ : State Port Γdigest} {o} (h : Prog.run τ digestBody = .ok o) :
    Prog.run τ publicDigest = .ok o := h

theorem exec_head : ∃ (Γ₁ Γ₂ : Ctx) (A : Prog Port Γexec Γ₁) (A' : Prog Port Γexec Γ₂), ends A = true ∧ ends A' = true ∧
    execBody = .cons (.ite (.read (.root "locked" rfl)) A .nil)
    (.cons (.assign (.root "locked" rfl) (.val (.simple (.bool true))))
    (.cons (.ite (.binop (p := .uint) .gt rfl rfl (.simple (.env .timestamp rfl)) (.simple (.local v3))) A' .nil)
    (.cons (.declLocal .uint (.fresh "se" 15) (some (.read (.root "nonce" rfl))))
    (.cons (.declLocal .uint (.fresh "se" 19) (some (.simple (.local v7))))
    (.cons (.declLocal .uint (.fresh "se" 20) (some (.simple (.local v7))))
    (.cons (.declMem bytesR (.fresh "mv" 21) (some (.alias (.var v7 rfl))) rfl rfl)
    (.cons (.declLocal .uint (.fresh "se" 22) (some (.simple (.local v3))))
    (.cons (.declLocal .uint (.fresh "se" 23) (some (.simple (.local (.there v7)))))
    (.cons (.declLocal .uint (.fresh "se" 16) none)
    (after 10 execBody).2))))))))) := ⟨_, _, _, _, rfl, rfl, rfl⟩

theorem exec_mid : (after 10 execBody).2 =
    .cons (.call "transactionDigest" ((((Args.nil.snoc .uint (.fresh "se" 24) (.simple (.local v5))).snoc
      .uint (.fresh "se" 25) (.simple (.local v4))).snocMemory bytesR (.fresh "mv" 26) (.var v3 rfl)).snoc
      .uint (.fresh "se" 27) (.simple (.local v2)) |>.snoc .uint (.fresh "se" 28) (.simple (.local (.there .here))))
      (.val .uint (.fresh "se" 29) (some .here)) digestBody)
    (.cons (.declLocal .uint (.fresh "se" 462) (some (.simple (.local .here))))
    (.cons (.declMem bytesR (.fresh "mv" 463) (some (.alias (.var (.there (.there (.there v7))) rfl))) rfl rfl)
    (.cons (.declMem bytesR (.fresh "mv" 464) (some (.alias (.var (.there (.there (.there v7))) rfl))) rfl rfl)
    (.cons (.declMem bytesR (.fresh "mv" 465) (some (.alias (.var (.there (.there (.there v7))) rfl))) rfl rfl)
    (.cons (.call "_checkSignatures" (((Args.nil.snoc .uint (.fresh "se" 466) (.simple (.local v3))).snocMemory
      bytesR (.fresh "mv" 467) (.var v2 rfl)).snocMemory bytesR (.fresh "mv" 468) (.var (.there .here) rfl) |>.snocMemory
      bytesR (.fresh "mv" 469) (.var .here rfl)) .none checkBody)
    (after 16 execBody).2))))) := rfl

theorem exec_outer : SignatureMultisigPort.execute =
    .cons (.declLocal .uint (.fresh "se" 1) (some (.simple (.local (.there v5)))))
    (.cons (.declLocal .uint (.fresh "se" 2) (some (.simple (.local (.there v5)))))
    (.cons (.declMem bytesR (.fresh "mv" 3) (some (.alias (.var (.there v5) rfl))) rfl rfl)
    (.cons (.declLocal .uint (.fresh "se" 4) (some (.simple (.local (.there v5)))))
    (.cons (.declMem bytesR (.fresh "mv" 5) (some (.alias (.var (.there v5) rfl))) rfl rfl)
    (.cons (.declMem bytesR (.fresh "mv" 6) (some (.alias (.var (.there v5) rfl))) rfl rfl)
    (.cons (.declMem bytesR (.fresh "mv" 7) (some (.alias (.var (.there v5) rfl))) rfl rfl)
    (.cons (.call "execute" (((((((Args.nil.snoc .uint (.fresh "se" 8) (.simple (.local (.there v5)))).snoc
      .uint (.fresh "se" 9) (.simple (.local v5))).snocMemory bytesR (.fresh "mv" 10) (.var v4 rfl)).snoc
      .uint (.fresh "se" 11) (.simple (.local v3))).snocMemory bytesR (.fresh "mv" 12) (.var v2 rfl)).snocMemory
      bytesR (.fresh "mv" 13) (.var (.there .here) rfl)).snocMemory bytesR (.fresh "mv" 14) (.var .here rfl)) .none execBody)
    .nil))))))) := rfl
end
end Solidity.SignatureMultisig

namespace Solidity.SignatureMultisig
noncomputable section
set_option maxRecDepth 20000

theorem run_alias {C : Contract} {Γ Δ : Ctx} {σ : State C Γ} {x : Var} {i : Idx Γ B} {hm h1 h2}
    {P : Prog C (B :: Γ) Δ} {o : Out C σ.H Δ}
    (h : Prog.run σ (.cons (.declMem bytesR x (some (.alias (.var i hm))) h1 h2) P) = .ok o) :
    ∃ r, TEnv.get i σ.env = some r ∧ ∃ o' : Out C (σ.push (t := B) (some r)).H Δ,
      Prog.run (σ.push (t := B) (some r)) P = .ok o' ∧ o.st = o'.st := by
  obtain ⟨o₁, h₁, p₁, h, q⟩ := run_cons_inv h
  obtain ⟨g, hg, h₁⟩ := tbind_ok_inv (show TRun.declMem bytesR (some (.alias (.var i hm))) h2 σ = _ from h₁)
  obtain ⟨r, hr, hg⟩ := tbind_ok_inv hg
  cases hg
  cases h₁
  refine ⟨r, ?_, p₁, h, q⟩
  simp only [MPath.mvalT] at hr
  split at hr
  · rename_i e; cases hr; exact e
  · cases hr

theorem run_store {C : Contract} {Γ Δ : Ctx} {σ : State C Γ} {p : PrimTy} {x : Name} {hx} {e : Val C Γ p}
    {P : Prog C Γ Δ} {o : Out C σ.H Δ} (h : Prog.run σ (.cons (.assign (.root x hx) (.val e)) P) = .ok o) :
    ∃ v st, e.evalT σ = .ok v ∧ σ.storage.write (SRef.ofRoot x hx) (.prim v) = some st ∧
      ∃ o' : Out C (σ.withStorage st).H Δ, Prog.run (σ.withStorage st) P = .ok o' ∧ o.st = o'.st := by
  obtain ⟨o₁, h₁, p₁, h, q⟩ := run_cons_inv h
  unfold Stmt.run Stmt.runR at h₁
  change (e.evalT σ >>= fun v => pure (SVal.prim v)) >>= (fun sv => TRes.ofOpt (σ.storage.write (SRef.ofRoot x hx) sv) >>=
    fun st => pure (⟨σ.withStorage st, List.prefix_refl _⟩ : Out C σ.H Γ)) = _ at h₁
  obtain ⟨sv, hv, h₁⟩ := tbind_ok_inv h₁
  obtain ⟨v, hv', hsv⟩ := tbind_ok_inv hv
  obtain rfl := Except.ok.inj hsv
  cases hst : σ.storage.write (SRef.ofRoot x hx) (.prim v) with
  | none => rw [hst] at h₁; cases h₁
  | some st =>
    rw [hst] at h₁
    obtain rfl := Except.ok.inj h₁
    exact ⟨v, st, hv', hst, p₁, h, q⟩

theorem write_other {C : Contract} {p : PrimTy} {st st' : Storage C} {x : Name} {hx} {v : p.Denote}
    (h : st.write (SRef.ofRoot x hx) (.prim v) = some st') {W : Ty} (q : SRef C W) (hq : x ≠ q.root) :
    st'.find q = st.find q :=
  Storage.find_save_frame (r := SRef.ofRoot x hx) (v := .prim v)
    (by
      simp only [SRef.labels, SRef.ofRoot, Theory.diverges]
      rw [if_neg (by intro e; injection e with e; exact hq e)]) h

/-- The state in which `execute` calls `transactionDigest`. -/
abbrev atDigest (σ : State Port Γexec) (st : Storage Port) (n : PrimTy.uint.Denote) (rd : HRef σ.H bytesR) :
    State Port (U :: U :: U :: B :: U :: U :: U :: Γexec) :=
  ((((((( σ.withStorage st).push (t := U) n).push (t := U) (TEnv.get (.there v5) σ.env)).push (t := U)
    (TEnv.get v5 σ.env)).push (t := B) (some rd)).push (t := U) n).push (t := U) (TEnv.get v3 σ.env)).push (t := U)
    (PrimTy.dflt .uint)

theorem gt_time {Γ : Ctx} {σ : State Port Γ} {i : Idx Γ U}
    (h : Val.evalT σ (.binop (p := .uint) .gt rfl rfl (.simple (.env .timestamp rfl)) (.simple (.local i))) = .ok false) :
    σ.tx.timestamp.val ≤ (TEnv.get i σ.env : PrimTy.uint.Denote).val := gt_inv h

theorem run_none {C : Contract} {Γ Δ : Ctx} {σ : State C Γ} {p : PrimTy} {x : Var} {P : Prog C (.val p :: Γ) Δ}
    {o : Out C σ.H Δ} (h : Prog.run σ (.cons (.declLocal p x none) P) = .ok o) :
    ∃ o' : Out C (σ.push (t := .val p) (PrimTy.dflt p)).H Δ,
      Prog.run (σ.push (t := .val p) (PrimTy.dflt p)) P = .ok o' ∧ o.st = o'.st := by
  obtain ⟨o₁, h₁, p₁, h, q⟩ := run_cons_inv h
  cases h₁
  exact ⟨p₁, h, q⟩

abbrev Γbody : Ctx := (inner (after 7 SignatureMultisigPort.execute).2).2.1

theorem exec_enter {σ : State Port Γexec} {o : Out Port σ.H Γbody}
    (h : Prog.run σ execBody = .ok o) : ∃ st n rd,
      σ.storage.write (SRef.ofRoot (C := Port) "locked" rfl) (.prim (p := .bool) true) = some st ∧
      Reads (p := .bool) σ.storage (SRef.ofRoot (C := Port) "locked" rfl) false ∧
      σ.tx.timestamp.val ≤ (TEnv.get v3 σ.env : PrimTy.uint.Denote).val ∧
      Reads (p := .uint) st (SRef.ofRoot (C := Port) "nonce" rfl) n ∧ TEnv.get v4 σ.env = some rd ∧
      ∃ o' : Out Port (atDigest σ st n rd).H Γbody,
        Prog.run (atDigest σ st n rd) (after 10 execBody).2 = .ok o' ∧ o.st = o'.st := by
  obtain ⟨_, _, A, A', hA, hA', e⟩ := exec_head
  rw [e] at h
  obtain ⟨g, p₁, h, q₁⟩ := run_guard hA h
  obtain ⟨b, st, hb, hst, p₂, h, q₂⟩ := run_store h
  cases hb
  obtain ⟨g₂, p₃, h, q₃⟩ := run_guard hA' h
  obtain ⟨n, hn, p₄, h, q₄⟩ := run_val h
  obtain ⟨p₅, h, q₅⟩ := run_copy h
  obtain ⟨p₆, h, q₆⟩ := run_copy h
  obtain ⟨rd, hrd, p₇, h, q₇⟩ := run_alias h
  obtain ⟨p₈, h, q₈⟩ := run_copy h
  obtain ⟨p₉, h, q₉⟩ := run_copy h
  obtain ⟨p₀, h, q₀⟩ := run_none h
  exact ⟨st, n, rd, hst, root_inv g, gt_time g₂, root_inv hn, hrd, p₀, h,
    q₁.trans (q₂.trans (q₃.trans (q₄.trans (q₅.trans (q₆.trans (q₇.trans (q₈.trans (q₉.trans q₀))))))))⟩
end
end Solidity.SignatureMultisig

namespace Solidity.SignatureMultisig
noncomputable section
set_option maxRecDepth 20000

theorem run_call {C : Contract} {Γ Γ' Δ ps rs Γf : Ctx} {σ : State C Γ} {f : Name} {args : Args C Γ ps}
    {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf} {P : Prog C Γ' Δ} {o : Out C σ.H Δ}
    (h : Prog.run σ (.cons (.call f args ret body) P) = .ok o) :
    ∃ a, args.evalT σ = .ok a ∧ ∃ ob : Out C (ret.enterT (σ.withEnv a)).st.H Γf,
      Prog.run (ret.enterT (σ.withEnv a)).st body = .ok ob ∧ ∃ o' : Out C ob.st.H Δ,
        Prog.run (ob.st.withEnv (ret.leaveT (TEnv.wk ((ret.enterT (σ.withEnv a)).ext.trans ob.ext) Γ σ.env)
          (TEnv.take rs (TEnv.drop body.ext ob.st.env)))) P = .ok o' ∧ o.st = o'.st := by
  obtain ⟨o₁, h₁, p₁, h, q⟩ := run_cons_inv h
  obtain ⟨a, ha, h₁⟩ := tbind_ok_inv (show TRun.call args ret body.ext body.runR σ = _ from h₁)
  obtain ⟨ob, hob, h₁⟩ := tbind_ok_inv h₁
  obtain rfl := Except.ok.inj h₁
  exact ⟨a, ha, ob, hob, p₁, h, q⟩

theorem snoc_val {C : Contract} {Γ ps : Ctx} {σ : State C Γ} {xs : Args C Γ ps} {p : PrimTy} {x : Var}
    {s : Simple C Γ p} {a} (h : Args.evalT σ (xs.snoc p x (.simple s)) = .ok a) :
    ∃ a', Args.evalT σ xs = .ok a' ∧ a = (s.evalT σ, a') := by
  obtain ⟨a', ha, h⟩ := tbind_ok_inv h
  exact ⟨a', ha, (Except.ok.inj h).symm⟩

theorem snoc_mem {C : Contract} {Γ ps : Ctx} {σ : State C Γ} {xs : Args C Γ ps} {x : Var}
    {i : Idx Γ B} {hm} {a} (h : Args.evalT σ (xs.snocMemory bytesR x (.var i hm)) = .ok a) :
    ∃ a' r, Args.evalT σ xs = .ok a' ∧ TEnv.get i σ.env = some r ∧ a = (some r, a') := by
  obtain ⟨a', ha, h⟩ := tbind_ok_inv h
  obtain ⟨r, hr, h⟩ := tbind_ok_inv h
  refine ⟨a', r, ha, ?_, (Except.ok.inj h).symm⟩
  simp only [MPath.mvalT] at hr
  split at hr
  · rename_i e; cases hr; exact e
  · cases hr

/-- `d` is what the contract's own `transactionDigest(to, value, data, n, deadline)` returns, run in
the storage `st` and the transaction `tx`. -/
def IsDigest (st : Storage Port) (tx : TTx) (target value : PrimTy.uint.Denote) (data : List Int)
    (n deadline d : PrimTy.uint.Denote) : Prop :=
  ∃ (τ : State Port [U, U, B, U, U]) (o : Out Port τ.H _), τ.storage = st ∧ τ.tx = tx ∧
    TEnv.get v4 τ.env = target ∧ TEnv.get v3 τ.env = value ∧ Arr τ v2 data ∧ TEnv.get (.there .here) τ.env = n ∧
    TEnv.get .here τ.env = deadline ∧ Prog.run τ SignatureMultisigPort.transactionDigest = .ok o ∧
    TEnv.get .here (TEnv.drop publicDigest.ext o.st.env) = d

theorem digest_shape : SignatureMultisigPort.transactionDigest =
    .cons (.declLocal .uint (.user "_ret") none) publicDigest := rfl

abbrev ΓdigestEnd : Ctx := (inner (after 10 execBody).2).2.1

theorem digest_of {τ : State Port [U, U, B, U, U]} {ob : Out Port τ.H ΓdigestEnd}
    (h : Prog.run (τ.push (t := U) (PrimTy.dflt .uint)) digestBody = .ok ob) {data : List Int} (hd : Arr τ v2 data) :
    IsDigest τ.storage τ.tx (TEnv.get v4 τ.env) (TEnv.get v3 τ.env) data (TEnv.get (.there .here) τ.env)
      (TEnv.get .here τ.env) (TEnv.get .here (TEnv.drop digestBody.ext ob.st.env)) := by
  have hr : Prog.run τ SignatureMultisigPort.transactionDigest = .ok ⟨ob.st, (List.prefix_refl _).trans ob.ext⟩ := by
    rw [digest_shape, Prog.run_cons_ok (σ := τ) (s := .declLocal .uint (.user "_ret") none)
      (o := ⟨τ.push (t := U) (PrimTy.dflt .uint), List.prefix_refl _⟩) rfl,
      show Prog.run _ publicDigest = _ from h]
    rfl
  exact ⟨τ, _, rfl, rfl, rfl, rfl, hd, rfl, rfl, hr, rfl⟩

theorem Arr.grow {C : Contract} {Γ Δ : Ctx} {σ : State C Γ} {τ : State C Δ} {i : Idx Γ B} {j : Idx Δ B}
    {l : List Int} (h : Arr σ i l) (e : σ.H <+: τ.H) (hk : Heap.KeepsBelow σ.H.length e σ.heap τ.heap)
    (hj : TEnv.get j τ.env = LTy.TDenote.wk e B (TEnv.get i σ.env)) : Arr τ j l := by
  obtain ⟨r, hr, hl⟩ := h
  refine ⟨r.wk e, ?_, ?_⟩
  · rw [hj, hr]; rfl
  · rw [elems, hk r r.id_lt, MObj.words_wk]; exact hl

theorem args_digest {τ : State Port (U :: U :: U :: B :: U :: U :: U :: Γexec)} {a} (ha : Args.evalT τ
      ((((Args.nil.snoc .uint (.fresh "se" 24) (.simple (.local v5))).snoc
      .uint (.fresh "se" 25) (.simple (.local v4))).snocMemory bytesR (.fresh "mv" 26) (.var v3 rfl)).snoc
      .uint (.fresh "se" 27) (.simple (.local v2)) |>.snoc .uint (.fresh "se" 28) (.simple (.local (.there .here)))) = .ok a) :
    a = (TEnv.get (.there .here) τ.env, TEnv.get v2 τ.env, TEnv.get v3 τ.env, TEnv.get v4 τ.env, TEnv.get v5 τ.env, ()) := by
  obtain ⟨a₁, h₁, rfl⟩ := snoc_val ha
  obtain ⟨a₂, h₂, rfl⟩ := snoc_val h₁
  obtain ⟨a₃, r, h₃, hr, rfl⟩ := snoc_mem h₂
  obtain ⟨a₄, h₄, rfl⟩ := snoc_val h₃
  obtain ⟨a₅, h₅, rfl⟩ := snoc_val h₄
  rw [hr]; rfl

/-- The parameters `execute` passes to the inlined `transactionDigest`. -/
abbrev digestParams (τ : State Port (U :: U :: U :: B :: U :: U :: U :: Γexec)) : State Port [U, U, B, U, U] :=
  τ.withEnv (TEnv.get (.there .here) τ.env, TEnv.get v2 τ.env, TEnv.get v3 τ.env, TEnv.get v4 τ.env, TEnv.get v5 τ.env, ())

/-- The state after the inlined digest call. -/
theorem digest_call {τ : State Port (U :: U :: U :: B :: U :: U :: U :: Γexec)} {Δ Δ' : Ctx} {P : Prog Port _ Δ}
    {Q : Prog Port Γdigest Δ'} (hQ : (freshP [] Q).isSome = true) {o : Out Port τ.H Δ}
    (h : Prog.run τ (.cons (.call "transactionDigest" ((((Args.nil.snoc .uint (.fresh "se" 24) (.simple (.local v5))).snoc
      .uint (.fresh "se" 25) (.simple (.local v4))).snocMemory bytesR (.fresh "mv" 26) (.var v3 rfl)).snoc
      .uint (.fresh "se" 27) (.simple (.local v2)) |>.snoc .uint (.fresh "se" 28) (.simple (.local (.there .here))))
      (.val .uint (.fresh "se" 29) (some .here)) Q) P) = .ok o) :
    ∃ (ω : State Port (U :: U :: U :: B :: U :: U :: U :: Γexec)),
      (∃ ob : Out Port τ.H Δ', Prog.run ((digestParams τ).push (t := U) (PrimTy.dflt .uint)) Q = .ok ob ∧
        TEnv.get .here ω.env = TEnv.get .here (TEnv.drop Q.ext ob.st.env)) ∧ ω.storage = τ.storage ∧
      (∀ i : Idx (U :: U :: B :: U :: U :: U :: Γexec) U, TEnv.get (.there i) ω.env = TEnv.get (.there i) τ.env) ∧
      (∀ (i : Idx (U :: U :: B :: U :: U :: U :: Γexec) B) l, Arr τ (.there i) l → Arr ω (.there i) l) ∧
      ∃ o' : Out Port ω.H Δ, Prog.run ω P = .ok o' ∧ o.st = o'.st := by
  obtain ⟨a, ha, ob, hob, o', h, q⟩ := run_call h
  obtain rfl := args_digest ha
  obtain ⟨own, hown⟩ := Option.isSome_iff_exists.1 hQ
  have hl := freshP_run (b := τ.H.length) Q hown hob (Nat.le_refl _) (fun i hi => by simp at hi)
  refine ⟨ob.st.withEnv _, ?_, ?_, ?_, ?_, o', h, q⟩
  · exact ⟨ob, hob, rfl⟩
  · exact hl.storage
  · exact fun i => TEnv.get_wk _ (.there i) _
  · intro i l ha
    exact ha.grow ob.ext hl.keeps (TEnv.get_wk _ (.there i) _)
end
end Solidity.SignatureMultisig

namespace Solidity.SignatureMultisig
noncomputable section
set_option maxRecDepth 20000

theorem args_check {τ : State Port (B :: B :: B :: U :: U :: U :: U :: B :: U :: U :: U :: Γexec)} {a} (ha : Args.evalT τ
      (((Args.nil.snoc .uint (.fresh "se" 466) (.simple (.local v3))).snocMemory
      bytesR (.fresh "mv" 467) (.var v2 rfl)).snocMemory bytesR (.fresh "mv" 468) (.var (.there .here) rfl) |>.snocMemory
      bytesR (.fresh "mv" 469) (.var .here rfl)) = .ok a) :
    a = (TEnv.get .here τ.env, TEnv.get (.there .here) τ.env, TEnv.get v2 τ.env, TEnv.get v3 τ.env, ()) := by
  obtain ⟨a₁, r₁, h₁, e₁, rfl⟩ := snoc_mem ha
  obtain ⟨a₂, r₂, h₂, e₂, rfl⟩ := snoc_mem h₁
  obtain ⟨a₃, r₃, h₃, e₃, rfl⟩ := snoc_mem h₂
  obtain ⟨a₄, h₄, rfl⟩ := snoc_val h₃
  rw [e₁, e₂, e₃]; rfl

/-- The arrays aliased and `_checkSignatures` returned. -/
theorem check_call {τ : State Port (U :: U :: U :: B :: U :: U :: U :: Γexec)} {Δ : Ctx} {P : Prog Port _ Δ}
    {o : Out Port τ.H Δ} (h : Prog.run τ
    (.cons (.declLocal .uint (.fresh "se" 462) (some (.simple (.local .here))))
    (.cons (.declMem bytesR (.fresh "mv" 463) (some (.alias (.var (.there (.there (.there v7))) rfl))) rfl rfl)
    (.cons (.declMem bytesR (.fresh "mv" 464) (some (.alias (.var (.there (.there (.there v7))) rfl))) rfl rfl)
    (.cons (.declMem bytesR (.fresh "mv" 465) (some (.alias (.var (.there (.there (.there v7))) rfl))) rfl rfl)
    (.cons (.call "_checkSignatures" (((Args.nil.snoc .uint (.fresh "se" 466) (.simple (.local v3))).snocMemory
      bytesR (.fresh "mv" 467) (.var v2 rfl)).snocMemory bytesR (.fresh "mv" 468) (.var (.there .here) rfl) |>.snocMemory
      bytesR (.fresh "mv" 469) (.var .here rfl)) .none checkBody) P))))) = .ok o)
    {vs rs ss : List Int} (hv : Arr τ (.there (.there v7)) vs) (hr : Arr τ (.there v7) rs) (hs : Arr τ v7 ss) :
    (∃ l, Approved τ.storage (TEnv.get .here τ.env : PrimTy.uint.Denote).val vs rs ss l) ∧
    ∃ ω : State Port (B :: B :: B :: U :: U :: U :: U :: B :: U :: U :: U :: Γexec), ω.storage = τ.storage ∧
      (∀ i : Idx (U :: U :: U :: B :: U :: U :: U :: Γexec) U,
        TEnv.get (.there (.there (.there (.there i)))) ω.env = TEnv.get i τ.env) ∧
      ∃ o' : Out Port ω.H Δ, Prog.run ω P = .ok o' ∧ o.st = o'.st := by
  obtain ⟨p₁, h, q₁⟩ := run_copy h
  obtain ⟨r₁, e₁, p₂, h, q₂⟩ := run_alias h
  obtain ⟨r₂, e₂, p₃, h, q₃⟩ := run_alias h
  obtain ⟨r₃, e₃, p₄, h, q₄⟩ := run_alias h
  obtain ⟨a, ha, ob, hob, o', h, q⟩ := run_call h
  obtain rfl := args_check ha
  obtain ⟨s₁, g₁, hv⟩ := hv
  obtain ⟨s₂, g₂, hr⟩ := hr
  obtain ⟨s₃, g₃, hs⟩ := hs
  obtain rfl : r₁ = s₁ := Option.some.inj (e₁.symm.trans g₁)
  obtain rfl : r₂ = s₂ := Option.some.inj (e₂.symm.trans g₂)
  obtain rfl : r₃ = s₃ := Option.some.inj (e₃.symm.trans g₃)
  obtain ⟨hst, hl⟩ := check_ok hob ⟨r₁, rfl, hv⟩ ⟨r₂, rfl, hr⟩ ⟨r₃, rfl, hs⟩
  refine ⟨hl, ob.st.withEnv _, hst, ?_, o', h, q₁.trans (q₂.trans (q₃.trans (q₄.trans q)))⟩
  exact fun i => TEnv.get_wk _ (.there (.there (.there (.there i)))) _
end
end Solidity.SignatureMultisig
