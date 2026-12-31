import Solidity.Correctness.Panic.Preimages.Passes

/-! Every storage a run passes through, also in a part that fails, differs from the first one
only in words the replay lists (`listed_passes`). The turns of a loop that never ends are left out.
The frames `SessionLaw.call` and `SessionLaw.create`, and what remains for the fields of
`IntrinsicSession.Laws`, are in `Frames.lean`. The overview `Solidity/Correctness/Panic/Preimages.lean`
describes the parts before `Success.lean`: a body, completed or failed, no longer remains. -/

namespace Solidity.Correctness.Panic.Preimages

open Solidity.Semantics.Panic
open Solidity.Semantics.IntrinsicStorage

variable {C : Contract} {Γ Δ : Ctx} {α β : Type}

/-! ## Inputs of a prefix and of what follows it -/

theorem listed_before {s t : Storage C} {a : Audit α} {f : α → Audit β}
    (h : Listed s t a.inputs.slots) : Listed s t (a >>= f).inputs.slots :=
  h.mono fun _ => Audit.bind_slots_left a f

theorem listed_next {s t : Storage C} {st : α → Storage C} {a : Audit α} {r : EvalResult α}
    {f : α → Audit β} (g : Good s st a r) {x : α} (hx : r = .ok x)
    (h : Listed (st x) t (f x).inputs.slots) : Listed s t (a >>= f).inputs.slots :=
  (listed_before (g x hx).2).trans (h.mono fun _ => Audit.bind_slots_right a f (g x hx).1)

/-! ## Steps that hold a body -/

theorem listed_call {Ξ ps rs : Ctx} {σ : State C Γ} {as : Args C Γ ps} {ret : CallRet Γ rs Δ}
    {hb : Ext (rs ++ ps) Ξ} {b : Observe.Step C (rs ++ ps) Ξ} {t : Storage C}
    {p : State C (rs ++ ps) → Prop} (h : entered σ as ret p)
    (sub : ∀ τ, p τ → Listed τ.storage t (b τ).inputs.slots) :
    Listed σ.storage t (Observe.Run.call as ret hb b σ).inputs.slots := by
  obtain ⟨a, ha, h⟩ := h
  have := sub _ h
  rw [CallRet.enterT_storage] at this
  exact listed_next (good_args σ as) ha (listed_before this)

theorem listed_iterate {s : α → Storage C} {t : Storage C} {ab : α → Audit α}
    {ac : α → Audit Bool} {b : α → EvalResult α} {c : α → EvalResult Bool}
    (hb : ∀ x, Good (s x) s (ab x) (b x)) (hc : ∀ x, Good (s x) (fun _ => s x) (ac x) (c x))
    {n k : Nat} {x o : α} {r : EvalResult α} (done : Loop.iterN b c n x = .inr r)
    (at' : Loop.iterN b c k x = .inl o) (more : c o = .ok true)
    (h : Listed (s o) t (ab o).inputs.slots) :
    Listed (s x) t (Observe.Run.iterate ab ac n x).inputs.slots := by
  induction k generalizing n x with
  | zero =>
    cases at'
    cases n with
    | zero => cases done
    | succ n => exact listed_next (hc _) more (listed_before h)
  | succ k ih =>
    cases n with
    | zero => cases done
    | succ n =>
      rw [Loop.iterN] at done at'
      cases hs : Loop.step b c x with
      | inr => rw [hs] at at'; cases at'
      | inl y =>
        rw [hs] at done at'
        unfold Loop.step at hs
        split at hs <;> try cases hs
        rename_i ht
        split at hs <;> cases hs
        exact listed_next (hc x) ht (listed_next (hb x) ‹_› (ih done at'))

theorem listed_litBytes {bs : List UInt8} {b : Observe.Step C (.mem bytesR :: Γ) Δ}
    {σ : State C Γ} {o : Out C σ.H (.mem bytesR :: Γ)} {t : Storage C}
    (h : Run.litBytes bs Run.nil σ = .ok o) (l : Listed o.st.storage t (b o.st).inputs.slots) :
    Listed σ.storage t (Observe.Run.litBytes bs b σ).inputs.slots := by
  have writes : ∀ (bs : List UInt8) i (τ : State C (.mem bytesR :: Γ)) o,
      Run.litWrites bs i Run.nil τ = .ok o → Listed o.st.storage t (b o.st).inputs.slots →
      Listed τ.storage t (Observe.Run.litWrites bs i b τ).inputs.slots := by
    intro bs
    induction bs with
    | nil => intro i τ o h l; cases h; exact l
    | cons w bs ih =>
      intro i τ o h l
      rw [Run.litWrites] at h
      rw [Observe.Run.litWrites]
      split at h
      · rw [dif_pos ‹_›]
        rw [Run.seq] at h
        split at h
        · obtain ⟨o', h', rfl⟩ := ok_map h
          exact listed_next (good_assignMem _ _ τ) ‹_› (ih _ _ _ h' l)
        · cases h
      · rw [dif_neg ‹_›]; cases h; exact l
  unfold Run.litBytes at h
  unfold Observe.Run.litBytes
  split at h <;> rw [Run.seq] at h <;> split at h <;> try cases h
  · obtain ⟨o', h', rfl⟩ := ok_map h
    rw [dif_pos ‹_›]
    exact listed_next (good_declMem _ _ σ) ‹_› (writes _ _ _ _ h' l)
  · rw [dif_neg ‹_›]
    exact listed_next (good_declMem _ _ σ) ‹_› l

/-! ## The induction -/

mutual

theorem listed_within : {Γ Δ : Ctx} → (s : Stmt C Γ Δ) → {σ : State C Γ} → {t : Storage C} →
    within s σ t → Listed σ.storage t (Replay.statement s σ).inputs.slots
  | _, _, .ite c thn els, σ, t, h => by
    rw [within] at h; rw [Replay.statement]
    obtain ⟨v, hv, h⟩ := h
    refine listed_next (good_value σ c) hv ?_
    split at h
    · rw [if_pos ‹_›]; exact listed_passes thn h
    · rw [if_neg ‹_›]; exact listed_passes els h
  | _, _, .call _ as ret body, σ, t, h => by
    rw [within] at h; rw [Replay.statement]
    exact listed_call h fun _ => listed_passes body
  | _, _, .callRec _ _ as ret body, σ, t, h => by
    rw [within] at h; rw [Replay.statement]
    exact listed_call h fun _ => listed_passes (body ())
  | _, _, .callReceiver _ as r body op, σ, t, h => by
    rw [within] at h; rw [Replay.statement]
    exact listed_before (listed_call h fun _ => listed_passes body)
  | _, _, .callReceiverPush _ as r body code v, σ, t, h => by
    rw [within] at h; rw [Replay.statement]
    rcases h with h | ⟨o, ref, ho, hr, h⟩
    · exact listed_before (listed_call h fun _ => listed_passes body)
    · exact listed_next (good_call as _ _ (good_program body) σ) ho
        (listed_next (good_path _ _) hr (listed_before (listed_passes code h)))
  | Γ, _, .loop _ c body, σ, t, h => by
    rw [within] at h; rw [Replay.statement]
    obtain ⟨done, k, o, hk, ht, h⟩ := h
    have e : Replay.turns c body.ext (Run.program body) σ = Classical.choose done := dif_pos done
    obtain ⟨r, hr⟩ := Classical.choose_spec done
    show Listed _ _
      (Observe.Run.loop (Replay.turns c body.ext (Run.program body) σ) _ _ _ σ).inputs.slots
    rw [e]
    exact listed_iterate (s := fun o : Out C σ.H Γ => o.st.storage)
      (fun o => good_drop (good_program body o.st)) (fun o => good_value o.st c) hr hk ht
      (listed_passes body h)
  | _, _, .block body, σ, t, h => by
    rw [within] at h; rw [Replay.statement]; exact listed_passes body h
  | _, _, .tryCall ec rets ok err code pnc other as body self, σ, t, h => by
    rw [within] at h; rw [Replay.statement]
    dsimp only [Replay.tag]
    split at h
    · rw [if_pos ‹_›]
      rcases h with h | h
      · exact listed_left (listed_call h fun _ => listed_passes body)
      · split at h
        · rename_i o ho
          simp only [ho]
          exact (listed_left (good_call as _ _ (good_program body) σ o ho).2).trans
            (listed_right (listed_passes ok h))
        · rename_i halt ho
          simp only [ho]
          exact listed_right (catchHalt_rel halt
            (R := fun r q => selected r → Listed σ.storage t (Replay.after q id).slots)
            (by exact fun h => listed_passes err h) (by exact fun _ h => listed_passes pnc h)
            (by exact fun h => listed_passes other h) (fun _ h => h.elim) h)
    · rw [if_neg ‹_›]
      obtain ⟨nz, h⟩ := h
      unfold Observe.Run.tryCall
      rw [if_neg nz]
      simp only [Bool.false_and, Bool.false_eq_true, if_false]
      split at h
      · exact h.elim
      · obtain ⟨e, he, h⟩ := h
        simp only [*]
        exact listed_next (s := σ.storage) (st := fun _ => σ.storage)
          (good_read (decode_erase _ _)) he (listed_passes ok h)
      · simp only [*]; exact listed_passes err h
      · simp only [*]; exact listed_passes pnc h
      · simp only [*]; exact listed_passes other h
  | _, _, .catchData ec rets as callee self kind _ body, σ, t, h => by
    rw [within] at h; rw [Replay.statement]
    dsimp only [Replay.tag]
    rcases h with ⟨own, h⟩ | ⟨d, bs, o, hd, hk, ho, h⟩
    · rw [if_pos own]
      exact listed_left (listed_call h fun _ => listed_passes callee)
    · split
      · refine listed_right ?_
        simp only [hd, Replay.after, hk]
        exact listed_litBytes ho (listed_passes body h)
      · refine listed_next (s := σ.storage) (st := fun _ => σ.storage)
          (good_catchBytes ec rets as _ _ _ (Bool.eq_false_iff.2 ‹_›)) hd ?_
        rw [hk]
        exact listed_litBytes ho (listed_passes body h)
  | _, _, .pushOpAssign op _ hp b r, σ, t, h => by
    rw [within] at h; rw [Replay.statement]
    obtain ⟨v, ref, i, hv, hr, nf, h⟩ := h
    refine listed_next (good_value σ r) hv (listed_next (good_path σ b) hr ?_)
    rw [nf]
    exact listed_before (good_place (s := σ.storage) (t, i) (by rw [h]; rfl)).2
  | _, _, .pushIncDec op hp b, σ, t, h => by
    rw [within] at h; rw [Replay.statement]
    obtain ⟨ref, i, hr, nf, h⟩ := h
    refine listed_next (good_path σ b) hr ?_
    rw [nf]
    exact listed_before (good_place (s := σ.storage) (t, i) (by rw [h]; rfl)).2
  | _, _, .assign .., _, _, h | _, _, .rebind .., _, _, h | _, _, .assignLocal .., _, _, h
  | _, _, .declLocal .., _, _, h | _, _, .declStorage .., _, _, h | _, _, .opAssign .., _, _, h
  | _, _, .incDec .., _, _, h | _, _, .assignIncDec .., _, _, h
  | _, _, .assignLocalPush .., _, _, h | _, _, .push .., _, _, h | _, _, .pop .., _, _, h
  | _, _, .transfer .., _, _, h | _, _, .send .., _, _, h | _, _, .declMem .., _, _, h
  | _, _, .rebindMem .., _, _, h | _, _, .assignFromMem .., _, _, h
  | _, _, .assignMem .., _, _, h | _, _, .delete .., _, _, h | _, _, .deleteMem .., _, _, h
  | _, _, .assignNew .., _, _, h | _, _, .require .., _, _, h | _, _, .assert .., _, _, h
  | _, _, .revert, _, _, h | _, _, .assumeFalse, _, _, h | _, _, .revertData .., _, _, h => by
    rw [within] at h; exact h.elim

/-- **Every storage a body passes through, completed or not, is listed by its replay.** As
`within` says, it leaves out the turns of a loop that never ends. -/
theorem listed_passes : {Γ Δ : Ctx} → (P : Prog C Γ Δ) → {σ : State C Γ} → {t : Storage C} →
    passes P σ t → Listed σ.storage t (Replay.program P σ).inputs.slots
  | _, _, .nil, σ, t, h => by rw [passes] at h; subst h; exact .refl _ _
  | _, _, .cons s P, σ, t, h => by
    rw [passes] at h
    rw [Replay.program]
    rcases h with rfl | h | ⟨o, ho, h⟩
    · exact .refl _ _
    · exact listed_before (listed_within s h)
    · exact listed_next (good_statement s σ) ho (listed_passes P h)

end

open Checks in
/-- A body that writes `m[1] = 5` and then divides by zero fails, and its replay still lists the
word it wrote. -/
example : (∃ e, Run.program (.cons write (.cons divide .nil)) start = .error e) ∧
    ∃ t, passes (.cons write (.cons divide .nil)) start t ∧ value t = some 5 ∧
      encoded (.entry 1 0) ∈
        (Replay.program (.cons write (.cons divide .nil)) start).inputs.slots := by
  constructor
  · have fails : (match Run.program (.cons write (.cons divide .nil)) start with
      | .error _ => true | .ok _ => false) = true := by decide +kernel
    split at fails
    · exact ⟨_, ‹_›⟩
    · cases fails
  have wrote : (match Run.stmt (write (Γ := [])) start with
    | .ok o => decide (value o.st.storage = some 5) | .error _ => false) = true := by decide +kernel
  split at wrote
  · rename_i o ran
    have five := of_decide_eq_true wrote
    have p : passes (.cons write (.cons divide .nil)) start o.st.storage := by
      rw [passes]; exact .inr (.inr ⟨o, ran, by rw [passes]; exact .inl rfl⟩)
    refine ⟨_, p, five, listed_passes _ p _ cell ?_ _
      (by rw [cell_ancestry]; exact List.mem_cons_self ..)⟩
    show value o.st.storage ≠ value start.storage
    rw [five]; decide +kernel
  · cases wrote

end Solidity.Correctness.Panic.Preimages
