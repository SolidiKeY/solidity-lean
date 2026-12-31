import Solidity.Correctness.Panic.Preimages.Good
import Solidity.Correctness.Panic.Preimages.Replay
import Solidity.Typing.TypedRunInv

/-! On success, the replay of a body lists every storage word the body changes.

`good_program`: a completed body has the result of its replay (`Replay.program`), which lists the
hash inputs of each word that differs between the body's first and final storage. It says nothing
about the storages in between, about a body that fails, or about the frames `SessionLaw.call` and
`SessionLaw.create`, and serves no field of `IntrinsicSession.Laws`.

The overview `Solidity/Correctness/Panic/Preimages.lean` describes the parts before this one. Its
sentence that no theorem speaks of `Replay.program`, and that a completed body remains, no longer
holds: this file has that theorem. The rest of what it says remains is still open. -/

namespace Solidity.Correctness.Panic.Preimages

open Solidity.Semantics.Panic
open Solidity.Semantics.IntrinsicStorage

variable {C : Contract} {Γ Δ : Ctx} {α β : Type}

/-! ## Statements without parts -/

/-- A statement of its own accesses alone: no body, handler or callee. -/
def leaf : Stmt C Γ Δ → Bool
  | .ite .. | .call .. | .callRec .. | .callReceiver .. | .callReceiverPush .. | .loop ..
  | .block .. | .tryCall .. | .catchData .. => false
  | _ => true

theorem good_leaf (s : Stmt C Γ Δ) (h : leaf s = true) (σ : State C Γ) :
    Good σ.storage (·.st.storage) (Observe.statement 0 s σ) (Run.stmt s σ) := by
  cases s <;> try cases h
  all_goals rw [Observe.statement, Run.stmt]
  case assign =>
    exact good_bind (good_source _ _) fun _ _ => good_bind (good_loc _ _) fun _ _ =>
      good_saved good_write
  case rebind => exact good_bind (good_arhs _) fun _ _ => good_pure
  case assignLocal => exact good_bind (good_value _ _) fun _ _ => good_pure
  case declLocal p _ i => cases i with
    | none => exact good_pure
    | some e => exact good_bind (good_value _ _) fun _ _ => good_pure
  case declStorage R _ i => cases i with
    | none => exact good_pure
    | some e => exact good_bind (good_arhs _) fun _ _ => good_pure
  case opAssign => exact good_bind (good_value _ _) fun _ _ => good_storeOp _ _ _
  case incDec => exact good_bind (good_bumpOp _ _) fun _ _ => good_pure
  case assignIncDec => exact good_bind (good_bumpOp _ _) fun _ _ => good_pure
  case pushOpAssign =>
    exact good_bind (good_value _ _) fun _ _ => good_bind (good_path _ _)
      fun _ _ => good_ite (fun _ => good_error) fun _ => good_bind (st := Prod.fst) good_place
      fun (st, _) _ => good_opStore (σ := σ.withStorage st)
  case pushIncDec =>
    exact good_bind (good_path _ _) fun _ _ => good_ite (fun _ => good_error)
      fun _ => good_bind (st := Prod.fst) good_place
      fun (st, _) _ => good_bind (good_bumpStore (σ := σ.withStorage st)) fun _ _ => good_pure
  case assignLocalPush => exact good_bind (good_pushStep _ _ _) fun _ _ => good_pure
  case push => exact good_pushStep _ _ _
  case pop => exact good_popStep _ _
  case transfer =>
    exact good_bind (good_value _ _) fun _ _ => good_bind (good_value _ _)
      fun _ _ => good_ite (fun _ => good_pure) fun _ => good_error
  case send =>
    exact good_bind (good_value _ _) fun _ _ => good_bind (good_value _ _)
      fun _ _ => good_pure
  case declMem => exact good_declMem _ _ _
  case rebindMem => exact good_bind (good_mrhs _) fun _ _ => good_pure
  case assignFromMem =>
    exact good_bind (good_mpath _ _) fun _ _ => good_bind (good_loc _ _)
      fun _ _ => good_saved good_write
  case assignMem => exact good_assignMem _ _ _
  case delete =>
    exact good_bind (good_loc _ _) fun _ _ => good_saved
      (good_op (erase_ofOpt _) rfl fun _ => listed_delete)
  case deleteMem => exact good_deleteMem _ _
  case assignNew => exact good_assignNew _ _ _ _
  case require =>
    exact good_bind (good_value _ _) fun _ _ => good_ite (fun _ => good_pure)
      fun _ => good_error
  case assert => exact good_bind (good_value _ _) fun v _ => by
                   cases v; exact good_error; exact good_pure
  case revert => exact good_error
  case assumeFalse => exact good_error
  case revertData d => intro x h; obtain ⟨_, _, h⟩ := SessionLaw.bind_ok.1 h; cases h

/-! ## Combinators -/

/-- `Good` of a step, from every state. -/
def GoodStep (a : Observe.Step C Γ Δ) (r : Semantics.Panic.Step C Γ Δ) : Prop :=
  ∀ σ, Good σ.storage (·.st.storage) (a σ) (r σ)

theorem good_drop {Ξ : Ctx} {s : Storage C} {H H' : HTy} {a : Audit (Out C H Δ)}
    {r : EvalResult (Out C H Δ)} {f : Out C H Δ → Out C H' Ξ} (h : Good s (·.st.storage) a r)
    (e : ∀ o, (f o).st.storage = o.st.storage := by intro _; rfl) :
    Good s (·.st.storage) (a.map f) (r.map f) := good_map h fun o => (e o).symm

theorem good_seq {Ξ : Ctx} {a : Observe.Step C Γ Δ} {r : Semantics.Panic.Step C Γ Δ}
    {b : Observe.Step C Δ Ξ} {q : Semantics.Panic.Step C Δ Ξ} (h : GoodStep a r)
    (h' : GoodStep b q) : GoodStep (Observe.Run.seq a b) (Run.seq r q) := fun σ => by
  have e : Run.seq r q σ = r σ >>= fun o => (q o.st).map fun o' => ⟨o'.st, o.ext.trans o'.ext⟩ := by
    unfold Run.seq; cases r σ <;> rfl
  rw [e]
  exact good_bind (h σ) fun o _ => good_drop (h' o.st)

theorem good_call {Ξ ps rs : Ctx} (as : Args C Γ ps) (ret : CallRet Γ rs Δ)
    (hb : Ext (rs ++ ps) Ξ) {b : Observe.Step C (rs ++ ps) Ξ}
    {q : Semantics.Panic.Step C (rs ++ ps) Ξ} (h : GoodStep b q) :
    GoodStep (Observe.Run.call as ret hb b) (Run.call as ret hb q) := fun σ =>
  good_bind (good_args σ as) fun a _ =>
    good_bind (st := (·.st.storage)) (CallRet.enterT_storage ret (σ.withEnv a) ▸ h _)
      fun _ _ => good_pure

theorem good_receiverOp {E : Ty} (op : ReceiverOp C Γ E) (b : SPath C Γ (.array E)) :
    GoodStep (Observe.Run.receiverOp op b) (Run.receiverOp op b) := by
  cases op with
  | push v _ => exact good_pushStep b v
  | pop => exact good_popStep b

theorem good_pushAfter {E : Ty} (hv : Ext Γ Δ) {b : Observe.Step C Γ Δ}
    {q : Semantics.Panic.Step C Γ Δ} (h : GoodStep b q) (v : Src C Δ E)
    (ref : SRef C (.ref (.array E))) :
    GoodStep (Observe.Run.pushAfterPrefix hv b v ref) (Run.pushAfterPrefix hv q v ref) := fun σ =>
  good_bind (h σ) fun _ _ => good_bind (good_source _ _) fun _ _ =>
    good_ite (fun _ => good_error) fun _ => good_bind (st := id) good_push fun _ _ => good_pure

/-! ## Loops -/

theorem good_iterate {s : α → Storage C} {ab : α → Audit α} {ac : α → Audit Bool}
    {b : α → EvalResult α} {c : α → EvalResult Bool} (hb : ∀ x, Good (s x) s (ab x) (b x))
    (hc : ∀ x, Good (s x) (fun _ => s x) (ac x) (c x)) {n : Nat} {x : α} {r : EvalResult α}
    (done : Loop.iterN b c n x = .inr r) : Good (s x) s (Observe.Run.iterate ab ac n x) r := by
  induction n generalizing x with
  | zero => cases done
  | succ n ih =>
    rw [Loop.iterN, Loop.step] at done
    have step : r = (c x >>= fun v => if v then b x >>= fun _ => r else pure x) := by
      cases hc : c x with
      | error => rw [hc] at done; cases done; rfl
      | ok v =>
        rw [hc] at done
        cases v with
        | false => cases done; rfl
        | true => cases hb : b x with
          | error => simp only [hb] at done; cases done; rfl
          | ok => rfl
    rw [step]
    refine good_bind (hc x) fun v cv => ?_
    cases v with
    | false => exact good_pure
    | true => exact good_bind (hb x) fun y hy => ih (by simpa only [cv, hy] using done)

theorem good_loop (c : Val C Γ .bool) (hv : Ext Γ Δ) {b : Observe.Step C Γ Δ}
    {q : Semantics.Panic.Step C Γ Δ} (h : GoodStep b q) :
    GoodStep (fun σ => Observe.Run.loop (Replay.turns c hv q σ) c hv b σ) (Run.loop c hv q) := by
  intro σ
  by_cases done : ∃ n r, Loop.iterN
      (fun o : Out C σ.H Γ => (q o.st).map fun o' => ⟨o'.st.drop hv, o.ext.trans o'.ext⟩)
      (fun o => value o.st c) n ⟨σ, List.prefix_refl _⟩ = .inr r
  · have e : Replay.turns c hv q σ = Classical.choose done := dif_pos done
    obtain ⟨r, hr⟩ := Classical.choose_spec done
    show Good _ _ (Observe.Run.loop (Replay.turns c hv q σ) c hv b σ) _
    rw [e]
    unfold Run.loop
    rw [Loop.run_of_iterN hr]
    exact good_iterate (s := fun o : Out C σ.H Γ => o.st.storage)
      (fun o => good_drop (h o.st)) (fun o => good_value o.st c) hr
  · unfold Run.loop
    rw [Loop.run_diverge fun ⟨r, n, h⟩ => done ⟨n, r, h⟩]
    exact good_error

/-! ## Catching -/

theorem good_litBytes (bs : List UInt8) {b : Observe.Step C (.mem bytesR :: Γ) Δ}
    {q : Semantics.Panic.Step C (.mem bytesR :: Γ) Δ} (h : GoodStep b q) :
    GoodStep (Observe.Run.litBytes bs b) (Run.litBytes bs q) := by
  have writes : ∀ (bs : List UInt8) i,
      GoodStep (Observe.Run.litWrites bs i b) (Run.litWrites bs i q) := by
    intro bs
    induction bs with
    | nil => exact fun _ => h
    | cons w bs ih =>
      intro i
      rw [Observe.Run.litWrites, Run.litWrites]
      split
      · exact good_seq (good_assignMem _ _) (ih _)
      · exact h
  unfold Observe.Run.litBytes Run.litBytes
  split
  · exact good_seq (good_declMem _ _) (writes _ _)
  · exact good_seq (good_declMem _ _) h

/-- Two dispatches of one halt stand in every relation their branches stand in. -/
theorem catchHalt_rel {R : EvalResult α → EvalResult β → Prop} (halt : Halt Raised)
    {e : Unit → EvalResult α} {p : Semantics.Word → EvalResult α} {o : Unit → EvalResult α}
    {e' : Unit → EvalResult β} {p' : Semantics.Word → EvalResult β} {o' : Unit → EvalResult β}
    (he : R (e ()) (e' ())) (hp : ∀ c, R (p c) (p' c)) (ho : R (o ()) (o' ()))
    (herr : ∀ h, R (.error h) (.error h)) :
    R (Run.catchHalt halt e p o) (Run.catchHalt halt e' p' o') := by
  cases halt <;> simp only [Run.catchHalt] <;> repeat first | split | solve_by_elim

variable {ρ κ Γ₁ Γ₂ Γ₃ Γ₄ ps Γf : Ctx} (ec : ExtCall C Γ) (rets : Binders ρ) (as : Args C Γ ps)

theorem good_tryExternal {ok : Observe.Step C (ρ ++ Γ) Γ₁}
    {ok' : Semantics.Panic.Step C (ρ ++ Γ) Γ₁}
    {err : Observe.Step C Γ Γ₂} {err' : Semantics.Panic.Step C Γ Γ₂}
    {pnc : Observe.Step C (κ ++ Γ) Γ₃} {pnc' : Semantics.Panic.Step C (κ ++ Γ) Γ₃}
    {other : Observe.Step C Γ Γ₄} {other' : Semantics.Panic.Step C Γ Γ₄}
    (h₁ : Ext (ρ ++ Γ) Γ₁) (h₂ : Ext Γ Γ₂) (code : CodeBinder κ) (h₃ : Ext (κ ++ Γ) Γ₃)
    (h₄ : Ext Γ Γ₄) (hs : Ext (ρ ++ ps) Γf) (b : Observe.Step C (ρ ++ ps) Γf)
    (q : Semantics.Panic.Step C (ρ ++ ps) Γf) {self : Bool} {σ : State C Γ}
    (go : GoodStep ok ok') (ge : GoodStep err err') (gp : GoodStep pnc pnc')
    (gt : GoodStep other other') (ext : Replay.isSelf ec self σ = false) :
    Good σ.storage (·.st.storage)
      (Observe.Run.tryCall ec rets h₁ ok h₂ err code h₃ pnc h₄ other as hs b false σ)
      (Run.tryCall ec rets h₁ ok' h₂ err' code h₃ pnc' h₄ other' as hs q self σ) := by
  unfold Observe.Run.tryCall Run.tryCall
  refine good_ite (fun _ => good_error) fun nz => ?_
  simp only [Replay.isSelf, nz, decide_false, Bool.not_false, Bool.and_true] at ext
  simp only [ext, Bool.false_and, Bool.false_eq_true, if_false]
  rcases Semantics.lookupBy (ec.keyT σ) σ.tx.ext with _ | (_ | _ | _ | _)
  · exact good_error
  · exact good_bind (good_read (decode_erase _ _)) fun (_, _) _ => good_drop (go _)
  · exact good_drop (ge σ)
  · exact good_drop (gp _)
  · exact good_drop (gt σ)

theorem good_catchBytes (hs : Ext (ρ ++ ps) Γf) (b : Observe.Step C (ρ ++ ps) Γf)
    (q : Semantics.Panic.Step C (ρ ++ ps) Γf) {self : Bool} {σ : State C Γ} {s : Storage C}
    (ext : Replay.isSelf ec self σ = false) :
    Good s (fun _ => s) (Observe.Run.catchBytes ec rets as hs b false σ)
      (Run.catchBytes ec rets as hs q self σ) := by
  refine good_read ?_
  unfold Run.catchBytes
  rw [Observe.Run.catchBytes_result]
  unfold TRun.catchBytes
  split
  · rfl
  · rename_i nz
    simp only [Replay.isSelf, nz, decide_false, Bool.not_false, Bool.and_true] at ext
    simp only [ext, Bool.false_and, Bool.false_eq_true, if_false]
    rcases Semantics.lookupBy (ec.keyT σ) σ.tx.ext with _ | (_ | _ | _ | _) <;> rfl

theorem good_catchExternal (hs : Ext (ρ ++ ps) Γf) (b : Observe.Step C (ρ ++ ps) Γf)
    (q : Semantics.Panic.Step C (ρ ++ ps) Γf) {self : Bool} (kind : CatchKind)
    (h₁ : Ext (.mem bytesR :: Γ) Γ₁) {k : Observe.Step C (.mem bytesR :: Γ) Γ₁}
    {k' : Semantics.Panic.Step C (.mem bytesR :: Γ) Γ₁} {σ : State C Γ} (gk : GoodStep k k')
    (ext : Replay.isSelf ec self σ = false) :
    Good σ.storage (·.st.storage) (Observe.Run.catchData ec rets as hs b false kind h₁ k σ)
      (Run.catchData ec rets as hs q self kind h₁ k' σ) :=
  good_bind (good_catchBytes ec rets as hs b q ext) fun d _ => by
    cases kind.decode d with
    | none => exact good_error
    | some bs => exact good_drop (good_litBytes bs gk σ)

theorem tryCall_self {ok : Semantics.Panic.Step C (ρ ++ Γ) Γ₁} {err : Semantics.Panic.Step C Γ Γ₂}
    {pnc : Semantics.Panic.Step C (κ ++ Γ) Γ₃} {other : Semantics.Panic.Step C Γ Γ₄}
    (h₁ : Ext (ρ ++ Γ) Γ₁) (h₂ : Ext Γ Γ₂) (code : CodeBinder κ) (h₃ : Ext (κ ++ Γ) Γ₃)
    (h₄ : Ext Γ Γ₄) (hs : Ext (ρ ++ ps) Γf) {q : Semantics.Panic.Step C (ρ ++ ps) Γf} {self : Bool}
    {σ : State C Γ} (own : Replay.isSelf ec self σ = true) :
    Run.tryCall ec rets h₁ ok h₂ err code h₃ pnc h₄ other as hs q self σ =
      match Run.call as (.rets rets.toRet) hs q σ with
      | .ok o => (ok o.st).map fun o' =>
        ⟨o'.st.drop ((Ext.append Γ ρ).trans h₁), o.ext.trans o'.ext⟩
      | .error halt => Run.catchHalt halt
        (fun _ => (err σ).map fun o => ⟨o.st.drop h₂, o.ext⟩)
        (fun c => (pnc (σ.withEnv (TEnv.append κ (code.decodeT (H := σ.H) c) σ.env))).map
          fun o => ⟨o.st.drop ((Ext.append Γ κ).trans h₃), o.ext⟩)
        (fun _ => (other σ).map fun o => ⟨o.st.drop h₄, o.ext⟩) := by
  simp only [Replay.isSelf, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at own
  obtain ⟨⟨rfl, own⟩, nz⟩ := own
  unfold Run.tryCall
  rw [if_neg nz]
  simp only [own, Bool.true_and, if_true]
  rfl

/-! ## The induction -/

/-- The replay needs only that the observer it tags lists what the run changes. -/
theorem good_tag {a : Observe.Step C Γ Δ} {r : Semantics.Panic.Step C Γ Δ} {σ : State C Γ}
    (h : ∀ o, r σ = .ok o → Listed σ.storage o.st.storage (a σ).inputs.slots) :
    Good σ.storage (·.st.storage) (Replay.tag r a σ) (r σ) := fun o ho =>
  ⟨by simp only [Replay.tag, ho]; rfl, h o ho⟩

theorem GoodStep.tag {a : Observe.Step C Γ Δ} {r : Semantics.Panic.Step C Γ Δ}
    (h : GoodStep a r) : GoodStep (Replay.tag r a) r :=
  fun σ => good_tag fun o ho => (h σ o ho).2

theorem ok_map {f : α → β} {r : EvalResult α} {y : β} (h : r.map f = .ok y) :
    ∃ x, r = .ok x ∧ f x = y := by
  cases r <;> cases h; exact ⟨_, rfl, rfl⟩

theorem listed_left {s t : Storage C} {a b : Inputs} (h : Listed s t a.slots) :
    Listed s t (a.append b).slots := h.mono fun _ => List.mem_append_left _

theorem listed_right {s t : Storage C} {a b : Inputs} (h : Listed s t b.slots) :
    Listed s t (a.append b).slots := h.mono fun _ => List.mem_append_right _

mutual

/-- **The replay of a completed statement lists every word the statement changed.** -/
theorem good_statement : {Γ Δ : Ctx} → (s : Stmt C Γ Δ) → GoodStep (Replay.statement s) (Run.stmt s)
  | _, _, .ite c thn els => by
    rw [Replay.statement]
    refine .tag fun σ => ?_
    exact good_bind (good_value σ c) fun _ _ => good_ite
      (fun _ => good_drop (good_program thn σ)) fun _ => good_drop (good_program els σ)
  | _, _, .call _ as ret body => by
    rw [Replay.statement]; exact .tag (good_call as ret _ (good_program body))
  | _, _, .callRec _ _ as ret body => by
    rw [Replay.statement]; exact .tag (good_call as ret _ (good_program (body ())))
  | _, _, .callReceiver _ as r body op => by
    rw [Replay.statement]
    exact .tag fun σ => good_bind (good_call as _ _ (good_program body) σ) fun o _ =>
      good_bind (good_receiverOp _ _ o.st) fun _ _ => good_pure
  | _, _, .callReceiverPush _ as r body code v => by
    rw [Replay.statement]
    exact .tag fun σ => good_bind (good_call as _ _ (good_program body) σ) fun o _ =>
      good_drop (good_bind (good_path _ _) fun ref _ =>
        good_pushAfter _ (good_program code) v ref (o.st.drop (.push .refl)))
  | _, _, .loop _ c body => by
    rw [Replay.statement]; exact .tag (good_loop c _ (good_program body))
  | _, _, .block body => by
    rw [Replay.statement]; exact .tag fun σ => good_drop (good_program body σ)
  | _, _, .tryCall ec rets ok err code pnc other as body self => by
    rw [Replay.statement]
    intro σ
    refine good_tag fun o ho => ?_
    split
    · rename_i own
      rw [Run.stmt, tryCall_self ec rets as _ _ code _ _ _ own] at ho
      cases hc : Run.call as (.rets rets.toRet) body.ext (Run.program body) σ with
      | ok o₁ =>
        rw [hc] at ho
        obtain ⟨o₂, ho₂, rfl⟩ := ok_map ho
        exact (listed_left (good_call as _ _ (good_program body) σ o₁ hc).2).trans
          (listed_right (good_program ok o₁.st o₂ ho₂).2)
      | error halt =>
        rw [hc] at ho
        exact listed_right (catchHalt_rel halt
          (R := fun r q => ∀ o, r = .ok o → Listed σ.storage o.st.storage (Replay.after q id).slots)
          (fun _ h => by obtain ⟨o', h', rfl⟩ := ok_map h; exact (good_program err σ o' h').2)
          (fun _ _ h => by obtain ⟨o', h', rfl⟩ := ok_map h; exact (good_program pnc _ o' h').2)
          (fun _ h => by obtain ⟨o', h', rfl⟩ := ok_map h; exact (good_program other σ o' h').2)
          (fun _ _ h => by cases h) o ho)
    · exact (good_tryExternal ec rets as _ _ code _ _ _ _ _ (good_program ok) (good_program err)
        (good_program pnc) (good_program other) (Bool.eq_false_iff.2 ‹_›) o ho).2
  | _, _, .catchData ec rets as callee self kind _ body => by
    rw [Replay.statement]
    intro σ
    refine good_tag fun o ho => ?_
    split
    · obtain ⟨d, hd, ho⟩ := SessionLaw.bind_ok.1 ho
      rw [hd]
      split at ho
      · cases ho
      · rename_i bs hk
        obtain ⟨o', ho', rfl⟩ := ok_map ho
        refine listed_right ?_
        simp only [Replay.after, hk]
        exact (good_litBytes bs (good_program body) σ o' ho').2
    · exact (good_catchExternal ec rets as _ _ _ kind _ (good_program body)
        (Bool.eq_false_iff.2 ‹_›) o ho).2
  | _, _, .assign .. | _, _, .rebind .. | _, _, .assignLocal .. | _, _, .declLocal ..
  | _, _, .declStorage .. | _, _, .opAssign .. | _, _, .incDec .. | _, _, .pushOpAssign ..
  | _, _, .pushIncDec .. | _, _, .assignIncDec .. | _, _, .assignLocalPush .. | _, _, .push ..
  | _, _, .pop .. | _, _, .transfer .. | _, _, .send .. | _, _, .declMem .. | _, _, .rebindMem ..
  | _, _, .assignFromMem .. | _, _, .assignMem .. | _, _, .delete .. | _, _, .deleteMem ..
  | _, _, .assignNew .. | _, _, .require .. | _, _, .assert .. | _, _, .revert ..
  | _, _, .assumeFalse .. | _, _, .revertData .. => by
    rw [Replay.statement]; exact .tag (good_leaf _ rfl)

theorem good_program : {Γ Δ : Ctx} → (P : Prog C Γ Δ) → GoodStep (Replay.program P) (Run.program P)
  | _, _, .nil => by rw [Replay.program, Run.program]; exact fun σ => good_pure
  | _, _, .cons s P => by
    rw [Replay.program, Run.program]; exact good_seq (good_statement s) (good_program P)

end

end Solidity.Correctness.Panic.Preimages
