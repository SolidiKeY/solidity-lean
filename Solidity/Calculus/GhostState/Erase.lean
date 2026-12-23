import Solidity.Calculus.GhostState.Spec

/-!
# Noninterference: the erased program runs as the annotated one

`GProg.run_erase`: forget the ghost state an annotated program ends with, and
what is left is the typed run of its erasure, the state of a normal end
(storage, transient cells, memory, locals, ledger, own balance) and the halt
alike (a revert and its data, a panic, exhaustion, divergence).  Each
combinator of `GRun` is shown to refine the one of `TRun` it copies
(`Refines`); a loop by a map of its iterations (`loop_map`).

So a statement that names no ghost variable carries over (`sat_modal_base`),
and ghost code alone ends normally where it starts (`GProg.run_ghostOnly`).
-/

namespace Solidity.GhostState

variable {C : Contract} {F : GCtx} {Γ : Ctx} {Δ : GCtx}

/-- `s'` is `s` once the ghost state is forgotten, wherever it starts. -/
def Refines {Γ' : Ctx} {Δ' : GCtx} (s' : GStep C F Γ Δ Γ' Δ') (s : TStep C Γ Γ') : Prop :=
  ∀ σ g, (s' σ g).map Prod.fst = s σ

section Loop

variable {α β : Type} (p : α → β) {body' : α → TRes α} {c' : α → TRes Bool}
  {body : β → TRes β} {c : β → TRes Bool}

/-- One turn of a mapped loop is the turn of the loop. -/
private theorem step_map (hb : ∀ a, (body' a).map p = body (p a)) (hc : ∀ a, c' a = c (p a))
    (a : α) : TLoop.step body c (p a) =
      (TLoop.step body' c' a).elim (fun t => .inl (p t)) (fun r => .inr (r.map p)) := by
  unfold TLoop.step
  rw [← hc a, ← hb a]
  cases c' a with
  | error => rfl
  | ok b => cases b with
    | false => rfl
    | true => cases body' a <;> rfl

/-- `n` turns of a mapped loop are `n` turns of the loop. -/
private theorem iterN_map (hb : ∀ a, (body' a).map p = body (p a)) (hc : ∀ a, c' a = c (p a)) :
    (n : Nat) → (a : α) → TLoop.iterN body c n (p a) =
      (TLoop.iterN body' c' n a).elim (fun t => .inl (p t)) (fun r => .inr (r.map p))
  | 0, _ => rfl
  | n + 1, a => by
    unfold TLoop.iterN
    rw [step_map p hb hc a]
    cases TLoop.step body' c' a with
    | inl t => exact iterN_map hb hc n t
    | inr r => rfl

/-- A loop whose iterations map to another's runs to the image of its
outcome, a divergence included. -/
theorem loop_map (hb : ∀ a, (body' a).map p = body (p a)) (hc : ∀ a, c' a = c (p a)) (a : α) :
    (TLoop.run body' c' a).map p = TLoop.run body c (p a) := by
  by_cases h : ∃ r n, TLoop.iterN body' c' n a = .inr r
  · obtain ⟨r, n, h⟩ := h
    rw [TLoop.run_of_iterN h]
    refine (TLoop.run_of_iterN (n := n) ?_).symm
    rw [iterN_map p hb hc, h]
    rfl
  · have h' : ¬ ∃ r n, TLoop.iterN body c n (p a) = .inr r := by
      rintro ⟨r, n, hn⟩
      rw [iterN_map p hb hc] at hn
      cases hi : TLoop.iterN body' c' n a with
      | inl t => rw [hi] at hn; exact nomatch hn
      | inr r' => exact h ⟨r', n, hi⟩
    rw [TLoop.run, dif_neg h, TLoop.run, dif_neg h']
    rfl

end Loop

namespace Refines

/-- A scope left forgets its ghost locals. -/
private theorem leave_map {Γ₁ : Ctx} {Δ₁ : GCtx} {H H' : HTy} (h : Ext Γ Γ₁) (k : GExt Δ Δ₁)
    (e : H <+: H') {r' : TRes (Out C H' Γ₁ × GSt F Δ₁)} {r : TRes (Out C H' Γ₁)}
    (hr : r'.map Prod.fst = r) :
    (r'.map (GRun.leave h k e)).map Prod.fst =
      r.map fun o => (⟨o.st.drop h, e.trans o.ext⟩ : Out C H Γ) := by
  subst hr; cases r' <;> rfl

/-- `total += v;`, no ghost code in it. -/
theorem code {Γ' : Ctx} (s : TStep C Γ Γ') :
    Refines (GRun.code (F := F) (Δ := Δ) s) s := by
  intro σ g; unfold GRun.code; cases s σ <;> rfl

/-- The empty sequence. -/
theorem nil : Refines (GRun.nil (F := F) (Δ := Δ)) (TRun.nil (C := C) (Γ := Γ)) :=
  fun _ _ => rfl

/-- `s; P`: ghost code in either part erases. -/
theorem seq {Γ₁ Γ₂ : Ctx} {Δ₁ Δ₂ : GCtx} {s' : GStep C F Γ Δ Γ₁ Δ₁} {s : TStep C Γ Γ₁}
    {P' : GStep C F Γ₁ Δ₁ Γ₂ Δ₂} {P : TStep C Γ₁ Γ₂} (hs : Refines s' s) (hP : Refines P' P) :
    Refines (GRun.seq s' P') (TRun.seq s P) := by
  intro σ g
  unfold GRun.seq TRun.seq
  rw [← hs σ g]
  rcases s' σ g with e | ⟨o, g₁⟩
  · rfl
  · show (P' o.st g₁ >>= _ : TRes _).map _ = (P o.st).map _
    rw [← hP o.st g₁]
    cases P' o.st g₁ <;> rfl

/-- **A ghost statement does nothing at run time.** -/
theorem ghost {Γ₂ : Ctx} {Δ₁ Δ₂ : GCtx} (s : GhostStmt (Read C Γ) F Δ Δ₁)
    {P' : GStep C F Γ Δ₁ Γ₂ Δ₂} {P : TStep C Γ Γ₂} (hP : Refines P' P) :
    Refines (GRun.seq (GRun.ghost s) P') P := by
  intro σ g
  show (P' σ (s.run (Read.eval σ) g) >>= _ : TRes _).map _ = P σ
  rw [← hP σ (s.run (Read.eval σ) g)]
  cases P' σ (s.run (Read.eval σ) g) <;> rfl

/-- `if (c) { ghost h := e; … } else { … }` -/
theorem ite {Γ₁ Γ₂ : Ctx} {Δ₁ Δ₂ : GCtx} (c : Val C Γ .bool) {h₁ : Ext Γ Γ₁} {k₁ : GExt Δ Δ₁}
    {t' : GStep C F Γ Δ Γ₁ Δ₁} {t : TStep C Γ Γ₁} {h₂ : Ext Γ Γ₂} {k₂ : GExt Δ Δ₂}
    {e' : GStep C F Γ Δ Γ₂ Δ₂} {e : TStep C Γ Γ₂} (ht : Refines t' t) (he : Refines e' e) :
    Refines (GRun.ite c h₁ k₁ t' h₂ k₂ e') (TRun.ite c h₁ t h₂ e) := by
  intro σ g
  unfold GRun.ite TRun.ite
  cases c.evalT σ with
  | error => rfl
  | ok v =>
    show (if boolT v then _ else _ : TRes _).map _ = (if boolT v then _ else _ : TRes _)
    cases boolT v
    · exact leave_map _ _ _ (he σ g)
    · exact leave_map _ _ _ (ht σ g)

/-- `while (c) { ghost h := e; … }`, a run that diverges included. -/
theorem loop {Γ₁ : Ctx} {Δ₁ : GCtx} (c : Val C Γ .bool) {h : Ext Γ Γ₁} {k : GExt Δ Δ₁}
    {b' : GStep C F Γ Δ Γ₁ Δ₁} {b : TStep C Γ Γ₁} (hb : Refines b' b) :
    Refines (GRun.loop c h k b') (TRun.loop c h b) := by
  intro σ g
  unfold GRun.loop TRun.loop
  exact loop_map (α := Out C σ.H Γ × GSt F Δ) (β := Out C σ.H Γ) Prod.fst
    (body' := fun o => (b' o.1.st o.2).map (GRun.leave h k o.1.ext))
    (body := fun o => (b o.st).map fun o' => ⟨o'.st.drop h, o.ext.trans o'.ext⟩)
    (c' := fun o => c.evalT o.1.st) (c := fun o => c.evalT o.st)
    (fun a => leave_map h k a.1.ext (hb a.1.st a.2)) (fun _ => rfl)
    (⟨σ, List.prefix_refl _⟩, g)

/-- `{ ghost h := e; … }` -/
theorem block {Γ₁ : Ctx} {Δ₁ : GCtx} {h : Ext Γ Γ₁} {k : GExt Δ Δ₁}
    {b' : GStep C F Γ Δ Γ₁ Δ₁} {b : TStep C Γ Γ₁} (hb : Refines b' b) :
    Refines (GRun.block h k b') (TRun.block h b) := fun σ g => leave_map _ _ _ (hb σ g)

/-- `f(v);`, ghost code in the body of `f`. -/
theorem call {Γ' ps rs Γf : Ctx} {Δf : GCtx} (args : Args C Γ ps) (ret : CallRet Γ rs Γ')
    {h : Ext (rs ++ ps) Γf} {b' : GStep C F (rs ++ ps) [] Γf Δf} {b : TStep C (rs ++ ps) Γf}
    (hb : Refines b' b) :
    Refines (GRun.call (Δ := Δ) args ret h b') (TRun.call args ret h b) := by
  intro σ g
  unfold GRun.call TRun.call
  cases args.evalT σ with
  | error => rfl
  | ok a =>
    show (b' _ _ >>= _ : TRes _).map _ = (b _ >>= _ : TRes _)
    rw [← hb _ ⟨g.fields, ()⟩]
    cases b' (ret.enterT (σ.withEnv a)).st ⟨g.fields, ()⟩ <;> rfl

/-- `f(v).pop();`, ghost code in the body of `f`. -/
theorem callReceiver {ps Γf : Ctx} {Δf : GCtx} {E : Ty} (args : Args C Γ ps) (r : Var)
    {h : Ext ([.alias (.array E)] ++ ps) Γf}
    {b' : GStep C F ([.alias (.array E)] ++ ps) [] Γf Δf}
    {b : TStep C ([.alias (.array E)] ++ ps) Γf} (op : ReceiverOp C Γ E) (hb : Refines b' b) :
    Refines (GRun.callReceiver (Δ := Δ) args r h b' op) (TRun.callReceiver args r h b op) := by
  intro σ g
  unfold GRun.callReceiver TRun.callReceiver
  rw [← call args (.storage (.array E) r) hb σ g]
  rcases GRun.call args (.storage (.array E) r) h b' σ g with e | ⟨o, g₁⟩
  · rfl
  · show (TRun.receiverOp _ _ o.st >>= _ : TRes _).map _ = (TRun.receiverOp _ _ o.st >>= _ : TRes _)
    cases TRun.receiverOp (op.wk (.drop .refl)) (.alias .here) o.st <;> rfl

/-- `f(v).push(e);`, ghost code in the body of `f`. -/
theorem callReceiverPush {ps Γf Γv : Ctx} {Δf Δv : GCtx} {E : Ty} (args : Args C Γ ps) (r : Var)
    {hb : Ext ([.alias (.array E)] ++ ps) Γf}
    {b' : GStep C F ([.alias (.array E)] ++ ps) [] Γf Δf}
    {b : TStep C ([.alias (.array E)] ++ ps) Γf} {he : Ext Γ Γv} {k : GExt Δ Δv}
    {s' : GStep C F Γ Δ Γv Δv} {s : TStep C Γ Γv} (value : Src C Γv E)
    (h : Refines b' b) (hs : Refines s' s) :
    Refines (GRun.callReceiverPush args r hb b' he k s' value)
      (TRun.callReceiverPush args r hb b he s value) := by
  intro σ g
  unfold GRun.callReceiverPush TRun.callReceiverPush TRun.afterReceiverPrefix TRun.pushAfterPrefix
  rw [← call args (.storage (.array E) r) h σ g]
  rcases GRun.call args (.storage (.array E) r) hb b' σ g with e | ⟨a, g₁⟩
  · rfl
  dsimp only [bind, Except.bind, Except.map]
  cases SPath.resolveT a.st (.alias .here) with
  | error => rfl
  | ok ref =>
    dsimp only
    rw [← hs (a.st.drop (.push .refl)) g₁]
    rcases s' (a.st.drop (.push .refl)) g₁ with e | ⟨b, g₂⟩
    · rfl
    dsimp only [Except.map]
    cases value.valueT b.st with
    | error => rfl
    | ok v =>
      dsimp only
      cases b.st.storage.full ref with
      | true => rfl
      | false => cases TRes.ofOpt (b.st.storage.push ref fun _ => some v.strip) <;> rfl

/-- `try t.f(v) returns (uint r) { … } catch { … }`, ghost code in every
clause and in a self-call's body. -/
theorem tryCall {ρ κ Γ₁ Γ₂ Γ₃ Γ₄ ps Γf : Ctx} {Δ₁ Δ₂ Δ₃ Δ₄ Δf : GCtx} (call : ExtCall C Γ)
    (rets : Binders ρ)
    {h₁ : Ext (ρ ++ Γ) Γ₁} {k₁ : GExt Δ Δ₁} {ok' : GStep C F (ρ ++ Γ) Δ Γ₁ Δ₁}
    {ok : TStep C (ρ ++ Γ) Γ₁}
    {h₂ : Ext Γ Γ₂} {k₂ : GExt Δ Δ₂} {err' : GStep C F Γ Δ Γ₂ Δ₂} {err : TStep C Γ Γ₂}
    (code : CodeBinder κ)
    {h₃ : Ext (κ ++ Γ) Γ₃} {k₃ : GExt Δ Δ₃} {pnc' : GStep C F (κ ++ Γ) Δ Γ₃ Δ₃}
    {pnc : TStep C (κ ++ Γ) Γ₃}
    {h₄ : Ext Γ Γ₄} {k₄ : GExt Δ Δ₄} {other' : GStep C F Γ Δ Γ₄ Δ₄} {other : TStep C Γ Γ₄}
    (sargs : Args C Γ ps) {hs : Ext (ρ ++ ps) Γf} {sbody' : GStep C F (ρ ++ ps) [] Γf Δf}
    {sbody : TStep C (ρ ++ ps) Γf} (self : Bool)
    (ho : Refines ok' ok) (he : Refines err' err) (hp : Refines pnc' pnc)
    (ht : Refines other' other) (hb : Refines sbody' sbody) :
    Refines
      (GRun.tryCall call rets h₁ k₁ ok' h₂ k₂ err' code h₃ k₃ pnc' h₄ k₄ other' sargs hs
        sbody' self)
      (TRun.tryCall call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody self) := by
  intro σ g
  delta GRun.tryCall TRun.tryCall
  dsimp only
  split
  · rfl
  split
  · rw [← Refines.call sargs (.rets rets.toRet) hb σ g]
    rcases GRun.call sargs (.rets rets.toRet) hs sbody' σ g with e | ⟨o, g₁⟩
    · cases e with
      | revert => exact leave_map _ _ _ (ht σ g)
      | panic => exact leave_map _ _ _ (hp _ g)
      | diverge => rfl
      | exhausted => rfl
      | revertWith d =>
        dsimp only [Except.map]
        cases Semantics.decodeError d with
        | some _ => exact leave_map _ _ _ (he σ g)
        | none =>
          dsimp only
          cases Semantics.decodePanic d with
          | some c => exact leave_map _ _ _ (hp _ g)
          | none => exact leave_map _ _ _ (ht σ g)
    · exact leave_map _ _ _ (ho o.st g₁)
  · rcases Semantics.lookupBy (call.keyT σ) σ.tx.ext with _ | (vs | _ | _ | _)
    · rfl
    · dsimp only
      cases rets.decodeT (H := σ.H) vs with
      | error => rfl
      | ok r => exact leave_map _ _ _ (ho (σ.withEnv (TEnv.append ρ r.1 σ.env)) g)
    · exact leave_map _ _ _ (he σ g)
    · exact leave_map _ _ _ (hp _ g)
    · exact leave_map _ _ _ (ht σ g)

/-- `catch (bytes memory d) { ghost h := e; … }` -/
theorem catchData {ρ ps Γf Γ₁ : Ctx} {Δ₁ : GCtx} (c : ExtCall C Γ) (rets : Binders ρ)
    (sargs : Args C Γ ps) (hs : Ext (ρ ++ ps) Γf) (sbody : TStep C (ρ ++ ps) Γf) (self : Bool)
    (kind : CatchKind) {h : Ext (.mem bytesR :: Γ) Γ₁} {k : GExt Δ Δ₁}
    {b' : GStep C F (.mem bytesR :: Γ) Δ Γ₁ Δ₁} {b : TStep C (.mem bytesR :: Γ) Γ₁}
    (hb : Refines b' b) :
    Refines (GRun.catchData c rets sargs hs sbody self kind h k b')
      (TRun.catchData c rets sargs hs sbody self kind h b) := by
  intro σ g
  unfold GRun.catchData TRun.catchData
  cases TRun.catchBytes c rets sargs hs sbody self σ with
  | error => rfl
  | ok d =>
    dsimp only [bind, Except.bind]
    cases kind.decode d with
    | none => rfl
    | some bs =>
      dsimp only
      rw [TRun.litBytesT_seq bs b]
      unfold TRun.seq
      cases TRun.litBytesT bs TRun.nil σ with
      | error => rfl
      | ok o =>
        dsimp only
        rw [leave_map _ _ _ (hb o.st g)]
        cases b o.st <;> rfl

end Refines

mutual

/-- An annotated statement forgets to its erasure. -/
theorem GStmt.refines : {Γ : Ctx} → {Δ : GCtx} → {Γ' : Ctx} → (s : GStmt C F Γ Δ Γ') →
    Refines s.run s.erase.runR
  | _, _, _, .code s => by
    unfold GStmt.run GStmt.erase
    exact .code _
  | _, _, _, .ite c thn els => by
    unfold GStmt.run GStmt.erase
    exact .ite c thn.refines els.refines
  | _, _, _, .loop _ c body => by
    unfold GStmt.run GStmt.erase
    exact .loop c body.refines
  | _, _, _, .block body => by
    unfold GStmt.run GStmt.erase
    exact .block body.refines
  | _, _, _, .call _ args ret body => by
    unfold GStmt.run GStmt.erase
    exact .call args ret body.refines
  | _, _, _, .callRec _ _ args ret body => by
    unfold GStmt.run GStmt.erase
    exact .call args ret (body ()).refines
  | _, _, _, .tryCall call rets ok err code pnc other sargs sbody self => by
    unfold GStmt.run GStmt.erase
    exact .tryCall call rets code sargs self ok.refines err.refines pnc.refines other.refines
      sbody.refines
  | _, _, _, .callReceiver _ args r body op => by
    unfold GStmt.run GStmt.erase
    exact .callReceiver args r op body.refines
  | _, _, _, .callReceiverPush _ args r body code value => by
    unfold GStmt.run GStmt.erase
    exact .callReceiverPush args r value body.refines code.refines
  | _, _, _, .catchData c rets sargs sbody self kind _ body => by
    unfold GStmt.run GStmt.erase
    exact .catchData c rets sargs _ _ self kind body.refines

/-- An annotated program forgets to its erasure. -/
theorem GProg.refines : {Γ : Ctx} → {Δ : GCtx} → {Γ' : Ctx} → {Δ' : GCtx} →
    (P : GProg C F Γ Δ Γ' Δ') → Refines P.run P.erase.runR
  | _, _, _, _, .nil => by
    unfold GProg.run GProg.erase
    exact .nil
  | _, _, _, _, .stmt s P => by
    unfold GProg.run GProg.erase
    exact .seq s.refines P.refines
  | _, _, _, _, .ghost s P => by
    unfold GProg.run GProg.erase
    exact .ghost s P.refines

end

/-- **Noninterference**: the annotated program, its ghost state forgotten,
runs as its erasure from every runtime and ghost state. -/
theorem GProg.run_erase {Γ' : Ctx} {Δ' : GCtx} (P : GProg C F Γ Δ Γ' Δ') (σ : State C Γ)
    (g : GSt F Δ) : (P.run σ g).map Prod.fst = Prog.run σ P.erase :=
  P.refines σ g

/-- A program of ghost code alone ends where it starts. -/
theorem GProg.run_ghostOnly {Δ' : GCtx} (P : GProg C F Γ Δ Γ Δ') (h : P.erase = .nil)
    (σ : State C Γ) (g : GSt F Δ) :
    ∃ g', P.run σ g = .ok (⟨σ, List.prefix_refl _⟩, g') := by
  have hr := P.run_erase σ g
  rw [h, Prog.run_nil] at hr
  cases hp : P.run σ g with
  | error e => rw [hp] at hr; exact nomatch hr
  | ok o =>
    rw [hp] at hr
    obtain ⟨o, g'⟩ := o
    exact ⟨g', congrArg (fun o => (.ok (o, g') : TRes _)) (Except.ok.inj hr)⟩

/-- A run mapped, its postcondition read through the map. -/
theorem afterRunTR_map {α β : Type} (m : Modality) (p : β → Prop) (f : α → β) (r : TRes α) :
    m.afterRunTR p (r.map f) ↔ m.afterRunTR (fun a => p (f a)) r := by
  unfold Modality.afterRunTR
  rcases r with e | a
  · cases e <;> simp [Except.map]
  · simp [Except.map]

/-- **What a ghost-free property says of the annotated program is what it
says of the erased one.** -/
theorem sat_modal_base {Γ' : Ctx} {Δ' : GCtx} (m : Modality) (P : GProg C F Γ Δ Γ' Δ')
    (φ : Spec C Γ') (σ : State C Γ) (g : GSt F Δ) :
    (GSpec.modal m P (.base φ)).sat σ g ↔ (specModal m P.erase φ).sat σ := by
  rw [specModal_sat, ← P.run_erase σ g, afterRunTR_map]
  rfl

end Solidity.GhostState
