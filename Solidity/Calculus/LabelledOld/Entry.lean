import Solidity.Calculus.LabelledOld.Sound

/-!
# The entry label is today's `\old`

A function contract (`FunContract`) reads `\old` as the snapshots `Olds` between
the return variables and the parameters.  A claim at the label `entry` reads
the same pair on top of all the locals.  `Ren.olds` moves one to the other,
and `funContract_iff_entry` says that a contract holds exactly where its
postcondition, read as a claim at `entry`, holds after the body, whatever
labels the body captures on the way.
-/

namespace Solidity.LabelledOld

open Solidity.Decide (Ren)

variable {C : Contract}

/-- **No label captures the entry again**: a run leaves it as it was. -/
theorem Labelled.run_entry : {Γ Γ' : Ctx} → (P : Labelled C Γ Γ') → (s : Config C Γ) →
    ∀ t, P.run s = .ok t → t.2 .entry = s.2 .entry
  | _, _, .nil, _, _, h => by cases h; rfl
  | _, _, .code P Q, s, t, h => by
    change Except.bind (Prog.runSt s.1 P) _ = _ at h
    cases hP : Prog.runSt s.1 P with
    | error => rw [hP] at h; cases h
    | ok τ => rw [hP] at h; exact run_entry Q (τ, s.2) t h
  | _, _, .label L Q, s, t, h => run_entry Q (s.1, s.2.capture (.named L) s.1) t h
  | _, _, .assert _ Q, s, t, h => run_entry Q s t h
  | _, _, .ite c thn els Q, s, t, h => by
    change Except.bind (Except.bind (c.evalT s.1) _) _ = _ at h
    cases hc : c.evalT s.1 with
    | error => rw [hc] at h; cases h
    | ok v =>
      rw [hc] at h
      cases v with
      | true =>
        change Except.bind ((thn.run s).map _) _ = _ at h
        cases hr : thn.run s with
        | error => rw [hr] at h; cases h
        | ok u => rw [hr] at h; exact (run_entry Q _ t h).trans (run_entry thn s u hr)
      | false =>
        change Except.bind ((els.run s).map _) _ = _ at h
        cases hr : els.run s with
        | error => rw [hr] at h; cases h
        | ok u => rw [hr] at h; exact (run_entry Q _ t h).trans (run_entry els s u hr)
  | _, _, .loop I c body Q, s, t, h => by
    change Except.bind (TLoop.run _ _ s) _ = _ at h
    have hl : ∀ u, TLoop.run (fun s => (body.run s).map (Labelled.dropC body.ext))
        (fun s => c.evalT s.1) s = .ok u → u.2 .entry = s.2 .entry := by
      refine TLoop.run_induct (P := fun u : Config C _ => u.2 .entry = s.2 .entry)
        (Q := fun r => ∀ u, r = .ok u → u.2 .entry = s.2 .entry) rfl (fun u hu => ?_)
        (fun _ h => (by cases h))
      unfold TLoop.step
      dsimp only
      cases c.evalT u.1 with
      | error => exact fun _ h => (by cases h)
      | ok b =>
        cases b with
        | false => exact fun _ h => (by cases h; exact hu)
        | true =>
          have hb := run_entry body u
          revert hb
          cases body.run u with
          | error => exact fun _ _ h => (by cases h)
          | ok v => exact fun hb => (hb v rfl).trans hu
    cases hr : TLoop.run (fun s => (body.run s).map (Labelled.dropC body.ext))
        (fun s => c.evalT s.1) s with
    | error => rw [hr] at h; cases h
    | ok u => rw [hr] at h; exact (run_entry Q u t h).trans (hl u hr)

/-- One more local under the snapshots. -/
def underOlds (Δ : Ctx) (u : LTy) : Ren (Olds ++ Δ) (Olds ++ (u :: Δ)) :=
  consRen .here (consRen (.there .here) ⟨fun j => .there (.there (.there j))⟩)

theorem get_underOlds {H : HTy} {Δ : Ctx} {u t : LTy} (i : Idx (Olds ++ Δ) t)
    (n : Ledger) (s : Storage C) (v : u.TDenote C H) (E : TEnv C H Δ) :
    TEnv.get ((underOlds Δ u).f i) (TEnv.olds n s ((v, E) : TEnv C H (u :: Δ))) =
      TEnv.get i (TEnv.olds n s E) := by
  cases i with
  | here => rfl
  | there i => cases i with
    | here => rfl
    | there j => rfl

/-- **The snapshots moved to the top**: from the frame a contract's
postcondition reads (returns, `Olds`, parameters) to the frame of a claim at
`entry` (`Olds`, returns, parameters). -/
def Ren.olds : (rs ps : Ctx) → Ren (rs ++ (Olds ++ ps)) (Olds ++ (rs ++ ps))
  | [], _ => ⟨fun i => i⟩
  | u :: rs, ps => consRen (.there (.there .here)) ⟨fun i => (underOlds _ u).f ((Ren.olds rs ps).f i)⟩

theorem TEnv.eq_of_get {H : HTy} : {Γ : Ctx} → (a b : TEnv C H Γ) →
    (∀ (t : LTy) (i : Idx Γ t), TEnv.get i a = TEnv.get i b) → a = b
  | [], _, _, _ => rfl
  | _ :: _, _, _, h => Prod.ext (h _ .here) (TEnv.eq_of_get _ _ fun t i => h t (.there i))

theorem TEnv.pull_olds {H : HTy} (n : Ledger) (s : Storage C) (ps : Ctx) : (rs : Ctx) →
    (E : TEnv C H (rs ++ ps)) →
    Solidity.Decide.TEnv.pull (Ren.olds rs ps) (TEnv.olds n s E) =
      TEnv.append rs (TEnv.take rs E) (TEnv.olds n s (TEnv.drop (Ext.append ps rs) E))
  | [], E => TEnv.eq_of_get _ _ fun _ i => by rw [Solidity.Decide.TEnv.get_pull]; rfl
  | u :: rs, E => by
    refine Prod.ext rfl (Eq.trans (TEnv.eq_of_get _ _ fun t i => ?_) (pull_olds n s ps rs E.2))
    show TEnv.get (.there i) (Solidity.Decide.TEnv.pull (Ren.olds (u :: rs) ps) (TEnv.olds n s E)) = _
    rw [Solidity.Decide.TEnv.get_pull, Solidity.Decide.TEnv.get_pull]
    exact get_underOlds ((Ren.olds rs ps).f i) n s E.1 E.2

/-- A contract's postcondition reads what its reading at `entry` reads. -/
theorem holds_withOlds {rs ps : Ctx} {ens : Fml C (rs ++ (Olds ++ ps))}
    {ens' : Fml C (Olds ++ (rs ++ ps))} (h : ens.ren? (Ren.olds rs ps) = some ens')
    (σ : State C ps) (τ : State C (rs ++ ps)) (H : History C) (hH : H .entry = some (σ.storage, σ.net)) :
    holds (τ.withOlds rs σ.net σ.storage) ens ↔ (TwoState.since ens' .entry).Holds (τ, H) := by
  have hp : (τ.withEnv (TEnv.olds σ.net σ.storage τ.env)).pull (Ren.olds rs ps) =
      τ.withOlds rs σ.net σ.storage := by
    show State.withEnv _ (Solidity.Decide.TEnv.pull _ (TEnv.olds σ.net σ.storage τ.env)) = _
    rw [TEnv.pull_olds]
    rfl
  rw [← hp, ← Fml.holds_ren ens (Ren.olds rs ps) h]
  have hr : recall H τ [.entry] = some (τ.withEnv (TEnv.olds σ.net σ.storage τ.env)) := by
    simp only [recall, hH, Option.bind_some, Option.map_some]
  exact ⟨fun hx => ⟨_, hr, hx⟩, fun ⟨_, e, hx⟩ => Option.some.inj (hr.symm.trans e) ▸ hx⟩

/-- **The entry label agrees with today's `\old`**: a contract of a labelled
body's program holds exactly where the body, run with its captures, ends
where the postcondition holds as a claim at `entry`.  The two readings of
`r == \old(total) + 1` are one, under either modality. -/
theorem funContract_iff_entry {Γ rs Γ' ps Γf : Ctx} {ret : CallRet Γ rs Γ'} {P : Labelled C (rs ++ ps) Γf}
    {req : Fml C ps} {ens : Fml C (rs ++ (Olds ++ ps))} {ens' : Fml C (Olds ++ (rs ++ ps))}
    (h : ens.ren? (Ren.olds rs ps) = some ens') (m : Modality) :
    FunContract ret P.erase req ens m ↔ ∀ σ : State C ps, holds σ req →
      m.afterRunTR (TwoState.since ens' .entry).Holds
        ((P.run ((ret.enterT σ).st, History.entry σ)).map (Labelled.dropC P.ext)) := by
  refine forall_congr' fun σ => imp_congr_right fun _ => ?_
  have he := P.run_erase ((ret.enterT σ).st, History.entry σ)
  have hk := P.run_entry ((ret.enterT σ).st, History.entry σ)
  have hm : ((Prog.run (ret.enterT σ).st P.erase).map fun o => o.st.drop P.erase.ext) =
      (Prog.runSt (ret.enterT σ).st P.erase).map (State.drop P.erase.ext) := by
    unfold Prog.runSt
    cases Prog.run (ret.enterT σ).st P.erase <;> rfl
  have hne : ∀ r : TRes (Config C Γf), ((r.map Prod.fst).map (State.drop P.erase.ext) ≠ .error .panic) ↔
      r.map (Labelled.dropC P.ext) ≠ .error .panic := by
    intro r
    cases r with
    | error e => exact not_congr ⟨fun h => (by cases h; rfl), fun h => (by cases h; rfl)⟩
    | ok t => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  rw [hm, ← he]
  revert hk
  cases P.run ((ret.enterT σ).st, History.entry σ) with
  | error e => exact fun _ => by cases m <;> exact and_congr Iff.rfl (hne (.error e))
  | ok t =>
    intro hk
    have hx := holds_withOlds h σ (t.1.drop P.ext) t.2 ((hk t rfl).trans (by simp [History.entry, History.capture]))
    cases m <;> exact and_congr hx (hne (.ok t))

end Solidity.LabelledOld
