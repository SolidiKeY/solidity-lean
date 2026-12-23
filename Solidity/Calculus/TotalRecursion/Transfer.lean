import Solidity.Calculus.TotalRecursion.Basic
import Solidity.Semantics.RunFuel
import Solidity.Semantics.Ends

/-!
# From divergent bottom frames to exhausted ones

The diamond accepts an exhausted run but no divergent one.  So the calculus
proves a group's contract on `diverges` for a bottom frame, and a run that
returns there returns the same on `Prog.recBase` (`Unbounded.returns`): it
never reached the bottom frame.
-/

namespace Solidity.TotalRecursion

variable {C : Contract}

/-- A result that is not exhausted. -/
def Quiet {α : Type} (t : TRes α) : Prop := t ≠ .error .exhausted

theorem Quiet.bind {α β : Type} {t : TRes α} (h : Quiet t) {k : α → TRes β}
    (hk : ∀ a, Quiet (k a)) : Quiet (t >>= k) := by
  cases t with
  | ok a => exact hk a
  | error e => exact fun h' => h (by cases h'; rfl)

theorem Quiet.map {α β : Type} {t : TRes α} (h : Quiet t) (k : α → β) : Quiet (t.map k) := by
  cases t with
  | ok a => exact nofun
  | error e => exact fun h' => h (by cases h'; rfl)

theorem Quiet.ok {α : Type} (a : α) : Quiet (Except.ok a : TRes α) := nofun

theorem Quiet.ofOpt {α : Type} (x : Option α) : Quiet (TRes.ofOpt x) := (TRes.Ends.ofOpt x).2

theorem path_quiet {Γ : Ctx} (σ : State C Γ) {R : RefTy} (p : SPath C Γ (.ref R)) :
    Quiet ((ARhs.path p).evalT σ) := Quiet.bind (SPath.resolveT_ends σ p).2 fun _ => Quiet.ok _

theorem quietStmt_run {Γ Γ' : Ctx} (s : Stmt C Γ Γ') (h : quietStmt s = true) (σ : State C Γ) :
    Quiet (s.runR σ) := by
  cases s
  case assign l r =>
    exact (Quiet.bind (Src.valueT_ends σ r).2 fun _ => Quiet.bind (Loc.resolveT_ends σ l).2 fun _ =>
      (Quiet.ofOpt _).bind fun _ => Quiet.ok _)
  case assignLocal i r => exact Quiet.bind (Val.evalT_ends σ r).2 fun _ => Quiet.ok _
  case opAssign op _ _ l r =>
    exact Quiet.bind (Val.evalT_ends σ r).2 fun _ => (OpLoc.storeT_ends σ op l _).2
  case incDec _ op _ l => exact Quiet.bind (OpLoc.bumpT_ends σ op l).2 fun _ => Quiet.ok _
  case assignIncDec _ op _ _ l _ => exact Quiet.bind (OpLoc.bumpT_ends σ op l).2 fun _ => Quiet.ok _
  case pop b =>
    exact Quiet.bind (SPath.resolveT_ends σ b).2 fun _ => (Quiet.ofOpt _).bind fun _ => Quiet.ok _
  case delete l =>
    exact Quiet.bind (Loc.resolveT_ends σ l).2 fun _ => (Quiet.ofOpt _).bind fun _ => Quiet.ok _
  case require c =>
    refine Quiet.bind (Val.evalT_ends σ c).2 fun v => ?_
    split <;> exact nofun
  case assert c =>
    refine Quiet.bind (Val.evalT_ends σ c).2 fun v => ?_
    split <;> exact nofun
  case revert => exact nofun
  case declLocal p x init =>
    cases init with
    | none => exact Quiet.ok _
    | some e => exact Quiet.bind (Val.evalT_ends σ e).2 fun _ => Quiet.ok _
  case declStorage R x init =>
    cases init with
    | none => exact Quiet.ok _
    | some r =>
      cases r with
      | path p => exact Quiet.bind (path_quiet σ p) fun _ => Quiet.ok _
      | push _ _ => exact absurd h (by simp [quietStmt])
  case rebind i r =>
    cases r with
    | path p => exact Quiet.bind (path_quiet σ p) fun _ => Quiet.ok _
    | push _ _ => exact absurd h (by simp [quietStmt])
  all_goals exact absurd h (by simp [quietStmt])

/-! ## Loops -/

theorem loop_approx {α : Type} {f g : α → TRes α} {c : α → TRes Bool}
    (hfg : ∀ x, TRes.Approx (f x) (g x)) (σ : α) :
    TRes.Approx (TLoop.run f c σ) (TLoop.run g c σ) := by
  by_cases h : ∃ r n, TLoop.iterN f c n σ = .inr r
  · obtain ⟨r, n, hn⟩ := h
    rw [TLoop.run_of_iterN hn]
    by_cases hr : r = .error .diverge
    · exact .inl hr
    · obtain ⟨m, hm⟩ := TLoop.iterN_approx hfg n σ r hn hr
      exact .inr (TLoop.run_of_iterN hm).symm
  · exact .inl (by simp only [TLoop.run, h, dite_false])

theorem loop_quiet {α : Type} {f : α → TRes α} {c : α → TRes Bool} (hf : ∀ x, Quiet (f x))
    (hc : ∀ x, Quiet (c x)) (σ : α) : Quiet (TLoop.run f c σ) := by
  refine TLoop.run_induct (P := fun _ => True) trivial (fun τ _ => ?_) nofun
  unfold TLoop.step
  cases h : c τ with
  | error e => exact fun h' => hc τ (by rw [h]; cases h'; rfl)
  | ok b =>
    cases b with
    | false => exact Quiet.ok _
    | true =>
      dsimp only
      cases h : f τ with
      | error e => exact fun h' => hf τ (by rw [h]; cases h'; rfl)
      | ok _ => trivial

theorem diverges_run {Γ : Ctx} (σ : State C Γ) :
    Prog.run σ (diverges : Prog C Γ Γ) = .error .diverge := by
  have spin : ∀ (n : Nat) (x : Out C σ.H Γ), (TLoop.iterN
      (fun o : Out C σ.H Γ => (Prog.run o.st (.nil : Prog C Γ Γ)).map fun o' =>
        (⟨o'.st.drop (Prog.ext (.nil : Prog C Γ Γ)), o.ext.trans o'.ext⟩ : Out C σ.H Γ))
      (fun o => (Val.simple (.bool true) : Val C Γ .bool).evalT o.st) n x).isLeft = true := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; exact ih _
  have h : Stmt.run σ (.loop .auto (.simple (.bool true)) .nil : Stmt C Γ Γ) =
      .error .diverge := by
    rw [Stmt.run_loop]
    unfold TLoop.run
    split
    · rename_i h
      obtain ⟨r, n, hn⟩ := h
      have := spin n ⟨σ, List.prefix_refl _⟩
      rw [hn] at this
      cases this
    · rfl
  show TRun.seq (Stmt.runR (.loop .auto (.simple (.bool true)) .nil)) (Prog.runR .nil) σ = _
  simp only [TRun.seq]
  rw [show Stmt.runR _ σ = _ from h]

/-! ## Programs -/

theorem Unbounded.ext {Γ Γ' : Ctx} {P Q : Prog C Γ Γ'} (h : Unbounded P Q) : P.ext = Q.ext := by
  induction h with
  | nil | bottom => rfl
  | own _ _ ih => exact congrArg (Ext.trans (Stmt.ext _)) ih
  | ite _ _ _ _ _ ih | block _ _ _ ih | loop _ _ _ ih | call _ _ _ ih | callRec _ _ _ ih =>
    exact congrArg (Ext.trans _) ih

/-- `P` runs as `Q` does, or diverges. -/
theorem Unbounded.approx {Γ Γ' : Ctx} {P Q : Prog C Γ Γ'} (h : Unbounded P Q) :
    TStep.Approx P.runR Q.runR := by
  induction h with
  | nil => exact fun _ => .refl _
  | bottom => exact fun σ => .inl (diverges_run σ)
  | own _ _ ih => exact TRun.seq_approx (fun _ => .refl _) ih
  | @ite _ _ _ _ c a a' b b' _ _ ha hb _ iha ihb ih =>
    refine TRun.seq_approx ?_ ih
    show TStep.Approx (TRun.ite c a.ext a.runR b.ext b.runR) (TRun.ite c a'.ext a'.runR b'.ext b'.runR)
    rw [ha.ext, hb.ext]
    exact TRun.ite_approx c _ _ iha ihb
  | @block _ _ _ a a' _ _ ha _ iha ih =>
    refine TRun.seq_approx ?_ ih
    show TStep.Approx (TRun.block a.ext a.runR) (TRun.block a'.ext a'.runR)
    rw [ha.ext]
    exact TRun.block_approx _ iha
  | @loop _ _ _ _ c a a' _ _ ha _ iha ih =>
    refine TRun.seq_approx ?_ ih
    show TStep.Approx (TRun.loop c a.ext a.runR) (TRun.loop c a'.ext a'.runR)
    rw [ha.ext]
    exact fun σ => loop_approx (fun o : Out C σ.H _ => (iha o.st).map _) _
  | @call _ _ _ _ _ _ _ args ret a a' _ _ ha _ iha ih =>
    refine TRun.seq_approx ?_ ih
    show TStep.Approx (TRun.call args ret a.ext a.runR) (TRun.call args ret a'.ext a'.runR)
    rw [ha.ext]
    exact TRun.call_approx args ret _ iha
  | @callRec _ _ _ _ _ _ _ args ret a a' _ _ ha _ iha ih =>
    refine TRun.seq_approx ?_ ih
    show TStep.Approx (TRun.call args ret (a ()).ext (a ()).runR)
      (TRun.call args ret (a' ()).ext (a' ()).runR)
    rw [ha.ext]
    exact TRun.call_approx args ret _ iha

theorem seq_quiet {Γ Γ₁ Γ₂ : Ctx} {s : TStep C Γ Γ₁} {P : TStep C Γ₁ Γ₂}
    (hs : ∀ σ, Quiet (s σ)) (hP : ∀ σ, Quiet (P σ)) (σ : State C Γ) : Quiet (TRun.seq s P σ) := by
  unfold TRun.seq
  cases h : s σ with
  | error e => exact fun h' => hs σ (by rw [h]; cases h'; rfl)
  | ok o => exact (hP o.st).map _

theorem call_quiet {Γ Γ' ps rs Γf : Ctx} (args : Args C Γ ps) (ret : CallRet Γ rs Γ')
    (e : Ext (rs ++ ps) Γf) {b : TStep C (rs ++ ps) Γf} (hb : ∀ σ, Quiet (b σ)) (σ : State C Γ) :
    Quiet (TRun.call args ret e b σ) :=
  Quiet.bind (Args.evalT_revertOnly σ args).ends.2 fun _ => (hb _).bind fun _ => Quiet.ok _

/-- `P` is never exhausted. -/
theorem Unbounded.quiet {Γ Γ' : Ctx} {P Q : Prog C Γ Γ'} (h : Unbounded P Q) :
    ∀ σ, Quiet (P.runR σ) := by
  induction h with
  | nil => exact fun _ => Quiet.ok _
  | bottom => intro σ; rw [show Prog.runR _ σ = _ from diverges_run σ]; exact nofun
  | own hs _ ih => exact seq_quiet (quietStmt_run _ hs) ih
  | ite _ _ _ iha ihb ih =>
    refine seq_quiet (fun σ => ?_) ih
    refine Quiet.bind (Val.evalT_ends σ _).2 fun v => ?_
    split
    · exact (iha σ).map _
    · exact (ihb σ).map _
  | block _ _ iha ih => exact seq_quiet (fun σ => (iha σ).map _) ih
  | @loop _ _ _ _ c _ _ _ _ _ _ iha ih =>
    exact seq_quiet (fun σ => loop_quiet (fun o : Out C σ.H _ => (iha o.st).map _)
      (fun o : Out C σ.H _ => show Quiet (c.evalT o.st) from (Val.evalT_ends o.st c).2) _) ih
  | call _ _ iha ih => exact seq_quiet (call_quiet _ _ _ iha) ih
  | callRec _ _ iha ih => exact seq_quiet (call_quiet _ _ _ iha) ih

/-- **A diamond proved on divergent bottom frames is a run that returns, on
exhausted ones.** -/
theorem Unbounded.returns {Γ Γ' Δ : Ctx} {P Q : Prog C Γ Γ'} (h : Unbounded P Q) {σ : State C Γ}
    {k : Out C σ.H Γ' → State C Δ} {p : State C Δ → Prop}
    (hd : Modality.diamond.afterRunTR p ((Prog.run σ P).map k)) :
    ∃ o, Prog.run σ Q = .ok o ∧ p (k o) := by
  have ha := h.approx σ
  have hq := h.quiet σ
  change TRes.Approx (Prog.run σ P) (Prog.run σ Q) at ha
  change Prog.run σ P ≠ _ at hq
  cases hP : Prog.run σ P with
  | error e =>
    rw [hP] at hd hq
    exact absurd (congrArg Except.error (show e = .exhausted from hd.1)) hq
  | ok o =>
    rw [hP] at hd ha
    exact ⟨o, (ha.eq nofun).symm, hd.1⟩

end Solidity.TotalRecursion
