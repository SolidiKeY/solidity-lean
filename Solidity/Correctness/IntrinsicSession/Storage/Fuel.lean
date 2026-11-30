import Solidity.Semantics.RunFuel

/-! Finite observations eventually recover every terminating result. The
threshold may depend on the initial state: loops need only finitely many
body states, not a uniform bound over all states. -/

namespace Solidity.Semantics.IntrinsicSession.StorageFuel

/-- Agreement at all sufficiently large fuels, when the actual run does not diverge. -/
def Converges {α : Type} (f : Nat → TRes α) (r : TRes α) : Prop :=
  r ≠ .error .diverge → ∃ k, ∀ n, k ≤ n → f n = r

theorem Converges.refl {α : Type} (r : TRes α) : Converges (fun _ => r) r :=
  fun _ => ⟨0, fun _ _ => rfl⟩

theorem Converges.map {α β : Type} {f : Nat → TRes α} {r : TRes α}
    (h : Converges f r) (g : α → β) :
    Converges (fun n => (f n).map g) (r.map g) := by
  intro done
  have hr : r ≠ .error .diverge := by
    intro eq
    apply done
    rw [eq]
    rfl
  obtain ⟨k, hk⟩ := h hr
  exact ⟨k, fun n hn => congrArg (fun a => a.map g) (hk n hn)⟩

theorem Converges.bind {α β : Type} {f : Nat → TRes α} {r : TRes α}
    {g : Nat → α → TRes β} {s : α → TRes β}
    (hf : Converges f r) (hg : ∀ x, Converges (fun n => g n x) (s x)) :
    Converges (fun n => f n >>= g n) (r >>= s) := by
  intro done
  have hr : r ≠ .error .diverge := by
    intro eq
    apply done
    rw [eq]
    rfl
  obtain ⟨k, hk⟩ := hf hr
  cases r with
  | error e =>
    refine ⟨k, fun n hn => ?_⟩
    change (f n >>= g n) = _
    rw [hk n hn]
    rfl
  | ok x =>
    obtain ⟨j, hj⟩ := hg x done
    refine ⟨max k j, fun n hn => ?_⟩
    change (f n >>= g n) = _
    rw [hk n (Nat.le_trans (Nat.le_max_left k j) hn)]
    exact hj n (Nat.le_trans (Nat.le_max_right k j) hn)

/-- Any result eliminator preserving divergence composes with convergence;
this includes handlers that catch reverts but never divergence. -/
theorem Converges.elim {α β : Type} {f : Nat → TRes α} {r : TRes α}
    {g : Nat → TRes α → TRes β} {s : TRes α → TRes β}
    (hf : Converges f r) (strict : s (.error .diverge) = .error .diverge)
    (hg : ∀ x, Converges (fun n => g n x) (s x)) :
    Converges (fun n => g n (f n)) (s r) := by
  intro done
  have hr : r ≠ .error .diverge := by
    intro eq
    apply done
    rw [eq]
    exact strict
  obtain ⟨k, hk⟩ := hf hr
  obtain ⟨j, hj⟩ := hg r done
  refine ⟨max k j, fun n hn => ?_⟩
  change g n (f n) = _
  rw [hk n (Nat.le_trans (Nat.le_max_left k j) hn)]
  exact hj n (Nat.le_trans (Nat.le_max_right k j) hn)

section Loops

variable {α : Type} {f : Nat → α → TRes α} {g : α → TRes α}
  {c : α → TRes Bool}

/-- A completed iteration observes only one body state. -/
theorem step_eventually (h : ∀ x, Converges (fun n => f n x) (g x))
    (σ : α) (done : TLoop.step g c σ ≠ .inr (.error .diverge)) :
    ∃ k, ∀ n, k ≤ n → TLoop.step (f n) c σ = TLoop.step g c σ := by
  unfold TLoop.step at done ⊢
  cases hc : c σ with
  | error e =>
    exact ⟨0, fun _ _ => rfl⟩
  | ok b =>
    cases b with
    | false => exact ⟨0, fun _ _ => rfl⟩
    | true =>
      have hg : g σ ≠ .error .diverge := by
        intro eq
        apply done
        rw [hc, eq]
      obtain ⟨k, hk⟩ := h σ hg
      change ∀ n, k ≤ n → f n σ = g σ at hk
      exact ⟨k, fun n hn => by rw [hk n hn]⟩

/-- Finitely many completed iterations use finitely many body thresholds. -/
theorem iterN_eventually (h : ∀ x, Converges (fun n => f n x) (g x)) :
    ∀ m (σ : α) (r : TRes α), TLoop.iterN g c m σ = .inr r →
      r ≠ .error .diverge →
      ∃ k, ∀ n, k ≤ n → TLoop.iterN (f n) c m σ = .inr r := by
  intro m
  induction m with
  | zero =>
    intro σ r eq _
    cases eq
  | succ m ih =>
    intro σ r eq done
    cases hs : TLoop.step g c σ with
    | inr s =>
      have sr : s = r := by
        simpa only [TLoop.iterN, hs, Sum.inr.injEq] using eq
      subst s
      have stepDone : TLoop.step g c σ ≠ .inr (.error .diverge) := by
        rw [hs]
        exact fun bad => done (Sum.inr.inj bad)
      obtain ⟨k, hk⟩ := step_eventually h σ stepDone
      refine ⟨k, fun n hn => ?_⟩
      simp only [TLoop.iterN, hk n hn, hs]
    | inl τ =>
      have tail : TLoop.iterN g c m τ = .inr r := by
        simpa only [TLoop.iterN, hs] using eq
      obtain ⟨k, hk⟩ := ih τ r tail done
      have stepDone : TLoop.step g c σ ≠ .inr (.error .diverge) := by
        rw [hs]
        exact Sum.noConfusion
      obtain ⟨j, hj⟩ := step_eventually h σ stepDone
      refine ⟨max k j, fun n hn => ?_⟩
      simp only [TLoop.iterN, hj n (Nat.le_trans (Nat.le_max_right k j) hn), hs]
      exact hk n (Nat.le_trans (Nat.le_max_left k j) hn)

/-- A nondiverging unbounded loop has a finite iteration witness. -/
theorem run_has_fuel {σ : α} (done : TLoop.run g c σ ≠ .error .diverge) :
    ∃ m, TLoop.iterN g c m σ = .inr (TLoop.run g c σ) := by
  by_cases h : ∃ r m, TLoop.iterN g c m σ = .inr r
  · obtain ⟨r, m, hm⟩ := h
    refine ⟨m, ?_⟩
    rw [TLoop.run_of_iterN hm]
    exact hm
  · have eq : TLoop.run g c σ = .error .diverge := by
      simp only [TLoop.run, h, dite_false]
    exact False.elim (done eq)

/-- Increasing both the loop bound and the body's fuel eventually recovers
any nondiverging actual loop, including a reverting body. -/
theorem loop_converges (h : ∀ x, Converges (fun n => f n x) (g x)) (σ : α) :
    Converges (fun n => TLoop.runF (f n) c n σ) (TLoop.run g c σ) := by
  intro done
  obtain ⟨m, hm⟩ := run_has_fuel done
  obtain ⟨k, hk⟩ := iterN_eventually h m σ _ hm done
  refine ⟨max m k, fun n hn => ?_⟩
  have iter := TLoop.iterN_done_le (Nat.le_trans (Nat.le_max_left m k) hn)
    (hk n (Nat.le_trans (Nat.le_max_right m k) hn))
  simp only [TLoop.runF, iter]

end Loops

/-- Pointwise finite-fuel convergence for intrinsically typed steps. -/
def StepConverges {C : Contract} {Γ Δ : Ctx}
    (f : Nat → TStep C Γ Δ) (g : TStep C Γ Δ) : Prop :=
  ∀ σ, Converges (fun n => f n σ) (g σ)

namespace StepConverges

variable {C : Contract} {Γ : Ctx}

theorem refl {Δ : Ctx} (g : TStep C Γ Δ) : StepConverges (fun _ => g) g :=
  fun σ => Converges.refl (g σ)

theorem ite {Γ₁ Γ₂ : Ctx} (c : Val C Γ .bool) (h₁ : Ext Γ Γ₁) (h₂ : Ext Γ Γ₂)
    {f : Nat → TStep C Γ Γ₁} {g : TStep C Γ Γ₁}
    {f' : Nat → TStep C Γ Γ₂} {g' : TStep C Γ Γ₂}
    (hf : StepConverges f g) (hf' : StepConverges f' g') :
    StepConverges (fun n => TRun.ite c h₁ (f n) h₂ (f' n))
      (TRun.ite c h₁ g h₂ g') := fun σ =>
  (Converges.refl _).bind fun v => by
    cases boolT v
    · exact (hf' σ).map _
    · exact (hf σ).map _

theorem call {Γ' ps rs Γf : Ctx} (args : Args C Γ ps) (ret : CallRet Γ rs Γ')
    (hb : Ext (rs ++ ps) Γf) {f : Nat → TStep C (rs ++ ps) Γf}
    {g : TStep C (rs ++ ps) Γf} (hfg : StepConverges f g) :
    StepConverges (fun n => TRun.call args ret hb (f n)) (TRun.call args ret hb g) :=
  fun _ => (Converges.refl _).bind fun _ => (hfg _).bind fun _ => .refl _

theorem block {Γ₁ : Ctx} (h : Ext Γ Γ₁)
    {f : Nat → TStep C Γ Γ₁} {g : TStep C Γ Γ₁} (hfg : StepConverges f g) :
    StepConverges (fun n => TRun.block h (f n)) (TRun.block h g) :=
  fun σ => (hfg σ).map _

theorem seq {Γ₁ Γ₂ : Ctx} {f : Nat → TStep C Γ Γ₁} {g : TStep C Γ Γ₁}
    {f' : Nat → TStep C Γ₁ Γ₂} {g' : TStep C Γ₁ Γ₂}
    (hf : StepConverges f g) (hf' : StepConverges f' g') :
    StepConverges (fun n => TRun.seq (f n) (f' n)) (TRun.seq g g') :=
  fun σ => by
    have eq (s : TStep C Γ Γ₁) (t : TStep C Γ₁ Γ₂) :
        TRun.seq s t σ = (s σ >>= fun o =>
          (t o.st).map fun o' => (⟨o'.st, o.ext.trans o'.ext⟩ : Out C σ.H Γ₂)) := by
      unfold TRun.seq
      cases s σ <;> rfl
    simpa only [eq] using
      (hf σ).bind (fun o => (hf' o.st).map fun o' =>
        (⟨o'.st, o.ext.trans o'.ext⟩ : Out C σ.H Γ₂))

theorem loop {Γ₁ : Ctx} (c : Val C Γ .bool) (h : Ext Γ Γ₁)
    {f : Nat → TStep C Γ Γ₁} {g : TStep C Γ Γ₁} (hfg : StepConverges f g) :
    StepConverges (fun n => TRun.loopF n c h (f n)) (TRun.loop c h g) :=
  fun σ => loop_converges (fun o : Out C σ.H Γ =>
    (hfg o.st).map fun o' => (⟨o'.st.drop h, o.ext.trans o'.ext⟩ : Out C σ.H Γ))
    ⟨σ, List.prefix_refl _⟩

end StepConverges

end Solidity.Semantics.IntrinsicSession.StorageFuel
