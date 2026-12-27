import Solidity.Calculus.LoopFrames.KeptRule
import Solidity.Calculus.LoopFrames.Programs

/-!
# What holds of the loops a frame of locations tells apart

The loops, frames and facts are those of `Calculus/LoopFrames/Programs.lean`.
-/

namespace Solidity.LoopFrames
open Solidity

variable {C : Contract} {Γ Γ₁ : Ctx}

/-! ## A loop whose invariant says nothing -/

/-- `/// invariant true` above `while (c) body`: an invariant that says
nothing of what the loop keeps. -/
abbrev plainLoop (c : Val C Γ .bool) (body : Prog C Γ Γ₁) : Stmt C Γ Γ :=
  .loop (.inv yes none false []) c body

/-- The box premise of `plainLoop` over the frame `F`, for the postcondition `K`. -/
abbrev plainPremise (F : LoopFrame C Γ) (c : Val C Γ .bool) (body : Prog C Γ Γ₁)
    (K : Val C Γ .bool) : FrameFml C Γ :=
  boxPremise F 1 (invFml yes []) none c body .nil .nil (fact K)

/-- `[ while (c) body ] K`, partial correctness. -/
abbrev plainBox (c : Val C Γ .bool) (body : Prog C Γ Γ₁) (K : Val C Γ .bool) : Fml C Γ :=
  .modal .box (.cons (plainLoop c body) .nil) .nil (fact K)

/-! ## What holds of them -/

/-- The invariant that says nothing holds everywhere. -/
theorem holds_yes (τ : State C Γ) : holds τ (invFml (C := C) (Γ := Γ) yes []) :=
  holds_isBool_lower yes τ rfl

/-- What one turn owes where the condition is `v`. -/
theorem holds_seDecl {c : Val C Γ .bool} {τ : State C Γ} {X : Fml C (.val .bool :: Γ)}
    (h : ∀ v, c.evalT τ = .ok v → holds (τ.push (t := .val .bool) v) X) :
    holds τ (.upd .box (Upd.nil.decl (fse 1) (.val (p := .bool) c.lower)) X) := by
  have hglob : (Upd.nil.decl (fse 1) (.val (p := .bool) c.lower)).globT τ =
      (c.lower.eval τ).bind fun _ => some τ.globG := rfl
  cases hc : c.evalT τ with
  | error e =>
      refine Upd.afterT_intro (fun _ => trivial) fun g σ' hL => ?_
      have := hL.1
      rw [hglob, Val.lower_eval_error c τ hc] at this
      cases this
  | ok v =>
    have hcl : (Rhs.val (p := .bool) c.lower).eval τ =
        some (LTy.VDen.ofT (H := τ.H) (.val .bool) v) := by
      show c.lower.eval τ = _
      exact Val.lower_eval_ok c τ hc
    refine Upd.afterT_intro (fun _ => trivial) fun g σ' hL => ?_
    obtain rfl := hL.eq (Upd.lands_decl (Upd.lands_nil τ) (fse 1) hcl)
    exact h v hc

/-- A turn that ends in a fact already held: the invariant says nothing, and
the body cannot fail an `assert`. -/
theorem boxTurn_plain {c K : Val C Γ .bool} {body : Prog C Γ Γ₁} (hb : body.asserts = false)
    {τ : State C Γ} (hK : holds τ (fact K)) :
    holds τ (boxTurn 1 (invFml yes []) none c body .nil .nil (fact K)) := by
  intro _
  refine holds_seDecl fun v _ => ⟨fun _ => ?_, fun _ => ?_⟩
  · refine (holds_upd_popNil .box (.push .refl) (τ.push (t := .val .bool) v) _).2 ?_
    have key : holds τ (.modal .box body (.pop .block body.ext .nil) (invFml yes [])) := by
      rw [holds_modal_iff]
      cases hr : Prog.run τ body with
      | error e =>
        unfold Prog.runSt
        rw [hr]
        exact ⟨trivial, fun h => Prog.run_ne_panic hb τ (by cases h; exact hr)⟩
      | ok o =>
        unfold Prog.runSt
        rw [hr]
        exact ⟨holds_yes (o.st.drop body.ext), fun h => nomatch h⟩
    cases body with
    | nil => exact (holds_upd_popNil .box _ τ _).2 (holds_yes _)
    | cons s P => exact key
  · exact (holds_upd_popNil .box (.push .refl) (τ.push (t := .val .bool) v) _).2 hK

/-- **A kept fact goes through the loop**: the premise over any frame that
keeps it holds wherever the fact does, though the invariant says nothing. -/
theorem plainPremise_holds {F : LoopFrame C Γ} {c K : Val C Γ .bool} {body : Prog C Γ Γ₁}
    (hb : body.asserts = false) (hK : K.kept F body.locals = true) {σ : State C Γ}
    (h₀ : K.evalT σ = .ok true) : (plainPremise F c body K).holds σ :=
  ⟨holds_yes σ, fun _ hk ho => boxTurn_plain hb (keptFact hK hk ho h₀)⟩

/-- The loop's box from its premise. -/
theorem plainBox_holds {F : LoopFrame C Γ} {c K : Val C Γ .bool} {body : Prog C Γ Γ₁}
    (hF : body.admits F = true) {σ : State C Γ} (h : (plainPremise F c body K).holds σ) :
    holds σ (plainBox c body K) :=
  loopFrameBox 1 _ (invFml yes []) c (by intro _ h; cases h) body hF .nil .nil (fact K) σ h

/-- `r` is the Boolean `b`, decided. -/
def isOk (r : TRes Bool) (b : Bool) : Bool :=
  match r with
  | .ok x => x == b
  | .error _ => false

/-- What `isOk` decides. -/
theorem isOk_eq {r : TRes Bool} {b : Bool} (h : isOk r b = true) : r = .ok b := by
  cases r with
  | error => cases h
  | ok x => exact congrArg _ (eq_of_beq h)

/-- A value that evaluates to `false` is no fact. -/
theorem not_fact {K : Val C Γ .bool} {σ : State C Γ} (h : K.evalT σ = .ok false) :
    ¬ holds σ (fact K) := fun hK =>
  absurd ((holds_eq_of_eval (Val.lower_eval_ok K σ h) rfl).1 hK) Bool.false_ne_true

/-- What a turn says where the condition is `v`. -/
theorem holds_of_seDecl {c : Val C Γ .bool} {τ : State C Γ} {X : Fml C (.val .bool :: Γ)}
    (h : holds τ (.upd .box (Upd.nil.decl (fse 1) (.val (p := .bool) c.lower)) X)) {v : Bool}
    (hc : c.evalT τ = .ok v) : holds (τ.push (t := .val .bool) v) X :=
  Upd.afterT.of_lands h (Upd.lands_decl (Upd.lands_nil τ) (fse 1)
    (by show c.lower.eval τ = _; exact Val.lower_eval_ok c τ hc))

/-- A loop that ends after one turn ends where its body does. -/
theorem plainBox_once {c K : Val C Γ .bool} {body : Prog C Γ Γ₁} {σ : State C Γ}
    (hc : c.evalT σ = .ok true) {o : Out C σ.H Γ₁} (hr : Prog.run σ body = .ok o)
    (hc' : c.evalT (o.st.drop body.ext) = .ok false) (h : holds σ (plainBox c body K)) :
    holds (o.st.drop body.ext) (fact K) := by
  rw [holds_modal_iff, runSt_cons_frames, Stmt.runSt_loop_unfold, hc] at h
  have e : Prog.runSt σ body = .ok o.st := by unfold Prog.runSt; rw [hr]; rfl
  rw [e] at h
  change Modality.afterRunTR .box _ (Except.bind (Stmt.runSt (o.st.drop body.ext)
    (plainLoop c body)) _) at h
  rw [Stmt.runSt_loop_unfold, hc'] at h
  exact h.1

/-! ### The states -/

/-- `n`, `i` and `t` are `0`, and so is the storage. -/
def zeroState : State Ledgers ClearΓ :=
  (((State.init Ledgers).push (t := .val .uint) ⟨0, rfl⟩).push (t := .val .uint) ⟨0, rfl⟩).push
    (t := .val .uint) ⟨0, rfl⟩

/-- `bank.total = 1;` -/
abbrev bumpTotal : Prog Ledgers ClearΓ ClearΓ :=
  .cons (.assign (.field bankP "total" rfl) (.val (num 1))) .nil

/-- The whole of `bank`, what the root rule anonymises. -/
def bankF : LoopFrame Ledgers ClearΓ where
  store := [⟨_, .root "bank" rfl⟩]

/-- **The root frame loses the sibling**: where `bank.total == t` holds, the
root rule's premise for the same loop fails, the anonymised `bank` having any
`total`. -/
theorem rootPremise_fails : holds zeroState (fact totalFact) ∧
    ¬ holds zeroState ((loopStep 1 .box (.inv yes none false []) clearCond clearBody).fml .box
      .nil .nil (fact totalFact)) := by
  refine ⟨holds_isBool_lower _ _ (isOk_eq (by decide +kernel)), fun h => ?_⟩
  rw [loopStep_box (xs := [⟨_, .there .here⟩]) (hv := some ["bank"]) (hf := rfl)] at h
  have hrun : (match Prog.run zeroState bumpTotal with
      | .ok o => isOk (clearCond.evalT o.st) false && isOk (totalFact.evalT o.st) false
      | .error _ => false) = true := by decide +kernel
  cases hr : Prog.run zeroState bumpTotal with
  | error e => rw [hr] at hrun; cases hrun
  | ok o =>
    rw [hr, Bool.and_eq_true] at hrun
    obtain ⟨hk, ha⟩ := Prog.run_foot bumpTotal
      (F := ⟨[⟨_, .field (.root "bank" rfl) "total" rfl⟩], []⟩) rfl
      (Rep.start zeroState) (Fixed.refl _) hr
    have hk : Keeps zeroState bankF zeroState o.st := hk.of_covers rfl
    have ho : Outside [⟨_, .there .here⟩] zeroState.env o.st.env := fun t i _ =>
      ha 0 t i (Nat.zero_le _) (by exact List.not_mem_nil)
    have ht := holds_of_roots (F := bankF) rfl hk ho h.2 (holds_yes _)
    have hF := holds_of_seDecl ht (isOk_eq hrun.1)
    have hK := (holds_upd_popNil .box (.push .refl) _ _).1
      (hF.2 ((holds_isBool_pvV _ _ _).2 rfl))
    exact not_fact (isOk_eq hrun.2) hK

/-- `Acc storage a = accounts[1]; bool go = true;` and `accounts[1].balance == 1`. -/
def aliasState : State Ledgers AliasΓ :=
  match Prog.run (((State.init Ledgers).push (t := .alias accTy) none).push (t := .val .bool) true)
    (.cons (.rebind (.there .here) (.path (.loc (.index .map accountsP (num 1)))))
      (.cons (.assign (.field (.alias (.there .here)) "balance" rfl) (.val (num 1))) .nil)) with
  | .ok o => o.st
  | .error _ => ((State.init Ledgers).push (t := .alias accTy) none).push (t := .val .bool) true

/-- **A frame that misses the alias would be unsound**: with
`accounts[0].balance` for `a.balance = 0`, the premise holds and the loop
breaks the postcondition, `a` being `accounts[1]`. -/
theorem entryFrame_unsound :
    (plainPremise entryF (loc .here) aliasBody entryFact).holds aliasState ∧
      ¬ holds aliasState (plainBox (loc .here) aliasBody entryFact) := by
  refine ⟨plainPremise_holds rfl rfl (isOk_eq (by decide +kernel)), fun h => ?_⟩
  have hrun : (match Prog.run aliasState aliasBody with
      | .ok o => isOk ((loc (C := Ledgers) (Γ := AliasΓ) .here).evalT o.st) false &&
          isOk (entryFact.evalT o.st) false
      | .error _ => false) = true := by decide +kernel
  cases hr : Prog.run aliasState aliasBody with
  | error e => rw [hr] at hrun; cases hrun
  | ok o =>
    rw [hr, Bool.and_eq_true] at hrun
    exact not_fact (isOk_eq hrun.2)
      (plainBox_once (isOk_eq (by decide +kernel)) hr (isOk_eq hrun.1) h)

end Solidity.LoopFrames
