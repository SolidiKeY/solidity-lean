import Solidity.Calculus.FunContract
import Solidity.Calculus.SurfaceSpec

/-!
# Total function specifications (Lean only)

A box contract (`FunContract … .box`) holds of a body that reverts, so
`revert();` meets every one.  A **total specification** (`TotalSpec`) is
JML's `normal_behavior` / `exceptional_behavior` pair as KeY reads it:

- normal: where `requires` holds, the body returns (the diamond: no revert,
  panic or divergence; exhaustion is accepted by both modalities, decision
  15) where `ensures` and the frame hold (`FunContract … .diamond`);
- exceptional (`RevertSpec`): where `requires` fails, the body reverts.  A
  reverting typed run returns no state, so the caller's transaction (or
  `try`) resumes where it started: the state is unchanged
  (`RevertSpec.call_reverts`, at the call statement).

Obligations (`TotalSpec.ofValid'`): the diamond obligation of the contract,
and `¬requires → [ T r; { body } ] false` for a body of revert-only
statements (`Prog.revOnly`).  Use rules: KeY's `useOperationContract` at the
diamond (`useTotalC`), and at the box with "pre" of `true` (`useTotalBoxC`).
SolKey 41aa6f4ec0 has neither rule: they are Lean only.
-/

namespace Solidity

open Solidity (Modality Mutability)

variable {C : Contract} {Γ rs Γ' ps Γf Γ₂ Γ₀ : Ctx}

/-- **The exceptional half**: where `req` fails, the body, entered as the
call enters it, reverts (with or without data). -/
def RevertSpec (ret : CallRet Γ rs Γ') (body : Prog C (rs ++ ps) Γf) (req : Fml C ps) : Prop :=
  ∀ σ : State C ps, ¬ holds σ req → ∃ e, Prog.run (ret.enterT σ).st body = .error e ∧
    (e = .revert ∨ ∃ d, e = .revertWith d)

/-- **A total specification**: `normal_behavior` at the diamond (`ensures`
and the frame), `exceptional_behavior` where `requires` fails. -/
structure TotalSpec (ret : CallRet Γ rs Γ') (body : Prog C (rs ++ ps) Γf) (req : Fml C ps)
    (ens frame : Fml C (rs ++ (Olds ++ ps))) : Prop where
  normal : FunContract ret body req (.and ens frame) .diamond
  revert : RevertSpec ret body req

/-! ## Statements that halt only by a revert -/

/-- Checked arithmetic into a location, a value assignment, `require`,
`revert`: a typed step that halts only by a revert. -/
def Stmt.revOnly {Γ Γ' : Ctx} : Stmt C Γ Γ' → Bool
  | .opAssign .. | .assignLocal .. | .require _ | .revert => true
  | _ => false

def Prog.revOnly {Γ Γ' : Ctx} : Prog C Γ Γ' → Bool
  | .nil => true
  | .cons s P => s.revOnly && P.revOnly

theorem TRes.RevertOnly.map' {α β : Type} {t : TRes α} (h : t.RevertOnly) (f : α → β) :
    TRes.RevertOnly (t.map f) := by
  cases t with
  | ok a => exact TRes.RevertOnly.ok _
  | error e => intro e' he; cases he; exact h e rfl

theorem Stmt.run_revertOnly {Γ Γ' : Ctx} (s : Stmt C Γ Γ') (h : s.revOnly = true)
    (σ : State C Γ) : (s.run σ).RevertOnly := by
  cases s
  case opAssign op _ _ l r => exact (Val.evalT_revertOnly σ r).bind (OpLoc.storeT_revertOnly σ op l)
  case assignLocal i r => exact (Val.evalT_revertOnly σ r).bind fun _ => TRes.RevertOnly.ok _
  case require c =>
    refine (Val.evalT_revertOnly σ c).bind fun v => ?_
    show (if boolT v then _ else _ : TRes _).RevertOnly
    split
    · exact TRes.RevertOnly.ok _
    · exact fun _ he => by cases he; rfl
  case revert => exact fun _ he => by cases he; rfl
  all_goals exact absurd h (by simp [Stmt.revOnly])

theorem Prog.run_revertOnly : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → P.revOnly = true →
    (σ : State C Γ) → (Prog.run σ P).RevertOnly
  | _, _, .nil, _, _ => TRes.RevertOnly.ok _
  | _, _, .cons s P, h, σ => by
    have ih := Prog.run_revertOnly P
    simp only [Prog.revOnly, Bool.and_eq_true] at h
    show (TRun.seq s.runR P.runR σ).RevertOnly
    have hs : (s.runR σ).RevertOnly := Stmt.run_revertOnly s h.1 σ
    unfold TRun.seq
    revert hs
    cases s.runR σ with
    | ok o =>
      exact fun _ => TRes.RevertOnly.map' (ih h.2 o.st) _
    | error e' => intro hs e he; cases he; exact hs _ rfl

/-! ## The halves from their obligations -/

/-- A total specification from its two obligations, the parameters bound
by `∀` (`Fml.allArgs`), as `sol_symex; sol_close` prove them: the diamond
contract, and `¬requires → [ T r; { body } ] false` of a revert-only body. -/
theorem TotalSpec.ofValid' {args : Args C Γ ps} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} {req : Fml C ps} {ens frame : Fml C (rs ++ (Olds ++ ps))}
    (hn : Fml.Valid (Fml.allArgs args (FunContract.obligation ret body req (.and ens frame) .diamond)))
    (hr : Fml.Valid (Fml.allArgs args (FunContract.obligation ret body (.not req) .ff .box)))
    (hb : body.revOnly = true := by rfl) : TotalSpec ret body req ens frame := by
  refine ⟨FunContract.ofValid' hn, fun σ hn => ?_⟩
  have h' := FunContract.ofValid' hr σ hn
  have hr := Prog.run_revertOnly body hb (ret.enterT σ).st
  revert h' hr
  cases Prog.run (ret.enterT σ).st body with
  | ok o => exact fun h' _ => absurd h'.1 (fun hf => hf trivial)
  | error e => exact fun _ hr => ⟨e, rfl, .inl (hr e rfl)⟩

/-! ## The box contract, and more -/

theorem Modality.afterRunTR_box_of_diamond {α : Type} {p : α → Prop} {r : TRes α}
    (h : Modality.diamond.afterRunTR p r) : Modality.box.afterRunTR p r := by
  cases r with
  | ok a => exact h
  | error e => exact ⟨trivial, h.2⟩

/-- A run that reverts satisfies every box postcondition. -/
theorem Modality.afterRunTR_box_of_revert {α : Type} {p : α → Prop} {e : THalt}
    (h : e = .revert ∨ ∃ d, e = .revertWith d) : Modality.box.afterRunTR p (.error e) :=
  ⟨trivial, fun hp => by cases hp; rcases h with h | ⟨_, h⟩ <;> cases h⟩

/-- The box contract of a total specification. -/
theorem TotalSpec.box {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf} {req : Fml C ps}
    {ens frame : Fml C (rs ++ (Olds ++ ps))} (h : TotalSpec ret body req ens frame) :
    FunContract ret body req (.and ens frame) .box :=
  fun σ hσ => Modality.afterRunTR_box_of_diamond (h.normal σ hσ)

/-- **At the box a total specification needs no `requires`**: where it
fails the body reverts, which the box accepts. -/
theorem TotalSpec.boxTrue {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {req : Fml C ps} {ens frame : Fml C (rs ++ (Olds ++ ps))}
    (h : TotalSpec ret body req ens frame) : FunContract ret body .tt (.and ens frame) .box := by
  intro σ _
  by_cases hq : holds σ req
  · exact h.box σ hq
  · obtain ⟨e, he, hr⟩ := h.revert σ hq
    rw [he]
    exact Modality.afterRunTR_box_of_revert hr

/-- A body that reverts from every frame meets every box contract. -/
theorem FunContract.of_reverts {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {req : Fml C ps} {ens : Fml C (rs ++ (Olds ++ ps))}
    (h : ∀ σ : State C ps, ∃ e, Prog.run (ret.enterT σ).st body = .error e ∧
      (e = .revert ∨ ∃ d, e = .revertWith d)) :
    FunContract ret body req ens .box := by
  intro σ _
  obtain ⟨e, he, hr⟩ := h σ
  rw [he]
  exact Modality.afterRunTR_box_of_revert hr

/-- …and no total specification whose `requires` holds at a frame where
it reverts. -/
theorem TotalSpec.not_of_reverts {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {req : Fml C ps} {ens frame : Fml C (rs ++ (Olds ++ ps))} (σ : State C ps)
    (hq : holds σ req) (h : ∃ e, Prog.run (ret.enterT σ).st body = .error e ∧
      (e = .revert ∨ ∃ d, e = .revertWith d)) :
    ¬ TotalSpec ret body req ens frame := by
  intro ht
  obtain ⟨e, he, hr⟩ := h
  have hn := ht.normal σ hq
  unfold FunContract at hn
  rw [he] at hn
  have h1 : e = .exhausted := hn.1
  subst h1
  rcases hr with h | ⟨_, h⟩ <;> cases h

/-! ## Use rules -/

/-- **Where `requires` fails, the call reverts**, its arguments read: no
state is returned. -/
theorem RevertSpec.call_reverts {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {req : Fml C ps} (h : RevertSpec ret body req) (f : Name) {args : Args C Γ ps}
    {σ : State C Γ} {a : TEnv C σ.H ps} (ha : args.evalT σ = .ok a)
    (hq : ¬ holds (σ.withEnv a) req) : ∃ e, Stmt.run σ (.call f args ret body) = .error e ∧
      (e = .revert ∨ ∃ d, e = .revertWith d) := by
  obtain ⟨e, he, hr⟩ := h _ hq
  refine ⟨e, ?_, hr⟩
  show TRun.call args ret body.ext body.runR σ = _
  rw [TRun.call_eq, ha]
  show TRun.callFrom ret body.ext body.runR σ (ret.enterT (σ.withEnv a)) = _
  unfold TRun.callFrom
  rw [show body.runR (ret.enterT (σ.withEnv a)).st = Prog.run _ body from rfl, he]
  rfl

/-- **`useTotal`** at the diamond (KeY's `useOperationContract`): the goals
"pre" (`⟨ params := args ⟩ requires`) and "post" (`ensures ∧ frame` of
what the call leaves, then the rest), as `useContractC_of_valid`'s. -/
theorem useTotalC {H : Hyps C [] Γ} {μ : Mutability} {f : Name}
    {args : Args C Γ ps} {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {ω : Prog C Γ' Γ₂} {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀} {req : Fml C ps}
    {ens frame : Fml C (rs ++ (Olds ++ ps))} (hc : TotalSpec ret body req ens frame)
    («pre» : Fml.Valid (H.wrap (Fml.callPre args req .diamond)))
    («post» : Fml.Valid (H.wrap (Fml.callPost μ args ret (.and ens frame) ω κ φ .diamond)))
    (hμ : Prog.within μ body = true := by rfl) (hw : writesRets ret.nVals body = true := by rfl) :
    Fml.Valid (H.wrap (.modal .diamond (.cons (.call f args ret body) ω) κ φ)) :=
  useContractC_of_valid hc.normal «pre» «post» hμ hw

/-- **`useTotal`** at the box: "pre" owes no `requires`, only arguments
read without a panic. -/
theorem useTotalBoxC {H : Hyps C [] Γ} {μ : Mutability} {f : Name}
    {args : Args C Γ ps} {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {ω : Prog C Γ' Γ₂} {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀} {req : Fml C ps}
    {ens frame : Fml C (rs ++ (Olds ++ ps))} (hc : TotalSpec ret body req ens frame)
    («pre» : Fml.Valid (H.wrap (Fml.callPre args .tt .box)))
    («post» : Fml.Valid (H.wrap (Fml.callPost μ args ret (.and ens frame) ω κ φ .box)))
    (hμ : Prog.within μ body = true := by rfl) (hw : writesRets ret.nVals body = true := by rfl) :
    Fml.Valid (H.wrap (.modal .box (.cons (.call f args ret body) ω) κ φ)) :=
  useContractC_of_valid hc.boxTrue «pre» «post» hμ hw

end Solidity
