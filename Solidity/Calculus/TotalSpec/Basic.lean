import Solidity.Calculus.FunContract
import Solidity.Calculus.SurfaceSpec

/-!
# Total function specifications (Lean only)

A function contract (`FunContract`, `Calculus/FunContract.lean`) at the box
says nothing when the body reverts: `revert();` meets every box contract.  A
**total specification** follows JML's pair of heavyweight cases, as KeY reads
them:

```
  normal_behavior       requires P;  ensures Q;  assignable A;
  also
  exceptional_behavior  requires !P; signals (Revert) true;
```

- **normal** (`TotalSpec.normal`): from every typed frame where `requires`
  holds, the body returns normally (the diamond: no revert, no panic, no
  divergence; only resource exhaustion, which both modalities accept,
  decision 15) where `ensures` and the frame `A` hold (`FunContract … .diamond`);
- **exceptional** (`TotalSpec.revert`, `RevertSpec`): from every typed frame
  where `requires` fails, the body reverts.  A reverting typed run returns
  no state (`TRes` is `.error e`), so the transaction, or the `try` around
  it, resumes in the state it started in: the state is unchanged
  (`RevertSpec.call_reverts` states it for the call statement).

The obligations are KeY's: the normal one is the contract's diamond
obligation (`FunContract.obligation … .diamond`), the exceptional one the box
obligation `¬requires → [ T r; { body } ] false` together with a syntactic
check that the body halts only by a revert (`Prog.revOnly`: checked
arithmetic, `require`, `revert`, value assignments).

**Use rules** (`TotalSpec/Use.lean`): KeY's `useOperationContract` at the
diamond (goals "pre" and "post", `useTotalC`), and at the box with "pre"
weakened to `true` (`useTotalBoxC`): where `requires` fails the call reverts,
which the box accepts.  SolKey 41aa6f4ec0 has neither rule: these rows are
Lean only (`docs/lean-key-rule-map.md`).
-/

namespace Solidity

variable {C : Contract} {Γ rs Γ' ps Γf : Ctx}

/-- A halt that is a revert, with or without data. -/
def THalt.IsRevert : THalt → Prop
  | .revert => True
  | .revertWith _ => True
  | _ => False

/-- **The exceptional half**: from every typed frame of the callee where
`req` fails, the body, entered as the call enters it, reverts. -/
def RevertSpec (ret : CallRet Γ rs Γ') (body : Prog C (rs ++ ps) Γf) (req : Fml C ps) : Prop :=
  ∀ σ : State C ps, ¬ holds σ req →
    ∃ e, Prog.run (ret.enterT σ).st body = .error e ∧ e.IsRevert

/-- **A total specification**: `normal_behavior` at the diamond (`ensures`
and the frame `frame`), `exceptional_behavior` where `requires` fails. -/
structure TotalSpec (ret : CallRet Γ rs Γ') (body : Prog C (rs ++ ps) Γf) (req : Fml C ps)
    (ens frame : Fml C (rs ++ (Olds ++ ps))) : Prop where
  normal : FunContract ret body req (.and ens frame) .diamond
  revert : RevertSpec ret body req

/-! ## Statements that halt only by a revert -/

/-- A statement whose typed step halts only by a revert: checked
arithmetic into a location, a value assignment, `require`, `revert`. -/
def Stmt.revOnly {Γ Γ' : Ctx} : Stmt C Γ Γ' → Bool
  | .opAssign .. => true
  | .assignLocal .. => true
  | .require _ => true
  | .revert => true
  | _ => false

/-- A sequence of `Stmt.revOnly` statements. -/
def Prog.revOnly {Γ Γ' : Ctx} : Prog C Γ Γ' → Bool
  | .nil => true
  | .cons s P => s.revOnly && P.revOnly

/-- A revert-only result, mapped. -/
theorem TRes.RevertOnly.map' {α β : Type} {t : TRes α} (h : t.RevertOnly) (f : α → β) :
    TRes.RevertOnly (t.map f) := by
  cases t with
  | ok a => exact TRes.RevertOnly.ok _
  | error e => intro e' he; cases he; exact h e rfl

theorem Stmt.run_revertOnly {Γ Γ' : Ctx} (s : Stmt C Γ Γ') (h : s.revOnly = true)
    (σ : State C Γ) : (s.run σ).RevertOnly := by
  cases s
  case opAssign op _ _ l r =>
    exact (Val.evalT_revertOnly σ r).bind fun v => OpLoc.storeT_revertOnly σ op l v
  case assignLocal i r =>
    exact (Val.evalT_revertOnly σ r).bind fun _ => TRes.RevertOnly.ok _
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
      intro _
      exact TRes.RevertOnly.map' (ih h.2 o.st) _
    | error e' => intro hs e he; cases he; exact hs _ rfl

/-! ## The halves from their obligations -/

/-- The exceptional half from the box obligation
`¬requires → [ T r; { body } ] false` of a body that halts only by a
revert. -/
theorem RevertSpec.ofContract {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {req : Fml C ps} (hb : body.revOnly = true) (h : FunContract ret body (.not req) .ff .box) :
    RevertSpec ret body req := by
  intro σ hn
  have h' := h σ hn
  have hr := Prog.run_revertOnly body hb (ret.enterT σ).st
  revert h' hr
  cases Prog.run (ret.enterT σ).st body with
  | ok o => exact fun h' _ => absurd h'.1 (fun hf => hf trivial)
  | error e =>
    intro _ hr
    exact ⟨e, rfl, by rw [hr e rfl]; trivial⟩

/-- A total specification from its two obligations, the parameters bound
by `∀` (`Fml.allArgs`), as `sol_symex; sol_close` prove them. -/
theorem TotalSpec.ofValid' {args : Args C Γ ps} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} {req : Fml C ps} {ens frame : Fml C (rs ++ (Olds ++ ps))}
    (hn : Fml.Valid (Fml.allArgs args (FunContract.obligation ret body req (.and ens frame) .diamond)))
    (hr : Fml.Valid (Fml.allArgs args (FunContract.obligation ret body (.not req) .ff .box)))
    (hb : body.revOnly = true := by rfl) :
    TotalSpec ret body req ens frame :=
  ⟨FunContract.ofValid' hn, RevertSpec.ofContract hb (FunContract.ofValid' hr)⟩

/-! ## A total specification is a box contract, and more -/

/-- What the diamond says of a run, the box says. -/
theorem Modality.afterRunTR_box_of_diamond {α : Type} {p : α → Prop} {r : TRes α}
    (h : Modality.diamond.afterRunTR p r) : Modality.box.afterRunTR p r := by
  cases r with
  | ok a => exact h
  | error e => exact ⟨trivial, h.2⟩

/-- A diamond contract is a box contract. -/
theorem FunContract.box_of_diamond {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {req : Fml C ps} {ens : Fml C (rs ++ (Olds ++ ps))}
    (h : FunContract ret body req ens .diamond) : FunContract ret body req ens .box :=
  fun σ hσ => Modality.afterRunTR_box_of_diamond (h σ hσ)

/-- **A total specification needs no precondition at the box**: where
`requires` fails the body reverts, which the box accepts. -/
theorem TotalSpec.boxTrue {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {req : Fml C ps} {ens frame : Fml C (rs ++ (Olds ++ ps))}
    (h : TotalSpec ret body req ens frame) :
    FunContract ret body .tt (.and ens frame) .box := by
  intro σ _
  by_cases hq : holds σ req
  · exact Modality.afterRunTR_box_of_diamond (h.normal σ hq)
  · obtain ⟨e, he, hr⟩ := h.revert σ hq
    rw [he]
    refine ⟨trivial, fun hp => ?_⟩
    cases hp
    exact hr

/-- The old box contract of a total specification. -/
theorem TotalSpec.box {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {req : Fml C ps} {ens frame : Fml C (rs ++ (Olds ++ ps))}
    (h : TotalSpec ret body req ens frame) :
    FunContract ret body req (.and ens frame) .box :=
  FunContract.box_of_diamond h.normal

/-! ## A body that reverts -/

/-- A body that reverts from every frame meets every box contract. -/
theorem FunContract.of_reverts {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {req : Fml C ps} {ens : Fml C (rs ++ (Olds ++ ps))}
    (h : ∀ σ : State C ps, ∃ e, Prog.run (ret.enterT σ).st body = .error e ∧ e.IsRevert) :
    FunContract ret body req ens .box := by
  intro σ _
  obtain ⟨e, he, hr⟩ := h σ
  rw [he]
  refine ⟨trivial, fun hp => ?_⟩
  cases hp
  exact hr

/-- …and no total specification whose `requires` holds somewhere. -/
theorem TotalSpec.not_of_reverts {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {req : Fml C ps} {ens frame : Fml C (rs ++ (Olds ++ ps))} (σ : State C ps)
    (hq : holds σ req) (h : ∃ e, Prog.run (ret.enterT σ).st body = .error e ∧ e.IsRevert) :
    ¬ TotalSpec ret body req ens frame := by
  intro ht
  obtain ⟨e, he, hr⟩ := h
  have hn := ht.normal σ hq
  unfold FunContract at hn
  rw [he] at hn
  have h1 : e = .exhausted := hn.1
  subst h1
  exact hr

end Solidity
