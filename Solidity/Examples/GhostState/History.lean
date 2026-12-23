import Solidity.Calculus.Sum.Syntax
import Solidity.Calculus.Sum.Update
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.GhostState.Rules

/-!
# A ghost history makes an invariant provable

```solidity
contract MatchedVault {
    uint total; bool paid;
    // ghost seq<int> history;
    function deposit(uint v) public {
        // ghost history := history + [v];
        total += v;
        total += v;                     // the sponsor matches it
        if (total == 7) { paid = true; }
    }
}
```

`paid` is never set, but `!paid` alone is not kept by `deposit`: from
`total == 1`, `deposit(3)` sets it (`notPaid_not_inductive`).  With the ghost
history of the deposits the invariant is `total == 2 * sum(history) && !paid`,
and `deposit` keeps it (`deposit_keeps`): it says what `total` is made of,
which no statement about the contract's own state does.  Erasure carries the
result back to the contract, whose function has no ghost code: after any
sequence of deposits `total` is twice their sum (`reached_total`), and `paid`
is `false` (`never_paid`).  For `never_paid` alone "`total` is even" would do;
that `total` is twice the sum of the deposits needs a record of them.
-/

namespace Solidity.Examples.GhostState.History

open Solidity.GhostState
open Solidity.MappingSum (Word readWord read_save)

/-- Deposits matched one to one, with a payout at a total of seven. -/
def MatchedVault : Contract := contract!{
  uint total; bool paid;
  function deposit(uint v) public {
    total += v; total += v; if (total == 7) { paid = true; }
  }
}

/-- The contract's own call `deposit(v)`, `v` a parameter. -/
def plainDeposit : Prog MatchedVault [.val .uint] [.val .uint] := sumCall[MatchedVault]{ deposit }

/-! ## The annotated program -/

/-- The ghost fields: `ghost seq<int> history;`. -/
abbrev Fields : GCtx := [.seq .int]

/-- `history` -/
abbrev history {Δ : GCtx} : GVar Fields Δ (.seq .int) := .field .here

section
variable {Γ : Ctx} {Δ : GCtx}

/-- `total`, a term of the logic. -/
abbrev total : Tm MatchedVault Γ (.val .uint) :=
  .app2 .find (.app0 .storage) (.app0 (.root "total" rfl))

/-- `paid`, a term of the logic. -/
abbrev paid : Tm MatchedVault Γ (.val .bool) :=
  .app2 .find (.app0 .storage) (.app0 (.root "paid" rfl))

/-- `!paid`, which names no ghost variable. -/
abbrev notPaid : Spec MatchedVault Γ := .eq paid (.app0 (.lit false))

/-- `total == 2 * sum(history) && !paid` -/
abbrev inv : GSpec MatchedVault Fields Γ Δ :=
  .and (.eq (.toInt (.read (.val total))) (.op .mul (.num 2) (.sum (.var history)))) (.base notPaid)

end

/-- `total += v;` -/
abbrev addV : Stmt MatchedVault [.val .uint] [.val .uint] :=
  .opAssign .add rfl rfl (.root "total" rfl) (.simple (.local .here))

/-- `total == 7` -/
abbrev atSeven : Val MatchedVault [.val .uint] .bool :=
  .binop .eqB rfl rfl (.read (.root "total" rfl)) (.simple (.lit 7 rfl))

/-- `if (total == 7) { paid = true; }` -/
abbrev payout : Stmt MatchedVault [.val .uint] [.val .uint] :=
  .ite atSeven
    (.cons (.assign (.root "paid" rfl) (.val (.simple (.bool true)))) .nil) .nil

/-- The body of `deposit`, its first line a ghost assignment that reads the
runtime parameter `v`. -/
abbrev body : GProg MatchedVault Fields [.val .uint] [] [.val .uint] [] :=
  gp{ ghost history := (.snoc (.var history) (.toInt (.read (.val (.pvV .here))))) ;
    gp{ (.code addV) ; gp{ (.code addV) ; gp{ (.code payout) ; gp{ } } } } }

/-- The call `deposit(v)`, its body annotated. -/
abbrev deposit : GProg MatchedVault Fields [.val .uint] [] [.val .uint] [] :=
  gp{ (.call "deposit" (.snoc .nil .uint (.fresh "se" 1) (.simple (.local .here)))
    (.rets .nil) body) ; gp{ } }

/-- **The erasure is the contract's own function.** -/
theorem erase_deposit : deposit.erase = plainDeposit := rfl

/-! ## The invariant -/

private abbrev totalAt : SRef MatchedVault (.prim .uint) := .ofRoot "total" rfl
private abbrev paidAt : SRef MatchedVault (.prim .bool) := .ofRoot "paid" rfl

/-- The slot `paid` holds `false`. -/
def Unpaid (s : Storage MatchedVault) : Prop := s.find paidAt = some (.prim (p := .bool) false)

/-- `!paid` holds exactly at an unset slot. -/
theorem notPaid_sat {Γ : Ctx} (σ : State MatchedVault Γ) :
    (notPaid (Γ := Γ)).sat σ ↔ Unpaid σ.storage := by
  show (∃ v, (σ.storage.find paidAt).map SVal.view = some v ∧
    some (show PrimTy.bool.Denote from false) = some v) ↔ _
  unfold Unpaid
  cases σ.storage.find paidAt with
  | none => exact ⟨fun ⟨_, h, _⟩ => (nomatch h), fun h => (nomatch h)⟩
  | some x =>
    cases x with
    | prim x =>
      constructor
      · rintro ⟨_, h, h'⟩
        cases h'
        exact congrArg (fun b => some (SVal.prim (p := .bool) b)) (Option.some.inj h)
      · intro h
        cases h
        exact ⟨_, rfl, rfl⟩

/-- The invariant, read in the runtime storage and the ghost history. -/
theorem inv_sat {Γ : Ctx} {Δ : GCtx} (σ : State MatchedVault Γ) (g : GSt Fields Δ) :
    (inv (Γ := Γ) (Δ := Δ)).sat σ g ↔
      readWord σ.storage totalAt = 2 * List.sum (α := Int) g.fields.1 ∧ Unpaid σ.storage := by
  refine and_congr (iff_of_eq (congrArg (· = 2 * List.sum (α := Int) g.fields.1) ?_))
    (notPaid_sat σ)
  show toInt (p := .uint) (((σ.storage.find totalAt).map SVal.view).getD (PrimTy.dflt .uint)) = _
  unfold readWord
  cases σ.storage.find totalAt with
  | none => rfl
  | some x => cases x; rfl

/-- A partial step under the box: a failure reverts. -/
private theorem box_ofOpt {α β : Type} {Q : β → Prop} {o : Option α} {k : α → TRes β}
    (h : ∀ a, o = some a → Modality.box.afterRunTR Q (k a)) :
    Modality.box.afterRunTR Q (TRes.ofOpt o >>= k) := by
  cases o with
  | none => exact ⟨trivial, nofun⟩
  | some a => exact h a rfl

/-- A step that ends, under the box. -/
private theorem box_ok {β : Type} {Q : β → Prop} {b : β} (h : Q b) :
    Modality.box.afterRunTR Q (.ok b) := by
  unfold Modality.afterRunTR; exact ⟨h, nofun⟩

/-- A weaker postcondition. -/
private theorem box_mono {β : Type} {Q R : β → Prop} (h : ∀ b, Q b → R b) {r : TRes β}
    (hr : Modality.box.afterRunTR Q r) : Modality.box.afterRunTR R r := by
  cases r with
  | error e => exact hr
  | ok b => exact box_ok (h b hr.1)

/-- What the box says of a run that ends. -/
private theorem box_inv {β : Type} {Q : β → Prop} {r : TRes β} {b : β} (hb : r = .ok b)
    (h : Modality.box.afterRunTR Q r) : Q b := by
  subst hb
  exact h.1

/-- `total += v;` either reverts or stores the sum. -/
private theorem addV_step {σ : State MatchedVault [.val .uint]}
    {Q : Out MatchedVault σ.H [.val .uint] → Prop}
    (h : ∀ (w : Word) t, w.val = readWord σ.storage totalAt + σ.env.1.val →
      σ.storage.save totalAt (.prim w) = some t → Q ⟨σ.withStorage t, List.prefix_refl _⟩) :
    Modality.box.afterRunTR Q (addV.runR σ) := by
  show Modality.box.afterRunTR Q (opStoreT σ .add totalAt σ.env.1)
  refine box_ofOpt fun x hx => box_ofOpt fun w hw => box_ofOpt fun t ht => box_ok (h w t ?_ ht)
  unfold readWord
  rw [hx]
  cases x with
  | prim x =>
    have hw : PrimTy.uint.ofInt? (x.val + σ.env.1.val) = some w := hw
    simp only [PrimTy.ofInt?] at hw
    split at hw <;> cases hw
    rfl

/-- `if (total == 7) { paid = true; }` does nothing at an even total. -/
private theorem payout_step {σ : State MatchedVault [.val .uint]}
    {Q : Out MatchedVault σ.H [.val .uint] → Prop} {n : Int}
    (hn : readWord σ.storage totalAt = 2 * n) (h : Q ⟨σ, List.prefix_refl _⟩) :
    Modality.box.afterRunTR Q (payout.runR σ) := by
  show Modality.box.afterRunTR Q (Val.evalT σ atSeven >>= _)
  refine (Modality.afterRunTR_bind_iff ..).mpr ?_
  have hc : Val.evalT σ atSeven =
      ((TRes.ofOpt (σ.storage.find totalAt) >>= fun v => pure v.view) >>= fun x : Word =>
        TRes.ofOpt (some (show PrimTy.bool.Denote from decide (x.val = 7)))) := rfl
  rw [hc]
  cases hx : σ.storage.find totalAt with
  | none => exact ⟨trivial, nofun⟩
  | some x =>
    cases x with
    | prim x =>
      unfold readWord at hn
      rw [hx] at hn
      have hn : x.val = 2 * n := hn
      have ne : decide (x.val = 7) = false := decide_eq_false (by omega)
      show Modality.box.afterRunTR _ (.ok (decide (x.val = 7)) : TRes PrimTy.bool.Denote)
      rw [ne]
      exact box_ok (box_ok h)

/-- The history grown by `a` sums to `a` more. -/
private theorem sum_snoc (a : Int) : (l : List Int) → (l ++ [a]).sum = l.sum + a
  | [] => by simp
  | b :: l => by
    show b + (l ++ [a]).sum = b + l.sum + a
    rw [sum_snoc a l, Int.add_assoc]

/-- `total` and `paid` are different slots. -/
private theorem total_paid : Theory.diverges totalAt.labels paidAt.labels = true := by
  rw [SRef.labels_eq, SRef.labels_eq]
  rfl

/-- The body, line by line: the ghost rule for the assignment, then the
three runtime statements. -/
private theorem body_keeps (σ : State MatchedVault [.val .uint]) (g : GSt Fields [])
    (hi : (inv (Γ := [.val .uint]) (Δ := [])).sat σ g) :
    dl{ ghostRun[.box] body ; inv }.sat σ g := by
  obtain ⟨ht, hp⟩ := (inv_sat σ g).mp hi
  refine ((GhostTaclet.ghostAssignment ..).sound σ g).mpr ?_
  refine (sat_modal_code ..).mpr (addV_step fun w t hw hs => ?_)
  refine (sat_modal_code ..).mpr (addV_step fun w' t' hw' hs' => ?_)
  have htotal : readWord t' totalAt = 2 * (List.sum (α := Int) g.fields.1 + σ.env.1.val) := by
    rw [read_save hs', hw']
    show readWord t totalAt + σ.env.1.val = _
    rw [read_save hs, hw, ht]
    omega
  refine (sat_modal_code ..).mpr (payout_step htotal ?_)
  refine ((GhostTaclet.ghostEmptyModality ..).sound _ _).mpr ((inv_sat _ _).mpr ⟨?_, ?_⟩)
  · refine htotal.trans (congrArg (2 * ·) ?_)
    show _ = List.sum (α := Int) (List.append g.fields.1 [σ.env.1.val])
    exact (sum_snoc _ _).symm
  · refine (Storage.find_save_frame total_paid hs').trans ?_
    exact (Storage.find_save_frame total_paid hs).trans hp

/-- **`deposit` keeps the ghost invariant**, from every runtime and every
ghost state: a run that ends ends in it, and none panics. -/
theorem deposit_keeps (σ : State MatchedVault [.val .uint]) (g : GSt Fields []) :
    (GSpec.imp inv dl{ ghostRun[.box] deposit ; inv }).sat σ g := by
  intro hi
  refine (sat_modal_stmt ..).mpr ?_
  have hb := body_keeps (σ.withEnv (σ.env.1, ())) ⟨g.fields, ()⟩
    ((inv_sat _ _).mpr ((inv_sat σ g).mp hi))
  show Modality.box.afterRunTR _ (body.run (σ.withEnv (σ.env.1, ())) ⟨g.fields, ()⟩ >>= _)
  refine (Modality.afterRunTR_bind_iff ..).mpr (box_mono (fun o ho => box_ok ?_) hb)
  exact ((GhostTaclet.ghostEmptyModality ..).sound _ _).mpr
    ((inv_sat _ _).mpr ((inv_sat _ _).mp ho))

/-! ## The contract without ghost code -/

/-- The state `total == 1`, `v == 3`. -/
private def oneThree : State MatchedVault [.val .uint] :=
  ((State.init MatchedVault).withStorage
    (((Storage.init MatchedVault).save totalAt (.prim ⟨1, rfl⟩)).getD (Storage.init _))).push
      (t := .val .uint) ⟨3, rfl⟩

/-- `!paid` alone is not kept: at `total == 1`, `deposit(3)` pays out. -/
theorem notPaid_not_inductive : ∃ (σ : State MatchedVault [.val .uint]),
    (notPaid (Γ := [.val .uint])).sat σ ∧ ¬ (Spec.box plainDeposit notPaid).sat σ := by
  refine ⟨oneThree, (notPaid_sat _).mpr rfl, fun h => ?_⟩
  have hr : (Prog.run oneThree plainDeposit).toOption.map (fun o => o.st.storage.find paidAt) =
      some (some (.prim (p := .bool) true)) := by rfl
  have h := (specModal_sat .box plainDeposit notPaid oneThree).mp h
  cases hp : Prog.run oneThree plainDeposit with
  | error e => rw [hp] at hr; exact nomatch hr
  | ok o =>
    rw [hp] at hr h
    have hu := (notPaid_sat _).mp h.1
    unfold Unpaid at hu
    exact nomatch hu.symm.trans (Option.some.inj hr)

/-- The ghost state passes a runtime statement as it is. -/
private theorem code_run {F : GCtx} {Γ Γ₁ Γ' : Ctx} {Δ Δ' : GCtx} {s : Stmt MatchedVault Γ Γ₁}
    {P : GProg MatchedVault F Γ₁ Δ Γ' Δ'} {σ : State MatchedVault Γ} {g : GSt F Δ}
    {p : Out MatchedVault σ.H Γ' × GSt F Δ'} (h : (GProg.stmt (.code s) P).run σ g = .ok p) :
    ∃ (τ : State MatchedVault Γ₁) (q : _), P.run τ g = .ok q ∧ q.2 = p.2 := by
  change ((s.runR σ).map (·, g) >>= fun o => P.run o.1.st o.2 >>= _) = _ at h
  cases hs : s.runR σ with
  | error e => rw [hs] at h; exact nomatch h
  | ok o =>
    rw [hs] at h
    change (P.run o.st g >>= _) = _ at h
    cases hP : P.run o.st g with
    | error e => rw [hP] at h; exact nomatch h
    | ok q => rw [hP] at h; cases h; exact ⟨_, q, hP, rfl⟩

/-- `deposit(v)` adds `v` to the history, and nothing else. -/
theorem deposit_notes {σ : State MatchedVault [.val .uint]} {g : GSt Fields []}
    {p : Out MatchedVault σ.H [.val .uint] × GSt Fields []} (h : deposit.run σ g = .ok p) :
    p.2.fields.1 = g.fields.1 ++ [σ.env.1.val] := by
  change (body.run (σ.withEnv (σ.env.1, ())) ⟨g.fields, ()⟩ >>= _) >>= _ = _ at h
  cases hb : body.run (σ.withEnv (σ.env.1, ())) ⟨g.fields, ()⟩ with
  | error e => rw [hb] at h; exact nomatch h
  | ok q =>
    rw [hb] at h
    cases h
    obtain ⟨_, _, h₁, e₁⟩ := code_run ((run_ghost ..).symm.trans hb)
    obtain ⟨_, _, h₂, e₂⟩ := code_run h₁
    obtain ⟨_, _, h₃, e₃⟩ := code_run h₂
    cases h₃
    exact congrArg (·.fields.1) (e₃.trans (e₂.trans e₁)).symm

/-- The storages the contract reaches with the amounts deposited: deployed,
then any calls of `deposit`, each from any sender, with any amount. -/
inductive Reached : Storage MatchedVault → List Int → Prop where
  | deployed : Reached (Storage.init MatchedVault) []
  | deposit {σ : State MatchedVault [.val .uint]} {l : List Int} (h : Reached σ.storage l)
      {o : Out MatchedVault σ.H [.val .uint]} (hr : Prog.run σ plainDeposit = .ok o) :
      Reached o.st.storage (l ++ [σ.env.1.val])

/-- **`total` is twice the sum of the deposits made**, and `paid` is unset: a
statement about the contract's own runs, proved with its ghost history, which
holds just those deposits. -/
theorem reached_total {s : Storage MatchedVault} {l : List Int} (h : Reached s l) :
    readWord s totalAt = 2 * l.sum ∧ Unpaid s := by
  induction h with
  | deployed => exact ⟨by rfl, by rfl⟩
  | @deposit σ l h o hr ih =>
    let g : GSt Fields [] := ⟨(l, ()), ()⟩
    have hk : Modality.box.afterRunTR (fun p : Out MatchedVault σ.H [.val .uint] × GSt Fields [] =>
        inv.sat p.1.st p.2) (deposit.run σ g) := deposit_keeps σ g ((inv_sat σ g).mpr ih)
    have he := deposit.run_erase σ g
    rw [erase_deposit, hr] at he
    cases hp : deposit.run σ g with
    | error e => rw [hp] at he; exact nomatch he
    | ok p =>
      rw [hp] at he
      cases Except.ok.inj he
      have hi := box_inv hp hk
      have hi := (inv_sat _ _).mp hi
      rwa [deposit_notes hp] at hi

/-- **No deposits ever pay out.** -/
theorem never_paid {s : Storage MatchedVault} {l : List Int} (h : Reached s l) : Unpaid s :=
  (reached_total h).2

end Solidity.Examples.GhostState.History
