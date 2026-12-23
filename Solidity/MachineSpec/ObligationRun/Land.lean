import Solidity.Calculus.LifetimeMachine
import Solidity.Calculus.Deploy
import Solidity.MachineSpec.ObligationRun.Pieces

/-!
# Where an obligation's update lands

`resolve_lands`: the update of `specObligation C f` (`entryUpd`) resolves to one
that lands, from the state before the payment, on the entered state with the
snapshots before its locals: for a call the storage and the ledger before the
payment, for the constructor an initial storage and an empty ledger.
-/

namespace Solidity.MachineSpec

open Lifetime Semantics

variable {C : Contract}

/-! ## Where the update lands -/

/-- The ledger and the storage the snapshots `d` hold are `n` and `s`. -/
def Snaps (s : Storage C) (n : Ledger) {H : HTy} (d : List ((t : LTy) × t.TDenote C H)) : Prop :=
  (∀ v, ⟨.old, v⟩ ∈ d → v = s) ∧ ∀ v, ⟨.oldNet, v⟩ ∈ d → v = n

/-- `U` lands on `τ` with the snapshots `s` and `n` before its locals. -/
def LandsPast {Γ Δ : NCtx} (σ : State C Γ.ctx) (U : Upd C Γ.ctx Δ.ctx) (g : GlobT C σ.H)
    (s : Storage C) (n : Ledger) (τ : State C Γ.ctx) : Prop :=
  ∃ (h : Thin Γ.ctx Δ.ctx) (d : TEnv C τ.H Δ.ctx), Past Γ.names Γ.ctx Δ.names Δ.ctx h ∧
    Snaps s n (TEnv.off h d) ∧ U.Lands σ g (τ.lift h d)

/-- An element that sets the storage, the ledger or the balance, not a local. -/
theorem LandsPast.glob {Γ Δ : NCtx} {σ : State C Γ.ctx} {U : Upd C Γ.ctx Δ.ctx} {g g' : GlobT C σ.H}
    {s : Storage C} {n : Ledger} {τ : State C Γ.ctx} (hL : LandsPast σ U g s n τ)
    {e : UpdElem C Γ.ctx Δ.ctx} (he : e.globT σ g = some g')
    (hh : ∀ {t} (i : Idx Δ.ctx t), (U.snoc e).held i = U.held i) {τ' : State C Γ.ctx}
    (hg : ∀ {x : Storage C} {l : Ledger} {b}, τ' = { τ with storage := x, net := l, selfBalance := b } →
      g'.1 = { g.1 with storage := x, net := l, selfBalance := b })
    (ht : τ' = { τ with storage := τ'.storage, net := τ'.net, selfBalance := τ'.selfBalance }) :
    LandsPast σ (U.snoc e) g' s n τ' := by
  obtain ⟨h, d, p, hs, h₁, h₂, h₃⟩ := hL
  have hg := hg ht
  rw [ht]
  refine ⟨h, d, p, hs, ?_, ?_, fun i => hh i ▸ h₃ i⟩
  · show (U.globT σ).bind (e.globT σ) = _
    rw [h₁, Option.bind_some, he]
  · rw [hg, ← h₂]; rfl

/-- An update element that declares a snapshot. -/
private theorem resolve_snap {Γ Δ : NCtx} {U : Upd C Γ.ctx Δ.ctx} {e : NUpdElem C}
    {es : List (NUpdElem C)} {x : Var} {t : LTy} {r : Rhs C Γ.ctx t}
    (he : (∃ s, e = .store x s) ∨ e = .saveNet x ∨ e = .saveNetMt x)
    (own : elemTy.own Γ x e = .ok t) (fits : ∀ u, e.fits u = true → u = t)
    (hr : Rhs.resolveN Γ t e = .ok r) (hΔ : Idx Δ.ctx t → False) :
    Upd.resolveN (fun _ => none) Γ Δ U (e :: es) =
      Upd.resolveN (fun _ => none) Γ ((x, t) :: Δ) (U.decl x r) es := by
  have ht : elemTy (fun _ => none) Γ Δ x e = .ok t := by
    simp only [elemTy, elemTy.fallback, own]
    split
    · rename_i u i _
      rw [if_neg fun hf => hΔ (fits u hf ▸ i)]
    · rfl
  rcases he with ⟨_, rfl⟩ | rfl | rfl <;>
    simp only [Upd.resolveN, NUpdElem.setsLocal?, ht, hr, bind, Except.bind] <;> split <;>
    first | rfl | (rename_i i _ _; exact (hΔ i).elim)

theorem LandsPast.decl {Γ Δ : NCtx} {σ : State C Γ.ctx} {U : Upd C Γ.ctx Δ.ctx} {g : GlobT C σ.H}
    {s : Storage C} {n : Ledger} {τ : State C Γ.ctx} (hL : LandsPast σ U g s n τ) (x : Var)
    {t : LTy} (ht : IsSnap t) {r : Rhs C Γ.ctx t} {v : t.TDenote C τ.H}
    (hr : r.eval σ = some (LTy.VDen.ofT t v)) (hv : Snaps s n [⟨t, v⟩]) :
    LandsPast (Δ := (x, t) :: Δ) σ (U.decl x r) g s n τ :=
  let ⟨h, d, p, hs, hl⟩ := hL
  ⟨h.drop, (v, d), .snap x ht p,
    ⟨fun y hy => (List.mem_cons.1 hy).elim (fun e => hv.1 y (e ▸ List.mem_cons_self)) (hs.1 y),
      fun y hy => (List.mem_cons.1 hy).elim (fun e => hv.2 y (e ▸ List.mem_cons_self)) (hs.2 y)⟩,
    Upd.lands_decl hl x hr⟩

/-- The snapshots an obligation takes, resolved and landed. -/
private theorem resolve_snaps {Γ : NCtx} (hΓ : ∀ {t}, IsSnap t → Idx Γ.ctx t → False)
    {σ τ : State C Γ.ctx} {U : Upd C Γ.ctx Γ.ctx} {g : GlobT C σ.H} {s : Storage C} {n : Ledger}
    (ctor old oldNet : Bool) (es : List (NUpdElem C)) (hL : LandsPast σ U g s n τ)
    (hs : s = if ctor then Storage.init C else σ.storage) (hn : n = if ctor then [] else σ.net) :
    ∃ (Δ : NCtx) (U' : Upd C Γ.ctx Δ.ctx), LandsPast σ U' g s n τ ∧
      Upd.resolveN (fun _ => none) Γ Γ U
        (((if old then [.store oldVar (if ctor then .mtSt else .storage)] else []) ++
          if oldNet then [if ctor then .saveNetMt oldNetVar else .saveNet oldNetVar] else []) ++ es) =
        Upd.resolveN (fun _ => none) Γ Δ U' es := by
  have one : @Snaps C s n τ.H [⟨.old, s⟩] ∧
      @Snaps C s n τ.H [⟨.oldNet, n⟩] := by
    constructor <;> constructor <;> intro v h <;> cases List.mem_singleton.1 h <;> rfl
  have net : ∀ {Δ : NCtx} {U : Upd C Γ.ctx Δ.ctx}, LandsPast σ U g s n τ → (Idx Δ.ctx .oldNet → False) →
      ∃ (Δ' : NCtx) (U' : Upd C Γ.ctx Δ'.ctx), LandsPast σ U' g s n τ ∧
      Upd.resolveN (fun _ => none) Γ Δ U
        ((if oldNet then [if ctor then .saveNetMt oldNetVar else .saveNet oldNetVar] else []) ++ es) =
        Upd.resolveN (fun _ => none) Γ Δ' U' es := by
    intro Δ U hL hΔ
    cases oldNet
    · exact ⟨Δ, U, hL, rfl⟩
    cases ctor
    · exact ⟨_, _, hL.decl oldNetVar (.inr rfl) (r := .saveNet) (v := n) (hn ▸ rfl) one.2,
        resolve_snap (.inr (.inl rfl)) rfl
          (fun u h => by cases u <;> first | rfl | cases h) rfl hΔ⟩
    · exact ⟨_, _, hL.decl oldNetVar (.inr rfl) (r := .saveNetMt) (v := n) (hn ▸ rfl) one.2,
        resolve_snap (.inr (.inr rfl)) rfl
          (fun u h => by cases u <;> first | rfl | cases h) rfl hΔ⟩
  rw [List.append_assoc]
  cases old
  · exact net hL (hΓ (.inr rfl))
  have next {r : Rhs C Γ.ctx .old} (hr : r.eval σ = some s) :=
    net (hL.decl oldVar (.inl rfl) (r := r) (v := s) hr one.1) (fun | .there i => hΓ (.inr rfl) i)
  cases ctor
  · obtain ⟨Δ, U', hL', e⟩ := next (r := .store (.app0 .storage)) (hs ▸ rfl)
    exact ⟨Δ, U', hL', (resolve_snap (.inl ⟨_, rfl⟩) rfl
      (fun u h => by cases u <;> first | rfl | cases h) rfl (hΓ (.inl rfl))).trans e⟩
  · obtain ⟨Δ, U', hL', e⟩ := next (r := .store (.app0 .mtSt)) (hs ▸ rfl)
    exact ⟨Δ, U', hL', (resolve_snap (.inl ⟨_, rfl⟩) rfl
      (fun u h => by cases u <;> first | rfl | cases h) rfl (hΓ (.inl rfl))).trans e⟩

theorem LandsPast.nil {Γ : NCtx} (hΓ : ∀ {t}, IsSnap t → Idx Γ.ctx t → False) (σ : State C Γ.ctx)
    (s : Storage C) (n : Ledger) : LandsPast σ (Upd.nil) σ.globG s n σ := by
  obtain ⟨h, p⟩ := Past.self Γ hΓ
  obtain ⟨-, _, k⟩ := p.same (C := C) hΓ
  refine ⟨h, σ.env, p, ?_, ?_⟩
  · rw [(k σ.env σ.env).2]; exact ⟨nofun, nofun⟩
  · change (Upd.nil : Upd C Γ.ctx Γ.ctx).Lands σ σ.globG (σ.withEnv (TEnv.put h σ.env σ.env))
    rw [(k σ.env σ.env).1]
    exact Upd.lands_nil σ

/-- The ledger with the payment added to the sender's entry, a new one if there was none. -/
def paidNet (n : Ledger) (tx : TTx) : Ledger :=
  Semantics.setBy tx.msgSender ((Semantics.lookupBy tx.msgSender n).getD 0 + tx.msgValue.1) n

/-- The state `τ` the call runs from, `σ` the state before the payment. For the
constructor `σ` gives only the transaction, for a function that is not payable `τ` is `σ`. -/
def Enters {Γ : Ctx} (ctor payable : Bool) (σ τ : State C Γ) : Prop :=
  if ctor then τ = { σ with
      storage := Storage.init C, net := [Prod.mk σ.tx.msgSender σ.tx.msgValue.1], selfBalance := σ.tx.msgValue }
  else if payable then ∃ b : PrimTy.uint.Denote, b.1 = σ.selfBalance.1 + σ.tx.msgValue.1 ∧
      τ = { σ with net := paidNet σ.net σ.tx, selfBalance := b }
  else τ = σ

/-- What an obligation's update lands on, `σ` the world before the payment: the
entered state, with the storage and the ledger of `σ` as its snapshots; for a
deployment the deployed state, with an empty contract as its snapshots. -/
theorem resolve_lands {Γ Δ : NCtx} (hΓ : ∀ {t}, IsSnap t → Idx Γ.ctx t → False)
    {σ τ : State C Γ.ctx} {ctor payable old oldNet : Bool} {U : Upd C Γ.ctx Δ.ctx}
    (h : Upd.resolveN (fun _ => none) Γ Γ .nil (entryUpd C ctor payable old oldNet) = .ok ⟨Δ, U⟩)
    (hτ : Enters ctor payable σ τ) :
    ∃ g, LandsPast σ U g (if ctor then Storage.init C else σ.storage) (if ctor then [] else σ.net) τ := by
  have h0 := LandsPast.nil hΓ σ (if ctor then Storage.init C else σ.storage) (if ctor then [] else σ.net)
  cases ctor
  · obtain ⟨Δ', U', hL, e⟩ := resolve_snaps hΓ false old oldNet (if payable then
      [.net (.env .msgSender) .add (.env .msgValue), .selfBalance .add (.env .msgValue)] else []) h0 rfl rfl
    have h := e.symm.trans h
    cases payable
    · cases h; cases hτ; exact ⟨_, hL⟩
    · obtain ⟨b, hb, rfl⟩ := hτ
      cases h
      have hn := hL.glob (e := .net (.app0 (.env .msgSender)) .add (.app0 (.env .msgValue)))
        (g' := σ.globG.withNet (paidNet σ.net σ.tx)) (τ' := { σ with net := paidNet σ.net σ.tx })
        rfl (fun _ => rfl) (fun h => by cases h; rfl) rfl
      have hf : PrimTy.uint.ofInt? (σ.selfBalance.1 + σ.tx.msgValue.1) = some b := by
        rw [← hb]; exact dif_pos b.2
      exact ⟨_, hn.glob (e := .selfBalance .add (.app0 (.env .msgValue)))
        (g' := (σ.globG.withNet (paidNet σ.net σ.tx)).withBalance b)
        (congrArg (Option.bind · fun b => some (GlobT.withBalance _ b)) hf)
        (fun _ => rfl) (fun h => by cases h; rfl) rfl⟩
  · have hs := h0.glob (e := .storage (.app0 .mtSt)) (g' := σ.globG.withStorage (Storage.init C))
      (τ' := { σ with storage := Storage.init C }) rfl (fun _ => rfl) (fun h => by cases h; rfl) rfl
    obtain ⟨Δ', U', hL, e⟩ := resolve_snaps hΓ true old oldNet
      [.netMt (.env .msgSender) (.env .msgValue), .setBalance (.env .msgValue)] hs rfl rfl
    have h := e.symm.trans h
    cases h
    cases hτ
    have hn := hL.glob (e := .netMt (.app0 (.env .msgSender)) (.app0 (.env .msgValue)))
      (g' := (σ.globG.withStorage (Storage.init C)).withNet [(σ.tx.msgSender, σ.tx.msgValue.1)])
      (τ' := { σ with storage := Storage.init C, net := [Prod.mk σ.tx.msgSender σ.tx.msgValue.1] })
      rfl (fun _ => rfl) (fun h => by cases h; rfl) rfl
    exact ⟨_, hn.glob (e := .setBalance (.app0 (.env .msgValue)))
      (g' := ((σ.globG.withStorage (Storage.init C)).withNet
        [(σ.tx.msgSender, σ.tx.msgValue.1)]).withBalance σ.tx.msgValue)
      rfl (fun _ => rfl) (fun h => by cases h; rfl) rfl⟩

/-- info: 'Solidity.MachineSpec.resolve_lands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resolve_lands

end Solidity.MachineSpec
