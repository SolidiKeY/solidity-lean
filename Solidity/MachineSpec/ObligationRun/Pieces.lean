import Solidity.MachineSpec.Lifetime
import Solidity.MachineSpec.ObligationRun.Place

/-!
# The pieces of an obligation, and what `entry` reads of them

`specObligation C f` and `MachineSpec.entry C f` are both built from
`specPieces C f`. `shape` says what each piece is, `entry_pieces` what `entry`
keeps: the same parameters, facts, requires and call. For a function the first
`C.inv.length` stated clauses are the invariants, and `entry` leaves them out;
for the constructor every stated clause is a requires, and `entry` keeps it.
-/

namespace Solidity.MachineSpec

open Lifetime Semantics

variable {C : Contract}

/-! ## The pieces of an obligation -/

/-- Where an invariant is compiled, as `stateFml` does. -/
def invCtx (C : Contract) : SpecCtx C :=
  { storage := .storage, ensures := false, locals := [], result := none }

/-- The update of an obligation: the snapshots something reads, and the payment
(for the constructor: the deployment). -/
def entryUpd (C : Contract) (ctor payable old oldNet : Bool) : List (NUpdElem C) :=
  let snap := (if old then [.store oldVar (if ctor then .mtSt else .storage)] else []) ++
    if oldNet then [if ctor then .saveNetMt oldNetVar else .saveNet oldNetVar] else []
  if ctor then
    [.storage .mtSt] ++ snap ++ [.netMt (.env .msgSender) (.env .msgValue), .setBalance (.env .msgValue)]
  else snap ++ if payable then
    [.net (.env .msgSender) .add (.env .msgValue), .selfBalance .add (.env .msgValue)] else []

/-- What the pieces of `f`'s obligation are. -/
structure Shape {f : Name} (w : SpecPiecesContextV1 C f) : Prop where
  invariants : C.inv.mapM (SpecExpr.fml C (invCtx C)) = .ok w.invariants
  stated : ∃ reqs, w.legacy.2.1 = (if (f == "constructor") = true then [] else w.invariants) ++ reqs
  update : ∃ old oldNet, w.legacy.2.2.1 =
    entryUpd C (f == "constructor") w.declaration.payable old oldNet
  unpaid : w.declaration.payable = false → NRead.eq (.env .msgValue) (.num 0) ∈ w.legacy.1
  post : w.postContext.storage = .storage ∧ w.postContext.ensures = true ∧
    w.postContext.ledger = none

/-- The pieces have this shape. -/
theorem shape {f : Name} {w : SpecPiecesContextV1 C f}
    (h : specPiecesWithContextV1 C f = .ok w) : Shape w := by
  unfold specPiecesWithContextV1 at h
  dsimp only at h
  split at h
  · obtain ⟨_, h', _⟩ := bind_ok h; cases h'
  rename_i d hd
  obtain ⟨_, e, h⟩ := bind_ok h
  cases e
  dsimp only at h
  split at h
  · obtain ⟨_, h', _⟩ := bind_ok h; cases h'
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨Γ, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨rets, -, h⟩ := bind_ok h
  have tail : ∀ {α : Type} {b : Bool} {x : Except String α} {y : Except String (SpecPiecesContextV1 C f)},
      (if b = true then x >>= fun _ => y else y) = .ok w → y = .ok w := by
    intro α b x y h
    split at h
    · exact (bind_ok h).choose_spec.2
    · exact h
  replace h := tail h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨inv, hinv, h⟩ := bind_ok h
  obtain ⟨reqs, -, h⟩ := bind_ok h
  obtain ⟨ensured, -, h⟩ := bind_ok h
  generalize d.spec.assignable = assignable at h
  cases assignable
  all_goals
    repeat obtain ⟨_, -, h⟩ := bind_ok h
    have h := Except.ok.inj h
    subst h
    refine ⟨hinv, ⟨reqs, rfl⟩, ⟨_, _, rfl⟩, fun hp => ?_, rfl, rfl, rfl⟩
    apply List.mem_append_right
    rw [if_neg (by rw [hp]; nofun)]
    exact List.mem_cons_self

/-- What a successful `mapM` returns. -/
theorem mapM_mem {α β : Type} {f : α → Except String β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = .ok ys → ys.length = xs.length ∧ ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y
  | [], _, h => by cases h; exact ⟨rfl, nofun⟩
  | x :: xs, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨ys, hs, h⟩ := bind_ok h
    cases h
    obtain ⟨hl, hm⟩ := mapM_mem hs
    refine ⟨congrArg Nat.succ hl, List.forall_mem_cons.2 ⟨⟨x, List.mem_cons_self, hy⟩, fun z hz => ?_⟩⟩
    obtain ⟨u, hu, e⟩ := hm z hz
    exact ⟨u, List.mem_cons_of_mem _ hu, e⟩

/-- What `entry` reads, and what the obligation states of it. -/
theorem entry_pieces {f : Name} {Γ : NCtx} {pre : Fml C Γ.ctx} {Γ' : Ctx} {P : Prog C Γ.ctx Γ'}
    (h : entry C f = .ok ⟨Γ, pre, Γ', P⟩) : ∃ w reqs, specPiecesWithContextV1 C f = .ok w ∧
      specParams C f = .ok Γ ∧ SProg.chain Γ.names Γ.ctx w.legacy.2.2.2.1 = .ok ⟨Γ', P⟩ ∧
      w.legacy.2.1 = (if (f == "constructor") = true then [] else w.invariants) ++ reqs ∧
      NRead.conj (w.legacy.1 ++ reqs) Γ = .ok pre := by
  unfold entry at h
  obtain ⟨⟨facts, stated, U, call, posts⟩, hw, h⟩ := bind_ok h
  obtain ⟨Γ, hΓ, h⟩ := bind_ok h
  obtain ⟨pre, hp, h⟩ := bind_ok h
  obtain ⟨⟨Γ', P⟩, hP, h⟩ := bind_ok h
  cases h
  rw [← specPiecesWithContextV1_forget] at hw
  cases hs : specPiecesWithContextV1 C f with
  | error => rw [hs] at hw; cases hw
  | ok w =>
    rw [hs] at hw
    replace hw : w.legacy = _ := Except.ok.inj hw
    obtain ⟨reqs, hr⟩ := (shape hs).stated
    refine ⟨w, reqs, rfl, hΓ, by rw [hw]; exact hP, hr, ?_⟩
    rw [hw] at hr ⊢
    rw [← hp]
    dsimp only at hr ⊢
    have hl := (mapM_mem (shape hs).invariants).1
    split at hr
    · simp only [*, if_true, List.nil_append]
    · rename_i hf; rw [if_neg hf, hr, ← hl, List.drop_left]

/-- info: 'Solidity.MachineSpec.entry_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms entry_pieces

end Solidity.MachineSpec
