import Solidity.Examples.Stress.PredictionMarket.Runs
import Solidity.Examples.SumInvariants.FeeOnTransfer

/-! # Payouts and open claims never exceed the stakes

`Reach staked paid s`: a history of committed calls from deployment leads to the storage `s`,
`staked` wei came in through `buy`, and `redeem` and `refund` returned `paid` wei in all.
This is the contract's bookkeeping, not its balance: that each returned amount is the ether sent, and
that a payment succeeds, is not proved. Runs are the deterministic ones, where the receiver of ether
does not call back. The two views, which solc keeps from writing, are left out. -/

namespace Solidity.Examples.Stress.PredictionMarket
open MappingSum

/-- What the holder `k` can still collect from a settled market. -/
def claim (s : Storage M) (k : Word) : Int :=
  if oc s = 1 then (tY s + tN s) * Y s k / tY s else if oc s = 2 then (tY s + tN s) * N s k / tN s
  else if oc s = 3 then Y s k + N s k else 0
/-- What all holders together can still collect. -/
def claims (s : Storage M) : Int := bsum (extend (claim s)) (2^256)
/-- A deployed market, with the ether staked and paid out so far. Each step is a committed call
by any sender at any time; a reverted call changes nothing. -/
inductive Reach : Int → Int → Storage M → Prop
  | deploy {σ o} (h0 : σ.storage = Storage.init M) (hr : constructorC.run σ = .ok o) : Reach 0 0 o.st.storage
  | buy {a b σ o} (h : Reach a b σ.storage) (hr : buyC.run σ = .ok o) : Reach (a + σ.tx.msgValue.val) b o.st.storage
  | resolve {a b σ o} (h : Reach a b σ.storage) (hr : resolveC.run σ = .ok o) : Reach a b o.st.storage
  | voidExpired {a b σ o} (h : Reach a b σ.storage) (hr : voidExpiredC.run σ = .ok o) : Reach a b o.st.storage
  | redeem {a b σ o} (h : Reach a b σ.storage) (hr : redeemC.run σ = .ok o) : Reach a (b + o.st.env.1.val) o.st.storage
  | refund {a b σ o} (h : Reach a b σ.storage) (hr : refundC.run σ = .ok o) : Reach a (b + o.st.env.1.val) o.st.storage
  | setOracle {a b σ o} (h : Reach a b σ.storage) (hr : setOracleC.run σ = .ok o) : Reach a b o.st.storage
  | setPaused {a b σ o} (h : Reach a b σ.storage) (hr : setPausedC.run σ = .ok o) : Reach a b o.st.storage

/-- The winning side has total `T` and shares `S` left; of the pot `P` at most the rest of its part is paid. -/
abbrev Settled (paid P T S : Int) : Prop := 0 < T ∧ paid * T ≤ P * (T - S)
structure Inv (staked paid : Int) (s : Storage M) : Prop where
  (pot : tY s + tN s = staked) (paidOut : out s = paid) (yes_le : yes.sum s ≤ tY s) (no_le : no.sum s ≤ tN s)
  (phase : (oc s = 0 ∧ yes.sum s = tY s ∧ no.sum s = tN s ∧ paid = 0) ∨
    (oc s = 1 ∧ Settled paid staked (tY s) (yes.sum s)) ∨ (oc s = 2 ∧ Settled paid staked (tN s) (no.sum s)) ∨
    (oc s = 3 ∧ paid + yes.sum s + no.sum s = staked))
section Steps
variable {a b r v P T S y : Int} {s t : Storage M} {k : Word}
theorem Settled.pay (h : Settled b P T S) (hr : r = P * y / T) : Settled (b + r) P T (S - y + 0) := by
  have h1 : r * T ≤ P * y := hr ▸ Int.ediv_mul_le _ (Int.ne_of_gt h.1); have h2 := h.2
  refine ⟨h.1, ?_⟩; rw [show T - (S - y + 0) = (T - S) + y by omega, Int.mul_add, Int.add_mul]; omega
theorem Others.sums (h : Others s t k) : yes.sum t = yes.sum s - Y s k + Y t k ∧ no.sum t = no.sum s - N s k + N t k :=
  ⟨SumInvariants.FeeOnTransfer.sum_replace (f := Y s) k h.atY, SumInvariants.FeeOnTransfer.sum_replace (f := N s) k h.atN⟩
theorem Same.sums (h : Same s t) : yes.sum t = yes.sum s ∧ no.sum t = no.sum s :=
  ⟨congrArg (fun f => bsum (extend f) (2^256)) (funext h.atY), congrArg (fun f => bsum (extend f) (2^256)) (funext h.atN)⟩
theorem nonneg (s : Storage M) (k : Word) : 0 ≤ tY s ∧ 0 ≤ tN s ∧ 0 ≤ Y s k ∧ 0 ≤ N s k := ⟨(bounds _ _).1, (bounds _ _).1, (bounds _ _).1, (bounds _ _).1⟩
/-- Forget what the sums are: the kernel must not unfold `2^256` summands. -/
local macro "opaque_sums" : tactic => `(tactic| (
  generalize yes.sum s = sy at *; generalize no.sum s = sn at *; generalize yes.sum t = ty at *; generalize no.sum t = tn at *))
theorem Inv.deploy (h : oc t = oc (Storage.init M) ∧ Same (Storage.init M) t) : Inv 0 0 t := by
  obtain ⟨e, h⟩ := h; obtain ⟨hy, hn⟩ := h.sums; obtain ⟨h1, h2, h3, -, -⟩ := h
  rw [MapSlot.initial] at hy hn; change _ = 0 at e h1 h2 h3; constructor <;> omega
theorem Inv.same (i : Inv a b s) (h : oc t = oc s ∧ Same s t) : Inv a b t := by
  obtain ⟨e, h⟩ := h; obtain ⟨hy, hn⟩ := h.sums; obtain ⟨h1, h2, h3, -, -⟩ := h; obtain ⟨p, q, r, u, w⟩ := i
  rw [← h2, ← h3, ← hy, ← hn, ← e] at w; exact ⟨by omega, by omega, by omega, by omega, w⟩
theorem Inv.buy (i : Inv a b s) (h : Bought s t k v) : Inv (a + v) b t := by
  obtain ⟨h0, h1, h2, ho, h⟩ := h; obtain ⟨hy, hn⟩ := ho.sums; obtain ⟨p, q, r, u, w⟩ := i; constructor <;> omega
theorem Inv.voidExpired (i : Inv a b s) (h : oc s = 0 ∧ oc t = 3 ∧ Same s t) : Inv a b t := by
  obtain ⟨h0, h1, h⟩ := h; obtain ⟨hy, hn⟩ := h.sums; obtain ⟨h2, h3, h4, -, -⟩ := h; obtain ⟨p, q, r, u, w⟩ := i
  constructor <;> omega
theorem Inv.resolve (i : Inv a b s) (h : Decided s t) : Inv a b t := by
  obtain ⟨h0, h1, h⟩ := h; obtain ⟨hy, hn⟩ := h.sums; obtain ⟨h2, h3, h4, -, -⟩ := h; obtain ⟨p, q, r, u, w⟩ := i
  obtain ⟨b1, b2, -⟩ := nonneg t (PrimTy.dflt .uint); obtain rfl : b = 0 := by omega
  refine ⟨by omega, by omega, by omega, by omega, .inr ?_⟩; rcases h1 with h1 | h1 | h1
  · exact .inr (.inr ⟨h1, by omega⟩)
  · exact .inl ⟨h1.1, by omega, by rw [show tY t - yes.sum t = 0 by omega]; simp⟩
  · exact .inr (.inl ⟨h1.1, by omega, by rw [show tN t - no.sum t = 0 by omega]; simp⟩)
theorem Inv.redeem (i : Inv a b s) (h : Redeemed s t k r) : Inv a (b + r) t := by
  obtain ⟨-, h1, h2, h3, h4, ho, h⟩ := h; obtain ⟨hy, hn⟩ := ho.sums; obtain ⟨p, q, r, u, w⟩ := i
  obtain ⟨-, -, b1, b2⟩ := nonneg s k; clear ho; (constructor <;> opaque_sums); iterate 4 omega
  rw [h1, h3, h4]; rcases h with ⟨c, e, e', e''⟩ | ⟨c, e, e', e''⟩
  · refine .inr (.inl ⟨c, ?_⟩); rw [hy, e']; exact Settled.pay (by omega) (p ▸ e)
  · refine .inr (.inr (.inl ⟨c, ?_⟩)); rw [hn, e']; exact Settled.pay (by omega) (p ▸ e)
theorem Inv.refund (i : Inv a b s) (h : Refunded s t k r) : Inv a (b + r) t := by
  obtain ⟨h0, h1, h2, h3, h4, ho, h5, h6, h7⟩ := h; obtain ⟨hy, hn⟩ := ho.sums; obtain ⟨p, q, r, u, w⟩ := i
  obtain ⟨-, -, b1, b2⟩ := nonneg s k; clear ho; constructor <;> opaque_sums <;> omega
/-- The precondition of `buy`, for every caller. -/
theorem Inv.fits (i : Inv a b s) (k : Word) : Y s k ≤ tY s ∧ N s k ≤ tN s :=
  ⟨Int.le_trans (MapSlot.le_sum yes _ _) i.yes_le, Int.le_trans (MapSlot.le_sum no _ _) i.no_le⟩
theorem Reach.inv (h : Reach a b s) : Inv a b s := by
  induction h with
  | deploy h0 hr => exact .deploy (h0 ▸ constructor_run hr)
  | buy _ hr ih => exact ih.buy (buy_run hr (ih.fits _).1 (ih.fits _).2)
  | resolve _ hr ih => exact ih.resolve (resolve_run hr)
  | voidExpired _ hr ih => exact ih.voidExpired (voidExpired_run hr)
  | redeem _ hr ih => exact ih.redeem (redeem_run hr)
  | refund _ hr ih => exact ih.refund (refund_run hr)
  | setOracle _ hr ih => exact ih.same (setOracle_run hr)
  | setPaused _ hr ih => exact ih.same (setPaused_run hr)
/-- Rounding each part down keeps the parts within the whole. -/
theorem quot_sum (hT : 0 < T) (f : Word → Int) (n : Nat) :
    bsum (extend fun k => P * f k / T) n * T ≤ P * bsum (extend f) n := by
  induction n with
  | zero => simp [bsum_empty]
  | succ n ih => rw [bsum_step, bsum_step, Int.add_mul, Int.mul_add]; refine Int.add_le_add ih ?_; unfold extend; split <;> first | exact Int.ediv_mul_le _ (Int.ne_of_gt hT) | simp
theorem Settled.solvent {C : Int} (h : Settled b P T S) (hC : C * T ≤ P * S) : b + C ≤ P := by
  refine Int.le_of_mul_le_mul_right (a := T) ?_ h.1; have h2 := h.2; rw [Int.mul_sub] at h2; rw [Int.add_mul]; omega
/-- **Payouts stay within the pot.** In every reachable state, what `redeem` and `refund` have returned
and what all holders can still collect is together at most what `buy` took in, `totalYes + totalNo`. -/
theorem solvent (h : Reach a b s) : b + claims s ≤ a ∧ a = tY s + tN s := by
  refine ⟨?_, h.inv.pot.symm⟩; obtain ⟨p, q, r, u, w⟩ := h.inv; unfold claims; rcases w with ⟨c, w⟩ | ⟨c, w⟩ | ⟨c, w⟩ | ⟨c, w⟩
  · have e : extend (claim s) = fun _ => 0 := by funext i; unfold extend; split <;> simp [claim, c]
    obtain ⟨b1, b2, -⟩ := nonneg s (PrimTy.dflt .uint); rw [e, bsum_zero]; omega
  · rw [show claim s = fun k => a * Y s k / tY s by funext k; simp [claim, c, ← p]]; exact w.solvent (quot_sum w.1 _ _)
  · rw [show claim s = fun k => a * N s k / tN s by funext k; simp [claim, c, ← p]]; exact w.solvent (quot_sum w.1 _ _)
  · have e (n) : bsum (extend (claim s)) n = bsum (extend (Y s)) n + bsum (extend (N s)) n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [bsum_step, bsum_step, bsum_step, ih]; unfold extend; split <;> simp [claim, c] <;> omega
    rw [e]; exact Int.le_of_eq (by rw [← w, Int.add_assoc]; rfl)
/-- `redeem` pays exactly the caller's claim, and the caller held winning shares. -/
theorem redeem_pays_claim {σ : State M []} {o} (hr : redeemC.run σ = .ok o) :
    let s := σ.storage; let k := σ.tx.msgSender
    o.st.env.1.val = claim s k ∧ (oc s = 1 → Y s k ≠ 0) ∧ (oc s = 2 → N s k ≠ 0) := by
  obtain ⟨h0, -, -, -, -, -, ⟨c, e, -⟩ | ⟨c, e, -⟩⟩ := redeem_run hr <;> refine ⟨by simp only [claim, c]; exact e, ?_⟩ <;>
    exact ⟨fun c' z => by first | omega | exact h0 (by rw [e, z]; simp), fun c' z => by first | omega | exact h0 (by rw [e, z]; simp)⟩
end Steps
/-! A history that ends with a payout, so `solvent` is not vacuous: account 5 buys, wins and redeems. -/
abbrev at' {Γ : Ctx} (s : Storage M) (e : TEnv M [] Γ) (time : Word) (value : Word := ⟨0, rfl⟩) : State M Γ :=
  { storage := s, H := [], heap := Heap.empty, env := e, selfBalance := ⟨1000, rfl⟩,
    tx := { msgSender := ⟨5, rfl⟩, selfAddress := ⟨9, rfl⟩, timestamp := time, msgValue := value } }
@[irreducible] def after {Γ Δ : Ctx} (P : Prog M Γ Δ) (σ : State M Γ) : Storage M := match P.run σ with | .ok o => o.st.storage | _ => σ.storage
theorem commits {Γ Δ : Ctx} {P : Prog M Γ Δ} {σ : State M Γ} (f : State M Δ → Int) {n : Int}
    (h : (match P.run σ with | .ok o => decide (f o.st = n) | _ => false) = true) :
    ∃ o, P.run σ = .ok o ∧ o.st.storage = after P σ ∧ f o.st = n := by
  unfold after; split at h; · exact ⟨_, ‹_›, by simp only [*], of_decide_eq_true h⟩
  cases h
abbrev σ₁ : State M [.val .uint, .val .uint, .val .uint] := at' (.init M) (⟨20, rfl⟩, ⟨10, rfl⟩, ⟨5, rfl⟩, ()) ⟨1, rfl⟩
abbrev σ₂ : State M [.val .bool] := at' (after constructorC σ₁) (true, ()) ⟨2, rfl⟩ ⟨1000, rfl⟩
abbrev σ₃ : State M [.val .bool] := at' (after buyC σ₂) (true, ()) ⟨11, rfl⟩
abbrev σ₄ : State M [] := at' (after resolveC σ₃) () ⟨12, rfl⟩
theorem history : ∃ s, Reach 1000 1000 s := by
  obtain ⟨_, h, e, -⟩ := commits (P := constructorC) (σ := σ₁) (fun _ => 0) (n := 0) (by decide +kernel)
  have r := Reach.deploy rfl h; rw [e] at r
  obtain ⟨_, h, e, -⟩ := commits (P := buyC) (σ := σ₂) (fun _ => 0) (n := 0) (by decide +kernel)
  replace r := Reach.buy (σ := σ₂) r h; rw [e] at r
  obtain ⟨_, h, e, -⟩ := commits (P := resolveC) (σ := σ₃) (fun _ => 0) (n := 0) (by decide +kernel)
  replace r := Reach.resolve (σ := σ₃) r h; rw [e] at r
  obtain ⟨_, h, -, e⟩ := commits (P := redeemC) (σ := σ₄) (·.env.1.val) (n := 1000) (by decide +kernel)
  replace r := Reach.redeem (σ := σ₄) r h; rw [e] at r; exact ⟨_, r⟩
end Solidity.Examples.Stress.PredictionMarket
