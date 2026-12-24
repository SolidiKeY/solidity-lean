import Solidity.Examples.Stress.PredictionMarket.Runs
import Solidity.Examples.SumInvariants.FeeOnTransfer

/-! # The market can pay every winner

`Reach staked paid s`: a history of committed calls from deployment leads to the storage `s`,
`staked` wei came in through `buy`, and `redeem` and `refund` returned `paid` wei in all.
`solvent` bounds what was paid and what all holders can still collect by what was staked.

`paid` adds up the returned amounts. That each is also the ether sent is not proved here
(`Blockers`). As everywhere in the model, the receiver of ether does not call back; the
contract also has a reentrancy guard. The two views change nothing and are left out. -/

namespace Solidity.Examples.Stress.PredictionMarket
open MappingSum

/-- Sum of the entries, and what one changed entry does to it. -/
theorem sum_point {m : MapSlot M} {s t : Storage M} (k : Word)
    (h : ∀ j, j ≠ k → readWord t (m.cell j) = readWord s (m.cell j)) :
    m.sum t = m.sum s - readWord s (m.cell k) + readWord t (m.cell k) :=
  SumInvariants.FeeOnTransfer.sum_replace (f := fun j => readWord s (m.cell j)) k h
theorem sum_same {m : MapSlot M} {s t : Storage M} (h : ∀ k, readWord t (m.cell k) = readWord s (m.cell k)) :
    m.sum t = m.sum s := congrArg (fun f => bsum (extend f) (2^256)) (funext h)

theorem Others.sums {s t : Storage M} {k : Word} (h : Others s t k) :
    yes.sum t = yes.sum s - Y s k + Y t k ∧ no.sum t = no.sum s - N s k + N t k :=
  ⟨sum_point (m := yes) k h.atY, sum_point (m := no) k h.atN⟩
theorem Same.sums {s t : Storage M} (h : Same s t) : yes.sum t = yes.sum s ∧ no.sum t = no.sum s :=
  ⟨sum_same (m := yes) h.atY, sum_same (m := no) h.atN⟩
theorem nonneg (s : Storage M) (k : Word) : 0 ≤ tY s ∧ 0 ≤ tN s ∧ 0 ≤ Y s k ∧ 0 ≤ N s k :=
  ⟨(bounds _ _).1, (bounds _ _).1, (bounds _ _).1, (bounds _ _).1⟩

/-- What the holder of `k` can still collect from a settled market. -/
def claim (s : Storage M) (k : Word) : Int :=
  if oc s = 1 then (tY s + tN s) * Y s k / tY s
  else if oc s = 2 then (tY s + tN s) * N s k / tN s
  else if oc s = 3 then Y s k + N s k else 0
/-- The payouts of all holders together. -/
def claims (s : Storage M) : Int := bsum (extend (claim s)) (2^256)

/-- The storages of a deployed market, with the ether staked so far and the ether paid out so far.
Each step is one committed call by any sender at any time; a reverted call changes nothing. -/
inductive Reach : Int → Int → Storage M → Prop
  | deploy {σ : State M [.val .uint, .val .uint, .val .uint]} {o} (h0 : σ.storage = Storage.init M) (hr : constructorC.run σ = .ok o) :
      Reach 0 0 o.st.storage
  | buy {a b σ o} (h : Reach a b σ.storage) (hr : buyC.run σ = .ok o) : Reach (a + σ.tx.msgValue.val) b o.st.storage
  | resolve {a b σ o} (h : Reach a b σ.storage) (hr : resolveC.run σ = .ok o) : Reach a b o.st.storage
  | voidExpired {a b σ o} (h : Reach a b σ.storage) (hr : voidExpiredC.run σ = .ok o) : Reach a b o.st.storage
  | redeem {a b σ o} (h : Reach a b σ.storage) (hr : redeemC.run σ = .ok o) : Reach a (b + o.st.env.1.val) o.st.storage
  | refund {a b σ o} (h : Reach a b σ.storage) (hr : refundC.run σ = .ok o) : Reach a (b + o.st.env.1.val) o.st.storage
  | setOracle {a b σ o} (h : Reach a b σ.storage) (hr : setOracleC.run σ = .ok o) : Reach a b o.st.storage
  | setPaused {a b σ o} (h : Reach a b σ.storage) (hr : setPausedC.run σ = .ok o) : Reach a b o.st.storage

/-- What a side with total `T`, shares `S` left and pot `P` has been paid at most. -/
abbrev Settled (paid P T S : Int) : Prop := 0 < T ∧ paid * T ≤ P * (T - S)
structure Inv (staked paid : Int) (s : Storage M) : Prop where
  pot : tY s + tN s = staked
  paidOut : out s = paid
  yes_le : yes.sum s ≤ tY s
  no_le : no.sum s ≤ tN s
  phase : (oc s = 0 ∧ yes.sum s = tY s ∧ no.sum s = tN s ∧ paid = 0) ∨
    (oc s = 1 ∧ Settled paid staked (tY s) (yes.sum s)) ∨ (oc s = 2 ∧ Settled paid staked (tN s) (no.sum s)) ∨
    (oc s = 3 ∧ paid + yes.sum s + no.sum s = staked)

theorem Settled.pay {b P T S y r : Int} (h : Settled b P T S) (hr : r = P * y / T) : Settled (b + r) P T (S - y + 0) := by
  refine ⟨h.1, ?_⟩
  have h1 : r * T ≤ P * y := hr ▸ Int.ediv_mul_le _ (Int.ne_of_gt h.1)
  have h2 := h.2
  rw [show T - (S - y + 0) = (T - S) + y by omega, Int.mul_add, Int.add_mul]; omega

/-- Forget what the sums are: the kernel must not unfold `2^256` summands. -/
local macro "opaque_sums " s:term ", " t:term : tactic => `(tactic| (
  generalize yes.sum $s = sy at *; generalize no.sum $s = sn at *
  generalize yes.sum $t = ty at *; generalize no.sum $t = tn at *))
section Steps
variable {a b r v : Int} {s t : Storage M} {k : Word}
theorem Inv.deploy (h : oc t = oc (Storage.init M) ∧ Same (Storage.init M) t) : Inv 0 0 t := by
  obtain ⟨e, h⟩ := h; obtain ⟨hy, hn⟩ := h.sums; obtain ⟨h1, h2, h3, -, -⟩ := h
  rw [MapSlot.initial] at hy hn
  rw [show oc (Storage.init M) = 0 from rfl] at e; rw [show out (Storage.init M) = 0 from rfl] at h1
  rw [show tY (Storage.init M) = 0 from rfl] at h2; rw [show tN (Storage.init M) = 0 from rfl] at h3
  constructor <;> omega
theorem Inv.same (i : Inv a b s) (h : oc t = oc s ∧ Same s t) : Inv a b t := by
  obtain ⟨e, h⟩ := h; obtain ⟨hy, hn⟩ := h.sums; obtain ⟨h1, h2, h3, -, -⟩ := h; obtain ⟨p, q, r, u, w⟩ := i
  rw [← h2, ← h3, ← hy, ← hn, ← e] at w
  exact ⟨by omega, by omega, by omega, by omega, w⟩
theorem Inv.buy (i : Inv a b s) (h : Bought s t k v) : Inv (a + v) b t := by
  obtain ⟨h0, h1, h2, ho, h⟩ := h; obtain ⟨hy, hn⟩ := ho.sums; obtain ⟨p, q, r, u, w⟩ := i
  constructor <;> omega
theorem Inv.resolve (i : Inv a b s) (h : Decided s t) : Inv a b t := by
  obtain ⟨h0, h1, h⟩ := h; obtain ⟨hy, hn⟩ := h.sums; obtain ⟨h2, h3, h4, -, -⟩ := h; obtain ⟨p, q, r, u, w⟩ := i
  obtain ⟨b1, b2, -⟩ := nonneg t (PrimTy.dflt .uint)
  have hb : b = 0 := by omega
  refine ⟨by omega, by omega, by omega, by omega, .inr ?_⟩
  rcases h1 with h1 | h1 | h1
  · exact .inr (.inr ⟨h1, by omega⟩)
  · refine .inl ⟨h1.1, by omega, ?_⟩; rw [show tY t - yes.sum t = 0 by omega, hb]; simp
  · refine .inr (.inl ⟨h1.1, by omega, ?_⟩); rw [show tN t - no.sum t = 0 by omega, hb]; simp
theorem Inv.voidExpired (i : Inv a b s) (h : oc s = 0 ∧ oc t = 3 ∧ Same s t) : Inv a b t := by
  obtain ⟨h0, h1, h⟩ := h; obtain ⟨hy, hn⟩ := h.sums; obtain ⟨h2, h3, h4, -, -⟩ := h; obtain ⟨p, q, r, u, w⟩ := i
  constructor <;> omega
theorem Inv.redeem (i : Inv a b s) (h : Redeemed s t k r) : Inv a (b + r) t := by
  obtain ⟨h1, h2, h3, h4, ho, h⟩ := h; obtain ⟨hy, hn⟩ := ho.sums; obtain ⟨p, q, r, u, w⟩ := i
  obtain ⟨-, -, b1, b2⟩ := nonneg s k
  clear ho; constructor <;> opaque_sums s, t
  iterate 4 omega
  rw [h1, h3, h4]; refine .inr ?_
  rcases h with ⟨c, e, e', e''⟩ | ⟨c, e, e', e''⟩
  · refine .inl ⟨c, ?_⟩; rw [hy, e']; exact Settled.pay (by omega) (p ▸ e)
  · refine .inr (.inl ⟨c, ?_⟩); rw [hn, e']; exact Settled.pay (by omega) (p ▸ e)
theorem Inv.refund (i : Inv a b s) (h : Refunded s t k r) : Inv a (b + r) t := by
  obtain ⟨h0, h1, h2, h3, h4, ho, h5, h6, h7⟩ := h; obtain ⟨hy, hn⟩ := ho.sums; obtain ⟨p, q, r, u, w⟩ := i
  obtain ⟨-, -, b1, b2⟩ := nonneg s k
  clear ho; constructor <;> opaque_sums s, t
  all_goals omega
/-- The precondition of `buy`, for every caller. -/
theorem Inv.fits (i : Inv a b s) (k : Word) : Y s k ≤ tY s ∧ N s k ≤ tN s :=
  ⟨Int.le_trans (MapSlot.le_sum yes _ _) i.yes_le, Int.le_trans (MapSlot.le_sum no _ _) i.no_le⟩
end Steps

theorem Reach.inv {a b : Int} {s : Storage M} (h : Reach a b s) : Inv a b s := by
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
theorem quot_sum {T P : Int} (hT : 0 < T) (f : Word → Int) (n : Nat) :
    bsum (extend fun k => P * f k / T) n * T ≤ P * bsum (extend f) n := by
  induction n with
  | zero => simp [bsum_empty]
  | succ n ih =>
    rw [bsum_step, bsum_step, Int.add_mul, Int.mul_add]
    refine Int.add_le_add ih ?_
    unfold extend; split
    · exact Int.ediv_mul_le _ (Int.ne_of_gt hT)
    · simp
theorem bsum_add (f g : Word → Int) (n : Nat) :
    bsum (extend fun k => f k + g k) n = bsum (extend f) n + bsum (extend g) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bsum_step, bsum_step, bsum_step, ih]; unfold extend; split <;> (try dsimp only) <;> omega
theorem Settled.solvent {b P T S C : Int} (h : Settled b P T S) (hC : C * T ≤ P * S) : b + C ≤ P := by
  refine Int.le_of_mul_le_mul_right (a := T) ?_ h.1
  have h2 := h.2; rw [Int.mul_sub] at h2; rw [Int.add_mul]; omega

/-- **The market is solvent.** In every reachable state, what has been paid out and what all
holders can still collect is together at most what was staked. -/
theorem solvent {staked paid : Int} {s : Storage M} (h : Reach staked paid s) : paid + claims s ≤ staked := by
  obtain ⟨p, q, r, u, w⟩ := h.inv
  unfold claims
  rcases w with ⟨c, w⟩ | ⟨c, w⟩ | ⟨c, w⟩ | ⟨c, w⟩
  · have e : claim s = fun _ => 0 := by funext k; simp [claim, c]
    have z : extend (fun _ : Word => (0 : Int)) = fun _ => 0 := by funext i; unfold extend; split <;> rfl
    obtain ⟨b1, b2, -⟩ := nonneg s (PrimTy.dflt .uint)
    rw [e, z, bsum_zero]; omega
  · have e : claim s = fun k => staked * Y s k / tY s := by funext k; simp only [claim, c, ← p, if_true]
    rw [e]; exact w.solvent (quot_sum w.1 _ _)
  · have e : claim s = fun k => staked * N s k / tN s := by funext k; simp [claim, c, ← p]
    rw [e]; exact w.solvent (quot_sum w.1 _ _)
  · have e : claim s = fun k => Y s k + N s k := by funext k; simp [claim, c]
    rw [e, bsum_add]; exact Int.le_of_eq (by rw [← w, Int.add_assoc]; rfl)
/-- `redeem` pays exactly the caller's claim. -/
theorem redeem_pays_claim {σ : State M []} {o} (hr : redeemC.run σ = .ok o) :
    o.st.env.1.val = claim σ.storage σ.tx.msgSender := by
  obtain ⟨-, -, -, -, -, ⟨c, e, -⟩ | ⟨c, e, -⟩⟩ := redeem_run hr <;> simp only [claim, c] <;> exact e
/-- **All winners together get at most the pot**, whoever has redeemed already. -/
theorem winners_within_pot {staked paid : Int} {s : Storage M} (h : Reach staked paid s) :
    paid + claims s ≤ tY s + tN s := h.inv.pot ▸ solvent h
/-- Whoever `redeem` pays held winning shares: the clause the closer leaves open (`Blockers`). -/
theorem redeem_had_shares {s t : Storage M} {k : Word} {r : Int} (h : Redeemed s t k r) (hr : r ≠ 0) :
    (oc s = 1 → Y s k ≠ 0) ∧ (oc s = 2 → N s k ≠ 0) := by
  obtain ⟨-, -, -, -, -, ⟨c, e, -⟩ | ⟨c, e, -⟩⟩ := h
  · exact ⟨fun _ z => hr (by rw [e, z]; simp), fun c' => by omega⟩
  · exact ⟨fun c' => by omega, fun _ z => hr (by rw [e, z]; simp)⟩
end Solidity.Examples.Stress.PredictionMarket
