import Solidity.Examples.Stress.RewardAccumulator.Contract
import Solidity.Calculus.Sum.Update

/-! # Pending rewards against emitted rewards

`pending_bound`: if a storage `s` meets `Inv n s`, the pending rewards of all
positions of all pools, with the rewards already paid, exceed the emitted
rewards by at most `n * (PREC - 1) / PREC`. `Inv` counts in units of `1 / PREC`,
so that no division is hidden in it.

`Inv n s` is a hypothesis here. It is meant to hold after `n` calls of
`deposit` or `withdraw`, but nothing in this module or its imports proves it of
the deployed storage or of any call, so the bound is not yet a fact about the
contract. This module is only the arithmetic from `Inv` to the bound. -/
namespace Solidity.Examples.Stress.RewardAccumulator
open MappingSum

/-! ## Sums over all words -/
/-- The sum of `f` over all words. -/
def wsum (f : Word → Int) : Int := bsum (extend f) (2 ^ 256)
theorem bsum_mono {f g : Nat → Int} (h : ∀ i, f i ≤ g i) : (n : Nat) → bsum f n ≤ bsum g n
  | 0 => Int.le_refl _
  | n + 1 => Int.add_le_add (bsum_mono h n) (h n)
theorem bsum_linear {f g h : Nat → Int} {c : Int} (e : ∀ i, h i = f i + c * g i) :
    (n : Nat) → bsum h n = bsum f n + c * bsum g n
  | 0 => by simp only [bsum_empty, Int.mul_zero, Int.add_zero]
  | n + 1 => by rw [bsum_step, bsum_step, bsum_step, bsum_linear e n, e n, Int.mul_add]; omega
theorem wsum_mono {f g : Word → Int} (h : ∀ i, f i ≤ g i) : wsum f ≤ wsum g :=
  bsum_mono (fun i => by unfold extend; split; exact h _; exact Int.le_refl _) _
theorem wsum_linear {f g h : Word → Int} {c : Int} (e : ∀ i, h i = f i + c * g i) :
    wsum h = wsum f + c * wsum g :=
  bsum_linear (fun i => by unfold extend; split; exact e _; simp only [Int.mul_zero, Int.add_zero]) _
theorem wsum_zero : wsum (fun _ => 0) = 0 := by
  refine Eq.trans (congrArg (bsum · _) ?_) (bsum_zero (2 ^ 256))
  funext i; unfold extend; split <;> rfl
theorem wsum_nonneg {f : Word → Int} (h : ∀ i, 0 ≤ f i) : 0 ≤ wsum f := by
  rw [← wsum_zero]; exact wsum_mono h
theorem wsum_replace {f g : Word → Int} {k : Word} (frame : ∀ i, i ≠ k → g i = f i) :
    wsum g = wsum f - f k + g k := by
  have hk := word_bounds k; unfold Semantics.uintBound at hk
  have e := bsum_replace (f := extend f) (g := extend g) (k := k.val.toNat) (fun i hi => by
    unfold extend; split
    · exact frame _ fun e => hi (by rw [← e]; exact (Int.toNat_natCast i).symm)
    · rfl) (2 ^ 256)
  rwa [if_pos (by omega), extend_word, extend_word] at e
theorem le_wsum {f : Word → Int} (h : ∀ i, 0 ≤ f i) (k : Word) : f k ≤ wsum f := by
  have e := wsum_replace (f := f) (g := fun i => if i = k then 0 else f i) (k := k)
    fun i hi => if_neg hi
  have := wsum_nonneg (f := fun i => if i = k then 0 else f i) fun i => by
    dsimp only; split; exact Int.le_refl _; exact h i
  rw [e] at this; simp only [if_true] at this; omega
attribute [irreducible] wsum
/-- `omega` on terms whose atoms are sums: the kernel must not unfold them. -/
scoped macro "sum_omega" : tactic => `(tactic|
  ((try generalize wsum _ = x₁ at *); (try generalize wsum _ = x₂ at *); (try generalize wsum _ = x₃ at *)
   (try generalize wsum _ = x₄ at *); omega))
/-! ## What the property reads -/

/-- The contract the proofs are about. -/
abbrev RA := RewardAccumulator
abbrev St := Storage RewardAccumulator
abbrev poolName : Name :=
  "Pool{stakeToken:address;allocPoint:uint;lastRewardTime:uint;accRewardPerShare:uint;totalStaked:uint}"
abbrev positionName : Name := "Position{amount:uint;rewardDebt:uint}"
def poolsRef : SRef RewardAccumulator (.ref (.array (.ref (.struct poolName)))) := .ofRoot "pools" rfl
def poolCell (p : Word) (f : Name) (h : Semantics.lookupBy f (Semantics.structDef poolName) = some (Ty.prim .uint)) :
    SRef RewardAccumulator (.prim .uint) := ⟨"pools", rfl, .at p (.field h .nil)⟩
def positionCell (p a : Word) (f : Name) (h : Semantics.lookupBy f (Semantics.structDef positionName) = some (Ty.prim .uint)) :
    SRef RewardAccumulator (.prim .uint) := ⟨"positions", rfl, .key p (.key a (.field h .nil))⟩
def acc (s : St) (p : Word) : Int := readWord s (poolCell p "accRewardPerShare" rfl)
def staked (s : St) (p : Word) : Int := readWord s (poolCell p "totalStaked" rfl)
def amount (s : St) (p a : Word) : Int := readWord s (positionCell p a "amount" rfl)
def debt (s : St) (p a : Word) : Int := readWord s (positionCell p a "rewardDebt" rfl)
def emitted (s : St) : Int := readWord s (.ofRoot "totalEmitted" rfl)
def paid (s : St) : Int := readWord s (.ofRoot "totalPaid" rfl)
/-- The number of pools. -/
def count (s : St) : Int := ((s.len poolsRef).map (·.val)).getD 0
theorem staked_nonneg (s : St) (p) : 0 ≤ staked s p := (bounds _ _).1
theorem amount_nonneg (s : St) (p a) : 0 ≤ amount s p a := (bounds _ _).1
attribute [irreducible] acc staked amount debt emitted paid count
@[irreducible] def PREC : Int := 1000000000000
theorem PREC_pos : 0 < PREC := by unfold PREC; decide
/-- `PREC` times the reward owed to a position, before the division rounds it. -/
def owed (s : St) (p a : Word) : Int := amount s p a * acc s p - PREC * debt s p a
/-- The formula of `pendingReward` at the stored accumulator; not proved equal to what the function returns. -/
def pending (s : St) (p a : Word) : Int := amount s p a * acc s p / PREC - debt s p a
/-- The candidate invariant, `n` standing for the number of `deposit` and `withdraw` calls so far.
No storage is shown to meet it here. -/
structure Inv (n : Int) (s : St) : Prop where
  /-- No pool holds less than its positions. -/
  amounts : ∀ p, wsum (amount s p) ≤ staked s p
  /-- Nothing is staked past the last pool. -/
  fresh : ∀ p : Word, count s ≤ p.val → staked s p = 0
  /-- A position's reward debt is at most what it earned. -/
  solvent : ∀ p a, 0 ≤ owed s p a
  /-- What is owed and paid, against what was emitted. -/
  total : wsum (fun p => wsum (owed s p)) + PREC * paid s ≤ PREC * emitted s + (PREC - 1) * n
/-- Under the hypothesis `Inv`, no pending reward is negative. -/
theorem pending_nonneg {n s} (h : Inv n s) (p a : Word) : 0 ≤ pending s p a := by
  have := h.solvent p a; unfold owed at this; unfold pending
  have : debt s p a ≤ amount s p a * acc s p / PREC :=
    (Int.le_ediv_iff_mul_le PREC_pos).mpr (by rw [Int.mul_comm]; omega)
  omega
/-- Under the hypothesis `Inv`, pending and paid rewards against emitted ones. -/
theorem pending_bound {n s} (h : Inv n s) :
    PREC * (wsum (fun p => wsum (pending s p)) + paid s) ≤ PREC * emitted s + (PREC - 1) * n := by
  have e : ∀ f : Word → Int, wsum (fun i => PREC * f i) = PREC * wsum f := fun f => by
    have := wsum_linear (f := fun _ => 0) (g := f) (h := fun i => PREC * f i) (c := PREC)
      fun i => (Int.zero_add _).symm
    rw [this, wsum_zero, Int.zero_add]
  have : PREC * wsum (fun p => wsum (pending s p)) ≤ wsum (fun p => wsum (owed s p)) := by
    rw [← e]; refine wsum_mono fun p => ?_
    rw [← e]; refine wsum_mono fun a => ?_
    have := Int.mul_ediv_self_le (x := amount s p a * acc s p) (k := PREC) (Int.ne_of_gt PREC_pos)
    unfold pending owed; rw [Int.mul_sub]; omega
  have := h.total; rw [Int.mul_add]; omega
end Solidity.Examples.Stress.RewardAccumulator
