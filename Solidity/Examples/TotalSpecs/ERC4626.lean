import Solidity.Examples.Benchmark.Defi.ERC4626
import Solidity.Examples.TotalSpecs.Support

/-!
# ERC4626: total conversions, and rounding never favours the depositor

About `Benchmark/Defi/ERC4626.lean`, unchanged. `_convertToShares` and
`_convertToAssets` get total specifications: they return the rounded-down
quotient, storage kept, exactly where both increments and the product fit in a
`uint`, and revert elsewhere. `deposit` and `redeem` call the token, so they get
none: the port's `roundTrip` and `deposit_price` are box statements, about the
runs that succeed. Their arithmetic is two floor laws over `Nat`.

`sol_symex; sol_close` closes none of the four: it runs past the heartbeats on the
total specifications and past the recursion depth on the port's formulas. So each
leaf is read by `sol_close_eval` and finished here: the total ones by deciding the
bounds of `requires`, the port's by the box contracts of `deposit` and `redeem` and
the floor laws.
-/

namespace Solidity.Examples.TotalSpecs.ERC4626

open Solidity.Examples.Benchmark.Defi.ERC4626
open scoped Scoped
local instance : InContract := ⟨ERC4626⟩

/-! ## The floor laws -/

/-- A quotient's floor, times the divisor, is at most the dividend. -/
theorem floor_mul_le (n d : Nat) : n / d * d ≤ n := Nat.div_mul_le_self n d

/-- A quotient's floor is at most `q` where the dividend is below `(q + 1) * d`. -/
theorem floor_le {n d q : Nat} (h : n < (q + 1) * d) : n / d ≤ q :=
  Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ h))

/-- The price does not fall: `s` shares for `a` assets, rounded down, against the
holdings `A` and the supply `S` before. -/
theorem price_of_floor {A S a s : Int} (hA : 0 ≤ A) (hS : 0 ≤ S) (ha : 0 ≤ a)
    (hs : s = (a * (S + 1)).tdiv (A + 1)) :
    (A + 1) * (S + s + 1) ≤ (A + a + 1) * (S + 1) := by
  obtain ⟨A, rfl⟩ := Int.eq_ofNat_of_zero_le hA
  obtain ⟨S, rfl⟩ := Int.eq_ofNat_of_zero_le hS
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  subst hs
  have h := floor_mul_le (a * (S + 1)) (A + 1)
  have : ((a : Int) * (S + 1)).tdiv (A + 1) = ((a * (S + 1) / (A + 1) : Nat) : Int) := rfl
  rw [this]
  generalize a * (S + 1) / (A + 1) = s at *
  norm_cast
  grind

/-- `s` shares for `a` assets, redeemed at once for `b`, both rounded down: `b <= a`. -/
theorem redeemed_le_of_floor {A S a s b : Int} (hA : 0 ≤ A) (hS : 0 ≤ S) (ha : 0 ≤ a)
    (hs : s = (a * (S + 1)).tdiv (A + 1)) (hb : b = (s * (A + a + 1)).tdiv (S + s + 1)) :
    b ≤ a := by
  obtain ⟨A, rfl⟩ := Int.eq_ofNat_of_zero_le hA
  obtain ⟨S, rfl⟩ := Int.eq_ofNat_of_zero_le hS
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  have h := floor_mul_le (a * (S + 1)) (A + 1)
  have : ((a : Int) * (S + 1)).tdiv (A + 1) = ((a * (S + 1) / (A + 1) : Nat) : Int) := rfl
  rw [this] at hs
  generalize a * (S + 1) / (A + 1) = s' at *
  subst hs hb
  have : ((s' : Int) * (A + a + 1)).tdiv (S + s' + 1) = ((s' * (A + a + 1) / (S + s' + 1) : Nat) : Int) := rfl
  rw [this]
  exact_mod_cast floor_le (by grind)

/-! ## Reading a leaf -/

/-- `2 ^ 256`, one past the largest `uint`. -/
local notation "M" => 115792089237316195423570985008687907853269984665640564039457584007913129639936

/-- The value of the `uint` root `r` in the storage `s`, as `sol_close_eval` leaves it. -/
local macro "root[" s:term ", " r:str "]" : term =>
  `(((Solidity.Storage.find $s (SRef.ofRoot $r rfl)).getD (SVal.prim PrimTy.uint.dflt)).view)

/-- What a quotient's checked reading says, as `sol_close_eval` leaves it: `q` is the
rounded-down quotient. -/
theorem quotient_of_reads {a N D q : Int} (ha : 0 ≤ a) (hN : 0 ≤ N) (hD : 0 ≤ D)
    (h1 : (0 ≤ N + 1 → ¬ N + 1 < M) → False)
    (h : let n := if 0 ≤ N + 1 ∧ N + 1 < M then N + 1 else 0
      let d := if 0 ≤ D + 1 ∧ D + 1 < M then D + 1 else 0
      0 ≤ N + 1 → N + 1 < M →
        (0 ≤ a * n → a * n < M →
          (0 ≤ D + 1 → D + 1 < M → (d = 0 → False) ∧
            (¬ d = 0 → (0 ≤ (a * n).tdiv d → (a * n).tdiv d < M → q = (a * n).tdiv d) ∧
              ((0 ≤ (a * n).tdiv d → ¬ (a * n).tdiv d < M) → False))) ∧
          ((0 ≤ D + 1 → ¬ D + 1 < M) → False)) ∧
        ((0 ≤ a * n → ¬ a * n < M) → False)) :
    q = (a * (N + 1)).tdiv (D + 1) := by
  have hN1 : N + 1 < M := Classical.byContradiction fun h => h1 fun _ => h
  have hN0 : 0 ≤ N + 1 := by omega
  have hD0 : 0 ≤ D + 1 := by omega
  have hp := Int.mul_nonneg ha hN0
  have := Int.tdiv_nonneg hp hD0
  simp only [hN1, hN0, hD0, hp, and_true, true_and, if_true, imp_false, Classical.not_not,
    forall_const] at h
  grind

/-- A checked sum's reading: the write is the sum. -/
theorem sum_of_reads {x y : Int} (h : 0 ≤ x → x < M → y = x) (h' : (0 ≤ x → ¬ x < M) → False) :
    y = x := by grind

/-- A conversion's leaf, `n` the root of the multiplier, `d` of the divisor: each of the
three bounds of `requires` is decided, and the checked reads follow. -/
local macro "conversion_leaf " n:str ppSpace d:str : tactic => `(tactic| (
  sol_close_unwrap_th; intro σ; sol_close_eval
  intro a ha _
  have hN : 0 ≤ root[σ.storage, $n].val + 1 :=
    Int.le_add_one (Solidity.PrimTy.uint_nonneg root[σ.storage, $n])
  have hD : 0 ≤ root[σ.storage, $d].val + 1 :=
    Int.le_add_one (Solidity.PrimTy.uint_nonneg root[σ.storage, $d])
  have hD' : ¬ root[σ.storage, $d].val + 1 = 0 :=
    Int.ne_of_gt (Int.lt_add_one_of_le (Solidity.PrimTy.uint_nonneg root[σ.storage, $d]))
  have hp := Int.mul_nonneg ha hN
  by_cases hN1 : root[σ.storage, $n].val + 1 < M
  case neg => simp only [hN, hN1, forall_const, not_false_eq_true, imp_false, not_true,
    false_imp_iff, and_false, implies_true, CloseS.landedAll_def]
  by_cases hD1 : root[σ.storage, $d].val + 1 < M
  case neg => simp only [hN, hN1, hD, hD1, forall_const, not_false_eq_true, imp_false, not_true,
    false_imp_iff, and_false, implies_true, CloseS.landedAll_def]
  by_cases hP : a * (root[σ.storage, $n].val + 1) < M
  case neg =>
    simp only [hN, hN1, hD, hD1, hp, hP, and_self, if_true, forall_const,
      not_false_eq_true, imp_false, not_true, false_imp_iff, and_false, implies_true,
      CloseS.landedAll_def]
    try (intros; contradiction)
  have hq := Int.tdiv_nonneg hp hD
  have hQ := Int.lt_of_le_of_lt (Int.tdiv_le_self (root[σ.storage, $d].val + 1) hp) hP
  have hN2 : root[σ.storage, $n].val + 1 ≤ 115792089237316195423570985008687907853269984665640564039457584007913129639935 := Int.le_of_lt_add_one hN1
  have hD2 : root[σ.storage, $d].val + 1 ≤ 115792089237316195423570985008687907853269984665640564039457584007913129639935 := Int.le_of_lt_add_one hD1
  have hP2 : a * (root[σ.storage, $n].val + 1) ≤ 115792089237316195423570985008687907853269984665640564039457584007913129639935 := Int.le_of_lt_add_one hP
  simp only [hN, hN1, hN2, hD, hD1, hD', hD2, hp, hP, hP2, hq, hQ, and_self, if_true,
    CloseS.landedAll_def, forall_const, not_true, imp_false, not_false_eq_true, and_true,
    implies_true, false_imp_iff]))

/-! ## The conversions, total -/

def sharesCall : Fml ERC4626 [] := dl!{ [ uint256 r = _convertToShares(a); ] true }

/-- `requires totalSupply + 1`, `totalAssets + 1` and `assets * (totalSupply + 1)` within
`uint`; `ensures \result == assets * (totalSupply + 1) / (totalAssets + 1)`; every
variable of the contract kept; a revert otherwise. -/
theorem _convertToShares_total :
    TotalSpec (call_part% 1 sharesCall) (call_part% 2 sharesCall)
      cdlIn![uint se1]{
        totalSupply + 1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧
          totalAssets + 1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧
          se1 * (totalSupply + 1) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 }
      cdlIn![uint se1, old, oldNet, uint se2]{
        se2 = se1 * (find(old, totalSupply) + 1) / (find(old, totalAssets) + 1) }
      cdlIn![uint se1, old, oldNet, uint se2]{
        find(storage, asset) = find(old, asset) ∧
          find(storage, totalAssets) = find(old, totalAssets) ∧
          find(storage, totalSupply) = find(old, totalSupply) ∧
          (∀ uint k; find(storage, balanceOf[k]) = find(old, balanceOf[k])) } := by
  refine TotalSpec.ofValid' (args := call_part% 0 sharesCall) ?_ ?_ <;>
    (sol_symex; conversion_leaf "totalSupply" "totalAssets")

def assetsCall : Fml ERC4626 [] := dl!{ [ uint256 r = _convertToAssets(s); ] true }

/-- `requires totalAssets + 1`, `totalSupply + 1` and `shares * (totalAssets + 1)` within
`uint`; `ensures \result == shares * (totalAssets + 1) / (totalSupply + 1)`; every
variable of the contract kept; a revert otherwise. -/
theorem _convertToAssets_total :
    TotalSpec (call_part% 1 assetsCall) (call_part% 2 assetsCall)
      cdlIn![uint se1]{
        totalAssets + 1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧
          totalSupply + 1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧
          se1 * (totalAssets + 1) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 }
      cdlIn![uint se1, old, oldNet, uint se2]{
        se2 = se1 * (find(old, totalAssets) + 1) / (find(old, totalSupply) + 1) }
      cdlIn![uint se1, old, oldNet, uint se2]{
        find(storage, asset) = find(old, asset) ∧
          find(storage, totalAssets) = find(old, totalAssets) ∧
          find(storage, totalSupply) = find(old, totalSupply) ∧
          (∀ uint k; find(storage, balanceOf[k]) = find(old, balanceOf[k])) } := by
  refine TotalSpec.ofValid' (args := call_part% 0 assetsCall) ?_ ?_ <;>
    (sol_symex; conversion_leaf "totalAssets" "totalSupply")

/-! ## The port's two open formulas -/

set_option hygiene false in
/-- The call of `deposit` at the head of the goal, by its box contract: the shares
minted, the holdings and the supply after. Leaves `post`. -/
local macro "deposit_contract" : tactic => `(tactic| (
  core_contract .nonpayable .tt cdlIn![uint se1, old, oldNet, uint se2]{
    se2 = se1 * (find(old, totalSupply) + 1) / (find(old, totalAssets) + 1) ∧
      find(storage, totalAssets) = find(old, totalAssets) + se1 ∧
      find(storage, totalSupply) = find(old, totalSupply) + se2 }
  case hc => apply Proves.fmlValid; sol_prove
  case pre => sol_symex; sol_close))

/-- `[ uint256 s = deposit(a); uint256 b = redeem(s); ] b <= a`: a deposit redeemed at
once returns no more than was put in. -/
theorem roundTrip_valid : ⊨ᶠ roundTrip := by
  unfold roundTrip
  sol_step
  deposit_contract
  iterate 4 sol_step
  core_contract .nonpayable .tt cdlIn![uint se1, old, oldNet, uint se2]{
    se2 = se1 * (find(old, totalAssets) + 1) / (find(old, totalSupply) + 1) }
  case hc => apply Proves.fmlValid; sol_prove
  case pre => sol_symex; sol_close
  case post =>
    sol_symex
    sol_close_unwrap_th; intro σ; sol_close_eval
    intro a ha _ _ _ _ _ _ _ st _ _ _ _ s hs _ e0 e1 e2 e3 e4 e5
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ b _ _ f0 f1 _ _
    have hS := Solidity.PrimTy.uint_nonneg root[σ.storage, "totalSupply"]
    have hA := Solidity.PrimTy.uint_nonneg root[σ.storage, "totalAssets"]
    have hS' := Solidity.PrimTy.uint_nonneg root[st, "totalSupply"]
    have hA' := Solidity.PrimTy.uint_nonneg root[st, "totalAssets"]
    have hb := quotient_of_reads hs hA' hS' f1 f0
    rw [sum_of_reads e2 e3, sum_of_reads e4 e5] at hb
    exact redeemed_le_of_floor hA hS ha (quotient_of_reads ha hS hA e1 e0) hb

/-- `[ uint256 s = deposit(a); ] (totalAssets + 1) * (ts + 1) >= (ta + 1) * (totalSupply + 1)`
from holdings `ta`, supply `ts` and deposit `a` up to `2 ^ 120`: a deposit does not
lower the share price. -/
theorem deposit_price_valid : ⊨ᶠ deposit_price := by
  unfold deposit_price
  sol_step
  deposit_contract
  sol_symex
  sol_close_unwrap_th; intro σ; sol_close_eval
  intro a ha _ S hS _ A hA _ eA eS bA bS ba _ _ _ _ _ _ st _ _ _ _ s hs _ e0 e1 e2 e3 e4 e5
  intros
  rw [← eA] at e0 e2 e3
  rw [← eS] at e0 e1 e4 e5
  have hle := price_of_floor hA hS ha (quotient_of_reads ha hS hA e1 e0)
  rw [sum_of_reads e2 e3, sum_of_reads e4 e5]
  have h1 : (A + a + 1) * (S + 1) < M := Int.lt_of_le_of_lt
    (Int.mul_le_mul (c := 2658455991569831745807614120560689153)
      (d := 1329227995784915872903807060280344577) (by omega) (by omega) (by omega) (by decide)) (by decide)
  have h2 : 0 ≤ (A + 1) * (S + s + 1) := Int.mul_nonneg (by omega) (by omega)
  have h3 := Int.lt_of_le_of_lt hle h1
  have h4 : S + s + 1 < M := Int.lt_of_le_of_lt (by
    have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ A + 1) (by omega : 0 ≤ S + s + 1)
    omega) h3
  have h5 := Int.le_trans h2 hle
  have g1 : 0 ≤ A + a + 1 := by omega
  have g2 : A + a + 1 < M := by omega
  have g3 : 0 ≤ S + 1 := by omega
  have g4 : S + 1 < M := by omega
  have g5 : 0 ≤ A + 1 := by omega
  have g6 : A + 1 < M := by omega
  have g7 : 0 ≤ S + s + 1 := by omega
  simp only [g1, g2, g3, g4, g5, g6, g7, h1, h2, h3, h4, h5, hle, and_self, if_true, forall_const,
    not_true, imp_false, not_false_eq_true]

/-! ## Control: the round trip can lose -/

/-- A vault holding `1` with no shares, entered by `5`; the token at address `1`
accepts both transfers. A typed state, not claimed reachable from deployment. -/
def lossyVault : State ERC4626 [] :=
  let s := Storage.init ERC4626
  let s := (s.save (.ofRoot "asset" rfl) (.prim ⟨1, rfl⟩)).getD s
  { storage := (s.save (.ofRoot "totalAssets" rfl) (.prim ⟨1, rfl⟩)).getD s
    H := [], heap := Heap.empty, env := ()
    tx := { msgSender := ⟨5, rfl⟩, selfAddress := ⟨9, rfl⟩,
            ext := [(⟨⟨1, rfl⟩, "transferFrom", [.uint ⟨5, rfl⟩, .uint ⟨9, rfl⟩, .uint ⟨3, rfl⟩]⟩,
                .ok [⟨1, by decide⟩]),
              (⟨⟨1, rfl⟩, "transfer", [.uint ⟨5, rfl⟩, .uint ⟨2, rfl⟩]⟩, .ok [⟨1, by decide⟩])] } }

/-- From `lossyVault`, a deposit of `3` mints `1` share, redeemed for `2`
(`b`, `s`, `a` in turn): strictly less than the deposit. -/
theorem lossyVault_run :
    ((Prog.run lossyVault
        (sol{ uint256 a = 3; uint256 s = deposit(a); uint256 b = redeem(s); } :
          Prog ERC4626 [] [.val .uint, .val .uint, .val .uint])).toOption.map fun o =>
      (o.st.env.1.val, o.st.env.2.1.val, o.st.env.2.2.1.val)) = some (2, 1, 3) := by
  decide +kernel

/-- A box fails on a run that returns where its postcondition fails. -/
theorem box_refuted {α : Type} {r : TRes α} {p : α → Prop} (q : α → Bool)
    (hr : r.toOption.any q = true) (hq : ∀ a, q a = true → ¬ p a) :
    ¬ Modality.box.afterRunTR p r := by
  cases r with
  | ok a => exact fun h => hq a hr h.1
  | error e => cases hr

/-- `roundTrip` with `==` for `<=` is false, at `lossyVault`. -/
theorem roundTrip_not_eq :
    ¬ (⊨ᶠ dl!{ [ uint256 s = deposit(a); uint256 b = redeem(s); ] b == a }) := by
  intro h
  have h := h lossyVault ⟨3, rfl⟩
  rw [holds_modal_iff] at h
  refine box_refuted (fun τ => τ.env.1.val == 2 && τ.env.2.2.1.val == 3) (by decide +kernel) ?_ h
  intro τ hq he
  simp only [Bool.and_eq_true, beq_iff_eq] at hq
  have he : τ.env.1 = τ.env.2.2.1 := Option.some.inj ((holds_eq ..).1 he)
  rw [he] at hq
  omega

/-- info: 'Solidity.Examples.TotalSpecs.ERC4626.floor_mul_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms floor_mul_le
/-- info: 'Solidity.Examples.TotalSpecs.ERC4626.floor_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms floor_le
/-- info: 'Solidity.Examples.TotalSpecs.ERC4626._convertToShares_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms _convertToShares_total
/-- info: 'Solidity.Examples.TotalSpecs.ERC4626._convertToAssets_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms _convertToAssets_total
/-- info: 'Solidity.Examples.TotalSpecs.ERC4626.roundTrip_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms roundTrip_valid
/-- info: 'Solidity.Examples.TotalSpecs.ERC4626.deposit_price_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_price_valid
/-- info: 'Solidity.Examples.TotalSpecs.ERC4626.lossyVault_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lossyVault_run
/-- info: 'Solidity.Examples.TotalSpecs.ERC4626.roundTrip_not_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms roundTrip_not_eq

end Solidity.Examples.TotalSpecs.ERC4626
