import Solidity.Examples.SumInvariants.FeeOnTransfer
import Solidity.Examples.TotalSpecs.Support
/-!
# Total specifications of the fee-on-transfer token

`transferFrom` and `transfer` of `TransferFeeToken`
(`Solidity/Examples/Benchmark/TokenExtensions/FeeOnTransfer.lean`) debit the source, credit the receiver
`wad - fee` and credit the sink `balanceOf[address(0)]` with the fee: three writes to one mapping whose keys
may coincide.
* `balance_after`: any balance after the three writes, for every aliasing; `balances_after` reads it off
  for distinct addresses and for each coincidence.
* `transferFrom_total`, `transfer_total`: where `requires` holds the call returns with `ensures` and the
  frame, elsewhere it reverts; `fromReq_returns`, `sendReq_returns`: `requires` holds exactly where it returns.
* `transferFrom_valid`, `transfer_valid`: the port's two obligations hold, as validity `⊨ᶠ`. No `⊢`
  derivation of them is given: `sol_prove` leaves the paths that carry the sum clause.
* `noFee_not_total`: without `fee <= wad` the specification of `transferFrom` is not total.

**Overflow.** Clause arithmetic is checked: a term out of range has no value. The credits are bounded as
`balance <= max - amount`, after `fee <= wad`; the sum of three balances in the port may overflow, and
`sum_checked` and `Paid.three` show that both sides do so together.

The exact runs (`Paid`, `transferFrom_runs`, `transfer_runs`) are those of the sum invariant,
`Solidity/Examples/SumInvariants/FeeOnTransfer.lean`.
-/
namespace Solidity.Examples.TotalSpecs.FeeOnTransfer
open Solidity.Examples.Benchmark.TokenExtensions.FeeOnTransfer Support
open Solidity.Examples.SumInvariants.FeeOnTransfer MappingSum Solidity.Examples.SumInvariants.Accounting
local instance : InContract := ⟨TransferFeeToken⟩
open scoped Scoped

/-! ## The specifications -/
/-- The call `transferFrom(src, dst, wad)`. -/
def fromCall : Fml TransferFeeToken [] := dl!{ [ bool ok = transferFrom(src, dst, wad); ] true }
/-- `requires` of `transferFrom`: the source balance covers `wad`; the caller is the source, or its
allowance is `type(uint).max` or covers `wad`; `fee <= wad`; both credits stay in range. The credit clauses
are read after the earlier writes: a receiver equal to the source was just debited `wad`, and so was a
sink equal to the source, so those credits cannot overflow (`paid_iff`); a sink equal to the receiver gets
`wad` in all. -/
abbrev fromReq : Fml TransferFeeToken [.val .uint, .val .uint, .val .uint] :=
  cdlIn![uint src, uint dst, uint wad]{ wad <= balanceOf[src] ∧
    (src = msg.sender ∨
      allowance[src][msg.sender] = 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∨
      wad <= allowance[src][msg.sender]) ∧
    fee <= wad ∧
    (¬ dst = src → balanceOf[dst] <=
      115792089237316195423570985008687907853269984665640564039457584007913129639935 - (wad - fee)) ∧
    (¬ src = 0 → dst = 0 → balanceOf[0] <=
      115792089237316195423570985008687907853269984665640564039457584007913129639935 - wad) ∧
    (¬ src = 0 → ¬ dst = 0 → balanceOf[0] <=
      115792089237316195423570985008687907853269984665640564039457584007913129639935 - fee) }
/-- `ensures` of `transferFrom`: the result, the balances of source, receiver and sink for each aliasing,
and a third party's finite allowance spent. -/
abbrev fromEns : Fml TransferFeeToken [.val .bool, .oldNet, .old, .val .uint, .val .uint, .val .uint] :=
  cdlIn![uint src, uint dst, uint wad, old, oldNet, bool result]{ result = true ∧
    (¬ src = dst → ¬ src = 0 → ¬ dst = 0 →
      find(storage, balanceOf[src]) = find(old, balanceOf[src]) - wad ∧
      find(storage, balanceOf[dst]) = find(old, balanceOf[dst]) + (wad - find(old, fee)) ∧
      find(storage, balanceOf[0]) = find(old, balanceOf[0]) + find(old, fee)) ∧
    (src = dst → ¬ src = 0 →
      find(storage, balanceOf[src]) = find(old, balanceOf[src]) - find(old, fee) ∧
      find(storage, balanceOf[0]) = find(old, balanceOf[0]) + find(old, fee)) ∧
    (src = 0 → ¬ dst = 0 →
      find(storage, balanceOf[0]) = find(old, balanceOf[0]) - (wad - find(old, fee)) ∧
      find(storage, balanceOf[dst]) = find(old, balanceOf[dst]) + (wad - find(old, fee))) ∧
    (¬ src = 0 → dst = 0 → find(storage, balanceOf[src]) = find(old, balanceOf[src]) - wad ∧
      find(storage, balanceOf[0]) = find(old, balanceOf[0]) + wad) ∧
    (src = 0 → dst = 0 → find(storage, balanceOf[0]) = find(old, balanceOf[0])) ∧
    (¬ src = msg.sender →
      ¬ find(old, allowance[src][msg.sender]) =
        115792089237316195423570985008687907853269984665640564039457584007913129639935 →
      find(storage, allowance[src][msg.sender]) = find(old, allowance[src][msg.sender]) - wad) }
/-- The frame of `transferFrom`: supply, fee, all other balances and all other allowances. The allowance is
kept too where the caller is the source or it is `type(uint).max`. -/
abbrev fromFrame : Fml TransferFeeToken [.val .bool, .oldNet, .old, .val .uint, .val .uint, .val .uint] :=
  cdlIn![uint src, uint dst, uint wad, old, oldNet, bool result]{
    find(storage, totalSupply) = find(old, totalSupply) ∧ find(storage, fee) = find(old, fee) ∧
    (∀ uint k; (¬ k = src → ¬ k = dst → ¬ k = 0 → find(storage, balanceOf[k]) = find(old, balanceOf[k]))) ∧
    (∀ uint k; ∀ uint j; (¬ (k = src ∧ j = msg.sender ∧ ¬ src = msg.sender ∧
      ¬ find(old, allowance[src][msg.sender]) =
        115792089237316195423570985008687907853269984665640564039457584007913129639935) →
      find(storage, allowance[k][j]) = find(old, allowance[k][j]))) }

/-! ## Three writes to one mapping -/
/-- Two state variables with different names. -/
local macro "roots!" : term => `(by exact of_decide_eq_true (rfl : decide ((_ : String) ≠ _) = true))
/-- The bound of a word, twice. -/
theorem bound : Semantics.uintBound = maxWord.val + 1 ∧
    maxWord.val = 115792089237316195423570985008687907853269984665640564039457584007913129639935 := ⟨rfl, rfl⟩
variable {s a t u w : Store} {src dst caller wad k : Word} {d : Int}
/-- One checked write `balanceOf[k] = balanceOf[k] + d`, read at any `j`. -/
theorem adds_at (h : Adds (balances rfl) s k d t) (j : Word) : bal t j = bal s j + if j = k then d else 0 := by
  by_cases e : j = k
  · subst e; obtain ⟨v, hv, hs⟩ := h; rw [if_pos rfl]; exact (read_save hs).trans hv
  · rw [if_neg e, Int.add_zero]; exact h.other e
/-- **Debit, credit, fee**: any balance after the three writes, wherever source, receiver and sink coincide. -/
theorem balance_after (h1 : Adds (balances rfl) s src (-wad.val) u)
    (h2 : Adds (balances rfl) u dst (wad.val - fee s) w) (h3 : Adds (balances rfl) w zero (fee s) t) (j : Word) :
    bal t j = bal s j + (if j = src then -wad.val else 0) + (if j = dst then wad.val - fee s else 0) +
      if j = zero then fee s else 0 := by rw [adds_at h3, adds_at h2, adds_at h1]
/-- The allowances after the branch `if (src != msg.sender && allowance[src][msg.sender] != max)`. -/
theorem spent_allow (h : Spent s src caller wad a) (i j : Word) : allow a i j =
    if i = src ∧ j = caller ∧ src ≠ caller ∧ allow s src caller ≠ maxWord.val then allow s src caller - wad.val
    else allow s i j := by
  unfold Spent at h; split at h
  · next hc =>
    obtain ⟨v, hv, hs⟩ := h
    by_cases e : i = src ∧ j = caller
    · obtain ⟨rfl, rfl⟩ := e; rw [if_pos ⟨rfl, rfl, hc⟩]; exact (read_save hs).trans hv
    · rw [if_neg fun h => e ⟨h.1, h.2.1⟩]
      refine read_frame ?_ hs; unfold SRef.labels
      change Theory.diverges [.root "allowance", .key ⟨.uint, src⟩, .key ⟨.uint, caller⟩]
        [.root "allowance", .key ⟨.uint, i⟩, .key ⟨.uint, j⟩] = true
      simp [Theory.diverges]; grind
  · next hc => rw [if_neg fun h => hc h.2.2, h]
/-- **When the three writes of `transferFrom` go through** (`from_paid` ties `Paid` to the run), from any
state: unlike `transferFrom_commits`, without conservation. -/
theorem paid_iff : Paid s caller src dst wad (fun _ => True) ↔
    wad.val ≤ bal s src ∧ (src = caller ∨ allow s src caller = maxWord.val ∨ wad.val ≤ allow s src caller) ∧
      fee s ≤ wad.val ∧ (dst ≠ src → bal s dst ≤ maxWord.val - (wad.val - fee s)) ∧
      (src ≠ zero → dst = zero → bal s zero ≤ maxWord.val - wad.val) ∧
      (src ≠ zero → dst ≠ zero → bal s zero ≤ maxWord.val - fee s) := by
  have b (k) : 0 ≤ bal s k ∧ bal s k < Semantics.uintBound := bounds ..
  have bs := b src; have bd := b dst; have bz := b zero; have bw := word_bounds wad
  have bf : 0 ≤ fee s ∧ _ := bounds s feeRef
  have bM := bound
  constructor
  · rintro ⟨h, a, ha, u, hu, w, ⟨n, hn, hw⟩, t, ht, _⟩
    have fu : fee u = fee s := (hu.frame roots!).trans (ha.frame roots!)
    have fw : fee w = fee s := (hw.frame roots!).trans fu
    have e (k) : bal a k = bal s k := ha.frame roots!
    have n0 := word_bounds n
    have b1 := (adds_iff.1 ⟨w, hw⟩).2; have b2 := (adds_iff.1 ⟨t, ht⟩).2
    rw [fu] at hn; rw [adds_at hu, e] at b1; rw [adds_at hw, adds_at hu, e, fw] at b2
    refine ⟨h, spent_exists.1 ⟨a, ha⟩, by omega, fun h => ?_, fun h h' => ?_, fun h h' => ?_⟩
    · rw [if_neg h] at b1; omega
    · subst h'; rw [if_neg (Ne.symm h), if_pos rfl] at b2; omega
    · rw [if_neg (Ne.symm h), if_neg (Ne.symm h')] at b2; omega
  · rintro ⟨h, hs, hf, h1, h2, h3⟩
    obtain ⟨a, ha⟩ := spent_exists.2 hs
    have e (k) : bal a k = bal s k := ha.frame roots!
    obtain ⟨u, hu⟩ := (adds_iff (s := a) (k := src) (d := -wad.val)).2 (by rw [e]; omega)
    have fu : fee u = fee s := (hu.frame roots!).trans (ha.frame roots!)
    let n : Word := ⟨wad.val - fee s, decide_eq_true (by omega)⟩
    obtain ⟨w, hw⟩ := (adds_iff (s := u) (k := dst) (d := n.val)).2 (by rw [adds_at hu, e]; grind)
    have fw : fee w = fee s := (hw.frame roots!).trans fu
    obtain ⟨t, ht⟩ := (adds_iff (s := w) (k := zero) (d := fee w)).2 (by
      rw [adds_at hw, adds_at hu, e, fw]; grind)
    exact ⟨h, a, ha, u, hu, w, ⟨n, by rw [fu], hw⟩, t, ht, trivial⟩
/-- What a committed transfer leaves in every balance, every allowance and the fee. -/
theorem paid_reads (h : Paid s caller src dst wad (t = ·)) : fee s ≤ wad.val ∧
    (∀ k, bal t k = bal s k + (if k = src then -wad.val else 0) + (if k = dst then wad.val - fee s else 0) +
      if k = zero then fee s else 0) ∧
    (∀ i j, allow t i j = if i = src ∧ j = caller ∧ src ≠ caller ∧ allow s src caller ≠ maxWord.val then
      allow s src caller - wad.val else allow s i j) ∧ fee t = fee s := by
  obtain ⟨h0, a, ha, u, hu, w, ⟨n, hn, hw⟩, _, ht, rfl⟩ := h
  have l := (paid_iff.1 ⟨h0, a, ha, u, hu, w, ⟨n, hn, hw⟩, _, ht, trivial⟩).2.2.1
  have f : fee a = fee s := ha.frame roots!
  have e : fee u = fee a := hu.frame roots!
  have e' : fee w = fee a := (hw.frame roots!).trans e
  rw [e] at hn; rw [hn] at hw; rw [e'] at ht
  refine ⟨l, fun k => ?_, fun i j => (((ht.frame roots!).trans (hw.frame roots!)).trans (hu.frame roots!)).trans
    (spent_allow ha i j), ((ht.frame roots!).trans e').trans f⟩
  rw [balance_after hu hw ht k, f, show bal a k = bal s k from ha.frame roots!]
/-- **The three balances, each aliasing**: distinct addresses; receiver = source; source = sink;
receiver = sink; all equal. -/
theorem balances_after (h : Paid s caller src dst wad (t = ·)) :
    (src ≠ dst → src ≠ zero → dst ≠ zero → bal t src = bal s src - wad.val ∧
      bal t dst = bal s dst + (wad.val - fee s) ∧ bal t zero = bal s zero + fee s) ∧
    (src = dst → src ≠ zero → bal t src = bal s src - fee s ∧ bal t zero = bal s zero + fee s) ∧
    (src = zero → dst ≠ zero → bal t zero = bal s zero - (wad.val - fee s) ∧
      bal t dst = bal s dst + (wad.val - fee s)) ∧
    (src ≠ zero → dst = zero → bal t src = bal s src - wad.val ∧ bal t zero = bal s zero + wad.val) ∧
    (src = zero → dst = zero → bal t zero = bal s zero) := by
  obtain ⟨-, B, -, -⟩ := paid_reads h
  rw [B, B, B]; grind
/-- `wad - fee` is a word where `fee <= wad`. -/
theorem net (h : fee s ≤ wad.val) : ∃ n : Word, n.val = wad.val - fee s := by
  have hw := word_bounds wad; have hf : 0 ≤ fee s := (bounds s feeRef).1; have hb := bound
  exact ⟨⟨_, decide_eq_true ⟨by omega, by omega⟩⟩, rfl⟩

/-! ## Reading the clauses -/
section Reads
variable {Γ : Ctx} {σ : State TransferFeeToken Γ} {S : Tm TransferFeeToken Γ .st}
  {e i j : Tm TransferFeeToken Γ (.val .uint)}
section
attribute [local semireducible] Path.append Path.index
/-- A word, observed. -/
theorem obs_uint (s : Store) (p : SRef TransferFeeToken (.prim .uint)) :
    (Storage.obs s).word (.ref p) = word s p := by
  rw [Decide.obs_word_ref_find]; apply Subtype.ext
  change _ = readWord s p; unfold readWord
  cases s.find p with
  | none => rfl
  | some x => cases x; rfl
/-- `find(S, balanceOf[e])`. -/
theorem find_bal {h} :
    (Tm.app2 Op2.find S (Tm.app2 (Op2.at IndexTy.map) (Tm.app0 (Op0.root "balanceOf" h)) e)).denote σ =
      some ((S.denote σ).word (.ref ((balances rfl).cell ((e.denote σ).getD (PrimTy.dflt .uint))))) := rfl
/-- `find(S, allowance[i][j])`. -/
theorem find_allow {h} : (Tm.app2 Op2.find S (Tm.app2 (Op2.at IndexTy.map) (Tm.app2 (Op2.at IndexTy.map)
      (Tm.app0 (Op0.root "allowance" h)) i) j)).denote σ = some ((S.denote σ).word (.ref (allowRef
        ((i.denote σ).getD (PrimTy.dflt .uint)) ((j.denote σ).getD (PrimTy.dflt .uint))))) := rfl
/-- `find(S, x)` of a `uint` state variable. -/
theorem find_root {x : Name} {h} : (Tm.app2 Op2.find S (Tm.app0 (Op0.root x h))).denote σ =
    some ((S.denote σ).word (.ref (SRef.ofRoot (C := TransferFeeToken) (T := .prim .uint) x h))) := rfl
end
/-- `old`. -/ theorem den_old {i : Idx Γ .old} :
    (Tm.pvS i).denote σ = Storage.obs (TEnv.get i σ.env : Store) := rfl
/-- A comparison that is `true`. -/ theorem dec {c : Prop} {i : Decidable c} :
    @Eq (BinOp.le.ret PrimTy.uint).Denote (@decide c i) true ↔ c := decide_eq_true_iff
/-- Words are their integers. -/ theorem val_eq {a b : Word} : a.val = b.val ↔ a = b :=
  (CloseS.uint_eq_iff ..).symm
/-- A read equal to a word. -/ theorem word_eq {s : Store} {p : SRef TransferFeeToken (.prim .uint)}
    {b : Word} : word s p = b ↔ readWord s p = b.val := val_eq.symm
/-- `fee`. -/ theorem fee_ref {h} : SRef.ofRoot (C := TransferFeeToken) "fee" h = feeRef := rfl
/-- `totalSupply`. -/ theorem supply_ref {h} :
    SRef.ofRoot (C := TransferFeeToken) "totalSupply" h = supply rfl := rfl
/-- The sink. -/ theorem zero_eq {h} : (⟨0, h⟩ : Word) = zero := rfl
/-- A read's integer. -/ theorem word_val {s : Store} {p : SRef TransferFeeToken (.prim .uint)} :
    (word s p).val = readWord s p := rfl
/-- The range check of clause arithmetic. -/ abbrev InRange (n : Int) : Prop :=
  0 ≤ n ∧ n < 115792089237316195423570985008687907853269984665640564039457584007913129639936
/-- A checked term with a value is a word with that integer. -/
theorem of_range {n : Int} {P : Word → Prop} :
    (∃ c : Word, c.val = n ∧ P c) ↔ InRange n ∧ P (CloseS.uintOf n) :=
  ⟨fun ⟨c, h, p⟩ => by
    subst h; have r := word_bounds c
    exact ⟨r, (val_eq.1 (CloseS.uintOf_val r) : CloseS.uintOf c.val = c).symm ▸ p⟩,
   fun ⟨r, p⟩ => ⟨_, CloseS.uintOf_val r, p⟩⟩
/-- A checked term under a use of its value: the use, at a word with that integer. -/
theorem range_bind {β : Type} {n : Int} {f : Word → Option β} {b : β} :
    ((if InRange n then some (CloseS.uintOf n) else none).bind f = some b) ↔
      ∃ c : Word, c.val = n ∧ f c = some b := by
  rw [of_range]; by_cases h : InRange n
  · rw [if_pos h]; exact ⟨fun e => ⟨h, e⟩, And.right⟩
  · rw [if_neg h]; exact ⟨nofun, fun e => absurd e.1 h⟩
/-- `range_bind` from the right. -/
theorem range_bind_eq {β : Type} {n : Int} {f : Word → Option β} {b : β} :
    (some b = (if InRange n then some (CloseS.uintOf n) else none).bind f) ↔
      ∃ c : Word, c.val = n ∧ some b = f c := by simp only [eq_comm (a := some b), range_bind]
/-- A word equal to a checked term. -/
theorem range_eq {n : Int} {a : Word} :
    (some a = if InRange n then some (CloseS.uintOf n) else none) ↔ a.val = n := by
  rw [← Option.bind_fun_some (x := ite ..), range_bind_eq]
  simp only [Option.some.injEq]; exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨a, h, rfl⟩⟩
end Reads
/-- A clause of this token, read as integers. -/
local macro "read_fml" : tactic => `(tactic| (sol_close_eval; simp only [find_bal, find_allow, find_root,
  CloseS.denote_storage, den_old, CloseS.denote_pvV, CloseS.denote_env,
  CloseS.envVal_msgSender, CloseS.denote_lit, Option.getD_some, Option.bind_some, Option.bind_assoc,
  obs_uint, fee_ref, supply_ref, word_val, range_eq, range_bind_eq, range_bind,
  Option.some.injEq, word_eq, dec, zero_eq]))
/-- `paid_iff` as the `requires` clauses read: each checked bound is a word. -/
theorem req_reads : Paid s caller src dst wad (fun _ => True) ↔ wad.val ≤ bal s src ∧
    (¬ src.val = caller.val →
      ¬ allow s src caller = 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
      wad.val ≤ allow s src caller) ∧ fee s ≤ wad.val ∧
    (¬ dst.val = src.val → ∃ c : Word, c.val = wad.val - fee s ∧ ∃ c' : Word,
      c'.val = 115792089237316195423570985008687907853269984665640564039457584007913129639935 - c.val ∧ bal s dst ≤ c'.val) ∧
    (¬ src.val = 0 → dst.val = 0 → ∃ c : Word,
      c.val = 115792089237316195423570985008687907853269984665640564039457584007913129639935 - wad.val ∧ bal s zero ≤ c.val) ∧
    (¬ src.val = 0 → ¬ dst.val = 0 → ∃ c : Word,
      c.val = 115792089237316195423570985008687907853269984665640564039457584007913129639935 - fee s ∧ bal s zero ≤ c.val) := by
  have hb := bound
  rw [paid_iff, ← hb.2]
  have hf : 0 ≤ fee s := (bounds s feeRef).1
  have hw := word_bounds wad
  have room {n x : Int} (h : 0 ≤ n) (h' : n ≤ maxWord.val) :
      (∃ c : Word, c.val = maxWord.val - n ∧ x ≤ c.val) ↔ x ≤ maxWord.val - n := by
    rw [of_range (P := fun c => x ≤ c.val), CloseS.uintOf_val (by omega)]
    exact ⟨And.right, fun h => ⟨⟨by omega, by omega⟩, h⟩⟩
  have hz (a : Word) : a.val = 0 ↔ a = zero := val_eq (b := zero)
  simp only [val_eq, hz]
  rw [hb.1] at hw; clear hb; generalize maxWord.val = M at *
  refine and_congr_right' <| and_congr (by simp only [Classical.or_iff_not_imp_left]) <|
    and_congr_right fun hle => and_congr (imp_congr_right fun _ => ?_) <| and_congr
    (imp_congr_right fun _ => imp_congr_right fun _ => (room hw.1 (by omega)).symm)
    (imp_congr_right fun _ => imp_congr_right fun _ => (room hf (by omega)).symm)
  obtain ⟨N, hN⟩ := net hle
  rw [← hN]; simp only [val_eq, exists_eq_left]; exact (room (by omega) (by omega)).symm
/-- `fromReq` holds exactly where the three writes go through. -/
theorem fromReq_iff (σ : State TransferFeeToken [.val .uint, .val .uint, .val .uint]) : holds σ fromReq ↔
    Paid σ.storage σ.tx.msgSender (σ.locV _ (.there (.there .here))) (σ.locV _ (.there .here)) (σ.locV _ .here)
      (fun _ => True) := by rw [req_reads]; read_fml
/-- `balances_after` as the `ensures` clauses read. -/
theorem ens_reads (h : Paid s caller src dst wad (t = ·)) :
    (¬ src.val = dst.val → ¬ src.val = 0 → ¬ dst.val = 0 → bal t src = bal s src - wad.val ∧
      (∃ c : Word, c.val = wad.val - fee s ∧ bal t dst = bal s dst + c.val) ∧
      bal t zero = bal s zero + fee s) ∧
    (src.val = dst.val → ¬ src.val = 0 → bal t src = bal s src - fee s ∧ bal t zero = bal s zero + fee s) ∧
    (src.val = 0 → ¬ dst.val = 0 → (∃ c : Word, c.val = wad.val - fee s ∧ bal t zero = bal s zero - c.val) ∧
      ∃ c : Word, c.val = wad.val - fee s ∧ bal t dst = bal s dst + c.val) ∧
    (¬ src.val = 0 → dst.val = 0 → bal t src = bal s src - wad.val ∧ bal t zero = bal s zero + wad.val) ∧
    (src.val = 0 → dst.val = 0 → bal t zero = bal s zero) := by
  obtain ⟨N, hN⟩ := net (paid_reads h).1
  have hz (a : Word) : a.val = 0 ↔ a = zero := val_eq (b := zero)
  have b := balances_after h
  rw [← hN] at b ⊢; simp only [val_eq, hz, exists_eq_left]; exact b
/-- Every other balance is kept (`Paid.other`), as the frame clauses read. -/
theorem other_reads (h : Paid s caller src dst wad (t = ·)) (n : Int) (h₀ h₁) (x : ¬ n = src.val)
    (y : ¬ n = dst.val) (z : ¬ n = 0) :
    bal t ⟨n, decide_eq_true ⟨h₀, h₁⟩⟩ = bal s ⟨n, decide_eq_true ⟨h₀, h₁⟩⟩ :=
  h.other (fun c => x (congrArg Subtype.val c)) (fun c => y (congrArg Subtype.val c))
    fun c => z (congrArg Subtype.val c)
/-- A committed `transferFrom` that returned `true` satisfies `ensures` and the frame. -/
theorem from_post (σ : State TransferFeeToken [.val .bool, .oldNet, .old, .val .uint, .val .uint, .val .uint])
    (hr : σ.locV _ .here = (true : Bool)) (h : Paid (TEnv.get (.there (.there .here)) σ.env) σ.tx.msgSender
      (σ.locV _ (.there (.there (.there (.there (.there .here)))))) (σ.locV _ (.there (.there (.there (.there .here)))))
      (σ.locV _ (.there (.there (.there .here)))) (σ.storage = ·)) : holds σ (.and fromEns fromFrame) := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := ens_reads h
  obtain ⟨-, -, A, F⟩ := paid_reads h
  rw [bound.2] at A
  read_fml
  refine ⟨hr, e₁, e₂, e₃, e₄, e₅, fun x y => (A _ _).trans (if_pos ⟨rfl, rfl, fun c => x (congrArg _ c), y⟩),
    h.sup_eq, F, other_reads h, fun n h₀ h₁ m h₂ h₃ c =>
      (A ⟨n, decide_eq_true ⟨h₀, h₁⟩⟩ ⟨m, decide_eq_true ⟨h₂, h₃⟩⟩).trans (if_neg fun ⟨c₁, c₂, c₃, c₄⟩ =>
        c₄ (c (congrArg Subtype.val c₁) (congrArg Subtype.val c₂) fun e => c₃ (val_eq.1 e)))⟩

/-! ## A run halts only by a revert -/
section Halt
variable {C : Contract} {Γ Δ Ξ : Ctx}
/-- A step that halts only by a revert. -/
def Reverts (P : TStep C Γ Δ) : Prop := ∀ σ : State C Γ, (P σ).RevertOnly
/-- Nothing left. -/ theorem rev_nil : Reverts (TRun.nil (C := C) (Γ := Γ)) := fun _ => .ok _
/-- One step, then the rest. -/ theorem rev_seq {P : TStep C Γ Δ} {Q : TStep C Δ Ξ} (hp : Reverts P)
    (hq : Reverts Q) : Reverts (TRun.seq P Q) := fun σ => by
  unfold TRun.seq; have h := hp σ; revert h
  cases P σ with
  | ok o => exact fun _ => (hq _).map' _
  | error e => intro h e' he; cases he; exact h _ rfl
/-- `require(c)`. -/ theorem rev_require {c : Val C Γ .bool} : Reverts (TRun.require c) :=
  Stmt.run_revertOnly (.require c) rfl
/-- `p x = e;`. -/ theorem rev_decl {p : PrimTy} {e : Val C Γ p} : Reverts (TRun.declLocal p (some e)) :=
  fun σ => (Val.evalT_revertOnly σ e).bind fun _ => .ok _
/-- `x = e;`. -/ theorem rev_local {p : PrimTy} {i : Idx Γ (.val p)} {e : Val C Γ p} :
    Reverts (TRun.assignLocal i e) := Stmt.run_revertOnly (.assignLocal i e) rfl
/-- A storage write. -/ theorem rev_assign {T : Ty} {l : Loc C Γ T} {r : Src C Γ T} :
    Reverts (TRun.assign l r) := fun σ => (Src.valueT_revertOnly σ r).bind fun _ =>
  (Loc.resolveT_revertOnly σ l).bind fun _ => (TRes.RevertOnly.ofOpt _).bind fun _ => .ok _
/-- `if`. -/ theorem rev_ite {c : Val C Γ .bool} {a : Ext Γ Δ} {b : Ext Γ Ξ} {P : TStep C Γ Δ}
    {Q : TStep C Γ Ξ} (hp : Reverts P) (hq : Reverts Q) : Reverts (TRun.ite c a P b Q) := fun σ =>
  (Val.evalT_revertOnly σ c).bind fun v => by cases v; exact (hq σ).map' _; exact (hp σ).map' _
/-- What the rest leaves, the whole leaves. -/
theorem ends_seq {P : TStep C Γ Δ} {N : TStep C Δ Ξ} (R : State C Ξ → Prop)
    (h : ∀ σ o, N σ = .ok o → R o.st) : ∀ σ o, TRun.seq P N σ = .ok o → R o.st :=
  fun _ => MappingSum.seq fun o _ => h o.st
/-- The run and its unfolding. -/ theorem run_eq {σ : State C Γ} {P : Prog C Γ Δ} :
    Prog.run σ P = P.runC σ := by unfold Prog.run; rw [Prog.runR_eq]
/-- A run that assigns only `bool`s from outside keeps the transaction, the `uint`s and `\old`. -/
theorem kept {P : Prog C Γ Δ} {σ : State C Γ} {o} (h : Prog.run σ P = .ok o)
    (hw : Prog.within .nonpayable P = true) {W : List (LTy × Nat)} (hW : Prog.writesAt 0 P = W)
    (hb : ∀ w ∈ W, w.1 = .val .bool) : o.st.tx = σ.tx ∧
      (∀ i : Idx Γ (.val .uint), TEnv.get i (TEnv.drop P.ext o.st.env) = TEnv.get i σ.env) ∧
      ∀ i : Idx Γ .old, TEnv.get i (TEnv.drop P.ext o.st.env) = TEnv.get i σ.env := by
  have g := Prog.run_frame _ hw 0 h; rw [hW] at g
  exact ⟨g.1.tx, fun i => eq_of_heq (g.2 _ i (Nat.zero_le _) fun c => nomatch hb _ c),
    fun i => eq_of_heq (g.2 _ i (Nat.zero_le _) fun c => nomatch hb _ c)⟩
end Halt

/-! ## Total specifications -/
/-- A total specification from the commit condition and the postcondition of committed runs. -/
theorem total_of {rs Γ Γ' Γf ps : Ctx} {ret : CallRet Γ rs Γ'} {body : Prog TransferFeeToken (rs ++ ps) Γf}
    {req : Fml TransferFeeToken ps} {ens frame} (hv : Reverts body.runC)
    (hq : ∀ σ, holds σ req ↔ ∃ o, Prog.run (ret.enterT σ).st body = .ok o)
    (he : ∀ (σ : State TransferFeeToken ps) o, Prog.run (ret.enterT σ).st body = .ok o →
      holds ((o.st.drop body.ext).withOlds rs σ.net σ.storage) (.and ens frame)) :
    TotalSpec ret body req ens frame := by
  refine ⟨fun σ h => ?_, fun σ h => ?_⟩
  · obtain ⟨o, h⟩ := (hq σ).1 h
    rw [h]; exact ⟨he σ o h, nofun⟩
  · cases e : Prog.run (ret.enterT σ).st body with
    | ok o => exact absurd ((hq σ).2 ⟨o, e⟩) h
    | error x => exact ⟨x, rfl, .inl (hv _ _ (run_eq.symm.trans e))⟩
/-- The body of `transferFrom` halts only by a revert. -/
theorem from_reverts : Reverts (Prog.runC (call_part% 2 fromCall)) := by
  simp only [Prog.runC, Stmt.runC]
  repeat (first | apply rev_seq | exact rev_nil | exact rev_require | exact rev_assign | exact rev_decl |
    exact rev_local | apply rev_ite)
/-- `transferFrom` returns `true`. -/
theorem from_result : ∀ σ o, Prog.runC (call_part% 2 fromCall) σ = .ok o →
    TEnv.get (.there (.there .here) : Idx _ (.val .bool)) o.st.env = (true : Bool) := by
  simp only [Prog.runC, Stmt.runC]
  iterate 7 refine ends_seq (fun t =>
    TEnv.get (.there (.there .here) : Idx _ (.val .bool)) t.env = (true : Bool)) ?_
  intro σ o h
  exact ((runs_set (Q := fun t => TEnv.get (.there (.there .here) : Idx _ (.val .bool)) t.env =
    TEnv.get (.there (.there .here)) o.st.env)).1 ⟨o, h, rfl⟩).symm.trans (TEnv.get_set _ _ _)
/-- `transferFrom`'s body commits exactly where `Paid` says (`transferFrom_runs`, without the call). -/
theorem from_paid (σ : State TransferFeeToken [.val .uint, .val .uint, .val .uint]) (R : Store → Prop) :
    (∃ o, Prog.run ((call_part% 1 fromCall).enterT σ).st (call_part% 2 fromCall) = .ok o ∧ R o.st.storage) ↔
      Paid σ.storage σ.tx.msgSender (σ.locV _ (.there (.there .here))) (σ.locV _ (.there .here))
        (σ.locV _ .here) R := by
  let τ : FromState := σ.withEnv (Δ := [.old, .val .uint, .val .uint, .val .uint]) (σ.storage, σ.env)
  refine Iff.trans ?_ (transferFrom_runs τ R)
  rw [run_iff, run_iff, Prog.runC, Prog.runC, Prog.runC]
  exact Iff.symm <| runs_seq.trans <| runs_none.trans <| runs_seq.trans <|
    (runs_call (σ := τ.push (t := .val .bool) false) (I := R)
      (a := show TEnv TransferFeeToken σ.H [.val .uint, .val .uint, .val .uint] from σ.env) rfl fun t => runs_set)
/-- `fromReq` holds exactly where the body of `transferFrom` returns: `TotalSpec` alone also admits exhaustion. -/
theorem fromReq_returns (σ : State TransferFeeToken [.val .uint, .val .uint, .val .uint]) : holds σ fromReq ↔
    ∃ o, Prog.run ((call_part% 1 fromCall).enterT σ).st (call_part% 2 fromCall) = .ok o := by
  rw [fromReq_iff, ← from_paid]; simp only [and_true]
/-- **`transferFrom(src, dst, wad)`, total**: it returns with `fromEns` and `fromFrame` where `fromReq`
holds, for every aliasing of source, receiver, sink and caller, and reverts elsewhere. That it returns, not
exhausts, is `fromReq_returns`. -/
theorem transferFrom_total :
    TotalSpec (call_part% 1 fromCall) (call_part% 2 fromCall) fromReq fromEns fromFrame := by
  refine total_of from_reverts fromReq_returns fun σ o h => ?_
  · obtain ⟨tx, l, -⟩ := kept h rfl (W := [(.val .bool, 0)]) rfl (by simp)
    have p := (from_paid σ (o.st.storage = ·)).1 ⟨o, h, rfl⟩
    refine from_post _ (from_result _ _ (run_eq.symm.trans h)) ?_
    let g (i : Idx [.val .bool, .val .uint, .val .uint, .val .uint] (.val .uint)) : Word :=
      TEnv.get i (TEnv.drop (call_part% 2 fromCall).ext o.st.env)
    change Paid σ.storage o.st.tx.msgSender (g (.there (.there (.there .here)))) (g (.there (.there .here)))
      (g (.there .here)) (o.st.storage = ·)
    rw [tx, show g _ = _ from l _, show g _ = _ from l _, show g _ = _ from l _]; exact p

/-! ## Control: `fee <= wad` is needed -/
/-- `fromReq` without `fee <= wad`. -/
abbrev noFee : Fml TransferFeeToken [.val .uint, .val .uint, .val .uint] :=
  cdlIn![uint src, uint dst, uint wad]{ wad <= balanceOf[src] ∧
    (src = msg.sender ∨
      allowance[src][msg.sender] = 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∨
      wad <= allowance[src][msg.sender]) ∧
    (¬ dst = src → balanceOf[dst] <=
      115792089237316195423570985008687907853269984665640564039457584007913129639935 - (wad - fee)) ∧
    (¬ src = 0 → dst = 0 → balanceOf[0] <=
      115792089237316195423570985008687907853269984665640564039457584007913129639935 - wad) ∧
    (¬ src = 0 → ¬ dst = 0 → balanceOf[0] <=
      115792089237316195423570985008687907853269984665640564039457584007913129639935 - fee) }
/-- Address 7 sends 1 to itself where the fee is 3 (`deployed`). -/
def small : State TransferFeeToken [.val .uint, .val .uint, .val .uint] := { State.init TransferFeeToken with
  storage := deployed, env := (lit 1, lit 7, lit 7, ()), tx := { msgSender := lit 7 } }
/-- **`fee <= wad` is needed**: without it `requires` holds at `small`, where `wad - fee` makes the call
revert, so no `ensures` or frame gives a total specification. The receiver is the source: elsewhere the
credit clause, whose checked `wad - fee` has no value, already excludes a fee above `wad`. -/
theorem noFee_not_total {ens frame} :
    ¬ TotalSpec (call_part% 1 fromCall) (call_part% 2 fromCall) noFee ens frame := by
  obtain ⟨b, z, f⟩ : bal deployed (lit 7) = 1000 ∧ bal deployed zero = 0 ∧ fee deployed = 3 := by decide +kernel
  refine TotalSpec.not_of_reverts small ?_ ?_
  · read_fml
    refine ⟨Int.le_trans (by decide) (Int.le_of_eq b.symm), fun h => absurd rfl h, fun h => absurd rfl h,
      fun _ h => absurd h (by decide), fun _ _ =>
        ⟨lit 115792089237316195423570985008687907853269984665640564039457584007913129639932, ?_,
          Int.le_trans (Int.le_of_eq z) (by decide)⟩⟩
    rw [show readWord small.storage feeRef = 3 from f]; rfl
  · cases e : Prog.run ((call_part% 1 fromCall).enterT small).st (call_part% 2 fromCall) with
    | error x => exact ⟨x, rfl, .inl (from_reverts _ _ (run_eq.symm.trans e))⟩
    | ok o =>
      have h := (paid_iff.1 ((from_paid small fun _ => True).1 ⟨o, e, trivial⟩)).2.2.1
      rw [show fee small.storage = 3 from f] at h
      exact absurd h (by decide)

/-! ## `transfer` -/
/-- The call `transfer(dst, wad)`. -/
def sendCall : Fml TransferFeeToken [] := dl!{ [ bool ok = transfer(dst, wad); ] true }
/-- `requires` of `transfer`: `fromReq` with the caller as source, without the allowance. -/
abbrev sendReq : Fml TransferFeeToken [.val .uint, .val .uint] :=
  cdlIn![uint dst, uint wad]{ wad <= balanceOf[msg.sender] ∧ fee <= wad ∧
    (¬ dst = msg.sender → balanceOf[dst] <=
      115792089237316195423570985008687907853269984665640564039457584007913129639935 - (wad - fee)) ∧
    (¬ msg.sender = 0 → dst = 0 → balanceOf[0] <=
      115792089237316195423570985008687907853269984665640564039457584007913129639935 - wad) ∧
    (¬ msg.sender = 0 → ¬ dst = 0 → balanceOf[0] <=
      115792089237316195423570985008687907853269984665640564039457584007913129639935 - fee) }
/-- `ensures` of `transfer`: the result and the three balances. -/
abbrev sendEns : Fml TransferFeeToken [.val .bool, .oldNet, .old, .val .uint, .val .uint] :=
  cdlIn![uint dst, uint wad, old, oldNet, bool result]{ result = true ∧
    (¬ msg.sender = dst → ¬ msg.sender = 0 → ¬ dst = 0 →
      find(storage, balanceOf[msg.sender]) = find(old, balanceOf[msg.sender]) - wad ∧
      find(storage, balanceOf[dst]) = find(old, balanceOf[dst]) + (wad - find(old, fee)) ∧
      find(storage, balanceOf[0]) = find(old, balanceOf[0]) + find(old, fee)) ∧
    (msg.sender = dst → ¬ msg.sender = 0 →
      find(storage, balanceOf[msg.sender]) = find(old, balanceOf[msg.sender]) - find(old, fee) ∧
      find(storage, balanceOf[0]) = find(old, balanceOf[0]) + find(old, fee)) ∧
    (msg.sender = 0 → ¬ dst = 0 →
      find(storage, balanceOf[0]) = find(old, balanceOf[0]) - (wad - find(old, fee)) ∧
      find(storage, balanceOf[dst]) = find(old, balanceOf[dst]) + (wad - find(old, fee))) ∧
    (¬ msg.sender = 0 → dst = 0 → find(storage, balanceOf[msg.sender]) = find(old, balanceOf[msg.sender]) - wad ∧
      find(storage, balanceOf[0]) = find(old, balanceOf[0]) + wad) ∧
    (msg.sender = 0 → dst = 0 → find(storage, balanceOf[0]) = find(old, balanceOf[0])) }
/-- The frame of `transfer`: supply, fee, all other balances and every allowance. -/
abbrev sendFrame : Fml TransferFeeToken [.val .bool, .oldNet, .old, .val .uint, .val .uint] :=
  cdlIn![uint dst, uint wad, old, oldNet, bool result]{
    find(storage, totalSupply) = find(old, totalSupply) ∧ find(storage, fee) = find(old, fee) ∧
    (∀ uint k; (¬ k = msg.sender → ¬ k = dst → ¬ k = 0 →
      find(storage, balanceOf[k]) = find(old, balanceOf[k]))) ∧
    (∀ uint k; ∀ uint j; find(storage, allowance[k][j]) = find(old, allowance[k][j])) }
/-- `sendReq` holds exactly where the caller's three writes go through. -/
theorem sendReq_iff (σ : State TransferFeeToken [.val .uint, .val .uint]) : holds σ sendReq ↔
    Paid σ.storage σ.tx.msgSender σ.tx.msgSender (σ.locV _ (.there .here)) (σ.locV _ .here) (fun _ => True) := by
  rw [req_reads, and_iff_right (a := _ → _) fun h => absurd rfl h]; read_fml
/-- A committed `transfer` that returned `true` satisfies `ensures` and the frame. -/
theorem send_post (σ : State TransferFeeToken [.val .bool, .oldNet, .old, .val .uint, .val .uint])
    (hr : σ.locV _ .here = (true : Bool)) (h : Paid (TEnv.get (.there (.there .here)) σ.env) σ.tx.msgSender
      σ.tx.msgSender (σ.locV _ (.there (.there (.there (.there .here))))) (σ.locV _ (.there (.there (.there .here))))
      (σ.storage = ·)) : holds σ (.and sendEns sendFrame) := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := ens_reads h
  obtain ⟨-, -, A, F⟩ := paid_reads h
  read_fml
  exact ⟨hr, e₁, e₂, e₃, e₄, e₅, h.sup_eq, F, other_reads h, fun n h₀ h₁ m h₂ h₃ =>
    (A ⟨n, decide_eq_true ⟨h₀, h₁⟩⟩ ⟨m, decide_eq_true ⟨h₂, h₃⟩⟩).trans (if_neg fun c => c.2.2.1 rfl)⟩
section Call
variable {C : Contract} {Γ Δ : Ctx}
/-- `p x;`. -/ theorem rev_none {p : PrimTy} : Reverts (TRun.declLocal (C := C) (Γ := Γ) p none) :=
  fun _ => .ok _
/-- A call. -/ theorem rev_call {ps rs Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Δ}
    {ext : Ext (rs ++ ps) Γf} {body : TStep C (rs ++ ps) Γf} (h : Reverts body) :
    Reverts (TRun.call args ret ext body) := fun σ =>
  (Args.evalT_revertOnly σ args).bind fun _ => (h _).bind fun _ => .ok _
/-- `r = f(..); x = r;` leaves in `x` the value `f` always returns. -/
theorem ends_ret {ps Γf : Ctx} {p : PrimTy} {v : p.Denote} {args : Args C Γ ps} {ret : CallRet Γ [.val p] Δ}
    {i j : Idx Δ (.val p)} {ext : Ext (.val p :: ps) Γf} {body : TStep C (.val p :: ps) Γf}
    (hi : ∀ {H} (e : TEnv C H Γ) r, TEnv.get i (ret.leaveT e r) = r.1)
    (h : ∀ σ o, body σ = .ok o → TEnv.get .here (TEnv.drop ext o.st.env) = v) : ∀ σ o,
    TRun.seq (TRun.call args ret ext body) (TRun.seq (TRun.assignLocal j (.simple (.local i))) TRun.nil) σ = .ok o →
      TEnv.get j o.st.env = v := fun σ o e => by
  obtain ⟨c, hc, e⟩ := (runs_seq (R := fun t => TEnv.get j t.env = TEnv.get j o.st.env)).1 ⟨o, e, rfl⟩
  have e := (runs_set (Q := fun t => TEnv.get j t.env = TEnv.get j o.st.env)).1 e
  refine e.symm.trans <| (TEnv.get_set ..).trans ?_
  change TEnv.get i c.st.env = v
  rw [TRun.call_eq] at hc
  cases ha : args.evalT σ with
  | error => rw [ha] at hc; cases hc
  | ok a =>
    rw [ha] at hc; simp only [bind, Except.bind, TRun.callFrom] at hc
    cases hb : body (ret.enterT (σ.withEnv a)).st with
    | error => rw [hb] at hc; cases hc
    | ok b => rw [hb] at hc; cases hc; exact (hi ..).trans (h _ _ hb)
/-- `p r; r = f(..); x = r;`, a call written in a clause's program: `x` holds the value `f` always returns. -/
theorem call_result {ps Γf Δ' : Ctx} {p : PrimTy} {v : p.Denote} {P : Prog C Γ Δ'}
    {args : Args C (.val p :: Γ) ps} {ret : CallRet (.val p :: Γ) [.val p] Δ'} {i j : Idx Δ' (.val p)}
    {ext : Ext (.val p :: ps) Γf} {body : TStep C (.val p :: ps) Γf}
    (hP : P.runC = TRun.seq (TRun.declLocal p none) (TRun.seq (TRun.call args ret ext body)
      (TRun.seq (TRun.assignLocal j (.simple (.local i))) TRun.nil)))
    (hi : ∀ {H} (e : TEnv C H _) r, TEnv.get i (ret.leaveT e r) = r.1)
    (h : ∀ σ o, body σ = .ok o → TEnv.get .here (TEnv.drop ext o.st.env) = v) {σ o}
    (e : Prog.run σ P = .ok o) : TEnv.get j o.st.env = v :=
  ends_seq (fun t => TEnv.get j t.env = v) (ends_ret hi h) σ o (hP ▸ run_eq.symm.trans e)
end Call
/-- The body of `transfer` halts only by a revert. -/
theorem send_reverts : Reverts (Prog.runC (call_part% 2 sendCall)) := by
  rw [Prog.runC, Prog.runC, Prog.runC, Prog.runC, Prog.runC]
  exact rev_seq rev_decl (rev_seq rev_none (rev_seq (rev_call from_reverts) (rev_seq rev_local rev_nil)))
/-- `transfer` returns `true`. -/
theorem send_result : ∀ σ o, Prog.runC (call_part% 2 sendCall) σ = .ok o →
    TEnv.get (.there (.there .here) : Idx _ (.val .bool)) o.st.env = (true : Bool) := by
  rw [Prog.runC, Prog.runC, Prog.runC, Prog.runC, Prog.runC]
  iterate 2 refine ends_seq (fun t =>
    TEnv.get (.there (.there .here) : Idx _ (.val .bool)) t.env = (true : Bool)) ?_
  exact ends_ret (fun _ _ => TEnv.get_set ..) from_result
/-- `transfer`'s body commits exactly where `Paid` says for its caller. -/
theorem send_paid (σ : State TransferFeeToken [.val .uint, .val .uint]) (R : Store → Prop) :
    (∃ o, Prog.run ((call_part% 1 sendCall).enterT σ).st (call_part% 2 sendCall) = .ok o ∧ R o.st.storage) ↔
      Paid σ.storage σ.tx.msgSender σ.tx.msgSender (σ.locV _ (.there .here)) (σ.locV _ .here) R := by
  let τ : SendState := σ.withEnv (Δ := [.old, .val .uint, .val .uint]) (σ.storage, σ.env)
  refine Iff.symm <| (transfer_runs τ R).symm.trans ?_
  rw [run_iff, Prog.runC, Prog.runC, Prog.runC, run_iff]
  exact runs_seq.trans <| runs_none.trans <| runs_seq.trans <|
    (runs_call (σ := τ.push (t := .val .bool) false) (I := R)
      (a := show TEnv TransferFeeToken σ.H [.val .uint, .val .uint] from σ.env) rfl fun t => runs_set)
/-- `sendReq` holds exactly where the body of `transfer` returns: `TotalSpec` alone also admits exhaustion. -/
theorem sendReq_returns (σ : State TransferFeeToken [.val .uint, .val .uint]) : holds σ sendReq ↔
    ∃ o, Prog.run ((call_part% 1 sendCall).enterT σ).st (call_part% 2 sendCall) = .ok o := by
  rw [sendReq_iff, ← send_paid]; simp only [and_true]
/-- **`transfer(dst, wad)`, total**: it returns with `sendEns` and `sendFrame` where `sendReq` holds, and
reverts elsewhere (`sendReq_returns`: it does return, not exhaust). -/
theorem transfer_total :
    TotalSpec (call_part% 1 sendCall) (call_part% 2 sendCall) sendReq sendEns sendFrame := by
  refine total_of send_reverts sendReq_returns fun σ o h => ?_
  · obtain ⟨tx, l, -⟩ := kept h rfl (W := [(.val .bool, 0)]) rfl (by simp)
    have p := (send_paid σ (o.st.storage = ·)).1 ⟨o, h, rfl⟩
    refine send_post _ (send_result _ _ (run_eq.symm.trans h)) ?_
    let g (i : Idx [.val .bool, .val .uint, .val .uint] (.val .uint)) : Word :=
      TEnv.get i (TEnv.drop (call_part% 2 sendCall).ext o.st.env)
    change Paid σ.storage o.st.tx.msgSender o.st.tx.msgSender (g (.there (.there .here))) (g (.there .here))
      (o.st.storage = ·)
    rw [tx, show g _ = _ from l _, show g _ = _ from l _]; exact p

/-! ## The port's obligations -/
/-- The clause sum `balanceOf[src] + balanceOf[dst] + balanceOf[0]`: each `+` is checked. -/
def Sum3 (s : Store) (src dst : Word) : Option Word :=
  (if InRange (bal s src + bal s dst) then some (CloseS.uintOf (bal s src + bal s dst)) else none).bind fun c =>
    if InRange (c.val + bal s zero) then some (CloseS.uintOf (c.val + bal s zero)) else none
/-- **The checked sum has no value exactly where the integer sum is out of range**: the terms are not
negative, so an overflow of the first `+` is one of the whole. Equal integer sums overflow together. -/
theorem sum_checked : Sum3 s src dst = if InRange (bal s src + bal s dst + bal s zero) then
    some (CloseS.uintOf (bal s src + bal s dst + bal s zero)) else none := by
  have b (k) : 0 ≤ bal s k := (bounds s ((balances rfl).cell k)).1
  have := b src; have := b dst; have := b zero
  unfold Sum3; by_cases h : InRange (bal s src + bal s dst)
  · rw [if_pos h, Option.bind_some, CloseS.uintOf_val h]
  · rw [if_neg h, if_neg fun c => h ⟨by omega, by have := c.2; omega⟩]; rfl
/-- The port's `ensures`, as they read, after a committed transfer. -/
theorem port_reads (h : Paid s caller src dst wad (t = ·)) : sup t = sup s ∧
    (¬ src.val = dst.val → ¬ src.val = 0 → ¬ dst.val = 0 → Sum3 t src dst = Sum3 s src dst) ∧
    (¬ src.val = dst.val → ¬ src.val = 0 → ¬ dst.val = 0 → bal t src = bal s src - wad.val ∧
      (∃ c : Word, c.val = wad.val - fee t ∧ bal t dst = bal s dst + c.val) ∧ bal t zero = bal s zero + fee t) ∧
    (¬ src.val = caller.val → ¬ allow s src caller = maxWord.val →
      allow t src caller = allow s src caller - wad.val) := by
  obtain ⟨-, -, A, F⟩ := paid_reads h
  rw [F]
  refine ⟨h.sup_eq, fun x y z => ?_, (ens_reads h).1, fun x y => (A _ _).trans <|
    if_pos ⟨rfl, rfl, fun c => x (congrArg _ c), y⟩⟩
  rw [sum_checked, sum_checked, h.three (fun c => x (congrArg _ c)) (fun c => y (congrArg Subtype.val c))
    fun c => z (congrArg Subtype.val c)]
/-- `{old := storage} [P] φ` from the committed runs of `P`. -/
theorem box_of {Γ Γ' Γ₀ : Ctx} {P : Prog TransferFeeToken (.old :: Γ) Γ'} {κ : Frames TransferFeeToken Γ' Γ₀} {φ}
    {f : State TransferFeeToken Γ' → State TransferFeeToken Γ₀} {σ : State TransferFeeToken Γ} {x}
    (hf : ∀ τ, Frames.runSt τ κ = .ok (f τ)) (hv : Reverts P.runC)
    (h : ∀ (τ : State TransferFeeToken (.old :: Γ)) o, τ.storage = TEnv.get .here τ.env → Prog.run τ P = .ok o →
      holds (f o.st) φ) :
    holds σ (.upd .box (Upd.nil.decl x (.store (.app0 .storage))) (.modal .box P κ φ)) := by
  refine Upd.afterT_intro (fun h => by cases h) fun g τ hL => (holds_modal_iff ..).2 ?_
  have h2 : τ.storage = σ.storage :=
    (congrArg (·.storage) hL.2.1).trans (congrArg (·.1.storage) (Option.some.inj hL.1)).symm
  unfold Prog.runSt
  cases e : Prog.run τ P with
  | error x => cases hv τ x (run_eq.symm.trans e); exact ⟨trivial, nofun⟩
  | ok o =>
    simp only [Except.map, Except.bind, hf]
    exact ⟨h τ o (h2.trans (Option.some.inj (hL.2.2 .here))) e, fun h => nomatch h⟩
/-- **The port's `transferFrom_obligation` holds**, the sum clause included: in range both sums are equal,
out of range neither has a value, so there the clause says nothing of the balances; `Paid.three` keeps their
integer sum. -/
theorem transferFrom_valid : ⊨ᶠ transferFrom_obligation := fun σ a b c _ => by
  refine box_of (fun _ => rfl) ?_ fun τ o h3 h => ?_
  · rw [Prog.runC, Prog.runC, Prog.runC]
    exact rev_seq rev_none (rev_seq (rev_call from_reverts) (rev_seq rev_local rev_nil))
  have hr := call_result (by rw [Prog.runC, Prog.runC, Prog.runC]; rfl) (fun _ _ => rfl) from_result h
  have p := transferFrom_paid h
  obtain ⟨tx, l, m⟩ := kept h rfl (W := []) rfl (by simp)
  have p : Paid (TEnv.get (.there (.there .here)) o.st.env) o.st.tx.msgSender
      (o.st.locV _ (.there (.there (.there (.there (.there .here))))))
      (o.st.locV _ (.there (.there (.there (.there .here))))) (o.st.locV _ (.there (.there (.there .here))))
      (o.st.storage = ·) := by
    rw [h3, ← tx, SumInvariants.FeeOnTransfer.Src, Dst, Wad, ← m .here, ← l (.there .here), ← l (.there (.there .here)),
      ← l (.there (.there (.there .here)))] at p
    exact p
  obtain ⟨c1, c2, c3, c5⟩ := port_reads p
  clear h3 h l m tx
  read_fml
  exact ⟨hr, c1, c2, c3, other_reads p, c5⟩
/-- **The port's `transfer_obligation` holds**, likewise. -/
theorem transfer_valid : ⊨ᶠ transfer_obligation := fun σ b c _ => by
  refine box_of (fun _ => rfl) ?_ fun τ o h3 h => ?_
  · rw [Prog.runC, Prog.runC, Prog.runC]
    exact rev_seq rev_none (rev_seq (rev_call send_reverts) (rev_seq rev_local rev_nil))
  have hr := call_result (by rw [Prog.runC, Prog.runC, Prog.runC]; rfl) (fun _ _ => rfl) send_result h
  have p := transfer_paid h
  obtain ⟨tx, l, m⟩ := kept h rfl (W := []) rfl (by simp)
  have p : Paid (TEnv.get (.there (.there .here)) o.st.env) o.st.tx.msgSender o.st.tx.msgSender
      (o.st.locV _ (.there (.there (.there (.there .here))))) (o.st.locV _ (.there (.there (.there .here))))
      (o.st.storage = ·) := by
    rw [h3, ← tx, Dst, Wad, ← m .here, ← l (.there .here), ← l (.there (.there .here))] at p; exact p
  obtain ⟨c1, c2, c3, -⟩ := port_reads p
  clear h3 h l m tx
  read_fml
  exact ⟨hr, c1, c2, c3, other_reads p⟩

/-- The results, for one pin. -/
def results := And.intro @balance_after <| And.intro @balances_after <| And.intro fromReq_returns <|
  And.intro transferFrom_total <| And.intro sendReq_returns <| And.intro transfer_total <| And.intro @sum_checked <|
  And.intro transferFrom_valid <| And.intro transfer_valid @noFee_not_total
/--
info: 'Solidity.Examples.TotalSpecs.FeeOnTransfer.results' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms results
end Solidity.Examples.TotalSpecs.FeeOnTransfer
