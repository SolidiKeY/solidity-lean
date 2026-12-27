import Solidity.Calculus.Close
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.TotalRecursion.Frames

/-!
# Euclid's algorithm, recursive, measured by its second argument

`gcd(a, b)` returns `a` where `b` is 0 and is `gcd(b, a % b)` otherwise.  Its
measure is `b`, at most 1000 by `requires`, so a call has more frames than its
measure has values below it and returns (`Goals.recursiveDecreases`).

A postcondition of `dl{ … }` reads neither `Nat.gcd` nor `%`, so `ensures` says it by
divisibility, `d` divides `n` being `d * (n / d) = n` (false at `d = 0`, where
`n / d` reverts): the words that divide `a` and `b` are those that divide the
result.  `gcd_total` and `gcd_divides` are diamonds; `gcd_runs` reads the first
one as `Nat.gcd` at a run that is `.ok`.  `same`, which calls itself with its
own arguments, has neither obligation (`same_refused`).

The source binds `a % b` to a local first: written in the call, it reads a
parameter bound before it, which the elaborator refuses (`Args.separated`),
as pinned below.
-/

namespace Solidity.Examples.TotalRecursion.Gcd

open Solidity.TotalRecursion

def Euclid : Contract := contract!{
  function gcd(uint a, uint b) returns (uint r) {
    if (b == 0) { return a; }
    uint c = a % b;
    return gcd(b, c);
  }
  function direct(uint a, uint b) returns (uint r) {
    if (b == 0) { return a; }
    return direct(b, a % b);
  }
  function same(uint a, uint b) returns (uint r) {
    if (b == 0) { return a; }
    return same(a, b);
  }
}

local instance : InContract := ⟨Euclid⟩

open scoped Scoped

/-- error: Solidity elaboration failed: direct: an argument reads a parameter -/
#guard_msgs in
example := sol{ uint z = direct(48, 36); }

/-! ## The arithmetic of the leaves -/

/-- One more than the largest word. -/
local notation "W" =>
  (115792089237316195423570985008687907853269984665640564039457584007913129639936 : Int)

/-- What a leaf evaluates `d * (n / d) = n` to, where `d` is not 0. -/
abbrev Divides (d n : Int) : Prop := ¬d = 0 →
  (0 ≤ n.tdiv d → n.tdiv d < W →
    (0 ≤ d * n.tdiv d → d * n.tdiv d < W → d * n.tdiv d = n) ∧
      ((0 ≤ d * n.tdiv d → ¬d * n.tdiv d < W) → False)) ∧
    ((0 ≤ n.tdiv d → ¬n.tdiv d < W) → False)

private theorem quot_iff {d n : Int} (hd : 0 ≤ d) (h0 : 0 ≤ n) (hn : n < W) (hz : ¬d = 0) :
    Divides d n ↔ d ∣ n := by
  have q0 : 0 ≤ n.tdiv d := Int.tdiv_nonneg h0 hd
  have qn : n.tdiv d < W := Int.lt_of_le_of_lt (Int.tdiv_le_self d h0) hn
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (h hz).1 q0 qn
    exact Classical.byContradiction fun hc => h2 fun a b => hc ⟨_, (h1 a b).symm⟩
  · intro h _
    rw [Int.mul_tdiv_cancel' h]
    exact ⟨fun _ _ => ⟨fun _ _ => rfl, fun h => h h0 hn⟩, fun h => h q0 qn⟩

/-- The common divisors of `a` and `b` are the divisors of `r`. -/
def Common (a b r : Int) : Prop := ∀ d, 0 < d → d < W → ((d ∣ a ∧ d ∣ b) ↔ d ∣ r)

/-- What a leaf evaluates `ensures` to. -/
abbrev Leaf (a b r : Int) : Prop := ∀ d : Int, 0 ≤ d → d < W →
  ((d = 0 → False) → Divides d a → (d = 0 → False) → Divides d b → (d = 0 → False) ∧ Divides d r) ∧
    ((d = 0 → False) → Divides d r →
      (d = 0 → False) ∧ Divides d a ∧ (d = 0 → False) ∧ Divides d b)

private theorem leaf_iff {a b r : Int} (ha0 : 0 ≤ a) (ha : a < W) (hb0 : 0 ≤ b) (hb : b < W)
    (hr0 : 0 ≤ r) (hr : r < W) : Leaf a b r ↔ Common a b r := by
  constructor
  · intro h d hd hw
    have hz : ¬d = 0 := by omega
    have hd := Int.le_of_lt hd
    have h := h d hd hw
    rw [quot_iff hd ha0 ha hz, quot_iff hd hb0 hb hz, quot_iff hd hr0 hr hz] at h
    exact ⟨fun k => (h.1 hz k.1 hz k.2).2, fun k => have k := (h.2 hz k).2; ⟨k.1, k.2.2⟩⟩
  · intro h d hd hw
    by_cases hz : d = 0
    · exact ⟨fun k => (k hz).elim, fun k => (k hz).elim⟩
    · have h := h d (by omega) hw
      rw [quot_iff hd ha0 ha hz, quot_iff hd hb0 hb hz, quot_iff hd hr0 hr hz]
      exact ⟨fun _ k _ l => ⟨hz, h.1 ⟨k, l⟩⟩, fun _ k => ⟨hz, (h.2 k).1, hz, (h.2 k).2⟩⟩

/-- **Euclid's step**: `(a, b)` and `(b, a % b)` have the same common divisors. -/
private theorem Common.step {a b r : Int} (h : Common b (a.tmod b) r) : Common a b r := by
  intro d hd hw
  rw [← h d hd hw]
  constructor
  · exact fun ⟨ha, hb⟩ => ⟨hb, Int.dvd_of_tmod_eq_zero (by
      rw [Int.tmod_tmod_of_dvd _ hb]; exact Int.tmod_eq_zero_of_dvd ha)⟩
  · exact fun ⟨hb, hc⟩ => ⟨Int.dvd_of_tmod_eq_zero (by
      rw [← Int.tmod_tmod_of_dvd _ hb]; exact Int.tmod_eq_zero_of_dvd hc), hb⟩

/-- Only 0 is a word that every word but 0 divides. -/
private theorem zero_of_dvd {x : Int} (h0 : 0 ≤ x) (hx : x < W) (h : ∀ d, 0 < d → d < W → d ∣ x) :
    x = 0 := by
  have h2 := h 2 (by decide) (by decide)
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h (x + 1) (by omega) (by omega)) (by omega)

/-- Such an `r` is 0 only where both numbers are. -/
private theorem Common.ne_zero {a b r : Int} (ha0 : 0 ≤ a) (ha : a < W) (hb0 : 0 ≤ b) (hb : b < W)
    (h : Common a b r) (hab : ¬(a = 0 ∧ b = 0)) : r ≠ 0 := by
  rintro rfl
  have hd := fun d h0 hw => (h d h0 hw).2 (Int.dvd_zero d)
  exact hab ⟨zero_of_dvd ha0 ha fun d h0 hw => (hd d h0 hw).1,
    zero_of_dvd hb0 hb fun d h0 hw => (hd d h0 hw).2⟩

/-- **Such a word is the greatest common divisor**, 0 for two zeros. -/
private theorem Common.eq_gcd {a b r : Int} (ha0 : 0 ≤ a) (ha : a < W) (hb0 : 0 ≤ b) (hb : b < W)
    (hr0 : 0 ≤ r) (hr : r < W) (h : Common a b r) : r.toNat = Nat.gcd a.toNat b.toNat := by
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    rw [zero_of_dvd hr0 hr fun d h0 hw => (h d h0 hw).1 ⟨Int.dvd_zero d, Int.dvd_zero d⟩]
    rfl
  have hz := h.ne_zero ha0 ha hb0 hb hab
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le ha0
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hb0
  obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hr0
  have hd := (h r (by omega) hr).2 (Int.dvd_refl _)
  have hp : 0 < Nat.gcd a b := Nat.gcd_pos_iff.2 (by omega)
  have hw : (Nat.gcd a b : Int) < W := by
    by_cases ha : a = 0
    · have := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right a b)
      omega
    · have := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left a b)
      omega
  exact Nat.dvd_antisymm
    (Nat.dvd_gcd (Int.natCast_dvd_natCast.1 hd.1) (Int.natCast_dvd_natCast.1 hd.2))
    (Int.natCast_dvd_natCast.1 ((h _ (by omega) hw).1
      ⟨Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left a b),
        Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right a b)⟩))

/-! ## The group -/

def gcdCall := sol{ uint a = 48; uint b = 36; uint z = gcd(a, b); }

/-- `gcd`, `measured_by b`. -/
def Gcd : RecGroup Euclid Unit 1 where
  ps _ := [.val .uint, .val .uint]
  rs _ := [.val .uint]
  body _ := rec_frame% gcdCall "gcd" ["gcd" ↦ ()]
  requires _ := cdlIn![uint a, uint b]{ b <= 1000 }
  ensures _ := cdlIn![uint a, uint b, old, oldNet, uint r]{
    ∀ uint d; ((d * (a / d) = a ∧ d * (b / d) = b) ↔ d * (r / d) = r) }
  measure _ := .cons (.simple (.local .here)) .nil
  bound := (1001, ())
  funs := [()]
  complete _ := List.mem_singleton.2 rfl

/-- What `requires` says of the state. -/
theorem gcd_box (σ : State Euclid [.val .uint, .val .uint]) (h : holds σ (Gcd.requires ())) :
    σ.env.1.1 ≤ 1000 :=
  of_decide_eq_true (Option.some.inj h)

/-- `gcd(b, a % b)` is at a smaller second argument, and keeps the common divisors. -/
theorem gcd_measured : Gcd.Measured fun _ => .pure where
  defined _ σ h :=
    have := gcd_box σ h
    ⟨_, rfl, show σ.env.1.1.toNat < 1001 by omega, trivial⟩
  frame _ d t r ih := by
    replace ih := ih ()
    dsimp only [Gcd, below, equals, Val.lower] at ih ⊢
    refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
    · apply FunContract.ofValidCtx [.user "b", .user "a"]
      at_literals sol_symex_rec
      case refine_1.h₂ =>
        rec_contract ih
        case pre => at_literals sol_symex; sol_close
        case post =>
          at_literals sol_symex
          sol_close_unwrap_th; intro σ; sol_close_eval
          intro a ha0 ha b hb0 hb _ _
          repeat intro _
          rename_i hz _ _ _
          refine ⟨hz, fun _ => ⟨?_, fun h => h (Int.tmod_nonneg _ ha0)
            (Int.lt_trans (Int.tmod_lt_of_pos a (by omega)) hb)⟩⟩
          intro hc0 hc
          repeat intro _
          rename_i ih' _ _ _ _ _ _ d hd0 hd
          exact (leaf_iff ha0 ha hb0 hb ‹_› ‹_›).2
            ((leaf_iff hb0 hb hc0 hc ‹_› ‹_›).1 ih').step d hd0 hd
      case refine_1.h₁.h₁ => sol_close
      case refine_1.h₁.h₂.h₁ => sol_close
      case refine_1.h₁.h₂.h₂ =>
        sol_close_unwrap_th; intro σ; sol_close_eval
        intro a ha0 ha b hb0 hb _ _
        repeat intro _
        rename_i d hd0 hd hz _
        have hb' : b = 0 := by assumption
        exact ⟨hz, (quot_iff hd0 hb0 hb hz).2 (hb' ▸ Int.dvd_zero d)⟩
    · have h := ih.2.1
      show ((((Prog.within .pure (t () ()) && true) && true) && true)) = true
      rw [h]; rfl
  unbounded _ d s t h := by
    dsimp only [Gcd] at h ⊢
    unbounded h

/-- The source's call runs the group's body, `recDepth` frames deep. -/
theorem gcd_callBody (D : Nat) : Gcd.callBody D () = fun _ => recUnroll Prog.recBase
    (fun n t => Gcd.body () (fun _ => n) (fun _ => t)) D := rfl

/-- The arguments `a` and `b` of `z = gcd(a, b);`. -/
def gcdArgs : Args Euclid [.val .uint, .val .uint, .val .uint] [.val .uint, .val .uint] :=
  (Args.nil.snoc .uint (.fresh "se" 1) (.simple (.local (.there (.there .here))))).snoc .uint
    (.fresh "se" 2) (.simple (.local (.there .here)))

example : gcdCall = .cons (.declLocal .uint (.user "a") (some (.simple (.lit 48 rfl))))
    (.cons (.declLocal .uint (.user "b") (some (.simple (.lit 36 rfl))))
      (.cons (.declLocal .uint (.user "z") none)
        (.cons (.callRec "gcd" recDepth gcdArgs (.val .uint (.fresh "se" 3) (some .here))
          (Gcd.callBody recDepth ())) .nil))) := by rw [gcd_callBody]; rfl

/-- The second argument is at most 1000: a call has more frames. -/
theorem gcd_weight (σ : State Euclid [.val .uint, .val .uint]) (h : holds σ (Gcd.requires ())) :
    holds σ (Gcd.requires ()) ∧ weight Gcd.bound (Gcd.rank () σ) < recDepth := by
  refine ⟨h, ?_⟩
  have := gcd_box σ h
  show σ.env.1.1.toNat * 1 + 0 < 1024
  omega

/-! ## At the diamond -/

/-- At the diamond, the words that divide `z` after `z = gcd(a, b);` are the common
divisors of `a` and `b` (`gcd_runs`: the run is `.ok`). -/
theorem gcd_total : ⊨ᶠ dl!{ ∀ uint a; ∀ uint b; ∀ uint z; (b <= 1000 → ⟨ z = gcd(a, b); ⟩
    (∀ uint d; ((d * (a / d) = a ∧ d * (b / d) = b) ↔ d * (z / d) = z))) } := by
  have h := gcd_measured.contract () recDepth gcd_weight
  rw [gcd_callBody] at h
  rec_contract h
  case pre => sol_symex; sol_close
  case post =>
    sol_symex
    sol_close_unwrap_th; intro σ; sol_close_eval
    repeat intro _
    rename_i hr _ _ d hd0 hd
    exact hr d hd0 hd

/-- At the diamond, `z` divides both arguments after `z = gcd(a, b);`, unless both
are 0 (`gcd_runs`: the run is `.ok`). -/
theorem gcd_divides : ⊨ᶠ dl!{ b <= 1000 → (a != 0 ∨ b != 0) → ⟨ z = gcd(a, b); ⟩
    (z * (a / z) = a ∧ z * (b / z) = b) } := by
  have h := gcd_measured.contract () recDepth gcd_weight
  rw [gcd_callBody] at h
  rec_contract h
  case pre => sol_symex; sol_close
  case post =>
    sol_symex
    sol_close_unwrap_th; intro σ; sol_close_eval
    intro _ _ _ a ha0 ha b hb0 hb _ hab
    repeat intro _
    rename_i r hr0 hr h _ _
    have hz := ((leaf_iff ha0 ha hb0 hb hr0 hr).1 h).ne_zero ha0 ha hb0 hb
      fun k => hab k.1 k.2
    exact (h r hr0 hr).2 hz ((quot_iff hr0 hr0 hr hz).2 (Int.dvd_refl r))

/-! ## As `Nat.gcd` -/

/-- `d * (x / d) = x` in a state, where `d * (x / d)` may revert. -/
private theorem quot_eval {d : Int} (x : PrimTy.uint.Denote) (hd : 0 ≤ d) (_ : d < W) :
    ((((if d = 0 then none else some (x.val.tdiv d)).bind PrimTy.uint.ofInt?).bind fun b =>
      if 0 ≤ d * b.val ∧ d * b.val < W then some (CloseS.uintOf (d * b.val)) else none) =
      some x) ↔ d ≠ 0 ∧ d ∣ x.val := by
  have hx : 0 ≤ x.val ∧ x.val < W := of_decide_eq_true x.2
  by_cases hz : d = 0
  · simp only [hz, if_true, Option.bind_none, reduceCtorEq, ne_eq, not_true_eq_false, false_and]
  have hq : 0 ≤ x.val.tdiv d ∧ x.val.tdiv d < W :=
    ⟨Int.tdiv_nonneg hx.1 hd, Int.lt_of_le_of_lt (Int.tdiv_le_self d hx.1) hx.2⟩
  have hi : PrimTy.uint.ofInt? (x.val.tdiv d) = some ⟨_, decide_eq_true hq⟩ :=
    dif_pos (decide_eq_true hq)
  simp only [hz, if_false, Option.bind_some, hi, ne_eq, not_false_eq_true, true_and]
  constructor
  · intro h
    split at h
    · rename_i hm
      have := congrArg Subtype.val (Option.some.inj h)
      rw [CloseS.uintOf_val hm] at this
      exact ⟨_, this.symm⟩
    · cases h
  · intro h
    have e := Int.mul_tdiv_cancel' h
    simp only [e, hx, and_self, if_true]
    exact congrArg some (Subtype.ext (CloseS.uintOf_val hx))

/-- `gcd_total`'s postcondition in a state. -/
def isGcd : Fml Euclid [.val .uint, .val .uint, .val .uint] := cdlIn![uint a, uint b, uint z]{
  ∀ uint d; ((d * (a / d) = a ∧ d * (b / d) = b) ↔ d * (z / d) = z) }

private theorem isGcd_common (τ : State Euclid [.val .uint, .val .uint, .val .uint])
    (h : holds τ isGcd) : Common τ.env.2.2.1.1 τ.env.2.1.1 τ.env.1.1 := by
  revert h
  unfold isGcd
  sol_close_eval
  intro h d hd hw
  have hd' := Int.le_of_lt hd
  have h := h d hd' hw
  rw [quot_eval _ hd' hw, quot_eval _ hd' hw, quot_eval _ hd' hw] at h
  have hz : d ≠ 0 := by omega
  exact ⟨fun k => (h.1 ⟨hz, k.1⟩ ⟨hz, k.2⟩).2, fun k => ⟨(h.2 ⟨hz, k⟩).1.2, (h.2 ⟨hz, k⟩).2.2⟩⟩

/-- **The greatest common divisor**: the source's `z = gcd(a, b);` runs to `.ok`
in every state with `b` at most 1000, and leaves `Nat.gcd a b` in `z` (0 for two
zeros). -/
theorem gcd_runs (σ : State Euclid [.val .uint, .val .uint, .val .uint])
    (h : σ.env.2.1.1 ≤ 1000) :
    ∃ o, Stmt.run σ (.callRec "gcd" recDepth gcdArgs
      (.val .uint (.fresh "se" 3) (some .here)) (Gcd.callBody recDepth ())) = .ok o ∧
      o.st.env.1.1.toNat = Nat.gcd σ.env.2.2.1.1.toNat σ.env.2.1.1.toNat := by
  have hr : holds (σ.withEnv (show TEnv Euclid σ.H [.val .uint, .val .uint] from
      (σ.env.2.1, σ.env.2.2.1, ()))) (Gcd.requires ()) := congrArg some (decide_eq_true h)
  obtain ⟨_, _, _, ho⟩ := (recursive_decreases _ _ _ Gcd).1 (.inr ⟨_, gcd_measured⟩) () recDepth
    _ _ "gcd" gcdArgs (.val .uint (.fresh "se" 3) (some .here)) σ _ rfl hr (gcd_weight _ hr).2
  obtain ⟨o, ho, ha, hb⟩ : ∃ o, Stmt.run σ (.callRec "gcd" recDepth gcdArgs
      (.val .uint (.fresh "se" 3) (some .here)) (Gcd.callBody recDepth ())) = .ok o ∧
      o.st.env.2.2.1.1 = σ.env.2.2.1.1 ∧ o.st.env.2.1.1 = σ.env.2.1.1 := ⟨_, ho, rfl, rfl⟩
  refine ⟨o, ho, ?_⟩
  have ht : Modality.diamond.afterRunTR (holds · isGcd) (Prog.runFrames σ (.cons (.callRec "gcd" recDepth gcdArgs
      (.val .uint (.fresh "se" 3) (some .here)) (Gcd.callBody recDepth ())) .nil) .nil) := by
    rw [gcd_callBody]
    exact gcd_total (σ.withEnv ()) σ.env.2.2.1 σ.env.2.1 σ.env.1 (congrArg some (decide_eq_true h))
  unfold Prog.runFrames at ht
  rw [Prog.run_cons_ok ho] at ht
  have hc := isGcd_common o.st ht.1
  rw [ha, hb] at hc
  have bd : ∀ x : PrimTy.uint.Denote, 0 ≤ x.val ∧ x.val < W := fun x => of_decide_eq_true x.2
  exact hc.eq_gcd (bd _).1 (bd _).2 (bd _).1 (bd _).2 (bd _).1 (bd _).2

/-! ## The control: unchanged arguments -/

def sameCall := sol{ uint z = same(1, 1); }

/-- `same`, `measured_by m`, for any `m` and any bound; `requires` is `gcd`'s. -/
def Same {k : Nat} (m : LoopMetrics Euclid [.val .uint, .val .uint] k)
    (b : LoopMetrics.NatTuple k) : RecGroup Euclid Unit k where
  ps _ := [.val .uint, .val .uint]
  rs _ := [.val .uint]
  body _ := rec_frame% sameCall "same" ["same" ↦ ()]
  requires _ := cdlIn![uint a, uint b]{ b <= 1000 }
  ensures _ := cdlIn![uint a, uint b, old, oldNet, uint r]{ true }
  measure _ := m
  bound := b
  funs := [()]
  complete _ := List.mem_singleton.2 rfl

variable {k : Nat} (m : LoopMetrics Euclid [.val .uint, .val .uint] k) (b : LoopMetrics.NatTuple k)

/-- The source's call runs the group's body, `recDepth` frames deep. -/
theorem same_callBody (D : Nat) : (Same m b).callBody D () = fun _ => recUnroll Prog.recBase
    (fun n t => (Same m b).body () (fun _ => n) (fun _ => t)) D := rfl

example : sameCall = .cons (.declLocal .uint (.user "z") none)
    (.cons (.callRec "same" recDepth
      ((Args.nil.snoc .uint (.fresh "se" 1) (.simple (.lit 1 rfl))).snoc .uint (.fresh "se" 2)
        (.simple (.lit 1 rfl)))
      (.val .uint (.fresh "se" 3) (some .here)) ((Same m b).callBody recDepth ())) .nil) := by
  rw [same_callBody]; rfl

/-- Entered where the second argument is 1, `same` ends at no depth. -/
theorem same_never (D : Nat) :
    RecContract (ps := [.val .uint, .val .uint]) (rs := [.val .uint]) .pure
      ((Same m b).callBody D () ()) cdlIn![uint a, uint b]{ b == 1 } (.not .tt) .box := by
  change RecContract (ps := [.val .uint, .val .uint]) (rs := [.val .uint]) .pure
    (recUnroll Prog.recBase
      (fun n (t : Unit → Prog Euclid [.val .uint, .val .uint, .val .uint]
        [.val .uint, .val .uint, .val .uint]) =>
        (Same m b).body () (fun _ => n) (fun _ => t)) D) _ _ .box
  apply RecContract.unroll
  intro n t ih
  dsimp only [Same]
  refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
  · apply FunContract.ofValidCtx [.user "b", .user "a"]
    sol_symex_rec
    case h₁ => sol_close
    case h₂ =>
      rec_contract ih
      case pre => sol_symex; sol_close
      case post => sol_symex; sol_close
  · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
    rfl

/-- **No measure**: `same` has neither obligation. -/
theorem same_refused : ¬ (Same m b).Decreases ∧ ∀ μ, ¬ (Same m b).Measured μ :=
  (Same m b).refused (i := ()) (Γ := []) (.val .uint (.user "r") none)
    (((State.init Euclid).push (t := .val .uint) (⟨1, rfl⟩ : PrimTy.uint.Denote)).push
      (t := .val .uint) (⟨1, rfl⟩ : PrimTy.uint.Denote))
    rfl (req := cdlIn![uint a, uint b]{ b == 1 }) rfl (same_never m b)

/-- info: 'Solidity.Examples.TotalRecursion.Gcd.gcd_measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gcd_measured

/-- info: 'Solidity.Examples.TotalRecursion.Gcd.gcd_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gcd_total

/-- info: 'Solidity.Examples.TotalRecursion.Gcd.gcd_divides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gcd_divides

/-- info: 'Solidity.Examples.TotalRecursion.Gcd.gcd_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gcd_runs

/-- info: 'Solidity.Examples.TotalRecursion.Gcd.same_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms same_refused

end Solidity.Examples.TotalRecursion.Gcd
