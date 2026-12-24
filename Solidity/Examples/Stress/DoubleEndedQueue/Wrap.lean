import Solidity.Examples.Stress.DoubleEndedQueue.Contract
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers

/-!
# DoubleEndedQueue: closing goals with a wrapping `int128`

An `unchecked` `int128` sum is
`toInt((toUint(e) +% 1 +% 2^127) % 2^128 -% 2^127)`.  The leaf closer
(`Calculus/CloseScoped/Leaf.lean`) unfolds each of the six operations into a
case split, one inside the next, and runs out of recursion or heartbeats.
The lemmas here read each operation as one `%`, so the whole term is
`(e + 1 + 2^127) % 2^128 - 2^127`, which `omega` decides.  They are scoped:
only a file that opens this namespace uses them.

`deque_steps` is the closer's own one-update-at-a-time pass
(`CloseJ.peel`), which `sol_close_join_steps` runs only from two joined
updates on.  Nothing here adds a rule or a premise: the tactics build
ordinary proofs.
-/
namespace Solidity.Examples.Stress.DoubleEndedQueue
local instance : InContract := ⟨DoubleEndedQueue⟩
open scoped Scoped
open Semantics CloseS

open Semantics CloseS
theorem addW_folded (hp) (x y : Int) (h) :
    BinOp.evalNum .uint hp x y .addW h = some (uintOf ((x + y) % uintBound)) := by
  show PrimTy.uint.ofInt? _ = _
  rw [ofInt?_uint, if_pos]; simp only [uintBound]; omega
theorem subW_folded (hp) (x y : Int) (h) :
    BinOp.evalNum .uint hp x y .subW h = some (uintOf ((x - y) % uintBound)) := by
  show PrimTy.uint.ofInt? _ = _
  rw [ofInt?_uint, if_pos]; simp only [uintBound]; omega
theorem mod_folded (hp) (a : PrimTy.uint.Denote) (y : Int) (h) :
    BinOp.evalNum .uint hp a.1 y .mod h = if y = 0 then none else some (uintOf (a.1 % y)) := by
  have ha := uintRange a
  show (if y = 0 then none else some (Int.tmod a.1 y)).bind PrimTy.uint.ofInt? = _
  split
  · rfl
  · show PrimTy.uint.ofInt? _ = _
    have h0 := Int.emod_nonneg a.1 ‹¬y = 0›
    have h1 : a.1 % y ≤ a.1 := by
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le ha.1
      rw [hm]
      rcases Int.eq_nat_or_neg y with ⟨k, rfl | rfl⟩
      · exact_mod_cast Nat.mod_le m k
      · rw [Int.emod_neg]; exact_mod_cast Nat.mod_le m k
    rw [Int.tmod_eq_emod_of_nonneg ha.1, ofInt?_uint, if_pos (by simp only [uintBound]; omega)]
theorem toUint_folded (h) (a : PrimTy.int.Denote) :
    UnOp.evalT .toUint h a = some (uintOf (a.1 % uintBound)) := by
  show PrimTy.uint.ofInt? _ = _
  rw [ofInt?_uint, if_pos]; simp only [uintBound]; omega
theorem toInt_folded (h) (a : PrimTy.uint.Denote) :
    UnOp.evalT .toInt h a = some (intOf (if a.1 < intBound then a.1 else a.1 - uintBound)) := by
  have := uintRange a
  show PrimTy.int.ofInt? _ = _
  rw [ofInt?_int, if_pos]; simp only [uintBound, intBound]; split <;> omega
theorem mod256_mod128 (x : Int) :
    x % 115792089237316195423570985008687907853269984665640564039457584007913129639936 %
      340282366920938463463374607431768211456 = x % 340282366920938463463374607431768211456 := by omega
theorem signed128 (x : Int) :
    (if (x % 340282366920938463463374607431768211456 - 170141183460469231731687303715884105728) %
        115792089237316195423570985008687907853269984665640564039457584007913129639936 <
        57896044618658097711785492504343953926634992332820282019728792003956564819968
      then (x % 340282366920938463463374607431768211456 - 170141183460469231731687303715884105728) %
        115792089237316195423570985008687907853269984665640564039457584007913129639936
      else (x % 340282366920938463463374607431768211456 - 170141183460469231731687303715884105728) %
        115792089237316195423570985008687907853269984665640564039457584007913129639936 -
        115792089237316195423570985008687907853269984665640564039457584007913129639936) =
      x % 340282366920938463463374607431768211456 - 170141183460469231731687303715884105728 := by
  split <;> omega
theorem uintOf_mod256 (x : Int) : (uintOf (x %
    115792089237316195423570985008687907853269984665640564039457584007913129639936)).val = x %
    115792089237316195423570985008687907853269984665640564039457584007913129639936 :=
  uintOf_val (by simp only [uintBound]; omega)
theorem uintOf_mod128 (x : Int) : (uintOf (x % 340282366920938463463374607431768211456)).val =
    x % 340282366920938463463374607431768211456 :=
  uintOf_val (by simp only [uintBound]; omega)
theorem intOf_wrap128 (x : Int) : (intOf (x % 340282366920938463463374607431768211456 -
    170141183460469231731687303715884105728)).val = x % 340282366920938463463374607431768211456 -
    170141183460469231731687303715884105728 :=
  intOf_val (by simp only [intBound]; omega)

attribute [scoped close_rw_s ↓ high] addW_folded subW_folded mod_folded toUint_folded toInt_folded
attribute [scoped close_rw_s high] mod256_mod128 signed128 uintOf_mod256 uintOf_mod128
  intOf_wrap128 Int.emod_add_emod Int.emod_sub_emod Int.sub_emod_emod Int.add_emod_emod

open Lean Elab Tactic Meta in
/-- One update at a time (`CloseJ.peel`), then the postcondition read whole. -/
elab "deque_steps" : tactic => do
  evalTactic (← `(tactic| (sol_close_unwrap; intro σ)))
  let some (g, _, _) ← CloseJ.peel (← getMainGoal) {} #[] 0 | setGoals []; return
  setGoals [g]
  evalTactic (← `(tactic| sol_close_eval))
  let gs ← (← getGoals).mapM fun g => g.withContext do
    let junk ← (← getLCtx).foldlM (init := #[]) fun acc d => do
      let t ← instantiateMVars d.type
      let t := if t.isAppOfArity ``Eq 3 then t.getArg! 0 else t
      return if t.isAppOf ``Fml || t.isAppOf ``CloseS.Landed then acc.push d.fvarId else acc
    g.tryClearMany junk
  setGoals gs

/-- Two reads of `_data` agree where their keys are the same integer. -/
theorem slot_congr {st : Storage DoubleEndedQueue} {a b : PrimTy.int.Denote} (h : a.1 = b.1) :
    ((st.find ((SRef.ofRoot "_data" rfl).append (Path.key a Path.nil))).getD
      (SVal.prim PrimTy.uint.dflt)).view.val =
    ((st.find ((SRef.ofRoot "_data" rfl).append (Path.key b Path.nil))).getD
      (SVal.prim PrimTy.uint.dflt)).view.val := by
  rw [Subtype.ext h]

/-- The proof of an obligation with an `unchecked` int128 operation: the
standard walk (`sol_derive`, `sol_leaf`), then `deque_steps`, then `omega`,
`slot_congr` or the standard reads on each conjunct. -/
macro "deque_prove" : tactic => `(tactic| (
  sol_derive
  all_goals sol_leaf
  all_goals deque_steps
  all_goals (repeat' (first | intro _ | apply And.intro))
  all_goals try omega
  all_goals first
    | (apply slot_congr; simp only [CloseS.intOf_val', Semantics.intBound]; omega)
    | (sol_close_reads_all; done)
    | (sol_close_reads_all; omega)))

end Solidity.Examples.Stress.DoubleEndedQueue
