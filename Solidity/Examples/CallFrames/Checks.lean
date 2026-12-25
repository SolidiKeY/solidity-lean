import Solidity.Calculus.CallFrames.Notation
import Solidity.Calculus.WalkSyntax
import Solidity.Calculus.Close
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Tools.Counterexample

/-!
# Location sets, checked and refused

One small contract: its `assignable` and `reads` locations written with
`locs![…]`, callees checked against them and refused, and the claim of a
refused `assignable` refuted.
-/

namespace Solidity.Examples.CallFrames.Checks

open Solidity.CallFrames

/-- `credit` writes one entry, `creditAll` also `total`, `record` also an
entry of `log`; `quote` reads. -/
def Bank : Contract := contract!{
  struct Mark { uint seen; }
  uint total;
  uint fee;
  uint[] log;
  mapping(address => uint) balances;
  mapping(bool => Mark) marks;
  function credit(address to, uint v) { balances[to] = v; }
  function creditAll(address to, uint v) { balances[to] = v; total = v; }
  function record(address to, uint i, uint v) { balances[to] = v; log[i] = v; }
  function quote(address a) returns (uint) { return balances[a] + fee; }
}

local instance : InContract := ⟨Bank⟩

open scoped Scoped

/-! ## Writing and printing -/

/-- info: "balances[to], total, balances[*], balances[msg.sender]" -/
#guard_msgs in
#eval LocSet.str [.user "v", .user "to"]
  locs![address to, uint v | balances[to], total, balances[*], balances[msg.sender]]

/-- info: "xs[1], log[msg.value], log[block.timestamp], balances[address(this)], marks[true].seen" -/
#guard_msgs in
#eval LocSet.str [.user "xs"] locs![uint[] storage xs | xs[(1)], log[msg.value],
  log[block.timestamp], balances[address(this)], marks[true].seen]

/-- error: a key is a local, a literal or a value of the environment, not who -/
#guard_msgs in
#check locs![address to | balances[who]]

/-- error: unknown state variable supply -/
#guard_msgs in
#check locs![address to | supply]

/-- error: a key of another type is expected here -/
#guard_msgs in
#check locs![bool b | balances[b]]

/-- error: no member unseen here -/
#guard_msgs in
#check locs![bool b | marks[b].unseen]

/-- error: indexing something that is not a mapping or an array -/
#guard_msgs in
#check locs![address to | total[to]]

/-! ## `assignable` -/

/-- `credit` writes only `balances[to]`. -/
theorem credit_assigns : assigns (rs := []) locs![address to, uint v | balances[to]]
    (callee% (dl!{ [ credit(a, 4); ] true })) = true := by rfl

/-- `creditAll` is refused at `balances[to]`: it writes `total`. -/
theorem creditAll_refused : assigns (rs := []) locs![address to, uint v | balances[to]]
    (callee% (dl!{ [ creditAll(a, 4); ] true })) = false := by rfl

/--
error: core_contract_frame: the callee is not checked against its frame locs![address to, uint v | balances[to]]
-/
#guard_msgs in
example : ⊨ᶠ dl!{ total == 0 → [ creditAll(to, 4); ] total == 0 } := by
  core_contract_frame locs![address to, uint v | balances[to]]
    keep (total) cdlIn![uint a, uint v]{ true } cdlIn![uint a, uint v, old, oldNet]{ true }

/-- What the refused frame would prove is false: `creditAll(to, 4);` leaves
`total` at `4`. -/
theorem creditAll_refuted : ¬ (⊨ᶠ dl!{ total == 0 → [ creditAll(to, 4); ] total == 0 }) := by
  sol_refute

/-- With `total` in the frame `creditAll` is checked, and `total` is no
longer a location to keep. -/
theorem creditAll_assigns : assigns (rs := []) locs![address to, uint v | balances[to], total]
    (callee% (dl!{ [ creditAll(a, 4); ] true })) = true := by rfl

/-- error: core_contract_frame: a location no key parts from the frame, or not a word or an array -/
#guard_msgs in
example : ⊨ᶠ dl!{ total == 0 → [ creditAll(to, 4); ] total == 0 } := by
  core_contract_frame locs![address to, uint v | balances[to], total]
    keep (total) cdlIn![uint a, uint v]{ true } cdlIn![uint a, uint v, old, oldNet]{ true }

/-! ## `reads` -/

/-- `quote` reads `balances[a]` and `fee`. -/
theorem quote_reads : reads (rs := [.val .uint]) locs![address a | balances[a], fee]
    (callee% (dl!{ [ r = quote(a); ] true })) = true := by rfl

/-- `quote` is refused at `balances[a]` alone: it reads `fee`. -/
theorem quote_refused : reads (rs := [.val .uint]) locs![address a | balances[a]]
    (callee% (dl!{ [ r = quote(a); ] true })) = false := by rfl

/-- A write of `total` is apart from what `quote` reads; one of `balances[*]`
is not. -/
theorem total_apart :
    LocSet.disjoint locs![address a | total] locs![address a | balances[a], fee] = true ∧
    LocSet.disjoint locs![address a | balances[*]] locs![address a | balances[a], fee] = false :=
  ⟨rfl, rfl⟩

/-- `quote(a)` runs the same, returning the same, after any change of `total`
alone. -/
theorem quote_same {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') (hm : ret.noMem = true)
    (σ : State Bank [.val .uint]) {st : Storage Bank}
    (h : FramedBy (LocSet.shapes σ locs![address a | total]) σ.storage st) :
    Prog.run ((ret.enterT σ).st.withStorage st) (callee% (dl!{ [ r = quote(a); ] true })) =
      (Prog.run (ret.enterT σ).st (callee% (dl!{ [ r = quote(a); ] true }))).map (swap st) :=
  (reads_framed quote_reads hm σ (LocSet.disjoint_sound total_apart.1 σ) h).2

/-! ## The goals, as they print -/

/--
trace: ⊢ ⊨ᶠ
    dl{
      ∀ uint i;
        ∀ uint to;
          ∀ uint c;
            (¬c = to ∧ find(storage, balances[c]) = 5 ∧ log.length = 2) →
              { se1 := to }
                { se2 := i }
                  { se3 := 4 }
                    { old := storage ‖ oldNet := net }
                      { havoc }
                        (((¬c = se1 → find(storage, balances[c]) = find(old, balances[c])) ∧
                                log.length = find(old, log.length)) →
                            true → find(storage, balances[c]) = 5 ∧ log.length = 2) }
-/
#guard_msgs in
/-- The goal "post" assumes the kept locations under the keys' conditions; an
entry written keeps its array's length. -/
theorem post_prints : ⊨ᶠ dl!{ c != to ∧ balances[c] == 5 ∧ log.length == 2 →
    [ record(to, i, 4); ] balances[c] == 5 && log.length == 2 } := by
  core_contract_frame locs![address to, uint i, uint v | balances[to], log[i]]
    keep (balances[c], log) cdlIn![uint a, uint j, uint v]{ true }
    cdlIn![uint a, uint j, uint v, old, oldNet]{ true }
  case hc => sol_symex; sol_close
  case pre => sol_symex; sol_close
  case post =>
    sol_symex
    trace_state
    sol_close

/-! ## A call in a branch -/

/-- The call is in one branch of an `if`; `total` is kept over it. -/
theorem branch_keeps : ⊨ᶠ dl!{ total == 0 →
    [ if (fee == 0) { credit(to, 4); } else { fee = 1; }; ] total == 0 } := by
  iterate 7 sol_step
  core_contract_split
  · core_contract_frame locs![address to, uint v | balances[to]]
      keep (total) cdlIn![uint a, uint v]{ true } cdlIn![uint a, uint v, old, oldNet]{ true }
    case hc => sol_symex; sol_close
    case pre => sol_symex; sol_close
    case post => sol_symex; sol_close
  · sol_symex
    sol_close

end Solidity.Examples.CallFrames.Checks
