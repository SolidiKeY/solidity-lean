import Solidity.Examples.Stress.HashedTimelock

/-!
# What stops the automation on `HashedTimelock`

Each refusal of the frontend, and each clause the closers leave, pinned on the
smallest program that shows it, next to the nearest statement that holds.
-/

namespace Solidity.Examples.Stress.HashedTimelock.Blockers

open scoped Scoped

section Timelock

local instance : InContract := ⟨HashedTimelock⟩

/-! ## Around `open` and `claim`

**The inline encoding.** `abi.encode` and `abi.encodePacked` are lowered to
one shift and one memory write a byte, so a hash of six words is most of `open`.
The walk of `open` runs out of recursion depth here, and out of heartbeats with
more depth or with `sol_prove`. -/

/-- The size of the program a formula runs, called bodies counted. -/
def size {Γ : Ctx} : Fml HashedTimelock Γ → Nat
  | .modal _ P _ _ => P.size
  | _ => 0

example : size cdlIn![uint id]{ [ refund(id); ] true } = 100 := by decide +kernel
example : size cdlIn![uint id, uint p]{ [ claim(id, p); ] true } = 789 := by decide +kernel
example : size cdlIn![uint r, uint h, uint d, uint i]{ [ i = «open»(r, h, d); ] true } = 3054 := by
  decide +kernel

/--
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
example : ⊨ᶠ dl!{ [ i = «open»(r, h, d); ] true } := by sol_symex

/-! **A call that allocates has no contract rule.** `useContractC_of_valid`
asks that the body be `Prog.within` its mutability; `hashOf` builds the byte
string it hashes. -/

/-- The body of the first call. -/
def callee {Γ : Ctx} : Fml HashedTimelock Γ → (Δ Δ' : Ctx) × Prog HashedTimelock Δ Δ'
  | .modal _ (.cons (.call _ _ _ body) _) _ _ => ⟨_, _, body⟩
  | _ => ⟨[], [], .nil⟩

example : Prog.within .view (callee cdlIn![uint p, uint r]{ [ r = hashOf(p); ] true }).2.2 =
    false := by decide +kernel

/-! **`bytes32` in a clause.** The model's `bytes32` is a `uint`, but a
quantifier and a formula's local must say `uint`; so do the frames in
`HashedTimelock.sol`. -/

/-- error: a quantifier ranges over uint, int, bool or address, not bytes32 -/
#guard_msgs in
def Quantified : Contract := contract!{
  mapping(bytes32 => uint256) m;
  ensures \forall bytes32 k; m[k] == \old(m[k]);
  function f() public { }
}

/-! **A struct result has no `spec!`**, so `getSwap` has none. -/

/--
error: Solidity elaboration failed: getSwap returns a reference (Swap): a call's value is a value type
-/
#guard_msgs in
example : Prop := ⊢ spec!{ getSwap }

end Timelock

/-! ## On contracts of their own

**A payment after an arithmetic write.** `net(msg.sender)` going down by the
amount is what `refund` and `claim` are for. The closers prove it after a plain
write and leave it after `total -= s.n`; `sol_auto` too, after a minute. -/

namespace Pay

def Till : Contract := contract!{
  struct S { address owner; uint256 n; }
  mapping(uint256 => S) m;
  uint256 total;
  function plain(uint256 id) public {
    S storage s = m[id];
    require(msg.sender == s.owner);
    total = 0;
    (bool ok, ) = s.owner.call{value: s.n}("");
    require(ok);
  }
  function counted(uint256 id) public {
    S storage s = m[id];
    require(msg.sender == s.owner);
    unchecked { total -= s.n; }
    (bool ok, ) = s.owner.call{value: s.n}("");
    require(ok);
  }
}

local instance : InContract := ⟨Till⟩

theorem plain_pays : ⊨ᶠ dl!{ v = find(storage, m[id].n) → { oldNet := net } [ plain(id); ]
    (¬ msg.sender = this → net(msg.sender) = net(oldNet, msg.sender) - v) } := by
  sol_auto

example : True := by
  fail_if_success
    have : ⊨ᶠ dl!{ v = find(storage, m[id].n) → { oldNet := net } [ counted(id); ]
        (¬ msg.sender = this → net(msg.sender) = net(oldNet, msg.sender) - v) } := by
      sol_prove
      done
  trivial

end Pay

/-! **A deadline read through its negation.** After `if (now < d) revert`,
`sol_prove` closes `!(now < d)` and leaves `now >= d`, which `sol_auto` closes
here but not in `refund`; the clause in `HashedTimelock.sol` is the first. -/

namespace Late

def Late : Contract := contract!{
  uint256 d;
  ensures !(block.timestamp < \old(d));
  function f() public { if (block.timestamp < d) { revert(); } }
  ensures block.timestamp >= \old(d);
  function g() public { if (block.timestamp < d) { revert(); } }
}

local instance : InContract := ⟨Late⟩

theorem f_spec : ⊢ spec!{ f } := by sol_prove

theorem g_spec : ⊢ spec!{ g } := by
  fail_if_success (sol_prove; done)
  sol_auto

end Late

end Solidity.Examples.Stress.HashedTimelock.Blockers
