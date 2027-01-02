import Solidity.Calculus.MemContract
import Solidity.Examples.Stress.HashedTimelock

/-!
# What stops the automation on `HashedTimelock`

Refusals of the frontend and clauses the closers leave, on small programs, with
the nearest statement that holds where there is one. An `example` or a
`#guard_msgs` checks each, but for the remarks marked *not checked*.
-/

namespace Solidity.Examples.Stress.HashedTimelock.Blockers

open scoped Scoped

section Timelock

local instance : InContract := ⟨HashedTimelock⟩

/-! ## Around `open` and `claim`

**The inline encoding.** `abi.encode` and `abi.encodePacked` are lowered to
one shift and one memory write a byte, so `open`, which
hashes six words, is a long program.
The walk of `open` runs out of recursion depth. (*Not checked*: with more depth,
and in `sol_prove`, it ran out of heartbeats, and so did `sol_prove` on `claim`.) -/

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

/-! **A value-returning call that allocates has no contract rule.** (A memory
return has `useContractM_of_valid`.) `useContractC_of_valid`
asks that the body be `Prog.within` a mutability, and not even
`nonpayable` admits this one: `hashOf` builds the byte
string it hashes. `holds_callGrown` in `GrownCall.lean` is a rule whose side
conditions it meets. -/

/-- The body of the first call. -/
def callee {Γ : Ctx} : Fml HashedTimelock Γ → (Δ Δ' : Ctx) × Prog HashedTimelock Δ Δ'
  | .modal _ (.cons (.call _ _ _ body) _) _ _ => ⟨_, _, body⟩
  | _ => ⟨[], [], .nil⟩

example : Prog.within .nonpayable (callee cdlIn![uint p, uint r]{ [ r = hashOf(p); ] true }).2.2 =
    false := by decide +kernel

example : let body := (callee cdlIn![uint p, uint r]{ [ r = hashOf(p); ] true }).2.2
    (body.asserts, body.withinW .view, writesRets 1 body) = (false, true, true) := by
  decide +kernel

/-! **`bytes32` in a clause.** The model's `bytes32` is a `uint`, but a
clause's quantifier cannot say `bytes32`; the frames in `HashedTimelock.sol` say
`uint`. -/

/-- error: a quantifier ranges over uint, int, bool or address, not bytes32 -/
#guard_msgs in
def Quantified : Contract := contract!{
  mapping(bytes32 => uint256) m;
  ensures \forall bytes32 k; m[k] == \old(m[k]);
  function f() public { }
}

/-! **A hash in a clause.** The clause grammar has no hash, so `claim` cannot
say `hashlock == sha256(abi.encodePacked(preimage))`; a program can. -/

/-- The parser's answer to the command `s`. -/
def parse (s : String) : Lean.CoreM String := do
  match Lean.Parser.runParserCategory (← Lean.getEnv) `command s with
  | .ok _ => return "parsed"
  | .error e => return e

/-- info: "<input>:1:58: expected ';'" -/
#guard_msgs in
#eval parse "example : Contract := contract!{ bytes32 h; ensures sha256(abi.encode(p)) == h; \
  function f(bytes32 p) public { } }"

/-- info: "parsed" -/
#guard_msgs in
#eval parse "example : Contract := contract!{ bytes32 h; ensures p == h; \
  function f(bytes32 p) public { require(sha256(abi.encode(p)) == h); } }"

/-! **A struct result has no `spec!`**, so `getSwap` has none. -/

/--
error: Solidity elaboration failed: getSwap returns a reference (Swap): a call's value is a value type
-/
#guard_msgs in
example : Prop := ⊢ spec!{ getSwap }

end Timelock

/-! ## On contracts of their own

**A payment after an arithmetic write.** `net(msg.sender)` going down by the
amount is what `refund` and `claim` are for. `sol_auto` proves it after a plain
write; `sol_prove` leaves it after `total -= s.n`. (*Not checked*: `sol_auto`
leaves the same goal, after a minute.) -/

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

/--
error: unsolved goals
case leaf1
⊢ dl{ ∀ uint id, ∀ uint v, v = find(storage, m[id].n), { oldNet := net }, { se1 := id }, { sp2 := m[se1] },
    { se5 := find(storage, sp2.owner) }, { se4 := msg.sender == se5 }, se4 = true, { se7 := find(storage, total) },
    { se8 := find(storage, sp2.n) }, { se6 := se7 -% se8 }, { storage := save(storage, total, se6) }, { se3 := false },
    { se9 := find(storage, sp2.owner) }, { se10 := find(storage, sp2.n) }, { pay(se9,se10) ‖ se3 := true }, se3 = true,
    ¬msg.sender = this ⟹ net(msg.sender) = net(oldNet, msg.sender) - v }
-/
#guard_msgs in
example : ⊨ᶠ dl!{ v = find(storage, m[id].n) → { oldNet := net } [ counted(id); ]
    (¬ msg.sender = this → net(msg.sender) = net(oldNet, msg.sender) - v) } := by
  sol_prove

end Pay

/-! **A named result inside `\old`** is not in scope there, so `open` says its
id was free by a quantifier over an equal one. -/

namespace Named

def Named : Contract := contract!{
  mapping(uint256 => uint256) m;
  ensures \old(m[id]) == 0;
  function f() public returns (uint256 id) { id = 1; require(m[id] == 0); }
}

local instance : InContract := ⟨Named⟩

/-- error: Solidity elaboration failed: unknown name id -/
#guard_msgs in
example : Prop := ⊢ spec!{ f }

end Named

/-! **A deadline read through its negation.** After `if (now < d) revert`,
`sol_prove` closes `!(now < d)` and leaves `now >= d`, which `sol_auto` closes
here. The clause in `HashedTimelock.sol` is the first. (*Not checked*: on
`refund`, `sol_auto` left `now >= d` too.) -/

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
