import Solidity.Examples.Stress.NftMarketplace.Contract
import Solidity.Examples.Stress.NftMarketplace.Clauses

/-!
# What stops the automation on `NftMarketplace`

Each refusal and each open clause on the smallest program that shows it, with what holds instead.
`sol_within` caps the failures, so that they are cheap to check; its twin passes under the same cap.
-/

namespace Solidity.Examples.Stress.NftMarketplace.Blockers
open scoped Scoped

/-! **The value of an interface call** is taken in a `try` clause only. This refuses `list`. -/
section
def Holder : Contract := contract!{
  uint256 n;
  function f(address c, uint256 id) public {
    if (IERC721(c).ownerOf(id) != msg.sender) { revert(); }
  }
  function g(address c, uint256 id) public {
    try IERC721(c).ownerOf(id) returns (address h) { if (h != msg.sender) { revert(); } }
    catch { revert(); }
  }
}
local instance : InContract := ⟨Holder⟩
/-- error: Solidity elaboration failed: IERC721(se1).ownerOf(…): the callee is not a function value -/
#guard_msgs in example : Prop := ⊨ᶠ dl!{ [ f(c, id); ] true }
example : ⊨ᶠ dl!{ [ g(c, id); ] true } := by sol_auto
end

/-! **Six credits.** Each `+=` reads the storage before it twice, and the leaf doubles. Past
`Seq.closeSize` no closer takes it, though the clause is a frame. This stops `buy`'s credits (9 and 11
below) and clauses of `acceptOffer` that only say a variable is kept. -/
section
def Many : Contract := contract!{
  mapping(address => uint256) owed;
  uint256 next;
  function five(address x, address y, address z, address w, address u, uint256 a) public {
    owed[x] += a; owed[y] += a; owed[z] += a; owed[w] += a; owed[u] += a;
  }
  function six(address x, address y, address z, address w, address u, address v, uint256 a) public {
    owed[x] += a; owed[y] += a; owed[z] += a; owed[w] += a; owed[u] += a; owed[v] += a;
  }
}
local instance : InContract := ⟨Many⟩
example : ⊨ᶠ dl!{ { old := storage } [ five(x, y, z, w, u, a); ]
    find(storage, next) = find(old, next) } := by sol_prove
/-- error: sol_decide: the leaf is past the closer's bounds (`Seq.closeSize` nodes, `Seq.stackSize` storage updates; `concreteSize`, `concreteDepth` for a concrete history) -/
#guard_msgs in
example : ⊨ᶠ dl!{ { old := storage } [ six(x, y, z, w, u, v, a); ]
    find(storage, next) = find(old, next) } := by
  sol_prove
  sol_leaf
  sol_decide
end
section
local instance : InContract := ⟨NftMarketplaceTry⟩
/-- error: sol_decide: the leaf is past the closer's bounds (`Seq.closeSize` nodes, `Seq.stackSize` storage updates; `concreteSize`, `concreteDepth` for a concrete history) -/
#guard_msgs in
example : ⊨ᶠ unbooked% (clauses% 9 9 spec!{ buy }) := by
  sol_prove
  all_goals sol_leaf
  all_goals sol_decide
/-- error: sol_decide: the leaf is past the closer's bounds (`Seq.closeSize` nodes, `Seq.stackSize` storage updates; `concreteSize`, `concreteDepth` for a concrete history) -/
#guard_msgs in
example : ⊨ᶠ unbooked% (clauses% 11 11 spec!{ buy }) := by
  sol_prove
  all_goals sol_leaf
  all_goals sol_decide
/-- error: sol_decide: the leaf is past the closer's bounds (`Seq.closeSize` nodes, `Seq.stackSize` storage updates; `concreteSize`, `concreteDepth` for a concrete history) -/
#guard_msgs in
example : ⊨ᶠ dl!{ { old := storage } [ acceptOffer(id); ]
    find(storage, nextOfferId) = find(old, nextOfferId) } := by
  sol_prove
  sol_leaf
  sol_decide
end

/-! **The frame of a nested mapping's entry**, `¬(k1 = x ∧ k2 = k) → …`: closed from each of
`¬k1 = x` and `¬k2 = k`, not from the two together. -/
section
def Cells : Contract := contract!{
  struct S { address a; uint256 b; }
  mapping(address => mapping(uint256 => S)) m;
  assignable m[x][k];
  function clear(address x, uint256 k) public { delete m[x][k]; }
}
local instance : InContract := ⟨Cells⟩
/-- error: sol_within: failed, or past 15000000 heartbeats -/
#guard_msgs in example : ⊨ᶠ spec!{ clear } := by sol_within 15000 (sol_auto)
clauses_theorem clear_spec 9 : spec!{ clear }
end

/-! **The entry of a `payable` function** books the payment in `net` and the balance, **`>` with the
clock** and **an unchecked `k + 1`**: each alone takes a small function out of reach. -/
section
def Till : Contract := contract!{
  struct S { address a; address c; uint256 t; uint256 n; uint256 e; }
  mapping(uint256 => S) m;
  uint256 next;
  ensures m[k].n == n && m[k].a == msg.sender;
  function put(uint256 k, address c, uint256 t, uint256 n, uint256 e) public {
    m[k] = S(msg.sender, c, t, n, e);
  }
  ensures m[k].n == msg.value && m[k].a == msg.sender;
  function pay(uint256 k, address c, uint256 t, uint256 e) public payable {
    m[k] = S(msg.sender, c, t, msg.value, e);
  }
  ensures m[k].n == n && e > block.timestamp;
  function late(uint256 k, address c, uint256 t, uint256 n, uint256 e) public {
    if (e <= block.timestamp) { revert(); }
    m[k] = S(msg.sender, c, t, n, e);
  }
  ensures k != 115792089237316195423570985008687907853269984665640564039457584007913129639935 -> next == k + 1;
  function count(uint256 k) public {
    unchecked { next = k + 1; }
    m[k] = S(msg.sender, msg.sender, k, k, k);
  }
}
local instance : InContract := ⟨Till⟩
example : ⊨ᶠ spec!{ put } := by sol_within 15000 (sol_auto)
/-- error: sol_within: failed, or past 15000000 heartbeats -/
#guard_msgs in example : ⊨ᶠ spec!{ pay } := by sol_within 15000 (sol_auto)
example : ⊨ᶠ unbooked% spec!{ pay } := by sol_within 15000 (sol_auto)
/-- error: sol_within: failed, or past 15000000 heartbeats -/
#guard_msgs in example : ⊨ᶠ spec!{ late } := by sol_within 15000 (sol_auto)
clauses_theorem late_spec 9 : spec!{ late }
/-- error: sol_within: failed, or past 15000000 heartbeats -/
#guard_msgs in example : ⊨ᶠ spec!{ count } := by sol_within 15000 (sol_auto)
clauses_theorem count_spec 9 : spec!{ count }
end

/-! **What a box does not say.** That a call commits: a function that always reverts meets every
specification. That the token moved: after the call the caller's storage is as before, whatever the
token did, and no formula names the token's. -/
section
def Calls : Contract := contract!{
  uint256 n;
  function never() public { revert(); }
  function move(address c, address u, uint256 id) public {
    try IERC721(c).transferFrom(msg.sender, u, id) { } catch { revert(); }
  }
}
local instance : InContract := ⟨Calls⟩
example : ⊨ᶠ dl!{ [ never(); ] false } := by sol_auto
example : ⊨ᶠ dl!{ { old := storage } [ move(c, u, id); ] find(storage, n) = find(old, n) } := by sol_auto
end

end Solidity.Examples.Stress.NftMarketplace.Blockers
