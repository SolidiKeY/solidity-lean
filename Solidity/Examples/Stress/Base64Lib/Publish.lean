import Solidity.Examples.Stress.Base64Lib.Codec

/-!
# `Base64Lib`: `publish`

Its reverts, on zero-filled inputs of every length and from every state; for
the input `"f"`, its effect and its success; one concrete run with the stored
text. For arbitrary bytes nothing is proved of a call that returns: `spec!{ publish }`
elaborates, but its proof stops at the loop of `encode`.
-/

namespace Solidity.Examples.Stress.Base64Lib
local instance publishContract : InContract := ⟨Base64Lib⟩
open scoped Scoped

/-- While paused, `publish` reverts, whatever the length (of zero bytes). -/
theorem publish_paused : ⊢ dl!{ paused = true →
    [ bytes memory d = new bytes(k); uint256 id = publish(d); ] false } := by sol_prove

/-- Above the limit, `publish` reverts (zero bytes). -/
theorem publish_tooLong : ⊢ dl!{ k > maxInput →
    [ bytes memory d = new bytes(k); uint256 id = publish(d); ] false } := by sol_prove

/-- `publish("f")` from any state, if it returns: the next id, its author, the owner kept. -/
theorem publish_one : ⊢ dl!{ { old := storage }
    [ bytes memory d = "f"; uint256 id = publish(d); ]
    (id = find(old, count) ∧ count = id + 1 ∧ authorOf[id] = msg.sender ∧
      owner = find(old, owner)) } := by sol_prove

/-- The limit and the flag are kept, and the text stored has four characters. -/
theorem publish_keeps : ⊢ dl!{ { old := storage } [ bytes memory d = "f"; uint256 id = publish(d); ]
    (maxInput = find(old, maxInput) ∧ paused = find(old, paused)) } := by sol_prove
theorem publish_length : ⊢ dl!{ [ bytes memory d = "f"; uint256 id = publish(d); ]
    texts[id].length = 4 } := by sol_prove

/-- It returns when not paused, within the limit, and while `count` can grow. -/
theorem publish_succeeds : ⊢ dl!{ paused = false → maxInput >= 1 →
    count < 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
    ⟨ bytes memory d = "f"; uint256 id = publish(d); ⟩ count = id + 1 } := by sol_prove

/-- `publish("foo")` after `setMaxInput(3)` stores `"Zm9v"` under id 0. -/
theorem publish_stores : (Prog.run (State.init Base64Lib) sol[Base64Lib]{
  setMaxInput(3); bytes memory d = "foo"; uint256 id = publish(d);
  assert(id == 0); assert(count == 1); bytes memory s = bytes(textOf(id));
  bytes memory x = "Zm9v"; assert(s.length == 4);
  /// @custom:key unwind 9
  for (uint i = 0; i < 4; i++) { assert(s[i] == x[i]); }
}).isOk = true := by
  apply isOk_of_runF 8
  decide +kernel

/-- info: 'Solidity.Examples.Stress.Base64Lib.publish_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms publish_one

end Solidity.Examples.Stress.Base64Lib
