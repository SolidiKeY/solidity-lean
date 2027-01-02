import Solidity.Examples.Stress.HashedTimelock.Settled

/-!
# Runs that settle a swap

The theorems of `Settled.lean` are about successful calls; two of these five runs
are such calls, with the real `open` and its hashes evaluated by the kernel. The
runs are also the only check here that `claim` wants the right preimage.
-/

namespace Solidity.Examples.Stress.HashedTimelock.SettledRuns

local instance : InContract := ⟨HashedTimelock⟩
open Runs Settled

/-- The transaction of user `1` at the time `now`, with `value`. -/
def tx (now value : PrimTy.uint.Denote) : TTx :=
  { selfAddress := ⟨9, rfl⟩, msgSender := ⟨1, rfl⟩, msgValue := value, timestamp := now }

/-- User `1` locks 5 wei at time 100, for themselves, under the hash of `7` and
for a day. The final state has the swap's id innermost. -/
def locked := Prog.run { State.init HashedTimelock with
    net := [(⟨1, rfl⟩, 5)], selfBalance := ⟨5, rfl⟩, tx := tx ⟨100, rfl⟩ ⟨5, rfl⟩ }
  sol{ bytes32 h = hashOf(7); bytes32 id = «open»(msg.sender, h, block.timestamp + 86400); }

/-- `P` with the locked swap's id and the word `p`, at the time `now`. -/
def after (P : Call) (now p : PrimTy.uint.Denote) : Bool :=
  match locked with
  | .error _ => false
  | .ok o =>
    let σ : State HashedTimelock Params := { State.init HashedTimelock with
      storage := o.st.storage, env := (true, p, o.st.env.1, ()), net := o.st.net,
      selfBalance := o.st.selfBalance, tx := tx now ⟨0, rfl⟩ }
    (P.run σ).toBool

/-- On this swap, whose deadline is 86500: at 200 `claim` succeeds with 7 and fails
with 8; at 86500 `claim` with 7 fails and `refund` succeeds; at 86499 `refund`
fails. Sender and recipient are the same user, so who may settle is not tested. -/
theorem settling_runs :
    [after claim ⟨200, rfl⟩ ⟨7, rfl⟩, after claim ⟨200, rfl⟩ ⟨8, rfl⟩,
      after claim ⟨86500, rfl⟩ ⟨7, rfl⟩, after refund ⟨86500, rfl⟩ ⟨0, rfl⟩,
      after refund ⟨86499, rfl⟩ ⟨0, rfl⟩] = [true, false, false, true, false] := by
  decide +kernel

end Solidity.Examples.Stress.HashedTimelock.SettledRuns
