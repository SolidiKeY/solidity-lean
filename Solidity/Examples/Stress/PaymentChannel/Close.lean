import Solidity.Examples.Stress.PaymentChannel.Paths

/-!
# The payment channel: `withdraw` and `close`

Both check a voucher, book it and pay; `close` pays twice, and keeps the refund
for later when the sender refuses it.  Payments are read without callbacks
(`PaymentChannel.lean`, "Reading").  About four minutes to check.
-/

namespace Solidity.Examples.Stress.PaymentChannel
local instance : InContract := ⟨PaymentChannel⟩
open scoped Scoped
set_option Elab.async false

/-- `withdraw`: a completed call is the recipient's, on an open channel, with a
voucher above `withdrawn` and within the deposit; the recipient receives the
difference, and in storage only `withdrawn` changes.  False if the recipient
re-enters while it is paid. -/
path_theorem withdraw_spec 25 : spec!{ withdraw }

/-- `close`: a completed call is the recipient's, on an open channel; the
recipient receives what the voucher still owes, the sender the rest, or that
rest is `pendingRefund`. -/
path_theorem close_spec 25 : spec!{ close }

/-- info: 'Solidity.Examples.Stress.PaymentChannel.withdraw_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms withdraw_spec
/-- info: 'Solidity.Examples.Stress.PaymentChannel.close_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms close_spec

end Solidity.Examples.Stress.PaymentChannel
