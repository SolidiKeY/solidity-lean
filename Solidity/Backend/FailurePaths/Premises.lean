import Solidity.Backend.FailurePaths.Interface
import Solidity.Backend.InternalFlow.RuntimeFrameInterfaceV1
import Solidity.Backend.Transient.TypedSource
import Solidity.Backend.MemoryOps.PhysicalByteJournal

/-!
# Explicit G38 producer boundaries

These are signatures, not assumed instances. General ABI error encoding belongs
to G41; internal frame transport belongs to the P1 runtime-frame work;
resource/exhaustion classification belongs to VY5 H16; physical transient
rollback belongs to VY4 P7. The authorized P7 relay is consumed by
TransientUnwind for its supported empty-failure case; general payload transport
still requires a producer. Unavailable ABI and frame implementations are not imported.
-/
namespace Solidity.Backend.FailurePaths.Premises
open Source

/-- G41 must relate its bytes to the actual upstream encoder, including all
source state effects. This signature does not supply selector correspondence. -/
def EncodingAt {E : Source.Env} {types : List STy} (frame : Fr) (fuel : Nat)
    (values : RVals E.layout types) (initial reached : St E) (payload : Roadmap.Bytes) : Prop :=
  (encodeVals frame fuel false values : EM E [] _).run (Source.L0 E, initial) =
    (.ok payload, (Source.L0 E, reached))


end Solidity.Backend.FailurePaths.Premises
