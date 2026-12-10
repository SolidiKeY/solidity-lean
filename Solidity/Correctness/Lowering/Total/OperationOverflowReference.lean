import Solidity.Correctness.Lowering.Total.OperationOverflowReference.RelatedMemoryWrites
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.RelatedMemoryReads
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapRepresentation
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.MemoryWriteCorrespondence
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.DataRepresentation
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.MemoryWrites
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.MemoryElements
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StatePrimitives
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.RememberedRhs
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Outcomes
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.History
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StateCore
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.LocalFrames
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapSpaces
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Rollback
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StorageUpdates
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapUpdates
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.ReadViews
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Aggregates
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.ValueConversions
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Operations
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Writes
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Values
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Locals
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Returns
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Literals

/-!
# Operation overflow reference: unfrozen candidate

The complete interface proposal and remaining obligations are preserved in
`docs/operation-overflow-reference.md`. This root re-exports checked experimental
carrier, local, return, literal/integer-cast and original-operation helpers, plus write-receipt data with their original
`Candidate` names. It does not deliver H8208/H8221/H8637, approve decoder adoption,
or close `Solidity.Goals.lowerLoopsCorrect`. Complete staged execution and its
universal correspondence laws remain unfinished.
-/
