# Executable bytecode selection
| Module | Role |
|---|---|
| `Backend/Selection/*` | Selection, frame, structured-control and composition certificates for executable bytecode. See [executable bytecode selection](../feature-work/executable-bytecode-selection.md). |
| `Backend/FailurePaths/{BooleanReturn,BooleanReturnControls,Controls,Interface,Parametric,ParametricControls,Premises,ReasonCodec,ReasonCodecControls,Returns,Statements,Transient*,WorldUnwind}` | Failure-path predicates over indexed source statements and their compiled failure encodings. See [g38-failure-paths](../feature-work/g38-failure-paths.md). |
| `Bridge/SolidityBridge/AccessBridge/{Interface,MemoryCharged,MemoryControls,MemoryInterface,MemoryLoad,MemoryLoadControls,MemoryLoadInterface}` | Bounded checkpoint; typed scope and retained premises are in the module. |
| `Bridge/SolidityBridge/AccessBridge/HostWriteControls.lean` | Bounded checkpoint; typed scope and retained obligations are stated in the module. |
| `Backend/CalldataPackets/RawUint/{Controls,Execution}` | Bounded checkpoint; typed scope and retained obligations are stated in the module. |
| `Backend/AbiEntry/{Bool*,BytesGate,BytesGateInterface,CalldataWord,CalldataWordInterface,Core*,Dispatch*,EntryRoutes,EntryRoutes*,Getter*,Head*,Length*,Offset*,Payable*,RawTail*,Selector*,Short*,Signed*,Single*,Size*,Source*,Special*,Tail*,UInt*,Unsigned*,Value*,WordCarrier*,WordGate,WordGate*}` | ABI-entry checkpoints: calldata decoding and dispatch; scope and retained obligations are stated in each module. |
| `Backend/Executable/{CreationFreshness,CreationFreshnessControls,CreationLinkIdentity,CreationLinkIdentityControls,CreationReturnProducer,CreationReturnProducerControls}` | Bounded checkpoint; typed scope and retained obligations are stated in the module. |
| `Backend/Executable/CreationReturnPartition.lean` | Complete byte observations of actual finite constructor RETURN. |
| `Backend/Executable/CreationReturnPartitionControls.lean` | Actual constructor return with all three byte classes and adjacent regions. |
| `Bridge/SolidityBridge/RoadmapV15/P10/StackSelectionAgreement.lean` | Published one-based IR DUP/SWAP and POP certificates composed with charged fetched execution and separate complete frames. |
| `Bridge/SolidityBridge/RoadmapV15/P10/StackSelectionControls.lean` | Every-depth DUP/SWAP and arbitrary-tail POP clients, populated whole-State expectations, ordered observations and index/resource negatives. |


| `Bridge/SolidityBridge/ExternalEvm/TryPanicOperational.lean` | Operational adapter for the proof-only normalization. |
| `Bridge/SolidityBridge/ExternalEvm/TryPanicRelative.lean` | Relative closure over explicit missing P1/P3 producers. |
| `Bridge/SolidityBridge/ExternalEvm/TryPanicSourcePadding.lean` | Consumers of the published logical padding supplier. |
| `Bridge/SolidityBridge/ExternalEvm/TryPanicSourceScanner.lean` | Original-runtime consumers of the published bounded scanner. |
| `Bridge/SolidityBridge/AccessBridge/Calldata.lean` | Actual CALLDATALOAD payload and charged execution over the existing pinned state/driver, reusing its decoder, byte readers and padding. |
| `Bridge/SolidityBridge/AccessBridge/ByteWorldInterface.lean` | Paired-load consumer signature over exact P6 byte-world producer and initial native image; no concrete producer. |
| `Bridge/SolidityBridge/AccessBridge/ByteWorldLoad.lean` | Conditional transport from initial word/byte images to intrinsic load, byte program and pinned MLOAD serialization. |
| `Bridge/SolidityBridge/AccessBridge/ByteWorldLoadControls.lean` | Inhabited all-word/pipeline images, saved-tail conditional use, literal refusal and resource-domain controls. |
| `Bridge/SolidityBridge/AccessBridge/ByteWorldNumericInterface.lean` | Additive numeric paired-load signature retaining all producer and initial-image premises. |
| `Bridge/SolidityBridge/AccessBridge/ByteWorldNumeric.lean` | Existing word serializer/reader identity and exact numeric paired-load consequence, reusing the original transport. |
| `Bridge/SolidityBridge/AccessBridge/MemoryLoadExtentInterface.lean` | Additive exact MLOAD active-word and P6 touch post-image iff signatures. |
| `Bridge/SolidityBridge/AccessBridge/MemoryLoadExtent.lean` | All-offset native extent arithmetic and exact post-image boundary reusing published P6 touch. |
| `Bridge/SolidityBridge/AccessBridge/MemoryLoadExtentControls.lean` | Inhabited either-pipeline images, crossed-word expansion and aligned word-fit endpoint refusal. |
| `Bridge/SolidityBridge/AccessBridge/MemoryLoadExecutionInterface.lean` | Additive fetched charged-load/P6 payload and post-image linkage, retaining all existing access failures and budgets. |
| `Bridge/SolidityBridge/AccessBridge/MemoryLoadExecution.lean` | Derives the actual charged load, saved tail, exact raw-byte value and P6 touch post-image iff from initial images and the real gate. |
| `Bridge/SolidityBridge/AccessBridge/AbiWordInterface.lean` | Native semantic-word and all-kind numeric validation/rejection contracts, retaining charged-load failures and budgets. |
| `Bridge/SolidityBridge/AccessBridge/AbiWord.lean` | Actual native load to indexed decoder and existing validator agreement without an assumed decoded word. |
| `Bridge/SolidityBridge/AccessBridge/AbiWordControls.lean` | Prefixed/unaligned fetched word, validation/refusal, padding/large-offset and distinct zero-fuel controls. |
| `Bridge/SolidityBridge/AccessBridge/HeadSizeInterface.lean` | Fetched charged native calldata extent to numeric short-head consumer signature. |
| `Bridge/SolidityBridge/AccessBridge/HeadSize.lean` | Published P10 fetched extent and whole-State/X transport consumed by the existing numeric head-check compiler. |
| `Bridge/SolidityBridge/AccessBridge/HeadSizeControls.lean` | Inhabited charged native execution, protected state, short input and word-size wraparound limitation controls. |
| `Bridge/SolidityBridge/AccessBridge/MemorySizeExecutionInterface.lean` | Fetched charged MSIZE/P6 image-preserving execution and continuation contract. |
| `Bridge/SolidityBridge/AccessBridge/MemorySizeExecution.lean` | Initial-image-derived MSIZE value, complete saved stack and preserved post-image, reusing P10 execution. |
| `Bridge/SolidityBridge/AccessBridge/MemorySizeExecutionControls.lean` | Either-pipeline inhabited execution, arbitrary reserved capacity, wrong-active and short-fuel controls. |
| `Bridge/SolidityBridge/AccessBridge/EmptyCopyInterface.lean` | Arbitrary-offset zero-length CALLDATACOPY charged execution contract retaining inherited failures. |
| `Bridge/SolidityBridge/AccessBridge/EmptyCopy.lean` | Actual zero-copy identity, zero expansion/three-gas execution, continuation and preserved P6 empty-touch image. |
| `Bridge/SolidityBridge/AccessBridge/EmptyCopyControls.lean` | Host-gap/maximal offset, protected dirty memory, either-pipeline image and gas/fuel refusal controls. |
| `Backend/AbiEntry/CoreJoin/Shared.lean` | Existing represented join proof shared independently of selector/decoder imports. |
