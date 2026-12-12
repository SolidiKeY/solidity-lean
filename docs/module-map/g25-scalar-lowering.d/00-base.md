# Scalar lowering preparation

| Module | What it defines |
|---|---|
| `Backend/Scalar/*` | Scalar lowering: numeric semantics of Backend instructions, value relation and operation certificates. |

| Preparation module | Purpose |
|---|---|
| `Backend/Environment/{ByteConstants,Composition,CompositionChecks,Crypto,CryptoChecks,Frames,Metadata,MetadataChecks,Namespace,Observations,ObservationsChecks}` | Environment opcode selection, stack semantics and address truncation, with witnesses and controls. |
