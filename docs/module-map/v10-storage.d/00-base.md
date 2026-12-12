# V10 storage operations

| Modules | Purpose |
|---|---|
| `Backend/StorageOps/*` | Runtime storage graph copy, clear and pop equal to `Value.overlay`, with prefix and path commutation. See [V10](../feature-work/roadmap-v10-storage-operations.md). |
| `Lowering/StorageOps/*` | Source storage-operation laws and clients above the core, independent of the whole pipeline. |
| Other `Backend/StorageOps/*.lean`, `*Controls.lean` | Lifecycles, snapshots, cycles, fixed/nested targets; inhabited fixtures and counterexamples. |
