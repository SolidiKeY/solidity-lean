| `Examples/Stress/ClonesFactory.lean` | Stress test: an EIP-1167 factory with CREATE2 (solc import); the accepted functions of the unchanged contract proved, but the address prediction. |
| `Examples/Stress/ClonesFactory/Source.lean` | Its two imports, the refused functions pinned, and what the second contract replaces. |
| `Examples/Stress/ClonesFactory/Deterministic.lean` | `cloneDeterministic` and `_deploy` for an arbitrary CREATE2 result. |
| `Examples/Stress/ClonesFactory/Clone.lean` | `clone` for an arbitrary CREATE result. |
| `Examples/Stress/ClonesFactory/Initialize.lean` | `cloneAndInitialize`, and the guards of a one-element `cloneBatch`. |
| `Examples/Stress/ClonesFactory/Salt.lean` | A used salt is rejected and stays used; the batch loop is open. |
| `Examples/Stress/ClonesFactory/Address.lean` | The predicted address is the one the CREATE2 step enters; the source function compared by running it. |
| `Examples/Stress/ClonesFactory/Blockers.lean` | Minimal reproductions of the refusals and open leaves, each with a weaker statement that holds where there is one. |
