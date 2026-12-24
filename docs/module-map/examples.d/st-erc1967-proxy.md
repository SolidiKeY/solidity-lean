| `Examples/Stress/ERC1967Proxy.lean` | Stress test: an ERC-1967 proxy with a UUPS upgrade through `solc_import`; what is imported unchanged, and the specs and revert conditions of a model with the slots as state variables. |
| `Examples/Stress/ERC1967Proxy/UpgradeToAndCall.lean` | `upgradeToAndCall` of that model: the parts proved, and pins of what `sol_auto` does not close. |
| `Examples/Stress/ERC1967Proxy/ContractWide.lean` | Only the admin changes the implementation, over runs of every external function; the original's layout avoids the ERC-1967 slots. |
| `Examples/Stress/ERC1967Proxy/Limits.lean` | The constructs and specs of the proxy that the frontend refuses, one minimal checked refusal each. |
