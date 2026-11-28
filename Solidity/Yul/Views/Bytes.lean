import Solidity.Yul.Layout.Shared.Vocabulary
/-!
# Physical byte operations

This is a view, not a second source state. Addresses are natural byte offsets;
`ValidRange` is required by future successful EVM steps (overflow/allocation
failure is not silently wrapped). Copies read a snapshot, including overlaps.
No allocation, gas, or memory size observation is defined here.
-/
