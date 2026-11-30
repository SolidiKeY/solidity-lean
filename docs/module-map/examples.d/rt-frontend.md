| `Examples/RedTeam/Frontend/QuotedInvariant.lean` | Executable witness of quoted loop-invariant constant substitution; typed admission controls and fixed-byte value inequality. |
| `Examples/RedTeam/Frontend/ConstantWrapViaIR.lean` | Witness: via IR solc decides a constant's overflow once for all uses; the import decides per use (`f()` fails, solc returns 44). |
| `Examples/RedTeam/Frontend/IndexedEmitLegacy.lean` | Witness: legacy solc evaluates an indexed event argument first; the import keeps source order (12 against 21). |
| `Examples/RedTeam/Frontend/NamedArgsViaIR.lean` | Witness: via IR solc evaluates named arguments as written; the import puts them in parameter order (123 against 231). |
| `Examples/RedTeam/Frontend/AttachedCallLegacy.lean` | Witness: legacy solc evaluates an attached library call's arguments before its receiver; the import runs the receiver first (12 against 21). |
| `Examples/RedTeam/Frontend/FallbackInvariant.lean` | Witness: a `fallback` that breaks the contract invariant gets no obligation; `get`'s specification is proved, and `get()` after the fallback fails its `assert`. |
| `Examples/RedTeam/Frontend/ForcedBalanceInvariant.lean` | Witness: an invariant `address(this).balance == 0` is assumed at entry and `get`'s specification proved; forced ether makes `get()` fail its `assert` under solc. |
