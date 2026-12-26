| `Yul/Views/Generic/CheckedWrite.lean` | One checked storage write with its account, slot, static and rollback laws. |
| `Yul/Views/Generic/Plan.lean` | Ownership plans over a `Traversal`: the shared preparation, following and batch laws, and the readback laws over an `OwnershipInterface`. |
| `Yul/Views/Generic/InventoryCodec.lean` | `InventoryCodec`: one decoder of heap objects as an explicit record; writeback, unchanged view, replay and owner preparation laws of every memory profile. |
| `Yul/Views/Generic/InventoryHistory.lean` | Chronological runs of supplied memory snapshots over any `InventoryCodec`: preserved facts, exact stopped suffix and replay. |
| `Yul/Views/Generic/Interface.lean` | `OwnershipInterface`: the record a storage family supplies, its live inventory as `finiteView`, and the read and writeback laws. |
| `Yul/Views/Generic/Traversal.lean` | One path list computed from the typed state and from a raw map, with the agreement laws a checked write needs. |
| `Yul/Views/InventorySequential.lean` | Sequential preparation over any `InventoryCodec`: refreshing after every write gives the one-snapshot result. |
