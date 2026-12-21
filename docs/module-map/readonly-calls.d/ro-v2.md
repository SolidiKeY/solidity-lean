| `Lowering/Readonly/SourceDispatchInterfaceV2.lean` | Reachable three-way dispatch selection and total classification, with frozen V1 unchanged. |
| `Lowering/Readonly/SourceDispatchInterfaceV2Controls.lean` | Actual branch witnesses, empty-selection refusals and migrated V2 history controls. |
| `Lowering/Readonly/SourceAllHistoriesV2.lean` | Versioned mutual Source history induction through reachable V2 dispatch. |
| `Backend/Passes/SourceCallBytes.lean` | Byte round trip `wordBytes (bytesWord c) = c`, padded input cells, `PUSH`/`MSTORE` stores and `readBytes_stores` (the call window reads the input). |
