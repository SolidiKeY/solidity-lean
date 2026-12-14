| `Goals/LoweringDiagram.lean` | The `Shrink.Lowering` simulation-diagram vocabulary (`Diagram`, `CallerBound`, `productionNames`, …) that `loweringBySimulation` is stated over; no goal. |
| `Goals/LoweringSim.lean` | `loweringBySimulation`: the lowering shrink goal, open (one simulation diagram over the actual production lowering on t0's fragment; the session lift is stated separately in `Goals/LoweringSession.lean`). |
| `Examples/Goals/{LoweringSim,YulLayoutView,YulLayoutPilot}.lean` | One pinned `#roadmap_goal` open check per shrink goal; `Examples/Goals/Shrink.lean` imports the three. |
