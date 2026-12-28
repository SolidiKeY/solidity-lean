| `GhostSpec/Data.lean` | Ghost fields, ghost locals and ghost assignments of a contract as declaration data, the position of each line in a raw body, and the errors a translation gives. |
| `GhostSpec/Expr.lean` | Ghost expressions: names resolved, runtime reads kept for the elaborator, then typed at the ghost types of `Calculus/GhostState/`. |
| `GhostSpec/Place.lean` | Ghost lines placed in an elaborated program along the outline of the same body with markers; what `Prog.place` returns erases to that program. |
| `GhostSpec/Translate.lean` | `translate` and `translateFun`: the checks, and the annotated program of a block or of a function's call. |
| `GhostSpec/Erase.lean` | An accepted translation erases to the elaborator's program (`erase_translate`), so a property without ghost variables carries over (`holds_translate`). |
