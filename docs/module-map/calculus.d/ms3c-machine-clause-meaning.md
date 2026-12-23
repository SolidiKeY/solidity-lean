| `MachineSpec/ClauseMeaning.lean` | An accepted machine's clauses read in a world: `At` is the variable's value (`at_iff`), a list of states one of them (`sat_isIn`), a state fact's invariant the fact in each of its states (`sat_fact`); the goal's `machineTranslation`. |
| `MachineSpec/ClauseMeaning/Range.lean` | `sat_isIn` needs its compile premise: an enum past the `uint` range. |
| `MachineSpec/ClauseMeaning/Call.lean` | The clause of a function that holds in a call's final state moves the machine (`moves_of_callClause`); the constructor's puts it in an initial state. |
| `MachineSpec/ClauseMeaning/Agree.lean` | Terms that compile and read the same in two states that agree on the persistent storage, the address and some locals (`Good`), one lemma for each kind of term. |
| `MachineSpec/ClauseMeaning/Terms.lean` | A value that names no transient variable and no transaction field is compiled to such terms (`term_good`). |
