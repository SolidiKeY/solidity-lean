| `PredicateSpec/Data.lean` | Named predicates and their calls as declaration data around `SpecExpr`, and the errors a translation gives. |
| `PredicateSpec/Translate.lean` | The translation of clauses and predicate declarations to `Calculus/SpecPredicates/`, callees first, with every refusal. |
| `PredicateSpec/Meaning.lean` | A translated call means its unfolded body under the translated arguments, and a clause without calls what it does today. |
| `PredicateSpec/Accepted.lean` | Accepted declarations: each body is its declaration translated with all the predicates, a call means that body, and no predicate calls itself. |
| `PredicateSpec/Labels.lean` | Clauses as claims over labels, the obligation of a labelled program with a readable refusal, and the entry label is `\old`. |
