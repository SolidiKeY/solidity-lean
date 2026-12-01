| `Correctness/Elab/HoistArithmeticCongruence.lean` | Whole-run unary and ordinary binary agreement after exact source folding; binary coverage reuses power and short-circuit agreement. |
| `Examples/ElabTotal/HoistArithmeticCongruence.lean` | Unary and ordinary binary callback isolation, plus the empty pure folded-numeral result. |

Unary agreement requires `.ok (.unop op a)` and agreement at `hoist a`.
Ordinary binary agreement requires `.ok (.binop op a b)`, `op != .pow`, and
`op.shortCircuits = false`, then agreement at `hoistBinop op a b`.
The fallthrough theorem also permits power when the exact outer guard
`op == .pow && (sc.selfFrame || sc.retainFailureData) && !sc.unchecked && sc.overflow.isNone`
is false, or when the unsigned test
`(intTyOf C Γ a).all (fun (p, _) => p == .uint)` is false at every reached context.
The whole-binary theorem retains power's scope, overflow and unsigned-type
guards via the landed power proof, including its binary fallback, and uses the
landed short-circuit proof for `and`/`or`. Narrow capture remains production
code, preserving refusal and the empty pure result. These are rank-independent
callback agreements; V3 decreases, the remaining Hoist cases and final stability
remain separate obligations of the pending stability arm.
