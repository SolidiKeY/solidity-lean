| `Correctness/Elab/StmtClosureCongruence.lean` | Whole-run agreement for the exact closed statement slice prefixes: synthesized array base, fresh opened tuple assignment and tuple declaration. |
| `Examples/ElabTotal/StmtClosureCongruence.lean` | Slice refusal and untouched direct-self callback checks, without a rank or knot equation. |

The `w1t-knot-stable` Stmt arm can use
`elabStmtPClosedWith_sliceBase_agree`,
`elabStmtPClosedWith_sliceAssign_agree`, and
`elabStmtPClosedWith_sliceDecl_agree` in `Solidity.ElabAgree`.
Their `Out` premises refer to the actual base hoist/context prefix or actual
fresh opening/prelude prefix; the resumed argument is exactly `sliceViewName`
applied to the opened base, offset and length. The array premise uses
`rawTyW_array` at the synthesized element type and width path.

These exports compare both production closure layers, including refusal and
all returned states. They establish no rank decrease or knot stability.
External real-site rank obligations, statement-1 closure and non-slice dispatch
remain with that arm. `elabStmtPClosedWith_self_agree` separately erases an
arbitrary original direct self callback using the production independence theorem.
