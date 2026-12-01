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

At the rewritten array or resumed `abi.decode` tuple, discharge the premise
about the inner `elabStmtPWith` using the Stmt arm's non-slice dispatch proof
at that exact statement. This is not a call to the original `rc.elabStmtP`
field, and does not ask for a synthetic self-callback rank decrease. The
actual `rc.elabStmtsP pre` invocation remains an external real site. Its
continuation premise is guarded by the whole opening/prelude prefix's `Out`,
so a refused opening or prelude needs no resumed-arm agreement.
