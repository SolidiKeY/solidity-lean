import Solidity.Frontend.Problems
import Solidity.Calculus.Surface

/-!
# solkey's `taclets/Loops.sol`, imported from solc's AST

The fixture is `tests/migration/solkey-taclets/ast/Loops.ast.json`, written by
`scripts/solc-ast.mjs` from the taclets snapshot
(`tests/migration/solkey-taclets/solkey`, solkey `664dd69818`); the script
rewrites the hash below.  The contract is named after its file.  The import is
`testing`, which keeps the `@custom:key` clauses of a specified function, so
`spec[N]{f}` states its obligation (`Solidity/Goals/SolkeyTaclets.lean`).
-/

solc_import "../../../tests/migration/solkey-taclets/ast/Loops.ast.json" hash 0x7f585059a282a03d as Solkey.Taclets.Loops testing

/-! What the import made of each function: an unsupported one has no program
and no obligation, with the reason. -/

/--
info: 55 functions (19 diamond, 26 box, 0 skip, 1 specified, 9 internal): 48 elaborated, 0 skipped, 0 excluded, 7 unsupported
unsupported invariantConditionSideEffect: Loops.sol:206: i++ < 3: a loop's condition needs a statement before it (an effect, a call, a cast, a narrow operation or a constructor), and is evaluated again each iteration
unsupported invariantConditionStorageSideEffect: Loops.sol:215: ++total < 3: a loop's condition needs a statement before it (an effect, a call, a cast, a narrow operation or a constructor), and is evaluated again each iteration
unsupported unprovableInvariantConditionSideEffect: Loops.sol:224: i++ < 3: a loop's condition needs a statement before it (an effect, a call, a cast, a narrow operation or a constructor), and is evaluated again each iteration
unsupported unprovableInvariantConditionStorageSideEffect: Loops.sol:233: ++total < 3: a loop's condition needs a statement before it (an effect, a call, a cast, a narrow operation or a constructor), and is evaluated again each iteration
unsupported invariantVariantConditionSideEffect: Loops.sol:253: i++ < 3: a loop's condition needs a statement before it (an effect, a call, a cast, a narrow operation or a constructor), and is evaluated again each iteration
unsupported invariantVariantNegativeAtExit: Loops.sol:262: a int where a uint is expected
unsupported unprovableVariantConditionLowersBodyRestores: Loops.sol:273: −−i == 0: a loop's condition needs a statement before it (an effect, a call, a cast, a narrow operation or a constructor), and is evaluated again each iteration
-/
#guard_msgs in
#eval IO.println (Solidity.Frontend.ImportRow.summary Solkey.Taclets.Loops.report)

/-! Each obligation as solkey states it, `Solkey.Taclets.Loops.f.problem`, an
entry of `Solkey.Taclets.Loops.problems` (`Frontend/Problems.lean`); not compiled:
the scoped `sol_prove` reads an obligation by its value. -/

/-- info: 38 obligations declared scoped -/
#guard_msgs in
solc_scoped_problems Solkey.Taclets.Loops decl
