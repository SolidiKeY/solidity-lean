import Solidity.Frontend.Problems
import Solidity.Calculus.Surface

/-! solkey's `taclets/Loops.sol`, imported from solc's AST (`docs/solkey-migration.md`,
"The taclets/ snapshot"; `testing` keeps a specified function's clauses for
`spec[N]{f}`): what the import made of each function, then its obligations,
unsupported ones having none.  The fixture is generated (`scripts/ci/taclets-fixtures.mjs`). -/

run_cmd discard <| IO.Process.run { cmd := "node", args := #["scripts/ci/taclets-fixtures.mjs", "Loops"] }
solc_import "../../../tests/migration/solkey-taclets/ast/Loops.ast.json" hash 0x7f585059a282a03d as Solkey.Taclets.Loops testing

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

/-- info: 38 obligations declared scoped -/
#guard_msgs in
solc_scoped_problems Solkey.Taclets.Loops decl
