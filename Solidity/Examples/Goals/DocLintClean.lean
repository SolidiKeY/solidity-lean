import Solidity.DocLint.Clean

/-! Pin for the plan goal `docLintClean`. -/

namespace Solidity.Goals

/--
info: proved Solidity.Goals.docLintClean ← Solidity.Docs.lint_clean plan g2-doc-lint
-/
#guard_msgs in
#roadmap_goal docLintClean

example : docLintClean := Solidity.Docs.lint_clean

/-- info: 'Solidity.Docs.lint_clean' does not depend on any axioms -/
#guard_msgs in
#print axioms Solidity.Docs.lint_clean

end Solidity.Goals
