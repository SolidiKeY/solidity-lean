import Solidity.Goals.DocLintClean
import Solidity.DocLint.Calibration

/-! Pin for the plan goal `docLintClean`. -/

namespace Solidity.Goals

/--
info: open Solidity.Goals.docLintClean ← Solidity.Docs.lint_clean plan g2-doc-lint
-/
#guard_msgs in
#roadmap_goal docLintClean

example : (Solidity.DocLint.Row.allowance
    ⟨"A", "docs_lines", 2, 2, 1, 2, 1, 2, 1, 2, true⟩
    (by decide) (by decide) (by decide)).Within 2 2 := by
  apply (Solidity.DocLint.Row.clean_iff_within _ rfl (by decide) (by decide) (by decide)).mp
  decide

end Solidity.Goals
