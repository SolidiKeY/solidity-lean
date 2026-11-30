import Solidity.Tools.Goal
import Solidity.DocLint.Corpus

/-! The plan goal `docLintClean` (`g2-doc-lint`). The existing policy measures but does not enforce `docs/audits`. -/

namespace Solidity.Goals

open Solidity.Goal

@[goal Solidity.Docs.lint_clean "g2-doc-lint"]
def docLintClean : Prop := Solidity.DocLint.clean Solidity.DocLint.checkedCorpus = true

end Solidity.Goals
