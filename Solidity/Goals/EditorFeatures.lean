import Solidity.Tools.Goal

/-! The plan goal `editorFeatures` (`ed0-editor-feature-hooks`), one module per goal. -/

namespace Solidity.Goals

open Solidity.Goal

@[goal Solidity.Editor.dafny_style_features "ed0-editor-feature-hooks"]
def editorFeatures : Prop := Unstated

end Solidity.Goals
