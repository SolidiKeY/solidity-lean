import Solidity.Tools.Goal

/-! The plan goal `playground` (`pg-web-playground`), one module per goal. -/

namespace Solidity.Goals

open Solidity.Goal

@[goal Solidity.Site.playground "pg-web-playground"]
def playground : Prop := Unstated

end Solidity.Goals
