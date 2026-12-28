import Solidity.Frontend.SolcJson.Contract

/-! Callable type controls using solc 0.8.34 spellings. -/

namespace Solidity.Examples.RedTeam.Hunt.ImportLocationSuffix

open Solidity.Frontend.FiniteDispatch

-- A state variable expression has the storage ref spelling.
#guard parseType 2 "struct C.S storage ref" == some (.nominal "C.S" true)

-- An internal callable retains the full struct name and recognizes the pointer as storage.
#guard parseCallable 2 "function (struct C.S storage pointer) view returns (uint256)" ==
  some (false, ⟨[.nominal "C.S" true], [.word false 31]⟩)

-- The memory location belongs to the nested callback parameter.
#guard parseCallable 3
  "function (function (struct C.Sstorage memory) pure returns (uint256)) pure returns (uint256)" ==
  some (false, ⟨[.function false [.nominal "C.Sstorage" false] [.word false 31]], [.word false 31]⟩)

-- The dispatcher has no calldata nominal component.
#guard (parseCallable 2 "function (struct C.Sref calldata) pure returns (uint256)").isNone

end Solidity.Examples.RedTeam.Hunt.ImportLocationSuffix
