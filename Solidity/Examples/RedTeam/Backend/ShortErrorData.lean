import Solidity.Semantics.ExternalReturnBytes
import Solidity.Source.Eval

/-! # `catch Error(string)` binds return data shorter than 0x44 bytes

**Claim.** `decodeError` (`Solidity/RevertBytes.lean:60`) is "the reason
`catch Error(string memory r)` binds … `none` otherwise, where the `try` goes on to the
catch-all"; the Backend's failure windows (`Backend/AbiWorld/ErrorReadWindow.lean`,
`ErrorOffsetWindow.lean`, `Backend/FailurePaths/ReasonCodec.lean`) and the Source evaluator
(`errorStringBytes`, `Solidity/Source/Eval.lean:153`) read revert data through it.

**Culprit.** `Solidity/RevertBytes.lean:60` and `Solidity/Source/Eval.lean:153`: neither checks
the minimum size. With offset word `0` the length word is read from the offset word itself.

**Witness.** The 36 bytes `0x08c379a0` followed by one zero word (and the same with up to 31
more bytes) decode to the empty reason in both decoders. solc's `try_decode_error_message`
(legacy and via-IR) starts with `if lt(returndatasize(), 0x44) { leave }`, so on this data the
`Error(string)` clause is skipped and the catch-all (or a rethrow) runs. From 0x44 bytes on the
two agree. Not listed in `docs/solc-alignment.md`. No theorem is false.

**Suggested fix.** Return `none` when `d.length < 68` in both decoders (the Backend window lemmas
all use payloads of at least 68 bytes), and add this input as a control. -/

namespace Solidity.Examples.RedTeam.Backend.ShortErrorData

open Solidity Solidity.Semantics

/-- `Error`'s selector and one zero word: 36 bytes. -/
def shortError : List UInt8 := errorSelector ++ List.replicate 32 0

example : shortError.length = 36 := by decide

/-- The calculus-side decoder binds the empty reason. -/
theorem decodes : decodeError shortError = some [] := by decide

/-- So does the Source evaluator's. -/
theorem source_decodes : Source.errorStringBytes shortError = some [] := by decide

/-- Still below 0x44 bytes with 31 trailing bytes. -/
theorem padded_decodes :
    (shortError ++ List.replicate 31 0xff).length = 67 ∧
      decodeError (shortError ++ List.replicate 31 0xff) = some [] := by decide

end Solidity.Examples.RedTeam.Backend.ShortErrorData
