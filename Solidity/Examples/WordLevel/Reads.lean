import Solidity.WordLevel.ReadCorrect
import Solidity.WordLevel.Words
import Solidity.WordLevel.WriteCorrect
import Solidity.WordLevel.PassBCorrect

/-!
# Word-level pilot: pass lemmas

The Pass A read and write theorems, the full-word storage facts, and the
Pass B simulation. The composed certificate that consumes them arrives in a
later merge.
-/

namespace Solidity.Examples.WordLevel.Reads
open Solidity.WordLevel

#guard_msgs (drop info) in #check @TExpr.compile_eval
#guard_msgs (drop info) in #check @toWord_inj
#guard_msgs (drop info) in #check @toWord_self
#guard_msgs (drop info) in #check @PrimTy.word_lt
#guard_msgs (drop info) in #check @read32
#guard_msgs (drop info) in #check @write32
#guard_msgs (drop info) in #check @slots_words
#guard_msgs (drop info) in #check @field32
#guard_msgs (drop info) in #check @TStmt.compile_run
#guard_msgs (drop info) in #check @WStmt.toEvm_run

end Solidity.Examples.WordLevel.Reads
