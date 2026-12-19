import Solidity.WordLevel.ReadCorrect
import Solidity.WordLevel.Words

/-!
# Word-level pilot: Pass A reads and full-word storage facts

The Pass A read theorem and the full-word storage facts that Pass A writes use.
Their consumers (Pass A writes, Pass B and the composed certificate) arrive in
later merges.
-/

namespace Solidity.Examples.WordLevel
open Solidity.WordLevel

#guard_msgs (drop info) in #check @TExpr.compile_eval
#guard_msgs (drop info) in #check @toWord_inj
#guard_msgs (drop info) in #check @toWord_self
#guard_msgs (drop info) in #check @PrimTy.word_lt
#guard_msgs (drop info) in #check @read32
#guard_msgs (drop info) in #check @write32
#guard_msgs (drop info) in #check @slots_words
#guard_msgs (drop info) in #check @field32

end Solidity.Examples.WordLevel
