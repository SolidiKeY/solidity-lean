import Solidity.Yul.StatefulImport

/-! # A Yul `//` comment does not end at a bare carriage return

**Claim.** `Yul.StatefulImport.parse` reads solc's Yul text and `Imported.run` runs it; the lexer
(`SolcValidation.IrSyntax.lex`) is the trusted boundary of that import and drops comments.

**Culprit.** `Solidity/SolcValidation/IrParse.lean:53` (`dropLine`, used by `lex`): a line comment
ends at `'\n'` only.

**Witness.** In `sstore(0,1) //c\r sstore(1,2)\n` the second `sstore` is lexed as part of the
comment, so the imported program leaves slot 1 at `0`. solc's `Scanner::skipSingleLineComment`
stops at any line break (`isUnicodeLinebreak`, true for 0x0a to 0x0d), and CR is whitespace, so
solc runs `sstore(1,2)` and slot 1 holds `2`. Both accept the text; the meanings differ. solc's own
IR output uses LF, so this needs hand-written or CR-converted input. No theorem is false.

**Suggested fix.** Let `dropLine` stop at `'\n'` and `'\r'` (for solc's exact set also 0x0b, 0x0c,
U+0085, U+2028, U+2029, which `lexGo` then rejects as solc does), and add the CR case to the
lexer's self test. -/

namespace Solidity.Examples.RedTeam.Backend.YulCommentCarriageReturn

open Solidity.Yul Solidity.Yul.StatefulImport Solidity.SolcValidation

/-- The comment swallows the text after the carriage return. -/
theorem comment_runs_past_cr : IrSyntax.dropLine "c\rb\nd".toList = "d".toList := by decide

/-- Slot 1 after running the object whose code is `body`. -/
def slot1 (body : String) : String :=
  match parse ("object \"t\" { code { " ++ body ++ " } }") [] with
  | .error e => "parse-error: " ++ e
  | .ok p => match p.run 1024 1000 StatefulRun.Machine.empty with
    | .ok s => toString (s.storage (word 1)).val
    | .error _ => "run-error"

-- The model: the write after the CR is lost (solc and the EVM: 2).
#guard slot1 "sstore(0,1) //c\r sstore(1,2)\n" == "0"
-- Control: with LF the write runs.
#guard slot1 "sstore(0,1) //c\n sstore(1,2)\n" == "2"

end Solidity.Examples.RedTeam.Backend.YulCommentCarriageReturn
