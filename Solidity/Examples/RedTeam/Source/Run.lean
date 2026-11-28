import Solidity.Frontend.Checked.Check
import Solidity.Source.ElaborateExamples

/-!
# Running source text through the source semantics (red-team harness)

`run` parses a compilation unit with the checked parser, resolves and
elaborates it, deploys one contract and sends it transactions, all with the
library's own functions (`Frontend.Checked.parse`, `resolveUnit`,
`elaborate`, `deploy`, `runTx`).  The environment is the examples' toy one:
the toy hash, a ledger that reads the initial balances, no balance and no code
outside the system, and a callee strategy that answers at once.  The witnesses
in this directory state their input as source text and compare the run with
what solc 0.8.30 (unoptimized, `viaIR` off and on) does on the same text.
-/

namespace Solidity.Examples.RedTeam.Source
open Solidity.Source Solidity.Source.SemanticsExamples
open Solidity.Roadmap (Outcome Pipeline Word)

/-- A transaction: a signature (selector by the toy hash), a value and word arguments. -/
structure Call where
  sig : String
  value : Nat := 0
  args : List Nat := []

/-- A natural number as a word. -/
def w (n : Nat) : Word := ⟨n % 2 ^ 256, Nat.mod_lt _ (by decide)⟩

/-- The outcome returning one word. -/
def ret (n : Nat) : Outcome := .success (wordBytes (w n))

/-- Deploy contract `c` of `src` with `value` (no constructor arguments), then
send `calls` in order: the outcomes, deployment first, and the data of the logs
of the final state, oldest first.  `none` when the text is refused or a run
does not complete. -/
def runLogs (p : Pipeline) (src c : String) (calls : List Call) (value : Nat := 0) :
    Option (List Outcome × List (List UInt8)) :=
  match Solidity.Frontend.Checked.parse src.toUTF8.toList with
  | .error _ => none
  | .ok u =>
    match elaborate (resolveUnit { pipeline := p } u) with
    | none => none
    | some el =>
      let G : Glob el.res.env := ⟨el.prog, p, toyFixed, fun _ => w 0, fun _ _ => false,
        fun _ => .answer (.success []), w 0⟩
      let rec go (s : St el.res.env) : List Call → Option (List Outcome × List (List UInt8))
        | [] => some ([], s.logs.reverse.map (·.2))
        | c :: rest =>
          let q := ⟨addr 7, addr 1, w c.value, w 0, selOf c.sig ++ c.args.flatMap fun a => wordBytes (w a)⟩
          match runAt (fun n => runTx G n q) s 400 with
          | (.ok o, s') => (go s' rest).map fun r => (o :: r.1, r.2)
          | _ => none
      match runAt (fun n => deploy G n c (addr 1) (addr 7) (w value) []) (s0 : St el.res.env) 400 with
      | (.ok o, s) => (go s calls).map fun r => (o :: r.1, r.2)
      | _ => none

/-- The outcomes of `runLogs`. -/
def run (p : Pipeline) (src c : String) (calls : List Call) (value : Nat := 0) :
    Option (List Outcome) :=
  (runLogs p src c calls value).map (·.1)

end Solidity.Examples.RedTeam.Source
