import Solidity.Backend.CompilerEndpoint
import Solidity.Backend.FailurePaths.Parametric
import Solidity.Backend.Passes.SourceCallProducerV2
import Solidity.Backend.WorldCalls.UnknownRevertControls
import Solidity.Examples.RedTeam.Source.Run
import Solidity.Lowering.V08.BoolErrorControls
import Solidity.Syntax.Splice

/-!
# Compiler hunt: logs and revert data

No wrong result was found within what each emitter claims; outside `Failure.Fits` the revert bytes
can differ (`outside_fits`). Three of the repository's emitters are compared with Source runs.

* **Core** (`Compiler.compile`). `Evm/Machine.lean`'s `Instr` has no `LOG` and its `Out.revert` no
  data, so `AgreesExact` (`Backend/Payments/CompilerExact.lean`) claims neither. Lifted to the
  version-2 machine the code reverts with empty data (`fails_empty`). That is claimed for programs
  without `assert`: `bare_revert` in `AbiWorld/P1RevertBridge.lean`, `compile_observe` in
  `Passes/Cert/Compile.lean`. Both are relative to the typed run, which has lost the data already:
  documented in `docs/semantic-gaps.md` ("revert with `[]` where solc returns `Panic(0x32)` and the
  like"), as is "logs are not modelled". The first module also records the lost `Panic(0x01)`.
* **Failure** (`FailurePaths.Parametric.compile`). It claims exact revert bytes
  (`selected_correct`) if the payload fits and two stack slots are free, for literal failures and
  `bool`-literal custom errors only.
* **Call** (`SourceCallProducerV2.code`). For a calldata shorter than `2^256` bytes it claims the
  stack as it was before the call and, if the balance covers the value, the callee's data in the
  return buffer and the journaled call; if not, an empty buffer and no journal entry. It claims no
  revert of the caller.

| Form | Core | Failure or Call |
|---|---|---|
| 1 indexed and other arguments | limit: `events_erased`, `erased_accepted` | – |
| 2 dynamic data | literal refused, storage array limit: `dynamic_event` | – |
| 3 several logs | limit: `events_erased` | – |
| 4 logs before a revert | none on either side: `events_erased`, `failures_collapse` | – |
| 5 `Error(string)`, empty and long | limit: `failures_collapse`; `hex` reason refused: `data_refused` | same bytes: `error_empty`, `error_long` |
| 6 panic codes | limit: `failures_collapse` | `0x01` same bytes: `panic_assert` |
| 7 custom errors | limit: `failures_collapse` | same bytes: `custom_bools`; `(uint, string)` refused: `custom_dynamic_refused` |
| 8 inner call | refused, with and without `try`: `calls_refused` | limit, data kept but not bubbled: `not_bubbled` |

The `#guard`s run the Source semantics on text. Up to the harness's toy selectors its log data and
revert data are the literals below, under both pipelines. solc 0.8.38 (legacy and via-IR, optimizer
off, run on `@ethereumjs/evm`, Osaka) returns the same revert data, and the same logs except that an
indexed argument is a topic there, not data; Source logs have no topics (the known finding is
`Examples/RedTeam/Source/AnonymousEvent.lean`, the order of effects `IndexedEventOrder.lean`).

Two boundaries:

* `static_emit`: an `emit` in a static frame reverts, in Source as with solc. The core compiler
  accepts the erased `emit` as empty code. Its machine has no static mode, so no theorem is false,
  but "dropping it is exact once its arguments are evaluated" in `docs/semantic-gaps.md` does not
  hold in such a frame.
* `outside_fits`: `Parametric.compile` accepts an offset at which the payload passes `2^256`, and
  the code then reverts with other bytes. `Emits` excludes it by its premise `Failure.Fits`, as
  the docstring of `Failure.emit` says.
-/

namespace Solidity.HuntCompiledEvents

open Solidity.Evm Solidity.Backend
open Solidity.Roadmap (Pipeline Outcome)

/-! ## The core compiler -/

def C : Contract := contract!{
  uint x; uint[] arr; error Denied(bool a, bool b); error Num(uint a, string s); }

def world : Machine := Machine.init (fun _ => 0) (wmod 0)

abbrev accepted {Δ : Ctx} (P : Prog C [] Δ) : Bool :=
  (Compiler.compile 0 (Frag.init []) P).isSome

/-- The run of the accepted result's code from the fresh world, if there is one. -/
def ran {Δ : Ctx} (P : Prog C [] Δ) : Option Evm.Out :=
  (Compiler.compile 0 (Frag.init []) P).map fun result => run result.code world

/-- Accepted, and the compiled code reverts. -/
abbrev fails {Δ : Ctx} (P : Prog C [] Δ) : Bool := (ran P).any (·.isRevert)

/-- What a successful run of the accepted code leaves in `x`. -/
def leavesX {Δ : Ctx} (P : Prog C [] Δ) : Option Nat :=
  match ran P with
  | some (.ok m _) => some (m.store (rootSlot C "x"))
  | _ => none

/-- On the machine whose reverts have data, such code reverts with none. -/
theorem fails_empty {Δ : Ctx} {P : Prog C [] Δ} (h : fails P = true) :
    ∃ result, Compiler.compile 0 (Frag.init []) P = some result ∧
      runV2 (lift result.code) (.ofBase world) = .revert [] [] := by
  unfold fails ran at h
  cases hc : Compiler.compile 0 (Frag.init []) P with
  | none => simp [hc] at h
  | some result =>
    refine ⟨result, rfl, run_lift_revert ?_⟩
    change run result.code world = .revert
    simp only [hc, Option.map_some, Option.any_some] at h
    cases e : run result.code world <;> simp_all [Evm.Out.isRevert]

/-- Limit: the typed program, so the compiled code, is the one without its events. -/
theorem events_erased :
    (sol[C]{ emit E(7, 9); } : Prog C [] _) = .nil ∧
    (sol[C]{ emit One(1); x = 1; emit E(2, 3); emit One(4); } : Prog C [] _) = sol[C]{ x = 1; } ∧
    (sol[C]{ emit One(1); revert(); } : Prog C [] _) = sol[C]{ revert(); } := ⟨rfl, rfl, rfl⟩

/-- The erased programs are accepted; the arguments' effects and failures stay. -/
theorem erased_accepted :
    accepted (sol[C]{ emit E(7, 9); } : Prog C [] _) = true ∧
    leavesX (sol[C]{ emit One(1); x = 1; emit One(4); } : Prog C [] _) = some 1 ∧
    accepted (sol[C]{ emit E((x = 5), 0); } : Prog C [] _) = true ∧
    leavesX (sol[C]{ emit E((x = 5), 0); } : Prog C [] _) = some 5 ∧
    fails (sol[C]{ emit E((x = 5), arr[0]); } : Prog C [] _) = true := by decide +kernel

/-- A string literal as event data is refused; a storage array is accepted, without a `LOG`. -/
theorem dynamic_event :
    accepted (sol[C]{ emit S("abc"); } : Prog C [] _) = false ∧
    accepted (sol[C]{ emit A(arr); } : Prog C [] _) = true := by decide +kernel

/-- Limit: these failures are all the one `Out.revert`; by `fails_empty` they have no data. -/
theorem failures_collapse :
    fails (sol[C]{ emit One(1); revert(); } : Prog C [] _) = true ∧
    fails (sol[C]{ revert(""); } : Prog C [] _) = true ∧
    fails (sol[C]{ require(false, "1234567890123456789012345678901234567890"); } :
      Prog C [] _) = true ∧
    fails (sol[C]{ assert(false); } : Prog C [] _) = true ∧
    fails (sol[C]{ x = x - 1; } : Prog C [] _) = true ∧
    fails (sol[C]{ x = 1 / x; } : Prog C [] _) = true ∧
    fails (sol[C]{ x = arr[0]; } : Prog C [] _) = true ∧
    fails (sol[C]{ arr.pop(); } : Prog C [] _) = true ∧
    fails (sol[C]{ revert Denied(true, false); } : Prog C [] _) = true := by decide +kernel

/-- Refused: a revert that keeps its data. -/
theorem data_refused :
    accepted (sol[C]{ revert(hex"6d"); } : Prog C [] _) = false := by decide +kernel

def D : Contract := contract!{
  uint x; function boom(uint k) external { require(k == 4, "boom"); x = k; } }

/-- Refused: the external self-calls, which could bubble a revert or catch it. -/
theorem calls_refused :
    (Compiler.compile 0 (Frag.init []) (sol[D]{ this.boom(1); } : Prog D [] _)).isSome = false ∧
    (Compiler.compile 0 (Frag.init [])
      (sol[D]{ try this.boom(1) { } catch { } } : Prog D [] _)).isSome = false := by
  decide +kernel

/-! ## The failure emitter

The expected bytes are solc's, written out, not computed by the repository's encoders. The
globals' hash is Keccak-256, so the custom selector is the real one. -/

section Failure
open Source Lowering.V08 Lowering.V08.LiteralFailureLowering

abbrev Env := SourceCustomErrorControls.E
abbrev Body := RStmt Env [] false .body [] []

/-- The outcome of the emitted code, from an empty stack and memory full of `0xaa`. -/
def emitted (p : Pipeline) (offset : Nat) (s : Body) : Option Outcome :=
  (FailurePaths.Parametric.compile (SourceCustomErrorControls.global p) offset s).bind fun code =>
    (Failure.Slice.checkedRun code ⟨[], fun _ => 0xaa⟩).bind (·.2)

/-- The outcome of the Source run of the statement. -/
def source (p : Pipeline) (s : Body) : Option Outcome :=
  match ((execS (SourceCustomErrorControls.global p) SourceCustomErrorControls.frame 9 0 none s
      .nil).run (L0 Env, SourceCustomErrorControls.populated)).1 with
  | .error (.revert d) => some (.revert d)
  | _ => none

/-- A small number as an ABI word. -/
def word (n : UInt8) : List UInt8 := List.replicate 31 0 ++ [n]

/-- `"1234567890…"`, 70 bytes. -/
def long : List UInt8 := (List.range 70).map fun i => (48 + (i + 1) % 10).toUInt8

/-- One kernel check for both pipelines, which share the hashing. -/
theorem both {q : Pipeline → Prop} (h : q .legacy ∧ q .viaIR) : ∀ p, q p
  | .legacy => h.1
  | .viaIR => h.2

theorem error_bare (p : Pipeline) : emitted p 128 (.expr revertBare) = some (.revert []) ∧
    source p (.expr revertBare) = some (.revert []) := by
  revert p; exact both (by decide +kernel)

/-- `revert("")`: 68 bytes, not none. -/
theorem error_empty (p : Pipeline) :
    let d := [0x08, 0xc3, 0x79, 0xa0] ++ word 32 ++ word 0
    emitted p 128 (.expr (revertReason [])) = some (.revert d) ∧
    source p (.expr (revertReason [])) = some (.revert d) := by
  revert p; exact both (by decide +kernel)

/-- `require(false, m)`, `m` of 70 bytes: padded with 26 zeros. -/
theorem error_long (p : Pipeline) :
    let d := [0x08, 0xc3, 0x79, 0xa0] ++ word 32 ++ word 70 ++ long ++ List.replicate 26 0
    emitted p 128 (.expr (requireFalse long)) = some (.revert d) ∧
    source p (.expr (requireFalse long)) = some (.revert d) := by
  revert p; exact both (by decide +kernel)

theorem panic_assert (p : Pipeline) :
    let d := [0x4e, 0x48, 0x7b, 0x71] ++ word 1
    emitted p 128 (.expr assertFalse) = some (.revert d) ∧
    source p (.expr assertFalse) = some (.revert d) := by
  revert p; exact both (by decide +kernel)

/-- `error Denied(bool, bool)`. -/
def denied : Decl :=
  ⟨.error, "Denied", some "C", false, .error "Denied" (BoolErrorControls.parameters 2)⟩

theorem custom_bools (p : Pipeline) :
    let s : Body := .revertError denied rfl (BoolErrorLowering.arguments [true, false])
    let d := [0xf6, 0x31, 0xc2, 0x8e] ++ word 1 ++ word 0
    emitted p 128 s = some (.revert d) ∧ source p s = some (.revert d) := by
  revert p; exact both (by decide +kernel)

/-- `error Num(uint, string)`. -/
def num : Decl := ⟨.error, "Num", some "C", false, .error "Num"
  (.cons (.errorParam (.elem (.int false 256 (by decide))) none)
    (.cons (.errorParam (.elem .string) none) .nil))⟩

/-- `revert Num(5, "hi")` is refused; its Source run has the data. -/
theorem custom_dynamic_refused (p : Pipeline) :
    let s : Body := .revertError num rfl
      (.cons (.const (Q.ofInt 5)) rfl (.cons (.str [0x68, 0x69]) rfl .nil))
    emitted p 128 s = none ∧
    source p s = some (.revert ([0xd8, 0x00, 0x98, 0xc5] ++ word 5 ++ word 64 ++ word 2 ++
      [0x68, 0x69] ++ List.replicate 30 0)) := by
  revert p; exact both (by decide +kernel)

/-- Limit: at the last offset the code is accepted, but reverts with other bytes. -/
theorem outside_fits (p : Pipeline) :
    ¬ Failure.Fits (2 ^ 256 - 1) (panicData .assert) ∧
    emitted p (2 ^ 256 - 1) (.expr assertFalse) =
      some (.revert (0x4e :: List.replicate 35 0xaa)) := by
  refine ⟨?_, by revert p; exact both (by decide +kernel)⟩
  unfold Failure.Fits
  decide +kernel

end Failure

/-! ## The emitted call -/

section Call
open Source Passes WorldCalls

abbrev call := UnknownRevertControls.origin

/-- The callee's revert data, `[1, 0, 255]`, ends the Source run of the call expression. No callee
code runs in the target: its oracle is set to refuse the call with those bytes. The emitted code
then has them in the return buffer and goes on: it does not revert. Its module says that the status
word is popped. -/
theorem not_bubbled (o : Fin W) (m : MachineV2) :
    ((evalE call.global call.frame (call.horizon + 1) (.extCall call.target call.declaration
      call.signature call.value call.arguments)).run call.before).1 = .error (.revert [1, 0, 255]) ∧
    ∃ m', runV2 (SourceCallProducerV2.code call o)
        (SourceCallProducerV2.oracle call m false [1, 0, 255]) = .ok m' 0 ∧
      m'.returndata = [1, 0, 255] := by
  refine ⟨rfl, ?_⟩
  obtain ⟨m', h, d, _⟩ := SourceCallProducerV2.transported call o m (by decide +kernel) false
    [1, 0, 255] (by
      change SourceCallProducerV2.payload UnknownRevertControls.result.1 = _
      rw [UnknownRevertControls.observations.1]
      rfl)
  exact ⟨m', h, d⟩

end Call

/-! ## Source text -/

section Text
open Examples.RedTeam.Source

def text (body : String) : String := "
interface I { function silent() external view; }
contract T {
  event E(uint indexed a, uint b);
  event S(string s);
  event One(uint a);
  error Denied(bool a, bool b);
  uint x;
  uint[] arr;
  function silent() external { emit One(5); }
  function boom(uint k) external {
    emit One(k);
    if (k == 0) revert();
    if (k == 1) revert(\"boom\");
    if (k == 2) revert Denied(true, false);
    assert(k == 4);
  }
  function t() external { " ++ body ++ " }
}"

/-- The outcome of `t()` and the log data after each selector, equal under both pipelines. -/
def observe (body : String) : Option (Outcome × List (List UInt8)) := do
  let l ← runLogs .legacy (text body) "T" [⟨"t()", 0, []⟩]
  let v ← runLogs .viaIR (text body) "T" [⟨"t()", 0, []⟩]
  guard (l == v)
  pure (← l.1.getLast?, l.2.map (·.drop 4))

/-- `t()` reverts with `d` and leaves no log. -/
def reverts (body : String) (d : List UInt8) : Bool := observe body == some (.revert d, [])

def panics (code : UInt8) : List UInt8 := [0x4e, 0x48, 0x7b, 0x71] ++ word code

-- 1: the indexed `7` is in the data; solc has it as a topic
#guard observe "emit E(7, 9);" == some (.success [], [word 7 ++ word 9])
-- 2: 0, 3 and 33 bytes
#guard observe "emit S(\"\");" == some (.success [], [word 32 ++ word 0])
#guard observe "emit S(\"abc\");" ==
  some (.success [], [word 32 ++ word 3 ++ [97, 98, 99] ++ List.replicate 29 0])
#guard observe "emit S(\"123456789012345678901234567890123\");" ==
  some (.success [], [word 32 ++ word 33 ++ long.take 33 ++ List.replicate 31 0])
-- 3
#guard observe "emit One(1); emit E(2, 3); emit One(4);" ==
  some (.success [], [word 1, word 2 ++ word 3, word 4])
-- 4: dropped by the transaction's revert, and by a caught inner one
#guard reverts "emit One(1); revert();" []
#guard observe "emit One(10); try this.boom(1) { emit One(11); } catch { emit One(12); }" ==
  some (.success [], [word 10, word 12])
-- 6: the codes that the core's revert drops
#guard reverts "assert(false);" (panics 0x01)
#guard reverts "x = x - 1;" (panics 0x11)
#guard reverts "x = 1 / x;" (panics 0x12)
#guard reverts "x = arr[0];" (panics 0x32)
-- 8: bubbled unchanged, both logs dropped; no revert, three logs
#guard reverts "emit One(10); this.boom(0);" []
#guard reverts "emit One(10); this.boom(1);"
  ([0x08, 0xc3, 0x79, 0xa0] ++ word 32 ++ word 4 ++ [98, 111, 111, 109] ++ List.replicate 28 0)
#guard (observe "emit One(10); this.boom(2);").map (fun r => match r.1 with
  | .revert d => (d.drop 4, r.2)
  | _ => ([], r.2)) == some (word 1 ++ word 0, [])
#guard reverts "emit One(10); this.boom(3);" (panics 0x01)
#guard observe "emit One(10); this.boom(4); emit One(11);" ==
  some (.success [], [word 10, word 4, word 11])
-- an `emit` in a static frame reverts, in an ordinary one it does not
#guard reverts "I(address(this)).silent();" []
#guard observe "this.silent();" == some (.success [], [word 5])

/-- Limit: the code of `silent` is empty and succeeds; the machine has no static mode. -/
theorem static_emit :
    (sol[C]{ emit One(5); } : Prog C [] _) = .nil ∧
    accepted (sol[C]{ emit One(5); } : Prog C [] _) = true ∧
    leavesX (sol[C]{ emit One(5); } : Prog C [] _) = some 0 := ⟨rfl, by decide +kernel⟩

end Text

open Lean Elab Command in
run_elab do
  for target in [``fails_empty, ``events_erased, ``erased_accepted, ``dynamic_event,
      ``failures_collapse, ``data_refused, ``calls_refused, ``error_bare, ``error_empty,
      ``error_long, ``panic_assert, ``custom_bools,
      ``custom_dynamic_refused, ``outside_fits, ``not_bubbled, ``static_emit] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntCompiledEvents
