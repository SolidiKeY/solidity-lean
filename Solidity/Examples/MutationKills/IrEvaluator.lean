import Solidity.Frontend.Source
import Solidity.SolcValidation.IrCensusUnique
import Solidity.SolcValidation.IrErase

/-!
# Mutation kills: the solc IR evaluator and erasure

Facts about definitions of `SolcValidation/{IrEval,IrErase,DataLayout,Dialect,IrCensusUnique}.lean`
that fail under a one-change mutant of the definition (mutation run of the protocol in
`docs/audits/direction-tools/mutation-run/`). The mutants of the first sections passed every
library module that uses the definition; those of the last section first failed there in the proof
of a theorem that is still true of the mutant. The docstrings name the change.

The evaluator is tested on Yul text: `run` parses a code block, evaluates it on a machine that
records every builtin that is not pure, and returns the outcome, with the record where the run ends
or halts.
-/
namespace Solidity.Examples.MutationKills.IrEvaluator
open Solidity.SolcValidation Solidity.SolcValidation.IrSyntax

/-! ## A recording machine -/

/-- The builtins executed, oldest first, with their arguments. -/
abbrev Log := List (String × List Nat)

/-- Records each builtin and returns the length of the record, so a result shows when it was
computed. `revert` halts; `gas` is outside the model. -/
def recorder : Machine Log where
  exec b xs log :=
    let log := log ++ [(b.name, List.ofFn fun i => (xs i).val)]
    if b.name = "revert" then .error (.halt log .revert)
    else if b.name = "gas" then .error (.unsupported "gas")
    else .ok (log, fun _ => Solidity.Yul.word log.length)

/-- An artifact of two data labels, every immutable at bytes 4 and 7, nothing deployed or linked. -/
def objects : ObjectCtx where
  artifact := [10, 11, 12, 13]
  table := ⟨[("A", ⟨1, 3, by decide⟩), ("B", ⟨2, 1, by decide⟩)], by decide⟩
  immutablePositions _ := [4, 7]
  immutables _ := none
  links _ := none

/-- How a run ends; `refused` when the reader does not accept the text. -/
inductive Outcome where
  | done | halted (kind : HaltKind) | stuck | fuel | refused
  deriving DecidableEq

/-- The outcome and record of a code block; a stuck run has no record. -/
def run (code : String) : Outcome × Log :=
  match parse ("object \"O\" { code { " ++ code ++ " } }") with
  | .error _ => (.refused, [])
  | .ok p =>
    match runCode recorder objects 40 p.parts.code [] with
    | .ok log => (.done, log)
    | .error (.halt log kind) => (.halted kind, log)
    | .error (.stuck _) => (.stuck, [])
    | .error .fuel => (.fuel, [])

/-! ## Machine and object operations -/

/-- A machine halt keeps its kind and its state, and ends the program.
Mutants: `MachineFault.lift` reports every halt as `invalid`; `Machine.run` reports `fuel`. -/
theorem halt_kept : run "sstore(1, 2) revert(3, 4) sstore(5, 6)" =
    (.halted .revert, [("sstore", [1, 2]), ("revert", [3, 4])]) := by decide +kernel

/-- A builtin outside the machine's model is stuck, not out of fuel.
Mutant: `MachineFault.lift` maps `unsupported` to `fuel`. -/
theorem unsupported_stuck : run "pop(gas())" = (.stuck, []) := by decide +kernel

/-- `setimmutable` runs one `mstore` of the value for each recorded position, address first.
The recorder logs the calls; it has no memory, so what they write is not shown.
Mutants: `mstoreAll` stops after the first position, or swaps address and value. -/
theorem setimmutable_all : run "setimmutable(100, \"i\", 9)" =
    (.done, [("mstore", [104, 9]), ("mstore", [107, 9])]) := by decide +kernel

/-- A label absent from the table has no offset. Mutant: `dataoffset` returns `0` for it. -/
theorem dataoffset_missing : run "pop(dataoffset(\"C\"))" = (.stuck, []) := by decide +kernel

/-- An immutable without a value is stuck. Mutant: `loadimmutable` returns `0` for it. -/
theorem loadimmutable_missing : run "pop(loadimmutable(\"C\"))" = (.stuck, []) := by decide +kernel

/-- An unlinked library is stuck. Mutant: `linkersymbol` returns `0` for it. -/
theorem linkersymbol_missing : run "pop(linkersymbol(\"C\"))" = (.stuck, []) := by decide +kernel

/-! ## Control flow and values -/

/-- `leave` in a loop body ends the function. Mutant: `iterate` ends only the loop. -/
theorem leave_in_body :
    run "f() function f() { for { } 1 { } { sstore(1, 1) leave } sstore(2, 2) }" =
      (.done, [("sstore", [1, 1])]) := by decide +kernel

/-- `leave` after a declaration in a loop's initialization ends the function.
Mutant: the `let` case of `evalLoop` turns `leave` into a normal end. -/
theorem leave_in_init :
    run "f() function f() { for { let x := 1 leave } 1 { } { sstore(1, 1) } sstore(2, 2) }" =
      (.done, []) := by decide +kernel

/-- `break` ends the loop without its post block. Mutants: `evalStmt` reports `continue` for
`break`; `iterate` runs another turn after `break` (as in the last section). -/
theorem break_ends_loop :
    run "for { } 1 { sstore(3, 3) } { sstore(1, 1) break } sstore(2, 2)" =
      (.done, [("sstore", [1, 1]), ("sstore", [2, 2])]) := by decide +kernel

/-- A declaration without a value is zero. Mutant: `evalInit` gives it 1. -/
theorem let_zero : run "let x sstore(x, x)" = (.done, [("sstore", [0, 0])]) := by decide +kernel

/-- `take` returns the front of an appended frame. Mutant: `take` returns zeros. -/
theorem take_append : ∀ (xs : List String) {L : List String} (front : Vals xs) (back : Vals L),
    Vals.take xs (front.append back) = front
  | [], _, .nil, _ => rfl
  | _ :: xs, _, .cons v front, back => congrArg (Vals.cons v) (take_append xs front back)

/-- On two equal targets the last value wins. The reader refuses such an assignment. Mutant: `assignAll` assigns from the last target to the first. -/
theorem assignAll_in_order (v a b : Word) :
    assignAll [⟨"x", .here⟩, ⟨"x", .here⟩] (consFn a (consFn b Fin.elim0))
      (.cons v .nil : Vals ["x"]) = .cons b .nil := rfl

/-! ## Erasure and dialect data -/

/-- An EVM builtin erases with the tag 1. Mutant: `opErase` tags it with 0. -/
theorem opErase_evm {a r : Nat} (b : Solidity.Yul.Builtin a r) :
    opErase (.evm b) = ⟨a, r, b.name, "", 1⟩ := rfl

/-- An operation and its erasure have the same name. Mutants: `ObjectOp.name` misspells `datasize`
or `memoryguard`; `Op.name` drops the name of an object operation. -/
theorem opErase_name {a r : Nat} (o : Op a r) : (opErase o).name = o.name := by
  cases o with
  | evm => rfl
  | object o => cases o <;> rfl

/-- The erased loop keeps the post block and the body in their places. Mutant: `Loop.erase` swaps
them; it stays injective, so `Loop.erase_inj` still holds. -/
theorem loop_erase_run {F : List FnSig} {c : Ctl} {L : List String} (cond : Expr F L 1)
    (post : Block F ⟨c.function, false⟩ L) (body : Block F ⟨c.function, true⟩ L) :
    (Loop.run (c := c) cond post body).erase = .run cond.erase post.erase body.erase := rfl

/-- `break` erases to `break`. Mutant: `Stmt.erase` swaps `break` and `continue`. -/
theorem break_erase {F : List FnSig} {f : Bool} {L : List String} :
    (IrSyntax.Stmt.break_ : IrSyntax.Stmt F ⟨f, true⟩ L).erase = .break_ := rfl

/-- The dialect names the same compiler as the source catalogue.
Mutant: another version in `compilerVersion`. -/
theorem compilerVersion_catalog :
    compilerVersion = Frontend.Source.Compiler.catalog0838.version := rfl

/-- The dialect pins the same compiler binary as the source catalogue.
Mutant: another digest in `compilerSha256`. -/
theorem compilerSha256_catalog :
    compilerSha256 = Frontend.Source.Compiler.catalog0838.sha256 := rfl

/-! ## Function groups -/

/-- The function names of every group `objectGroups` lists for a text. -/
def groupNames (text : String) : Option (List (List String)) :=
  match parse text with
  | .ok p => some ((objectGroups p.parts.root).map (·.map (·.name)))
  | .error _ => none

/-- Groups inside conditionals and every switch case are listed; a block without functions gives
an empty group. Mutants: `Stmt.groups` skips the block of an `if` or a `default`; `Cases.groups`
stops after the first case. -/
theorem groups_of_branches : groupNames "object \"O\" { code {
      if 1 { function a() { } }
      switch 1 case 1 { function b() { } } case 2 { function c() { } } default { function d() { } }
    } }" = some [[], ["a"], [], ["b"], [], ["c"], [], ["d"], []] := by decide +kernel

/-- Groups inside a loop's post block and body, after a declaration and in a function's body are
listed. Mutants: `Loop.groups` skips the post block; `Items.groups` stops at a declaration;
`Block.groups` skips the function bodies, `Bodies.groups` all but the first. -/
theorem groups_of_loops : groupNames "object \"O\" { code {
      function a() { } function b() { { function c() { } } }
      let x for { } 1 { function d() { } } { function e() { } }
    } }" = some [["a", "b"], [], [], ["c"], [], ["d"], [], ["e"], []] := by decide +kernel

/-- The groups of every nested object are listed. Mutants: `objectGroups` skips the child objects;
`objectsGroups` stops after the first. -/
theorem groups_of_objects : groupNames "object \"O\" { code { }
      object \"P\" { code { function a() { } } } object \"Q\" { code { function b() { } } } }" =
    some [[], ["a"], [], ["b"], []] := by decide +kernel

/-! ## Behaviour that no statement fixed at the first failure -/

/-- Arguments are evaluated right to left. Mutant: `evalArgs` evaluates the head first. -/
theorem arguments_right_to_left : run "sstore(sload(5), sload(6))" =
    (.done, [("sload", [6]), ("sload", [5]), ("sstore", [2, 1])]) := by decide +kernel

/-- `leave` in a loop's post block ends the function. Mutant: `iterate` starts another turn. -/
theorem leave_in_post :
    run "f() function f() { for { } 1 { leave } { sstore(1, 1) } sstore(2, 2) }" =
      (.done, [("sstore", [1, 1])]) := by decide +kernel

/-- Each turn sees the post block's update. Mutant: `iterate` drops it. -/
theorem loop_update : run "for { let i := 0 } lt(i, 2) { i := add(i, 1) } { sstore(i, 7) }" =
    (.done, [("sstore", [0, 7]), ("sstore", [1, 7])]) := by decide +kernel

/-- A matching case runs alone. Mutants: `Cases.select` negates its test; `evalStmt` runs the
default block too. -/
theorem matching_case_only :
    run "switch 1 case 1 { sstore(1, 1) } default { sstore(2, 2) }" =
      (.done, [("sstore", [1, 1])]) := by decide +kernel

/-- A matching head entry is selected, whatever follows. Mutant: `selectData` takes the last one. -/
theorem selectData_first {artifact : List DataByte} (label : String) (ref : DataRef artifact)
    (rest : List (String × DataRef artifact)) :
    (selectData label ((label, ref) :: rest)).map (·.ref) = some ref := by
  simp only [selectData, dite_true, Option.map_some]

/-! ## Axiom pins -/

/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.halt_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms halt_kept
/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.unsupported_stuck' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms unsupported_stuck
/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.setimmutable_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms setimmutable_all
/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.dataoffset_missing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dataoffset_missing
/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.loadimmutable_missing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms loadimmutable_missing
/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.linkersymbol_missing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms linkersymbol_missing
/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.leave_in_body' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms leave_in_body
/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.leave_in_init' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms leave_in_init
/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.break_ends_loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms break_ends_loop
/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.let_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms let_zero
/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.take_append' does not depend on any axioms -/
#guard_msgs in #print axioms take_append
/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.assignAll_in_order' does not depend on any axioms -/
#guard_msgs in #print axioms assignAll_in_order
/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.opErase_evm' does not depend on any axioms -/
#guard_msgs in #print axioms opErase_evm
/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.opErase_name' does not depend on any axioms -/
#guard_msgs in #print axioms opErase_name
/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.loop_erase_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms loop_erase_run
/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.break_erase' depends on axioms: [propext] -/
#guard_msgs in #print axioms break_erase
/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.compilerVersion_catalog' does not depend on any axioms -/
#guard_msgs in #print axioms compilerVersion_catalog
/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.compilerSha256_catalog' does not depend on any axioms -/
#guard_msgs in #print axioms compilerSha256_catalog
/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.groups_of_branches' depends on axioms: [propext] -/
#guard_msgs in #print axioms groups_of_branches
/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.groups_of_loops' depends on axioms: [propext] -/
#guard_msgs in #print axioms groups_of_loops
/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.groups_of_objects' depends on axioms: [propext] -/
#guard_msgs in #print axioms groups_of_objects
/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.arguments_right_to_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms arguments_right_to_left
/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.leave_in_post' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms leave_in_post
/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.loop_update' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms loop_update
/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.matching_case_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms matching_case_only
/-- info: 'Solidity.Examples.MutationKills.IrEvaluator.selectData_first' depends on axioms: [propext] -/
#guard_msgs in #print axioms selectData_first

end Solidity.Examples.MutationKills.IrEvaluator
