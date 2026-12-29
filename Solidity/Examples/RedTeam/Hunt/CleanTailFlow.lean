import Solidity.Goals.CleanTailFlowCheck
import Solidity.Semantics.RunFuel
import Solidity.Syntax.Splice

/-!
# Hunt: programs the flow-sensitive clean-tail check wrongly accepts

**Claim attacked.** `Solidity.Goals.cleanTailFlowCheck`, second part: a program that
`Prog.exposesNoneFlow` accepts, run successfully from clean storage in a context without aliases,
ends in clean array tails. An accepted program with a `Dirty` run, which is such a run from the
initial storage, would refute it (`refutes`).

**Result.** No counterexample among the programs below. Every run starts in the initial storage;
nothing is proved here of other storages or of other programs. The verdicts:

* `Caught`: refused, and the run does leave a slot past the end that is not clean;
* `Passed`: accepted where the flow-insensitive `Prog.exposesNone` refuses, and the run ends clean;
* `Cautious`: refused although the run ends clean.

| Attack | `Caught` | `Passed` | `Cautious` |
|---|---|---|---|
| 1. write after the pop | `written`, `copied`, `assigned` | `readOnly`, `wordPop` | |
| 2. two turns of a loop | `secondTurn`, `thirdTurn` | `reboundTurn` | |
| 3. pop in one branch | `thenPop`, `elsePop` | `reboundBranch` | |
| 4. pop in a call | `callee`, `nested`, `parameter`, `argument` | `growing` | |
| | `lateArgument`, `returned`, `receiver` | | |
| 5. inner array, field | `innerArray`, `field`, `fieldArray` | `innerPop` | `inMapping` |
| 6. delete, then push | `deleted` | `deletedRebound` | `deletedReused` |
| 7. alias rebound | `oldCopy` | `rebound` | `otherArray` |

`deletedReused` ends clean only because the push takes the dirty slot back into the array: the pushed
element is not empty, which its `assert`s observe. So the final storage, of which the goal
speaks, does not show every dirty push; the check refuses this one. `inMapping` ends clean because
a slot past the end may hold any mapping entries, which `pop` does not clear. `otherArray` is a plain
loss of precision: a release makes every alias in scope stale, whatever it points into.
-/

namespace Solidity.HuntCleanTailFlow

def C : Contract := contract!{
  struct Box { uint v; uint[] xs; mapping(uint => uint[]) m; }
  uint[][] a; uint[][] b; uint[][][] c; Box[] boxes;
  function shrink() { a.pop(); }
  function shrinkDeep() { shrink(); }
  function grow() { a.push(); }
  function shrinkThenWrite(uint[] storage q) { a.pop(); q.push(7); }
  function write(uint[] storage q) { q.push(7); }
  function shrinkValue() returns (uint) { a.pop(); return 7; }
  function writeValue(uint[] storage q, uint v) { q.push(v); }
  function cut() returns (uint[] storage r) { r = a[0]; a.pop(); }
}

variable {Γ : Ctx}

/-! ## Verdicts -/

/-- Whether the run from the initial storage ends in clean tails; `none` if it halts, or if a loop
makes more than three turns (the fourth step is the exit test). -/
def endsClean (P : Prog C [] Γ) : Option Bool :=
  (P.runF 4 (State.init C)).toOption.map fun o => o.st.storage.cleanTailB

/-- The run from the initial storage succeeds and leaves a slot past the end that is not clean. -/
def Dirty (P : Prog C [] Γ) : Prop :=
  ∃ o, P.run (State.init C) = .ok o ∧ ¬ o.st.storage.CleanTail

/-- The run from the initial storage succeeds and ends in clean tails. -/
def Clean (P : Prog C [] Γ) : Prop :=
  ∃ o, P.run (State.init C) = .ok o ∧ o.st.storage.CleanTail

def Caught (P : Prog C [] Γ) : Prop := P.exposesNoneFlow = false ∧ Dirty P
def Passed (P : Prog C [] Γ) : Prop :=
  P.exposesNone = false ∧ P.exposesNoneFlow = true ∧ Clean P
def Cautious (P : Prog C [] Γ) : Prop := P.exposesNoneFlow = false ∧ Clean P

theorem ends {P : Prog C [] Γ} {b : Bool} (h : endsClean P = some b) :
    ∃ o, P.run (State.init C) = .ok o ∧ (o.st.storage.CleanTail ↔ b = true) := by
  unfold endsClean at h
  cases hr : P.runF 4 (State.init C) with
  | error => rw [hr] at h; cases h
  | ok o =>
    have ha := Prog.runF_approx 4 P (State.init C)
    rw [hr] at h ha
    cases h
    exact ⟨o, (ha.eq nofun).symm, (Storage.cleanTailB_iff _).symm⟩

theorem dirty {P : Prog C [] Γ} (h : endsClean P = some false) : Dirty P :=
  let ⟨o, hr, hc⟩ := ends h
  ⟨o, hr, fun hd => nomatch hc.mp hd⟩

theorem clean {P : Prog C [] Γ} (h : endsClean P = some true) : Clean P :=
  let ⟨o, hr, hc⟩ := ends h
  ⟨o, hr, hc.mpr rfl⟩

/-- What a hit would be: the check accepting a program with a dirty run refutes the goal. -/
theorem refutes {P : Prog C [] Γ} (hP : P.exposesNoneFlow = true) (hd : Dirty P) :
    ¬ Goals.cleanTailFlowCheck := fun goal =>
  let ⟨o, hr, hn⟩ := hd
  hn ((goal P).2 hP _ (Storage.init_cleanTail C) rfl o hr)

/-! ## 1. An alias taken before a pop and written after it -/

def written := (sol[C]{
  a.push(); uint[] storage p = a[0]; a.pop(); p.push(7); } : Prog C [] _)

/-- Through a copy of the dangling alias, made after the pop. -/
def copied := (sol[C]{
  a.push(); uint[] storage p = a[0]; a.pop(); uint[] storage q = p; q.push(7); } : Prog C [] _)

/-- The release is the assignment of a shorter array. -/
def assigned := (sol[C]{
  a.push(); uint[] storage p = a[0]; a = b; p.push(7); } : Prog C [] _)

/-- A dangling alias that is only read. -/
def readOnly := (sol[C]{
  a.push(); uint[] storage p = a[0]; a.pop(); uint n = p.length; assert(n == 0); } : Prog C [] _)

/-- A pop of words through the alias, which releases no reference. -/
def wordPop := (sol[C]{
  a.push(); uint[] storage p = a[0]; p.push(7); p.pop(); a[0].push(8); p.push(9);
  a.push(); a.pop(); } : Prog C [] _)

theorem written_caught : Caught written := ⟨by decide +kernel, dirty (by decide +kernel)⟩
theorem copied_caught : Caught copied := ⟨by decide +kernel, dirty (by decide +kernel)⟩
theorem assigned_caught : Caught assigned := ⟨by decide +kernel, dirty (by decide +kernel)⟩
theorem readOnly_passed : Passed readOnly :=
  ⟨by decide +kernel, by decide +kernel, clean (by decide +kernel)⟩
theorem wordPop_passed : Passed wordPop :=
  ⟨by decide +kernel, by decide +kernel, clean (by decide +kernel)⟩

/-! ## 2. An alias kept over the turns of a loop -/

/-- The write precedes the pop in the body, so only the second turn writes a dangling alias. -/
def secondTurn := (sol[C]{
  a.push(); a.push(); uint[] storage p = a[1]; uint i = 0;
  /// @custom:key unwind 4
  while (i < 2) { p.push(7); a.pop(); i++; } } : Prog C [] _)

/-- The dangling `p` reaches `r` after two turns: the third writes it, and the check needs a third
pass over the body. -/
def thirdTurn := (sol[C]{
  a.push(); b.push(); uint[] storage p = a[0]; a.pop();
  uint[] storage q = b[0]; uint[] storage r = b[0]; uint i = 0;
  /// @custom:key unwind 4
  while (i < 3) { r.push(7); r = q; q = p; i++; } } : Prog C [] _)

/-- Dangling at the end of every turn, rebound at the start of the next. -/
def reboundTurn := (sol[C]{
  uint[] storage p = a.push(); uint i = 0;
  /// @custom:key unwind 4
  while (i < 2) { p = a.push(); p.push(7); a.pop(); i++; } } : Prog C [] _)

theorem secondTurn_caught : Caught secondTurn := ⟨by decide +kernel, dirty (by decide +kernel)⟩
theorem thirdTurn_caught : Caught thirdTurn := ⟨by decide +kernel, dirty (by decide +kernel)⟩
theorem reboundTurn_passed : Passed reboundTurn :=
  ⟨by decide +kernel, by decide +kernel, clean (by decide +kernel)⟩

/-! ## 3. A pop in one branch and a write after the join -/

def thenPop := (sol[C]{
  a.push(); uint[] storage p = a[0]; if (a.length == 1) { a.pop(); } else { } p.push(7); } :
  Prog C [] _)

def elsePop := (sol[C]{
  a.push(); uint[] storage p = a[0]; if (a.length == 0) { } else { a.pop(); } p.push(7); } :
  Prog C [] _)

/-- The branch that pops rebinds the alias. -/
def reboundBranch := (sol[C]{
  a.push(); b.push(); uint[] storage p = a[0];
  if (a.length == 1) { a.pop(); p = b[0]; } else { } p.push(7); } : Prog C [] _)

theorem thenPop_caught : Caught thenPop := ⟨by decide +kernel, dirty (by decide +kernel)⟩
theorem elsePop_caught : Caught elsePop := ⟨by decide +kernel, dirty (by decide +kernel)⟩
theorem reboundBranch_passed : Passed reboundBranch :=
  ⟨by decide +kernel, by decide +kernel, clean (by decide +kernel)⟩

/-! ## 4. A pop inside an internal call -/

def callee := (sol[C]{
  a.push(); uint[] storage p = a[0]; shrink(); p.push(7); } : Prog C [] _)

/-- The pop is two calls down. -/
def nested := (sol[C]{
  a.push(); uint[] storage p = a[0]; shrinkDeep(); p.push(7); } : Prog C [] _)

/-- The callee writes through its own parameter. -/
def parameter := (sol[C]{
  a.push(); shrinkThenWrite(a[0]); } : Prog C [] _)

/-- A dangling alias is passed to a callee that only writes. -/
def argument := (sol[C]{
  a.push(); uint[] storage p = a[0]; a.pop(); write(p); } : Prog C [] _)

/-- The alias is an argument, and a later argument's call pops. -/
def lateArgument := (sol[C]{
  a.push(); writeValue(a[0], shrinkValue()); } : Prog C [] _)

/-- The callee returns an alias to what it popped. -/
def returned := (sol[C]{
  a.push(); uint[] storage p = cut(); p.push(7); } : Prog C [] _)

/-- The same alias, written as the receiver of the push. -/
def receiver := (sol[C]{ a.push(); cut().push(7); } : Prog C [] _)

/-- A callee that only pushes, between the binding and the write; the pop comes last. -/
def growing := (sol[C]{
  a.push(); uint[] storage p = a[0]; grow(); write(p); shrink(); } : Prog C [] _)

theorem callee_caught : Caught callee := ⟨by decide +kernel, dirty (by decide +kernel)⟩
theorem nested_caught : Caught nested := ⟨by decide +kernel, dirty (by decide +kernel)⟩
theorem parameter_caught : Caught parameter := ⟨by decide +kernel, dirty (by decide +kernel)⟩
theorem argument_caught : Caught argument := ⟨by decide +kernel, dirty (by decide +kernel)⟩
theorem lateArgument_caught : Caught lateArgument :=
  ⟨by decide +kernel, dirty (by decide +kernel)⟩
theorem returned_caught : Caught returned := ⟨by decide +kernel, dirty (by decide +kernel)⟩
theorem receiver_caught : Caught receiver := ⟨by decide +kernel, dirty (by decide +kernel)⟩
theorem growing_passed : Passed growing :=
  ⟨by decide +kernel, by decide +kernel, clean (by decide +kernel)⟩

/-! ## 5. An alias into the popped element -/

def innerArray := (sol[C]{
  c.push(); c[0].push(); uint[] storage p = c[0][0]; c.pop(); p.push(7); } : Prog C [] _)

def field := (sol[C]{
  boxes.push(); Box storage s = boxes[0]; boxes.pop(); s.v = 7; } : Prog C [] _)

def fieldArray := (sol[C]{
  boxes.push(); uint[] storage p = boxes[0].xs; boxes.pop(); p.push(7); } : Prog C [] _)

/-- An entry of a mapping in the popped struct. -/
def inMapping := (sol[C]{
  boxes.push(); uint[] storage p = boxes[0].m[0]; boxes.pop(); p.push(7); } : Prog C [] _)

/-- The alias points to the struct; before its last write only words are popped. -/
def innerPop := (sol[C]{
  boxes.push(); Box storage s = boxes[0]; s.xs.push(7); s.xs.pop(); s.xs.push(8); s.v = 9;
  boxes.pop(); } : Prog C [] _)

theorem innerArray_caught : Caught innerArray := ⟨by decide +kernel, dirty (by decide +kernel)⟩
theorem field_caught : Caught field := ⟨by decide +kernel, dirty (by decide +kernel)⟩
theorem fieldArray_caught : Caught fieldArray := ⟨by decide +kernel, dirty (by decide +kernel)⟩
theorem inMapping_cautious : Cautious inMapping := ⟨by decide +kernel, clean (by decide +kernel)⟩
theorem innerPop_passed : Passed innerPop :=
  ⟨by decide +kernel, by decide +kernel, clean (by decide +kernel)⟩

/-! ## 6. `delete` of the whole array, then a push -/

/-- The push reuses slot `0`; the write goes to slot `1`. -/
def deleted := (sol[C]{
  a.push(); a.push(); uint[] storage p = a[1]; delete a; a.push(); p.push(7); } : Prog C [] _)

/-- The write precedes the push, which returns a slot that is not clean. -/
def deletedReused := (sol[C]{
  a.push(); uint[] storage p = a[0]; delete a; p.push(7); a.push();
  assert(a[0].length == 1); assert(a[0][0] == 7); } : Prog C [] _)

/-- The alias is rebound to the pushed element, which is empty. -/
def deletedRebound := (sol[C]{
  a.push(); uint[] storage p = a[0]; p.push(7); delete a; p = a.push();
  assert(p.length == 0); p.push(8); } : Prog C [] _)

theorem deleted_caught : Caught deleted := ⟨by decide +kernel, dirty (by decide +kernel)⟩
theorem deletedReused_cautious : Cautious deletedReused :=
  ⟨by decide +kernel, clean (by decide +kernel)⟩
theorem deletedRebound_passed : Passed deletedRebound :=
  ⟨by decide +kernel, by decide +kernel, clean (by decide +kernel)⟩

/-! ## 7. An alias rebound to another array -/

/-- `p` is rebound, its old value lives on in `q`. -/
def oldCopy := (sol[C]{
  a.push(); b.push(); uint[] storage p = a[0]; uint[] storage q = p; a.pop();
  p = b[0]; q.push(7); } : Prog C [] _)

def rebound := (sol[C]{
  a.push(); b.push(); uint[] storage p = a[0]; a.pop(); p = b[0]; p.push(7); } : Prog C [] _)

/-- Rebound before the pop, so never dangling. -/
def otherArray := (sol[C]{
  a.push(); b.push(); uint[] storage p = a[0]; p = b[0]; a.pop(); p.push(7); } : Prog C [] _)

theorem oldCopy_caught : Caught oldCopy := ⟨by decide +kernel, dirty (by decide +kernel)⟩
theorem rebound_passed : Passed rebound :=
  ⟨by decide +kernel, by decide +kernel, clean (by decide +kernel)⟩
theorem otherArray_cautious : Cautious otherArray := ⟨by decide +kernel, clean (by decide +kernel)⟩

open Lean Elab Command in
run_elab do
  for target in [``refutes, ``written_caught, ``copied_caught, ``assigned_caught,
      ``readOnly_passed, ``wordPop_passed, ``secondTurn_caught, ``thirdTurn_caught,
      ``reboundTurn_passed, ``thenPop_caught, ``elsePop_caught, ``reboundBranch_passed,
      ``callee_caught, ``nested_caught, ``parameter_caught, ``argument_caught,
      ``lateArgument_caught, ``returned_caught, ``receiver_caught,
      ``growing_passed, ``innerArray_caught, ``field_caught, ``fieldArray_caught,
      ``inMapping_cautious, ``innerPop_passed, ``deleted_caught, ``deletedReused_cautious,
      ``deletedRebound_passed, ``oldCopy_caught, ``rebound_passed, ``otherArray_cautious] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntCleanTailFlow
