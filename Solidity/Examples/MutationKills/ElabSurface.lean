import Solidity.Syntax.Elab.Surface.Elab

/-!
# Mutation kills: the surface elaborator

Each theorem or checked example fixes behaviour of a definition of
`Syntax/Elab/Surface/Elab.lean` that some one-change mutant of it breaks, although
`Surface/Plain.lean` and `Examples/Semantics/Surface/ElabCompare.lean`, the modules
using it, still checked.  The comments name the changes.  `join_nil` holds for every
surface program, the two laws of `withOF` for embedded intrinsic programs only; the
examples print what the elaborator makes of one body each, or its refusal, and say
nothing of other bodies.
-/

namespace Solidity.Examples.MutationKills.ElabSurface

variable {C : Contract}

/-! ### Laws of `XProg.join` and `XProg.withOF` -/

/-- Nothing joined on the right changes nothing.  Mutants: `join` drops a `return`, or
a block, of its first sequence. -/
theorem join_nil : {Γ Δ : Ctx} → (P : XProg C Γ Δ) → P.join .nil = P
  | _, _, .nil => rfl
  | _, _, .cons s P => congrArg (XProg.cons s) (join_nil P)

/-- Guarding an embedded intrinsic program is embedding production's guarded one, in
each overflow mode, in a self-call's frame or not.  Mutants: `XProg.withOF` drops a
guard, its mode or its self-call flag, or leaves a statement or the rest unguarded;
`XStmt.withOF` does not enter an intrinsic statement; `XStmt.guard` forgets its guard. -/
theorem surface_withOF (o : OFMode) (sf : Bool) :
    {Γ Δ : Ctx} → (P : Prog C Γ Δ) → P.surface.withOF o sf = (P.withOF o sf).surface
  | _, _, .nil => by simp only [Prog.surface, XProg.withOF, Prog.withOF]
  | _, _, .cons s P => by
    simp only [Prog.surface, XProg.withOF, Prog.withOF, XStmt.guard, XStmt.withOF,
      surface_withOF o sf P]
    cases s.guard <;> rfl

/-- The same inside a surface block, which the elaborator itself does not emit.
Mutant: `XStmt.withOF` leaves a block unguarded. -/
theorem block_withOF (o : OFMode) (sf : Bool) {Γ Δ : Ctx} (P : Prog C Γ Δ) :
    (XStmt.block P.surface).withOF o sf = .block (P.withOF o sf).surface := by
  rw [XStmt.withOF, surface_withOF]

/-! ### Surface programs as text -/

def braces (ss : List String) : String := s!"\{ {" ".intercalate ss} }"

mutual

/-- A surface statement as text; a loop's condition prefix stands before its condition. -/
def showStmt {Γ Γ' : Ctx} (ns : List Var) : XStmt C Γ Γ' → String
  | .stmt s => s.toStr ns
  | .ite c t e => s!"if ({c.toStr ns true}) {braces (showProg ns t)} else {braces (showProg ns e)}"
  | .block b => braces (showProg ns b)
  | .loop a pre c b u =>
    s!"{a.toStr ns}for (; {pre.toStr ns} {c.toStr (pre.outNames ns) true}; {u.toStr ns}) \
      {braces (showProg ns b)}"
  | .doWhile a b pre c =>
    s!"{a.toStr ns}do {braces (showProg ns b)} \
      while ({pre.toStr ns} {c.toStr (pre.outNames ns) true});"
  | .brk => "break;"
  | .cont => "continue;"
  | .ret => "return;"

def showProg {Γ Γ' : Ctx} (ns : List Var) : XProg C Γ Γ' → List String
  | .nil => []
  | .cons s P =>
    showStmt ns s :: showProg (match s with | .stmt s => s.outNames ns | _ => ns) P

end

def Box : Contract := contract!{
  uint total;
  function next(uint a) internal returns (uint b) { b = a + 1; }
}

/-- The frame of a body: a return variable `r` and two parameters. -/
def frame : ECtx := [("r", .val .uint 256 []), ("n", .val .uint 256 []), ("z", .val .int 256 [])]

/-- A body returning `r`, elaborated to a surface program in `frame` and shown. -/
def body (ss : List RawStmt) (sc : ElabScope := {funs := Box.funs, top := false}) : IO Unit :=
  IO.println <| match (do
      let ss ← freshenBlocks ["total"] (frame.map Prod.fst) ss
      (elabXStmts Box (some ["r"]) false false frame.toNCtx.names frame.toNCtx.ctx ss).runFrom' sc
        (frame, RawStmt.maxIdxs ss + 1)) with
    | .error e => s!"refused: {e}"
    | .ok X => "\n".intercalate (showProg frame.toNCtx.names X.prog)

/-! ### Which statements take the surface path -/

-- Mutant: `needsSurface` does not look for `do … while`.
/--
info: do { r = 1; } while ( r < n);
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{ do { r = 1; } while (r < n); })

-- A lowered `loop` is a surface loop.  Mutant: `needsSurface` does not look for it.
/--
info: for (;  r < n; ) {  }
-/
#guard_msgs (whitespace := lax) in
#eval body [.loop {} (.binop .lt (.name "r") (.name "n")) []]

-- A lowered `loop`'s effectful condition is refused.  Mutant: it is read inside the loop,
-- as a `while`'s.
/--
info: refused: r++ < n: a loop's condition needs a statement before it (an effect, a call, a cast, a
  narrow operation or a constructor), and is evaluated again each iteration
-/
#guard_msgs (whitespace := lax) in
#eval body [.loop {} (.binop .lt (.incDec .postInc (.name "r")) (.name "n")) []]

/-! ### `checked { … }` and `ignoringOverflow { … }` -/

-- Each operation is guarded where it runs, and the jumps stay.  Mutants: no guards at
-- all; none on the condition, the body, an `if`'s condition or a branch; `break` and
-- `continue` exchanged; the else-branch forgets the loop.
/--
info: for (; assert(r <= (r +% 1)); (r + 1) < n; ) { assert(r <= (r +% 2)); r = r + 2; assert(r <= (r +%
  3)); if ((r + 3) == n) { assert(r <= (r +% 4)); r = r + 4; break; } else { assert(r <= (r +%
  5)); r = r + 5; continue; } }
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{ checked { while (r + 1 < n) { r = r + 2;
  if (r + 3 == n) { r = r + 4; break; } else { r = r + 5; continue; } } } })

-- Mutants: a `for`'s update, or a `do … while`'s body or condition, unguarded.
/--
info: do { assert(r <= (r +% 1)); r = r + 1; } while (assert(r <= (r +% 2)); (r + 2) < n);
for (;  r < n; assert(r <= (r +% 3)); r = r + 3;) { r = 4; }
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{ checked { do { r = r + 1; } while (r + 2 < n);
  for (; r < n; r = r + 3) { r = 4; } } })

-- Mutant: a condition's captures unguarded.
/--
info: for (; uint se1 = n; uint se2; assert(r <= (r +% 1)); se2 = r++; se2 < se1; ) { r = 1; }
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{ checked { while (r++ < n) { r = 1; } } })

-- Mutant: a condition is guarded as in `checked` in either mode.
/--
info: for (; if (r <= (r +% 1)) { } else { assume(false); } (r + 1) < n; ) { r = 2; }
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{ ignoringOverflow { while (r + 1 < n) { r = 2; } } })

-- In a self-call's callee a failed check reverts with its panic data.  Mutants: the flag
-- is lost, at the block or at a condition.
/--
info: for (; if (r <= (r +% 1)) { } else {
  revert(hex"4e487b710000000000000000000000000000000000000000000000000000000000000011"); } (r + 1)
  < n; ) { r = 2; }
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{ checked { while (r + 1 < n) { r = 2; } } })
  {funs := [], top := false, selfFrame := true}

-- The same where failure data is kept.  Mutant: only a self-call counts.
/--
info: for (; if (r <= (r +% 1)) { } else {
  revert(hex"4e487b710000000000000000000000000000000000000000000000000000000000000011"); } (r + 1)
  < n; ) { r = 2; }
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{ checked { while (r + 1 < n) { r = 2; } } })
  {funs := [], top := false, retainFailureData := true}

-- Nested in the same mode, the guards are made once.  Mutants: it is refused; the mode is
-- not recorded, so they are made twice; the loop around is
-- forgotten, by either block.
/--
info: for (;  r < n; ) { assert(r <= (r +% 1)); r = r + 1; break; }
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{ while (r < n) { checked { checked { r = r + 1; break; } } } })

-- Mutant: the two modes nest.
/--
info: refused: `checked { … }` and `ignoringOverflow { … }` do not nest in each other
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{ checked { ignoringOverflow { while (r < n) { } } } })

-- Mutant: `checked` is accepted in `unchecked`.
/--
info: refused: `checked { … }` inside `unchecked { … }`: its operations wrap there
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{ unchecked { checked { while (r < n) { } } } })

/-! ### `unchecked { … }` -/

-- Mutants: conditions stay checked, or a `return`ed value, what follows a loop, or a
-- nested block does.
/--
info: for (;  (r +% 1) < n; ) { r = r +% 2; return; }
r = r +% 3;
for (;  r < n; ) { r = r +% 4; }
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{ unchecked { while (r + 1 < n) { return r + 2; } r = r + 3;
  { while (r < n) { r = r + 4; } } } })

-- Mutants: a `for`'s initialiser or update, or a `do … while`'s body, stays checked.
/--
info: uint i = n +% 1;
for (;  i < n; i = i +% 2;) {  }
do { r = r +% 3; } while ( (r +% 4) < n);
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{ unchecked { for (uint i = n + 1; i < n; i = i + 2) { }
  do { r = r + 3; } while (r + 4 < n); } })

-- Mutant: the body of a loop whose condition has an effect stays checked.
/--
info: for (; uint se1 = n; uint se2; se2 = next(r); se2 < se1; ) { r = r +% 2; }
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{ unchecked { while (next(r) < n) { r = r + 2; } } })

-- A signed negation wraps too.  Mutant: the scope is not marked `unchecked`.
/--
info: for (;  r < n; ) { uint se1 = uint(z); int se2 = int(0 -% se1); z = se2; }
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{ unchecked { while (r < n) { z = -z; } } })

/-! ### Captures and annotations -/

-- A condition's captures are in scope in the branches and after the `if`.  Mutants: their
-- names are lost in one or the other.
/--
info: uint se1 = n;
uint se2;
se2 = next(r);
if (se2 < se1) { r = n; return; } else {  }
r = n;
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{ if (next(r) < n) { return n; } r = n; })

-- Mutants: a loop's annotation is not read, or lost with a `while` or in `checked`.
/--
info: /// @custom:key invariant r <= n /// @custom:key decreases n - r for (;  r < n; ) { r = 1; }
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{ checked {
  /// @custom:key invariant r <= n
  /// @custom:key decreases n - r
  while (r < n) { r = 1; } } })

-- Mutant: a `for`'s annotation is lost.
/--
info: /// @custom:key invariant r <= n /// @custom:key decreases n - r for (;  r < n; ) { r = 1; }
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{
  /// @custom:key invariant r <= n
  /// @custom:key decreases n - r
  for (; r < n; ) { r = 1; } })

-- Mutant: a `do … while`'s annotation is lost.
/--
info: /// @custom:key invariant r <= n /// @custom:key decreases n - r do { r = 1; } while ( r < n);
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{
  /// @custom:key invariant r <= n
  /// @custom:key decreases n - r
  do { r = 1; } while (r < n); })

-- A condition left out is `true`.  Mutant: it is `false`.
/--
info: for (;  true; ) { break; }
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{ for (;;) { break; } })

/-! ### Jumps belong to the loop around them -/

-- Mutant: it is accepted.
/--
info: refused: `continue` outside a loop
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{ if (n > 1) { continue; } })

-- Mutant: a block forgets the loop.
/--
info: for (;  r < n; ) { break; }
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{ while (r < n) { { break; } } })

-- Mutant: `unchecked` forgets the loop.
/--
info: for (;  r < n; ) { break; }
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{ while (r < n) { unchecked { break; } } })

/-! ### Locals end with their scope -/

-- Mutant: a block's locals stay.
/--
info: refused: unknown name t
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{ { uint t = 1; while (r < n) { } } r = t; })

-- Mutant: an `unchecked` block's locals stay.
/--
info: refused: unknown name t
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{ unchecked { uint t = 1; while (r < n) { } } r = t; })

-- Mutant: an else-branch's locals stay.
/--
info: refused: unknown name t
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{ if (r < n) { } else { uint t = 1; return t; } r = t; })

-- Mutant: a `while` body's locals stay.
/--
info: refused: unknown name t
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{ while (r < n) { uint t = 1; } r = t; })

-- Mutant: a `for`'s own locals stay.
/--
info: refused: unknown name i
-/
#guard_msgs (whitespace := lax) in
#eval body (sol_raw!{ for (uint i = 0; i < n; ) { } r = i; })

/-! ### A block outside a function -/

-- Nothing is guarded that the block does not ask for.  Mutant: `elabLowered` adds overflow
-- checks.
/--
info: { bool ret = false; { bool brk = false; bool cnt = false; bool go = true; while (go) { go = total
  < 3; if (go) { total = total + 1; cnt = false; if (!ret && !brk) { } else { } go = !ret && !brk;
  } else { } } } if (!ret) { } else { } }
-/
#guard_msgs (whitespace := lax) in
#eval IO.println <| match elabLowered Box (sol_raw!{ while (total < 3) { total = total + 1; } }) with
  | .error e => s!"refused: {e}"
  | .ok s => s.toStr []

/-! ### Axioms -/

/-- info: 'Solidity.Examples.MutationKills.ElabSurface.join_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.ElabSurface.join_nil
/-- info: 'Solidity.Examples.MutationKills.ElabSurface.surface_withOF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.ElabSurface.surface_withOF
/-- info: 'Solidity.Examples.MutationKills.ElabSurface.block_withOF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.ElabSurface.block_withOF

end Solidity.Examples.MutationKills.ElabSurface
