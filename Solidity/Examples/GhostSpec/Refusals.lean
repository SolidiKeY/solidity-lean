import Solidity.GhostSpec.Translate

/-!
# Ghost code placed, and refused

Where the lines of a body with loops, blocks, calls and early returns stand in
the elaborated program; then one refused input per check.
-/

namespace Solidity.Examples.GhostSpec.Refusals

open Solidity.GhostState Solidity.GhostSpec

/-! ## Placed -/

/-- `ghost T;` a declaration, `ghost :=;` an assignment. -/
def ghostStr {ρ : GTy → Type} {F Δ Δ' : GCtx} : GhostStmt ρ F Δ Δ' → String
  | .set .. => "ghost :=;"
  | .decl T .. => s!"ghost {showTy T};"

mutual

/-- An annotated statement, its bodies annotated. -/
def stmtStr {C : Contract} {F : GCtx} {Γ Γ' : Ctx} {Δ : GCtx} (ns : List Var) :
    GStmt C F Γ Δ Γ' → String
  | .code s => s.toStr ns ++ " "
  | .ite c t e => s!"if ({c.toStr ns}) \{ {progStr ns t}} else \{ {progStr ns e}} "
  | .loop _ c b => s!"while ({c.toStr ns}) \{ {progStr ns b}} "
  | .block b => s!"\{ {progStr ns b}} "
  | .call f args ret b => s!"{f} \{ {progStr (ret.names ++ args.names) b}} "
  | .tryCall c _ ok err _ pnc other _ sb _ =>
    s!"try {c.fn} \{ {progStr [] sb}} ok \{ {progStr [] ok}} \
      \{ {progStr ns err}} \{ {progStr [] pnc}} \{ {progStr ns other}} "
  | _ => "… "

def progStr {C : Contract} {F : GCtx} {Γ Γ' : Ctx} {Δ Δ' : GCtx} (ns : List Var) :
    GProg C F Γ Δ Γ' Δ' → String
  | .nil => ""
  | .stmt s P => stmtStr ns s ++ progStr (s.erase.outNames ns) P
  | .ghost g P => s!"{ghostStr g} {progStr ns P}"

end

/-- Loops, blocks, calls, early returns, recursion and a call of itself. -/
def Bank : Contract := contract!{
  uint total; bool paid; mapping(uint => uint) balances;
  function add(uint v, uint8 w) public returns (uint r) {
    if (v == 0) { return 1; }
    for (uint i = 0; i < v; i++) { if (i == 5) { break; } total += 1; }
    { uint k = v; total += k; }
    return total;
  }
  function twice(uint v) public { add(v, 1); add(v, 2); }
  function self(uint v) public {
    try this.twice(v) { total = 1; } catch { unchecked { total += 1; } checked { total += 1; } }
  }
  function jump(uint v) public {
    while (total < v) { total += 1; if (total == 5) { break; } }
    try this.twice(v) { } catch (bytes memory b) { total = b.length; }
  }
  function fact(uint n) public returns (uint r) { if (n > 0) { r = fact(n - 1); } }
}

private def raw (x : String) : GhostExpr := .raw (.name x)
private def int : GhostTy := .int
private def uint : GhostTy := .ty (.named "uint")

/-- What the translation of `f`, with the ghost field `ghost int g;` and more,
says. -/
def show_ (f : String) (ls : List GhostLine) (more : List (String × GhostTy) := [])
    (g : String := f) (C : Contract := Bank) : IO Unit :=
  let G : GhostDecls := { fields := ("g", int) :: more, funs := [(g, ls)] }
  IO.println <| match G.translateFun C f with
  | .ok ⟨st, r⟩ => progStr (ECtx.toNCtx st.1).names r.prog
  | .error e => s!"refused: {e}"

/-- The line `cmd` before the first statement. -/
private def first (cmd : GhostCmd) : List GhostLine := [⟨{ before := 0 }, cmd⟩]

/-- `g := g + e` at a position. -/
private def bump (inside : List (Nat × Nat)) (before : Nat) (e : RawExpr) : GhostLine :=
  ⟨{ inside, before }, .assign "g" (.raw (.binop .add (.name "g") e))⟩

/-- In a branch, in a loop's body after its `break`, in a block, after an
early `return`, and inside the callee of a call. -/
def everywhere : List GhostLine :=
  [⟨{ before := 0 }, .decl int "n" (some (raw "v"))⟩,
    bump [(0, 0)] 0 (.num 1), bump [(1, 0)] 1 (.name "i"), bump [(2, 0)] 1 (.name "k"),
    bump [] 3 (.index (.name "balances") (.name "v")), bump [] 3 (.name "n")]

/--
info: uint result; add { ghost ghost int; if ((se1 == 0)) { ghost :=; se3 = 1; } else { uint se4
= 0; bool brk6 = false; while ((!brk6 && (se4 < se1))) { if (se4 == 5) { brk6 = true; } else { }
if (!brk6) { ghost :=; total += 1; } else { } if (!brk6) { se4++; } else { } } uint se5 = se1;
ghost :=; total += se5; ghost :=; ghost :=; se3 = total; } } result = se3;
-/
#guard_msgs (whitespace := lax) in #eval show_ "add" everywhere

-- The callee of a `try` that calls the contract itself, and its last clause.
/--
info: self { try twice { add(_, 1); add(_, 2); } ok { total = 1; } { total = total +% 1;
assert(total <= (total +% 1)); total += 1; } { total = total +% 1; assert(total <= (total +%
1)); total += 1; } { total = total +% 1; ghost :=; ghost :=; assert(total <= (total +% 1));
total += 1; } }
-/
#guard_msgs (whitespace := lax) in
#eval show_ "self" [bump [(0, 3), (0, 0)] 1 (.name "v"), bump [(0, 3), (1, 0)] 0 (.env .msgSender)]
/--
info: self { try twice { ghost :=; add(_, 1); add(_, 2); } ok { total = 1; } { total = total +%
1; assert(total <= (total +% 1)); total += 1; } { total = total +% 1; assert(total <= (total +%
1)); total += 1; } { total = total +% 1; assert(total <= (total +% 1)); total += 1; } }
-/
#guard_msgs (whitespace := lax) in
#eval show_ "self" (first (.assign "g" (raw "v"))) (g := "twice")

-- A block's own line, which reads a storage path, and a line of its callee.
/-- info: uint x = 1; twice { add(se1, 1); add(se1, 2); ghost :=; } ghost :=; -/
#guard_msgs in
#eval IO.println <| match ({ fields := [("g", int)], funs := [("twice", [bump [] 2 (.num 1)])] } :
    GhostDecls).translate Bank (sol_raw!{ uint x = 1; twice(x); }) ([], 1)
      [⟨{ before := 2 }, .assign "g" (.raw (.index (.name "balances") (.name "x")))⟩] with
  | .ok r => progStr [] r.prog
  | .error e => toString e

/-! ## Refused -/

-- An unknown ghost name, a duplicate one, one that shadows.
/-- info: refused: ghost line 1 of add: unknown ghost variable h -/
#guard_msgs in #eval show_ "add" (first (.assign "h" (raw "v")))
/-- info: refused: ghost line 1 of add: unknown name h -/
#guard_msgs in #eval show_ "add" (first (.assign "g" (raw "h")))
/-- info: refused: ghost field 2: the ghost name g is already declared -/
#guard_msgs in #eval show_ "add" [] (more := [("g", int)])
/-- info: refused: ghost line 1 of add: the ghost name g is already declared -/
#guard_msgs in #eval show_ "add" (first (.decl int "g" none))
/-- info: refused: ghost field 2: the ghost name total shadows a runtime name -/
#guard_msgs in #eval show_ "add" [] (more := [("total", int)])
/-- info: refused: ghost line 1 of add: the ghost name v shadows a runtime name -/
#guard_msgs in #eval show_ "add" (first (.decl int "v" none))
-- A declaration ends with its block.
/-- info: refused: ghost line 2 of add: the ghost variable n is not in scope here -/
#guard_msgs in #eval show_ "add" [⟨⟨[(0, 0)], 0⟩, .decl int "n" none⟩, bump [] 1 (.name "n")]
-- A type the core has no ghost type for.
/-- info: refused: ghost field 2: uint8 has no ghost type: only full-width types have one -/
#guard_msgs in #eval show_ "add" [] (more := [("h", .ty (.named "uint8"))])
/-- info: refused: ghost field 2: uint[] has no ghost type: it is a reference type -/
#guard_msgs in #eval show_ "add" [] (more := [("h", .seq (.ty (.array (.named "uint"))))])
-- An ill-typed right-hand side.
/-- info: refused: ghost line 1 of add: a bool where a ghost int is expected -/
#guard_msgs in #eval show_ "add" (first (.assign "g" (raw "paid")))
/-- info: refused: ghost line 1 of add: a ghost int where a uint is expected -/
#guard_msgs in #eval show_ "add" (first (.assign "h" (raw "g"))) (more := [("h", uint)])
/-- info: refused: ghost line 1 of add: a bool where a ghost int is expected -/
#guard_msgs in #eval show_ "add" (first (.assign "h" (.app2 .snoc (raw "h") (raw "paid"))))
  (more := [("h", .seq .int)])
-- A line of a function that is not called here is checked too.
/-- info: refused: ghost line 1 of add: a bool where a ghost int is expected -/
#guard_msgs in #eval show_ "fact" (first (.assign "g" (raw "paid"))) (g := "add")
-- Runtime code that reads a ghost variable.
def Reads : Contract := contract!{
  uint total;
  function f() public { total = 1; if (total > 0) { total = g; } }
}
/-- info: refused: statement 2 of f: runtime code uses the name of the ghost variable g -/
#guard_msgs in #eval show_ "f" [] (C := Reads)
-- A ghost assignment to a runtime variable.
/-- info: refused: ghost line 1 of add: a ghost assignment to the runtime variable total -/
#guard_msgs in #eval show_ "add" (first (.assign "total" (.raw (.num 1))))
/-- info: refused: ghost line 1 of add: a ghost assignment to the runtime variable v -/
#guard_msgs in #eval show_ "add" (first (.assign "v" (.raw (.num 1))))
-- Ghost code that calls, reverts or loops.
/-- info: refused: ghost line 1 of add: ghost code cannot call: twice(…) -/
#guard_msgs in #eval show_ "add" (first (.assign "g" (.raw (.call "twice" [.num 1]))))
/-- info: refused: ghost line 1 of add: ghost code cannot call or write inside a runtime read -/
#guard_msgs in
#eval show_ "add" [bump [] 0 (.index (.name "balances") (.incDec .postInc (.name "v")))]
/-- info: refused: ghost line 1 of add: ghost code cannot call: twice(…) -/
#guard_msgs in #eval show_ "add" (first (.stmt (.call (.name "twice") [.num 1])))
/-- info: refused: ghost line 1 of add: ghost code cannot revert: revert -/
#guard_msgs in #eval show_ "add" (first (.stmt .revert))
/-- info: refused: ghost line 1 of add: ghost code cannot revert: require -/
#guard_msgs in #eval show_ "add" (first (.stmt (.require (.bool true))))
/-- info: refused: ghost line 1 of add: ghost code cannot loop: while -/
#guard_msgs in #eval show_ "add" (first (.stmt (.whileLoop {} (.bool true) [])))
-- A position that cannot carry ghost code.
/-- info: refused: ghost line 1 of add: the head of a `for` loop cannot carry ghost code -/
#guard_msgs in #eval show_ "add" [bump [(1, 1)] 0 (.num 1)]
/--
info: refused: ghost line 1 of add: a statement with no block in it cannot carry ghost code
-/
#guard_msgs (whitespace := lax) in #eval show_ "add" [bump [(3, 0)] 0 (.num 1)]
/--
info: refused: ghost line 1 of add: the position is past the end of a block of 4 statements
-/
#guard_msgs (whitespace := lax) in #eval show_ "add" [bump [] 9 (.num 1)]
/--
info: refused: ghost line 1 of add: a ghost line of add was dropped with the code around it: it
is unreachable, or add is not inlined here
-/
#guard_msgs (whitespace := lax) in #eval show_ "add" [bump [] 4 (.num 1)]
/--
info: refused: ghost line 1 of fact: fact is recursive: ghost code in it, or in what it calls,
is not placed
-/
#guard_msgs (whitespace := lax) in #eval show_ "fact" [bump [] 0 (.num 1)]
/--
info: refused: ghost line 1 of jump: the elaborated program has no place for the line: no
runtime statement follows it in its block, after a `break` or `continue`
-/
#guard_msgs (whitespace := lax) in #eval show_ "jump" [bump [(0, 0)] 2 (.num 1)]
/--
info: refused: ghost line 1 of jump: this `catch` clause first binds its data: a line in it
stands at 1 or later
-/
#guard_msgs (whitespace := lax) in #eval show_ "jump" [bump [(1, 3)] 0 (.num 1)]

end Solidity.Examples.GhostSpec.Refusals
