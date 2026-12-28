import Solidity.GhostSpec.Translate

/-!
# Ghost code at the edges of a program

A dead call does not stand for a placed line; a runtime condition that looks
like a marker is runtime code; modifiers and the constructor are runtime code;
the `result` a function's call declares is no name of the source.
-/

namespace Solidity.Examples.GhostSpec.Boundaries

open Solidity.GhostState Solidity.GhostSpec

/-- `2 ^ 255`, the number of the first marker, compared to itself in `big`. -/
def Edges : Contract := contract!{
  uint total; uint[] xs;
  modifier atLeast(uint a) { require(total >= a); _; }
  function f() internal returns (uint[] storage r) { r = xs; total += 1; }
  function dead() public { return; f(); }
  function live() public { f(); }
  function two(uint v) public returns (uint) { return v; }
  function big(uint v) public {
    if (57896044618658097711785492504343953926634992332820282019728792003956564819968 ==
        57896044618658097711785492504343953926634992332820282019728792003956564819968) {
      total = v;
    }
  }
}

mutual

/-- How many ghost statements an annotated statement holds in its branches and
its callee. -/
def stmtGhosts {C : Contract} {F : GCtx} {Γ Γ' : Ctx} {Δ : GCtx} : GStmt C F Γ Δ Γ' → Nat
  | .ite _ t e => ghosts t + ghosts e
  | .call _ _ _ b => ghosts b
  | _ => 0

def ghosts {C : Contract} {F : GCtx} {Γ Γ' : Ctx} {Δ Δ' : GCtx} : GProg C F Γ Δ Γ' Δ' → Nat
  | .nil => 0
  | .stmt s P => stmtGhosts s + ghosts P
  | .ghost _ P => ghosts P + 1

end

/-- The ghost lines the translation of `f` places, or its error. -/
def show_ (f : String) (G : GhostDecls) (C : Contract := Edges) : IO Unit :=
  IO.println <| match G.translateFun C f with
  | .ok ⟨_, r⟩ => s!"{ghosts r.prog} placed"
  | .error e => s!"refused: {e}"

/-- `x := x + 1` before statement `before`, in the blocks `inside`. -/
private def inc (x : String) (before : Nat) (inside : List (Nat × Nat) := []) : GhostLine :=
  ⟨{ inside, before }, .assign x (.raw (.binop .add (.name x) (.num 1)))⟩

/-! ## A function with no call of its own -/

/--
info: refused: ghost line 1 of f: no call of f is left in the elaborated block, and f returns a
reference: translate a block that calls it
-/
#guard_msgs (whitespace := lax) in
#eval show_ "dead" { fields := [("g", .int)], funs := [("f", [inc "g" 0])] }
/-- info: 1 placed -/
#guard_msgs in #eval show_ "live" { fields := [("g", .int)], funs := [("f", [inc "g" 0])] }

/-! ## A runtime condition like a marker -/

/-- info: 0 placed -/
#guard_msgs in #eval show_ "big" {}
/-- info: 3 placed -/
#guard_msgs in #eval show_ "big"
  { fields := [("g", .int)], funs := [("big", [inc "g" 0, inc "g" 0 [(0, 0)], inc "g" 1])] }

/-! ## Modifiers and the constructor -/

private def atLeast (e : RawExpr) (body : List RawStmt := []) : ModApp :=
  { name := "atLeast", params := [("a", .prim .uint)], args := [e], body }

/-- `Edges` with a modifier on `two`, or with a constructor that has one. -/
private def onTwo (m : ModApp) : Contract :=
  { Edges with funs := Edges.funs.map fun (f, d) => (f, if f == "two" then { d with mods := [m] } else d) }
private def onCtor (m : ModApp) : Contract :=
  { Edges with ctor := some { params := [], body := [], mods := [m] } }

/-- `ghost int n;` in `two`, and a ghost field `g`. -/
private def local_ : GhostDecls :=
  { fields := [("g", .int)], funs := [("two", [⟨{ before := 0 }, .decl .int "n" none⟩])] }

/--
info: refused: the contract: in a modifier of two, runtime code uses the name of the ghost
variable n
-/
#guard_msgs (whitespace := lax) in #eval show_ "two" local_ (onTwo (atLeast (.name "n")))
/-- info: refused: the contract: runtime code uses the name of the ghost variable g -/
#guard_msgs in #eval show_ "two" local_ (onCtor (atLeast (.name "g")))
/-- info: refused: the contract: runtime code uses the name of the ghost variable g -/
#guard_msgs in #eval show_ "two" local_ (onCtor (atLeast (.num 1) [.require (.name "g")]))

/-! ## The `result` of a function's own call -/

/-- info: 1 placed -/
#guard_msgs in #eval show_ "two"
  { fields := [("result", .int)], funs := [("two", [inc "result" 0])] }
/-- info: 1 placed -/
#guard_msgs in #eval show_ "live"
  { fields := [("result", .int)], funs := [("f", [inc "result" 0]), ("two", [inc "result" 0])] }

end Solidity.Examples.GhostSpec.Boundaries
