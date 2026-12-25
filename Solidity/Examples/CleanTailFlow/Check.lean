import Solidity.Typing.CleanTailFlow
import Solidity.Typing.Constructibility
import Solidity.Calculus.Surface

/-! What the flow-sensitive clean-tail check accepts and refuses
(`Prog.exposesNoneFlow`), beside the flow-insensitive one. -/

namespace Solidity.Examples.CleanTailFlow

local instance : InContract := ⟨Tokens⟩

open scoped Scoped

/-! ## One path -/

/-- An alias in scope of a `pop` and not used again. -/
def unusedAfterPop := sol[Tokens]{ Token storage r = tokens.push(); tokens.pop(); }

example : unusedAfterPop.exposesNoneFlow = true := by decide
example : unusedAfterPop.exposesNone = false := by decide

/-- Reading through the dangling alias is not a write. -/
example : (sol{ Token storage r = tokens.push(); tokens.pop(); uint y = r.value; } :
    Prog Tokens [] _).exposesNoneFlow = true := by decide

/-- The write that a `pop` left dangling. -/
example : (sol{ Token storage r = tokens.push(); tokens.pop(); r.value = 7; } :
    Prog Tokens [] _).exposesNoneFlow = false := by decide

/-- Through an alias bound to the dangling one as well. -/
example : (sol{ Token storage r = tokens.push(); tokens.pop(); Token storage q = r; q.value = 7; } :
    Prog Tokens [] _).exposesNoneFlow = false := by decide

/-- Rebound to live storage after the `pop`, it may be written through. -/
def rebound := sol[Tokens]{
  Token storage r = tokens.push(); tokens.pop(); r = tokens.push(); r.value = 7; }

example : rebound.exposesNoneFlow = true := by decide
example : rebound.exposesNone = false := by decide

/-- `delete` releases as `pop` does. -/
example : (sol{ Token storage r = tokens.push(); delete tokens; r.value = 7; } :
    Prog Tokens [] _).exposesNoneFlow = false := by decide

/-! ## Joins -/

/-- **Conservative at a branch**: `r` is the first token, which the `pop` in
the branch does not reach, but the check does not tell elements apart. -/
example : (sol{ Token storage r = tokens[0]; if (tokens.length > 3) { tokens.pop(); }
    r.value = 7; } : Prog Tokens [] _).exposesNoneFlow = false := by decide

/-- Rebinding in one branch is not enough. -/
example : (sol{ Token storage r = tokens.push(); tokens.pop();
    if (tokens.length > 3) { r = tokens[0]; } r.value = 7; } :
    Prog Tokens [] _).exposesNoneFlow = false := by decide

/-- Rebinding in both is. -/
example : (sol{ Token storage r = tokens.push(); tokens.pop();
    if (tokens.length > 3) { r = tokens[0]; } else { r = tokens.push(); } r.value = 7; } :
    Prog Tokens [] _).exposesNoneFlow = true := by decide

/-- **Conservative at a loop**: the body runs once, but the check joins its end
with its start, where `r` may then dangle. -/
example : (sol{ uint i = 0; Token storage r = tokens.push();
    /// @custom:key unwind 1
    while (i < 1) { r.value = 7; tokens.pop(); i++; } } :
    Prog Tokens [] _).exposesNoneFlow = false := by decide

/-- The fixpoint: `r` counts as stale after the first `pop`, and `q` is rebound
before each write. -/
example : (sol{ uint i = 0; Token storage r = tokens.push(); Token storage q = tokens.push();
    /// @custom:key unwind 3
    while (i < 3) { q.value = 7; tokens.pop(); q = tokens.push(); i++; } } :
    Prog Tokens [] _).exposesNoneFlow = true := by decide

/-! ## Calls -/

def Shop : Contract := contract!{
  Token[] tokens;
  function removeLast() { tokens.pop(); }
  function noop() { }
  function tryRemove() { try this.removeLast() { } catch { } }
  function first() returns (Token storage r) { r = tokens[0]; }
  function set(Token storage t) { t.value = 7; }
  function read(Token storage t) returns (uint v) { v = t.value; }
}

/-- The callee's `pop` leaves the caller's alias dangling: it may be read … -/
def readAfterCall := sol[Shop]{
  Token storage r = tokens.push(); removeLast(); uint y = read(r); }

example : readAfterCall.exposesNoneFlow = true := by decide
example : readAfterCall.exposesNone = false := by decide

/-- … but not written through, -/
def writeAfterCall := sol[Shop]{ Token storage r = tokens.push(); removeLast(); r.value = 7; }

example : writeAfterCall.exposesNoneFlow = false := by decide

/-- … nor passed to a callee that writes through its parameter. -/
def passAfterCall := sol[Shop]{ Token storage r = tokens.push(); removeLast(); set(r); }

example : passAfterCall.exposesNoneFlow = false := by decide

/-- A returned alias is live again. -/
def returnedAlias := sol[Shop]{
  Token storage r = tokens.push(); removeLast(); r = first(); set(r); }

example : returnedAlias.exposesNoneFlow = true := by decide

/-! ## Left to `ctSafe`

A `try` is refused with a stale alias in scope, even one it does not use, and
otherwise read as `exposesNone` reads it. -/

def tryAlone := sol[Shop]{ try this.removeLast() { } catch { } }

example : tryAlone.exposesNoneFlow = true := by decide

def tryBesideAlias := sol[Shop]{
  Token storage r = tokens.push(); try this.removeLast() { } catch { } }

example : tryBesideAlias.exposesNoneFlow = false := by decide

/-- In a callee, too, while the caller holds the alias. -/
def tryInCallee := sol[Shop]{ Token storage r = tokens.push(); tryRemove(); }

example : tryInCallee.exposesNoneFlow = false := by decide

/-- A `try` that releases nothing, beside a stale alias it does not use. -/
def tryBesideStale := sol[Shop]{
  Token storage r = tokens.push(); tokens.pop(); try this.noop() { } catch { } }

example : tryBesideStale.exposesNoneFlow = false := by decide

end Solidity.Examples.CleanTailFlow
