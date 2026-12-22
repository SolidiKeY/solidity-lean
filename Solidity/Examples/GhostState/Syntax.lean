import Solidity.Calculus.GhostState.Syntax
import Solidity.Syntax.Splice

/-!
# Ghost code runs, and erases

```solidity
contract Counter {
    uint total;
    // ghost seq<int> history;  ghost map<uint, int> last;
}
```

Ghost code alone, on a ghost state of its own; then a runtime program with
ghost code in it, whose erasure is the program without.
-/

namespace Solidity.Examples.GhostState.Syntax

open Solidity.GhostState

def Counter : Contract := contract!{ uint total; }

/-- `ghost seq<int> history; ghost map<uint, int> last;` -/
abbrev Fields : GCtx := [.seq .int, .map .uint .int]

private abbrev history {Δ : GCtx} : GVar Fields Δ (.seq .int) := .field .here
private abbrev last {Δ : GCtx} : GVar Fields Δ (.map .uint .int) := .field (.there .here)

/-! ## Ghost code alone -/

/-- One runtime read, of an `int`: the amount paid in. -/
inductive Amount : GTy → Type where
  | amount : Amount .int

/-- The amount is five. -/
def five : {T : GTy} → Amount T → T.Den
  | _, .amount => (5 : Int)

private def seven : PrimTy.uint.Denote := ⟨7, rfl⟩

/-- `ghost int n = amount; history = history + [n]; last[7] = n * 2; ghost int k;` -/
def record : GhostCode Amount Fields [] [.int, .int] :=
  .cons (.decl .int (.user "n") (some (.read .amount)))
    (.cons (.set history (.snoc (.var history) (.var (.local .here))))
      (.cons (.set last (.store (.var last) (.lit seven) (.op .mul (.var (.local .here)) (.num 2))))
        (.cons (.decl .int (.user "k") none) .nil)))

private def start : GSt Fields [] := ⟨GEnv.dflt Fields, ()⟩

private def value {T : GTy} (e : GExp Amount Fields [.int, .int] T) : T.Den :=
  e.eval five (record.run five start)

#guard value (.sum (.var history)) = (5 : Int)
#guard value (.len (.var history)) = (1 : Int)
#guard value (.select (.var last) (.lit seven)) = (10 : Int)
-- An unset key, an uninitialized local and a read past the end are defaults.
#guard value (.select (.var last) (.lit ⟨8, rfl⟩)) = (0 : Int)
#guard value (.var (.local .here)) = (0 : Int)
#guard value (.at (.var history) (.num 1)) = (0 : Int)
#guard value (.fst (.mk (.toInt (.lit seven)) (.empty (T := .int)))) = (7 : Int)
-- The locals end with their scope; what was assigned outside it stays.
#guard ((record.run five start).drop record.ext).get history = [(5 : Int)]

/-! ## A program with ghost code -/

/-- `total = 1;` -/
def plain : Prog Counter [] [] := sol[Counter]{ total = 1; }

/-- `total`, read by ghost code. -/
def total : Read Counter [] (.val .uint) :=
  .val (.app2 .find (.app0 .storage) (.app0 (.root "total" rfl)))

/-- `{ ghost history := history + [total]; total = 1; }` -/
def annotated : GProg Counter Fields [] [] [] [] :=
  .stmt (.block (.ghost (.set history (.snoc (.var history) (.toInt (.read total))))
    (GProg.ofProg plain))) .nil

example : annotated.erase = .cons (.block plain) .nil :=
  congrArg (fun P => Prog.cons (.block P) .nil) (GProg.erase_ofProg plain)
example : annotated.gext = .refl := rfl

#guard total.eval (State.init Counter) = (⟨0, rfl⟩ : PrimTy.uint.Denote)

end Solidity.Examples.GhostState.Syntax
