import Solidity.GhostSpec.Erase
import Solidity.Examples.GhostSpec.Refusals
import Solidity.Examples.GhostState.History

/-!
# A ghost history, as declaration data

The contract and the invariant of `Examples/GhostState/History.lean`.  There
the annotated program of `deposit` is written by hand; here it is what the
data `decls` translates to, so the invariant proved there holds of it.
-/

namespace Solidity.Examples.GhostSpec.History

open Solidity.GhostState Solidity.GhostSpec
open Solidity.Examples.GhostState.History

/-- `ghost seq<int> history;`, and `ghost history := history + [v];` as the
first line of `deposit`. -/
def decls : GhostDecls where
  fields := [("history", .seq .int)]
  funs := [("deposit", [⟨{ before := 0 }, .assign "history"
    (.app2 .snoc (.raw (.name "history")) (.raw (.name "v")))⟩])]

/-! ## The translation

The elaborator does not reduce in the kernel, so its two programs, of
`deposit(v);` without and with the marker, are spliced as terms, as `sol{ … }`
splices one; the kernel then runs the rest of the translation. -/

/-- The block `deposit(v);` and its scope. -/
def call : Except GhostError ((ECtx × Nat) × List RawStmt) := callOf MatchedVault "deposit"

/-- The body with its markers, as the translation elaborates it. -/
def withMarkers : Except String ((Γ : Ctx) × Blk MatchedVault Γ) :=
  (do
    let (st, ss) ← call
    let (_, ls) ← decls.prepare MatchedVault ss (st.1.map (·.1)) []
    return ⟨_, ← marked MatchedVault ss st (marksOf ls)⟩ : Except GhostError _).mapError toString

/-- The elaborator's own program of the block. -/
def withoutMarkers : Except String ((Γ : Ctx) × Blk MatchedVault Γ) := do
  let (st, ss) ← call.mapError toString
  return ⟨_, ← (elabProgAtS.go MatchedVault 0 ss st).mapError (·.2)⟩

local syntax "spliced[" ident "]" : term

open Lean Elab Term Meta in
local elab_rules : term
  | `(spliced[$x]) => do
    elabAgainst (← `(MatchedVault)) fun q => `($x |>.map fun b => (Prog.quoteShared $q b.2.2).1)

def markedDeposit : Prog MatchedVault [.val .uint] [.val .uint] := spliced[withMarkers]

/-- The elaborator's program is the one of the contract's obligation. -/
example : (spliced[withoutMarkers] : Prog MatchedVault [.val .uint] [.val .uint]) =
    plainDeposit := rfl

/-- What the names of the line resolve to, as the guard below checks. -/
def lines : Lines := ⟨["history"], [.set "history" (.app2 .snoc (.var "history") (.read 0))]⟩

def resolved : Except GhostError (List (String × GTy) × List (Placing × ResCmd × List RawExpr)) := do
  let (st, ss) ← call
  decls.prepare MatchedVault ss (st.1.map (·.1)) []

#guard (resolved.toOption.map fun (fs, ls) => (fs.map (·.1), ls.map fun l => reprStr l.2.1)) ==
  some (lines.fields, lines.cmds.map fun c => reprStr c)

/-- **The hand-written annotated program** is what the last step of the
translation gives for these programs and lines, and its erasure is the
contract's own function. -/
theorem place_deposit :
    Prog.place (F := Fields) lines [] [] plainDeposit
        (outline ⟨[("deposit", [0])], [("deposit", 0)]⟩ markedDeposit) =
      .ok ⟨[], deposit, erase_deposit⟩ := by
  rfl

/-- The translation as a whole, printed. -/
def translated : Option String :=
  (decls.translateFun MatchedVault "deposit").toOption.map fun ⟨_, r⟩ =>
    Refusals.progStr [.user "v"] r.prog

#guard translated == some (Refusals.progStr [.user "v"] deposit)

/--
info: some "deposit { ghost :=; total += se1; total += se1; if (total == 7) { paid = true; } else { } } "
-/
#guard_msgs in #eval translated

/-! ## What it proves of the contract -/

/-- **`deposit` keeps the invariant**, stated of the contract without ghost
code: from a state where some history gives `total` as twice its sum, and
`paid` is unset, `paid` is unset after it. -/
theorem deposit_unpaid (σ : State MatchedVault [.val .uint]) (g : GSt Fields [])
    (h : inv.sat σ g) : (Solidity.GhostState.specModal .box plainDeposit notPaid).sat σ := by
  refine ((ghost_erasure.1 deposit σ g).2 .box notPaid).mp ?_
  have hk := deposit_keeps σ g h
  change Modality.box.afterRunTR _ (deposit.run σ g) at hk
  change Modality.box.afterRunTR _ (deposit.run σ g)
  cases hr : deposit.run σ g with
  | error e => rw [hr] at hk; exact hk
  | ok o => rw [hr] at hk; exact ⟨hk.1.2, hk.2⟩

/-- info: 'Solidity.Examples.GhostSpec.History.deposit_unpaid'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_unpaid

/-- info: 'Solidity.GhostSpec.holds_translate'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms holds_translate

/-- info: 'Solidity.GhostSpec.erase_translate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms erase_translate

end Solidity.Examples.GhostSpec.History
