import Solidity.Calculus.CallFrames.Parting
import Solidity.Calculus.WalkSyntax

/-!
# Mutation kills: call frames

Laws of two definitions of `Calculus/CallFrames/`, `LocPat.sym` and `Sym.same`, that
fail under a one-change mutant of the definition, although every module importing it
still checked (mutation run of the protocol in `docs/audits/direction-tools/mutation-run/`).
The docstrings name the change.
-/

namespace Solidity.Examples.MutationKills.CallFrames

open Solidity.CallFrames

variable {C : Contract} {Γ : Ctx}

/-- One step more is not a prefix. -/
theorem prefixes_snoc_self (s : Step C Γ) : (ds : List (Step C Γ)) →
    Step.prefixes (ds ++ [s]) ds = false
  | [] => rfl
  | d :: ds => by
    simp only [List.cons_append, Step.prefixes, prefixes_snoc_self s ds, Bool.and_false]

/-- `[*]` does not cover the container it is in: `log[*]` does not cover `log`.
Mutant: `LocPat.sym` reads `log[*]` as `log`. -/
theorem all_not_covers {R : RefTy} {k : PrimTy} {V : Ty} (it : IndexTy R k V)
    (b : LocPat C Γ (.ref R)) : (LocPat.all it b).sym.covers b.sym = false := by
  show (b.sym.base.same b.sym.base && Step.prefixes (b.sym.steps ++ [.any]) b.sym.steps) = false
  rw [prefixes_snoc_self, Bool.and_false]

/-- A log. -/
def Book : Contract := contract!{ uint[] log; }

/-- So `assignable log[*]` refuses `log.push();`, which writes `log`. -/
example : assigns (C := Book) (ps := []) (rs := []) [⟨_, .all (.arr .dyn) (.root "log" rfl)⟩]
    (.cons (.push (.loc (.root "log" rfl)) none rfl) .nil) = false := rfl

/-- `Sym.same` gives no condition under which two state variables share storage, whatever
the steps past them.  Mutant: `Sym.same` answers `some []`: they may in any state. -/
theorem roots_same_none {r r' : Name} (h : r ≠ r') (ds es : List (Step C Γ)) :
    Sym.same ⟨.root r, ds⟩ ⟨.root r', es⟩ = none :=
  if_neg h

/-- info: 'Solidity.Examples.MutationKills.CallFrames.all_not_covers' depends on axioms: [propext] -/
#guard_msgs in #print axioms all_not_covers
/-- info: 'Solidity.Examples.MutationKills.CallFrames.roots_same_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms roots_same_none

end Solidity.Examples.MutationKills.CallFrames
