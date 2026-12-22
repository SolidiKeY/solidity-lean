import Solidity.Calculus.LabelledOld.Rules
import Lean.PrettyPrinter.Delaborator.Builtins

/-!
# The rules of labelled programs, as they print

`dl{ labelled Λ, θ ⊢ [ P ] post ⇝ φ }` is `Derives θ Λ P post φ`, and a labelled program
prints with its marks as Dafny writes them: `label L: ω`, `assert A; ω`,
`if (c) { P₁ } else { P₂ } ω`, `while (c) invariant (I) { P } ω`.
-/

namespace Solidity.LabelledOld

open Lean PrettyPrinter

declare_syntax_cat labelled_prog

/-- The empty program. -/
scoped syntax "skip" : labelled_prog
scoped syntax "‹" term "›" : labelled_prog
scoped syntax "{" term "} " labelled_prog : labelled_prog
scoped syntax "label " term ": " labelled_prog : labelled_prog
scoped syntax "assert " term "; " labelled_prog : labelled_prog
scoped syntax "if " "(" term ")" " { " labelled_prog " } " "else" " { " labelled_prog " } "
  labelled_prog : labelled_prog
scoped syntax "while " "(" term ")" " invariant " "(" term ")" " { " labelled_prog " } " labelled_prog :
  labelled_prog

/-- A labelled program. -/
scoped syntax "dl{" &"labelled " labelled_prog " }" : term
/-- What the rules leave of `[ P ] post` with the labels `Λ` in scope. -/
scoped syntax "dl{" &"labelled " term ", " term " ⊢ " "[ " labelled_prog " ] " term " ⇝ " term " }" : term

macro_rules
  | `(dl{ labelled skip }) => `(Labelled.nil)
  | `(dl{ labelled ‹$P› }) => `(($P : Labelled _ _ _))
  | `(dl{ labelled {$P} $Q }) => `(Labelled.code $P dl{ labelled $Q })
  | `(dl{ labelled label $L:term : $Q }) => `(Labelled.label $L dl{ labelled $Q })
  | `(dl{ labelled assert $A; $Q }) => `(Labelled.assert $A dl{ labelled $Q })
  | `(dl{ labelled if ($c) { $P } else { $P' } $Q }) =>
    `(Labelled.ite $c dl{ labelled $P } dl{ labelled $P' } dl{ labelled $Q })
  | `(dl{ labelled while ($c) invariant ($I) { $P } $Q }) =>
    `(Labelled.loop $I $c dl{ labelled $P } dl{ labelled $Q })
  | `(dl{ labelled $Λ, $θ ⊢ [ $P ] $post ⇝ $φ }) => `(Derives $θ $Λ dl{ labelled $P } $post $φ)

/-- A program under a mark: its own marks if they are printed, else the term. -/
def progOf (t : Term) : UnexpandM (TSyntax `labelled_prog) := match t with
  | `(dl{ labelled $P }) => pure P
  | t => `(labelled_prog| ‹$t›)

/-- Prints `nil` as written above. -/
@[app_unexpander Labelled.nil] def printNil : Unexpander
  | `($_) => `(dl{ labelled skip })

/-- Prints `code` as written above. -/
@[app_unexpander Labelled.code] def printCode : Unexpander
  | `($_ $P $Q) => do `(dl{ labelled {$P} $(← progOf Q) })
  | _ => throw ()

/-- Prints `label` as written above. -/
@[app_unexpander Labelled.label] def printLabel : Unexpander
  | `($_ $L $Q) => do `(dl{ labelled label $L:term : $(← progOf Q) })
  | _ => throw ()

/-- Prints `assert` as written above. -/
@[app_unexpander Labelled.assert] def printAssert : Unexpander
  | `($_ $A $Q) => do `(dl{ labelled assert $A; $(← progOf Q) })
  | _ => throw ()

/-- Prints `ite` as written above. -/
@[app_unexpander Labelled.ite] def printIte : Unexpander
  | `($_ $c $P $P' $Q) => do
    `(dl{ labelled if ($c) { $(← progOf P) } else { $(← progOf P') } $(← progOf Q) })
  | _ => throw ()

/-- Prints `loop` as written above. -/
@[app_unexpander Labelled.loop] def printLoop : Unexpander
  | `($_ $I $c $P $Q) => do
    `(dl{ labelled while ($c) invariant ($I) { $(← progOf P) } $(← progOf Q) })
  | _ => throw ()

/-- Prints `Derives` as written above. -/
@[app_unexpander Derives] def printDerives : Unexpander
  | `($_ $θ $Λ $P $post $φ) => do `(dl{ labelled $Λ, $θ ⊢ [ $(← progOf P) ] $post ⇝ $φ })
  | _ => throw ()

end Solidity.LabelledOld
