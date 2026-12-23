import Solidity.Calculus.SpecPredicates.Rewrites
import Solidity.Calculus.DelabRules

/-!
# Printing predicate calls and their rewrites

Under `open scoped Solidity.SpecPred`:

* `args![a, b]`: an argument list;
* `dl{ pred P(as) }`: `P.call` at the current state; `dl{ pred P(as) @ s, n }`
  at the storage `s` and the ledger `n`; `dl{ pred P under θ }` at a binding;
* `dl{ pred P(as) at a }`: `P.callAt a as`;
  `dl{ pred P(as) from pre to cur }`: the two-state `P.call₂ pre cur as`;
* `dl{ reveal P under θ }`: `P.unfold θ`;
* `dl{ spec φ under θ }`: `φ.inst θ`;
* `dl{ rewrite φ ⇝ ψ }`: `SpecTaclet C φ ψ`, a rule at its position `K⟪φ⟫`.

What prints reads back.
-/

namespace Solidity.SpecPred

open Lean PrettyPrinter

scoped syntax "args![" term,* "]" : term
scoped syntax:max term:max "⟪" term "⟫" : term
scoped syntax "dl{ " &"pred " term:max "(" term ")" " }" : term
scoped syntax "dl{ " &"pred " term:max "(" term ")" " @ " term ", " term " }" : term
scoped syntax "dl{ " &"pred " term:max &" under " term " }" : term
scoped syntax "dl{ " &"pred " term:max "(" term ")" " at " term " }" : term
scoped syntax "dl{ " &"pred " term:max "(" term ")" " from " term:max &" to " term " }" : term
scoped syntax "dl{ " &"reveal " term:max &" under " term " }" : term
scoped syntax "dl{ " &"spec " term:max &" under " term " }" : term
scoped syntax "dl{ " &"rewrite " term " ⇝ " term " }" : term

macro_rules
  | `(args![]) => `(ArgList.nil)
  | `(args![$a]) => `(ArgList.cons $a ArgList.nil)
  | `(args![$a, $as,*]) => `(ArgList.cons $a args![$as,*])
  | `($K⟪$φ⟫) => `(Ctxt.fill $φ $K)
  | `(dl{ pred $P($as) }) => `(Pred.call $P (Binding.mk (Tm.app0 Op0.storage) Arg.net $as))
  | `(dl{ pred $P($as) @ $s, $n }) => `(Pred.call $P (Binding.mk $s $n $as))
  | `(dl{ pred $P under $θ }) => `(Pred.call $P $θ)
  | `(dl{ pred $P($as) at $a }) => `(Pred.callAt $P $a $as)
  | `(dl{ pred $P($as) from $a to $b }) => `(Pred.call₂ $P $a $b $as)
  | `(dl{ reveal $P under $θ }) => `(Pred.unfold $P $θ)
  | `(dl{ spec $φ under $θ }) => `(Form.inst $θ $φ)
  | `(dl{ rewrite $φ ⇝ $ψ }) => `(SpecTaclet _ $φ $ψ)

@[scoped app_unexpander ArgList.nil] def printNil : Unexpander
  | `($_) => `(args![])

@[scoped app_unexpander ArgList.cons] def printCons : Unexpander
  | `($_ $a args![]) => `(args![$a])
  | `($_ $a args![$as,*]) => `(args![$a, $as,*])
  | _ => throw ()

@[scoped app_unexpander Ctxt.fill] def printFill : Unexpander
  | `($_ $φ $K) => `($K⟪$φ⟫)
  | _ => throw ()

@[scoped app_unexpander Pred.call] def printCall : Unexpander
  | `($_ $P { args := $as }) => `(dl{ pred $P($as) })
  | `($_ $P { st := $s, net := $n, args := $as }) => `(dl{ pred $P($as) @ $s, $n })
  | `($_ $P $θ) => `(dl{ pred $P under $θ })
  | _ => throw ()

@[scoped app_unexpander Pred.callAt] def printCallAt : Unexpander
  | `($_ $P $a $as) => `(dl{ pred $P($as) at $a })
  | _ => throw ()

@[scoped app_unexpander Pred.call₂] def printCall₂ : Unexpander
  | `($_ $P $a $b $as) => `(dl{ pred $P($as) from $a to $b })
  | _ => throw ()

@[scoped app_unexpander Pred.unfold] def printUnfold : Unexpander
  | `($_ $P $θ) => `(dl{ reveal $P under $θ })
  | _ => throw ()

@[scoped app_unexpander Form.inst] def printInst : Unexpander
  | `($_ $θ $φ) => `(dl{ spec $φ under $θ })
  | _ => throw ()

@[scoped app_unexpander SpecTaclet] def printTaclet : Unexpander
  | `($_ $_ $φ $ψ) => `(dl{ rewrite $φ ⇝ $ψ })
  | _ => throw ()

end Solidity.SpecPred
