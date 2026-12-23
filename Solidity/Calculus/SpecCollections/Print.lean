import Solidity.Calculus.SpecCollections.Notation
import Lean.PrettyPrinter.Delaborator.Builtins

/-!
# Printing collection terms, formulas and rules

Under `open scoped Solidity.SpecCollections` they print in the spelling
`Notation.lean` reads: a domain only where it is a variable, a binder's variable by
its name, a Lean term in place as `‹t›`.  What the spelling cannot say is left to Lean.
-/

namespace Solidity.SpecCollections

open Lean

open PrettyPrinter

/-- A printed term. -/
private abbrev T := TSyntax `coll_tm
/-- A printed formula. -/
private abbrev F := TSyntax `coll_fml

/-- A printed operand, in parentheses where it is not an atom. -/
private def sub (t : Term) : UnexpandM T := do
  match t with
  | `(dl{cterm $t}) => match t with
    | `(coll_tm| $_:coll_tm ++ $_) | `(coll_tm| $_:coll_tm + $_) | `(coll_tm| $_:coll_tm - $_)
    | `(coll_tm| $_:coll_tm ∪ $_) | `(coll_tm| $_:coll_tm ∩ $_) | `(coll_tm| $_:coll_tm \ $_)
    | `(coll_tm| $_:coll_tm ⊎ $_) | `(coll_tm| $_:coll_tm ⊓ $_) | `(coll_tm| $_:coll_tm ∸ $_)
    | `(coll_tm| $_:coll_tm == $_) | `(coll_tm| $_:coll_tm < $_) | `(coll_tm| $_:coll_tm <= $_)
    | `(coll_tm| $_:coll_tm ⊆ $_) | `(coll_tm| $_:coll_tm ∈ $[[$_]]? $_)
    | `(coll_tm| $_:coll_tm ∧ $_) | `(coll_tm| $_:coll_tm ∨ $_) | `(coll_tm| $_:coll_tm → $_)
    | `(coll_tm| $_:coll_tm ? $_ : $_) => `(coll_tm| ($t))
    | _ => pure t
  | `($x:ident) => `(coll_tm| $x:ident)
  | t => `(coll_tm| ‹$t›)

/-- A printed term in a position that needs no parentheses. -/
private def top (t : Term) : UnexpandM T := do
  match t with
  | `(dl{cterm $t}) => pure t
  | t => sub t

/-- The last component of a printed name. -/
private def last (t : Term) : Lean.Name := match t with
  | `($x:ident) => .mkSimple (x.getId.eraseMacroScopes.getString!)
  | _ => .anonymous

/-- A domain written only where it is not one of the constructors. -/
private def domOut (d : Term) : Option Term :=
  if [`set, `seq, `mset, `map, `dyn, `fixed].contains (last d) then none else some d

/-- A position's number, however its constructors are written (`.there .here`,
`Idx.here.there`). -/
private partial def depth (h t : Lean.Name) : Term → Option Nat
  | `($f $a) => if last f == t then (depth h t a).map (· + 1) else none
  | `($e.$f:ident) => if f.getId == t then (depth h t e).map (· + 1) else none
  | `($x:ident) =>
    let cs := x.getId.eraseMacroScopes.componentsRev
    let k := (cs.takeWhile (· == t)).length
    if (cs.drop k).head? == some h then some k else none
  | _ => none

/-- A binder's written name, `none` for `‹x›`; no value for another node. -/
private def binderName? : Syntax → Option (Option Lean.Name)
  | `(coll_binder| $y:ident) => some (some y.getId)
  | `(coll_binder| ‹$_›) => some none
  | _ => none

/-- `#0` in the body of the binder `x`, printed as its name, at every depth `k` of
binders inside it.  The reader counts every binder in `#n`, so the other indices
stay; so do those a binder of the same name shadows, those after a modality,
whose body has its own context, and those of a term read on its own (`dl{…}`).
A Lean variable of the same name goes in `‹x›`. -/
private partial def named (x : Ident) (k : Nat) (s : Syntax) : UnexpandM Syntax := do
  match s with
  | `(dl{cterm $_:coll_tm}) | `(dl{cfml $_:coll_fml}) | `(coll_fml| (⟨[$_]⟩[$_] $_)) => return s
  | `(coll_tm| #$n:num) => if n.getNat == k then return ← `(coll_tm| $x:ident) else return s
  | `(coll_tm| $y:ident) => if y.getId == x.getId then return ← `(coll_tm| ‹$y›) else return s
  | _ => pure ()
  let .node i kind args := s | return s
  let some y := args.findSome? binderName? | return .node i kind (← args.mapM (named x k))
  -- the body is the last argument but the closing bracket
  let b := args.size - 2
  return .node i kind (← args.mapIdxM fun j a =>
    if j != b then named x k a else if y == some x.getId then pure a else named x (k + 1) a)

/-- A binder and its body, the variable printed by name. -/
private def binder (x : Term) (t : Term) : UnexpandM (TSyntax `coll_binder × T) := do
  let t ← top t
  match x with
  | `($_ $s:str) =>
    let x := mkIdent (.mkSimple s.getString)
    return (← `(coll_binder| $x:ident), ⟨← named x 0 t⟩)
  | x => return (← `(coll_binder| ‹$x›), t)

/-- A printed formula, in parentheses where it is a connective. -/
private def fsub (φ : Term) : UnexpandM F := do
  match φ with
  | `(dl{cfml $φ}) => match φ with
    | `(coll_fml| $_:coll_fml & $_) | `(coll_fml| $_:coll_fml -> $_) => `(coll_fml| ($φ:coll_fml))
    | _ => pure φ
  | φ => `(coll_fml| fml($φ))

/-- A printed formula in a position that needs no parentheses. -/
private def ftop (φ : Term) : UnexpandM F := do
  match φ with
  | `(dl{cfml $φ}) => pure φ
  | φ => fsub φ

/-- `binder`, for a formula. -/
private def fbinder (x : Term) (φ : Term) : UnexpandM (TSyntax `coll_binder × F) := do
  let φ ← ftop φ
  match x with
  | `($_ $s:str) =>
    let x := mkIdent (.mkSimple s.getString)
    return (← `(coll_binder| $x:ident), ⟨← named x 0 φ⟩)
  | x => return (← `(coll_binder| ‹$x›), φ)

/-- A constant symbol, printed with no hygiene mark. -/
private def word (n : Lean.Name) : UnexpandM Syntax := do
  let x := mkIdent n
  `(dl{cterm $x:ident})

/-- A symbol applied to one operand. -/
private def app1 (o x : Term) : UnexpandM Syntax := do
  let x ← top x
  match o with
  | `($f $d) => match last f, domOut d with
    | `setOf, some d => `(dl{cterm set[$d]($x)})
    | `setOf, none => `(dl{cterm set($x)})
    | `msetOf, some d => `(dl{cterm multiset[$d]($x)})
    | `msetOf, none => `(dl{cterm multiset($x)})
    | `card, some d => `(dl{cterm |$x|[$d]})
    | `card, none => `(dl{cterm |$x|})
    | _, _ => throw ()
  | f => match last f with
    | `toInt => `(dl{cterm toInt($x)})
    | `seqSingleton => `(dl{cterm [$x:coll_tm]})
    | _ => throw ()

/-- A symbol applied to two operands. -/
private def app2 (o x y : Term) : UnexpandM Syntax := do
  let a ← sub x
  let b ← sub y
  match o with
  | `($f $d) =>
    unless last f == `mem do throw ()
    match domOut d with
    | some d => `(dl{cterm $a ∈[$d] $b})
    | none => `(dl{cterm $a ∈ $b})
  | f => match last f with
    | `eq => `(dl{cterm $a == $b})
    | `lt => `(dl{cterm $a < $b})
    | `le => `(dl{cterm $a <= $b})
    | `add => `(dl{cterm $a + $b})
    | `sub => `(dl{cterm $a - $b})
    | `seqConcat => `(dl{cterm $a ++ $b})
    | `seqGet => do `(dl{cterm $a[$(← top y):coll_tm]})
    | `union => `(dl{cterm $a ∪ $b})
    | `intersect => `(dl{cterm $a ∩ $b})
    | `setMinus => `(dl{cterm $a \ $b})
    | `subset => `(dl{cterm $a ⊆ $b})
    | `msetUnion => `(dl{cterm $a ⊎ $b})
    | `msetInter => `(dl{cterm $a ⊓ $b})
    | `msetMinus => `(dl{cterm $a ∸ $b})
    | `count => do `(dl{cterm count($(← top x), $(← top y))})
    | `mapGet => do `(dl{cterm mapGet($(← top x), $(← top y))})
    | `mapRemove => do `(dl{cterm mapRemove($(← top x), $(← top y))})
    | `mapOverride => do `(dl{cterm mapOverride($(← top x), $(← top y))})
    | _ => throw ()

/-- A symbol applied to three operands. -/
private def app3 (o x y z : Term) : UnexpandM Syntax := do
  let b ← top y
  let c ← top z
  match last o with
  | `seqSub => do `(dl{cterm $(← sub x)[$b .. $c]})
  | `seqUpd => do `(dl{cterm $(← sub x)[$b := $c]})
  | `msetUpd => do `(dl{cterm msetUpdate($(← top x), $b, $c)})
  | `mapUpdate => do `(dl{cterm mapUpdate($(← top x), $b, $c)})
  | _ => throw ()

/-- A comprehension `c` over the domain `d`. -/
private def comp (c : Lean.Name) (d x a b : Term) : UnexpandM Syntax := do
  let (x, b) ← binder x b
  let a ← sub a
  match c, domOut d with
  | `filter, some d => `(dl{cterm {$x ∈[$d] $a | $b}})
  | `filter, none => `(dl{cterm {$x ∈ $a | $b}})
  | `image, some d => `(dl{cterm {$x ∈[$d] $a ↦ $b}})
  | `image, none => `(dl{cterm {$x ∈ $a ↦ $b}})
  | `all, some d => `(dl{cterm (∀ $x ∈[$d] $a, $b)})
  | `all, none => `(dl{cterm (∀ $x ∈ $a, $b)})
  | `ex, some d => `(dl{cterm (∃ $x ∈[$d] $a, $b)})
  | `ex, none => `(dl{cterm (∃ $x ∈ $a, $b)})
  | _, _ => throw ()

/-- A collection term, by its constructor. -/
@[scoped app_unexpander CTm.tm, scoped app_unexpander CTm.kint, scoped app_unexpander CTm.lvar,
  scoped app_unexpander CTm.storSeq, scoped app_unexpander CTm.memSeq,
  scoped app_unexpander CTm.app0, scoped app_unexpander CTm.app1, scoped app_unexpander CTm.app2,
  scoped app_unexpander CTm.app3, scoped app_unexpander CTm.ite, scoped app_unexpander CTm.not,
  scoped app_unexpander CTm.and, scoped app_unexpander CTm.or, scoped app_unexpander CTm.imp,
  scoped app_unexpander CTm.filter, scoped app_unexpander CTm.image,
  scoped app_unexpander CTm.mapForeach, scoped app_unexpander CTm.all,
  scoped app_unexpander CTm.ex]
def printTm : Unexpander
  | `($k $args*) => do
    match last k, args with
    | `tm, #[t] => do
      if let `($f $i) := t then
        if last f == `pvV then
          if let some n := depth `here `there i then
            return ← `(dl{cterm #$(quote n)})
      `(dl{cterm tm($t)})
    | `kint, #[t] => `(dl{cterm kint($t)})
    | `lvar, #[i] => match depth `here `there i with
      | some n => `(dl{cterm %$(quote n)})
      | none => throw ()
    | `storSeq, #[a, s, r] => match domOut a with
      | some a => `(dl{cterm array2seq[$a]($s, $r)})
      | none => `(dl{cterm array2seq($s, $r)})
    | `memSeq, #[a, s, r] => match domOut a with
      | some a => `(dl{cterm memory2seq[$a]($s, $r)})
      | none => `(dl{cterm memory2seq($s, $r)})
    | `app0, #[o] => match o with
      | `($f $n:num) => if last f == `num then `(dl{cterm $n:num}) else throw ()
      | `($_ $n:ident) => if [`true, `false].contains (last n) then word (last n) else throw ()
      | f => if [`seqEmpty, `mapEmpty].contains (last f) then word (last f) else throw ()
    | `app1, #[o, x] => app1 o x
    | `app2, #[o, x, y] => app2 o x y
    | `app3, #[o, x, y, z] => app3 o x y z
    | `ite, #[c, a, b] => do `(dl{cterm $(← sub c) ? $(← sub a) : $(← sub b)})
    | `not, #[a] => do `(dl{cterm ¬$(← sub a)})
    | `and, #[a, b] => do `(dl{cterm $(← sub a) ∧ $(← sub b)})
    | `or, #[a, b] => do `(dl{cterm $(← sub a) ∨ $(← sub b)})
    | `imp, #[a, b] => do `(dl{cterm $(← sub a) → $(← sub b)})
    | `mapForeach, #[x, a, b] => do
      let (x, b) ← binder x b
      `(dl{cterm map{$x ∈ $(← sub a) ↦ $b}})
    | c, #[d, x, a, b] => comp c d x a b
    | _, _ => throw ()
  | _ => throw ()

/-- A collection formula, by its constructor. -/
@[scoped app_unexpander CFml.base, scoped app_unexpander CFml.holds,
  scoped app_unexpander CFml.wd, scoped app_unexpander CFml.not, scoped app_unexpander CFml.and,
  scoped app_unexpander CFml.imp, scoped app_unexpander CFml.all, scoped app_unexpander CFml.ex,
  scoped app_unexpander CFml.allL, scoped app_unexpander CFml.letL,
  scoped app_unexpander CFml.modal]
def printFml : Unexpander
  | `($k $args*) => do
    match last k, args with
    | `base, #[φ] => `(dl{cfml base($φ)})
    | `holds, #[t] => do `(dl{cfml $(← top t):coll_tm})
    | `wd, #[t] => do `(dl{cfml wd($(← top t))})
    | `not, #[φ] => do
      let φ' ← fsub φ
      match φ' with
      | `(coll_fml| $_:coll_tm) => `(dl{cfml !($φ':coll_fml)})
      | _ => `(dl{cfml !$φ'})
    | `and, #[φ, ψ] => do `(dl{cfml $(← fsub φ) & $(← fsub ψ)})
    | `imp, #[φ, ψ] => do `(dl{cfml $(← fsub φ) -> $(← fsub ψ)})
    | `all, #[x, p, φ] => do
      let (x, φ) ← fbinder x φ
      `(dl{cfml (∀ $x:coll_binder : $p; $φ)})
    | `ex, #[x, p, φ] => do
      let (x, φ) ← fbinder x φ
      `(dl{cfml (∃ $x:coll_binder : $p; $φ)})
    | `allL, #[s, φ] => do `(dl{cfml (∀ % : $s; $(← ftop φ))})
    | `letL, #[t, φ] => do `(dl{cfml (let % := $(← top t); $(← ftop φ))})
    | `modal, #[m, P, φ] => do `(dl{cfml (⟨[$P]⟩[$m] $(← ftop φ))})
    | _, _ => throw ()
  | _ => throw ()

/-- A rule. -/
@[scoped app_unexpander TRule, scoped app_unexpander FRule]
def printRule : Unexpander
  | `($k $a $b) => match last k with
    | `TRule => do `(dl{cterm $(← top a) ⇝ $(← top b)})
    | `FRule => do `(dl{cfml $(← ftop a) ⇝ $(← ftop b)})
    | _ => throw ()
  | _ => throw ()

end Solidity.SpecCollections
