import Solidity.Calculus.SpecCollections.Term
import Lean.PrettyPrinter.Delaborator.Builtins

/-!
# `dl{cterm …}` and `dl{cfml …}`: collection terms, formulas and rules

One spelling read and printed: `dl{cterm t}` a term, `dl{cfml φ}` a formula,
`dl{cterm a ⇝ b}` a term rule (`TRule`), `dl{cfml φ ⇝ ψ}` a formula rule
(`FRule`).  Conditions join by `∧ ∨ → ¬`, formulas by KeY's `& -> !`.
`‹t›` is a Lean term in place; `tm(t)` and `kint(t)` a scalar term of the
calculus.  A domain is found from its sort, or written after the symbol
(`x ∈[d] S`).  A binder's name is in scope in its body, and prints there.
-/

namespace Solidity.SpecCollections

declare_syntax_cat coll_tm (behavior := both)
declare_syntax_cat coll_fml (behavior := both)
declare_syntax_cat coll_binder

scoped syntax:max ident : coll_tm
scoped syntax:max num : coll_tm
scoped syntax:max "‹" term "›" : coll_tm
scoped syntax:max "(" coll_tm ")" : coll_tm
scoped syntax:max "#" noWs num : coll_tm
scoped syntax:max &"tm" "(" term ")" : coll_tm
scoped syntax:max &"kint" "(" term ")" : coll_tm
scoped syntax:max &"toInt" "(" coll_tm ")" : coll_tm
scoped syntax:max &"true" : coll_tm
scoped syntax:max &"false" : coll_tm
scoped syntax:max &"seqEmpty" : coll_tm
scoped syntax:max &"mapEmpty" : coll_tm
scoped syntax:max "[" coll_tm "]" : coll_tm
scoped syntax:max &"set" ("[" term "]")? "(" coll_tm ")" : coll_tm
scoped syntax:max &"multiset" ("[" term "]")? "(" coll_tm ")" : coll_tm
scoped syntax:max "|" coll_tm "|" ("[" term "]")? : coll_tm
scoped syntax:max &"array2seq" ("[" term "]")? "(" term ", " term ")" : coll_tm
scoped syntax:max &"memory2seq" ("[" term "]")? "(" term ", " term ")" : coll_tm
scoped syntax:max coll_tm:max noWs "[" coll_tm "]" : coll_tm
scoped syntax:max coll_tm:max noWs "[" coll_tm " := " coll_tm "]" : coll_tm
scoped syntax:max coll_tm:max noWs "[" coll_tm " .. " coll_tm "]" : coll_tm
scoped syntax:max &"count" "(" coll_tm ", " coll_tm ")" : coll_tm
scoped syntax:max &"msetUpdate" "(" coll_tm ", " coll_tm ", " coll_tm ")" : coll_tm
scoped syntax:max &"mapGet" "(" coll_tm ", " coll_tm ")" : coll_tm
scoped syntax:max &"mapUpdate" "(" coll_tm ", " coll_tm ", " coll_tm ")" : coll_tm
scoped syntax:max &"mapRemove" "(" coll_tm ", " coll_tm ")" : coll_tm
scoped syntax:max &"mapOverride" "(" coll_tm ", " coll_tm ")" : coll_tm
scoped syntax:65 coll_tm:66 " ++ " coll_tm:66 : coll_tm
scoped syntax:65 coll_tm:66 " + " coll_tm:66 : coll_tm
scoped syntax:65 coll_tm:66 " - " coll_tm:66 : coll_tm
scoped syntax:65 coll_tm:66 " ∪ " coll_tm:66 : coll_tm
scoped syntax:65 coll_tm:66 " ∩ " coll_tm:66 : coll_tm
scoped syntax:65 coll_tm:66 " \\ " coll_tm:66 : coll_tm
scoped syntax:65 coll_tm:66 " ⊎ " coll_tm:66 : coll_tm
scoped syntax:65 coll_tm:66 " ⊓ " coll_tm:66 : coll_tm
scoped syntax:65 coll_tm:66 " ∸ " coll_tm:66 : coll_tm
scoped syntax:50 coll_tm:51 " == " coll_tm:51 : coll_tm
scoped syntax:50 coll_tm:51 " < " coll_tm:51 : coll_tm
scoped syntax:50 coll_tm:51 " <= " coll_tm:51 : coll_tm
scoped syntax:50 coll_tm:51 " ⊆ " coll_tm:51 : coll_tm
scoped syntax:50 coll_tm:51 " ∈" ("[" term "]")? ppSpace coll_tm:51 : coll_tm
scoped syntax:max "¬" coll_tm:max : coll_tm
scoped syntax:35 coll_tm:36 " ∧ " coll_tm:36 : coll_tm
scoped syntax:30 coll_tm:31 " ∨ " coll_tm:31 : coll_tm
scoped syntax:25 coll_tm:26 " → " coll_tm:26 : coll_tm
scoped syntax:20 coll_tm:26 " ? " coll_tm:26 " : " coll_tm:26 : coll_tm
/-- A binder's name: an identifier, or a `Var` in place. -/
scoped syntax:max ident : coll_binder
scoped syntax:max "‹" term "›" : coll_binder
scoped syntax:max "{" coll_binder " ∈" ("[" term "]")? ppSpace coll_tm:51 " | " coll_tm "}" : coll_tm
scoped syntax:max "{" coll_binder " ∈" ("[" term "]")? ppSpace coll_tm:51 " ↦ " coll_tm "}" : coll_tm
scoped syntax:max &"map" "{" coll_binder " ∈ " coll_tm:51 " ↦ " coll_tm "}" : coll_tm
scoped syntax:max "(" "∀ " coll_binder " ∈" ("[" term "]")? ppSpace coll_tm:51 ", " coll_tm ")" : coll_tm
scoped syntax:max "(" "∃ " coll_binder " ∈" ("[" term "]")? ppSpace coll_tm:51 ", " coll_tm ")" : coll_tm

scoped syntax:20 coll_tm : coll_fml
scoped syntax:max &"fml" "(" term ")" : coll_fml
scoped syntax:max "(" coll_fml ")" : coll_fml
/-- A formula of the calculus, at its own meaning. -/
scoped syntax:max &"base" "(" term ")" : coll_fml
scoped syntax:max &"wd" "(" coll_tm ")" : coll_fml
scoped syntax:max "!" coll_fml:max : coll_fml
scoped syntax:15 coll_fml:16 " & " coll_fml:15 : coll_fml
scoped syntax:10 coll_fml:11 " -> " coll_fml:10 : coll_fml
scoped syntax:max "(" "∀ " coll_binder " : " term "; " coll_fml ")" : coll_fml
scoped syntax:max "(" "∃ " coll_binder " : " term "; " coll_fml ")" : coll_fml
/-- `φ` for every value `%0` of a logical variable of the sort. -/
scoped syntax:max "(" "∀ " "%" " : " term "; " coll_fml ")" : coll_fml
/-- `φ` of the value `%0` of the term. -/
scoped syntax:max "(" &"let " "%" " := " coll_tm "; " coll_fml ")" : coll_fml
scoped syntax:max "(" "⟨[" term "]⟩" "[" term "] " coll_fml ")" : coll_fml
/-- A logical variable, by its position. -/
scoped syntax:max "%" noWs num : coll_tm

scoped syntax "dl{" &"cterm " coll_tm "}" : term
scoped syntax "dl{" &"cfml " coll_fml "}" : term
scoped syntax "dl{" &"cterm " coll_tm " ⇝ " coll_tm "}" : term
scoped syntax "dl{" &"cfml " coll_fml " ⇝ " coll_fml "}" : term

open Lean

/-! ## Reading -/

private def idxStx (h t : Lean.Name) : Nat → MacroM Term
  | 0 => `($(mkCIdent h))
  | n + 1 => do `($(mkCIdent t) $(← idxStx h t n))

private def binderStx : TSyntax `coll_binder → MacroM (Option Lean.Name × Term)
  | `(coll_binder| $x:ident) => do
    return (some x.getId.eraseMacroScopes, ← `(Var.user $(quote (x.getId.eraseMacroScopes.toString))))
  | `(coll_binder| ‹$t›) => return (none, t)
  | _ => Macro.throwUnsupported

private def domStx (d : Option Term) : MacroM Term := match d with
  | some d => pure d
  | none => `((by constructor))

/-- A collection term read, the binders' names `bs` in scope, the innermost first. -/
partial def readTm (bs : List (Option Lean.Name)) (t : TSyntax `coll_tm) : MacroM Term := do
  let r := readTm bs
  match t with
  | `(coll_tm| $x:ident) => match bs.findIdx? (· == some x.getId.eraseMacroScopes) with
    | some n => `(CTm.tm (Tm.pvV $(← idxStx ``Idx.here ``Idx.there n)))
    | none => pure x
  | `(coll_tm| #$n:num) => do `(CTm.tm (Tm.pvV $(← idxStx ``Idx.here ``Idx.there n.getNat)))
  | `(coll_tm| %$n:num) => do `(CTm.lvar $(← idxStx ``CIdx.here ``CIdx.there n.getNat))
  | `(coll_tm| $n:num) => `(CTm.app0 (COp0.num $n))
  | `(coll_tm| ‹$t›) => pure t
  | `(coll_tm| ($t:coll_tm)) => r t
  | `(coll_tm| tm($t)) => `(CTm.tm $t)
  | `(coll_tm| kint($t)) => `(CTm.kint $t)
  | `(coll_tm| toInt($t)) => do `(CTm.app1 COp1.toInt $(← r t))
  | `(coll_tm| true) => `(CTm.app0 (COp0.bool true))
  | `(coll_tm| false) => `(CTm.app0 (COp0.bool false))
  | `(coll_tm| seqEmpty) => `(CTm.app0 COp0.seqEmpty)
  | `(coll_tm| mapEmpty) => `(CTm.app0 COp0.mapEmpty)
  | `(coll_tm| [$t:coll_tm]) => do `(CTm.app1 COp1.seqSingleton $(← r t))
  | `(coll_tm| set $[[$d]]? ($t)) => do `(CTm.app1 (COp1.setOf $(← domStx d)) $(← r t))
  | `(coll_tm| multiset $[[$d]]? ($t)) => do `(CTm.app1 (COp1.msetOf $(← domStx d)) $(← r t))
  | `(coll_tm| |$t| $[[$d]]?) => do `(CTm.app1 (COp1.card $(← domStx d)) $(← r t))
  | `(coll_tm| array2seq $[[$d]]? ($s, $t)) => do `(CTm.storSeq $(← domStx d) $s $t)
  | `(coll_tm| memory2seq $[[$d]]? ($s, $t)) => do `(CTm.memSeq $(← domStx d) $s $t)
  | `(coll_tm| $s[$i:coll_tm]) => do `(CTm.app2 COp2.seqGet $(← r s) $(← r i))
  | `(coll_tm| $s[$i := $v]) => do `(CTm.app3 COp3.seqUpd $(← r s) $(← r i) $(← r v))
  | `(coll_tm| $s[$i .. $j]) => do `(CTm.app3 COp3.seqSub $(← r s) $(← r i) $(← r j))
  | `(coll_tm| count($a, $b)) => do `(CTm.app2 COp2.count $(← r a) $(← r b))
  | `(coll_tm| msetUpdate($a, $b, $c)) => do `(CTm.app3 COp3.msetUpd $(← r a) $(← r b) $(← r c))
  | `(coll_tm| mapGet($a, $b)) => do `(CTm.app2 COp2.mapGet $(← r a) $(← r b))
  | `(coll_tm| mapUpdate($a, $b, $c)) => do `(CTm.app3 COp3.mapUpdate $(← r a) $(← r b) $(← r c))
  | `(coll_tm| mapRemove($a, $b)) => do `(CTm.app2 COp2.mapRemove $(← r a) $(← r b))
  | `(coll_tm| mapOverride($a, $b)) => do `(CTm.app2 COp2.mapOverride $(← r a) $(← r b))
  | `(coll_tm| $a ++ $b) => do `(CTm.app2 COp2.seqConcat $(← r a) $(← r b))
  | `(coll_tm| $a + $b) => do `(CTm.app2 COp2.add $(← r a) $(← r b))
  | `(coll_tm| $a - $b) => do `(CTm.app2 COp2.sub $(← r a) $(← r b))
  | `(coll_tm| $a ∪ $b) => do `(CTm.app2 COp2.union $(← r a) $(← r b))
  | `(coll_tm| $a ∩ $b) => do `(CTm.app2 COp2.intersect $(← r a) $(← r b))
  | `(coll_tm| $a \ $b) => do `(CTm.app2 COp2.setMinus $(← r a) $(← r b))
  | `(coll_tm| $a ⊎ $b) => do `(CTm.app2 COp2.msetUnion $(← r a) $(← r b))
  | `(coll_tm| $a ⊓ $b) => do `(CTm.app2 COp2.msetInter $(← r a) $(← r b))
  | `(coll_tm| $a ∸ $b) => do `(CTm.app2 COp2.msetMinus $(← r a) $(← r b))
  | `(coll_tm| $a == $b) => do `(CTm.app2 COp2.eq $(← r a) $(← r b))
  | `(coll_tm| $a < $b) => do `(CTm.app2 COp2.lt $(← r a) $(← r b))
  | `(coll_tm| $a <= $b) => do `(CTm.app2 COp2.le $(← r a) $(← r b))
  | `(coll_tm| $a ⊆ $b) => do `(CTm.app2 COp2.subset $(← r a) $(← r b))
  | `(coll_tm| $a ∈ $[[$d]]? $b) => do `(CTm.app2 (COp2.mem $(← domStx d)) $(← r a) $(← r b))
  | `(coll_tm| ¬$a) => do `(CTm.not $(← r a))
  | `(coll_tm| $a ∧ $b) => do `(CTm.and $(← r a) $(← r b))
  | `(coll_tm| $a ∨ $b) => do `(CTm.or $(← r a) $(← r b))
  | `(coll_tm| $a → $b) => do `(CTm.imp $(← r a) $(← r b))
  | `(coll_tm| $c ? $a : $b) => do `(CTm.ite $(← r c) $(← r a) $(← r b))
  | `(coll_tm| {$x ∈ $[[$d]]? $a | $b}) => do
    let (n, x) ← binderStx x
    `(CTm.filter $(← domStx d) $x $(← r a) $(← readTm (n :: bs) b))
  | `(coll_tm| {$x ∈ $[[$d]]? $a ↦ $b}) => do
    let (n, x) ← binderStx x
    `(CTm.image $(← domStx d) $x $(← r a) $(← readTm (n :: bs) b))
  | `(coll_tm| map{$x ∈ $a ↦ $b}) => do
    let (n, x) ← binderStx x
    `(CTm.mapForeach $x $(← r a) $(← readTm (n :: bs) b))
  | `(coll_tm| (∀ $x ∈ $[[$d]]? $a, $b)) => do
    let (n, x) ← binderStx x
    `(CTm.all $(← domStx d) $x $(← r a) $(← readTm (n :: bs) b))
  | `(coll_tm| (∃ $x ∈ $[[$d]]? $a, $b)) => do
    let (n, x) ← binderStx x
    `(CTm.ex $(← domStx d) $x $(← r a) $(← readTm (n :: bs) b))
  | _ => Macro.throwUnsupported

/-- A collection formula read. -/
partial def readFml (bs : List (Option Lean.Name)) (φ : TSyntax `coll_fml) : MacroM Term := do
  let r := readFml bs
  -- `(t)` is a formula both as a condition and as a formula in parentheses
  if φ.raw.isOfKind choiceKind then return ← r ⟨φ.raw.getArg 0⟩
  match φ with
  | `(coll_fml| fml($t)) => pure t
  | `(coll_fml| ($φ:coll_fml)) => r φ
  | `(coll_fml| base($t)) => `(CFml.base $t)
  | `(coll_fml| wd($t)) => do `(CFml.wd $(← readTm bs t))
  | `(coll_fml| !$φ) => do `(CFml.not $(← r φ))
  | `(coll_fml| $φ & $ψ) => do `(CFml.and $(← r φ) $(← r ψ))
  | `(coll_fml| $φ -> $ψ) => do `(CFml.imp $(← r φ) $(← r ψ))
  | `(coll_fml| (∀ $x:coll_binder : $p; $φ)) => do
    let (n, x) ← binderStx x
    `(CFml.all $x $p $(← readFml (n :: bs) φ))
  | `(coll_fml| (∃ $x:coll_binder : $p; $φ)) => do
    let (n, x) ← binderStx x
    `(CFml.ex $x $p $(← readFml (n :: bs) φ))
  | `(coll_fml| (∀ % : $s; $φ)) => do `(CFml.allL $s $(← r φ))
  | `(coll_fml| (let % := $t; $φ)) => do `(CFml.letL $(← readTm bs t) $(← r φ))
  | `(coll_fml| (⟨[$P]⟩[$m] $φ)) => do `(CFml.modal $m $P $(← readFml [] φ))
  | `(coll_fml| $t:coll_tm) => do `(CFml.holds $(← readTm bs t))
  | _ => Macro.throwUnsupported

macro_rules
  | `(dl{cterm $t}) => readTm [] t
  | `(dl{cfml $φ}) => readFml [] φ
  | `(dl{cterm $a ⇝ $b}) => do `(TRule $(← readTm [] a) $(← readTm [] b))
  | `(dl{cfml $φ ⇝ $ψ}) => do `(FRule $(← readFml [] φ) $(← readFml [] ψ))

/-! ## Printing -/

open PrettyPrinter

private abbrev T := TSyntax `coll_tm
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
whose body has its own context, and those of a term read on its own (`dl{…}`). -/
private partial def named (x : Ident) (k : Nat) (s : Syntax) : UnexpandM Syntax := do
  match s with
  | `(dl{cterm $_:coll_tm}) | `(dl{cfml $_:coll_fml}) | `(coll_fml| (⟨[$_]⟩[$_] $_)) => return s
  | `(coll_tm| #$n:num) => if n.getNat == k then return ← `(coll_tm| $x:ident) else return s
  | _ => pure ()
  let .node i kind args := s | return s
  let some y := args.findSome? binderName? | return .node i kind (← args.mapM (named x k))
  -- the body is the last argument but the closing bracket
  let b := args.size - 2
  return .node i kind (← args.mapIdxM fun j a =>
    if j != b then named x k a else if y == some x.getId then pure a else named x (k + 1) a)

private def binder (x : Term) (t : Term) : UnexpandM (TSyntax `coll_binder × T) := do
  let t ← top t
  match x with
  | `($_ $s:str) =>
    let x := mkIdent (.mkSimple s.getString)
    return (← `(coll_binder| $x:ident), ⟨← named x 0 t⟩)
  | x => return (← `(coll_binder| ‹$x›), t)

private def fsub (φ : Term) : UnexpandM F := do
  match φ with
  | `(dl{cfml $φ}) => match φ with
    | `(coll_fml| $_:coll_fml & $_) | `(coll_fml| $_:coll_fml -> $_) => `(coll_fml| ($φ:coll_fml))
    | _ => pure φ
  | φ => `(coll_fml| fml($φ))

private def ftop (φ : Term) : UnexpandM F := do
  match φ with
  | `(dl{cfml $φ}) => pure φ
  | φ => fsub φ

private def fbinder (x : Term) (φ : Term) : UnexpandM (TSyntax `coll_binder × F) := do
  let φ ← ftop φ
  match x with
  | `($_ $s:str) =>
    let x := mkIdent (.mkSimple s.getString)
    return (← `(coll_binder| $x:ident), ⟨← named x 0 φ⟩)
  | x => return (← `(coll_binder| ‹$x›), φ)

@[app_unexpander CTm.tm] def printTm : Unexpander
  | `($_ $t) => do
    if let `($f $i) := t then
      if last f == `pvV then
        if let some n := depth `here `there i then
          return ← `(dl{cterm #$(quote n)})
    `(dl{cterm tm($t)})
  | _ => throw ()
@[app_unexpander CTm.kint] def printKint : Unexpander
  | `($_ $t) => `(dl{cterm kint($t)})
  | _ => throw ()
@[app_unexpander CTm.lvar] def printLvar : Unexpander
  | `($_ $i) => match depth `here `there i with
    | some n => `(dl{cterm %$(quote n)})
    | none => throw ()
  | _ => throw ()
@[app_unexpander CTm.storSeq] def printStorSeq : Unexpander
  | `($_ $a $s $r) => do match domOut a with
    | some a => `(dl{cterm array2seq[$a]($s, $r)})
    | none => `(dl{cterm array2seq($s, $r)})
  | _ => throw ()
@[app_unexpander CTm.memSeq] def printMemSeq : Unexpander
  | `($_ $a $s $r) => do match domOut a with
    | some a => `(dl{cterm memory2seq[$a]($s, $r)})
    | none => `(dl{cterm memory2seq($s, $r)})
  | _ => throw ()
/-- A constant symbol, printed with no hygiene mark. -/
private def word (n : Lean.Name) : UnexpandM Syntax := do
  let x := mkIdent n
  `(dl{cterm $x:ident})
@[app_unexpander CTm.app0] def printApp0 : Unexpander
  | `($_ $o) => match o with
    | `($f $n:num) => if last f == `num then `(dl{cterm $n:num}) else throw ()
    | `($_ $n:ident) => if last n == `true then word `true else
        if last n == `false then word `false else throw ()
    | f => match last f with
      | `seqEmpty => word `seqEmpty
      | `mapEmpty => word `mapEmpty
      | _ => throw ()
  | _ => throw ()
@[app_unexpander CTm.app1] def printApp1 : Unexpander
  | `($_ $o $x) => do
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
  | _ => throw ()
@[app_unexpander CTm.app2] def printApp2 : Unexpander
  | `($_ $o $x $y) => do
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
  | _ => throw ()
@[app_unexpander CTm.app3] def printApp3 : Unexpander
  | `($_ $o $x $y $z) => do
    let b ← top y
    let c ← top z
    match last o with
    | `seqSub => do `(dl{cterm $(← sub x)[$b .. $c]})
    | `seqUpd => do `(dl{cterm $(← sub x)[$b := $c]})
    | `msetUpd => do `(dl{cterm msetUpdate($(← top x), $b, $c)})
    | `mapUpdate => do `(dl{cterm mapUpdate($(← top x), $b, $c)})
    | _ => throw ()
  | _ => throw ()
@[app_unexpander CTm.ite] def printIte : Unexpander
  | `($_ $c $a $b) => do `(dl{cterm $(← sub c) ? $(← sub a) : $(← sub b)})
  | _ => throw ()
@[app_unexpander CTm.not] def printNot : Unexpander
  | `($_ $a) => do `(dl{cterm ¬$(← sub a)})
  | _ => throw ()
@[app_unexpander CTm.and] def printAnd : Unexpander
  | `($_ $a $b) => do `(dl{cterm $(← sub a) ∧ $(← sub b)})
  | _ => throw ()
@[app_unexpander CTm.or] def printOr : Unexpander
  | `($_ $a $b) => do `(dl{cterm $(← sub a) ∨ $(← sub b)})
  | _ => throw ()
@[app_unexpander CTm.imp] def printImp : Unexpander
  | `($_ $a $b) => do `(dl{cterm $(← sub a) → $(← sub b)})
  | _ => throw ()
@[app_unexpander CTm.filter] def printFilter : Unexpander
  | `($_ $d $x $a $b) => do
    let (x, b) ← binder x b
    match domOut d with
    | some d => `(dl{cterm {$x ∈[$d] $(← sub a) | $b}})
    | none => `(dl{cterm {$x ∈ $(← sub a) | $b}})
  | _ => throw ()
@[app_unexpander CTm.image] def printImage : Unexpander
  | `($_ $d $x $a $b) => do
    let (x, b) ← binder x b
    match domOut d with
    | some d => `(dl{cterm {$x ∈[$d] $(← sub a) ↦ $b}})
    | none => `(dl{cterm {$x ∈ $(← sub a) ↦ $b}})
  | _ => throw ()
@[app_unexpander CTm.mapForeach] def printMapForeach : Unexpander
  | `($_ $x $a $b) => do
    let (x, b) ← binder x b
    `(dl{cterm map{$x ∈ $(← sub a) ↦ $b}})
  | _ => throw ()
@[app_unexpander CTm.all] def printAll : Unexpander
  | `($_ $d $x $a $b) => do
    let (x, b) ← binder x b
    match domOut d with
    | some d => `(dl{cterm (∀ $x ∈[$d] $(← sub a), $b)})
    | none => `(dl{cterm (∀ $x ∈ $(← sub a), $b)})
  | _ => throw ()
@[app_unexpander CTm.ex] def printEx : Unexpander
  | `($_ $d $x $a $b) => do
    let (x, b) ← binder x b
    match domOut d with
    | some d => `(dl{cterm (∃ $x ∈[$d] $(← sub a), $b)})
    | none => `(dl{cterm (∃ $x ∈ $(← sub a), $b)})
  | _ => throw ()

@[app_unexpander CFml.base] def printBase : Unexpander
  | `($_ $φ) => `(dl{cfml base($φ)})
  | _ => throw ()
@[app_unexpander CFml.holds] def printHolds : Unexpander
  | `($_ $t) => do `(dl{cfml $(← top t):coll_tm})
  | _ => throw ()
@[app_unexpander CFml.wd] def printWd : Unexpander
  | `($_ $t) => do `(dl{cfml wd($(← top t))})
  | _ => throw ()
@[app_unexpander CFml.not] def printFNot : Unexpander
  | `($_ $φ) => do
    let φ' ← fsub φ
    match φ' with
    | `(coll_fml| $_:coll_tm) => `(dl{cfml !($φ':coll_fml)})
    | _ => `(dl{cfml !$φ'})
  | _ => throw ()
@[app_unexpander CFml.and] def printFAnd : Unexpander
  | `($_ $φ $ψ) => do `(dl{cfml $(← fsub φ) & $(← fsub ψ)})
  | _ => throw ()
@[app_unexpander CFml.imp] def printFImp : Unexpander
  | `($_ $φ $ψ) => do `(dl{cfml $(← fsub φ) -> $(← fsub ψ)})
  | _ => throw ()
@[app_unexpander CFml.all] def printFAll : Unexpander
  | `($_ $x $p $φ) => do
    let (x, φ) ← fbinder x φ
    `(dl{cfml (∀ $x:coll_binder : $p; $φ)})
  | _ => throw ()
@[app_unexpander CFml.ex] def printFEx : Unexpander
  | `($_ $x $p $φ) => do
    let (x, φ) ← fbinder x φ
    `(dl{cfml (∃ $x:coll_binder : $p; $φ)})
  | _ => throw ()
@[app_unexpander CFml.allL] def printAllL : Unexpander
  | `($_ $s $φ) => do `(dl{cfml (∀ % : $s; $(← ftop φ))})
  | _ => throw ()
@[app_unexpander CFml.letL] def printLetL : Unexpander
  | `($_ $t $φ) => do `(dl{cfml (let % := $(← top t); $(← ftop φ))})
  | _ => throw ()
@[app_unexpander CFml.modal] def printModal : Unexpander
  | `($_ $m $P $φ) => do `(dl{cfml (⟨[$P]⟩[$m] $(← ftop φ))})
  | _ => throw ()
@[app_unexpander TRule] def printTRule : Unexpander
  | `($_ $a $b) => do `(dl{cterm $(← top a) ⇝ $(← top b)})
  | _ => throw ()
@[app_unexpander FRule] def printFRule : Unexpander
  | `($_ $a $b) => do `(dl{cfml $(← ftop a) ⇝ $(← ftop b)})
  | _ => throw ()

end Solidity.SpecCollections
