import Solidity.Calculus.SpecCollections.Term

/-!
# `dl{cterm …}` and `dl{cfml …}`: collection terms, formulas and rules

`dl{cterm t}` reads a term, `dl{cfml φ}` a formula,
`dl{cterm a ⇝ b}` a term rule (`TRule`), `dl{cfml φ ⇝ ψ}` a formula rule
(`FRule`).  Conditions join by `∧ ∨ → ¬`, formulas by KeY's `& -> !`.
`‹t›` is a Lean term in place; `tm(t)` and `kint(t)` a scalar term of the
calculus.  A domain is found from its sort, or written after the symbol
(`x ∈[d] S`).  A binder's name is in scope in its body; `#n` is the local at
position `n`, every binder counted, and `%n` the logical variable at `n`.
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

/-- The position `n`, from its constructors `h` and `t`. -/
private def idxStx (h t : Lean.Name) : Nat → MacroM Term
  | 0 => `($(mkCIdent h))
  | n + 1 => do `($(mkCIdent t) $(← idxStx h t n))

/-- A binder's name in scope, `none` for a `Var` in place, and its `Var`. -/
private def binderStx : TSyntax `coll_binder → MacroM (Option Lean.Name × Term)
  | `(coll_binder| $x:ident) => do
    return (some x.getId.eraseMacroScopes, ← `(Var.user $(quote (x.getId.eraseMacroScopes.toString))))
  | `(coll_binder| ‹$t›) => return (none, t)
  | _ => Macro.throwUnsupported

/-- The domain written, or the one its sort has. -/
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

end Solidity.SpecCollections
