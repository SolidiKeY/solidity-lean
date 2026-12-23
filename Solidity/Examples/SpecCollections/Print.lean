import Solidity.Calculus.SpecCollections.Print
import Lean.Elab.Command

/-!
# Collection terms and formulas print, and read back

`#reads_back t` prints `t` and checks that the text is `t` as written, or the text
after `as`; then it reads the text and checks that it is the same term.
Every constructor of a term and a formula, every symbol and both rules are here.
-/

namespace Solidity.Examples.SpecCollections.Print

open Solidity.SpecCollections
open Lean Elab Command Term Meta

/-- `t` (of the type `ty`) prints as it is written, or as `text`, and reads back as itself. -/
syntax "#reads_back " term:max (" : " term)? (" as " str)? : command

elab_rules : command
  | `(#reads_back $t:term $[: $ty]? $[as $text]?) => runTermElabM fun _ => do
    let e ← elabTerm t (← ty.mapM (elabType ·))
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let printed := (← PrettyPrinter.ppExpr e).pretty 200
    let written := (t.raw.getSubstring? false false).map (·.toString)
    unless some printed == (text.map (·.getString) <|> written) do throwError "prints as {printed}"
    let back ← match Parser.runParserCategory (← getEnv) `term printed with
      | .ok s => elabTermEnsuringType s (← inferType e)
      | .error m => throwError "{printed}\ndoes not parse: {m}"
    synthesizeSyntheticMVarsNoPostponing
    unless ← withReducible (isDefEq e back) do throwError "{printed}\nreads back as another term"

variable {C : Contract} {Γ : Ctx} {Δ : List CSrt} {p k : PrimTy}
  (s t : CTm C Γ Δ (.seq p)) (i j : CTm C Γ Δ .int) (S T : CTm C Γ Δ (.set p))
  (m n : CTm C Γ Δ (.mset p)) (f g : CTm C Γ Δ (.map k p)) (key : CTm C Γ Δ (.val k))
  (v w : CTm C Γ Δ (.val p)) (b c : CTm C Γ Δ (.val .bool)) (x : CTm C Γ Δ (.val .uint))
  (φ ψ : CFml C Γ Δ)
  {q : CSrt} (d : Dom q p) (im : Img q p q p) (D : CTm C Γ Δ q) (a : ArrTy (.array (.prim p)) (.prim p))
  (e : Tm C Γ (.val p)) (z : Tm C Γ .kint) (st : Tm C Γ .st) (h : Tm C Γ .mem)
  (r : Tm C Γ (.path (.ref (.array (.prim p))))) (l : Tm C Γ (.ident (.array (.prim p))))
  (φ₀ : Fml C Γ) (mo : Modality) (w' : Var) (P : Prog C Γ (.val p :: Γ))
  (P' : Prog C (.val .uint :: Γ) (.val p :: Γ)) (y : CTm C (.val p :: Γ) Δ (.val p))

/-! ## Constants and scalars -/

#reads_back dl{cterm 3} : CTm C Γ Δ .int
#reads_back dl{cterm true} : CTm C Γ Δ _
#reads_back dl{cterm false} : CTm C Γ Δ _
#reads_back dl{cterm seqEmpty} : CTm C Γ Δ (.seq p)
#reads_back dl{cterm mapEmpty} : CTm C Γ Δ (.map k p)
#reads_back dl{cterm tm(e)} : CTm C Γ Δ _
#reads_back dl{cterm kint(z)} : CTm C Γ Δ _
#reads_back dl{cterm toInt(x)}
#reads_back dl{cterm #1} : CTm C (.val p :: .val k :: Γ) Δ _
#reads_back dl{cterm %1} : CTm C Γ (.int :: .seq p :: Δ) _

/-! ## Sequences, sets, multisets and maps -/

#reads_back dl{cterm |s ++ [v]|}
#reads_back dl{cterm s[i := v][j]}
#reads_back dl{cterm s[i .. j]}
#reads_back dl{cterm v ∈ set(s)}
#reads_back dl{cterm S ∪ T}
#reads_back dl{cterm S ∩ T}
#reads_back dl{cterm S \ T}
#reads_back dl{cterm S ⊆ T}
#reads_back dl{cterm count(multiset(s), v)}
#reads_back dl{cterm msetUpdate(m, v, i)}
#reads_back dl{cterm m ⊎ n}
#reads_back dl{cterm m ⊓ n}
#reads_back dl{cterm m ∸ n}
#reads_back dl{cterm mapGet(f, key)}
#reads_back dl{cterm mapUpdate(f, key, v)}
#reads_back dl{cterm mapRemove(f, key)}
#reads_back dl{cterm mapOverride(f, g)}
#reads_back dl{cterm |D|[d]}
#reads_back dl{cterm set[d](D)}
#reads_back dl{cterm multiset[d](D)}
#reads_back dl{cterm v ∈[d] D}

/-! ## Array views -/

#reads_back dl{cterm array2seq(st, r)} : CTm C Γ Δ _
#reads_back dl{cterm array2seq[a](st, r)} : CTm C Γ Δ _
#reads_back dl{cterm memory2seq(h, l)} : CTm C Γ Δ _
#reads_back dl{cterm memory2seq[a](h, l)} : CTm C Γ Δ _

/-! ## Integers and conditions -/

#reads_back dl{cterm i + (j - i)}
#reads_back dl{cterm i == j}
#reads_back dl{cterm i < j}
#reads_back dl{cterm i <= j}
#reads_back dl{cterm ¬b}
#reads_back dl{cterm (i < j ∧ b) → (b ∨ c)} as "dl{cterm ((i < j) ∧ b) → (b ∨ c)}"
#reads_back dl{cterm (i == j) ? v : s[j]}

/-! ## Comprehensions -/

#reads_back dl{cterm {y ∈ S | y == y}}
#reads_back dl{cterm {y ∈ s ↦ y}}
#reads_back dl{cterm map{y ∈ S ↦ y}}
#reads_back dl{cterm (∀ y ∈ m, true)}
#reads_back dl{cterm (∃ y ∈ f, true)}
#reads_back dl{cterm {y ∈[d] D | true}}
#reads_back dl{cterm {y ∈[im] D ↦ y}}
#reads_back dl{cterm (∀ y ∈[d] D, true)}
#reads_back dl{cterm (∃ y ∈[d] D, true)}

/-! ## Formulas and rules -/

#reads_back dl{cfml base(φ₀)}
#reads_back dl{cfml b}
#reads_back dl{cfml !(b)}
#reads_back dl{cfml b & c}
#reads_back dl{cfml !wd(s)}
#reads_back dl{cfml fml(φ) & fml(ψ)}
#reads_back dl{cfml (fml(φ) -> fml(ψ)) -> fml(φ)}
#reads_back dl{cfml (∀ y : .uint; wd(y))} : CFml C Γ Δ as "dl{cfml (∀ y : PrimTy.uint; wd(y))}"
#reads_back dl{cfml (∃ y : .uint; wd(y))} : CFml C Γ Δ as "dl{cfml (∃ y : PrimTy.uint; wd(y))}"
#reads_back dl{cfml (∀ % : .int; wd(%0))} : CFml C Γ Δ as "dl{cfml (∀ % : CSrt.int; wd(%0))}"
#reads_back dl{cfml (let % := s; wd(%0))}
#reads_back dl{cfml (⟨[P]⟩[mo] #0 == #0)} : CFml C Γ Δ
#reads_back dl{cterm |s ++ t| ⇝ |s| + |t|}
#reads_back dl{cfml wd(s[i .. j]) ⇝ 0 <= i & (i <= j & j <= |s|)}

/-! ## Names -/

#reads_back dl{cterm {y ∈ S | (∃ z ∈ ‹S.up›, y == z)}}
#reads_back dl{cterm {y ∈ S | (∃ z ∈ ‹S.up›, (∃ y ∈ ‹S.up.up›, (#2 == y) ∧ (z == y)))}}
#reads_back dl{cterm {‹w'› ∈ S | #0 == #0}}
#reads_back dl{cterm {y ∈ S | ‹y› == #0}} : CTm C Γ Δ _ as "dl{cterm {y ∈ S | ‹y› == y}}"
#reads_back dl{cfml (∀ y : .uint; (⟨[P']⟩[mo] #0 == #0))} : CFml C Γ Δ as "dl{cfml (∀ y : PrimTy.uint; (⟨[P']⟩[mo] #0 == #0))}"
#reads_back dl{cterm v ∈ ‹.setLit [v]›} as "dl{cterm v ∈ ‹CTm.setLit [v]›}"
#reads_back (.app0 (.num (-3))) : CTm C Γ Δ .int as "CTm.app0 (COp0.num (-3))"

/-! ## What the spelling cannot say

A constructor that lacks an operand, or a name the printer does not know, is left to Lean. -/

/-- Whether the printer `u` leaves `t` to Lean. -/
def leaves (u : PrettyPrinter.Unexpander) (t : Lean.Term) : Bool := match u t |>.run .missing () with
  | .ok .. => false
  | .error .. => true

/-- info: true -/
#guard_msgs in
run_cmd logInfo m!"{leaves printTm (← `(CTm.and b)) && leaves printTm (← `(CTm.app1 COp1.other x))
  && leaves printFml (← `(CFml.and φ)) && leaves printRule (← `(TRule s))}"
/-- info: false -/
#guard_msgs in
run_cmd logInfo m!"{leaves printTm (← `(CTm.and b c)) || leaves printFml (← `(CFml.and φ ψ))
  || leaves printRule (← `(TRule s t))}"

end Solidity.Examples.SpecCollections.Print
