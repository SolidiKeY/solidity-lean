import Solidity.Calculus.SpecCollections.Notation

/-!
# What each spelling of a collection term or formula reads as

One equation for each spelling, then how spellings nest: what binds tighter, what a
name means under several binders, and what a modality does to them.
-/

namespace Solidity.Examples.SpecCollections.Notation

open Solidity.SpecCollections

variable {C : Contract} {Γ : Ctx} {Δ : List CSrt} {p k : PrimTy}
  (s t : CTm C Γ Δ (.seq p)) (i j : CTm C Γ Δ .int) (S T : CTm C Γ Δ (.set p))
  (m n : CTm C Γ Δ (.mset p)) (f g : CTm C Γ Δ (.map k p)) (key : CTm C Γ Δ (.val k))
  (v w : CTm C Γ Δ (.val p)) (a b c : CTm C Γ Δ (.val .bool)) (x : CTm C Γ Δ (.val .uint))
  (φ ψ χ : CFml C Γ Δ)

/-! ## Constants and scalars -/

example : (dl{cterm 3} : CTm C Γ Δ .int) = .app0 (.num 3) := rfl
example : (dl{cterm true} : CTm C Γ Δ _) = .app0 (.bool true) := rfl
example : (dl{cterm false} : CTm C Γ Δ _) = .app0 (.bool false) := rfl
example : (dl{cterm seqEmpty} : CTm C Γ Δ (.seq p)) = .app0 .seqEmpty := rfl
example : (dl{cterm mapEmpty} : CTm C Γ Δ (.map k p)) = .app0 .mapEmpty := rfl
example (e : Tm C Γ (.val p)) : (dl{cterm tm(e)} : CTm C Γ Δ _) = .tm e := rfl
example (e : Tm C Γ .kint) : (dl{cterm kint(e)} : CTm C Γ Δ _) = .kint e := rfl
example : dl{cterm toInt(x)} = .app1 .toInt x := rfl
example : dl{cterm ‹s›} = s := rfl
example : (dl{cterm #1} : CTm C (.val p :: .val k :: Γ) Δ _) = .tm (.pvV (.there .here)) := rfl
example : (dl{cterm %1} : CTm C Γ (.int :: .seq p :: Δ) _) = .lvar (.there .here) := rfl

/-! ## Sequences, sets, multisets and maps -/

example : dl{cterm [v]} = .app1 .seqSingleton v := rfl
example : dl{cterm |s|} = .app1 (.card .seq) s := rfl
example : dl{cterm s[i]} = .app2 .seqGet s i := rfl
example : dl{cterm s[i := v]} = .app3 .seqUpd s i v := rfl
example : dl{cterm s[i .. j]} = .app3 .seqSub s i j := rfl
example : dl{cterm s ++ t} = .app2 .seqConcat s t := rfl
example : dl{cterm set(s)} = .app1 (.setOf .seq) s := rfl
example : dl{cterm v ∈ S} = .app2 (.mem .set) v S := rfl
example : dl{cterm S ∪ T} = .app2 .union S T := rfl
example : dl{cterm S ∩ T} = .app2 .intersect S T := rfl
example : dl{cterm S \ T} = .app2 .setMinus S T := rfl
example : dl{cterm S ⊆ T} = .app2 .subset S T := rfl
example : dl{cterm multiset(s)} = .app1 (.msetOf .seq) s := rfl
example : dl{cterm count(m, v)} = .app2 .count m v := rfl
example : dl{cterm msetUpdate(m, v, i)} = .app3 .msetUpd m v i := rfl
example : dl{cterm m ⊎ n} = .app2 .msetUnion m n := rfl
example : dl{cterm m ⊓ n} = .app2 .msetInter m n := rfl
example : dl{cterm m ∸ n} = .app2 .msetMinus m n := rfl
example : dl{cterm mapGet(f, key)} = .app2 .mapGet f key := rfl
example : dl{cterm mapUpdate(f, key, v)} = .app3 .mapUpdate f key v := rfl
example : dl{cterm mapRemove(f, key)} = .app2 .mapRemove f key := rfl
example : dl{cterm mapOverride(f, g)} = .app2 .mapOverride f g := rfl

/-- A domain that is not a constructor is written. -/
example {q : CSrt} (d : Dom q p) (D : CTm C Γ Δ q) :
    dl{cterm |D|[d]} = .app1 (.card d) D ∧ dl{cterm set[d](D)} = .app1 (.setOf d) D ∧
      dl{cterm multiset[d](D)} = .app1 (.msetOf d) D ∧ dl{cterm v ∈[d] D} = .app2 (.mem d) v D :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The two array views, the array's shape found or written. -/
example {R : RefTy} (d : ArrTy R (.prim p)) (st : Tm C Γ .st) (r : Tm C Γ (.path (.ref (.array (.prim p)))))
    (r' : Tm C Γ (.path (.ref R))) (h : Tm C Γ .mem) (l : Tm C Γ (.ident (.array (.prim p))))
    (l' : Tm C Γ (.ident R)) :
    (dl{cterm array2seq(st, r)} : CTm C Γ Δ _) = .storSeq .dyn st r ∧
      (dl{cterm array2seq[d](st, r')} : CTm C Γ Δ _) = .storSeq d st r' ∧
      (dl{cterm memory2seq(h, l)} : CTm C Γ Δ _) = .memSeq .dyn h l ∧
      (dl{cterm memory2seq[d](h, l')} : CTm C Γ Δ _) = .memSeq d h l' := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Integers and conditions -/

example : dl{cterm i + j} = .app2 .add i j := rfl
example : dl{cterm i - j} = .app2 .sub i j := rfl
example : dl{cterm i == j} = .app2 .eq i j := rfl
example : dl{cterm i < j} = .app2 .lt i j := rfl
example : dl{cterm i <= j} = .app2 .le i j := rfl
example : dl{cterm ¬a} = .not a := rfl
example : dl{cterm a ∧ b} = .and a b := rfl
example : dl{cterm a ∨ b} = .or a b := rfl
example : dl{cterm a → b} = .imp a b := rfl
example : dl{cterm a ? s : t} = .ite a s t := rfl

/-! ## Comprehensions -/

example : dl{cterm {y ∈ S | y == y}} =
    .filter .set (.user "y") S (.app2 .eq (.tm (.pvV .here)) (.tm (.pvV .here))) := rfl
example : dl{cterm {y ∈ s ↦ y}} = .image .seq (.user "y") s (.tm (.pvV .here)) := rfl
example : dl{cterm map{y ∈ S ↦ y}} = .mapForeach (.user "y") S (.tm (.pvV .here)) := rfl
example : dl{cterm (∀ y ∈ m, true)} = .all .mset (.user "y") m (.app0 (.bool true)) := rfl
example : dl{cterm (∃ y ∈ f, true)} = .ex .map (.user "y") f (.app0 (.bool true)) := rfl

/-- With the domain written. -/
example {q r : CSrt} (d : Dom q p) (e : Img q p r p) (D : CTm C Γ Δ q) :
    dl{cterm {y ∈[d] D | true}} = .filter d (.user "y") D (.app0 (.bool true)) ∧
      dl{cterm {y ∈[e] D ↦ y}} = .image e (.user "y") D (.tm (.pvV .here)) ∧
      dl{cterm (∀ y ∈[d] D, true)} = .all d (.user "y") D (.app0 (.bool true)) ∧
      dl{cterm (∃ y ∈[d] D, true)} = .ex d (.user "y") D (.app0 (.bool true)) := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Formulas and rules -/

example (φ : Fml C Γ) : (dl{cfml base(φ)} : CFml C Γ Δ) = .base φ := rfl
example : dl{cfml fml(φ)} = φ := rfl
example : dl{cfml a} = .holds a := rfl
example : dl{cfml wd(s)} = .wd s := rfl
example : dl{cfml !fml(φ)} = .not φ := rfl
example : dl{cfml fml(φ) & fml(ψ)} = .and φ ψ := rfl
example : dl{cfml fml(φ) -> fml(ψ)} = .imp φ ψ := rfl
example : (dl{cfml (∀ y : .uint; wd(y))} : CFml C Γ Δ) = .all (.user "y") .uint (.wd (.tm (.pvV .here))) := rfl
example : (dl{cfml (∃ y : .uint; wd(y))} : CFml C Γ Δ) = .ex (.user "y") .uint (.wd (.tm (.pvV .here))) := rfl
example : (dl{cfml (∀ % : .int; wd(%0))} : CFml C Γ Δ) = .allL .int (.wd (.lvar .here)) := rfl
example : dl{cfml (let % := s; wd(%0))} = .letL s (.wd (.lvar .here)) := rfl
example : dl{cterm s ⇝ t} = TRule s t := rfl
example : dl{cfml fml(φ) ⇝ fml(ψ)} = FRule φ ψ := rfl

/-! ## How they nest -/

/-- `+` binds tighter than `<`, that than `∧`, that than `→`. -/
example : dl{cterm i + j < i ∧ a → b} = .imp (.and (.app2 .lt (.app2 .add i j) i) a) b := rfl
/-- `&` binds tighter than `->`; both group to the right. -/
example : dl{cfml fml(φ) & fml(ψ) & fml(χ) -> fml(φ) -> fml(ψ)} = .imp (.and φ (.and ψ χ)) (.imp φ ψ) := rfl
/-- Parentheses, in a term and in a formula. -/
example : dl{cfml (fml(φ) -> fml(ψ)) & (a ∨ (b ∧ c))} = .and (.imp φ ψ) (.holds (.or a (.and b c))) := rfl
/-- A name is the nearest binder of it; one under another counts it. -/
example : (dl{cfml (∀ y : .uint; (∀ z : .uint; y == z & (∃ y : .uint; y == z)))} : CFml C Γ Δ) =
    .all (.user "y") .uint (.all (.user "z") .uint (.and
      (.holds (.app2 .eq (.tm (.pvV (.there .here))) (.tm (.pvV .here))))
      (.ex (.user "y") .uint (.holds (.app2 .eq (.tm (.pvV .here)) (.tm (.pvV (.there .here)))))))) := rfl
/-- A binder with a `Var` in place has no name; its variable is still `#0`. -/
example (y : Var) : dl{cterm {‹y› ∈ S | #0 == #0}} = dl{cterm {z ∈ S | z == z}} ↔ y = .user "z" := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; rfl
/-- After a modality no name of a binder outside is in scope: locals are positions there. -/
example (P : Prog C (.val .uint :: Γ) (.val p :: Γ)) (y : CTm C (.val p :: Γ) Δ (.val p)) :
    (dl{cfml (∀ y : .uint; (⟨[P]⟩[.box] y == #0))} : CFml C Γ Δ) =
      .all (.user "y") .uint (.modal .box P (.holds (.app2 .eq y (.tm (.pvV .here))))) := rfl

/-! ## Names in scope

The readers take the names of the binders around, the innermost first, `none` for a binder
without a name. -/

open Lean Elab Command

/-- The term `t` reads as under the binders `bs`, as text. -/
def reads (bs : List (Option Lean.Name)) (t : TSyntax `coll_tm) : CommandElabM Unit := do
  let e ← liftMacroM (readTm bs t)
  logInfo (← liftCoreM (PrettyPrinter.ppTerm ⟨e.raw.rewriteBottomUp eraseMark⟩))
where eraseMark : Syntax → Syntax
  | .ident i r n p => .ident i r n.eraseMacroScopes p
  | s => s

/-- info: CTm.tm (Tm.pvV Solidity.Idx.here) -/
#guard_msgs in
run_cmd do reads [some `y, some `z] (← `(coll_tm| y))
/-- info: CTm.tm (Tm.pvV (Solidity.Idx.there Solidity.Idx.here)) -/
#guard_msgs in
run_cmd do reads [none, some `y] (← `(coll_tm| y))
-- a name no binder has is a Lean term
/-- info: y -/
#guard_msgs in
run_cmd do reads [some `z] (← `(coll_tm| y))
-- names are not in scope after a modality
/-- info: true -/
#guard_msgs in
run_cmd do
  let e ← liftMacroM (readFml [some `y] (← `(coll_fml| (⟨[P]⟩[m] y))))
  logInfo m!"{e.raw.find? (·.getId.eraseMacroScopes == `y) |>.isSome}"

end Solidity.Examples.SpecCollections.Notation
