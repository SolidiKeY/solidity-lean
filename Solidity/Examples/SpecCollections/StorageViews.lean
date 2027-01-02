import Solidity.Calculus.SpecCollections.StorageViews
import Solidity.Calculus.SpecCollections.Sequence
import Solidity.Syntax.Contract

/-!
# Storage arrays as sequences, used

An element read through the view, the length after a write and after a push, the prefix
a pop leaves, and one state variable whose writes leave the view of another.
-/

namespace Solidity.Examples.SpecCollections.StorageViews

open Solidity.SpecCollections

section Laws

variable {C : Contract} {Γ : Ctx} {Δ : List CSrt} {R : RefTy} {p : PrimTy} {σ : State C Γ}
  {ρ : CEnv Δ} (a : ArrTy R (.prim p)) (st : Tm C Γ .st) (r : Tm C Γ (.path (.ref R)))
  (d : Tm C Γ (.path (.ref (.array (.prim p))))) (i : Tm C Γ (.val .uint)) (x : Tm C Γ (.val p))

/-- Reading an element and reading the view agree, in both directions. -/
example {v : p.Denote} :
    (dl{cterm tm(storGet a st r i)} : CTm C Γ Δ (.val p)).eval ρ σ = some v ↔
      (dl{cterm array2seq[a](st, r)[toInt(tm(i))]} : CTm C Γ Δ (.val p)).eval ρ σ = some v :=
  ⟨array2seqOfGet a st r i σ ρ v, getOfArray2seq a st r i σ ρ v⟩

/-- After a write, the length of the view is the one before. -/
example {n : Int} (h : (dl{cterm |array2seq[a](storPut a st r i x, r)|} : CTm C Γ Δ .int).eval ρ σ =
      some n) : (dl{cterm |array2seq[a](st, r)|} : CTm C Γ Δ .int).eval ρ σ = some n := by
  obtain ⟨l, hl, rfl⟩ := eval_len.1 h
  exact lenOfSeqUpd _ _ _ σ ρ _ (eval_len.2 ⟨l, array2seqOfSave a st r i x σ ρ l hl, rfl⟩)

/-- After a push, the length of the view is one more. -/
example {l : List p.Denote}
    (h : (dl{cterm array2seq[.dyn](.app3 .push st d (.app1 .sval x), d)} :
      CTm C Γ Δ (.seq p)).eval ρ σ = some l) :
    (dl{cterm |array2seq[.dyn](st, d)| + |[tm(x)]|} : CTm C Γ Δ .int).eval ρ σ =
      some (l.length : Int) :=
  lenOfSeqConcat _ _ σ ρ _ (eval_len.2 ⟨l, array2seqOfPush st d x σ ρ l h, rfl⟩)

/-- After a pop, the view is a prefix of the one before; the length of the view is `.length`. -/
example : TRule (Δ := Δ) dl{cterm array2seq[.dyn](.app2 .pop st d, d)}
      dl{cterm array2seq[.dyn](st, d)[0 .. |array2seq[.dyn](st, d)| - 1]} ∧
    TRule (Δ := Δ) dl{cterm |array2seq[.dyn](st, d)|} dl{cterm toInt(tm(.app2 .len st d))} :=
  ⟨array2seqOfPop st d, lenOfArray2seq st d⟩

end Laws

/-! ## Two arrays -/

/-- Two state variables. -/
def TwoArrays : Contract := contract!{ uint[] xs; uint[] ys; }

variable {Γ : Ctx} {Δ : List CSrt} (st : Tm TwoArrays Γ .st) (x : Tm TwoArrays Γ (.val .uint))

/-- The path of `xs`. -/
abbrev xs : Tm TwoArrays Γ (.path (.ref (.array (.prim .uint)))) := .app0 (.root "xs" rfl)
/-- The path of `ys`. -/
abbrev ys : Tm TwoArrays Γ (.path (.ref (.array (.prim .uint)))) := .app0 (.root "ys" rfl)

/-- A push to `ys`, or `ys` saved whole, leaves the view of `xs`. -/
example (y : Tm TwoArrays Γ (.sv (.ref (.array (.prim .uint))))) :
    TRule (Δ := Δ) dl{cterm array2seq[.dyn](.app3 .push st ys (.app1 .sval x), xs)}
      dl{cterm array2seq[.dyn](st, xs)} ∧
    TRule (Δ := Δ) dl{cterm array2seq[.dyn](.app3 .save st ys y, xs)}
      dl{cterm array2seq[.dyn](st, xs)} := by
  refine ⟨array2seqOfPushFrame .dyn st ys _ xs ?_, array2seqOfSaveFrame .dyn st ys y xs ?_⟩ <;>
  · intro σ s t hs ht
    cases hs; cases ht
    decide

/-- The view of `xs` is defined in every state: the storage has every state variable. -/
example (σ : State TwoArrays Γ) (ρ : CEnv Δ) :
    (dl{cfml wd(array2seq[.dyn](.app0 .storage, xs))} : CFml TwoArrays Γ Δ).sat σ ρ :=
  (wdArray2seq .dyn _ _ σ ρ).2 ⟨σ.storage, .ofRoot "xs" rfl, _, rfl, rfl, rfl⟩

end Solidity.Examples.SpecCollections.StorageViews
