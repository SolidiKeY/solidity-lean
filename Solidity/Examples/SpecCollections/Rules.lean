import Solidity.Calculus.SpecCollections.Lower
import Solidity.Calculus.SpecCollections.Sequence
import Solidity.Calculus.Sound
import Solidity.Examples.SpecCollections.Contracts
import Solidity.Calculus.Closers

/-!
# The rules used, and how they print

A membership in a finite set of scalars leaves a formula of the calculus, which
`sol_prove` closes.
-/

namespace Solidity.Examples.SpecCollections.Rules

open Solidity.SpecCollections Solidity.Examples.SpecCollections.Contracts

/-! ## `sol_prove` closes what a rule leaves -/

/-- The literal `n`. -/
abbrev word {C : Contract} {Γ : Ctx} (n : Int) (h : PrimTy.uint.inRange n = true := by rfl) : Tm C Γ (.val .uint) :=
  .app0 (.lit (p := .uint) ⟨n, h⟩)

/-- `2 ∈ {1, 2, 3}`. -/
example (σ : State Members []) :
    (dl{cfml tm(word 2) ∈ ‹.setLit ([word 1, word 2, word 3].map .tm)›} : CFml Members [] []).sat σ
      (() : CEnv []) := by
  refine (memOfSetLit (Δ := []) _ _ σ ()).2 ⟨rfl, rfl, ?_⟩
  have h : Proves Members .all [] .nil (Fml.finiteMember (word 2) [word 1, word 2, word 3]) := by
    unfold Fml.finiteMember
    sol_prove
  exact h.fmlValid σ

/-! ## Printing -/

variable {C : Contract} {Γ : Ctx} {Δ : List CSrt} {p : PrimTy}
  (s t : CTm C Γ Δ (.seq p)) (i j : CTm C Γ Δ .int) (S : CTm C Γ Δ (.set .uint))
  (v : CTm C Γ Δ (.val p)) {q : CSrt} (d : Dom q p) (D : CTm C Γ Δ q)
  (a : ArrTy (.array (.prim p)) (.prim p)) (st : Tm C Γ .st)
  (r : Tm C Γ (.path (.ref (.array (.prim p)))))

/-- info: dl{cterm |s ++ t| ⇝ |s| + |t|} : Prop -/
#guard_msgs in
#check dl{cterm |s ++ t| ⇝ |s| + |t|}
/-- info: dl{cterm s[i := v][j] ⇝ (i == j) ? v : s[j]} : Prop -/
#guard_msgs in
#check dl{cterm s[i := v][j] ⇝ (i == j) ? v : s[j]}
/-- info: dl{cfml wd(s[i .. j]) ⇝ 0 <= i & (i <= j & j <= |s|)} : Prop -/
#guard_msgs in
#check dl{cfml wd(s[i .. j]) ⇝ 0 <= i & (i <= j & j <= |s|)}
/-- info: dl{cterm v ∈[d] D} : CTm C Γ Δ (CSrt.val PrimTy.bool) -/
#guard_msgs in
#check dl{cterm v ∈[d] D}
/-- info: dl{cterm {x ∈ S | (toInt(x) < 3) ∧ (∃ y ∈ ‹S.up›, x == y)}} : CTm C Γ Δ (CSrt.set PrimTy.uint) -/
#guard_msgs in
#check dl{cterm {x ∈ S | (toInt(x) < 3) ∧ (∃ y ∈ ‹S.up›, x == y)}}
/-- info: dl{cterm map{x ∈ S ↦ toInt(x) <= 2}} : CTm C Γ Δ (CSrt.map PrimTy.uint PrimTy.bool) -/
#guard_msgs in
#check dl{cterm map{x ∈ S ↦ toInt(x) <= 2}}
/-- info: dl{cterm (set(s) ∪ set(t)) ⊆ set(s)} : CTm C Γ Δ (CSrt.val PrimTy.bool) -/
#guard_msgs in
#check dl{cterm (set(s) ∪ set(t)) ⊆ set(s)}
/-- info: dl{cfml (∀ x : PrimTy.uint; (∀ y : PrimTy.uint; x == y -> !(y == x))) -> v ∈[d] D} : CFml C Γ Δ -/
#guard_msgs in
#check dl{cfml (∀ x : PrimTy.uint; (∀ y : PrimTy.uint; x == y -> !(y == x))) -> v ∈[d] D}
/-- info: dl{cfml (let % := multiset(s); |%0| == |‹s.upL›|)} : CFml C Γ Δ -/
#guard_msgs in
#check dl{cfml (let % := multiset(s); |%0| == |‹s.upL›|)}
/-- info: dl{cterm count(multiset(s) ⊎ multiset(t), v)} : CTm C Γ Δ CSrt.int -/
#guard_msgs in
#check dl{cterm count(multiset(s) ⊎ multiset(t), v)}
/-- info: dl{cterm mapGet(mapUpdate(mapEmpty, v, v), v)} : CTm C Γ Δ (CSrt.val p) -/
#guard_msgs in
#check dl{cterm mapGet(mapUpdate(mapEmpty, v, v), v)}
/-- info: dl{cterm array2seq[a](st, r)[0 .. i] ++ [v]} : CTm C Γ Δ (CSrt.seq p) -/
#guard_msgs in
#check dl{cterm array2seq[a](st, r)[0 .. i] ++ [v]}

/-! An index counts every binder, and a name reads back as the one it was printed for. -/

variable (S' : CTm C (.val .uint :: Γ) Δ (.set .uint))

/-- info: dl{cterm |{x ∈ S' | #1 == x}|} : CTm C (LTy.val PrimTy.uint :: Γ) Δ CSrt.int -/
#guard_msgs in
#check dl{cterm |{x ∈ S' | #1 == x}|}

/-- info: dl{cterm {x ∈ S | (∃ y ∈ ‹S.up›, (∃ x ∈ ‹S.up.up›, (#2 == x) ∧ (y == x)))}} : CTm C Γ Δ (CSrt.set PrimTy.uint) -/
#guard_msgs in
#check dl{cterm {x ∈ S | (∃ y ∈ ‹S.up›, (∃ x ∈ ‹S.up.up›, (#2 == x) ∧ (y == x)))}}

/-- info: dl{cfml (∀ x : PrimTy.uint; (⟨[Prog.nil]⟩[Modality.box] #0 == #0))} : CFml C Γ Δ -/
#guard_msgs in
#check (dl{cfml (∀ x : .uint; (⟨[(.nil : Prog C (.val .uint :: Γ) _)]⟩[.box] #0 == #0))} : CFml C Γ Δ)

end Solidity.Examples.SpecCollections.Rules
