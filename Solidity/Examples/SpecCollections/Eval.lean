import Solidity.Calculus.SpecCollections.Eval

/-!
# The value lemmas of collection terms, used

Small facts about conditions, sequences and comprehensions, each from the values of
its terms.
-/

namespace Solidity.Examples.SpecCollections.Eval

open Solidity.SpecCollections

variable {C : Contract} {Γ : Ctx} {Δ : List CSrt} {σ : State C Γ} {ρ : CEnv Δ} {p q : PrimTy}

/-! ## Conditions -/

/-- `¬(a ∧ b)` and `¬a ∨ ¬b` agree where both operands are defined. -/
example {a b : CTm C Γ Δ (.val .bool)} {x y : Bool} (ha : a.eval ρ σ = some x)
    (hb : b.eval ρ σ = some y) :
    (dl{cterm ¬(a ∧ b)}).eval ρ σ = (dl{cterm (¬a) ∨ (¬b)}).eval ρ σ :=
  (eval_not (eval_and ha hb rfl)).trans
    (eval_or (eval_not ha) (eval_not hb) (by cases x <;> cases y <;> rfl)).symm

/-- `a ∧ b` holds where `b ∧ a` does, though each reads its first operand first. -/
example (a b : CTm C Γ Δ (.val .bool)) : dl{cfml a ∧ b ⇝ b ∧ a} :=
  fun _ _ => sat_and.trans (and_comm.trans sat_and.symm)

/-- `c ? t : u` is defined only where `c` is. -/
example {s : CSrt} (c : CTm C Γ Δ (.val .bool)) (t u : CTm C Γ Δ s)
    (h : (dl{cfml wd(c ? t : u)}).sat σ ρ) : (CFml.wd c).sat σ ρ :=
  let ⟨_, h⟩ := sat_wd.1 h
  let ⟨b, hb, _⟩ := eval_ite.1 h
  sat_wd.2 ⟨b, hb⟩

/-- `i < j` implies `i <= j`. -/
example (i j : CTm C Γ Δ .int) (h : (dl{cfml i < j}).sat σ ρ) : (dl{cfml i <= j}).sat σ ρ :=
  let ⟨a, ha, b, hb, h⟩ := sat_lt.1 h
  sat_le.2 ⟨a, ha, b, hb, Int.le_of_lt h⟩

/-- `i + j - j` is `i`, where both are defined. -/
example {i j : CTm C Γ Δ .int} {n m : Int} (hi : i.eval ρ σ = some n) (hj : j.eval ρ σ = some m) :
    (dl{cterm (i + j) - j}).eval ρ σ = i.eval ρ σ :=
  ((eval_arith ((eval_arith hi hj).1 rfl) hj).2 (Int.add_sub_cancel n m)).trans hi.symm

/-- `S ∪ T` is `T ∪ S`, by the values of `S` and `T`. -/
example (S T : CTm C Γ Δ (.set p)) : dl{cterm S ∪ T ⇝ T ∪ S} := by
  intro σ ρ v
  coll_cases S, T
  exact fun h => h ▸ congrArg some (FSet.ext fun a => by simp only [FSet.mem_union, or_comm])

/-! ## Sequences -/

/-- `([v] ++ s)[0]` is `v`, where `s` is defined. -/
example {s : CTm C Γ Δ (.seq p)} {v : CTm C Γ Δ (.val p)} {l : List p.Denote} {a : p.Denote}
    (hs : s.eval ρ σ = some l) (hv : v.eval ρ σ = some a) :
    (dl{cterm ([v] ++ s)[0]}).eval ρ σ = some a :=
  eval_get.2 ⟨a :: l, eval_concat.2 ⟨a :: [], eval_singleton.2 ⟨a, hv, rfl⟩, l, hs, rfl⟩,
    0, eval_num.2 rfl, Int.le_refl 0, rfl⟩

/-- `s[0 .. |s|]` is `s`. -/
example (s : CTm C Γ Δ (.seq p)) : dl{cterm s[0 .. |s|] ⇝ s} := by
  intro σ ρ v h
  obtain ⟨l, hl, n, hn, m, hm, -, rfl⟩ := eval_slice.1 h
  obtain ⟨l', hl', rfl⟩ := eval_len.1 hm
  cases eval_num.1 hn; cases hl.symm.trans hl'
  exact hl.trans (congrArg some (List.take_length (l := l)).symm)

/-- `s[i := x][i] == x` holds where the update is defined. -/
example (s : CTm C Γ Δ (.seq p)) (i : CTm C Γ Δ .int) (x : CTm C Γ Δ (.val p))
    (h : (dl{cfml wd(s[i := x])}).sat σ ρ) : (dl{cfml s[i := x][i] == x}).sat σ ρ := by
  obtain ⟨_, h⟩ := sat_wd.1 h
  obtain ⟨l, hl, n, hn, a, ha, hr, rfl⟩ := eval_upd.1 h
  refine sat_eq.2 ⟨a, eval_get.2 ⟨_, h, n, hn, hr.1, ?_⟩, ha⟩
  exact List.getElem?_set_self (by omega)

/-- A lookup has a value exactly in range. -/
example (l : List Nat) : (∃ v, getI l 2 = some v) ↔ 2 < l.length :=
  getI_isSome.trans ⟨fun h => by omega, fun h => by omega⟩

/-! ## Comprehensions -/

/-- The condition of a filter is true at each element it keeps. -/
example {x : Var} {S : CTm C Γ Δ (.set p)} {g : CTm C (.val p :: Γ) Δ (.val .bool)}
    {v : FSet p.Denote} (h : (dl{cterm {‹x› ∈ S | g}}).eval ρ σ = some v) {a : p.Denote}
    (ha : v.Mem a) : (CFml.holds g).sat (σ.push (t := .val p) a) ρ := by
  obtain ⟨w, -, -, rfl⟩ := eval_filter.1 h
  exact isTrue_iff.1 (FSet.mem_filter.1 ha).2

/-- An image has a value at each element of its domain. -/
example {x : Var} {s : CTm C Γ Δ (.seq p)} {t : CTm C (.val p :: Γ) Δ (.val q)}
    {v : List q.Denote} (h : (dl{cterm {‹x› ∈ s ↦ t}}).eval ρ σ = some v) :
    ∃ l : List p.Denote, s.eval ρ σ = some l ∧ v.length = l.length := by
  obtain ⟨l, hl, -, rfl⟩ := eval_image.1 h
  exact ⟨l, hl, List.length_map _⟩

/-- A map comprehension is defined only where its body is, at each key. -/
example {x : Var} {S : CTm C Γ Δ (.set p)} {t : CTm C (.val p :: Γ) Δ (.val q)}
    (h : (dl{cfml wd(map{‹x› ∈ S ↦ t})}).sat σ ρ) {a : CTm C Γ Δ (.val p)} {k : p.Denote}
    (hk : a.eval ρ σ = some k) (ha : (dl{cfml a ∈ S}).sat σ ρ) :
    (CFml.wd t).sat (σ.push (t := .val p) k) ρ := by
  obtain ⟨_, h⟩ := sat_wd.1 h
  obtain ⟨w, hw, h, -⟩ := eval_mapForeach.1 h
  obtain ⟨_, hk', _, hw', hm⟩ := sat_mem.1 ha
  cases hk.symm.trans hk'; cases hw.symm.trans hw'
  exact h k hm

/-- A bounded quantifier that holds, at an element of its domain. -/
example {x : Var} {m : CTm C Γ Δ (.mset p)} {g : CTm C (.val p :: Γ) Δ (.val .bool)}
    (h : (dl{cfml (∀ ‹x› ∈ m, g)}).sat σ ρ) {w : MSet p.Denote} (hw : m.eval ρ σ = some w)
    {a : p.Denote} (ha : w.Mem a) : (CFml.holds g).sat (σ.push (t := .val p) a) ρ := by
  obtain ⟨_, hw', -, h⟩ := eval_all.1 h
  cases hw.symm.trans hw'
  exact isTrue_iff.1 (MSet.all_iff.1 h a ha)

end Solidity.Examples.SpecCollections.Eval
