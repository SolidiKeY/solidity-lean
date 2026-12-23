import Solidity.Calculus.SpecCollections.Definedness
import Solidity.Calculus.SpecCollections.Print

/-!
# Definedness of collection terms, reduced

Each `wd…` rule used: nested terms reduced to the side conditions of their symbols,
terms that are never defined, and how the rules print.
-/

namespace Solidity.Examples.SpecCollections.Definedness

open Solidity.SpecCollections

variable {C : Contract} {Γ : Ctx} {Δ : List CSrt} {p k q : PrimTy} {σ : State C Γ} {ρ : CEnv Δ}
  (s t : CTm C Γ Δ (.seq p)) (i j : CTm C Γ Δ .int) (S : CTm C Γ Δ (.set p))
  (v : CTm C Γ Δ (.val p)) (key : CTm C Γ Δ (.val k)) (m : CTm C Γ Δ (.map k p))
  (n : CTm C Γ Δ (.mset p)) (g : CTm C (.val p :: Γ) Δ (.val .bool))

/-! ## Nested terms -/

/-- `|s ++ [v]|` is defined where `s` and `v` are. -/
example : dl{cfml wd(|s ++ [v]|) ⇝ wd(s) & wd(v)} := fun σ ρ =>
  (wdUnary _ _ σ ρ).trans <| (wdBinary _ rfl _ _ σ ρ).trans <| and_congr_right' (wdUnary _ _ σ ρ)

/-- `(s ++ t)[i]` is defined where `i` is an index of the whole. -/
example : dl{cfml wd((s ++ t)[i]) ⇝ (wd(s) & wd(t)) & wd(i) & 0 <= i & i < |s ++ t|} := fun σ ρ =>
  (wdSeqGet _ _ σ ρ).trans (and_congr_left' (wdBinary _ rfl _ _ σ ρ))

/-- A slice of a slice: only its own bounds are left to check. -/
example : dl{cfml wd(s[0 .. i][j .. i]) ⇝ 0 <= j & j <= i & i <= |s[0 .. i]|} := wdSeqSub _ _ _

/-- What `s[i := v][j]` asks: both indices in range. -/
example : dl{cfml wd(s[i := v][j]) ⇝
    (wd(v) & 0 <= i & i < |s|) & wd(j) & 0 <= j & j < |s[i := v]|} := fun σ ρ =>
  (wdSeqGet _ _ σ ρ).trans (and_congr_left' (wdSeqUpd _ _ _ σ ρ))

/-- An update of a map is defined where the map, the key and the value are. -/
example (h : (dl{cfml wd(m) & wd(key) & wd(v)}).sat σ ρ) :
    (dl{cfml wd(mapUpdate(m, key, v))}).sat σ ρ := (wdMapUpdate _ _ _ σ ρ).2 h

/-- A key found in a map is a key of its domain. -/
example (h : (dl{cfml wd(mapGet(m, key))}).sat σ ρ) : (dl{cfml key ∈ m}).sat σ ρ :=
  (wdMapGet _ _ σ ρ).1 h

/-! ## Conditionals and comprehensions -/

/-- A lookup under its guard: `s[i]` is asked for only where the guard holds. -/
example : dl{cfml wd(i < |s| ? s[i] : v) ⇝ wd(i < |s|) &
    (i < |s| -> (wd(s) & wd(i) & 0 <= i & i < |s|)) & (¬(i < |s|) -> wd(v))} := fun σ ρ =>
  (wdIte _ _ _ σ ρ).trans <| and_congr_right' <| and_congr_left' <|
    imp_congr_right fun _ => wdSeqGet _ _ σ ρ

/-- Over the empty set any body is defined. -/
example (x : Var) (t : CTm C (.val p :: Γ) Δ (.val q)) :
    (dl{cfml wd(map{‹x› ∈ set(seqEmpty) ↦ t})}).sat σ ρ := by
  refine (wdMapForeach _ _ _ σ ρ).2 ⟨rfl, fun v h => ?_⟩
  obtain ⟨_, -, _, hS, h⟩ := sat_mem.1 h
  cases hS
  cases FSet.mem_ofList.1 h

/-- A filter and a bounded quantifier over the same domain ask the same. -/
example (x : Var) : dl{cfml wd({‹x› ∈ S | g}) ⇝ wd((∀ ‹x› ∈ S, g))} := fun σ ρ =>
  (wdFilter _ _ _ _ σ ρ).trans (wdAll _ _ _ _ σ ρ).symm

/-- The image of a defined body is defined where the domain is. -/
example (x : Var) (h : (CFml.wd s).sat σ ρ) : (dl{cfml wd({‹x› ∈ s ↦ #0})}).sat σ ρ :=
  (wdImage _ _ _ _ σ ρ).2 ⟨h, fun _ _ => rfl⟩

/-! ## Never defined -/

/-- `s[-1]`. -/
example : ¬ (dl{cfml wd(s[0 - 1])}).sat σ ρ := fun h => by
  obtain ⟨_, ha, _, hb, h⟩ := sat_le.1 ((wdSeqGet _ _ σ ρ).1 h).2.2.1
  cases ha; cases hb
  exact absurd h (by decide)

/-- A multiplicity of `-1`. -/
example : ¬ (dl{cfml wd(msetUpdate(n, v, 0 - 1))}).sat σ ρ := fun h => by
  obtain ⟨_, ha, _, hb, h⟩ := sat_le.1 ((wdMsetUpd _ _ _ σ ρ).1 h).2.2
  cases ha; cases hb
  exact absurd h (by decide)

/-! ## Printing -/

/-- info: wdSeqGet s i : dl{cfml wd(s[i]) ⇝ wd(s) & (wd(i) & (0 <= i & i < |s|))} -/
#guard_msgs in
#check wdSeqGet s i
/-- info: wdFilter Dom.set (Var.user "x") S g : dl{cfml wd({x ∈ S | g}) ⇝ wd(S) & (∀ x : p; x ∈ ‹S.up› -> wd(g))} -/
#guard_msgs in
#check wdFilter .set (.user "x") S g

end Solidity.Examples.SpecCollections.Definedness
