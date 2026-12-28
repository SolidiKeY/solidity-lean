import Solidity.TokenSpec.Clauses

/-! # The binder `othersKept` picks clashes with no name it must not capture -/
namespace Solidity.TokenSpec
/-- A binder that clashes with none of the names `xs`. -/
structure Fresh (k : Name) (xs : List Name) : Prop where
  out : ∀ x ∈ xs, x ≠ k ∧ Var.ofName x ≠ Var.ofName k
  old : Var.ofName k ≠ oldVar
  msg : k ≠ "msg"
theorem ofName_a (s : String) : Var.ofName ("a" ++ s) = .user ("a" ++ s) := by
  let T := s.data.takeWhile (!·.isDigit)
  let D := s.data.dropWhile (!·.isDigit)
  have ne : ∀ (c : Char) (l : List Char), c ≠ 'a' → (String.mk (c :: l) == String.mk ('a' :: T)) = false :=
    fun c l h => beq_eq_false_iff_ne.mpr fun e => h (List.cons.inj (String.mk.inj e)).1
  have p : FreshNames.parse ("a" ++ s) = (if D.isEmpty || !D.all (·.isDigit) then none else
    ([("se", "se"), ("sp", "sp"), ("ie", "ie"), ("mv", "mv"), ("brk", "brk"), ("cnt", "cnt"),
      ("ret", "ret"), ("first", "first"), ("source", "source")].find? (·.2 == String.mk ('a' :: T))).map
      (fun row => (row.1, D.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0))) := rfl
  have f : ([("se", "se"), ("sp", "sp"), ("ie", "ie"), ("mv", "mv"), ("brk", "brk"), ("cnt", "cnt"),
      ("ret", "ret"), ("first", "first"), ("source", "source")].find? (·.2 == String.mk ('a' :: T))) = none := by
    simp only [List.find?_cons, List.find?_nil]
    rw [show ("se" == _) = false from ne _ _ (by decide), show ("sp" == _) = false from ne _ _ (by decide),
     show ("ie" == _) = false from ne _ _ (by decide), show ("mv" == _) = false from ne _ _ (by decide),
     show ("brk" == _) = false from ne _ _ (by decide), show ("cnt" == _) = false from ne _ _ (by decide),
     show ("ret" == _) = false from ne _ _ (by decide), show ("first" == _) = false from ne _ _ (by decide),
     show ("source" == _) = false from ne _ _ (by decide)]
  unfold Var.ofName
  rw [p, f, Option.map_none, ite_self]
/-- The binder `othersKept` picks. -/
theorem fresh (xs : List Name) : Fresh (if "a" ∈ xs then "a" ++ String.join xs else "a") xs := by
  have long : ∀ (l : List String) (acc : String), acc.length ≤ (l.foldl (· ++ ·) acc).length ∧
      ∀ x ∈ l, x.length ≤ (l.foldl (· ++ ·) acc).length := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨Nat.le_refl _, nofun⟩
    | cons y l ih =>
      intro acc
      obtain ⟨a, b⟩ := ih (acc ++ y)
      rw [String.length_append] at a
      refine ⟨by simp only [List.foldl_cons]; omega, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [List.foldl_cons]; omega
      · exact b x hx
  obtain ⟨s, e, out⟩ : ∃ s, (if "a" ∈ xs then "a" ++ String.join xs else "a") = "a" ++ s ∧
      ∀ x ∈ xs, x ≠ "a" ++ s := by
    split
    · refine ⟨_, rfl, fun x hx e => ?_⟩
      have a : x.length ≤ (String.join xs).length := (long xs "").2 x hx
      have := congrArg String.length e
      rw [String.length_append] at this
      change _ = 1 + _ at this
      omega
    · rename_i n; exact ⟨"", rfl, fun x hx e => n ((show x = "a" from e) ▸ hx)⟩
  have head : ∀ t : String, t.data.head? ≠ some 'a' → "a" ++ s ≠ t := fun t h e => h (by rw [← e]; rfl)
  rw [e]
  refine ⟨fun x hx => ⟨out x hx, fun h => ?_⟩, ?_, head _ (by decide)⟩
  · rw [ofName_a] at h
    unfold Var.ofName at h
    split at h
    · split at h
      · cases h
      · exact out x hx (Var.user.inj h)
    · exact out x hx (Var.user.inj h)
  · rw [ofName_a]; intro h; exact head "old" (by decide) (Var.user.inj h)
end Solidity.TokenSpec
