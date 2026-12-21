import Solidity.Correctness.Lowering.Total.Decode.FullDomain.MetadataOwners

/-! Positional uniqueness of retained metadata. Payload equality and written
names play no role in owner identity. These laws add no production premise. -/
namespace Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.Metadata

private theorem indexed_keys {α κ : Type} (xs : List α) (tag : Nat → κ)
    (inj : ∀ i j, tag i = tag j → i = j) :
    (xs.zipIdx.map fun p => tag p.2).Nodup := by
  have h : (xs.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  exact List.pairwise_map.mpr ((List.pairwise_map.mp h).imp
    fun h e => h (inj _ _ e))

private theorem flat_keys {α κ β ν : Type} (xs : List α) (key : α → κ)
    (f : α → List β) (out : β → ν) (h : (xs.map key).Nodup)
    (within : ∀ a ∈ xs, ((f a).map out).Nodup)
    (apart : ∀ a ∈ xs, ∀ b ∈ xs, ∀ x ∈ f a, ∀ y ∈ f b,
      out x = out y → key a = key b) :
    ((xs.flatMap f).map out).Nodup := by
  rw [List.map_flatMap]
  apply List.pairwise_flatMap.mpr
  refine ⟨within, ?_⟩
  apply (List.pairwise_map.mp h).imp_of_mem
  intro a b ha hb hab x hx y hy he
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
  exact hab (apart a ha b hb u hu v hv he)

private theorem tag_keys {α κ ν : Type} (xs : List α) (key : α → κ)
    (tag : κ → ν) (h : (xs.map key).Nodup)
    (inj : ∀ a b, tag a = tag b → a = b) :
    (xs.map fun p => tag (key p)).Nodup :=
  List.pairwise_map.mpr ((List.pairwise_map.mp h).imp fun h e => h (inj _ _ e))

/-- Root and recorded frame indices never alias, even for equal contracts. -/
theorem contracts_keys_nodup (r : Request) : ((contracts r).map Prod.fst).Nodup := by
  simp only [contracts, List.map_append, List.map_map, List.map_cons, List.map_nil]
  simp only [List.singleton_append, List.nodup_cons]
  constructor
  · simp
  · exact indexed_keys _ _ (by intro i j h; cases h; rfl)

/-- Declaration tags distinguish functions, constructors, errors and both scopes. -/
theorem declarations_keys_nodup (r : Request) :
    ((declarations r).map Prod.fst).Nodup := by
  have fiber (o : ContractOwner) (c : Contract) :
      ((c.funs.zipIdx.map (fun p : (String × FunDecl) × Nat => (DeclarationOwner.function o p.2, p.1.2)) ++
        c.ctor.toList.map (fun d => (DeclarationOwner.ctor o, d)) ++
        c.errors.zipIdx.map (fun p : (String × FunDecl) × Nat => (DeclarationOwner.error o p.2, p.1.2))).map Prod.fst).Nodup := by
    have hf := indexed_keys c.funs (DeclarationOwner.function o)
      (by intro i j h; cases h; rfl)
    have he := indexed_keys c.errors (DeclarationOwner.error o)
      (by intro i j h; cases h; rfl)
    cases hc : c.ctor <;>
      simp_all [Function.comp_def, List.map_append, List.map_map, List.nodup_append,
        List.mem_map, List.mem_zipIdx_iff_getElem?] <;> grind
  have main := flat_keys (contracts r) Prod.fst _ Prod.fst (contracts_keys_nodup r)
    (fun p _ => fiber p.1 p.2)
    (by
      intro a ha b hb x hx y hy he
      simp only [List.mem_append, List.mem_map, Prod.exists] at hx hy
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
        grind)
  have caller := indexed_keys r.input.scope.funs DeclarationOwner.callerScope
    (by intro i j h; cases h; rfl)
  have callee (c : CalleeRequest) := indexed_keys c.scope DeclarationOwner.calleeScope
    (by intro i j h; cases h; rfl)
  cases hc : r.callee <;>
    simp_all [Function.comp_def, declarations, List.map_append, List.map_map, List.nodup_append,
      List.mem_flatMap, List.mem_map, Prod.exists] <;> grind

/-- Modifier indices remain distinct within and across declaration owners. -/
theorem modifiers_keys_nodup (r : Request) : ((modifiers r).map Prod.fst).Nodup := by
  unfold modifiers
  apply flat_keys _ Prod.fst _ _ (declarations_keys_nodup r)
  · intro p _
    simpa only [List.map_map] using indexed_keys p.2.mods (fun i => (p.1, i))
      (by intro i j h; exact (Prod.mk.inj h).2)
  · intro a ha b hb x hx y hy he
    simp only [List.mem_map, Prod.exists] at hx hy
    grind

/-- Empty widths containers count as owners just like nonempty containers. -/
theorem widthTables_keys_nodup (r : Request) :
    ((widthTables r).map Prod.fst).Nodup := by
  have main := flat_keys (contracts r) Prod.fst _ Prod.fst (contracts_keys_nodup r)
    (fun p _ => show (([(WidthsOwner.contract p.1, p.2.widths)] ++
      p.2.structs.zipIdx.map (fun s : (String × String) × Nat => (WidthsOwner.structFields p.1 s.2,
        Semantics.structWidths s.1.2))).map Prod.fst).Nodup from by
      have hs := indexed_keys p.2.structs (WidthsOwner.structFields p.1)
        (by intro i j h; cases h; rfl)
      simp_all [Function.comp_def, List.map_map, List.mem_map])
    (by
      intro a ha b hb x hx y hy he
      simp only [List.mem_append, List.mem_singleton, List.mem_map, Prod.exists] at hx hy
      grind)
  have hd := tag_keys _ Prod.fst WidthsOwner.declaration (declarations_keys_nodup r)
    (by intro a b h; cases h; rfl)
  have hm := tag_keys _ Prod.fst (fun p => WidthsOwner.modifier p.1 p.2)
    (modifiers_keys_nodup r) (by intro a b h; cases a; cases b; cases h; rfl)
  simp only [widthTables, List.map_append, List.map_map, List.nodup_append,
    List.mem_flatMap, List.mem_map, Prod.exists, Function.comp_def]
  refine ⟨⟨main, hd, ?_⟩, hm, ?_⟩ <;>
    simp [List.mem_flatMap, List.mem_append, List.mem_map, Prod.exists, Prod.mk.injEq] <;> grind

/-- Empty bodies are represented and do not collapse distinct owners. -/
theorem bodies_keys_nodup (r : Request) : ((bodies r).map Prod.fst).Nodup := by
  have hd := tag_keys _ Prod.fst BodyOwner.declaration (declarations_keys_nodup r)
    (by intro a b h; cases h; rfl)
  have hm := tag_keys _ Prod.fst (fun p => BodyOwner.modifier p.1 p.2)
    (modifiers_keys_nodup r) (by intro a b h; cases a; cases b; cases h; rfl)
  simp only [bodies, List.map_append, List.map_map, List.nodup_append, List.mem_map, Function.comp_def]
  refine ⟨hd, hm, ?_⟩
  grind

/-- Direct expression roots retain both modifier and argument positions. -/
theorem expressions_keys_nodup (r : Request) :
    ((expressions r).map Prod.fst).Nodup := by
  have hi := flat_keys (contracts r) Prod.fst _ Prod.fst (contracts_keys_nodup r)
    (fun p _ => show ((p.2.inits.zipIdx.map (fun (e, i) =>
      (ExpressionOwner.initializer p.1 i, e.2))).map Prod.fst).Nodup from by
      simpa only [List.map_map] using indexed_keys p.2.inits (ExpressionOwner.initializer p.1)
        (by intro i j h; cases h; rfl))
    (by
      intro a ha b hb x hx y hy he
      simp only [List.mem_map, Prod.exists] at hx hy
      grind)
  have hm := flat_keys (modifiers r) Prod.fst _ Prod.fst (modifiers_keys_nodup r)
    (fun p _ => show ((p.2.args.zipIdx.map (fun (e, i) =>
      (ExpressionOwner.modifierArgument p.1.1 p.1.2 i, e))).map Prod.fst).Nodup from by
      simpa only [List.map_map] using indexed_keys p.2.args
        (ExpressionOwner.modifierArgument p.1.1 p.1.2) (by intro i j h; cases h; rfl))
    (by
      intro a ha b hb x hx y hy he
      simp only [List.mem_map, Prod.exists] at hx hy
      grind)
  simp [expressions, List.map_append, List.nodup_append,
    List.mem_flatMap, List.mem_map, Prod.exists]
  exact ⟨hi, hm, by grind⟩

/-- Equal owner keys select one position and one exact payload. -/
theorem owner_position_unique {κ α : Type} {xs : List (κ × α)}
    (distinct : (xs.map Prod.fst).Nodup) {o : κ} {v w : α} {i j : Nat}
    (hi : xs[i]? = some (o, v)) (hj : xs[j]? = some (o, w)) :
    i = j ∧ v = w := by
  have ki : (xs.map Prod.fst)[i]? = some o := by simp [List.getElem?_map, hi]
  have kj : (xs.map Prod.fst)[j]? = some o := by simp [List.getElem?_map, hj]
  have bound : i < (xs.map Prod.fst).length :=
    (List.getElem?_eq_some_iff.mp ki).choose
  have eq := List.getElem?_inj bound distinct (ki.trans kj.symm)
  exact ⟨eq, congrArg Prod.snd (Option.some.inj (hi.symm.trans (eq ▸ hj)))⟩

private theorem unique_selection {κ α : Type} {xs : List (κ × α)}
    (distinct : (xs.map Prod.fst).Nodup) (o : κ) (v : α) :
    (o, v) ∈ xs ↔ ∃ i : Nat, xs[i]? = some (o, v) ∧
      ∀ (j : Nat) w, xs[j]? = some (o, w) → j = i ∧ w = v := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
    exact ⟨i, hi, fun _ _ hj => owner_position_unique distinct hj hi⟩
  · rintro ⟨i, hi, _⟩
    exact List.mem_iff_getElem?.mpr ⟨i, hi⟩

/-- Lookup succeeds exactly at the unique position of this owner and value. -/
theorem contracts_selection_iff (r : Request) (o : ContractOwner) (v : Contract) :
    contract r o = some v ↔ ∃ i : Nat, (contracts r)[i]? = some (o, v) ∧
      ∀ (j : Nat) w, (contracts r)[j]? = some (o, w) → j = i ∧ w = v :=
  (mem_contracts_iff r o v).symm.trans (unique_selection (contracts_keys_nodup r) o v)

/-- Lookup succeeds exactly at the unique position of this owner and value. -/
theorem declarations_selection_iff (r : Request) (o : DeclarationOwner) (v : FunDecl) :
    declaration r o = some v ↔ ∃ i : Nat, (declarations r)[i]? = some (o, v) ∧
      ∀ (j : Nat) w, (declarations r)[j]? = some (o, w) → j = i ∧ w = v :=
  (mem_declarations_iff r o v).symm.trans (unique_selection (declarations_keys_nodup r) o v)

/-- Lookup succeeds exactly at the unique position of this owner and value. -/
theorem modifiers_selection_iff (r : Request) (o : DeclarationOwner × Nat) (v : ModApp) :
    modifier r o.1 o.2 = some v ↔ ∃ i : Nat, (modifiers r)[i]? = some (o, v) ∧
      ∀ (j : Nat) w, (modifiers r)[j]? = some (o, w) → j = i ∧ w = v :=
  (mem_modifiers_iff r o.1 o.2 v).symm.trans (unique_selection (modifiers_keys_nodup r) o v)

/-- Lookup succeeds exactly at the unique position of this owner and value. -/
theorem widthTables_selection_iff (r : Request) (o : WidthsOwner) (v : List (String × Nat)) :
    widths r o = some v ↔ ∃ i : Nat, (widthTables r)[i]? = some (o, v) ∧
      ∀ (j : Nat) w, (widthTables r)[j]? = some (o, w) → j = i ∧ w = v :=
  (mem_widthTables_iff r o v).symm.trans (unique_selection (widthTables_keys_nodup r) o v)

/-- Lookup succeeds exactly at the unique position of this owner and value. -/
theorem bodies_selection_iff (r : Request) (o : BodyOwner) (v : List RawStmt) :
    body r o = some v ↔ ∃ i : Nat, (bodies r)[i]? = some (o, v) ∧
      ∀ (j : Nat) w, (bodies r)[j]? = some (o, w) → j = i ∧ w = v :=
  (mem_bodies_iff r o v).symm.trans (unique_selection (bodies_keys_nodup r) o v)

/-- Lookup succeeds exactly at the unique position of this owner and value. -/
theorem expressions_selection_iff (r : Request) (o : ExpressionOwner) (v : RawExpr) :
    expression r o = some v ↔ ∃ i : Nat, (expressions r)[i]? = some (o, v) ∧
      ∀ (j : Nat) w, (expressions r)[j]? = some (o, w) → j = i ∧ w = v :=
  (mem_expressions_iff r o v).symm.trans (unique_selection (expressions_keys_nodup r) o v)

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.Metadata
