import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Base
import Solidity.Correctness.Lowering.Total.RawTypeAgreement.Rows

/-! Array-child metadata transport preserves first-match observations and root-width omission. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open FunctionTypeParserLaws

private def arrayTail (l : List Char) : Option (List Char) :=
  match l with
  | '[' :: ']' :: c :: cs =>
    if c = '[' ∨ c = '{' ∨ c = '#' then some (c :: cs) else none
  | _ => none

private theorem arrayTail_string (l : List Char) :
    (if (String.mk l).startsWith "[][" || (String.mk l).startsWith "[]{" ||
      (String.mk l).startsWith "[]#" then some ((String.mk l).drop 2) else none) =
    (arrayTail l).map String.mk := by
  rw [startsWith_lit, startsWith_lit, startsWith_lit, Str.drop_mk]
  change (if decide (l.take 3 = ['[', ']', '[']) ||
    decide (l.take 3 = ['[', ']', '{']) || decide (l.take 3 = ['[', ']', '#'])
    then some (String.mk (l.drop 2)) else none) = _
  cases l with
  | nil => rfl
  | cons a l =>
    cases l with
    | nil => simp [arrayTail]
    | cons b l =>
      cases l with
      | nil => simp [arrayTail]
      | cons c cs =>
        by_cases ha : a = '['
        · subst a
          by_cases hb : b = ']'
          · subst b
            simp [arrayTail, Bool.or_eq_true, decide_eq_true_eq, or_assoc]
          · simp [arrayTail, hb]
        · simp [arrayTail, ha]

/-- A nonempty structural path retained below an array prefix. -/
def ArrayRowKey (k : String) : Prop :=
  ∃ c cs, k.data = c :: cs ∧ (c = '[' ∨ c = '{' ∨ c = '#')

private theorem arrayTail_sound {l t : List Char} (h : arrayTail l = some t) :
    l = ['[', ']'] ++ t := by
  unfold arrayTail at h
  split at h
  · split at h
    · cases h
      rfl
    · cases h
  · cases h

private theorem arrayTail_complete (k : String) (h : ArrayRowKey k) :
    arrayTail (['[', ']'] ++ k.data) = some k.data := by
  obtain ⟨c, cs, eq, allowed⟩ := h
  simp only [eq, List.cons_append, List.nil_append, arrayTail, if_pos allowed]

private theorem array_under_cons (r : String) (n : Nat) (rows : List (String × Nat)) :
    shapeUnder ((r,n)::rows) "[]" =
      match arrayTail r.data with
      | none => shapeUnder rows "[]"
      | some t => (String.mk t,n)::shapeUnder rows "[]" := by
  cases r with
  | mk l =>
    unfold shapeUnder
    rw [List.filterMap_cons]
    simp only [show "[]" ++ "[" = "[][" from rfl,
      show "[]" ++ "{" = "[]{" from rfl, show "[]" ++ "#" = "[]#" from rfl,
      show "[]".length = 2 from rfl]
    have h := arrayTail_string l
    cases ht : arrayTail l <;> simp only [ht, Option.map_none, Option.map_some] at h
    all_goals split at h <;> simp_all

/-- First lookup is preserved at every structural child key, without normalizing rows. -/
theorem lookup_array_under (k : String) (hk : ArrayRowKey k) :
    ∀ rows : List (String × Nat),
    Semantics.lookupBy k (shapeUnder rows "[]") =
      Semantics.lookupBy ("[]" ++ k) rows
  | [] => rfl
  | (r,n)::rows => by
    rw [array_under_cons]
    cases ht : arrayTail r.data with
    | none =>
      have ne : "[]" ++ k ≠ r := by
        intro eq
        have ed := congrArg String.data eq
        simp only [String.data_append] at ed
        have hc := arrayTail_complete k hk
        rw [ed, ht] at hc
        cases hc
      simp only [Semantics.lookupBy, if_neg ne]
      exact lookup_array_under k hk rows
    | some t =>
      have hr : r = "[]" ++ String.mk t := by
        apply String.ext
        exact arrayTail_sound ht
      subst r
      have eq : ("[]" ++ k = "[]" ++ String.mk t) ↔ k = String.mk t := by
        constructor
        · intro h
          apply String.ext
          have hd := congrArg String.data h
          simpa only [String.data_append, List.cons_append, List.nil_append,
            List.cons.injEq, true_and] using hd
        · intro h; rw [h]
      simp only [Semantics.lookupBy, eq, lookup_array_under k hk rows]

private theorem arrayTail_nonempty {l t : List Char} (h : arrayTail l = some t) : t ≠ [] := by
  unfold arrayTail at h
  split at h
  · split at h
    · cases h; simp
    · cases h
  · cases h

/-- The selected subtree omits its exact root-width row. -/
theorem lookup_array_under_root : ∀ rows : List (String × Nat),
    Semantics.lookupBy "" (shapeUnder rows "[]") = none
  | [] => rfl
  | (r,n)::rows => by
    rw [array_under_cons]
    cases ht : arrayTail r.data with
    | none => exact lookup_array_under_root rows
    | some t =>
      have ne : "" ≠ String.mk t := by
        intro h
        exact arrayTail_nonempty ht (congrArg String.data h).symm
      simp only [Semantics.lookupBy, if_neg ne, lookup_array_under_root rows]

private theorem array_prefix_test (l k : List Char) :
    (String.mk ('[' :: ']' :: l)).startsWith ("[]" ++ String.mk k) =
      (String.mk l).startsWith (String.mk k) := by
  rw [show "[]" ++ String.mk k = String.mk ('[' :: ']' :: k) from rfl]
  simp [Str.startsWith_mk]

private theorem array_prefix_drop (l k : List Char) :
    (String.mk ('[' :: ']' :: l)).drop (("[]" ++ String.mk k).length + 1) =
      (String.mk l).drop ((String.mk k).length + 1) := by
  rw [show "[]" ++ String.mk k = String.mk ('[' :: ']' :: k) from rfl]
  simp [Str.drop_mk]

private theorem ArrayRowKey.append {k : String} (h : ArrayRowKey k) (s : String) :
    ArrayRowKey (k ++ s) := by
  obtain ⟨c, cs, eq, allowed⟩ := h
  exact ⟨c, cs ++ s.data, by simp [String.data_append, eq], allowed⟩

private theorem ArrayRowKey.marker {k : String} (h : k = "" ∨ ArrayRowKey k) :
    ArrayRowKey (k ++ "#function(") := by
  rcases h with rfl | h
  · exact ⟨'#', "function(".data, rfl, Or.inr (Or.inr rfl)⟩
  · exact h.append _

private theorem arrayTail_rejected (l : List Char) (k : String) (hk : ArrayRowKey k)
    (h : arrayTail l = none) : (String.mk l).startsWith ("[]" ++ k) = false := by
  cases he : (String.mk l).startsWith ("[]" ++ k) with
  | false => rfl
  | true =>
    have hp : l.take (("[]" ++ k).data.length) = ("[]" ++ k).data := by
      change (String.mk l).startsWith (String.mk ("[]" ++ k).data) = true at he
      simpa only [Str.startsWith_mk, decide_eq_true_eq] using he
    have hl : l = ("[]" ++ k).data ++ l.drop (("[]" ++ k).data.length) := by
      calc
        l = l.take (("[]" ++ k).data.length) ++ l.drop (("[]" ++ k).data.length) := (List.take_append_drop _ _).symm
        _ = _ := by rw [hp]
    obtain ⟨c, cs, eq, allowed⟩ := hk
    rw [hl] at h
    simp only [String.data_append, eq, List.cons_append, List.nil_append,
      arrayTail, if_pos allowed] at h
    cases h

private theorem fn_array_prefix (r k : String) :
    (if ("[]" ++ r).startsWith (("[]" ++ k) ++ "#function(") then
      some (("[]" ++ r).drop (("[]" ++ k).length + 1)) else none) =
    (if r.startsWith (k ++ "#function(") then some (r.drop (k.length + 1)) else none) := by
  cases r with
  | mk l =>
    cases k with
    | mk ks =>
      rw [String.append_assoc]
      rw [show "[]" ++ String.mk l = String.mk ('[' :: ']' :: l) from rfl,
        show String.mk ks ++ "#function(" = String.mk (ks ++ "#function(".data) from rfl]
      rw [array_prefix_test, array_prefix_drop]

/-- The selected function marker is transported without parsing its components. -/
theorem fnRow_array_under (k : String) (hk : k = "" ∨ ArrayRowKey k) :
    ∀ rows : List (String × Nat),
    fnRow? (shapeUnder rows "[]") k = fnRow? rows ("[]" ++ k)
  | [] => rfl
  | (r,n)::rows => by
    rw [array_under_cons]
    cases ht : arrayTail r.data with
    | none =>
      have hn : r.startsWith (("[]" ++ k) ++ "#function(") = false := by
        simpa only [String.append_assoc] using
          arrayTail_rejected r.data (k ++ "#function(") (ArrayRowKey.marker hk) ht
      simp only [fnRow?, List.findSome?_cons, hn, Bool.false_eq_true, if_false]
      exact fnRow_array_under k hk rows
    | some t =>
      have hr : r = "[]" ++ String.mk t := String.ext (arrayTail_sound ht)
      subst r
      simp only [fnRow?, List.findSome?_cons, fn_array_prefix]
      change _ = _
      rw [show (List.findSome? _ rows) = fnRow? rows ("[]" ++ k) from rfl]
      rw [← fnRow_array_under k hk rows]
      rfl

private theorem ArrayRowKey.kind {k : String} (h : k = "" ∨ ArrayRowKey k)
    (s : String) : ArrayRowKey (k ++ "#" ++ s) := by
  rcases h with rfl | h
  · exact ⟨'#', s.data, rfl, Or.inr (Or.inr rfl)⟩
  · exact (h.append "#").append s

/-- Root width is handled separately; all selected kind/function observations rebase. -/
theorem rowObservation_array_under (k : String) (hk : k = "" ∨ ArrayRowKey k)
    (rows : List (String × Nat))
    (root : k = "" → (Semantics.lookupBy ("[]" ++ k) rows).getD 256 = 256) :
    rowObservation (shapeUnder rows "[]") k = rowObservation rows ("[]" ++ k) := by
  have width : (Semantics.lookupBy k (shapeUnder rows "[]")).getD 256 =
      (Semantics.lookupBy ("[]" ++ k) rows).getD 256 := by
    rcases hk with rfl | h
    · rw [lookup_array_under_root, root rfl]; rfl
    · rw [lookup_array_under k h]
  have marker (s : String) : Semantics.lookupBy (k ++ "#" ++ s) (shapeUnder rows "[]") =
      Semantics.lookupBy (("[]" ++ k) ++ "#" ++ s) rows := by
    simpa only [String.append_assoc] using lookup_array_under _ (ArrayRowKey.kind hk s) rows
  unfold rowObservation
  simp only [width, fnRow_array_under k hk rows, List.map_cons, List.map_nil]
  rw [show k ++ "#address" = k ++ "#" ++ "address" from by simp [String.append_assoc],
    show k ++ "#bytes" = k ++ "#" ++ "bytes" from by simp [String.append_assoc],
    show k ++ "#enum" = k ++ "#" ++ "enum" from by simp [String.append_assoc],
    show k ++ "#string" = k ++ "#" ++ "string" from by simp [String.append_assoc],
    show k ++ "#hash" = k ++ "#" ++ "hash" from by simp [String.append_assoc]]
  simp only [String.append_assoc] at marker
  simp only [marker, String.append_assoc]
  rfl

private theorem fnRow_array_rebase (k : String) : ∀ rows : List (String × Nat),
    fnRow? (rows.map fun (s,n) => ("[]" ++ s,n)) ("[]" ++ k) = fnRow? rows k
  | [] => rfl
  | (r,n)::rs => by
    simp only [List.map_cons, fnRow?, List.findSome?_cons, fn_array_prefix]
    have ih := fnRow_array_rebase k rs
    unfold fnRow? at ih
    rw [ih]

private theorem rowObservation_array_rebase (k : String) (rows : List (String × Nat)) :
    rowObservation (rows.map fun (s,n) => ("[]" ++ s,n)) ("[]" ++ k) =
      rowObservation rows k := by
  have look (q : String) : Semantics.lookupBy ("[]" ++ q)
      (rows.map fun (s,n) => ("[]" ++ s,n)) = Semantics.lookupBy q rows :=
    Solidity.Correctness.Lowering.Total.RawTypeAgreement.lookupBy_rebase "[]" q rows
  unfold rowObservation
  simp only [fnRow_array_rebase, List.map_cons, List.map_nil, String.append_assoc, look]

/-- Public prefix transport preserves every selected canonical observation. -/
theorem rowObservation_array_rebase_eq (k : String) (rows : List (String × Nat)) :
    rowObservation (rows.map fun (s,n) => ("[]" ++ s,n)) ("[]" ++ k) =
      rowObservation rows k := rowObservation_array_rebase k rows

private theorem metadata_array_key (model : Ty) (key : String)
    (member : key ∈ metadataPositions model) : key = "" ∨ ArrayRowKey key := by
  have pref (a : String) : ArrayRowKey ("[]" ++ a) := ⟨'[', ']' :: a.data, rfl, Or.inl rfl⟩
  cases model with
  | prim p => exact Or.inl (by simpa [metadataPositions] using member)
  | ref r =>
    cases r with
    | struct s => exact Or.inl (by simpa [metadataPositions] using member)
    | array e | fixed e n =>
      simp only [metadataPositions, List.mem_cons, List.mem_map] at member
      rcases member with h | ⟨a, _, h⟩
      · exact Or.inl h
      · subst key; exact Or.inr (pref a)
    | mapping p e =>
      simp only [metadataPositions, List.mem_cons, List.mem_map] at member
      rcases member with h | h | ⟨a, _, h⟩
      · exact Or.inl h
      · subst key; exact Or.inr ⟨'{', ['}'], rfl, Or.inr (Or.inl rfl)⟩
      · subst key; exact Or.inr (pref a)

/-- Array-child observations follow from the input relation and canonical root omission. -/
theorem RetainedRows.array_under (model : Ty) (canonical rows : List (String × Nat))
    (root : Semantics.lookupBy "" canonical = none)
    (h : RetainedRows (.array model) (canonical.map fun (k,n) => ("[]" ++ k,n)) rows) :
    RetainedRows model canonical (shapeUnder rows "[]") := by
  intro key member
  have input := h ("[]" ++ key) (by simp only [metadataPositions, List.mem_cons, List.mem_map]; exact Or.inr ⟨key, member, rfl⟩)
  rw [rowObservation_array_rebase] at input
  rw [rowObservation_array_under key (metadata_array_key model key member)]
  · exact input
  · intro eq
    subst key
    have width := congrArg Prod.fst input
    simpa only [rowObservation, root, Option.getD_none] using width.symm

private theorem brace_bracket (k q : String) : ("{}" ++ k).startsWith ("[]" ++ q) = false := by
  cases k with
  | mk l => cases q with
    | mk m =>
      change (String.mk ('{' :: '}' :: l)).startsWith (String.mk ('[' :: ']' :: m)) = false
      simp only [Str.startsWith_mk]
      simp
private theorem brace_ne_bracket (k q : String) : ("[]" ++ q) ≠ ("{}" ++ k) := by
  intro h
  have := congrArg (fun s => s.data.head?) h
  simp at this
private theorem lookup_braces (q : String) : ∀ kw : List (String × Nat),
    Semantics.lookupBy ("[]" ++ q) (kw.map fun (k, n) => ("{}" ++ k, n)) = none
  | [] => rfl
  | (k, n) :: kw => by
    simp only [List.map_cons, Semantics.lookupBy, if_neg (brace_ne_bracket k q)]
    exact lookup_braces q kw
private theorem fn_braces (q : String) (rest : List (String × Nat)) : ∀ kw : List (String × Nat),
    fnRow? ((kw.map fun (k, n) => ("{}" ++ k, n)) ++ rest) ("[]" ++ q) = fnRow? rest ("[]" ++ q)
  | [] => rfl
  | (k, n) :: kw => by
    simp only [List.map_cons, List.cons_append]
    rw [FunctionTypeRoundTrip.fnRow?_skip _ _ _ (by
      simpa only [String.append_assoc] using brace_bracket k (q ++ "#function("))]
    exact fn_braces q rest kw
private theorem rowObservation_braces (q : String) (kw rest : List (String × Nat)) :
    rowObservation ((kw.map fun (k, n) => ("{}" ++ k, n)) ++ rest) ("[]" ++ q) =
      rowObservation rest ("[]" ++ q) := by
  unfold rowObservation
  simp only [String.append_assoc, RawTypeAgreement.lookupBy_append, lookup_braces,
    Option.none_or, fn_braces, List.map_cons, List.map_nil]
/-- Mapping-value observations: the key rows (under `{}`) never meet a value key (under `[]`),
so a mapping's value rows rebase like an array element's. -/
theorem RetainedRows.mapping_under (kp : PrimTy) (model : Ty) (kw canonical rows : List (String × Nat))
    (root : Semantics.lookupBy "" canonical = none)
    (h : RetainedRows (.ref (.mapping kp model))
      ((kw.map fun (k,n) => ("{}" ++ k,n)) ++ canonical.map fun (k,n) => ("[]" ++ k,n)) rows) :
    RetainedRows model canonical (shapeUnder rows "[]") := by
  intro key member
  have input := h ("[]" ++ key) (by
    simp only [metadataPositions, List.mem_cons, List.mem_map]
    exact Or.inr (Or.inr ⟨key, member, rfl⟩))
  rw [rowObservation_braces, rowObservation_array_rebase_eq] at input
  rw [rowObservation_array_under key (metadata_array_key model key member)]
  · exact input
  · intro eq
    subst key
    have width := congrArg Prod.fst input
    simpa only [rowObservation, root, Option.getD_none] using width.symm
/-- The value-root observation of a mapping's rows ignores its key rows (under `{}`). -/
theorem rowObservation_mapping_value (kw rest : List (String × Nat)) :
    rowObservation ((kw.map fun (k, n) => ("{}" ++ k, n)) ++ rest) "[]" =
      rowObservation rest "[]" := by
  simpa only [String.append_empty] using rowObservation_braces "" kw rest
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
