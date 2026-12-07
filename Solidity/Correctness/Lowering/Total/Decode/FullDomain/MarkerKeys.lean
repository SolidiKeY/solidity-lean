import Solidity.Correctness.Lowering.Total.Decode.FullDomain

/-! Finite structural coverage of the existing marker lookup. Candidates are
character prefixes, not a marker parser. Successful pairs retain the original
lookup's prefix test, drop operation, and first-match behavior. This advances
`Solidity.Goals.lowerLoopsCorrect` structurally; it does not close that goal. -/
namespace Solidity.Correctness.Lowering.Total.Decode.FullDomain.MarkerKeys

/-- All character prefixes of all rows, including the empty prefix. -/
def candidates (rows : List (String × Nat)) : List String :=
  rows.flatMap fun row =>
    (List.range (row.1.data.length + 1)).map fun n => String.mk (row.1.data.take n)

/-- Evaluate the existing lookup on the finite candidate domain. -/
def pairs (rows : List (String × Nat)) : List (String × String) :=
  (candidates rows).filterMap fun key => (fnRow? rows key).map (key, ·)

/-- A successful prefix test puts the key among the row's character prefixes. -/
theorem key_prefix {row key : String}
    (h : row.startsWith (key ++ "#function(") = true) :
    key.data.length ≤ row.data.length ∧ row.data.take key.data.length = key.data := by
  have hp : row.data.take (key ++ "#function(").data.length =
      (key ++ "#function(").data := by
    have hs := FunctionTypeParserLaws.Str.startsWith_mk row.data
      (key ++ "#function(").data
    change row.startsWith (key ++ "#function(") = _ at hs
    rw [hs] at h
    exact of_decide_eq_true h
  have he := List.take_append_drop (key ++ "#function(").data.length row.data
  rw [hp, String.data_append] at he
  constructor
  · have hl := congrArg List.length he
    simp only [List.length_append] at hl
    omega
  · rw [← he, List.append_assoc]
    simp

/-- Every successful key is a candidate, without a supplied coverage premise. -/
theorem successful_mem_candidates {rows : List (String × Nat)} {key text : String}
    (h : fnRow? rows key = some text) : key ∈ candidates rows := by
  obtain ⟨⟨row, width⟩, hr, hm⟩ := List.exists_of_findSome?_eq_some h
  change (if row.startsWith (key ++ "#function(") then
    some (row.drop (key.length + 1)) else none) = some text at hm
  split at hm
  next hp =>
    obtain ⟨hlen, htake⟩ := key_prefix hp
    apply List.mem_flatMap.mpr
    refine ⟨(row, width), hr, List.mem_map.mpr ?_⟩
    refine ⟨key.data.length, List.mem_range.mpr (by
      change key.data.length < row.data.length + 1
      omega), ?_⟩
    simp [htake]
  next => simp at hm

/-- Exact graph of the existing lookup, including its first matching row. -/
theorem mem_pairs (rows : List (String × Nat)) (key text : String) :
    (key, text) ∈ pairs rows ↔ fnRow? rows key = some text := by
  simp only [pairs, List.mem_filterMap]
  constructor
  · rintro ⟨candidate, _, h⟩
    cases hc : fnRow? rows candidate with
    | none => simp [hc] at h
    | some value =>
      simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact hc
  · intro h
    exact ⟨key, successful_mem_candidates h, by simp [h]⟩

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.MarkerKeys

namespace Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2

/-- Keys of successful singleton-row lookups in both original local tables.
An absent callee or empty table contributes nothing. Duplicates are retained. -/
def markerKeys (r : Request) : List String :=
  [LocalOwner.caller, .callee].flatMap fun owner =>
    (localTable r owner).toList.flatMap fun locals =>
      locals.flatMap fun entry => entry.2.shape.flatMap fun row =>
        (MarkerKeys.pairs [row]).map Prod.fst

/-- Structural key coverage only: no decoding, annotations or Source association. -/
theorem localMarker_key_mem (r : Request) (site : LocalSite) (text : String)
    (h : localMarker r site = some text) : site.key ∈ markerKeys r := by
  unfold localMarker at h
  cases ht : localTable r site.owner with
  | none => simp [ht] at h
  | some locals =>
    cases he : locals[site.slot]? with
    | none => simp [ht, he] at h
    | some entry =>
      cases hr : entry.2.shape[site.row]? with
      | none => simp [ht, he, hr] at h
      | some row =>
        simp only [Option.bind_eq_bind, ht, he, hr, Option.bind_some] at h
        apply List.mem_flatMap.mpr
        refine ⟨site.owner, ?_, List.mem_flatMap.mpr ?_⟩
        · cases site.owner <;> simp
        refine ⟨locals, by simp [ht], List.mem_flatMap.mpr ?_⟩
        refine ⟨entry, List.mem_of_getElem? he, List.mem_flatMap.mpr ?_⟩
        refine ⟨row, List.mem_of_getElem? hr, List.mem_map.mpr ?_⟩
        exact ⟨(site.key, text), (MarkerKeys.mem_pairs _ _ _).mpr h, rfl⟩

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2
