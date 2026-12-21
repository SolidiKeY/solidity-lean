import Solidity.Correctness.Lowering.Total.Decode.FullDomain

/-!
# Positional named-type enumeration

Structural enumeration only: paths use the published V2 edges and retain each
position even when several leaves have identical text.
-/

namespace Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2

/-- Prefix an edge to every occurrence without identifying equal leaf texts. -/
def prefixTypePaths (edge : TypeEdge) (xs : List (List TypeEdge × String)) :
    List (List TypeEdge × String) :=
  xs.map fun x => (edge :: x.1, x.2)

/-- All named leaves, in key-before-value order for mappings. -/
def namedTypePaths : RawTy → List (List TypeEdge × String)
  | .named text => [([], text)]
  | .array t => prefixTypePaths .array (namedTypePaths t)
  | .fixed t _ => prefixTypePaths .fixed (namedTypePaths t)
  | .mapping k v => prefixTypePaths .mappingKey (namedTypePaths k) ++
      prefixTypePaths .mappingValue (namedTypePaths v)

private theorem mem_prefixTypePaths (edge : TypeEdge)
    (xs : List (List TypeEdge × String)) (path : List TypeEdge) (text : String) :
    (path, text) ∈ prefixTypePaths edge xs ↔
      ∃ tail, path = edge :: tail ∧ (tail, text) ∈ xs := by
  simp only [prefixTypePaths, List.mem_map]
  constructor
  · rintro ⟨⟨tail, name⟩, h, heq⟩
    cases heq
    exact ⟨tail, rfl, h⟩
  · rintro ⟨tail, rfl, h⟩
    exact ⟨(tail, text), h, rfl⟩

/-- Enumeration membership is exactly lookup of the corresponding named type,
for every raw type, path and text, including invalid paths. -/
theorem mem_namedTypePaths_iff (t : RawTy) (path : List TypeEdge) (text : String) :
    (path, text) ∈ namedTypePaths t ↔ typeAt t path = some (.named text) := by
  induction t generalizing path with
  | named name =>
    cases path with
    | nil => simp [namedTypePaths, typeAt, eq_comm]
    | cons edge tail => cases edge <;> simp [namedTypePaths, typeAt, typeChild]
  | array t ih =>
    cases path with
    | nil => simp [namedTypePaths, mem_prefixTypePaths, typeAt]
    | cons edge tail =>
      cases edge <;> simp [namedTypePaths, mem_prefixTypePaths, typeAt, typeChild, ih]
  | fixed t n ih =>
    cases path with
    | nil => simp [namedTypePaths, mem_prefixTypePaths, typeAt]
    | cons edge tail =>
      cases edge <;> simp [namedTypePaths, mem_prefixTypePaths, typeAt, typeChild, ih]
  | mapping k v ihk ihv =>
    cases path with
    | nil => simp [namedTypePaths, mem_prefixTypePaths, typeAt]
    | cons edge tail =>
      cases edge <;>
        simp [namedTypePaths, mem_prefixTypePaths, typeAt, typeChild, ihk, ihv]

/-- Every enumerated occurrence selects its named leaf. -/
theorem namedTypePaths_sound (t : RawTy) (path : List TypeEdge) (text : String)
    (h : (path, text) ∈ namedTypePaths t) : typeAt t path = some (.named text) :=
  (mem_namedTypePaths_iff t path text).mp h

/-- Every named leaf selected by lookup is enumerated at that exact position. -/
theorem namedTypePaths_complete (t : RawTy) (path : List TypeEdge) (text : String)
    (h : typeAt t path = some (.named text)) : (path, text) ∈ namedTypePaths t :=
  (mem_namedTypePaths_iff t path text).mpr h

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2
