import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Layer
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat

/-! Which callee names are conversions (`castName`), hashes (`hashName`) or counted calls (`codecRank`).
`decide` does not evaluate `String.startsWith` and `bytesTy?`, so the facts go through character lists.
Nothing here proves `Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics

section
open Correctness.Lowering.Total
open FunctionTypeParserLaws.Str (drop_mk)
open FunctionTypeRoundTrip (toNat?_mk)

private theorem startsWith_lit (l : List Char) (p : String) :
    (String.mk l).startsWith p = decide (l.take p.length = p.data) :=
  FunctionTypeParserLaws.Str.startsWith_mk l p.data

private theorem bytesTy_eq (l : List Char) : bytesTy? ⟨l⟩ =
    if l.take 5 = "bytes".data then match FunctionTypeRoundTrip.natL (l.drop 5) with
      | some n => if 1 ≤ n && n ≤ 32 && toString n == String.mk (l.drop 5) then some n else none
      | none => none
    else none := by
  unfold bytesTy?
  simp only [startsWith_lit, drop_mk, toNat?_mk, show "bytes".length = 5 from rfl, decide_eq_true_eq]
  rfl

theorem bytes24 : hashName "bytes24" = true := by
  have type : (bytesTy? "bytes24").isSome = true := by rw [bytesTy_eq]; decide
  have own : codecRank "bytes24" = 0 := rfl
  rw [hashName, type, own, Bool.or_true]; rfl

private theorem cast_none {s : String} (u : s.startsWith "uint" = false)
    (i : s.startsWith "int" = false) : castTy? s = none := by
  have n : narrowTy? s = none := by
    unfold narrowTy?; rw [u, i]
    simp only [Bool.false_eq_true, if_false]
    split <;> rfl
  unfold castTy?
  rw [n]
  dsimp only
  split <;> first | rfl | (rw [startsWith_lit] at u i; revert u i; decide)

/-- The names of codec calls. -/
def codecNames : List String :=
  ["#sliceDecode", "erc7201", "ecrecover", "abi.decode", "#abiDecode", "abi.encode", "abi.encodePacked",
    "string.concat", "bytes.concat", "abi.encodeWithSelector", "abi.encodeWithSignature", "abi.encodeCall"]

private theorem codec_name (f : String) : codecRank f = 0 ∨ f ∈ codecNames := by
  unfold codecRank; split <;> first | exact .inl rfl | exact .inr (by decide)

/-- No codec call is spelled like an integer or a `bytesN` type. -/
theorem codec_untyped {f : String} (h : codecRank f ≠ 0) :
    bytesTy? f = none ∧ castTy? f = none ∧ f ≠ "bool" ∧ f ≠ "address" := by
  have h := (codec_name f).resolve_left h
  simp only [codecNames, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by rw [bytesTy_eq]; decide, cast_none (by rw [startsWith_lit]; decide)
      (by rw [startsWith_lit]; decide), by decide, by decide⟩

theorem encoder_rank {f : String} (h : encoder f = true) : codecRank f = 1 := by
  simp only [encoder, encodeBuiltin, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- A name that starts as no codec call does. -/
theorem codec_free {f : String} (p : List Char) (h : f.data.take p.length = p)
    (free : codecNames.all (fun g => g.data.take p.length != p) = true) : codecRank f = 0 :=
  (codec_name f).resolve_right fun mem => by
    have := List.all_eq_true.mp free f mem
    simp [h] at this

private theorem startsWith_append (p s : String) : (p ++ s).startsWith p = true := by
  have : p ++ s = ⟨p.data ++ s.data⟩ := rfl
  rw [this, startsWith_lit]
  exact decide_eq_true (List.take_left' rfl)

theorem prefix_hash (n : Nat) : hashName ("#bytesPrefix" ++ toString n) = true := by
  have free : codecRank ("#bytesPrefix" ++ toString n) = 0 :=
    codec_free "#bytesPrefix".data (List.take_left' rfl) (by decide)
  rw [hashName, free, startsWith_append]; simp

theorem prefix_hash_of {f : String} (h : f.startsWith "#bytesPrefix" = true) : hashName f = true := by
  have free : codecRank f = 0 := by
    refine codec_free "#bytesPrefix".data ?_ (by decide)
    have := startsWith_lit f.data "#bytesPrefix"
    rw [show String.mk f.data = f from rfl, h] at this
    exact of_decide_eq_true this.symm
  rw [hashName, free, h]; simp

theorem mark_cast (n : Nat) : castName (abiBytesMark n) = true := by
  have : abiBytesMark n = "#abiBytes" ++ toString n := rfl
  have free : codecRank ("#abiBytes" ++ toString n) = 0 :=
    codec_free "#abiBytes".data (List.take_left' rfl) (by decide)
  rw [this, castName, free, startsWith_append]; simp

private theorem width_bytes : (List.range 257).all (fun n =>
    (tyName .uint n).data.take 5 != "bytes".data && (tyName .int n).data.take 5 != "bytes".data) = true := by
  decide +kernel

/-- No `bytesN` conversion is a cast. -/
theorem bytes_plain {f : String} {n : Nat} (ty : bytesTy? f = some n) : castName f = false := by
  have start : f.data.take 5 = "bytes".data := by
    have eq := bytesTy_eq f.data
    rw [show String.mk f.data = f from rfl, ty] at eq
    split at eq
    · assumption
    · cases eq
  have other {p : String} (h : p.data.head? ≠ some 'b') (l : 0 < p.length) : f.startsWith p = false := by
    have := startsWith_lit f.data p
    rw [show String.mk f.data = f from rfl] at this
    rw [this]
    refine decide_eq_false fun e => h ?_
    rw [← e]
    cases f with | mk cs => cases cs with
      | nil => cases start
      | cons c cs =>
        have : c = 'b' := (List.cons.inj start).1
        obtain ⟨k, hk⟩ : ∃ k, p.length = k + 1 := ⟨p.length - 1, by omega⟩
        rw [hk, this]; rfl
  have cast : castTy? f = none := cast_none (other (by decide) (by decide)) (other (by decide) (by decide))
  have mark := other (p := "#abiBytes") (by decide) (by decide)
  have widths : ((List.range 257).any fun n => f == tyName .uint n || f == tyName .int n) = false := by
    rw [List.any_eq_false]
    intro k hk e
    have w := List.all_eq_true.mp width_bytes k hk
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at e w
    rcases e with rfl | rfl
    · exact w.1 start
    · exact w.2 start
  have a : (f == "address") = false := beq_eq_false_iff_ne.mpr fun e => by rw [e] at start; revert start; decide
  have b : (f == "bool") = false := beq_eq_false_iff_ne.mpr fun e => by rw [e] at start; revert start; decide
  have c : (f == "bytes") = false := beq_eq_false_iff_ne.mpr fun e => by
    have : bytesTy? "bytes" = none := by rw [bytesTy_eq]; decide
    rw [e, this] at ty; cases ty
  rw [castName, a, b, c, mark, cast, widths]; simp

/-- Names of the model's own calls and of the hashes, none of them a cast. -/
def builtinNames : List String :=
  [bytesIndexName, bytesLitName, callValueName, "#array", "keccak256", "sha256", "ripemd160"]

theorem builtin_plain {f : String} (h : f ∈ builtinNames) : castName f = false := by
  have parts : builtinNames.all (fun f => f.data.take 4 != "uint".data && f.data.take 3 != "int".data &&
      f.data.take 9 != "#abiBytes".data && f != "address" && f != "bool" && f != "bytes") = true := by decide
  have widths : builtinNames.all (fun f => !(List.range 257).any fun n =>
      f == tyName .uint n || f == tyName .int n) = true := by decide +kernel
  have parts := List.all_eq_true.mp parts f h
  have widths := List.all_eq_true.mp widths f h
  have start {p : String} (ne : f.data.take p.length ≠ p.data) : f.startsWith p = false := by
    have := startsWith_lit f.data p
    rw [show String.mk f.data = f from rfl] at this
    rw [this]; exact decide_eq_false ne
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at parts widths
  obtain ⟨⟨⟨⟨⟨u, i⟩, m⟩, a⟩, b⟩, c⟩ := parts
  rw [castName, cast_none (start u) (start i), start (p := "#abiBytes") m, widths, beq_eq_false_iff_ne.mpr a,
    beq_eq_false_iff_ne.mpr b, beq_eq_false_iff_ne.mpr c]
  simp

/-- Of those only the hashes may be declared as statements of their own. -/
theorem builtin_open {f : String} (h : f ∈ [bytesIndexName, bytesLitName, callValueName, "#array"]) :
    hashName f = false := by
  have parts : [bytesIndexName, bytesLitName, callValueName, "#array"].all (fun f =>
      f.data.take 12 != "#bytesPrefix".data && f.data.take 5 != "bytes".data && f != "keccak256") = true := by
    decide
  have parts := List.all_eq_true.mp parts f h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at parts
  have cut : f.startsWith "#bytesPrefix" = false :=
    (startsWith_lit f.data "#bytesPrefix").trans (decide_eq_false parts.1.1)
  have type : bytesTy? f = none := (bytesTy_eq f.data).trans (if_neg parts.1.2)
  rw [hashName, cut, type, beq_eq_false_iff_ne.mpr parts.2]; simp

theorem keccak_hash : castName "keccak256" = false ∧ hashName "keccak256" = true :=
  ⟨builtin_plain (by decide), by rw [hashName, show codecRank "keccak256" = 0 from rfl]; simp⟩

theorem index_plain : castName bytesIndexName = false ∧ hashName bytesIndexName = false :=
  ⟨builtin_plain (by decide), builtin_open (by decide)⟩
end
end Solidity.ElabKnotLaws.RankPotential
