import Solidity.Interfaces.FrontendValidation

/-!
# The `IrAtoms` conjunct of frontend validation

Each atom of solc's IR text reader (`SolcValidation/IrSyntax.lean`,
`SolcValidation/IrParse.lean`) returns only what its specification in
`Interfaces.FrontendValidation.IrAtoms` says: byte and digit conversions,
string words, name lookups, freshness and distinctness checks, escape and
string-body decoding (against `DecodedBytes`), and literal decoding.
-/
namespace Solidity.Frontend.ValidatorsExercised
open Solidity.SolcValidation.IrSyntax Solidity.Interfaces.FrontendValidation

private theorem toByte?_val {n : Nat} {b : Fin 256} (h : toByte? n = some b) : b.val = n := by
  unfold toByte? at h
  split at h <;> simp_all
  subst h; rfl

private theorem hexDigit?_spec {c : Char} {d : Nat} (h : hexDigit? c = some d) :
    d < 16 ∧ ((d < 10 ∧ c.toNat = 48 + d) ∨ (10 ≤ d ∧ (c.toNat = 87 + d ∨ c.toNat = 55 + d))) := by
  have key : ∀ a b : Char, a ≤ b ↔ a.toNat ≤ b.toNat := fun a b => by
    simp only [Char.le_def, Char.toNat, UInt32.le_iff_toNat_le]
  unfold hexDigit? at h
  simp only [key] at h
  have h0 : '0'.toNat = 48 := rfl
  have h9 : '9'.toNat = 57 := rfl
  have ha : 'a'.toNat = 97 := rfl
  have hf : 'f'.toNat = 102 := rfl
  have hA : 'A'.toNat = 65 := rfl
  have hF : 'F'.toNat = 70 := rfl
  rw [h0, h9, ha, hf, hA, hF] at h
  split at h
  · simp only [Option.some.injEq] at h; omega
  split at h
  · simp only [Option.some.injEq] at h; omega
  split at h
  · simp only [Option.some.injEq] at h; omega
  · simp at h

private theorem stringWord_spec {bs : List (Fin 256)} {w : Word} (h : stringWord bs = some w) :
    bs.length ≤ 32 ∧ w.val = bytesValue bs * 256 ^ (32 - bs.length) := by
  unfold stringWord at h
  split at h
  · simp only at h
    split at h
    · simp at h; subst h; exact ⟨by assumption, rfl⟩
    · simp at h
  · simp at h

private theorem findVar_index : ∀ (L : List String) (x : String) (m : Mem L x),
    findVar L x = some m → m.index = L.idxOf x
  | [], _, _, h => by simp [findVar] at h
  | y :: ys, x, m, h => by
    unfold findVar at h
    split at h
    · rename_i hy; subst hy; simp at h; subst h; simp [Mem.index]
    · rename_i hy
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨m', h', rfl⟩ := h
      have := findVar_index ys x m' h'
      have hb : (y == x) = false := by simpa using hy
      simp [Mem.index, this, List.idxOf_cons, hb]

private theorem findFn_spec : ∀ (F : List FnSig) (x : String) (s : (s : FnSig) × Mem F s),
    findFn F x = some s → s.1.name = x ∧ s.2.index = (F.map FnSig.name).idxOf x
  | [], _, _, h => by simp [findFn] at h
  | t :: ts, x, s, h => by
    unfold findFn at h
    split at h
    · rename_i ht; simp at h; subst h; simp [Mem.index, ht]
    · rename_i ht
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨s', h', rfl⟩ := h
      have := findFn_spec ts x s' h'
      have hb : (t.name == x) = false := by simpa using ht
      simp [Mem.index, this.1, this.2, List.idxOf_cons, hb]

private theorem eraseDups_length_le : ∀ (xs : List String), xs.eraseDups.length ≤ xs.length
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons]
    have := eraseDups_length_le (as.filter fun b => !b == a)
    have := List.length_filter_le (fun b => !b == a) as
    simp only [List.length_cons]; omega
termination_by xs => xs.length
decreasing_by simp only [List.length_cons]; have := List.length_filter_le (fun b => !b == a) as; omega

private theorem nodup_of_eraseDups_length : ∀ (xs : List String),
    xs.eraseDups.length = xs.length → xs.Nodup
  | [] => fun _ => List.nodup_nil
  | a :: as => fun h => by
    rw [List.eraseDups_cons] at h
    simp only [List.length_cons] at h
    have h1 := eraseDups_length_le (as.filter fun b => !b == a)
    have h2 := List.length_filter_le (fun b => !b == a) as
    have hf : (as.filter fun b => !b == a).length = as.length := by omega
    have heq := List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp hf)
    have hn := nodup_of_eraseDups_length (as.filter fun b => !b == a) (by omega)
    rw [heq] at hn
    refine List.nodup_cons.mpr ⟨fun ha => ?_, hn⟩
    have := List.length_filter_eq_length_iff.mp hf a ha
    simp at this
termination_by xs => xs.length
decreasing_by simp only [List.length_cons]; have := List.length_filter_le (fun b => !b == a) as; omega

private theorem freshNames_spec {L xs : List String} (h : Solidity.SolcValidation.IrSyntax.freshNames L xs = .ok ()) :
    xs.Nodup ∧ ∀ x ∈ xs, x ∉ L ∧ Solidity.SolcValidation.IrSyntax.reserved x = false := by
  unfold Solidity.SolcValidation.IrSyntax.freshNames at h
  split at h
  · simp at h
  · rename_i hany
    split at h
    · rename_i hlen
      refine ⟨nodup_of_eraseDups_length xs hlen, fun x hx => ?_⟩
      simp only [List.any_eq_true, not_exists, not_and, Bool.or_eq_true, not_or] at hany
      have := hany x hx
      exact ⟨by simpa [List.contains_iff_mem] using this.1, by simpa using this.2⟩
    · simp at h

private theorem namesNodup_spec : ∀ (ss : List FnSig), namesNodup ss = true → (ss.map FnSig.name).Nodup
  | [], _ => List.nodup_nil
  | s :: ss, h => by
    simp only [namesNodup, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, namesNodup_spec ss h.2⟩
    obtain ⟨t, ht, hn⟩ := List.mem_map.mp hm
    have := h.1 t ht
    simp_all

private theorem escapeByte_mem {c : Char} {b : Fin 256} (h : escapeByte c = some b) :
    (c.toNat, b.val) ∈ [(92,92),(34,34),(39,39),(110,10),(114,13),(116,9),(98,8),(102,12),(118,11)] := by
  unfold escapeByte at h
  repeat' (split at h; · subst_vars; simp at h; subst h; decide)
  simp at h

private theorem escapeByte_spec {c : Char} {b : Fin 256} (h : escapeByte c = some b) :
    DecodedBytes [Char.ofNat 92, c] [b.val] :=
  DecodedBytes.simple (escapeByte_mem h) .nil

private theorem mapM_toByte? : ∀ (ns : List Nat) (bs : List (Fin 256)),
    ns.mapM toByte? = some bs → bs.map Fin.val = ns
  | [], bs, h => by simp at h; subst h; rfl
  | n :: ns, bs, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, hb, tl, ht, rfl⟩ := h
    simp [toByte?_val hb, mapM_toByte? ns tl ht]

private theorem decodeString_spec (cs : List Char) :
    ∀ bs, decodeString cs = some bs → DecodedBytes cs (bs.map Fin.val) := by
  fun_induction decodeString cs <;> intro bs h <;>
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, reduceCtorEq,
      Option.bind_none] at h
  case case1 => subst h; exact .nil
  case case2 x y rest ih =>
    obtain ⟨hi, hhi, lo, hlo, b, hb, tl, ht, rfl⟩ := h
    have hv : b.val = 16 * hi + lo := by rw [toByte?_val hb]; omega
    simp only [List.map_cons, hv]
    exact .hex hhi hlo (ih _ ht)
  case case3 a b c d rest ih =>
    obtain ⟨w, hw, x, hx, y, hy, z, hz, bytes, hbytes, tl, ht, rfl⟩ := h
    have hv := mapM_toByte? _ _ hbytes
    simp only [List.map_append, hv]
    exact .unicode hw hx hy hz (ih _ ht)
  case case4 c rest _ _ ih =>
    obtain ⟨b, hb, tl, ht, rfl⟩ := h
    exact .simple (escapeByte_mem hb) (ih _ ht)
  case case7 c rest _ _ hesc hend hq jp hc ih =>
    obtain ⟨b, hb, h⟩ := h
    simp only [jp, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨tl, ht, rfl⟩ := h
    have hv := toByte?_val hb
    simp only [List.map_cons, hv]
    refine .ascii hc.1 hc.2 (fun h34 => hq (Char.ext (UInt32.toNat_inj.mp h34))) (fun h92 => ?_) (ih _ ht)
    have hc' : c = '\\' := Char.ext (UInt32.toNat_inj.mp h92)
    cases rest with
    | nil => exact hend hc' rfl
    | cons d r => exact hesc d r hc' rfl

private theorem litTok_decode_spec (tok : LitTok) (w : Word) : tok.decode = some w →
    match tok with
    | .num n => w.val = n
    | .bool b => w.val = if b then 1 else 0
    | .hex bs => bs.length ≤ 32 ∧ w.val = bytesValue bs * 256 ^ (32 - bs.length)
    | .str raw => ∃ bs, decodeString raw.toList = some bs ∧ stringWord bs = some w := by
  intro h
  cases tok with
  | num n =>
    simp only [LitTok.decode] at h
    split at h
    · simp at h; subst h; rfl
    · simp at h
  | bool b =>
    simp only [LitTok.decode, Option.some.injEq] at h
    subst h; cases b <;> rfl
  | hex bs => exact stringWord_spec h
  | str raw =>
    simp only [LitTok.decode, bind, Option.bind_eq_some_iff] at h
    exact h

/-- Every IR atom meets its `IrAtoms` specification. -/
theorem irAtoms : IrAtoms :=
  ⟨fun _ _ h => toByte?_val h, fun _ _ h => hexDigit?_spec h, fun _ _ h => stringWord_spec h,
    findVar_index, findFn_spec, fun _ _ h => freshNames_spec h, namesNodup_spec,
    fun _ _ h => escapeByte_spec h, decodeString_spec, litTok_decode_spec⟩

end Solidity.Frontend.ValidatorsExercised
