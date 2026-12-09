import Solidity.Interfaces.FrontendValidation
import Solidity.Frontend.SolcJson.ConstValTotal
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings

/-! The `parseRational` clause of `RationalChecks` and the `SourceLiterals`
conjunct of `frontendValidatorsExercised`, over the unchanged readers. The
first half relates core's byte-position string loops to character lists. -/
namespace Solidity.Frontend.ValidatorsExercised
open Lean Solidity.Frontend Solidity.Interfaces.FrontendValidation
open Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Str
open Solidity.Frontend.SolcJson.ConstValTotal (parseRational_canonical make_canonical)

open Lean Elab Tactic Meta in
/-- One unfolding of `String.replace`'s private search loop (looked up by its
module, as `unfold_substrEq_loop` does; the kernel checks the `unfold`). -/
elab "unfold_replace_loop" : tactic => liftMetaTactic1 fun g => do
  return some (← Meta.unfoldTarget g (mkPrivateNameCore `Init.Data.String.Basic `String.replace.loop))

open Lean Elab Term in
/-- The same private loop, as a term (to state its law). -/
elab "replaceLoop%" : term =>
  return mkConst (mkPrivateNameCore `Init.Data.String.Basic `String.replace.loop)

private theorem next_at (l r : List Char) (c : Char) :
    (String.mk (l ++ c :: r)).next ⟨ulen l⟩ = ⟨ulen (l ++ [c])⟩ := by
  simp [String.next, get_at, ulen_append, String.Pos.addChar_eq]

private theorem foldlAux_eq {α : Type} (f : α → Char → α) (l r : List Char) (a : α) :
    String.foldlAux f ⟨l ++ r⟩ ⟨ulen (l ++ r)⟩ ⟨ulen l⟩ a = r.foldl f a := by
  induction r generalizing l a with
  | nil => unfold String.foldlAux; simp
  | cons c r ih =>
    have := c.utf8Size_pos
    have h := ih (l ++ [c]) (f a c)
    rw [List.append_assoc] at h
    unfold String.foldlAux
    rw [dif_pos (by simp [ulen_append]; omega)]; simp only [get_at, next_at]; exact h

theorem foldl_eq {α : Type} (f : α → Char → α) (a : α) (s : String) :
    s.foldl f a = s.toList.foldl f a := by
  obtain ⟨d⟩ := s
  exact (show String.foldlAux f ⟨d⟩ ⟨(String.mk d).utf8ByteSize⟩ ⟨ulen []⟩ a = _ from
    utf8ByteSize_mk d ▸ foldlAux_eq f [] d a)

private theorem anyAux_eq (p : Char → Bool) (l r : List Char) :
    String.anyAux ⟨l ++ r⟩ ⟨ulen (l ++ r)⟩ p ⟨ulen l⟩ = r.any p := by
  induction r generalizing l with
  | nil => unfold String.anyAux; simp
  | cons c r ih =>
    have := c.utf8Size_pos
    have h := ih (l ++ [c])
    rw [List.append_assoc] at h
    unfold String.anyAux
    rw [dif_pos (by simp [ulen_append]; omega)]; simp only [get_at, next_at]
    rw [show l ++ c :: r = l ++ ([c] ++ r) from rfl, h]; cases hp : p c <;> simp [hp]

theorem all_eq (p : Char → Bool) (s : String) : s.all p = s.toList.all p := by
  obtain ⟨d⟩ := s
  have : String.anyAux ⟨d⟩ ⟨(String.mk d).utf8ByteSize⟩ (fun c => !p c) 0 = _ :=
    utf8ByteSize_mk d ▸ anyAux_eq (fun c => !p c) [] d
  simp [String.all, String.any, String.endPos, this, String.toList, List.all_eq_not_any_not]

private theorem substrEq_ne (l r : List Char) (c p : Char) (hc : c ≠ p) :
    String.substrEq ⟨l ++ c :: r⟩ ⟨ulen l⟩ ⟨[p]⟩ 0 (String.mk [p]).endPos.byteIdx = false := by
  have hp : (String.mk [p]).get 0 = p := get_at [] p []
  unfold String.substrEq
  unfold_substrEq_loop
  simp [get_at, hp, hc, String.endPos, utf8ByteSize_mk, p.utf8Size_pos]

private theorem replaceLoop_eq (p : Char) (rep : String) (hp) (r l : List Char)
    (acc : String) (stop : String.Pos) (h : p ∉ r) :
    replaceLoop% ⟨l ++ r⟩ ⟨[p]⟩ rep hp acc stop ⟨ulen l⟩ =
      acc ++ (String.mk (l ++ r)).extract stop ⟨ulen (l ++ r)⟩ := by
  induction r generalizing l with
  | nil => unfold_replace_loop; simp [String.endPos, utf8ByteSize_mk, p.utf8Size_pos]
  | cons c r ih =>
    have hne := substrEq_ne l r c p (fun e => h (e ▸ List.mem_cons_self))
    have hi := ih (l ++ [c]) (fun m => h (List.mem_cons_of_mem _ m))
    rw [List.append_assoc] at hi
    unfold_replace_loop
    simp only [hne, next_at, Bool.false_eq_true, ↓reduceIte]
    split
    · simp [String.endPos, utf8ByteSize_mk]
    · exact hi

theorem replace_none (s : String) (p : Char) (rep : String) (h : p ∉ s.toList) :
    s.replace ⟨[p]⟩ rep = s := by
  obtain ⟨d⟩ := s
  have := p.utf8Size_pos
  have ex := extract_mk [] d []
  unfold String.replace
  rw [dif_neg (by simp [String.endPos, utf8ByteSize_mk]; omega)]
  exact (replaceLoop_eq p rep _ d [] "" 0 h).trans (by simpa using ex)

private theorem splitOnAux_eq (p : Char) (r l : List Char) (h : p ∉ r) :
    String.splitOnAux ⟨l ++ r⟩ ⟨[p]⟩ 0 ⟨ulen l⟩ 0 [] = [String.mk (l ++ r)] := by
  induction r generalizing l with
  | nil =>
    have ex := extract_mk [] l []
    simp at ex
    unfold String.splitOnAux; simp [String.atEnd, utf8ByteSize_mk, ex]
  | cons c r ih =>
    have hp : (String.mk [p]).get 0 = p := get_at [] p []
    have hc : c ≠ p := fun e => h (e ▸ List.mem_cons_self)
    have hi := ih (l ++ [c]) (fun m => h (List.mem_cons_of_mem _ m))
    rw [List.append_assoc] at hi
    have := c.utf8Size_pos
    unfold String.splitOnAux
    rw [if_neg (by simp [String.atEnd, utf8ByteSize_mk, ulen_append]; omega),
      if_neg (by simp [get_at, hp, hc]), show (⟨ulen l⟩ : String.Pos) - 0 = ⟨ulen l⟩ from rfl, next_at]
    exact hi

theorem splitOn_none (s : String) (p : Char) (h : p ∉ s.toList) : s.splitOn ⟨[p]⟩ = [s] := by
  obtain ⟨d⟩ := s
  simpa [String.splitOn] using fun _ => splitOnAux_eq p d [] h

theorem toList_drop (s : String) (n : Nat) : (s.drop n).toList = s.toList.drop n := by
  obtain ⟨d⟩ := s; rw [drop_mk]; rfl

/-- The digit relation of the hex clauses. -/
private abbrev HexDigit (c : Char) (d : Nat) : Prop :=
  d < 16 ∧ ((d < 10 ∧ c.toNat = 48 + d) ∨ (10 ≤ d ∧ (c.toNat = 87 + d ∨ c.toNat = 55 + d)))

/-- The hex digit both readers compute. -/
private abbrev hexDigit? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private theorem hexDigit_spec {c : Char} {d : Nat} (h : hexDigit? c = some d) : HexDigit c d ∧ c ≠ '_' := by
  simp only [hexDigit?] at h
  repeat' split at h
  all_goals simp at h
  all_goals simp_all [Char.isDigit, Char.le_def, UInt32.le_iff_toNat_le, Char.toNat]
  all_goals exact ⟨by simp only [HexDigit, Char.toNat]; omega,
    fun e => by have : c.val.toNat = 95 := by rw [e]; rfl
                omega⟩

/-- `parseRational`'s hex step. -/
private abbrev hexStep : Option Q → Char → Option Q := fun acc c => do
  let a ← acc
  let d ← hexDigit? c
  pure (Q.ofInt (a.num * 16 + d))

private theorem hexFold {l : List Char} {k : Nat} {q : Q}
    (h : l.foldl hexStep (some (Q.ofInt k)) = some q) :
    ∃ ds : List Nat, ds.length = l.length ∧ (∀ c d, (c, d) ∈ List.zip l ds → HexDigit c d) ∧
      q = Q.ofInt (ds.foldl (fun n d => n * 16 + d) k : Nat) := by
  induction l generalizing k with
  | nil => cases h; exact ⟨[], rfl, by simp, rfl⟩
  | cons c l ih =>
    cases hd : hexDigit? c with
    | none =>
      have hn : ∀ l : List Char, l.foldl hexStep none = none := by
        intro l; induction l <;> simp_all [hexStep]
      simp [List.foldl, hexStep, hd, hn] at h
    | some d =>
      have h' : l.foldl hexStep (some (Q.ofInt (k * 16 + d : Nat))) = some q := by
        simpa [List.foldl, hexStep, hd, Q.ofInt] using h
      obtain ⟨ds, hl, hz, hq⟩ := ih h'
      refine ⟨d :: ds, by simp [hl], ?_, hq⟩
      intro c' d' hm
      rcases List.mem_cons.mp hm with e | hm
      · cases e; exact (hexDigit_spec hd).1
      · exact hz c' d' hm

private theorem parseRational_hex {s : String}
    (hx : ((s.replace "_" "").startsWith "0x" || (s.replace "_" "").startsWith "0X") = true) :
    parseRational s = ((s.replace "_" "").toList.drop 2).foldl hexStep (some (Q.ofInt 0)) := by
  unfold parseRational; dsimp only; rw [if_pos hx, foldl_eq, toList_drop]
  congr 1; funext acc c
  cases acc <;> simp only [hexStep, hexDigit?, bind, Option.bind] <;> (repeat' split) <;> simp_all

private theorem make_spec {n d : Int} {q : Q} (hd : 0 < d) (h : Q.make n d = some q) :
    q.num * d = n * q.den ∧ (0 ≤ n → 0 ≤ q.num) := by
  have hne : (d == 0) = false := by simp; omega
  simp only [Q.make, hne, if_neg (Int.not_lt.mpr (Int.le_of_lt hd)), Int.one_mul] at h
  cases h
  have hga := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left n.natAbs d.natAbs)
  have hgb := Nat.gcd_dvd_right n.natAbs d.natAbs
  have hg : 0 < n.natAbs.gcd d.natAbs := Nat.gcd_pos_of_pos_right _ (by omega)
  refine ⟨?_, fun hn => Int.ediv_nonneg hn (Int.natCast_nonneg _)⟩
  show n / _ * d = n * ((d.natAbs / _ : Nat) : Int)
  generalize n.natAbs.gcd d.natAbs = g at *
  obtain ⟨a, rfl⟩ := hga
  obtain ⟨b, hb⟩ := hgb
  have hd' : d = (g : Int) * b := by rw [← Int.natCast_mul, ← hb]; omega
  rw [hb, Nat.mul_div_cancel_left _ hg, Int.mul_ediv_cancel_left _ (by omega), hd']; ac_rfl

/-- `parseRational`'s decimal tail, after the mantissa is split at the point. -/
private def digitsQ (i f : String) (e : Int) : Option Q := do
  let digits := i ++ f
  if digits.isEmpty then none
  let n ← digits.toNat?
  if n == 0 then return Q.ofInt 0
  if e.natAbs > 4096 then none
  let q ← Q.make n (10 ^ f.length)
  if e < 0 then Q.div q (Q.ofInt (10 ^ e.natAbs)) else Q.mul q (Q.ofInt (10 ^ e.natAbs))

private theorem digits_spec {i f : String} {e : Int} {q : Q} (h : digitsQ i f e = some q) :
    0 ≤ q.num ∧ (i ++ f) ≠ "" ∧ ∃ n : Nat, (i ++ f).toNat? = some n ∧ (n = 0 ∨ e.natAbs ≤ 4096) ∧
      q.num * (10 : Int) ^ (f.length + if e < 0 then e.natAbs else 0) =
        (n : Int) * 10 ^ (if e < 0 then 0 else e.natAbs) * q.den := by
  simp only [digitsQ, bind, Option.bind, pure] at h
  split at h; next => cases h
  rename_i hne
  have hne' : i ++ f ≠ "" := fun e => hne (e ▸ rfl)
  split at h; next => cases h
  rename_i n hn
  dsimp only at h
  split at h
  · rename_i h0
    have h0 : n = 0 := by simpa using h0
    cases h; exact ⟨Int.le_refl _, hne', n, hn, .inl h0, by simp [Q.ofInt, h0]⟩
  split at h; next => cases h
  rename_i hle
  split at h; next => cases h
  rename_i q0 hq0
  dsimp only at h
  have hE : (0 : Int) < 10 ^ e.natAbs := Int.pow_pos (by decide)
  obtain ⟨h1, hN⟩ := make_spec (Int.pow_pos (by decide)) hq0
  have hN := hN (Int.natCast_nonneg _)
  have hD : (0 : Int) < q0.den := Int.natCast_pos.mpr (make_canonical hq0).2.1
  split at h <;> rename_i hneg
  · obtain ⟨h2, hq⟩ := make_spec (n := q0.num * ((1 : Nat) : Int))
      (d := (q0.den : Int) * 10 ^ e.natAbs) (Int.mul_pos hD hE) h
    refine ⟨hq (Int.mul_nonneg hN (Int.natCast_nonneg _)), hne', n, hn, .inr (by omega), ?_⟩
    simp only [if_pos hneg, Int.pow_add, Int.pow_zero]
    apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hD); grind
  · obtain ⟨h2, hq⟩ := make_spec (n := q0.num * 10 ^ e.natAbs) (d := ((q0.den * 1 : Nat) : Int))
      (by omega) h
    refine ⟨hq (Int.mul_nonneg hN (Int.le_of_lt hE)), hne', n, hn, .inr (by omega), ?_⟩
    simp only [if_neg hneg, Int.pow_add, Int.pow_zero, Nat.mul_one] at h2 ⊢
    apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hD); grind

private theorem mantissa_spec {m : String} {e : Int} {q : Q}
    (h : (do
      let (i, f) ← match m.splitOn "." with
        | [i] => some (i, "")
        | [i, f] => some (i, f)
        | _ => none
      digitsQ i f e) = some q) :
    0 ≤ q.num ∧ ∃ (i f : String) (n : Nat), (m.splitOn "." = [i] ∧ f = "" ∨ m.splitOn "." = [i, f]) ∧
      (i ++ f) ≠ "" ∧ (i ++ f).toNat? = some n ∧ (n = 0 ∨ e.natAbs ≤ 4096) ∧
      q.num * (10 : Int) ^ (f.length + if e < 0 then e.natAbs else 0) =
        (n : Int) * 10 ^ (if e < 0 then 0 else e.natAbs) * q.den := by
  simp only [bind, Option.bind] at h
  split at h
  · rename_i i hs
    obtain ⟨hq, hne, n, r⟩ := digits_spec h
    exact ⟨hq, i, "", n, .inl ⟨hs, rfl⟩, hne, r⟩
  · rename_i i f hs
    obtain ⟨hq, hne, n, r⟩ := digits_spec h
    exact ⟨hq, i, f, n, .inr hs, hne, r⟩
  · cases h

/-- Clause 9 of `RationalChecks`: the `parseRational` specification. -/
theorem parseRational_spec : ∀ s q, parseRational s = some q → Canonical q ∧ 0 ≤ q.num ∧
    let t := s.replace "_" "";
    if t.startsWith "0x" || t.startsWith "0X" then
      ∃ ds : List Nat, ds.length = (t.toList.drop 2).length ∧ (∀ (c : Char) (d : Nat), (c, d) ∈ List.zip (t.toList.drop 2) ds →
        d < 16 ∧ ((d < 10 ∧ c.toNat = 48 + d) ∨ (10 ≤ d ∧ (c.toNat = 87 + d ∨ c.toNat = 55 + d)))) ∧
        q.den = 1 ∧ q.num = (ds.foldl (fun n d => n * 16 + d) 0 : Nat) else
      ∃ m i f : String, ∃ e : Int, ∃ n : Nat,
        (((t.replace "E" "e").splitOn "e" = [m] ∧ e = 0) ∨ ∃ x, (t.replace "E" "e").splitOn "e" = [m, x] ∧
          (if x.startsWith "-" then (x.drop 1).toNat?.map (fun n => -(n : Int)) else x.toInt?) = some e) ∧
        (m.splitOn "." = [i] ∧ f = "" ∨ m.splitOn "." = [i, f]) ∧ (i ++ f) ≠ "" ∧ (i ++ f).toNat? = some n ∧ (n = 0 ∨ e.natAbs ≤ 4096) ∧
        q.num * (10 : Int) ^ (f.length + if e < 0 then e.natAbs else 0) = (n : Int) * 10 ^ (if e < 0 then 0 else e.natAbs) * q.den := by
  intro s q h
  refine ⟨parseRational_canonical h, ?_⟩
  dsimp only
  split
  · rename_i hx
    rw [parseRational_hex hx] at h
    obtain ⟨ds, hl, hz, hq⟩ := hexFold (k := 0) h
    subst hq
    exact ⟨Int.natCast_nonneg _, ds, hl, hz, rfl, rfl⟩
  · rename_i hx
    unfold parseRational at h
    dsimp only at h
    rw [if_neg hx] at h
    simp only [bind, Option.bind, pure] at h
    split at h
    · rename_i m hs
      obtain ⟨hq, i, f, n, r⟩ := mantissa_spec (m := m) (e := 0) (by simpa only [digitsQ, bind, Option.bind, pure] using h)
      exact ⟨hq, m, i, f, 0, n, .inl ⟨hs, rfl⟩, r⟩
    · rename_i m x hs
      split at h <;> rename_i hc <;> split at h <;> first | cases h | skip
      all_goals
        rename_i y hy
        obtain ⟨hq, i, f, n, r⟩ := mantissa_spec (m := m) (e := y)
          (by simpa only [digitsQ, bind, Option.bind, pure] using h)
        refine ⟨hq, m, i, f, y, n, .inr ⟨x, hs, ?_⟩, r⟩
      · rw [if_pos hc]; exact hy
      · rw [if_neg hc]; exact hy
    · cases h

private theorem guard_some {p : Prop} [Decidable p] {a : Unit} (h : (guard p : Option Unit) = some a) :
    p := by
  by_cases hp : p
  · exact hp
  · simp [guard, hp] at h

private theorem hexFoldM {g : Nat → Char → Except Gap Nat}
    (hg : ∀ n c n', g n c = .ok n' → ∃ d, hexDigit? c = some d ∧ n' = n * 16 + d)
    {l : List Char} {k v : Nat} (h : l.foldlM g k = .ok v) :
    l.foldl hexStep (some (Q.ofInt k)) = some (Q.ofInt v) ∧ '_' ∉ l := by
  induction l generalizing k with
  | nil => cases h; exact ⟨rfl, List.not_mem_nil⟩
  | cons c l ih =>
    rw [List.foldlM_cons] at h
    cases hc : g k c with
    | error e => rw [hc] at h; cases h
    | ok k' =>
      rw [hc] at h
      obtain ⟨d, hd, rfl⟩ := hg _ _ _ hc
      obtain ⟨hf, hu⟩ := ih h
      refine ⟨?_, fun hm => ?_⟩
      · rw [← hf]; simp [List.foldl, hexStep, hd, Q.ofInt]
      · rcases List.mem_cons.mp hm with e | hm
        · exact (hexDigit_spec hd).2 e.symm
        · exact hu hm

private theorem selector_hex {digits : List Char} {v : Fin (2 ^ (8 * (digits.length / 2)))}
    (h : declarationSelector (Json.mkObj [("digits", .str ⟨digits⟩)]) "digits" (digits.length / 2) = .ok v) :
    digits.foldl hexStep (some (Q.ofInt 0)) = some (Q.ofInt (v.val : Nat)) ∧ '_' ∉ digits := by
  have hstr : J.str (Json.mkObj [("digits", .str ⟨digits⟩)]) "digits" = .ok ⟨digits⟩ := rfl
  simp only [declarationSelector, hstr, bind, Except.bind, pure, Except.pure] at h
  split at h
  · split at h
    · cases h
    · rename_i val hfold
      split at h
      · cases h
        refine hexFoldM (fun n c n' hg => ?_) hfold
        (repeat' split at hg) <;> first
          | cases hg; done
          | (cases hg; exact ⟨_, by simp [hexDigit?, *], rfl⟩)
      · cases h
  · cases h

private theorem sw0 (d : List Char) (b : Char) (p : String) (hp : p = ⟨['0', b]⟩) :
    (String.mk d).startsWith p = true ↔ ∃ r, d = '0' :: b :: r := by
  subst hp; rw [startsWith_mk]; rcases d with _ | ⟨x, _ | ⟨y, r⟩⟩ <;> simp

private theorem unsigned_hex {d : List Char} {b : Char} {digits : List Char} {n : Nat}
    (hb : b = 'x' ∨ b = 'X') (hs : d = '0' :: b :: digits)
    (h : (do
      guard (digits.length > 0 ∧ digits.length % 2 = 0)
      let node := Json.mkObj [("digits", .str (String.mk digits))]
      let value ← (declarationSelector node "digits" (digits.length / 2)).toOption
      pure value.val : Option Nat) = some n) :
    parseRational ⟨d⟩ = some (Q.ofInt n) ∧ ((String.mk d).startsWith "0x" || (String.mk d).startsWith "0X") = true ∧
      0 < (d.drop 2).length ∧ (d.drop 2).length % 2 = 0 := by
  subst hs
  obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have hg := guard_some hg
  have hv' : declarationSelector (Json.mkObj [("digits", .str ⟨digits⟩)]) "digits" (digits.length / 2) = .ok v := by
    revert hv; cases declarationSelector _ _ _ <;> simp [Except.toOption]
  obtain ⟨hf, hu⟩ := selector_hex hv'
  have hrep : (String.mk ('0' :: b :: digits)).replace "_" "" = _ :=
    replace_none _ '_' "" (by rcases hb with rfl | rfl <;> simp [String.toList, hu])
  have hx : ((String.mk ('0' :: b :: digits)).startsWith "0x" || (String.mk ('0' :: b :: digits)).startsWith "0X") = true := by
    simp only [Bool.or_eq_true, sw0 _ 'x' "0x" rfl, sw0 _ 'X' "0X" rfl]
    rcases hb with rfl | rfl
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
  refine ⟨?_, hx, hg⟩
  rw [parseRational_hex (by rw [hrep]; exact hx), hrep]; exact hf

private theorem unsigned_dec {s : String} (hx : (s.startsWith "0x" || s.startsWith "0X") = false)
    (hne : s.toList.isEmpty = false) (hd : s.toList.all Char.isDigit = true) :
    parseRational s = some (Q.ofInt (s.toList.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0 : Nat)) := by
  have nm : ∀ p : Char, p.isDigit = false → p ∉ s.toList := fun p hp hm => by
    have := List.all_eq_true.mp hd p hm; simp [hp] at this
  have h1 : s.replace "_" "" = s := replace_none s '_' "" (nm _ (by decide))
  have h2 : s.replace "E" "e" = s := replace_none s 'E' "e" (nm _ (by decide))
  have h3 : s.splitOn "e" = [s] := splitOn_none s 'e' (nm _ (by decide))
  have h4 : s.splitOn "." = [s] := splitOn_none s '.' (nm _ (by decide))
  have h5 : s.isEmpty = false := by obtain ⟨d⟩ := s; rw [isEmpty_mk]; exact hne
  have h6 : s.toNat? = some (s.toList.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0) := by
    simp [String.toNat?, String.isNat, all_eq, foldl_eq, h5]; exact List.all_eq_true.mp hd
  unfold parseRational
  simp only [h1, hx, h2, h3, h4, String.append_empty, h5, h6, bind, Option.bind, pure]
  generalize List.foldl _ 0 s.toList = n
  cases n with
  | zero => simp
  | succ n => simp [Q.make, Q.mul, Q.ofInt]

open TryPanicSourcePlan in
/-- The `SourceLiterals` conjunct: the narrow literal readers agree with `parseRational`. -/
theorem sourceLiterals : SourceLiterals := by
  refine ⟨?_, ?_⟩
  · intro s n h
    obtain ⟨d⟩ := s
    unfold unsignedText? at h
    split at h
    · obtain ⟨hp, hx, hl⟩ := unsigned_hex (d := d) (.inl rfl) (by assumption) h
      exact ⟨hp, by rw [if_pos hx]; exact hl⟩
    · obtain ⟨hp, hx, hl⟩ := unsigned_hex (d := d) (.inr rfl) (by assumption) h
      exact ⟨hp, by rw [if_pos hx]; exact hl⟩
    · rename_i h1 h2
      obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      have hg := guard_some hg
      simp only [String.toList, Bool.and_eq_true, Bool.not_eq_true'] at hg
      have hx : ((String.mk d).startsWith "0x" || (String.mk d).startsWith "0X") = false := by
        refine Bool.eq_false_iff.mpr fun hx => ?_
        simp only [Bool.or_eq_true, sw0 _ 'x' "0x" rfl, sw0 _ 'X' "0X" rfl] at hx
        rcases hx with ⟨r, e⟩ | ⟨r, e⟩
        · exact h1 r e
        · exact h2 r e
      refine ⟨unsigned_dec hx hg.1 hg.2, ?_⟩
      rw [if_neg (by simp [hx])]
      exact ⟨fun e => by have : d = [] := congrArg String.data e
                         subst this; simp at hg, hg.2⟩
  · intro check kind hm node v h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      obtain ⟨_, hk, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, hn, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨sp, hsp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨val, hval, h⟩ := Option.bind_eq_some_iff.mp h
      split at h <;> cases h
      exact ⟨guard_some hk, guard_some hn, sp, val, hsp, hval, rfl⟩

end Solidity.Frontend.ValidatorsExercised
