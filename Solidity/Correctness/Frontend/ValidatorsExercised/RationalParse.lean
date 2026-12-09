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

private theorem digits_spec {i f : String} {e : Int} {q : Q}
    (h : (do
      let digits := i ++ f
      if digits.isEmpty then none
      let n ← digits.toNat?
      if n == 0 then return Q.ofInt 0
      if e.natAbs > 4096 then none
      let q ← Q.make n (10 ^ f.length)
      if e < 0 then Q.div q (Q.ofInt (10 ^ e.natAbs)) else Q.mul q (Q.ofInt (10 ^ e.natAbs)) : Option Q)
        = some q) :
    0 ≤ q.num ∧ (i ++ f) ≠ "" ∧ ∃ n : Nat, (i ++ f).toNat? = some n ∧ (n = 0 ∨ e.natAbs ≤ 4096) ∧
      q.num * (10 : Int) ^ (f.length + if e < 0 then e.natAbs else 0) =
        (n : Int) * 10 ^ (if e < 0 then 0 else e.natAbs) * q.den := by
  simp only [bind, Option.bind, pure] at h
  split at h
  · cases h
  rename_i hne
  have hne' : i ++ f ≠ "" := fun e => hne (e ▸ rfl)
  split at h
  · cases h
  rename_i n hn
  dsimp only at h
  split at h
  · rename_i h0
    cases h; exact ⟨Int.le_refl _, hne', n, hn, .inl (by simpa using h0), by simp [Q.ofInt, (by simpa using h0 : n = 0)]⟩
  split at h
  · cases h
  rename_i hle
  split at h
  · cases h
  rename_i q0 hq0
  dsimp only at h
  have hP : (0 : Int) < 10 ^ f.length := Int.pow_pos (by decide)
  have hE : (0 : Int) < 10 ^ e.natAbs := Int.pow_pos (by decide)
  obtain ⟨h1, hN⟩ := make_spec hP hq0
  have hN := hN (Int.natCast_nonneg _)
  have hD : (0 : Int) < q0.den := Int.natCast_pos.mpr (make_canonical hq0).2.1
  refine ⟨?_, hne', n, hn, .inr (by omega), ?_⟩
  all_goals split at h
  · exact (make_spec (n := q0.num * ((1 : Nat) : Int)) (d := (q0.den : Int) * 10 ^ e.natAbs)
      (Int.mul_pos hD hE) h).2 (Int.mul_nonneg hN (Int.natCast_nonneg _))
  · exact (make_spec (n := q0.num * 10 ^ e.natAbs) (d := ((q0.den * 1 : Nat) : Int))
      (by omega) h).2 (Int.mul_nonneg hN (Int.le_of_lt hE))
  · rename_i hneg
    have h2 := (make_spec (n := q0.num * ((1 : Nat) : Int)) (d := (q0.den : Int) * 10 ^ e.natAbs)
      (Int.mul_pos hD hE) h).1
    simp only [if_pos hneg, Int.pow_add, Int.pow_zero]
    apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hD)
    grind
  · rename_i hneg
    have h2 := (make_spec (n := q0.num * 10 ^ e.natAbs) (d := ((q0.den * 1 : Nat) : Int))
      (by omega) h).1
    simp only [if_neg hneg, Int.pow_add, Int.pow_zero, Nat.mul_one] at h2 ⊢
    apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hD)
    grind

private theorem mantissa_spec {m : String} {e : Int} {q : Q}
    (h : (do
      let (i, f) ← match m.splitOn "." with
        | [i] => some (i, "")
        | [i, f] => some (i, f)
        | _ => none
      let digits := i ++ f
      if digits.isEmpty then none
      let n ← digits.toNat?
      if n == 0 then return Q.ofInt 0
      if e.natAbs > 4096 then none
      let q ← Q.make n (10 ^ f.length)
      if e < 0 then Q.div q (Q.ofInt (10 ^ e.natAbs)) else Q.mul q (Q.ofInt (10 ^ e.natAbs)) : Option Q)
        = some q) :
    0 ≤ q.num ∧ ∃ (i f : String) (n : Nat), (m.splitOn "." = [i] ∧ f = "" ∨ m.splitOn "." = [i, f]) ∧
      (i ++ f) ≠ "" ∧ (i ++ f).toNat? = some n ∧ (n = 0 ∨ e.natAbs ≤ 4096) ∧
      q.num * (10 : Int) ^ (f.length + if e < 0 then e.natAbs else 0) =
        (n : Int) * 10 ^ (if e < 0 then 0 else e.natAbs) * q.den := by
  simp only [bind, Option.bind, pure] at h
  split at h
  · rename_i i hs
    obtain ⟨hq, hne, n, r⟩ := digits_spec (i := i) (f := "") (e := e) (by simpa only [bind, Option.bind, pure] using h)
    exact ⟨hq, i, "", n, .inl ⟨hs, rfl⟩, hne, r⟩
  · rename_i i f hs
    obtain ⟨hq, hne, n, r⟩ := digits_spec (i := i) (f := f) (e := e) (by simpa only [bind, Option.bind, pure] using h)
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
  unfold parseRational at h
  dsimp only at h ⊢
  split at h
  · rename_i hx
    rw [if_pos hx]
    rw [foldl_eq, toList_drop] at h
    have h' : List.foldl hexStep (some (Q.ofInt (0 : Nat))) ((s.replace "_" "").toList.drop 2) = some q := by
      rw [← h]; congr 1; funext acc c
      cases acc <;> simp only [hexStep, hexDigit?, bind, Option.bind] <;> (repeat' split) <;> simp_all
    obtain ⟨ds, hl, hz, hq⟩ := hexFold h'
    subst hq
    exact ⟨Int.natCast_nonneg _, ds, hl, hz, rfl, rfl⟩
  · rename_i hx
    rw [if_neg hx]
    simp only [bind, Option.bind, pure] at h
    split at h
    · rename_i m hs
      obtain ⟨hq, i, f, n, r⟩ := mantissa_spec (m := m) (e := 0) (by simpa only [bind, Option.bind, pure] using h)
      exact ⟨hq, m, i, f, 0, n, .inl ⟨hs, rfl⟩, r⟩
    · rename_i m x hs
      split at h <;> rename_i hc <;> split at h <;> first | cases h | skip
      all_goals
        rename_i y hy
        obtain ⟨hq, i, f, n, r⟩ := mantissa_spec (m := m) (e := y)
          (by simpa only [bind, Option.bind, pure] using h)
        refine ⟨hq, m, i, f, y, n, .inr ⟨x, hs, ?_⟩, r⟩
      · rw [if_pos hc]; exact hy
      · rw [if_neg hc]; exact hy
    · cases h

end Solidity.Frontend.ValidatorsExercised
