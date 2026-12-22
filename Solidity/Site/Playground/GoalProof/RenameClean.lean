import Solidity.Site.Playground.GoalProof.Commutes
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings

/-! # Renaming an expression keeps it free of effects, given clean keys

Toward `RetryAgreeProof.ObligationsAgree` (plan step `pg2-playground-proof`,
`Solidity.Goals.playground`). `RawExpr.rename` renames call heads as well as
names, and `RawExpr.hasIncDec` reads a call head: a cast `uint256(x)`, a
`bytesN(x)` or the bytes literal is not effectful, any other call is. So
renaming a local named like a cast can make a condition effectful.

Proved here, at the expression level only: `hasIncDec_rename`, renaming by keys
that are not `castLike` (`KeysClean`) keeps `hasIncDec = false`; and
`castLike_fresh`, fresh names (`se3`, `sp0`, `mv7`) are not `castLike`. The lift
to statements (`renameStmts` keeping `effAnnFree`) is `RenamePost.renameStmts_ok`; it needs
the source condition that no binder is named like a cast, which
`Goals.playground` does not assume. -/

namespace Solidity.Site.Playground.GoalProof

open Solidity Solidity.Frontend Solidity.Tools.DirectRuntime
open Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws

/-! ## Cast-like names -/

/-- A call head `RawExpr.hasIncDec` reads as not effectful: a cast, a
`bytesN` or the bytes literal. -/
def castLike (f : String) : Bool :=
  (castTy? f).isSome || f == bytesLitName || (bytesTy? f).isSome

/-- The first character of a name. `hd` and `hd_of_startsWith'` repeat
`RawTypeAgreement/Leaf.lean`'s, whose import would bring 127 more modules. -/
def hd (s : String) : Option Char := s.data.head?

theorem hd_of_startsWith' {s p : String} {c : Char} (h : s.startsWith p = true)
    (hp : hd p = some c) : hd s = some c := by
  have h := of_decide_eq_true ((Str.startsWith_mk s.data p.data).symm.trans h)
  unfold hd at *
  cases hs : s.data with
  | nil => rw [hs, List.take_nil] at h; rw [← h] at hp; cases hp
  | cons a l =>
    cases hpd : p.data with
    | nil => rw [hpd] at hp; cases hp
    | cons b r =>
      rw [hs, hpd] at h; rw [hpd] at hp
      simp only [List.length_cons, List.take_succ_cons, List.cons.injEq] at h
      simpa [h.1] using hp

/-- A cast-like name starts with `u`, `i`, `b` or `#`. -/
theorem castLike_hd {f : String} (h : castLike f = true) :
    hd f = some 'u' ∨ hd f = some 'i' ∨ hd f = some 'b' ∨ hd f = some '#' := by
  unfold castLike at h
  simp only [Bool.or_eq_true, Option.isSome_iff_exists, beq_iff_eq] at h
  rcases h with (⟨t, ht⟩ | hb) | ⟨n, hn⟩
  · unfold castTy? at ht
    split at ht
    · rename_i t' hn
      unfold narrowTy? at hn
      by_cases hu : f.startsWith "uint" = true
      · exact .inl (hd_of_startsWith' hu rfl)
      · by_cases hi : f.startsWith "int" = true
        · exact .inr (.inl (hd_of_startsWith' hi rfl))
        · simp only [hu, hi, Bool.false_eq_true, if_false] at hn
          split at hn <;> simp at hn
    · split at ht <;> (try cases ht) <;> decide
  · subst hb; decide
  · unfold bytesTy? at hn
    split at hn
    · rename_i hs; exact .inr (.inr (.inl (hd_of_startsWith' hs rfl)))
    · cases hn

/-- A fresh name `renameStmts` draws (`se`, `sp`, `mv`, at the default
`FreshNames`) is not cast-like. -/
theorem castLike_fresh (b : String) (hb : b = "se" ∨ b = "sp" ∨ b = "mv") (k : Nat) :
    castLike (toString (Var.fresh b k)) = false := by
  cases h : castLike (toString (Var.fresh b k)) with
  | false => rfl
  | true =>
    have hh := castLike_hd h
    have : hd (toString (Var.fresh b k)) = some b.data.head! := by
      rcases hb with rfl | rfl | rfl <;> rfl
    rw [this] at hh
    rcases hb with rfl | rfl | rfl <;> revert hh <;> decide

/-! ## Renaming an expression -/

/-- No key of `ρ` is cast-like. -/
def KeysClean (ρ : List (String × String)) : Prop := ∀ p ∈ ρ, castLike p.1 = false

theorem lookupBy_castLike {g : String} (hg : castLike g = true) :
    ∀ {ρ : List (String × String)}, KeysClean ρ → Semantics.lookupBy g ρ = none
  | [], _ => rfl
  | (k, v) :: ρ, h => by
    unfold Semantics.lookupBy
    split
    · rename_i he; subst he; have := h _ (List.mem_cons_self ..); simp_all
    · exact lookupBy_castLike hg fun p hp => h p (List.mem_cons_of_mem _ hp)

/-- `RawExpr.rename`'s callback on one node. -/
def renF (ρ : List (String × String)) : RawExpr → Id RawExpr
  | .name x => .name ((Semantics.lookupBy x ρ).getD x)
  | .call g args => .call ((Semantics.lookupBy g ρ).getD g) args
  | e => e

theorem rename_eq (ρ : List (String × String)) (e : RawExpr) :
    RawExpr.rename ρ e = Id.run (RawExpr.mapMFuel (renF ρ) (RawExpr.mapMSlack + e.fuel) e) := by
  unfold RawExpr.rename RawExpr.mapM
  congr 2

theorem any_eq (p : RawExpr → Bool) (e : RawExpr) :
    e.any p = (p e || e.parts.any (·.any p)) := by
  rw [RawExpr.any.eq_def]
  cases e <;> simp [RawExpr.parts, Bool.or_assoc]

/-- The node test `RawExpr.hasIncDec` folds. -/
def incP : RawExpr → Bool
  | .incDec .. | .named .. | .assign .. | .opAssign .. => true
  | .call f _ => (castTy? f).isNone && f != bytesLitName && (bytesTy? f).isNone
  | _ => false

theorem hasIncDec_false_iff (e : RawExpr) :
    e.hasIncDec = false ↔ incP e = false ∧ ∀ a ∈ e.parts, a.hasIncDec = false := by
  unfold RawExpr.hasIncDec
  rw [any_eq]
  simp only [Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩ <;> (cases e <;> exact h1)

/-- A node with its parts rewritten by `g`. -/
def mapParts (g : RawExpr → RawExpr) : RawExpr → RawExpr
  | .field a f => .field (g a) f
  | .index a b => .index (g a) (g b)
  | .binop op a b => .binop op (g a) (g b)
  | .unop op a => .unop op (g a)
  | .ternary c a b => .ternary (g c) (g a) (g b)
  | .incDec op a => .incDec op (g a)
  | .newArr T k => .newArr T (g k)
  | .call f args => .call f (args.map g)
  | .modular op a b k => .modular op (g a) (g b) (g k)
  | .named f ns args => .named f ns (args.map g)
  | .tuple args => .tuple (args.map g)
  | .assign l r => .assign (g l) (g r)
  | .opAssign op l r => .opAssign op (g l) (g r)
  | e => e

theorem mapMFuel_succ_id (f : RawExpr → Id RawExpr) (n : Nat) (e : RawExpr) :
    Id.run (RawExpr.mapMFuel f (n + 1) e) =
      mapParts (fun a => Id.run (RawExpr.mapMFuel f n a)) (Id.run (f e)) := by
  rw [RawExpr.mapMFuel_succ]
  generalize f e = e'
  cases e' <;> first | rfl | (simp only [mapParts, ← List.idRun_mapM]; rfl)

theorem incP_mapParts (g : RawExpr → RawExpr) (e : RawExpr) : incP (mapParts g e) = incP e := by
  cases e <;> rfl

theorem parts_mapParts (g : RawExpr → RawExpr) (e : RawExpr) :
    (mapParts g e).parts = e.parts.map g := by
  cases e <;> simp [mapParts, RawExpr.parts]

theorem hasIncDec_fuel {ρ : List (String × String)} (hρ : KeysClean ρ) :
    ∀ n e, e.hasIncDec = false → (Id.run (RawExpr.mapMFuel (renF ρ) n e)).hasIncDec = false
  | 0, _, _ => (hasIncDec_false_iff _).mpr ⟨rfl, nofun⟩
  | n + 1, e, h => by
    rw [hasIncDec_false_iff] at h
    obtain ⟨h1, h2⟩ := h
    have hr : incP (Id.run (renF ρ e)) = false ∧ (Id.run (renF ρ e)).parts = e.parts := by
      cases e with
      | call g args =>
        have hg : castLike g = true := by
          unfold incP at h1; unfold castLike
          by_cases hb : g = bytesLitName
          · simp [hb]
          · cases hc : castTy? g <;> cases hb' : bytesTy? g <;> simp_all
        simp only [renF, lookupBy_castLike hg hρ, Option.getD_none]
        exact ⟨h1, rfl⟩
      | name x => exact ⟨rfl, rfl⟩
      | _ => exact ⟨h1, rfl⟩
    rw [mapMFuel_succ_id]
    refine (hasIncDec_false_iff _).mpr ⟨(incP_mapParts _ _).trans hr.1, ?_⟩
    rw [parts_mapParts, hr.2]
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact hasIncDec_fuel hρ n b (h2 b hb)

/-- Renaming by keys that are not cast-like keeps an expression free of
effects. -/
theorem hasIncDec_rename {ρ : List (String × String)} (hρ : KeysClean ρ) {e : RawExpr}
    (h : e.hasIncDec = false) : (RawExpr.rename ρ e).hasIncDec = false := by
  rw [rename_eq]; exact hasIncDec_fuel hρ _ e h

end Solidity.Site.Playground.GoalProof
