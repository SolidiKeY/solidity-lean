import Solidity.WordLevel.Extension.LocalArithmetic
import Solidity.WordLevel.Extension.StoragePaths
import Solidity.WordLevel.Cert

/-! Laws of word-level definitions that fail under a small mutation of the definition. Each
docstring ends with the definition and the mutation (`old ~> new`); the theorems marked as
steps are lemmas for the next one. -/

namespace Solidity.MutationKills.WordLevel

open Solidity.WordLevel
open Solidity.Goals.Shrink
open Semantics (structDef)

variable {C : Contract}

/-! ## Layouts and observed trees -/

/-- Exactly the primitive values are one word (`SVal.word?`: default `none ~> some 0`). -/
theorem word?_isSome {T : Ty} (x : SVal T) : (SVal.word? x).isSome = Ty.isPrim T := by
  cases x <;> rfl

/-- Step: a struct has leaves exactly when every member is primitive. -/
theorem leaves_isSome : ∀ {fs : List (Name × Ty)} (x : SFields fs),
    (SFields.leaves x).isSome = fs.all fun f => Ty.isPrim f.2
  | _, .nil => rfl
  | _, .cons v rest => by
    rw [List.all_cons, ← word?_isSome v, ← leaves_isSome rest]
    simp only [SFields.leaves]
    cases SVal.word? v <;> cases SFields.leaves rest <;> rfl

/-- A value is observed as a tree exactly when its type has a pilot layout
(`SVal.tree?`: default `none ~> some (.node [])`). -/
theorem tree?_isSome {T : Ty} (x : SVal T) : (SVal.tree? x).isSome = (Ty.layout? T).isSome := by
  cases x with
  | struct fs =>
    simp only [SVal.tree?, Option.isSome_map, leaves_isSome, Ty.layout?]
    split
    · next h => exact h
    · next h => exact Bool.eq_false_iff.mpr h
  | _ => rfl

/-- A type without a pilot layout takes no slot (`Ty.slots`: default `0 ~> 1`). -/
theorem slots_of_no_layout {T : Ty} (h : Ty.layout? T = none) : Ty.slots T = 0 := by
  rw [Ty.slots, h]; rfl

/-- The full-word field has `2 ^ 256` values (`f32`: width `32 ~> 31`). -/
theorem f32_modulus : f32.modulus = 2 ^ 256 := pow256

/-! ## Passes and languages -/

/-- Pass A accepts only contracts whose every state variable has a pilot layout
(`passA`: domain `Frag C ~> True`). -/
theorem passA_dom_layout {G : Geometry} {P : Params} {p : TStmt C} (h : (passA G P C).Dom p)
    {T : Ty} (i : Pos C.vars T) : (Ty.layout? T).isSome = true :=
  Frag.layout h.1 h.1 i

/-- No local of a frame with a positive base lives in Pass A's temporary cell
(`tmp`: `0 ~> 1`). -/
theorem lvl_ne_tmp {base : Nat} (hb : 0 < base) {Γ : Ctx} {t : LTy} (i : Idx Γ t) :
    Evm.lvl base i ≠ tmp :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le hb (Evm.le_lvl base i))

/-- Step: pilot storages with equal observed trees are equal. -/
theorem trees_inj : ∀ {fs : List (Name × Ty)} (x y : SFields fs),
    fs.all (fun f => (Ty.layout? f.2).isSome) = true → SFields.trees x = SFields.trees y → x = y
  | _, .nil, .nil, _, _ => rfl
  | _, .cons v x, .cons w y, h, e => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [SFields.trees, List.cons.injEq] at e
    rw [SVal.tree?_inj h.1 v w e.1, trees_inj x y h.2 e.2]

/-- Two pilot programs observed alike end in the same storage
(`constant`: outcome `o ~> none`). -/
theorem typed_sem_inj (hf : Frag C) {p q : TStmt C} {σ τ : Storage C} {r r' : Nat}
    (h : (typedLang C).sem p σ r = (typedLang C).sem q τ r') : p.run σ = q.run τ :=
  trees_inj _ _ hf.1 (Option.some.inj (congrArg Roadmap.Prefix.final h))

/-- An allowed EVM environment has an empty stack
(`evmLang`: conjunct `e.stack = [] ~> e.stack = e.stack`). -/
theorem evm_allowed_stack {G : Geometry} {P : Params} {e : Evm.Machine}
    (h : (evmLang G P C).Allowed e) : e.stack = [] := h.2.1

/-- EVM code has a final observation exactly when it ends with no pending jump, so a revert
or a fault has none (`evmLang`: failure `none ~> some []`). -/
theorem evm_completes_iff (G : Geometry) (P : Params) (code : List Evm.Instr) (e : Evm.Machine)
    (r : Nat) : (((evmLang G P C).sem code e r).final.isSome = true) ↔
      ∃ e', Evm.run code e = .ok e' 0 := by
  simp only [evmLang, constant]
  split
  · next e' h => exact ⟨fun _ => ⟨e', h⟩, fun _ => rfl⟩
  · next h => exact ⟨fun hs => (Bool.noConfusion hs), fun ⟨e', he⟩ => (h e' he).elim⟩

/-! ## Encoded machines -/

/-- Past its last member a struct has only zero words (`SFields.leafAt`: `0 ~> 1`). -/
theorem leafAt_past : ∀ {fs : List (Name × Ty)} (x : SFields fs) (k : Nat), fs.length ≤ k →
    SFields.leafAt x k = 0
  | _, .nil, _, _ => rfl
  | _, .cons _ _, 0, h => absurd h (by simp)
  | _, .cons _ rest, k + 1, h => leafAt_past rest k (Nat.le_of_succ_le_succ h)

/-- A value that is neither primitive nor a struct has only zero words
(`SVal.cell`: default `0 ~> 1`). -/
theorem cell_ref {R : RefTy} (hR : ∀ n, R ≠ .struct n) (x : SVal (.ref R)) (k : Nat) :
    SVal.cell x k = 0 := by
  cases x with
  | struct fs => exact absurd rfl (hR _)
  | _ => rfl

/-- Step: `SFields.cellAt` is zero past the last slot. -/
theorem cellAt_past : ∀ {fs : List (Name × Ty)} (x : SFields fs) (s a : Nat),
    s + slotSum fs ≤ a → SFields.cellAt x s a = 0
  | _, .nil, _, _, _ => rfl
  | _, @SFields.cons _ T _ _ rest, s, a, h => by
    simp only [slotSum, List.map_cons, List.sum_cons] at h
    simp only [SFields.cellAt]
    rw [if_neg (by omega)]
    exact cellAt_past rest _ a (by simp only [slotSum]; omega)

/-- An encoded storage is zero past the contract's last slot
(`SFields.cellAt`: `0 ~> 1` at the end). -/
theorem encode_past (σ : Storage C) (w : Roadmap.Word) (h : slotSum C.vars ≤ w.val) :
    ((physOf (encode σ)).storage w).val = 0 := by
  rw [encode_storage, cellAt_past σ 0 _ (by omega)]

/-- An encoded storage is zero at every hashed slot (`encode`: other slots `0 ~> 1`). -/
theorem encode_hashed (σ : Storage C) {sl : Evm.Slot} (h : ∀ a, sl ≠ .root a) :
    ((encode σ).store.cells sl).val = 0 := by
  cases sl <;> first | rfl | exact absurd rfl (h _)

/-- The machine built from a word-level storage is zero at every hashed slot
(`ofPhys`: other slots `0 ~> 1`). -/
theorem ofPhys_hashed (m : Phys) {sl : Evm.Slot} (h : ∀ a, sl ≠ .root a) :
    ((ofPhys m).store.cells sl).val = 0 := by
  cases sl <;> first | rfl | exact absurd rfl (h _)

/-! ## Local words and mapping keys -/

/-- A number past the word range decodes to no value (`decodeLocal`: `< ~> ≤`). -/
theorem decodeLocal_past (p : PrimTy) {n : Nat} (h : 2 ^ 256 ≤ n) : decodeLocal p n = none :=
  if_neg (Nat.not_lt.mpr h)

/-- A mapping key's word is the word of its value (`keyWord`: `w ~> w + 1`). -/
theorem keyWord_val (K : PrimTy) (k : K.Denote) : (keyWord K k).val = PrimTy.word K k :=
  toWord_val (PrimTy.word_lt K k)

/-! ## Axioms -/

/-- info: 'Solidity.MutationKills.WordLevel.word?_isSome' depends on axioms: [propext] -/
#guard_msgs in #print axioms word?_isSome
/-- info: 'Solidity.MutationKills.WordLevel.leaves_isSome' depends on axioms: [propext] -/
#guard_msgs in #print axioms leaves_isSome
/-- info: 'Solidity.MutationKills.WordLevel.tree?_isSome' depends on axioms: [propext] -/
#guard_msgs in #print axioms tree?_isSome
/-- info: 'Solidity.MutationKills.WordLevel.slots_of_no_layout' depends on axioms: [propext] -/
#guard_msgs in #print axioms slots_of_no_layout
/-- info: 'Solidity.MutationKills.WordLevel.f32_modulus' does not depend on any axioms -/
#guard_msgs in #print axioms f32_modulus
/-- info: 'Solidity.MutationKills.WordLevel.passA_dom_layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms passA_dom_layout
/-- info: 'Solidity.MutationKills.WordLevel.lvl_ne_tmp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lvl_ne_tmp
/-- info: 'Solidity.MutationKills.WordLevel.trees_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms trees_inj
/-- info: 'Solidity.MutationKills.WordLevel.typed_sem_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms typed_sem_inj
/-- info: 'Solidity.MutationKills.WordLevel.evm_allowed_stack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms evm_allowed_stack
/-- info: 'Solidity.MutationKills.WordLevel.evm_completes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms evm_completes_iff
/-- info: 'Solidity.MutationKills.WordLevel.leafAt_past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leafAt_past
/-- info: 'Solidity.MutationKills.WordLevel.cell_ref' depends on axioms: [propext] -/
#guard_msgs in #print axioms cell_ref
/-- info: 'Solidity.MutationKills.WordLevel.cellAt_past' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cellAt_past
/-- info: 'Solidity.MutationKills.WordLevel.encode_past' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms encode_past
/-- info: 'Solidity.MutationKills.WordLevel.encode_hashed' depends on axioms: [propext] -/
#guard_msgs in #print axioms encode_hashed
/-- info: 'Solidity.MutationKills.WordLevel.ofPhys_hashed' does not depend on any axioms -/
#guard_msgs in #print axioms ofPhys_hashed
/-- info: 'Solidity.MutationKills.WordLevel.decodeLocal_past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decodeLocal_past
/-- info: 'Solidity.MutationKills.WordLevel.keyWord_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms keyWord_val

end Solidity.MutationKills.WordLevel
