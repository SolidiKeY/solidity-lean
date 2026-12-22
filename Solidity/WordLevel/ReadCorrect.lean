import Solidity.WordLevel.PassA


namespace Solidity.WordLevel

open Solidity.Goals.Shrink
open Semantics (structDef)

variable {C : Contract}

theorem SVal.tree?_prim {p : PrimTy} (x : SVal (.prim p)) :
    SVal.tree? x = some (.leaf (PrimTy.word p (SVal.prim! x))) := by
  cases x; rfl

theorem SVal.word?_prim {p : PrimTy} (x : SVal (.prim p)) :
    SVal.word? x = some (PrimTy.word p (SVal.prim! x)) := by
  cases x; rfl

theorem Frag.layout {T : Ty} (h : C.vars.all (fun f => (Ty.layout? f.2).isSome) = true) :
    ∀ {fs : List (Name × Ty)}, fs.all (fun f => (Ty.layout? f.2).isSome) = true →
      Pos fs T → (Ty.layout? T).isSome = true
  | _, hs, .here => by simp only [List.all_cons, Bool.and_eq_true] at hs; exact hs.1
  | _, hs, .there p => by
    simp only [List.all_cons, Bool.and_eq_true] at hs; exact Frag.layout h hs.2 p

theorem layout?_struct {n : Name} {L : Layout} (h : Ty.layout? (.ref (.struct n)) = some L) :
    L = .struct (memberLayouts n) := by
  simp only [Ty.layout?] at h
  split at h
  · cases h; rfl
  · cases h

theorem SFields.leaves_isSome :
    ∀ {defs : List (Name × Ty)} (fs : SFields defs),
      defs.all (fun f => Ty.isPrim f.2) = true → (SFields.leaves fs).isSome = true
  | _, .nil, _ => rfl
  | _, @SFields.cons _ T _ v rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases T with
    | ref _ => simp [Ty.isPrim] at h
    | prim p =>
      obtain ⟨ts, hts⟩ := Option.isSome_iff_exists.mp (SFields.leaves_isSome rest h.2)
      simp [SFields.leaves, SVal.word?_prim, hts]

theorem readFields_at (G : Geometry) (P : Params) (all : List Layout) (l : Goals.Shrink.Loc)
    (m : Phys) :
    ∀ {defs : List (Name × Ty)} (fs : SFields defs) (k : Nat) {p : PrimTy}
      (j : Pos defs (.prim p)) (ts : List Tree),
      G.readFields P all l (defs.map fun _ => .scalar 32) k m = some ts →
      SFields.leaves fs = some ts →
      G.read P (.scalar 32) (G.field P all l (k + j.toNat)) m =
        some (.leaf (PrimTy.word p (SVal.prim! (SFields.at fs j))))
  | _, @SFields.cons _ _ ds v rest, k, _, .here, ts, h, hs => by
    simp only [List.map_cons, Geometry.readFields, SFields.leaves, SVal.word?_prim] at h hs
    simp only [Pos.toNat, Nat.add_zero, SFields.at]
    cases hx : G.read P (.scalar 32) (G.field P all l k) m <;>
      cases hxs : G.readFields P all l (List.map (fun _ => Layout.scalar 32) ds) (k + 1) m <;>
      cases hr : SFields.leaves rest <;> simp [hx, hxs, hr] at h hs ⊢
    subst h; cases hs; rfl
  | _, @SFields.cons _ _ ds v rest, k, _, .there j, ts, h, hs => by
    simp only [List.map_cons, Geometry.readFields, SFields.leaves] at h hs
    simp only [Pos.toNat, SFields.at]
    have e : k + (j.toNat + 1) = (k + 1) + j.toNat := by omega
    rw [e]
    cases hx : G.read P (.scalar 32) (G.field P all l k) m <;>
      cases hxs : G.readFields P all l (List.map (fun _ => Layout.scalar 32) ds) (k + 1) m <;>
      cases hw : SVal.word? v <;> cases hr : SFields.leaves rest <;> simp [hx, hxs, hw, hr] at h hs
    rename_i x xs w r
    subst h; cases hs
    exact readFields_at G P all l m rest (k + 1) j xs hxs hr

theorem TPath.read_loc (G : Geometry) (P : Params) {σ : Storage C} {m : Phys}
    (hf : Frag C) (h : Rel G P C σ m) {p : PrimTy} (q : TPath C p) :
    G.read P (.scalar 32) (q.loc G P) m = some (.leaf (PrimTy.word p (q.get σ))) := by
  cases q with
  | root i =>
    have := h _ i
    simp only [Ty.layout?, Option.bind_some, SVal.tree?_prim] at this
    exact this
  | member i j =>
    rename_i n
    have hl := Frag.layout hf.1 hf.1 i
    obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hl
    have hs := layout?_struct hL
    have := h _ i
    rw [hL, hs] at this
    simp only [Option.bind_some, Geometry.read] at this
    simp only [TPath.loc, TPath.get]
    generalize SFields.at σ i = x at this ⊢
    cases x with
    | struct fs =>
      simp only [SVal.tree?] at this
      have hprim : (structDef n).all (fun f => Ty.isPrim f.2) = true := by
        simp only [Ty.layout?] at hL; split at hL
        · assumption
        · cases hL
      obtain ⟨ts, hts⟩ := Option.isSome_iff_exists.mp (SFields.leaves_isSome fs hprim)
      rw [hts] at this
      have e : G.readFields P (memberLayouts n) (rootLoc i) (memberLayouts n) 0 m = some ts := by
        cases h1 : G.readFields P (memberLayouts n) (rootLoc i) (memberLayouts n) 0 m <;>
          simp_all
      have := readFields_at G P (memberLayouts n) (rootLoc i) m fs 0 j ts e hts
      simpa only [Nat.zero_add, SVal.fields!] using this

theorem TExpr.compile_eval (G : Geometry) (P : Params) {σ : Storage C} {m : Phys}
    (hf : Frag C) (h : Rel G P C σ m) (ls : Nat → Nat) {p : PrimTy} (e : TExpr C p) :
    (e.compile G P).eval G P ⟨ls, m⟩ = some (PrimTy.word p (e.eval σ)) := by
  cases e with
  | lit v => rfl
  | read q => simp only [TExpr.compile, WExpr.eval, TPath.read_loc G P hf h q, TExpr.eval]

end Solidity.WordLevel
