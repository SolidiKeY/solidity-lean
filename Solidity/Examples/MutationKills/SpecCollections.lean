import Solidity.Calculus.SpecCollections.Definedness

/-!
# Mutation kills: specification collections

Each theorem is a property of a definition of `Calculus/SpecCollections/` that one small
change of the definition breaks (protocol of `docs/audits/direction-tools/mutation-run/`),
where that directory and `Examples/SpecCollections/` still checked, or refused the change only
by the form of a proof whose statement stayed true.  The docstrings name the change.

These changes were accepted, and keep the meaning, so no theorem can refuse them:
* `MSet.inter m n` as `n.diff (n.diff m)`: both have the smaller multiplicity
  (`MSet.count_inter`), and a multiset is its multiplicities (`MSet.ext`).
* `CTm.eval` of `storSeq` reading the reference before the storage: the value is `none` where
  either operand has none, in both orders.
* `CTm.setLit` listing its elements in reverse: a set has no order (`FSet.ext`).
* `coll_cases` without its second closing step, `exact fun h => h`: where `exact nofun` does not
  close the goal it reports an error without failing, so `first` never tries the second step.

These keep the meaning too, and only the form of an existing proof refuses them: the operands of
`MSet.add`, `FSet.union` or `FSet.inter` swapped, `MSet.map` cut at the length it has anyway,
`FSet.ofMSet` keeping the first of equal elements, a slice `s[i .. j]` as the first `j - i`
elements after dropping `i`, the operands of `app2` or `app3` evaluated in another
order, and the value of `app3` with `none` as its own fallback.
-/

namespace Solidity.Examples.MutationKills.SpecCollections

open Solidity.SpecCollections

variable {C : Contract} {Γ : Ctx} {Δ : List CSrt} {σ : State C Γ} {ρ : CEnv Δ} {p q k v : PrimTy}

/-! ## Values and symbols -/

/-- An update replaces the value a key had.  Mutant: `FMap.update` keeps it. -/
theorem update_get (m : FMap p.Denote q.Denote) (a : p.Denote) (b : q.Denote) :
    (m.update a b).get? a = some b := if_pos rfl

/-- A filtered sequence keeps its order.  Mutant: `Dom.filter` reverses it. -/
theorem seq_filter_sublist (f : p.Denote → Bool) (l : List p.Denote) :
    List.Sublist (Dom.filter .seq f l) l := List.filter_sublist

/-- A filtered map has no value at a key the filter refuses.
Mutant: `Dom.filter` leaves a map as it is. -/
theorem map_filter_get (f : k.Denote → Bool) (m : FMap k.Denote v.Denote) (a : k.Denote) :
    FMap.get? (Dom.filter .map f m) a = if f a then m.get? a else none := rfl

/-- The image of a sequence keeps its order.  Mutant: `Img.apply` reverses it. -/
theorem seq_image_cons (f : p.Denote → q.Denote) (a : p.Denote) (l : List p.Denote) :
    Img.seq.apply f (a :: l) = f a :: Img.seq.apply f l := rfl

/-- An `int` is read with its sign.  Mutant: `toInt` answers the absolute value. -/
theorem toInt_int (x : PrimTy.int.Denote) : COp1.toInt.eval x = x.1 := rfl

/-- `subset` is inclusion.  Mutants: it compares the cardinalities; it is strict. -/
theorem subset_iff (S T : FSet p.Denote) :
    COp2.subset.eval S T = some (true : Bool) ↔ ∀ a, S.Mem a → T.Mem a := by
  refine Iff.trans ⟨Option.some.inj, congrArg some⟩ (MSet.all_iff.trans ?_)
  exact forall_congr' fun a => imp_congr_right fun _ => decide_eq_true_iff

/-- `mapOverride` prefers its second operand.  Mutant: it prefers the first. -/
theorem mapOverride_get (m n : FMap k.Denote v.Denote) (a : k.Denote) :
    ((COp2.mapOverride.eval m n).bind fun o => FMap.get? o a) = (n.get? a).or (m.get? a) := rfl

/-- `mapUpdate` sets one key and keeps the others.
Mutants: it keeps the value the key had; it drops the other keys. -/
theorem mapUpdate_get (m : FMap k.Denote v.Denote) (a : k.Denote) (b : v.Denote) (c : k.Denote) :
    ((COp3.mapUpdate.eval m a b).bind fun n => FMap.get? n c) =
      if c = a then some b else m.get? c := rfl

/-- `msetUpdate` sets one multiplicity, to any `n`.  Mutant: to at most `1`. -/
theorem msetUpd_count (m : MSet p.Denote) (a b : p.Denote) (n : Nat) :
    ((COp3.msetUpd.eval m a (n : Int)).map (MSet.count b)) =
      some (if b = a then n else m.count b) := by
  have h : (0 : Int) ≤ n := Int.natCast_nonneg n
  simp only [COp3.eval, h, if_true, Option.map_some, MSet.count_update, Int.toNat_natCast]

/-- `COp2.total` holds of exactly the symbols with a value at all arguments.
Mutants: it refuses every symbol, or one of `eq`, `add`, `mem`, `seqConcat`, `union`, `subset`,
`count`, `msetMinus`, `mapRemove` and `mapOverride`. -/
theorem total_iff {a b s : CSrt} (o : COp2 a b s) :
    o.total = true ↔ ∀ x y, (o.eval x y).isSome = true := by
  cases o
  case seqGet => exact ⟨nofun, fun h => nomatch h [] (0 : Int)⟩
  case mapGet => exact ⟨nofun, fun h => nomatch h FMap.empty (PrimTy.dflt _)⟩
  all_goals exact ⟨fun _ _ _ => rfl, fun _ => rfl⟩

/-- A scalar term that halts is undefined.
Mutants: `CTm.eval` answers the default for a `tm`, `0` for a `kint`. -/
theorem scalar_undefined {t : Tm C Γ (.val p)} {n : Tm C Γ .kint} (ht : t.eval σ = none)
    (hn : n.eval σ = none) :
    (CTm.tm t).eval ρ σ = none ∧ (CTm.kint n).eval ρ σ = none := ⟨ht, hn⟩

/-! ## Array views -/

/-- A dynamic storage array is read as its live elements, in order.  Mutants: `arrElems`
reverses them, drops them or drops the first; `storSeqV` answers defaults. -/
theorem storSeqV_dyn {st : Storage C} {r : SRef C (.ref (.array (.prim p)))} {n : Nat}
    {e : SVec (.prim p) n} {sh : SList (.prim p)} {hn : n < 2 ^ 256}
    (h : st.find r = some (.array e sh hn)) :
    storSeqV .dyn st r = some (e.toList.map fun (x : SVal (.prim p)) => (SVal.view x : p.Denote)) := by
  rw [storSeqV, h]; rfl

/-- A fixed storage array is read as its elements, in order.
Mutants: `arrElems` reverses them; `storSeqV` answers defaults. -/
theorem storSeqV_fixed {n : Nat} {st : Storage C} {r : SRef C (.ref (.fixed (.prim p) n))}
    {e : SVec (.prim p) n} (h : st.find r = some (.fixed e)) :
    storSeqV .fixed st r = some (e.toList.map fun (x : SVal (.prim p)) => (SVal.view x : p.Denote)) := by
  rw [storSeqV, h]; rfl

/-- A reference that names no array has no view.  Mutant: `storSeqV` answers `[]`. -/
theorem storSeqV_none {R : RefTy} (a : ArrTy R (.prim p)) {st : Storage C} {r : SRef C (.ref R)}
    (h : st.find r = none) : storSeqV a st r = none := by
  rw [storSeqV, h]; rfl

/-- `storSeq` reads the storage it is given.
Mutants: it reads the state's; it answers `[]` where `storSeqV` is undefined. -/
theorem storSeq_eval {R : RefTy} (a : ArrTy R (.prim p)) {t : Tm C Γ .st}
    {l : Tm C Γ (.path (.ref R))} {st : Storage C} {r : SRef C (.ref R)}
    (ht : t.eval σ = some st) (hl : l.eval σ = some r) :
    (CTm.storSeq a t l).eval ρ σ = storSeqV a st r := by
  simp only [CTm.eval, ht, hl, Option.bind_some]

/-- An identity that names no array has no view.  Mutant: `memSeqV` answers `[]`. -/
theorem memSeqV_none {R : RefTy} (a : ArrTy R (.prim p)) {H : HTy} (hp : Heap H) {i : Nat}
    (h : HRef.ofId? H R i = none) : memSeqV a hp i = none := by
  rw [memSeqV, h]; rfl

/-- `memSeq` reads the memory it is given.  Mutants: it has no value; it reads the
state's memory; it answers `[]` where `memSeqV` is undefined. -/
theorem memSeq_eval {R : RefTy} (a : ArrTy R (.prim p)) {t : Tm C Γ .mem}
    {l : Tm C Γ (.ident R)} {m : Srt.mem.Den C σ.H} {i : Nat}
    (ht : t.eval σ = some m) (hl : l.eval σ = some i) :
    (CTm.memSeq a t l).eval ρ σ = memSeqV a m.heap i :=
  (congrArg (Option.bind · _) ht).trans (congrArg (Option.bind · _) hl)

/-! ## Weakening and renaming keep the binders -/

section Binders
variable {Γ' : Ctx} {Δ' : List CSrt} {s s' : CSrt} (x : Var) (S : CTm C Γ Δ s)

/-- Weakening keeps the name of a binder.
Mutants: `CTm.wk` puts `.user "x"` for it, in each of the four comprehensions. -/
theorem wk_binders (h : Thin Γ Γ') (d : Dom s p) (im : Img s p s' q) (M : CTm C Γ Δ (.set p))
    (g : CTm C (.val p :: Γ) Δ (.val .bool)) (t : CTm C (.val p :: Γ) Δ (.val q)) :
    (CTm.filter d x S g).wk h = .filter d x (S.wk h) (g.wk h.keep) ∧
    (CTm.image im x S t).wk h = .image im x (S.wk h) (t.wk h.keep) ∧
    (CTm.mapForeach x M t).wk h = .mapForeach x (M.wk h) (t.wk h.keep) ∧
    (CTm.all d x S g).wk h = .all d x (S.wk h) (g.wk h.keep) := ⟨rfl, rfl, rfl, rfl⟩

/-- Renaming the logical variables keeps the name of a binder.
Mutants: `CTm.ren` puts `.user "x"` for it, in each of the four comprehensions. -/
theorem ren_binders (f : {s : CSrt} → CIdx Δ s → CIdx Δ' s) (d : Dom s p) (im : Img s p s' q)
    (M : CTm C Γ Δ (.set p)) (g : CTm C (.val p :: Γ) Δ (.val .bool))
    (t : CTm C (.val p :: Γ) Δ (.val q)) :
    (CTm.filter d x S g).ren f = .filter d x (S.ren f) (g.ren f) ∧
    (CTm.image im x S t).ren f = .image im x (S.ren f) (t.ren f) ∧
    (CTm.mapForeach x M t).ren f = .mapForeach x (M.ren f) (t.ren f) ∧
    (CTm.all d x S g).ren f = .all d x (S.ren f) (g.ren f) := ⟨rfl, rfl, rfl, rfl⟩

end Binders

/-! ## Displays, conditions and formulas -/

/-- A sequence display lists its elements in order.  Mutant: `seqLit` appends the first. -/
theorem eval_seqLit_cons {t : CTm C Γ Δ (.val p)} {ts : List (CTm C Γ Δ (.val p))} {a : p.Denote}
    {l : List p.Denote} (h : t.eval ρ σ = some a) (hs : (CTm.seqLit ts).eval ρ σ = some l) :
    (CTm.seqLit (t :: ts)).eval ρ σ = some (a :: l) :=
  eval_app2.2 ⟨a :: [], eval_app1.2 ⟨a, h, rfl⟩, l, hs, rfl⟩

/-- `∃ x ∈ S. g` holds where `S` is defined, `g` is defined at each element and holds at one.
Mutant: `CTm.ex` is `¬∀ x ∈ S. g`. -/
theorem holds_ex {s : CSrt} {d : Dom s p} {x : Var} {S : CTm C Γ Δ s}
    {g : CTm C (.val p :: Γ) Δ (.val .bool)} :
    (CFml.holds (.ex d x S g)).sat σ ρ ↔ ∃ a, S.eval ρ σ = some a ∧
      (∀ b, (d.elems a).Mem b → (CFml.wd g).sat (σ.push (t := .val p) b) ρ) ∧
      ∃ b, (d.elems a).Mem b ∧ (CFml.holds g).sat (σ.push (t := .val p) b) ρ := by
  constructor
  · intro h
    obtain ⟨w, hw, h⟩ := eval_ite.1 h
    obtain ⟨a, ha, hd, h'⟩ := eval_all.1 hw
    cases w
    · have hg : ∀ b, (d.elems a).Mem b → ∃ c : Bool, g.eval ρ (σ.push (t := .val p) b) = some c :=
        fun b hb => let ⟨_, e⟩ := Option.isSome_iff_exists.1 (hd b hb)
          let ⟨c, hc, _⟩ := eval_ite.1 e
          ⟨c, hc⟩
      refine ⟨a, ha, fun b hb => sat_wd.2 (hg b hb), Classical.byContradiction fun hn => ?_⟩
      refine Bool.eq_false_iff.1 h' (MSet.all_iff.2 fun b hb => ?_)
      obtain ⟨c, hc⟩ := hg b hb
      cases c
      · exact isTrue_iff.2 (eval_not hc)
      · exact absurd ⟨b, hb, hc⟩ hn
    · cases h
  · rintro ⟨a, ha, hd, b, hb, h⟩
    refine eval_not (a := false) (eval_all.2 ⟨a, ha, fun c hc => ?_, Bool.eq_false_iff.2 fun e => ?_⟩)
    · obtain ⟨w, hw⟩ := sat_wd.1 (hd c hc)
      exact Option.isSome_iff_exists.2 ⟨_, eval_not hw⟩
    · cases (eval_not h).symm.trans (isTrue_iff.1 (MSet.all_iff.1 e b hb))

/-- `let t in φ` asks for `t` to be defined.
Mutants: `CFml.sat` of `letL` holds where `t` is not, as an implication or a `∀`. -/
theorem letL_undefined {s : CSrt} {t : CTm C Γ Δ s} {φ : CFml C Γ (s :: Δ)}
    (h : t.eval ρ σ = none) : ¬ (CFml.letL t φ).sat σ ρ :=
  fun ⟨_, e, _⟩ => nomatch h.symm.trans e

/-- After `revert();` the box holds and the diamond does not.
Mutants: `CFml.sat` reads both modalities as one of them, or as `∀ o, run = .ok o → …`. -/
theorem modal_revert (m : Modality) (φ : CFml C Γ Δ) :
    (CFml.modal m (.cons .revert .nil) φ).sat σ ρ ↔ m = .box := by
  have e : Prog.run σ (.cons .revert .nil : Prog C Γ Γ) = .error .revert := rfl
  rw [CFml.sat, Modality.afterRunTR.eq_def, e]
  cases m <;> simp [Modality.onTHalt]

/-- A term that is defined in no state rewrites to any term.
Mutant: `TRule a b` is `a.eval = b.eval`. -/
theorem trule_undefined {s : CSrt} {a b : CTm C Γ Δ s}
    (h : ∀ (σ : State C Γ) (ρ : CEnv Δ), a.eval ρ σ = none) : TRule a b :=
  fun σ ρ _ e => nomatch (h σ ρ).symm.trans e

/-- A formula rule reads both ways.  Mutant: `FRule φ ψ` is `φ → ψ`. -/
theorem frule_symm {φ ψ : CFml C Γ Δ} (h : FRule φ ψ) : FRule ψ φ := fun σ ρ => (h σ ρ).symm

/-- info: 'Solidity.Examples.MutationKills.SpecCollections.update_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms update_get
/-- info: 'Solidity.Examples.MutationKills.SpecCollections.seq_filter_sublist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms seq_filter_sublist
/-- info: 'Solidity.Examples.MutationKills.SpecCollections.map_filter_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms map_filter_get
/-- info: 'Solidity.Examples.MutationKills.SpecCollections.seq_image_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms seq_image_cons
/-- info: 'Solidity.Examples.MutationKills.SpecCollections.toInt_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms toInt_int
/-- info: 'Solidity.Examples.MutationKills.SpecCollections.subset_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms subset_iff
/-- info: 'Solidity.Examples.MutationKills.SpecCollections.mapOverride_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mapOverride_get
/-- info: 'Solidity.Examples.MutationKills.SpecCollections.mapUpdate_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mapUpdate_get
/-- info: 'Solidity.Examples.MutationKills.SpecCollections.msetUpd_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms msetUpd_count
/-- info: 'Solidity.Examples.MutationKills.SpecCollections.total_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms total_iff
/-- info: 'Solidity.Examples.MutationKills.SpecCollections.scalar_undefined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms scalar_undefined
/-- info: 'Solidity.Examples.MutationKills.SpecCollections.storSeqV_dyn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms storSeqV_dyn
/-- info: 'Solidity.Examples.MutationKills.SpecCollections.storSeqV_fixed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms storSeqV_fixed
/-- info: 'Solidity.Examples.MutationKills.SpecCollections.storSeqV_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms storSeqV_none
/-- info: 'Solidity.Examples.MutationKills.SpecCollections.storSeq_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms storSeq_eval
/-- info: 'Solidity.Examples.MutationKills.SpecCollections.memSeqV_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms memSeqV_none
/-- info: 'Solidity.Examples.MutationKills.SpecCollections.memSeq_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms memSeq_eval
/-- info: 'Solidity.Examples.MutationKills.SpecCollections.wk_binders' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms wk_binders
/-- info: 'Solidity.Examples.MutationKills.SpecCollections.ren_binders' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms ren_binders
/-- info: 'Solidity.Examples.MutationKills.SpecCollections.eval_seqLit_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms eval_seqLit_cons
/-- info: 'Solidity.Examples.MutationKills.SpecCollections.holds_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms holds_ex
/-- info: 'Solidity.Examples.MutationKills.SpecCollections.letL_undefined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms letL_undefined
/-- info: 'Solidity.Examples.MutationKills.SpecCollections.modal_revert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms modal_revert
/-- info: 'Solidity.Examples.MutationKills.SpecCollections.trule_undefined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms trule_undefined
/-- info: 'Solidity.Examples.MutationKills.SpecCollections.frule_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms frule_symm

end Solidity.Examples.MutationKills.SpecCollections
