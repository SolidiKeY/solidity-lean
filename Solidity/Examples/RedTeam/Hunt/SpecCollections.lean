import Solidity.Calculus.SpecCollections.Definedness
import Solidity.Examples.SpecCollections.Print
import Solidity.Examples.SpecCollections.Term
import Solidity.Syntax.Splice

/-!
# Hunt: specification collections

Attacks on `Solidity/Calculus/SpecCollections/`.

**Defects**, all in what `Print.lean` prints:

* `BinderNames`: a binder named `true`, `false` or `seqEmpty` prints its variable as the constant.
  `falsum_binder`: a false formula whose text reads as a true one.
* `LocalNames`: a symbol, a constant or a position is printed by the last component of its name,
  and a term variable by its name, so one named `add`, `true` or `here` prints as the notation's own.
  `own_add`: a closed false formula whose text reads as a true one; `true_variable` and
  `here_variable`: formulas that fail for some value of the variable, whose texts hold.
* `Labels`: a binder's name with `»` in it is printed raw and can close the binder
  (`injected_label`: a false formula whose text reads as a true one).  A dotted or a computed name
  reads back as another; that alone changes no value of a filter (`label_unread`).
* `Unreadable`: texts that do not parse or elaborate.

**Refuted**, by the theorems of each: `Range`, `Undefined`, `Empty`, `Duplicates`, `Order`,
`Rewriting`.  Two boundaries are pinned there, both as documented: the formula `!φ` holds where the
condition `φ` is undefined (`Undefined.bang`), and a term rule can make an undefined condition true
(`Rewriting.undefined_made_true`).  A negative multiplicity and a view that names no array are
undefined in `Examples/SpecCollections/Definedness.lean` and `Term.lean`.
-/

namespace Solidity.HuntSpecCollections

open Solidity.SpecCollections
open Examples.SpecCollections.Term (lit val list xs)
open Examples.SpecCollections.Symbols (Arrays)

variable {C : Contract} {Γ : Ctx} {Δ : List CSrt} {σ : State C Γ} {ρ : CEnv Δ} {p q k : PrimTy}
  {r r' : CSrt}

/-! ## Out-of-range access -/

namespace Range
variable {s : CTm C Γ Δ (.seq p)} {i j : CTm C Γ Δ .int} {l : List p.Denote} {n m : Int}

/-- A lookup below `0`, at the length or past it has no value. -/
theorem get_out (hs : s.eval ρ σ = some l) (hi : i.eval ρ σ = some n) (h : n < 0 ∨ l.length ≤ n) :
    (dl{cterm s[i]}).eval ρ σ = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun v e => ?_
  obtain ⟨l', hl, n', hn, h0, e⟩ := eval_get.1 e
  cases hs.symm.trans hl; cases hi.symm.trans hn
  have := (List.getElem?_eq_some_iff.1 e).1
  omega

/-- An update there is not ignored: it has no value either. -/
theorem upd_out (x : CTm C Γ Δ (.val p)) (hs : s.eval ρ σ = some l) (hi : i.eval ρ σ = some n)
    (h : n < 0 ∨ l.length ≤ n) : (dl{cterm s[i := x]}).eval ρ σ = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun v e => ?_
  obtain ⟨l', hl, n', hn, _, _, h', _⟩ := eval_upd.1 e
  cases hs.symm.trans hl; cases hi.symm.trans hn
  omega

/-- A slice is not cut to the sequence, nor empty where its bounds are out of order. -/
theorem slice_out (hs : s.eval ρ σ = some l) (hi : i.eval ρ σ = some n) (hj : j.eval ρ σ = some m)
    (h : n < 0 ∨ m < n ∨ l.length < m) : (dl{cterm s[i .. j]}).eval ρ σ = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun v e => ?_
  obtain ⟨l', hl, n', hn, m', hm, h', _⟩ := eval_slice.1 e
  cases hs.symm.trans hl; cases hi.symm.trans hn; cases hj.symm.trans hm
  omega

/-- At the length: the slice is empty, the lookup has no value. -/
theorem at_length (hs : s.eval ρ σ = some l) :
    (dl{cterm s[|s| .. |s|]}).eval ρ σ = some [] ∧ (dl{cterm s[|s|]}).eval ρ σ = none := by
  have hn : (dl{cterm |s|}).eval ρ σ = some (l.length : Int) := eval_len.2 ⟨l, hs, rfl⟩
  exact ⟨eval_slice.2 ⟨l, hs, _, hn, _, hn, by omega, by simp⟩, get_out hs hn (.inr (Int.le_refl _))⟩

/-- A removed key has no value. -/
theorem removed_key (f : CTm C Γ Δ (.map k p)) (key : CTm C Γ Δ (.val k)) :
    (dl{cterm mapGet(mapRemove(f, key), key)}).eval ρ σ = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun v e => ?_
  obtain ⟨g, hg, a, ha, e⟩ := eval_app2.1 e
  obtain ⟨_, _, b, hb, hg⟩ := eval_app2.1 hg
  cases ha.symm.trans hb; cases hg
  exact nomatch (if_pos rfl : (if a = a then none else _) = none).symm.trans e
end Range

/-! ## Undefined terms and default values -/

namespace Undefined
/-- An undefined condition does not hold, nor its negation, nor its equality with itself. -/
theorem no_claim {c : CTm C Γ Δ (.val .bool)} (h : c.eval ρ σ = none) :
    ¬ (dl{cfml c}).sat σ ρ ∧ ¬ (dl{cfml ¬c}).sat σ ρ ∧ ¬ (dl{cfml c == c}).sat σ ρ := by
  refine ⟨fun e => (nomatch h.symm.trans e), fun e => ?_, fun e => ?_⟩
  · obtain ⟨_, hb, _⟩ := eval_ite.1 e
    cases h.symm.trans hb
  · obtain ⟨_, hv, _⟩ := sat_eq.1 e
    cases h.symm.trans hv

/-- **Boundary.** The formula `!c` says less than the condition `¬c`: it holds as well where `c`
is undefined, so a specification that means `¬c` needs `wd(c)` beside it. -/
theorem bang (c : CTm C Γ Δ (.val .bool)) :
    (dl{cfml !(c)}).sat σ ρ ↔ (dl{cfml ¬c}).sat σ ρ ∨ ¬ (dl{cfml wd(c)}).sat σ ρ := by
  show ¬ (c.eval ρ σ = some (true : Bool)) ↔ (CTm.eval ρ σ (.not c) = some (true : Bool)) ∨
    ¬ (c.eval ρ σ).isSome = true
  cases h : c.eval ρ σ with
  | none => simp
  | some b => rw [eval_not (a := b) h]; cases (b : Bool) <;> simp <;> decide

/-- The value of an image does not depend on the default that `CTm.eval` uses: an element of the
image is the body's own value at an element of the domain. -/
theorem image_mem {d : Img r p r' q} {x : Var} {S : CTm C Γ Δ r} {t : CTm C (.val p :: Γ) Δ (.val q)}
    {v : r'.Den} {a : r.Den} (hS : S.eval ρ σ = some a) (h : (CTm.image d x S t).eval ρ σ = some v)
    (c : q.Denote) : (d.cod.elems v).Mem c ↔
      ∃ b, (d.dom.elems a).Mem b ∧ t.eval ρ (σ.push (t := .val p) b) = some c := by
  obtain ⟨a', ha, hd, rfl⟩ := eval_image.1 h
  cases hS.symm.trans ha
  have e : (d.cod.elems (d.apply (fun b => (t.eval ρ (σ.push (t := .val p) b)).getD (PrimTy.dflt q)) a)).Mem c ↔
      ∃ b, (d.dom.elems a).Mem b ∧
        (t.eval ρ (σ.push (t := .val p) b)).getD (PrimTy.dflt q) = c := by
    cases d with
    | set => exact FSet.mem_image
    | seq => exact List.mem_map
    | mset => exact MSet.mem_map
  refine e.trans (exists_congr fun b => and_congr_right fun hb => ?_)
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hd b hb)
  simp [hw]

/-- Nor does it reach a map comprehension, on the domain or off it. -/
theorem mapForeach_get {x : Var} {S : CTm C Γ Δ (.set k)} {t : CTm C (.val k :: Γ) Δ (.val q)}
    {a : FSet k.Denote} {f : FMap k.Denote q.Denote} (hS : S.eval ρ σ = some a)
    (h : (CTm.mapForeach x S t).eval ρ σ = some f) (b : k.Denote) (c : q.Denote) :
    f.get? b = some c ↔ a.Mem b ∧ t.eval ρ (σ.push (t := .val k) b) = some c := by
  obtain ⟨a', ha, hd, rfl⟩ := eval_mapForeach.1 h
  cases hS.symm.trans ha
  show (if a.Mem b then some _ else none) = some c ↔ _
  by_cases hb : a.Mem b
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hd b hb)
    simp [hb, hw]
  · simp [hb]

variable {d : Dom r p} {x : Var} {S : CTm C Γ Δ r} {g : CTm C (.val p :: Γ) Δ (.val .bool)}
  {a : r.Den}

/-- `∀ x ∈ S. g` holds only where `g` is defined and holds at every element. -/
theorem holds_all (hS : S.eval ρ σ = some a) : (dl{cfml (∀ ‹x› ∈[d] S, g)}).sat σ ρ ↔
    ∀ b, (d.elems a).Mem b → (CFml.holds g).sat (σ.push (t := .val p) b) ρ := by
  refine eval_all.trans ⟨?_, fun h => ⟨a, hS, fun b hb => Option.isSome_iff_exists.2 ⟨_, h b hb⟩,
    MSet.all_iff.2 fun b hb => isTrue_iff.2 (h b hb)⟩⟩
  rintro ⟨a', ha, -, h⟩ b hb
  cases hS.symm.trans ha
  exact isTrue_iff.1 (MSet.all_iff.1 h b hb)

/-- `∃ x ∈ S. g`, read as `¬∀ x ∈ S. ¬g`, has a witness at which `g` is defined and holds. -/
theorem holds_ex (hS : S.eval ρ σ = some a) (h : (dl{cfml (∃ ‹x› ∈[d] S, g)}).sat σ ρ) :
    ∃ b, (d.elems a).Mem b ∧ (CFml.holds g).sat (σ.push (t := .val p) b) ρ := by
  obtain ⟨b, hb, e⟩ := eval_ite.1 h
  cases b with
  | true => cases e
  | false =>
    obtain ⟨a', ha, hd, e⟩ := eval_all.1 hb
    cases hS.symm.trans ha
    refine Classical.byContradiction fun hn =>
      Bool.false_ne_true (e.symm.trans (MSet.all_iff.2 fun b hb => isTrue_iff.2 ?_))
    obtain ⟨_, hc⟩ := Option.isSome_iff_exists.1 (hd b hb)
    obtain ⟨c, hc, _⟩ := eval_ite.1 hc
    cases c with
    | true => exact absurd ⟨b, hb, hc⟩ hn
    | false => exact eval_not hc
end Undefined

/-! ## Empty collections -/

namespace Empty
/-- Over a collection without elements `∀` holds and `∃` does not, whatever the body. -/
theorem quantifiers {d : Dom r p} {x : Var} {S : CTm C Γ Δ r} {a : r.Den}
    (g : CTm C (.val p :: Γ) Δ (.val .bool)) (hS : S.eval ρ σ = some a)
    (h : ∀ b, ¬ (d.elems a).Mem b) :
    (dl{cfml (∀ ‹x› ∈[d] S, g)}).sat σ ρ ∧ ¬ (dl{cfml (∃ ‹x› ∈[d] S, g)}).sat σ ρ :=
  ⟨(Undefined.holds_all hS).2 fun b hb => absurd hb (h b),
    fun e => let ⟨b, hb, _⟩ := Undefined.holds_ex hS e; h b hb⟩

/-- An undefined domain is not an empty one: `∀` over it does not hold. -/
theorem undefined_domain {d : Dom r p} {x : Var} {S : CTm C Γ Δ r}
    (g : CTm C (.val p :: Γ) Δ (.val .bool)) (hS : S.eval ρ σ = none) :
    ¬ (dl{cfml (∀ ‹x› ∈[d] S, g)}).sat σ ρ := fun h => by
  obtain ⟨_, ha, _⟩ := eval_all.1 h
  cases hS.symm.trans ha

/-- `xs` is empty: its first element has no value, its empty slice has one. -/
theorem ground : val dl{cterm |xs|} = some (0 : Int) ∧ val dl{cterm xs[0]} = none ∧
    val dl{cterm xs[0 .. 0]} = some [] ∧ val dl{cterm xs[0 .. 1]} = none ∧
    val dl{cterm ‹lit 0› ∈ xs} = some false ∧ val dl{cterm xs[0] ∈ xs} = none ∧
    val dl{cterm {x ∈ xs ↦ ‹xs›[0]}} = some [] := by decide +kernel
end Empty

/-! ## Duplicate elements -/

namespace Duplicates
variable (s t : CTm C Γ Δ (.seq p))

/-- A set forgets in which order its elements were given. -/
theorem set_order : dl{cterm set(s ++ t) ⇝ set(t ++ s)} := by
  intro σ ρ x
  coll_cases s, t
  exact fun h => h ▸ congrArg some (FSet.ext fun a => by
    show FSet.Mem a (.ofList (_ ++ _)) ↔ FSet.Mem a (.ofList (_ ++ _))
    simp only [FSet.mem_ofList, List.mem_append, or_comm])

/-- A set counts an element once, a multiset as often as it occurs; an image
that maps two elements to one keeps both of a sequence, one of a set; a sequence has an order. -/
theorem ground :
    val dl{cterm |set([‹lit 1›] ++ [‹lit 1›])|} = some (1 : Int) ∧
    val dl{cterm |multiset([‹lit 1›] ++ [‹lit 1›])|} = some (2 : Int) ∧
    val dl{cterm |{x ∈[.seq] list ↦ true}|} = some (3 : Int) ∧
    val dl{cterm |{x ∈[.set] set(list) ↦ true}|} = some (1 : Int) ∧
    val dl{cterm |{x ∈[.mset] multiset(list) ↦ true}|} = some (3 : Int) ∧
    val dl{cterm ([‹lit 1›] ++ [‹lit 2›]) == ([‹lit 2›] ++ [‹lit 1›])} = some false := by
  decide +kernel
end Duplicates

/-! ## Update order -/

namespace Order
variable (s : CTm C Γ Δ (.seq p)) (i : CTm C Γ Δ .int) (f : CTm C Γ Δ (.map k p))
  (v w : CTm C Γ Δ (.val p)) (key : CTm C Γ Δ (.val k))

/-- The last update of an index wins, and that of a key. -/
theorem seq_last : dl{cterm s[i := v][i := w] ⇝ s[i := w]} := by
  intro σ ρ x h
  obtain ⟨l', hl', n, hn, b, hb, hr, rfl⟩ := eval_upd.1 h
  obtain ⟨l, hl, n', hn', a, ha, hr', rfl⟩ := eval_upd.1 hl'
  cases hn.symm.trans hn'
  exact eval_upd.2 ⟨l, hl, n, hn, b, hb, hr', List.set_set ..⟩

theorem map_last : dl{cterm mapUpdate(mapUpdate(f, key, v), key, w) ⇝ mapUpdate(f, key, w)} := by
  intro σ ρ x
  coll_cases f, key, v, w
  exact fun h => h ▸ congrArg some (FMap.ext fun a => by simp only [FMap.update]; split <;> rfl)

/-- The later update and the right operand of an override win; the other order differs. -/
theorem ground : let a := dl{cterm mapUpdate(mapEmpty, ‹lit 1›, true)}
    let b := dl{cterm mapUpdate(mapEmpty, ‹lit 1›, false)}
    val dl{cterm mapGet(mapOverride(a, b), ‹lit 1›)} = some false ∧
    val dl{cterm mapGet(mapOverride(b, a), ‹lit 1›)} = some true ∧
    val dl{cterm count(msetUpdate(msetUpdate(multiset(list), ‹lit 1›, 5), ‹lit 1›, 0), ‹lit 1›)} =
      some (0 : Int) := by decide +kernel

/-- A push to `xs`. -/
def push : Prog Arrays [] [] := sol[Arrays]{ xs.push(1); }

/-- A named collection keeps the value it had before the program; the view of the array does not. -/
theorem named_before : (dl{cfml (let % := xs; (⟨[push]⟩[.diamond] |%0| == 0 & |xs| == 1))}).sat
    (Δ := []) Examples.SpecCollections.Term.σ () := by
  refine ⟨.nil, (by decide +kernel : val xs = some []), ?_⟩
  have h : (match Prog.run Examples.SpecCollections.Term.σ push with
    | .ok o => (xs.eval (Δ := []) () o.st).map List.length == some 1
    | .error _ => false) = true := by decide +kernel
  show Modality.diamond.afterRunTR _ (Prog.run _ push)
  revert h
  cases Prog.run Examples.SpecCollections.Term.σ push with
  | error e => exact nofun
  | ok o =>
    intro h
    obtain ⟨l, hl, h⟩ := Option.map_eq_some_iff.1 (eq_of_beq h)
    have h₁ : (dl{cterm |xs|}).eval (Δ := [.seq .uint]) (.nil, ()) o.st = some (1 : Int) :=
      eval_len.2 ⟨l, hl, congrArg Int.ofNat h⟩
    exact ⟨⟨rfl, sat_eq.2 ⟨_, h₁, rfl⟩⟩, nofun⟩
end Order

/-! ## Term rules, applied inside a term

`TRule a b` says nothing where `a` is undefined.  Rewriting an operand by a rule is a rule
again, under every symbol, conditional and binder. -/

namespace Rewriting
theorem app1 (o : COp1 r r') {x x' : CTm C Γ Δ r} (h : TRule x x') : TRule (.app1 o x) (.app1 o x') :=
  fun _ _ _ e => let ⟨a, ha, e⟩ := eval_app1.1 e; eval_app1.2 ⟨a, h _ _ _ ha, e⟩

theorem app2 {a b : CSrt} (o : COp2 a b r) {x x' : CTm C Γ Δ a} {y y' : CTm C Γ Δ b}
    (hx : TRule x x') (hy : TRule y y') : TRule (.app2 o x y) (.app2 o x' y') :=
  fun _ _ _ e => let ⟨a, ha, b, hb, e⟩ := eval_app2.1 e
    eval_app2.2 ⟨a, hx _ _ _ ha, b, hy _ _ _ hb, e⟩

theorem app3 {a b c : CSrt} (o : COp3 a b c r) {x x' : CTm C Γ Δ a} {y y' : CTm C Γ Δ b}
    {z z' : CTm C Γ Δ c} (hx : TRule x x') (hy : TRule y y') (hz : TRule z z') :
    TRule (.app3 o x y z) (.app3 o x' y' z') :=
  fun _ _ _ e => let ⟨a, ha, b, hb, c, hc, e⟩ := eval_app3.1 e
    eval_app3.2 ⟨a, hx _ _ _ ha, b, hy _ _ _ hb, c, hz _ _ _ hc, e⟩

theorem ite {c c' : CTm C Γ Δ (.val .bool)} {x x' y y' : CTm C Γ Δ r} (hc : TRule c c')
    (hx : TRule x x') (hy : TRule y y') : TRule (.ite c x y) (.ite c' x' y') := fun _ _ _ e => by
  obtain ⟨b, hb, e⟩ := eval_ite.1 e
  refine eval_ite.2 ⟨b, hc _ _ _ hb, ?_⟩
  cases b
  · exact hy _ _ _ e
  · exact hx _ _ _ e

/-- A body read on elements where it is defined is read as the body it is rewritten to. -/
theorem onElems_mono {α : Type} {M : MSet p.Denote} {f f' : p.Denote → Option q.Denote} {u u' v : α}
    (h : ∀ b w, f b = some w → f' b = some w) (hu : (∀ b, M.Mem b → f b = f' b) → u = u')
    (e : onElems M f u = some v) : onElems M f' u' = some v := by
  obtain ⟨hd, rfl⟩ := onElems_eq.1 e
  have h' : ∀ b, M.Mem b → f b = f' b := fun b hb =>
    let ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hd b hb); hw.trans (h b w hw).symm
  exact onElems_eq.2 ⟨fun b hb => h' b hb ▸ hd b hb, (hu h').symm⟩

variable {S S' : CTm C Γ Δ r} (x : Var)

theorem filter (d : Dom r p) {g g' : CTm C (.val p :: Γ) Δ (.val .bool)} (hS : TRule S S')
    (hg : TRule g g') : TRule (.filter d x S g) (.filter d x S' g') := fun σ ρ v e => by
  obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
  refine Option.bind_eq_some_iff.2 ⟨a, hS _ _ _ ha, onElems_mono (fun b w => hg _ _ w) (fun h => ?_) e⟩
  cases d with
  | set => exact FSet.val_inj (MSet.filter_congr fun b hb => congrArg SpecCollections.isTrue (h b hb))
  | seq => exact List.filter_congr fun b hb => congrArg SpecCollections.isTrue (h b hb)
  | mset => exact MSet.filter_congr fun b hb => congrArg SpecCollections.isTrue (h b hb)
  | map =>
    refine FMap.ext fun b => ?_
    by_cases hb : a.dom.Mem b
    · simp only [Dom.filter, FMap.filter, h b hb]
    · have : a.get? b = none := Option.not_isSome_iff_eq_none.1 (mt (a.isSome_iff b).1 hb)
      simp only [Dom.filter, FMap.filter, this, ite_self]

theorem all (d : Dom r p) {g g' : CTm C (.val p :: Γ) Δ (.val .bool)} (hS : TRule S S')
    (hg : TRule g g') : TRule (.all d x S g) (.all d x S' g') := fun σ ρ v e => by
  obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
  refine Option.bind_eq_some_iff.2 ⟨a, hS _ _ _ ha, onElems_mono (fun b w => hg _ _ w) (fun h => ?_) e⟩
  exact Bool.eq_iff_iff.2 (MSet.all_iff.trans (Iff.trans
    (forall_congr' fun b => imp_congr_right fun hb => by simp only [h b hb]) MSet.all_iff.symm))

theorem image (d : Img r p r' q) {t t' : CTm C (.val p :: Γ) Δ (.val q)} (hS : TRule S S')
    (ht : TRule t t') : TRule (.image d x S t) (.image d x S' t') := fun σ ρ v e => by
  obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
  refine Option.bind_eq_some_iff.2 ⟨a, hS _ _ _ ha, onElems_mono (fun b w => ht _ _ w) (fun h => ?_) e⟩
  have hl : ∀ l : List p.Denote, (∀ b ∈ l, (d.dom.elems a).Mem b) → l.map _ = l.map _ :=
    fun l hl => List.map_congr_left fun b hb => congrArg (Option.getD · (PrimTy.dflt q)) (h b (hl b hb))
  have hm : ∀ M : MSet p.Denote, (∀ b, M.Mem b → (d.dom.elems a).Mem b) → M.map _ = M.map _ :=
    fun M => M.ind (p := fun M => (∀ b, M.Mem b → (d.dom.elems a).Mem b) → M.map _ = M.map _)
      fun l h' => congrArg MSet.ofList (hl l h')
  cases d with
  | set => exact congrArg FSet.ofMSet (hm _ fun _ => id)
  | seq => exact hl _ fun _ => id
  | mset => exact hm _ fun _ => id

theorem mapForeach {S S' : CTm C Γ Δ (.set k)} {t t' : CTm C (.val k :: Γ) Δ (.val q)}
    (hS : TRule S S') (ht : TRule t t') : TRule (.mapForeach x S t) (.mapForeach x S' t') :=
  fun σ ρ v e => by
  obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
  refine Option.bind_eq_some_iff.2 ⟨a, hS _ _ _ ha, onElems_mono (fun b w => ht _ _ w) (fun h => ?_) e⟩
  refine FMap.ext fun b => ?_
  show (if FSet.Mem b a then _ else _) = if FSet.Mem b a then _ else _
  split
  · rename_i hb; simp only [h b hb]
  · rfl

/-- **Boundary.** A term rule takes the undefined `c`, `xs[0] == xs[0]`, to `true`, and so changes
whether `c`, `!(c)` and `wd(c)` hold: `TRule.holds` asks for `wd(c)`. -/
theorem undefined_made_true : let c : CTm Arrays [] [] (.val .bool) := dl{cterm xs[0] == xs[0]}
    let σ := Examples.SpecCollections.Term.σ
    TRule c .tt ∧ (¬ (dl{cfml c}).sat σ () ∧ (dl{cfml !(c)}).sat σ () ∧ ¬ (dl{cfml wd(c)}).sat σ ()) ∧
      (dl{cfml true} : CFml Arrays [] []).sat σ () ∧
      ¬ (dl{cfml !(true)} : CFml Arrays [] []).sat σ () ∧
      (dl{cfml wd(true)} : CFml Arrays [] []).sat σ () := by
  have e : val dl{cterm xs[0] == xs[0]} = none := by decide +kernel
  refine ⟨fun σ ρ v h => ?_, ⟨(Undefined.no_claim e).1, (Undefined.no_claim e).1, fun h => ?_⟩,
    rfl, fun h => h rfl, rfl⟩
  · obtain ⟨a, ha, b, hb, h⟩ := eval_app2.1 h
    cases ha.symm.trans hb
    exact (congrArg some (decide_eq_true (rfl : a = a)).symm).trans h
  · obtain ⟨_, h⟩ := sat_wd.1 h
    cases e.symm.trans h
end Rewriting

/-! ## Printed text

`#reads_back t as "…"` checks the text `t` prints as, and that it reads as `t`; `#misreads` checks
the text, and that `#reads_back` refuses it: it is another term's, or none's.  The theorems give
the term and its text different meanings. -/

/-- `t` prints as the text, which reads as another term or as none, or does not parse (`unparsable`). -/
syntax "#misreads " term:max (" : " term)? " as " str (&" unparsable")? : command

open Lean Elab Command in
elab_rules : command
  | `(#misreads $t:term $[: $ty]? as $text $[unparsable%$u]?) => do
    let before ← modifyGet fun st => (st.messages, { st with messages := {} })
    elabCommand (← `(#reads_back $t $[: $ty]? as $text))
    let said ← modifyGet fun st => (st.messages, { st with messages := before })
    let said := "\n".intercalate (← said.toList.mapM (·.data.toString))
    let want := text.getString ++ if u.isSome then "\ndoes not parse" else "\nreads back as another term"
    unless (said.splitOn want).length == 2 do throwError "{said}"

namespace BinderNames
variable (B : CTm C Γ Δ (.set .bool)) (S : CTm C Γ Δ (.set p))

#misreads dl{cterm {true ∈ B | #0}} as "dl{cterm {true ∈ B | true}}"
#misreads dl{cterm {false ∈ B ↦ #0}} as "dl{cterm {false ∈ B ↦ false}}"
#misreads dl{cterm {seqEmpty ∈ S | #0 == #0}} as "dl{cterm {seqEmpty ∈ S | seqEmpty == seqEmpty}}"
#misreads dl{cfml (∀ true : .bool; #0)} : (CFml C Γ Δ) as "dl{cfml (∀ true : PrimTy.bool; true)}"

/-- **Defect.** "Every Boolean is true" fails; the text it prints as holds in every state. -/
theorem falsum_binder : ¬ (dl{cfml (∀ true : .bool; #0)}).sat σ ρ ∧
    (dl{cfml (∀ true : PrimTy.bool; true)}).sat σ ρ := ⟨fun h => (nomatch h false), fun _ => rfl⟩

/-! Refuted for `tm`, `count` and `set`, which the notation reads only before a bracket. -/

#reads_back dl{cterm {tm ∈ S | #0 == #0}} as "dl{cterm {tm ∈ S | tm == tm}}"
#reads_back dl{cterm {count ∈ S | count == #0}} as "dl{cterm {count ∈ S | count == count}}"
#reads_back dl{cterm {set ∈ S | set ∈ set(‹S.up›)}}
/-! Refuted for a name bound twice, in the body or in an inner domain. -/
#reads_back dl{cterm {y ∈ S | (∀ y ∈ ‹S.up›, #1 == y)}}
#reads_back dl{cterm {y ∈ S | (∀ z ∈ {y ∈ ‹S.up› | #1 == y}, #1 == z)}}
  as "dl{cterm {y ∈ S | (∀ z ∈ {y ∈ ‹S.up› | #1 == y}, y == z)}}"
end BinderNames

namespace LocalNames

set_option linter.constructorNameAsVariable false

section Pins
variable (true : CTm C Γ Δ (.val .bool)) (seqEmpty : CTm C Γ Δ (.seq p)) (here : CIdx [.int, .int] .int)

/-- A symbol that is not the notation's `+`. -/
def Own.add : COp2 .int .int .int := .sub

#misreads (CFml.holds (.app2 .eq (.app2 Own.add dl{cterm 1} dl{cterm 1}) dl{cterm 2})) : (CFml C Γ Δ)
  as "dl{cfml (1 + 1) == 2}"
#misreads dl{cfml ‹true›} as "dl{cfml true}"
#misreads dl{cterm |‹seqEmpty›|} as "dl{cterm |seqEmpty|}"
#misreads dl{cfml ‹.lvar here› == 0} : (CFml C Γ [.int, .int]) as "dl{cfml %0 == 0}"
end Pins

/-- **Defect.** `1 - 1 == 2`, `-` written `Own.add`, fails; the text it prints as holds. -/
theorem own_add :
    ¬ (CFml.holds (.app2 .eq (.app2 Own.add dl{cterm 1} dl{cterm 1}) dl{cterm 2})).sat σ ρ ∧
      (dl{cfml (1 + 1) == 2}).sat σ ρ :=
  ⟨fun h => (nomatch (Option.some.inj h : false = true)), rfl⟩

/-- **Defect.** A condition named `true` prints as the constant, and need not hold. -/
theorem true_variable : (∃ true : CTm C Γ Δ (.val .bool), ¬ (dl{cfml ‹true›}).sat σ ρ) ∧
    (dl{cfml true}).sat σ ρ := ⟨⟨.ff, fun h => (nomatch h)⟩, rfl⟩

/-- **Defect.** A position named `here` prints as `0`, and may be `1`. -/
theorem here_variable : let ρ : CEnv [.int, .int] := ((0 : Int), (1 : Int), ())
    (∃ here : CIdx [.int, .int] .int, ¬ (dl{cfml ‹.lvar here› == 0}).sat σ ρ) ∧
      (dl{cfml %0 == 0}).sat σ ρ :=
  ⟨⟨.there .here, fun h => (nomatch (Option.some.inj h : false = true))⟩, rfl⟩

/-- Two domains of one sort and element type are equal: one dropped from the text for its name is
not read as a different one. -/
theorem dom_unique (d d' : Dom r p) : d = d' := by cases d <;> cases d' <;> rfl
end LocalNames

namespace Labels
variable (S : CTm C Γ Δ (.set p)) (mk : String → Var)

#misreads dl{cterm {a.b ∈ S | true}} as "dl{cterm {«a.b» ∈ S | true}}"
#misreads dl{cterm {‹mk "x"› ∈ S | true}} as "dl{cterm {x ∈ S | true}}"

#misreads dl{cfml |{‹.user "«x» ∈ set([true]) | true} ∪ {y"› ∈ set([true]) | false}| == 1} : (CFml C Γ Δ)
  as "dl{cfml |{«x» ∈ set([true]) | true} ∪ {y ∈ set([true]) | false}| == 1}"

/-- **Defect.** A name with `»` in it closes its own binder: an empty filter prints as a union
that has an element. -/
theorem injected_label :
    ¬ (dl{cfml |{‹.user "«x» ∈ set([true]) | true} ∪ {y"› ∈ set([true]) | false}| == 1}).sat σ ρ ∧
      (dl{cfml |{«x» ∈ set([true]) | true} ∪ {y ∈ set([true]) | false}| == 1}).sat σ ρ :=
  ⟨fun h => (nomatch (Option.some.inj h : false = true)), rfl⟩

/-- The name of a filter's binder is not read. -/
theorem label_unread (x y : Var) (d : Dom r p) (S : CTm C Γ Δ r)
    (g : CTm C (.val p :: Γ) Δ (.val .bool)) :
    (dl{cterm {‹x› ∈[d] S | g}}).eval ρ σ = (dl{cterm {‹y› ∈[d] S | g}}).eval ρ σ := rfl
end Labels

namespace Unreadable
variable (S : CTm C Γ Δ (.set p)) (v w : CTm C Γ Δ (.val p)) {q : CSrt} (set : Dom q p) (D : CTm C Γ Δ q)

#misreads dl{cterm v ∈ ([w])} as "dl{cterm v ∈ [w]}" unparsable
#misreads dl{cterm {x ∈ ([w]) | true}} as "dl{cterm {x ∈ [w] | true}}" unparsable
#misreads dl{cterm {‹.user "_"› ∈ S | true}} as "dl{cterm {_ ∈ S | true}}" unparsable
/-! A domain variable named as a constructor is left out; the text parses, but no domain is found. -/
#misreads dl{cterm |D|[set]} as "dl{cterm |D|}"
end Unreadable

open Lean Elab Command in
run_elab do
  let mut n := 0
  for (target, info) in (← getEnv).constants.map₂.toList do
    unless (`Solidity.HuntSpecCollections).isPrefixOf target && info matches .thmInfo _ do continue
    n := n + 1
    let dependencies ← collectAxioms target
    unless dependencies.all [``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "unexpected axioms of {target}: {dependencies}"
  unless 30 ≤ n do throwError "only {n} theorems checked"

end Solidity.HuntSpecCollections
