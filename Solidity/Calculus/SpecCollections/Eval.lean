import Solidity.Calculus.SpecCollections.Notation

/-!
# The value of a collection term, inverted

What it takes for a symbol applied to terms, a conditional or a comprehension to have a
value, and for a condition to hold: the operands have values, and the symbol answers at
them.  The symbols that build and read a sequence are stated once more at their own
types, with their ranges.
`coll_cases` splits a goal on the values of the terms it is given.
-/

namespace Solidity.SpecCollections

variable {C : Contract} {Γ : Ctx} {Δ : List CSrt} {σ : State C Γ} {ρ : CEnv Δ}

/-! ## Evaluation, inverted -/

/-- The value of a unary symbol. -/
theorem eval_app1 {a s : CSrt} {o : COp1 a s} {x : CTm C Γ Δ a} {v : s.Den} :
    (CTm.app1 o x).eval ρ σ = some v ↔ ∃ a, x.eval ρ σ = some a ∧ o.eval a = v :=
  Option.map_eq_some_iff

/-- The value of a binary symbol. -/
theorem eval_app2 {a b s : CSrt} {o : COp2 a b s} {x : CTm C Γ Δ a} {y : CTm C Γ Δ b}
    {v : s.Den} : (CTm.app2 o x y).eval ρ σ = some v ↔
      ∃ a, x.eval ρ σ = some a ∧ ∃ b, y.eval ρ σ = some b ∧ o.eval a b = some v := by
  simp only [CTm.eval, Option.bind_eq_some_iff]

/-- The value of a ternary symbol. -/
theorem eval_app3 {a b c s : CSrt} {o : COp3 a b c s} {x : CTm C Γ Δ a} {y : CTm C Γ Δ b}
    {z : CTm C Γ Δ c} {v : s.Den} : (CTm.app3 o x y z).eval ρ σ = some v ↔
      ∃ a, x.eval ρ σ = some a ∧ ∃ b, y.eval ρ σ = some b ∧ ∃ c, z.eval ρ σ = some c ∧
        o.eval a b c = some v := by
  simp only [CTm.eval, Option.bind_eq_some_iff]

/-- A conditional has the value of the operand its condition picks. -/
theorem eval_ite {s : CSrt} {c : CTm C Γ Δ (.val .bool)} {x y : CTm C Γ Δ s} {v : s.Den} :
    (CTm.ite c x y).eval ρ σ = some v ↔ ∃ b : Bool, c.eval ρ σ = some b ∧
      (bif b then x.eval ρ σ else y.eval ρ σ) = some v := by
  refine Option.bind_eq_some_iff.trans (exists_congr fun b => and_congr_right fun _ => ?_)
  cases (b : Bool) <;> exact Iff.rfl

/-- `a ∨ b` where both are defined. -/
theorem eval_or {x y : CTm C Γ Δ (.val .bool)} {v : Bool} {a b : Bool}
    (hx : x.eval ρ σ = some a) (hy : y.eval ρ σ = some b) (h : (a || b) = v) :
    (x.or y).eval ρ σ = some v := by
  subst h
  refine eval_ite.2 ⟨a, hx, ?_⟩
  cases a
  · exact hy
  · rfl

/-- `a ∧ b` where both are defined. -/
theorem eval_and {x y : CTm C Γ Δ (.val .bool)} {v : Bool} {a b : Bool}
    (hx : x.eval ρ σ = some a) (hy : y.eval ρ σ = some b) (h : (a && b) = v) :
    (x.and y).eval ρ σ = some v := by
  subst h
  refine eval_ite.2 ⟨a, hx, ?_⟩
  cases a
  · rfl
  · exact hy

/-- `¬a` where `a` is defined. -/
theorem eval_not {x : CTm C Γ Δ (.val .bool)} {a : Bool} (hx : x.eval ρ σ = some a) :
    x.not.eval ρ σ = some (!a : Bool) :=
  eval_ite.2 ⟨a, hx, by cases a <;> rfl⟩

/-- `x ∧ y` holds where both hold. -/
theorem sat_and {x y : CTm C Γ Δ (.val .bool)} : (dl{cfml x ∧ y}).sat σ ρ ↔
    (CFml.holds x).sat σ ρ ∧ (CFml.holds y).sat σ ρ := by
  refine eval_ite.trans ⟨?_, fun ⟨hx, hy⟩ => ⟨true, hx, hy⟩⟩
  rintro ⟨b, hb, h⟩
  cases b
  · cases h
  · exact ⟨hb, h⟩

/-- A value read at every element of a domain: it is there where the body is defined at each. -/
theorem onElems_eq {p q : PrimTy} {α : Type} {m : MSet p.Denote} {f : p.Denote → Option q.Denote}
    {r v : α} : onElems m f r = some v ↔ (∀ a, m.Mem a → (f a).isSome = true) ∧ r = v := by
  unfold onElems
  split <;> rename_i h <;> rw [MSet.all_iff] at h
  · exact ⟨fun e => ⟨h, Option.some.inj e⟩, fun e => congrArg some e.2⟩
  · exact ⟨fun e => (nomatch e), fun e => absurd e.1 h⟩

section Binders

variable {s s' : CSrt} {p q : PrimTy} {x : Var} {S : CTm C Γ Δ s}

/-- The value of a filter. -/
theorem eval_filter {d : Dom s p} {g : CTm C (.val p :: Γ) Δ (.val .bool)} {v : s.Den} :
    (CTm.filter d x S g).eval ρ σ = some v ↔ ∃ a, S.eval ρ σ = some a ∧
      (∀ b, (d.elems a).Mem b → (g.eval ρ (σ.push (t := .val p) b)).isSome = true) ∧
      d.filter (fun b => isTrue (g.eval ρ (σ.push (t := .val p) b))) a = v := by
  simp only [CTm.eval, Option.bind_eq_some_iff, onElems_eq]

/-- The value of an image. -/
theorem eval_image {d : Img s p s' q} {t : CTm C (.val p :: Γ) Δ (.val q)} {v : s'.Den} :
    (CTm.image d x S t).eval ρ σ = some v ↔ ∃ a, S.eval ρ σ = some a ∧
      (∀ b, (d.dom.elems a).Mem b → (t.eval ρ (σ.push (t := .val p) b)).isSome = true) ∧
      d.apply (fun b => (t.eval ρ (σ.push (t := .val p) b)).getD (PrimTy.dflt q)) a = v := by
  simp only [CTm.eval, Option.bind_eq_some_iff, onElems_eq]

/-- The value of a map comprehension. -/
theorem eval_mapForeach {k w : PrimTy} {S : CTm C Γ Δ (.set k)}
    {t : CTm C (.val k :: Γ) Δ (.val w)} {v : FMap k.Denote w.Denote} :
    (CTm.mapForeach x S t).eval ρ σ = some v ↔ ∃ a : FSet k.Denote, S.eval ρ σ = some a ∧
      (∀ b, a.Mem b → (t.eval ρ (σ.push (t := .val k) b)).isSome = true) ∧
      FMap.ofFun a (fun b => (t.eval ρ (σ.push (t := .val k) b)).getD (PrimTy.dflt w)) = v := by
  simp only [CTm.eval, Option.bind_eq_some_iff, onElems_eq]; rfl

/-- The value of a bounded quantifier. -/
theorem eval_all {d : Dom s p} {g : CTm C (.val p :: Γ) Δ (.val .bool)} {v : Bool} :
    (CTm.all d x S g).eval ρ σ = some v ↔ ∃ a, S.eval ρ σ = some a ∧
      (∀ b, (d.elems a).Mem b → (g.eval ρ (σ.push (t := .val p) b)).isSome = true) ∧
      ((d.elems a).all fun b => isTrue (g.eval ρ (σ.push (t := .val p) b))) = v := by
  simp only [CTm.eval, Option.bind_eq_some_iff, onElems_eq]

end Binders

/-- A condition's value read as a Boolean. -/
theorem isTrue_iff {o : Option PrimTy.bool.Denote} : isTrue o = true ↔ o = some (true : Bool) := by
  cases o with
  | none => simp [isTrue]
  | some b => exact (Option.some.injEq _ _).symm ▸ Iff.rfl

/-- A decided condition holds where its proposition does. -/
theorem some_decide {P : Prop} [Decidable P] : some (decide P) = some true ↔ P :=
  ⟨fun h => of_decide_eq_true (Option.some.inj h), fun h => congrArg some (decide_eq_true h)⟩

/-- A binary condition, inverted. -/
theorem sat_cond {a b : CSrt} {o : COp2 a b (.val .bool)} {P : a.Den → b.Den → Prop}
    (h : ∀ u v, o.eval u v = some (true : Bool) ↔ P u v) {x : CTm C Γ Δ a} {y : CTm C Γ Δ b} :
    (CFml.holds (.app2 o x y)).sat σ ρ ↔
      ∃ u, x.eval ρ σ = some u ∧ ∃ v, y.eval ρ σ = some v ∧ P u v :=
  eval_app2.trans (exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    and_congr_right fun _ => h _ _)

/-- A defined term has a value. -/
theorem sat_wd {s : CSrt} {t : CTm C Γ Δ s} : (CFml.wd t).sat σ ρ ↔ ∃ v, t.eval ρ σ = some v :=
  Option.isSome_iff_exists

/-- A condition of a defined collection element, `x ∈ S`. -/
theorem sat_mem {s : CSrt} {p : PrimTy} {d : Dom s p} {x : CTm C Γ Δ (.val p)}
    {S : CTm C Γ Δ s} : (dl{cfml x ∈[d] S}).sat σ ρ ↔
      ∃ a, x.eval ρ σ = some a ∧ ∃ b, S.eval ρ σ = some b ∧ (d.elems b).Mem a := by
  exact sat_cond (o := .mem d) (P := fun (u : p.Denote) v => (d.elems v).Mem u) fun _ _ => some_decide

/-! ## Comparisons, lengths and lookups -/

variable {s : CSrt}

/-- A lookup in range. -/
theorem getI_eq {α : Type} {l : List α} {i : Int} {v : α} :
    getI l i = some v ↔ 0 ≤ i ∧ l[i.toNat]? = some v := by
  unfold getI; split <;> simp [*]

/-- A lookup has a value in range only. -/
theorem getI_isSome {α : Type} {l : List α} {i : Int} :
    (∃ v, getI l i = some v) ↔ 0 ≤ i ∧ i < l.length := by
  simp only [getI_eq, exists_and_left]
  refine and_congr_right fun h => ?_
  constructor
  · rintro ⟨v, hv⟩
    have := (List.getElem?_eq_some_iff.1 hv).1
    omega
  · intro hi
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩

/-- `i <= j` holds. -/
theorem sat_le {i j : CTm C Γ Δ .int} : (dl{cfml i <= j}).sat σ ρ ↔
    ∃ a : Int, i.eval ρ σ = some a ∧ ∃ b : Int, j.eval ρ σ = some b ∧ a ≤ b :=
  sat_cond (o := .le) (P := fun (a b : Int) => a ≤ b) fun _ _ => some_decide

/-- `i < j` holds. -/
theorem sat_lt {i j : CTm C Γ Δ .int} : (dl{cfml i < j}).sat σ ρ ↔
    ∃ a : Int, i.eval ρ σ = some a ∧ ∃ b : Int, j.eval ρ σ = some b ∧ a < b :=
  sat_cond (o := .lt) (P := fun (a b : Int) => a < b) fun _ _ => some_decide

/-- `x == y` holds. -/
theorem sat_eq {x y : CTm C Γ Δ s} : (dl{cfml x == y}).sat σ ρ ↔
    ∃ a, x.eval ρ σ = some a ∧ y.eval ρ σ = some a :=
  (sat_cond (o := .eq) (P := fun a b => a = b) fun a b => by rw [COp2.eval]; exact some_decide).trans
    ⟨fun ⟨a, h, _, h', e⟩ => ⟨a, h, e ▸ h'⟩, fun ⟨a, h, h'⟩ => ⟨a, h, a, h', rfl⟩⟩

/-- The value of a length. -/
theorem eval_len {p : PrimTy} {t : CTm C Γ Δ (.seq p)} {n : Int} :
    (dl{cterm |t|}).eval ρ σ = some n ↔ ∃ l : List p.Denote, t.eval ρ σ = some l ∧ (l.length : Int) = n :=
  eval_app1

/-- The value of a numeral. -/
theorem eval_num {n m : Int} : (CTm.app0 (.num n) : CTm C Γ Δ .int).eval ρ σ = some m ↔ n = m := by
  exact ⟨Option.some.inj, congrArg some⟩

variable {p k v : PrimTy}

/-- A guarded value that is there. -/
theorem ite_some {α : Type} {P : Prop} [Decidable P] {x y : α}
    (h : (if P then some x else none) = some y) : P ∧ x = y := by
  split at h
  · exact ⟨‹_›, Option.some.inj h⟩
  · cases h

/-! ### Sequence symbols, inverted at their own types -/

/-- The value of `[x]`. -/
theorem eval_singleton {x : CTm C Γ Δ (.val p)} {l : List p.Denote} :
    (dl{cterm [x]}).eval ρ σ = some l ↔ ∃ a, x.eval ρ σ = some a ∧ l = [a] :=
  eval_app1.trans (exists_congr fun _ => and_congr_right fun _ => eq_comm)

/-- The value of `s ++ t`. -/
theorem eval_concat {s t : CTm C Γ Δ (.seq p)} {l : List p.Denote} :
    (dl{cterm s ++ t}).eval ρ σ = some l ↔ ∃ a : List p.Denote, s.eval ρ σ = some a ∧
      ∃ b : List p.Denote, t.eval ρ σ = some b ∧ l = a ++ b :=
  eval_app2.trans (exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    and_congr_right fun _ => ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩)

/-- The value of `s[i]`. -/
theorem eval_get {s : CTm C Γ Δ (.seq p)} {i : CTm C Γ Δ .int} {v : p.Denote} :
    (dl{cterm s[i]}).eval ρ σ = some v ↔ ∃ l : List p.Denote, s.eval ρ σ = some l ∧
      ∃ n : Int, i.eval ρ σ = some n ∧ 0 ≤ n ∧ l[n.toNat]? = some v :=
  eval_app2.trans (exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    and_congr_right fun _ => getI_eq)

/-- The value of `s[i .. j]`. -/
theorem eval_slice {s : CTm C Γ Δ (.seq p)} {i j : CTm C Γ Δ .int} {v : List p.Denote} :
    (dl{cterm s[i .. j]}).eval ρ σ = some v ↔ ∃ l : List p.Denote, s.eval ρ σ = some l ∧
      ∃ n : Int, i.eval ρ σ = some n ∧ ∃ m : Int, j.eval ρ σ = some m ∧
        (0 ≤ n ∧ n ≤ m ∧ m ≤ l.length) ∧ v = (l.take m.toNat).drop n.toNat :=
  eval_app3.trans (exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ =>
      ⟨fun h => (ite_some h).imp id Eq.symm, fun h => h.2 ▸ if_pos h.1⟩)

/-- The value of `s[i := x]`. -/
theorem eval_upd {s : CTm C Γ Δ (.seq p)} {i : CTm C Γ Δ .int} {x : CTm C Γ Δ (.val p)}
    {v : List p.Denote} :
    (dl{cterm s[i := x]}).eval ρ σ = some v ↔ ∃ l : List p.Denote, s.eval ρ σ = some l ∧
      ∃ n : Int, i.eval ρ σ = some n ∧ ∃ a : p.Denote, x.eval ρ σ = some a ∧
        (0 ≤ n ∧ n < l.length) ∧ v = l.set n.toNat a :=
  eval_app3.trans (exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ =>
      ⟨fun h => (ite_some h).imp id Eq.symm, fun h => h.2 ▸ if_pos h.1⟩)

/-- The values of a sum and a difference. -/
theorem eval_arith {i j : CTm C Γ Δ .int} {n m k : Int} (hi : i.eval ρ σ = some n)
    (hj : j.eval ρ σ = some m) :
    (n + m = k → (dl{cterm i + j}).eval ρ σ = some k) ∧
    (n - m = k → (dl{cterm i - j}).eval ρ σ = some k) :=
  ⟨fun h => eval_app2.2 ⟨n, hi, m, hj, congrArg some h⟩,
    fun h => eval_app2.2 ⟨n, hi, m, hj, congrArg some h⟩⟩

/-! ## Splitting on values -/

/-- `coll_cases s, t` splits a goal about terms over `s` and `t` on their values,
and closes the parts where one is not defined.  What is left is a law of the
values. -/
scoped syntax "coll_cases " term,+ : tactic
macro_rules
  | `(tactic| coll_cases $t) => `(tactic|
      (try dsimp only [CTm.eval]
       generalize CTm.eval _ _ $t = o
       rcases o with _ | _
       · first | exact nofun | exact fun h => h
       try dsimp only [Option.bind_some, Option.map_some, COp0.eval, COp1.eval, COp2.eval, COp3.eval]))
  | `(tactic| coll_cases $t, $ts,*) => `(tactic|
      (try dsimp only [CTm.eval]
       generalize CTm.eval _ _ $t = o
       rcases o with _ | _
       · first | exact nofun | exact fun h => h
       try dsimp only [Option.bind_some, Option.map_some, COp0.eval, COp1.eval, COp2.eval, COp3.eval]
       coll_cases $ts,*))

end Solidity.SpecCollections
