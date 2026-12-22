import Solidity.Calculus.SpecCollections.Notation

/-!
# When a collection term is defined

One `wd…` rule for each symbol, after KeY's `wdSeqRules.key` (`wd_Seq_Get`,
`wd_Seq_Sub`, …): `wd(f(s, t))` is `wd` of the arguments and the symbol's own
side condition.  Together they reduce every `wd(t)` to scalar definedness.
-/

namespace Solidity.SpecCollections

variable {C : Contract} {Γ : Ctx} {Δ : List CSrt} {σ : State C Γ} {ρ : CEnv Δ}

/-! ## Evaluation, inverted -/

theorem eval_app1 {a s : CSrt} {o : COp1 a s} {x : CTm C Γ Δ a} {v : s.Den} :
    (CTm.app1 o x).eval ρ σ = some v ↔ ∃ a, x.eval ρ σ = some a ∧ o.eval a = v :=
  Option.map_eq_some_iff

theorem eval_app2 {a b s : CSrt} {o : COp2 a b s} {x : CTm C Γ Δ a} {y : CTm C Γ Δ b}
    {v : s.Den} : (CTm.app2 o x y).eval ρ σ = some v ↔
      ∃ a, x.eval ρ σ = some a ∧ ∃ b, y.eval ρ σ = some b ∧ o.eval a b = some v := by
  simp only [CTm.eval, Option.bind_eq_some_iff]

theorem eval_app3 {a b c s : CSrt} {o : COp3 a b c s} {x : CTm C Γ Δ a} {y : CTm C Γ Δ b}
    {z : CTm C Γ Δ c} {v : s.Den} : (CTm.app3 o x y z).eval ρ σ = some v ↔
      ∃ a, x.eval ρ σ = some a ∧ ∃ b, y.eval ρ σ = some b ∧ ∃ c, z.eval ρ σ = some c ∧
        o.eval a b c = some v := by
  simp only [CTm.eval, Option.bind_eq_some_iff]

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

theorem eval_not {x : CTm C Γ Δ (.val .bool)} {a : Bool} (hx : x.eval ρ σ = some a) :
    x.not.eval ρ σ = some (!a : Bool) :=
  eval_ite.2 ⟨a, hx, by cases a <;> rfl⟩

theorem sat_and {x y : CTm C Γ Δ (.val .bool)} : (dl{cfml x ∧ y}).sat σ ρ ↔
    (CFml.holds x).sat σ ρ ∧ (CFml.holds y).sat σ ρ := by
  refine eval_ite.trans ⟨?_, fun ⟨hx, hy⟩ => ⟨true, hx, hy⟩⟩
  rintro ⟨b, hb, h⟩
  cases b
  · cases h
  · exact ⟨hb, h⟩

theorem onElems_eq {p q : PrimTy} {α : Type} {m : MSet p.Denote} {f : p.Denote → Option q.Denote}
    {r v : α} : onElems m f r = some v ↔ (∀ a, m.Mem a → (f a).isSome = true) ∧ r = v := by
  unfold onElems
  split <;> rename_i h <;> rw [MSet.all_iff] at h
  · exact ⟨fun e => ⟨h, Option.some.inj e⟩, fun e => congrArg some e.2⟩
  · exact ⟨fun e => (nomatch e), fun e => absurd e.1 h⟩

section Binders

variable {s s' : CSrt} {p q : PrimTy} {x : Var} {S : CTm C Γ Δ s}

theorem eval_filter {d : Dom s p} {g : CTm C (.val p :: Γ) Δ (.val .bool)} {v : s.Den} :
    (CTm.filter d x S g).eval ρ σ = some v ↔ ∃ a, S.eval ρ σ = some a ∧
      (∀ b, (d.elems a).Mem b → (g.eval ρ (σ.push (t := .val p) b)).isSome = true) ∧
      d.filter (fun b => isTrue (g.eval ρ (σ.push (t := .val p) b))) a = v := by
  simp only [CTm.eval, Option.bind_eq_some_iff, onElems_eq]

theorem eval_image {d : Img s p s' q} {t : CTm C (.val p :: Γ) Δ (.val q)} {v : s'.Den} :
    (CTm.image d x S t).eval ρ σ = some v ↔ ∃ a, S.eval ρ σ = some a ∧
      (∀ b, (d.dom.elems a).Mem b → (t.eval ρ (σ.push (t := .val p) b)).isSome = true) ∧
      d.apply (fun b => (t.eval ρ (σ.push (t := .val p) b)).getD (PrimTy.dflt q)) a = v := by
  simp only [CTm.eval, Option.bind_eq_some_iff, onElems_eq]

theorem eval_mapForeach {k w : PrimTy} {S : CTm C Γ Δ (.set k)}
    {t : CTm C (.val k :: Γ) Δ (.val w)} {v : FMap k.Denote w.Denote} :
    (CTm.mapForeach x S t).eval ρ σ = some v ↔ ∃ a : FSet k.Denote, S.eval ρ σ = some a ∧
      (∀ b, a.Mem b → (t.eval ρ (σ.push (t := .val k) b)).isSome = true) ∧
      FMap.ofFun a (fun b => (t.eval ρ (σ.push (t := .val k) b)).getD (PrimTy.dflt w)) = v := by
  simp only [CTm.eval, Option.bind_eq_some_iff, onElems_eq]; rfl

theorem eval_all {d : Dom s p} {g : CTm C (.val p :: Γ) Δ (.val .bool)} {v : Bool} :
    (CTm.all d x S g).eval ρ σ = some v ↔ ∃ a, S.eval ρ σ = some a ∧
      (∀ b, (d.elems a).Mem b → (g.eval ρ (σ.push (t := .val p) b)).isSome = true) ∧
      ((d.elems a).all fun b => isTrue (g.eval ρ (σ.push (t := .val p) b))) = v := by
  simp only [CTm.eval, Option.bind_eq_some_iff, onElems_eq]

end Binders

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

theorem sat_wd {s : CSrt} {t : CTm C Γ Δ s} : (CFml.wd t).sat σ ρ ↔ ∃ v, t.eval ρ σ = some v :=
  Option.isSome_iff_exists

/-- A condition of a defined collection element, `x ∈ S`. -/
theorem sat_mem {s : CSrt} {p : PrimTy} {d : Dom s p} {x : CTm C Γ Δ (.val p)}
    {S : CTm C Γ Δ s} : (dl{cfml x ∈[d] S}).sat σ ρ ↔
      ∃ a, x.eval ρ σ = some a ∧ ∃ b, S.eval ρ σ = some b ∧ (d.elems b).Mem a := by
  exact sat_cond (o := .mem d) (P := fun (u : p.Denote) v => (d.elems v).Mem u) fun _ _ => some_decide

/-! ## Symbols -/

/-- A symbol with no side condition of its own. -/
def COp2.total : {a b s : CSrt} → COp2 a b s → Bool
  | _, _, _, .seqGet | _, _, _, .mapGet => false
  | _, _, _, _ => true

variable {a b s : CSrt}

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

/-- `wd_Seq_Length`, `wd_Seq_Singleton`, …: a unary symbol is defined where its
argument is. -/
theorem wdUnary (o : COp1 a s) (x : CTm C Γ Δ a) : dl{cfml wd(‹.app1 o x›) ⇝ wd(x)} := by
  intro σ ρ
  show ((x.eval ρ σ).map _).isSome = true ↔ _
  rw [Option.isSome_map]; rfl

/-- `wd_Seq_Concat`, …: a binary symbol other than a lookup is defined where its
arguments are. -/
theorem wdBinary (o : COp2 a b s) (h : o.total = true) (x : CTm C Γ Δ a) (y : CTm C Γ Δ b) :
    dl{cfml wd(‹.app2 o x y›) ⇝ wd(x) & wd(y)} := by
  intro σ ρ
  have ho : ∀ u v, ∃ w, o.eval u v = some w := by
    intro u v; cases o <;> first | exact ⟨_, rfl⟩ | cases h
  show _ ↔ _ ∧ _
  simp only [sat_wd, eval_app2]
  constructor
  · rintro ⟨_, u, hu, v, hv, _⟩; exact ⟨⟨u, hu⟩, v, hv⟩
  · rintro ⟨⟨u, hu⟩, v, hv⟩
    obtain ⟨w, hw⟩ := ho u v
    exact ⟨w, u, hu, v, hv, hw⟩

theorem getI_eq {α : Type} {l : List α} {i : Int} {v : α} :
    getI l i = some v ↔ 0 ≤ i ∧ l[i.toNat]? = some v := by
  unfold getI; split <;> simp [*]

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

/-- A comparison of integers. -/
theorem sat_le {i j : CTm C Γ Δ .int} : (dl{cfml i <= j}).sat σ ρ ↔
    ∃ a : Int, i.eval ρ σ = some a ∧ ∃ b : Int, j.eval ρ σ = some b ∧ a ≤ b :=
  sat_cond (o := .le) (P := fun (a b : Int) => a ≤ b) fun _ _ => some_decide
theorem sat_lt {i j : CTm C Γ Δ .int} : (dl{cfml i < j}).sat σ ρ ↔
    ∃ a : Int, i.eval ρ σ = some a ∧ ∃ b : Int, j.eval ρ σ = some b ∧ a < b :=
  sat_cond (o := .lt) (P := fun (a b : Int) => a < b) fun _ _ => some_decide
theorem sat_eq {x y : CTm C Γ Δ s} : (dl{cfml x == y}).sat σ ρ ↔
    ∃ a, x.eval ρ σ = some a ∧ y.eval ρ σ = some a :=
  (sat_cond (o := .eq) (P := fun a b => a = b) fun a b => by rw [COp2.eval]; exact some_decide).trans
    ⟨fun ⟨a, h, _, h', e⟩ => ⟨a, h, e ▸ h'⟩, fun ⟨a, h, h'⟩ => ⟨a, h, a, h', rfl⟩⟩
theorem eval_len {p : PrimTy} {t : CTm C Γ Δ (.seq p)} {n : Int} :
    (dl{cterm |t|}).eval ρ σ = some n ↔ ∃ l : List p.Denote, t.eval ρ σ = some l ∧ (l.length : Int) = n :=
  eval_app1
theorem eval_num {n m : Int} : (CTm.app0 (.num n) : CTm C Γ Δ .int).eval ρ σ = some m ↔ n = m := by
  exact ⟨Option.some.inj, congrArg some⟩

variable {p k v : PrimTy}

theorem ite_some {α : Type} {P : Prop} [Decidable P] {x y : α}
    (h : (if P then some x else none) = some y) : P ∧ x = y := by
  split at h
  · exact ⟨‹_›, Option.some.inj h⟩
  · cases h

/-! ### Sequence symbols, inverted at their own types -/

theorem eval_singleton {x : CTm C Γ Δ (.val p)} {l : List p.Denote} :
    (dl{cterm [x]}).eval ρ σ = some l ↔ ∃ a, x.eval ρ σ = some a ∧ l = [a] :=
  eval_app1.trans (exists_congr fun _ => and_congr_right fun _ => eq_comm)
theorem eval_concat {s t : CTm C Γ Δ (.seq p)} {l : List p.Denote} :
    (dl{cterm s ++ t}).eval ρ σ = some l ↔ ∃ a : List p.Denote, s.eval ρ σ = some a ∧
      ∃ b : List p.Denote, t.eval ρ σ = some b ∧ l = a ++ b :=
  eval_app2.trans (exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    and_congr_right fun _ => ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩)
theorem eval_get {s : CTm C Γ Δ (.seq p)} {i : CTm C Γ Δ .int} {v : p.Denote} :
    (dl{cterm s[i]}).eval ρ σ = some v ↔ ∃ l : List p.Denote, s.eval ρ σ = some l ∧
      ∃ n : Int, i.eval ρ σ = some n ∧ 0 ≤ n ∧ l[n.toNat]? = some v :=
  eval_app2.trans (exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    and_congr_right fun _ => getI_eq)
theorem eval_slice {s : CTm C Γ Δ (.seq p)} {i j : CTm C Γ Δ .int} {v : List p.Denote} :
    (dl{cterm s[i .. j]}).eval ρ σ = some v ↔ ∃ l : List p.Denote, s.eval ρ σ = some l ∧
      ∃ n : Int, i.eval ρ σ = some n ∧ ∃ m : Int, j.eval ρ σ = some m ∧
        (0 ≤ n ∧ n ≤ m ∧ m ≤ l.length) ∧ v = (l.take m.toNat).drop n.toNat :=
  eval_app3.trans (exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ =>
      ⟨fun h => (ite_some h).imp id Eq.symm, fun h => h.2 ▸ if_pos h.1⟩)
theorem eval_upd {s : CTm C Γ Δ (.seq p)} {i : CTm C Γ Δ .int} {x : CTm C Γ Δ (.val p)}
    {v : List p.Denote} :
    (dl{cterm s[i := x]}).eval ρ σ = some v ↔ ∃ l : List p.Denote, s.eval ρ σ = some l ∧
      ∃ n : Int, i.eval ρ σ = some n ∧ ∃ a : p.Denote, x.eval ρ σ = some a ∧
        (0 ≤ n ∧ n < l.length) ∧ v = l.set n.toNat a :=
  eval_app3.trans (exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ =>
      ⟨fun h => (ite_some h).imp id Eq.symm, fun h => h.2 ▸ if_pos h.1⟩)
theorem eval_arith {i j : CTm C Γ Δ .int} {n m k : Int} (hi : i.eval ρ σ = some n)
    (hj : j.eval ρ σ = some m) :
    (n + m = k → (dl{cterm i + j}).eval ρ σ = some k) ∧
    (n - m = k → (dl{cterm i - j}).eval ρ σ = some k) :=
  ⟨fun h => eval_app2.2 ⟨n, hi, m, hj, congrArg some h⟩,
    fun h => eval_app2.2 ⟨n, hi, m, hj, congrArg some h⟩⟩

/-- `wd_Seq_Get`: an index in range. -/
theorem wdSeqGet (t : CTm C Γ Δ (.seq p)) (i : CTm C Γ Δ .int) :
    dl{cfml wd(t[i]) ⇝ wd(t) & wd(i) & 0 <= i & i < |t|} := by
  intro σ ρ
  refine sat_wd.trans ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    obtain ⟨l, hl, n, hn, hw⟩ := eval_app2.1 hw
    obtain ⟨h0, h1⟩ := getI_isSome.1 ⟨w, hw⟩
    exact ⟨sat_wd.2 ⟨l, hl⟩, sat_wd.2 ⟨n, hn⟩, sat_le.2 ⟨0, rfl, n, hn, h0⟩,
      sat_lt.2 ⟨n, hn, _, eval_len.2 ⟨l, hl, rfl⟩, h1⟩⟩
  · rintro ⟨-, -, h0, h1⟩
    obtain ⟨a, ha, n, hn, h0⟩ := sat_le.1 h0
    obtain ⟨n', hn', m, hm, h1⟩ := sat_lt.1 h1
    obtain ⟨l, hl, rfl⟩ := eval_len.1 hm
    cases eval_num.1 ha; cases hn.symm.trans hn'
    obtain ⟨w, hw⟩ := getI_isSome.2 ⟨h0, h1⟩
    exact ⟨w, eval_app2.2 ⟨l, hl, n, hn, hw⟩⟩

/-- `wd_Seq_Sub`: the bounds in range and in order. -/
theorem wdSeqSub (t : CTm C Γ Δ (.seq p)) (i j : CTm C Γ Δ .int) :
    dl{cfml wd(t[i .. j]) ⇝ 0 <= i & i <= j & j <= |t|} := by
  intro σ ρ
  refine sat_wd.trans ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    obtain ⟨l, hl, n, hn, m, hm, hw⟩ := eval_app3.1 hw
    have h := (ite_some hw).1
    exact ⟨sat_le.2 ⟨0, rfl, n, hn, h.1⟩, sat_le.2 ⟨n, hn, m, hm, h.2.1⟩,
      sat_le.2 ⟨m, hm, _, eval_len.2 ⟨l, hl, rfl⟩, h.2.2⟩⟩
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨a, ha, n, hn, h0⟩ := sat_le.1 h0
    obtain ⟨n', hn', m, hm, h1⟩ := sat_le.1 h1
    obtain ⟨m', hm', k, hk, h2⟩ := sat_le.1 h2
    obtain ⟨l, hl, rfl⟩ := eval_len.1 hk
    cases eval_num.1 ha; cases hn.symm.trans hn'; cases hm.symm.trans hm'
    exact ⟨_, eval_app3.2 ⟨l, hl, n, hn, m, hm, if_pos ⟨h0, h1, h2⟩⟩⟩

/-- `wd` of `t[i := x]`: an index in range.  (KeY's `seqUpd` is total.) -/
theorem wdSeqUpd (t : CTm C Γ Δ (.seq p)) (i : CTm C Γ Δ .int) (x : CTm C Γ Δ (.val p)) :
    dl{cfml wd(t[i := x]) ⇝ wd(x) & 0 <= i & i < |t|} := by
  intro σ ρ
  refine sat_wd.trans ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    obtain ⟨l, hl, n, hn, u, hu, hw⟩ := eval_app3.1 hw
    have h := (ite_some hw).1
    exact ⟨sat_wd.2 ⟨u, hu⟩, sat_le.2 ⟨0, rfl, n, hn, h.1⟩,
      sat_lt.2 ⟨n, hn, _, eval_len.2 ⟨l, hl, rfl⟩, h.2⟩⟩
  · rintro ⟨hx, h0, h1⟩
    obtain ⟨u, hu⟩ := sat_wd.1 hx
    obtain ⟨a, ha, n, hn, h0⟩ := sat_le.1 h0
    obtain ⟨n', hn', m, hm, h1⟩ := sat_lt.1 h1
    obtain ⟨l, hl, rfl⟩ := eval_len.1 hm
    cases eval_num.1 ha; cases hn.symm.trans hn'
    exact ⟨_, eval_app3.2 ⟨l, hl, n, hn, u, hu, if_pos ⟨h0, h1⟩⟩⟩

/-- `wd` of `m[x := n]` on a multiset: a multiplicity is not negative. -/
theorem wdMsetUpd (m : CTm C Γ Δ (.mset p)) (x : CTm C Γ Δ (.val p)) (i : CTm C Γ Δ .int) :
    dl{cfml wd(msetUpdate(m, x, i)) ⇝ wd(m) & wd(x) & 0 <= i} := by
  intro σ ρ
  refine sat_wd.trans ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    obtain ⟨l, hl, u, hu, n, hn, hw⟩ := eval_app3.1 hw
    exact ⟨sat_wd.2 ⟨l, hl⟩, sat_wd.2 ⟨u, hu⟩, sat_le.2 ⟨0, rfl, n, hn, (ite_some hw).1⟩⟩
  · rintro ⟨hm, hx, h0⟩
    obtain ⟨l, hl⟩ := sat_wd.1 hm
    obtain ⟨u, hu⟩ := sat_wd.1 hx
    obtain ⟨a, ha, n, hn, h0⟩ := sat_le.1 h0
    cases eval_num.1 ha
    exact ⟨_, eval_app3.2 ⟨l, hl, u, hu, n, hn, if_pos h0⟩⟩

/-- `wd` of `mapUpdate`: its arguments. -/
theorem wdMapUpdate (m : CTm C Γ Δ (.map k v)) (x : CTm C Γ Δ (.val k)) (y : CTm C Γ Δ (.val v)) :
    dl{cfml wd(mapUpdate(m, x, y)) ⇝ wd(m) & wd(x) & wd(y)} := by
  intro σ ρ
  refine sat_wd.trans ⟨?_, ?_⟩
  · rintro ⟨_, h⟩
    obtain ⟨a, ha, b, hb, c, hc, _⟩ := eval_app3.1 h
    exact ⟨sat_wd.2 ⟨a, ha⟩, sat_wd.2 ⟨b, hb⟩, sat_wd.2 ⟨c, hc⟩⟩
  · rintro ⟨ha, hb, hc⟩
    obtain ⟨a, ha⟩ := sat_wd.1 ha
    obtain ⟨b, hb⟩ := sat_wd.1 hb
    obtain ⟨c, hc⟩ := sat_wd.1 hc
    exact ⟨_, eval_app3.2 ⟨a, ha, b, hb, c, hc, rfl⟩⟩

/-- `wd` of a map lookup: the key in the domain.  (KeY's `mapGet` answers
`mapUndef` elsewhere.) -/
theorem wdMapGet (m : CTm C Γ Δ (.map k v)) (x : CTm C Γ Δ (.val k)) :
    dl{cfml wd(mapGet(m, x)) ⇝ x ∈ m} := by
  intro σ ρ
  refine sat_wd.trans (Iff.trans ?_ sat_mem.symm)
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨a, ha, b, hb, hw⟩ := eval_app2.1 hw
    exact ⟨b, hb, a, ha, (FMap.isSome_iff a b).1 (Option.isSome_iff_exists.2 ⟨w, hw⟩)⟩
  · rintro ⟨b, hb, a, ha, h⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ((FMap.isSome_iff a b).2 h)
    exact ⟨w, eval_app2.2 ⟨a, ha, b, hb, hw⟩⟩

/-- `wd` of `c ? a : b`: the condition, and the operand it picks. -/
theorem wdIte (c : CTm C Γ Δ (.val .bool)) (a b : CTm C Γ Δ s) :
    dl{cfml wd(c ? a : b) ⇝ wd(c) & (c -> wd(a)) & (¬c -> wd(b))} := by
  intro σ ρ
  show ((c.eval ρ σ).bind _).isSome = true ↔ (c.eval ρ σ).isSome = true ∧
    (c.eval ρ σ = _ → (a.eval ρ σ).isSome = true) ∧
    ((c.eval ρ σ).bind _ = _ → (b.eval ρ σ).isSome = true)
  cases c.eval ρ σ with
  | none => simp
  | some x => cases (x : Bool) <;> simp [boolT, CTm.eval, COp0.eval]

/-! ## Comprehensions -/

/-- The body's obligation, `∀ x. x ∈ S → wd(g)`. -/
theorem sat_wdBody {d : Dom s p} {x : Var} {S : CTm C Γ Δ s} {g : CTm C (.val p :: Γ) Δ b} :
    (dl{cfml wd(S) & (∀ ‹x› : p; #0 ∈[d] ‹S.up› -> wd(g))}).sat σ ρ ↔
      ∃ a, S.eval ρ σ = some a ∧
        ∀ v, (d.elems a).Mem v → (g.eval ρ (σ.push (t := .val p) v)).isSome = true := by
  constructor
  · rintro ⟨hS, h⟩
    obtain ⟨a, ha⟩ := sat_wd.1 hS
    exact ⟨a, ha, fun v hv => h v (sat_mem.2 ⟨v, rfl, a, (CTm.eval_up ρ σ v S).trans ha, hv⟩)⟩
  · rintro ⟨a, ha, h⟩
    refine ⟨sat_wd.2 ⟨a, ha⟩, fun v hv => ?_⟩
    obtain ⟨w, hw, a', ha', hm⟩ := sat_mem.1 hv
    cases hw; cases ha.symm.trans ((CTm.eval_up ρ σ v S).symm.trans ha')
    exact h v hm

/-- `wd` of a filter: the domain, and the condition at each element. -/
theorem wdFilter (d : Dom s p) (x : Var) (S : CTm C Γ Δ s) (g : CTm C (.val p :: Γ) Δ (.val .bool)) :
    dl{cfml wd({‹x› ∈[d] S | g}) ⇝ wd(S) & (∀ ‹x› : p; #0 ∈[d] ‹S.up› -> wd(g))} := by
  intro σ ρ
  refine sat_wd.trans (Iff.trans ?_ sat_wdBody.symm)
  exact ⟨fun ⟨_, e⟩ => let ⟨a, ha, h, _⟩ := eval_filter.1 e; ⟨a, ha, h⟩,
    fun ⟨a, ha, h⟩ => ⟨_, eval_filter.2 ⟨a, ha, h, rfl⟩⟩⟩

/-- `wd_Seq_Def`, and `wd` of a set's or a multiset's image. -/
theorem wdImage {s' : CSrt} {q : PrimTy} (d : Img s p s' q) (x : Var) (S : CTm C Γ Δ s)
    (t : CTm C (.val p :: Γ) Δ (.val q)) :
    dl{cfml wd({‹x› ∈[d] S ↦ t}) ⇝ wd(S) & (∀ ‹x› : p; #0 ∈[d.dom] ‹S.up› -> wd(t))} := by
  intro σ ρ
  refine sat_wd.trans (Iff.trans ?_ sat_wdBody.symm)
  exact ⟨fun ⟨_, e⟩ => let ⟨a, ha, h, _⟩ := eval_image.1 e; ⟨a, ha, h⟩,
    fun ⟨a, ha, h⟩ => ⟨_, eval_image.2 ⟨a, ha, h, rfl⟩⟩⟩

/-- `wd` of a map comprehension. -/
theorem wdMapForeach (x : Var) (S : CTm C Γ Δ (.set k)) (t : CTm C (.val k :: Γ) Δ (.val v)) :
    dl{cfml wd(map{‹x› ∈ S ↦ t}) ⇝ wd(S) & (∀ ‹x› : k; #0 ∈ ‹S.up› -> wd(t))} := by
  intro σ ρ
  refine sat_wd.trans (Iff.trans ?_ sat_wdBody.symm)
  exact ⟨fun ⟨_, e⟩ => let ⟨a, ha, h, _⟩ := eval_mapForeach.1 e; ⟨a, ha, h⟩,
    fun ⟨a, ha, h⟩ => ⟨_, eval_mapForeach.2 ⟨a, ha, h, rfl⟩⟩⟩

/-- `wd` of a bounded quantifier. -/
theorem wdAll (d : Dom s p) (x : Var) (S : CTm C Γ Δ s) (g : CTm C (.val p :: Γ) Δ (.val .bool)) :
    dl{cfml wd((∀ ‹x› ∈[d] S, g)) ⇝ wd(S) & (∀ ‹x› : p; #0 ∈[d] ‹S.up› -> wd(g))} := by
  intro σ ρ
  refine sat_wd.trans (Iff.trans ?_ sat_wdBody.symm)
  exact ⟨fun ⟨_, e⟩ => let ⟨a, ha, h, _⟩ := eval_all.1 e; ⟨a, ha, h⟩,
    fun ⟨a, ha, h⟩ => ⟨_, eval_all.2 ⟨a, ha, h, rfl⟩⟩⟩

end Solidity.SpecCollections
