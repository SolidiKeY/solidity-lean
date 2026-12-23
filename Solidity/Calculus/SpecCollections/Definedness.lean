import Solidity.Calculus.SpecCollections.Eval

/-!
# When a collection term is defined

One `wd…` rule for each symbol, conditional and comprehension, after KeY's
`wdSeqRules.key` (`wd_Seq_Get`, `wd_Seq_Sub`, …), `wdLocSetRules.key` and
`wdFormulaRules.key`: `wd(f(s, t))` is `wd` of the arguments and the symbol's own
side condition.  The rules of the array views come with the views.
-/

namespace Solidity.SpecCollections

variable {C : Contract} {Γ : Ctx} {Δ : List CSrt} {σ : State C Γ} {ρ : CEnv Δ}

/-! ## Symbols -/

/-- A symbol with no side condition of its own. -/
def COp2.total : {a b s : CSrt} → COp2 a b s → Bool
  | _, _, _, .seqGet | _, _, _, .mapGet => false
  | _, _, _, _ => true

variable {a b s : CSrt}

/-- `wd_Seq_Length`, `wd_Seq_Singleton`, …: a unary symbol is defined where its
argument is. -/
theorem wdUnary (o : COp1 a s) (x : CTm C Γ Δ a) : dl{cfml wd(‹.app1 o x›) ⇝ wd(x)} := by
  intro σ ρ
  show ((x.eval ρ σ).map _).isSome = true ↔ _
  rw [Option.isSome_map]; rfl

/-- `wd_Seq_Concat`, `wd_LocSet_Union`, …: a binary symbol other than a lookup is defined where its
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

variable {p k v : PrimTy}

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

/-- `wd_Seq_Sub`: the bounds in range and in order.  (KeY also lists `wd` of the
arguments, which the comparisons imply.) -/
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

/-- `wd_Logical_Op_Cond_Expr` (KeY's operator `L`): the condition, and the operand it
picks. -/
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

/-- `wd_Seq_Def`, over the elements of a collection where KeY has a range of integers. -/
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

/-- `wd_Logical_Quant_All` (KeY's operator `L`), over the elements of a collection. -/
theorem wdAll (d : Dom s p) (x : Var) (S : CTm C Γ Δ s) (g : CTm C (.val p :: Γ) Δ (.val .bool)) :
    dl{cfml wd((∀ ‹x› ∈[d] S, g)) ⇝ wd(S) & (∀ ‹x› : p; #0 ∈[d] ‹S.up› -> wd(g))} := by
  intro σ ρ
  refine sat_wd.trans (Iff.trans ?_ sat_wdBody.symm)
  exact ⟨fun ⟨_, e⟩ => let ⟨a, ha, h, _⟩ := eval_all.1 e; ⟨a, ha, h⟩,
    fun ⟨a, ha, h⟩ => ⟨_, eval_all.2 ⟨a, ha, h, rfl⟩⟩⟩

end Solidity.SpecCollections
