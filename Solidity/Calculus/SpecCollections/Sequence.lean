import Solidity.Calculus.SpecCollections.Definedness

/-!
# The laws of finite sequences

KeY's `seqRules.key` and `seqCoreRules.key` by name (`lenOfSeqConcat`, `getOfSeqSub`,
…).  KeY's functions are total and its rules guard an index out of range; here
such a term is undefined, so a rule needs no guard and its `wd` rule carries it.
`subSeqSplit`, `subSeqSnoc`, `memToSeqGet` and `memOfSeqConcat` are Lean-only.
-/

namespace Solidity.SpecCollections

variable {C : Contract} {Γ : Ctx} {Δ : List CSrt} {p : PrimTy}

/-! ## Length -/

/-- `lenNonNegative`, for the cardinality of any collection. -/
theorem lenNonNegative {s : CSrt} (d : Dom s p) (S : CTm C Γ Δ s) :
    dl{cfml 0 <= |S|[d] ⇝ wd(S)} := by
  intro σ ρ
  refine sat_le.trans (Iff.trans ?_ sat_wd.symm)
  constructor
  · rintro ⟨_, _, _, h, _⟩
    obtain ⟨a, ha, _⟩ := eval_app1.1 h
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨0, rfl, _, eval_app1.2 ⟨a, ha, rfl⟩, Int.natCast_nonneg _⟩

/-- `lenOfSeqEmpty`. -/
theorem lenOfSeqEmpty :
    TRule (C := C) (Γ := Γ) (Δ := Δ) dl{cterm |seqEmpty|[(.seq : Dom (.seq p) p)]} dl{cterm 0} :=
  fun _ _ _ h => h

/-- `lenOfSeqSingleton`. -/
theorem lenOfSeqSingleton (x : CTm C Γ Δ (.val p)) : dl{cterm |[x]| ⇝ 1} := by
  intro σ ρ v h
  obtain ⟨_, hs, rfl⟩ := eval_len.1 h
  obtain ⟨_, _, rfl⟩ := eval_singleton.1 hs
  rfl

/-- `lenOfSeqConcat`. -/
theorem lenOfSeqConcat (s t : CTm C Γ Δ (.seq p)) : dl{cterm |s ++ t| ⇝ |s| + |t|} := by
  intro σ ρ v h
  obtain ⟨_, hs, rfl⟩ := eval_len.1 h
  obtain ⟨l, hl, l', hl', rfl⟩ := eval_concat.1 hs
  refine (eval_arith (eval_len.2 ⟨l, hl, rfl⟩) (eval_len.2 ⟨l', hl', rfl⟩)).1 ?_
  rw [List.length_append]; omega

/-- `lenOfSeqSub`. -/
theorem lenOfSeqSub (s : CTm C Γ Δ (.seq p)) (i j : CTm C Γ Δ .int) :
    dl{cterm |s[i .. j]| ⇝ j - i} := by
  intro σ ρ v h
  obtain ⟨_, hs, rfl⟩ := eval_len.1 h
  obtain ⟨l, hl, n, hn, m, hm, hr, rfl⟩ := eval_slice.1 hs
  refine (eval_arith hm hn).2 ?_
  rw [List.length_drop, List.length_take]
  omega

/-- `lenOfSeqUpd`. -/
theorem lenOfSeqUpd (s : CTm C Γ Δ (.seq p)) (i : CTm C Γ Δ .int) (x : CTm C Γ Δ (.val p)) :
    dl{cterm |s[i := x]| ⇝ |s|} := by
  intro σ ρ v h
  obtain ⟨_, hs, rfl⟩ := eval_len.1 h
  obtain ⟨l, hl, n, hn, u, hu, _, rfl⟩ := eval_upd.1 hs
  exact eval_len.2 ⟨l, hl, congrArg Int.ofNat List.length_set.symm⟩

/-! ## Elements -/

/-- `getOfSeqSingleton`. -/
theorem getOfSeqSingleton (x : CTm C Γ Δ (.val p)) (i : CTm C Γ Δ .int) :
    dl{cterm [x][i] ⇝ x} := by
  intro σ ρ v h
  obtain ⟨_, h, n, hn, h0, h1⟩ := eval_get.1 h
  obtain ⟨u, hu, rfl⟩ := eval_singleton.1 h
  rw [List.getElem?_singleton] at h1
  split at h1
  · exact hu.trans h1
  · cases h1

/-- `getOfSeqConcat`. -/
theorem getOfSeqConcat (s t : CTm C Γ Δ (.seq p)) (i : CTm C Γ Δ .int) :
    dl{cterm (s ++ t)[i] ⇝ (i < |s|) ? s[i] : t[i - |s|]} := by
  intro σ ρ v h
  obtain ⟨_, h, n, hn, h0, h1⟩ := eval_get.1 h
  obtain ⟨l, hl, l', hl', rfl⟩ := eval_concat.1 h
  have hl0 := eval_len.2 ⟨l, hl, rfl⟩
  refine eval_ite.2 ⟨decide (n < l.length), eval_app2.2 ⟨n, hn, _, hl0, rfl⟩, ?_⟩
  by_cases hi : n < l.length
  · rw [decide_eq_true hi]
    rw [List.getElem?_append_left (by omega)] at h1
    exact eval_get.2 ⟨l, hl, n, hn, h0, h1⟩
  · rw [decide_eq_false hi]
    rw [List.getElem?_append_right (by omega)] at h1
    refine eval_get.2 ⟨l', hl', _, (eval_arith hn hl0).2 rfl, by omega, ?_⟩
    rwa [show (n - l.length : Int).toNat = n.toNat - l.length by omega]

/-- `getOfSeqSub`. -/
theorem getOfSeqSub (s : CTm C Γ Δ (.seq p)) (i j k : CTm C Γ Δ .int) :
    dl{cterm s[i .. j][k] ⇝ s[i + k]} := by
  intro σ ρ v h
  obtain ⟨_, h, k, hk, h3, hg⟩ := eval_get.1 h
  obtain ⟨l, hl, n, hn, m, hm, ⟨h0, h1, h2⟩, rfl⟩ := eval_slice.1 h
  refine eval_get.2 ⟨l, hl, _, (eval_arith hn hk).1 rfl, by omega, ?_⟩
  rw [List.getElem?_drop, List.getElem?_take] at hg
  split at hg
  · rwa [show (n + k : Int).toNat = n.toNat + k.toNat by omega]
  · cases hg

/-- `getOfSeqUpd`. -/
theorem getOfSeqUpd (s : CTm C Γ Δ (.seq p)) (i j : CTm C Γ Δ .int) (x : CTm C Γ Δ (.val p)) :
    dl{cterm s[i := x][j] ⇝ (i == j) ? x : s[j]} := by
  intro σ ρ v h
  obtain ⟨_, h, m, hm, h2, hg⟩ := eval_get.1 h
  obtain ⟨l, hl, n, hn, u, hu, ⟨h0, h1⟩, rfl⟩ := eval_upd.1 h
  refine eval_ite.2 ⟨decide (n = m), eval_app2.2 ⟨n, hn, m, hm, rfl⟩, ?_⟩
  rw [List.getElem?_set] at hg
  by_cases hi : n = m
  · subst hi
    rw [if_pos rfl, if_pos (by omega)] at hg
    rw [decide_eq_true rfl]
    exact hu.trans hg
  · rw [if_neg (by omega)] at hg
    rw [decide_eq_false hi]
    exact eval_get.2 ⟨l, hl, m, hm, h2, hg⟩

/-! ## Structure -/

/-- `seqConcatWithSeqEmpty1`. -/
theorem seqConcatWithSeqEmpty1 (s : CTm C Γ Δ (.seq p)) : dl{cterm s ++ seqEmpty ⇝ s} := by
  intro σ ρ v
  coll_cases s
  exact fun h => h ▸ congrArg some (List.append_nil _).symm

/-- `seqConcatWithSeqEmpty2`. -/
theorem seqConcatWithSeqEmpty2 (s : CTm C Γ Δ (.seq p)) : dl{cterm seqEmpty ++ s ⇝ s} := by
  intro σ ρ v
  coll_cases s
  exact fun h => h

/-- `subSeqComplete`. -/
theorem subSeqComplete (s : CTm C Γ Δ (.seq p)) : dl{cterm s[0 .. |s|] ⇝ s} := by
  intro σ ρ v h
  obtain ⟨l, hl, n, hn, m, hm, _, rfl⟩ := eval_slice.1 h
  obtain ⟨l', hl', rfl⟩ := eval_len.1 hm
  cases eval_num.1 hn; cases hl.symm.trans hl'
  exact hl.trans (congrArg some (List.take_length (l := l)).symm)

/-- `subSeqEmpty`. -/
theorem subSeqEmpty (s : CTm C Γ Δ (.seq p)) (i : CTm C Γ Δ .int) :
    dl{cterm s[i .. i] ⇝ seqEmpty} := by
  intro σ ρ v h
  obtain ⟨l, hl, n, hn, m, hm, _, rfl⟩ := eval_slice.1 h
  cases hn.symm.trans hm
  refine congrArg some (List.drop_eq_nil_of_le ?_).symm
  rw [List.length_take]; omega

/-- A sequence is its two parts at an index. -/
theorem subSeqSplit (s : CTm C Γ Δ (.seq p)) (i : CTm C Γ Δ .int) :
    dl{cterm s[0 .. i] ++ s[i .. |s|] ⇝ s} := by
  intro σ ρ v h
  obtain ⟨_, ha, _, hb, rfl⟩ := eval_concat.1 h
  obtain ⟨l, hl, _, h0, n, hn, _, rfl⟩ := eval_slice.1 ha
  obtain ⟨l', hl', n', hn', _, hm, _, rfl⟩ := eval_slice.1 hb
  obtain ⟨l'', hl'', rfl⟩ := eval_len.1 hm
  cases eval_num.1 h0; cases hn.symm.trans hn'; cases hl.symm.trans hl'; cases hl.symm.trans hl''
  refine hl.trans (congrArg some (Eq.symm ?_))
  show l.take _ ++ (l.take l.length).drop _ = l
  rw [List.take_length, List.take_append_drop]

/-- A prefix grown by the element after it: the step of a loop over an array. -/
theorem subSeqSnoc (s : CTm C Γ Δ (.seq p)) (i : CTm C Γ Δ .int) :
    dl{cterm s[0 .. i] ++ [s[i]] ⇝ s[0 .. i + 1]} := by
  intro σ ρ v h
  obtain ⟨_, ha, _, hb, rfl⟩ := eval_concat.1 h
  obtain ⟨l, hl, z, h0, n, hn, hr, rfl⟩ := eval_slice.1 ha
  obtain ⟨x, hx, rfl⟩ := eval_singleton.1 hb
  obtain ⟨l', hl', n', hn', _, hg⟩ := eval_get.1 hx
  cases hn.symm.trans hn'; cases hl.symm.trans hl'
  have hz : 0 = z := eval_num.1 h0
  subst hz
  have hlt := (List.getElem?_eq_some_iff.1 hg).1
  refine eval_slice.2 ⟨l, hl, 0, h0, _, (eval_arith hn (m := 1) rfl).1 rfl, by omega, ?_⟩
  rw [show (n + 1 : Int).toNat = n.toNat + 1 by omega, List.take_succ, hg]
  rfl

/-! ## Equality and membership -/

/-- `equalityToSeqGetAndSeqLen`: two sequences are equal iff they are equally long
and agree at every index. -/
theorem equalityToSeqGetAndSeqLen (s t : CTm C Γ Δ (.seq p)) :
    dl{cfml s == t ⇝ |s| == |t| &
      (∀ % : .int; (0 <= %0 ∧ %0 < |‹s.upL›|) -> ‹s.upL›[%0] == ‹t.upL›[%0])} := by
  intro σ ρ
  constructor
  · intro h
    obtain ⟨l, hl, hl'⟩ := sat_eq.1 h
    refine ⟨sat_eq.2 ⟨_, eval_len.2 ⟨l, hl, rfl⟩, eval_len.2 ⟨l, hl', rfl⟩⟩, fun i hi => ?_⟩
    obtain ⟨h0, h1⟩ := sat_and.1 hi
    obtain ⟨_, e0, _, e, h0⟩ := sat_le.1 h0
    obtain ⟨_, e', _, e1, h1⟩ := sat_lt.1 h1
    obtain ⟨l', hl1, rfl⟩ := eval_len.1 e1
    rw [CTm.eval_upL] at hl1
    cases eval_num.1 e0; cases e; cases e'; cases hl.symm.trans hl1
    obtain ⟨v, hv⟩ := getI_isSome.2 ⟨h0, h1⟩
    exact sat_eq.2 ⟨v, eval_app2.2 ⟨l, (CTm.eval_upL ..).trans hl, i, rfl, hv⟩,
      eval_app2.2 ⟨l, (CTm.eval_upL ..).trans hl', i, rfl, hv⟩⟩
  · rintro ⟨hn, h⟩
    obtain ⟨_, h1, h2⟩ := sat_eq.1 hn
    obtain ⟨l, hl, rfl⟩ := eval_len.1 h1
    obtain ⟨l', hl', he⟩ := eval_len.1 h2
    refine sat_eq.2 ⟨l, hl, hl'.trans (congrArg some (List.ext_getElem (by omega) fun i h₁ h₂ => ?_))⟩
    have hi := h (i : Int) (sat_and.2 ⟨sat_le.2 ⟨0, rfl, i, rfl, Int.natCast_nonneg i⟩,
      sat_lt.2 ⟨i, rfl, _, eval_len.2 ⟨l, (CTm.eval_upL (u := .int) ρ σ (i : Int) s).trans hl, rfl⟩, by omega⟩⟩)
    obtain ⟨v, ha, hb⟩ := sat_eq.1 hi
    obtain ⟨m, hm, _, e, _, ha⟩ := eval_get.1 ha
    obtain ⟨m', hm', _, e', _, hb⟩ := eval_get.1 hb
    cases e; cases e'
    cases ((CTm.eval_upL (u := .int) ρ σ (i : Int) s).symm.trans hm).symm.trans hl
    cases ((CTm.eval_upL (u := .int) ρ σ (i : Int) t).symm.trans hm').symm.trans hl'
    change l[i]? = _ at ha
    change l'[i]? = _ at hb
    rw [List.getElem?_eq_getElem ‹_›] at ha hb
    exact Option.some.inj (hb.trans ha.symm)

/-- A member of a sequence is its value at an index. -/
theorem memToSeqGet (x : CTm C Γ Δ (.val p)) (s : CTm C Γ Δ (.seq p)) :
    dl{cfml x ∈ s ⇝ !(∀ % : .int; !(‹s.upL›[%0] == ‹x.upL›))} := by
  intro σ ρ
  refine sat_mem.trans ⟨?_, fun h => ?_⟩
  · rintro ⟨a, ha, l, hl, hm⟩ h
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem (MSet.mem_ofList.1 hm)
    refine h (i : Int) (sat_eq.2 ⟨a, eval_get.2 ⟨l, (CTm.eval_upL (u := .int) ρ σ (i : Int) s).trans hl, i, rfl,
      Int.natCast_nonneg i, ?_⟩, (CTm.eval_upL (u := .int) ρ σ (i : Int) x).trans ha⟩)
    rw [Int.toNat_natCast, List.getElem?_eq_getElem hi, e]
  · obtain ⟨i, h⟩ := Classical.not_forall.1 h
    obtain ⟨a, h, ha⟩ := sat_eq.1 (Classical.not_not.1 h)
    obtain ⟨l, hl, _, _, _, h⟩ := eval_get.1 h
    exact ⟨a, (CTm.eval_upL ..).symm.trans ha, l, (CTm.eval_upL ..).symm.trans hl,
      MSet.mem_ofList.2 (List.mem_of_getElem? h)⟩

/-- An element of a concatenation is one of either part. -/
theorem memOfSeqConcat (x : CTm C Γ Δ (.val p)) (s t : CTm C Γ Δ (.seq p)) :
    dl{cterm x ∈ (s ++ t) ⇝ (x ∈ s) ∨ (x ∈ t)} := by
  intro σ ρ v h
  obtain ⟨a, ha, _, h, e⟩ := eval_app2.1 h
  obtain ⟨l, hl, l', hl', rfl⟩ := eval_concat.1 h
  refine eval_or (eval_app2.2 ⟨a, ha, l, hl, rfl⟩) (eval_app2.2 ⟨a, ha, l', hl', rfl⟩) ?_
  refine Eq.trans ?_ (Option.some.inj e)
  exact (Bool.decide_or _ _).symm.trans (decide_eq_decide.2 List.mem_append.symm)

end Solidity.SpecCollections
