import Solidity.Tools.GoalPins

open Lean Solidity.Goals.GoalPinSpec Solidity.Goals

namespace Solidity.GoalPins.Encode

theorem level_encodable (params : List Lean.Name) (level : Lean.Level)
    (h : validLevel params level = true) : ∃ bytes, Encoding.level level = some bytes := by
  induction level with
  | zero => exact ⟨_, rfl⟩
  | succ level ih =>
    obtain ⟨bytes, hb⟩ := ih h
    exact ⟨[2] ++ bytes, by simp [Encoding.level, hb]⟩
  | max a b ihA ihB =>
    simp only [validLevel, Bool.and_eq_true] at h
    obtain ⟨aBytes, ha⟩ := ihA h.1
    obtain ⟨bBytes, hb⟩ := ihB h.2
    exact ⟨[3] ++ aBytes ++ bBytes, by simp [Encoding.level, ha, hb]⟩
  | imax a b ihA ihB =>
    simp only [validLevel, Bool.and_eq_true] at h
    obtain ⟨aBytes, ha⟩ := ihA h.1
    obtain ⟨bBytes, hb⟩ := ihB h.2
    exact ⟨[4] ++ aBytes ++ bBytes, by simp [Encoding.level, ha, hb]⟩
  | param _ => exact ⟨_, rfl⟩
  | mvar _ => simp [validLevel] at h

theorem levels_encodable (params : List Lean.Name) (levels : List Lean.Level)
    (h : levels.all (validLevel params) = true) : ∃ bytes, Encoding.levels levels = some bytes := by
  induction levels with
  | nil => exact ⟨_, rfl⟩
  | cons level levels ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨a, ha⟩ := level_encodable params level h.1
    obtain ⟨b, hb⟩ := ih h.2
    exact ⟨[1] ++ a ++ b, by simp [Encoding.levels, ha, hb]⟩

theorem term_encodable (params : List Lean.Name) (term : Canonical) :
    ∀ depth, term.sourceScoped params depth = true → ∃ bytes, Encoding.term depth term = some bytes := by
  induction term with
  | bvar index =>
    intro depth h
    simp only [Canonical.sourceScoped, decide_eq_true_eq] at h
    exact ⟨[1] ++ Encoding.number index, by simp [Encoding.term, h]⟩
  | sort level =>
    intro depth h
    obtain ⟨bytes, hb⟩ := level_encodable params level h
    exact ⟨[2] ++ bytes, by simp [Encoding.term, hb]⟩
  | const name levels =>
    intro depth h
    obtain ⟨bytes, hb⟩ := levels_encodable params levels h
    exact ⟨[3] ++ Encoding.name name ++ bytes, by simp [Encoding.term, hb]⟩
  | app f a ihF ihA =>
    intro depth h
    simp only [Canonical.sourceScoped, Bool.and_eq_true] at h
    obtain ⟨fBytes, hf⟩ := ihF depth h.1
    obtain ⟨aBytes, ha⟩ := ihA depth h.2
    exact ⟨[4] ++ fBytes ++ aBytes, by simp [Encoding.term, hf, ha]⟩
  | lam ty body info ihT ihB =>
    intro depth h
    simp only [Canonical.sourceScoped, Bool.and_eq_true] at h
    obtain ⟨tBytes, ht⟩ := ihT depth h.1
    obtain ⟨bBytes, hb⟩ := ihB (depth+1) h.2
    exact ⟨[5, Encoding.binder info] ++ tBytes ++ bBytes, by simp [Encoding.term, ht, hb]⟩
  | forallE ty body info ihT ihB =>
    intro depth h
    simp only [Canonical.sourceScoped, Bool.and_eq_true] at h
    obtain ⟨tBytes, ht⟩ := ihT depth h.1
    obtain ⟨bBytes, hb⟩ := ihB (depth+1) h.2
    exact ⟨[6, Encoding.binder info] ++ tBytes ++ bBytes, by simp [Encoding.term, ht, hb]⟩
  | letE ty value body nondep ihT ihV ihB =>
    intro depth h
    simp only [Canonical.sourceScoped, Bool.and_eq_true] at h
    obtain ⟨tBytes, ht⟩ := ihT depth h.1.1
    obtain ⟨vBytes, hv⟩ := ihV depth h.1.2
    obtain ⟨bBytes, hb⟩ := ihB (depth+1) h.2
    exact ⟨[7, if nondep then 1 else 0] ++ tBytes ++ vBytes ++ bBytes,
      by simp [Encoding.term, ht, hv, hb]⟩
  | natLit n => intro depth h; exact ⟨_, rfl⟩
  | strLit text => intro depth h; exact ⟨_, rfl⟩
  | proj name index target ih =>
    intro depth h
    obtain ⟨bytes, hb⟩ := ih depth h
    exact ⟨[10] ++ Encoding.name name ++ Encoding.number index ++ bytes,
      by simp [Encoding.term, hb]⟩
  | unfolded source spine body ihS ihP ihB =>
    intro depth h
    simp [Canonical.sourceScoped] at h

/-- A successful raw observation is scoped at its recorded local depth. -/
theorem raw_scoped (params : List Lean.Name) (depth : Nat) (expression : Expr)
    (term : Canonical) (h : GoalPinSpecV2.raw params depth expression = .ok term) :
    term.sourceScoped params depth = true := by
  cases hf : expression.hasFVar with
  | true => simp [GoalPinSpecV2.raw, hf, bind, Except.bind] at h
  | false =>
    cases hm : expression.hasMVar with
    | true => simp [GoalPinSpecV2.raw, hf, hm, bind, Except.bind, Pure.pure, Except.pure] at h
    | false =>
      cases hr : reify expression with
      | none => simp [GoalPinSpecV2.raw, hf, hm, hr, bind, Except.bind, Pure.pure, Except.pure] at h
      | some candidate =>
        cases hu : GoalPinSpecV2.universesValid params candidate with
        | false => simp [GoalPinSpecV2.raw, hf, hm, hr, hu, bind, Except.bind, Pure.pure, Except.pure] at h
        | true =>
          cases hs : candidate.sourceScoped params depth with
          | false => simp [GoalPinSpecV2.raw, hf, hm, hr, hu, hs, bind, Except.bind, Pure.pure, Except.pure] at h
          | true =>
            have eq : candidate = term := by
              simpa [GoalPinSpecV2.raw, hf, hm, hr, hu, hs, bind, Except.bind,
                Pure.pure, Except.pure] using h
            subst candidate
            exact hs

theorem scoped_mono (params : List Lean.Name) (term : Canonical) :
    ∀ small large, small ≤ large → term.sourceScoped params small = true →
      term.sourceScoped params large = true := by
  induction term with
  | bvar index =>
    intro small large hle h
    simp only [Canonical.sourceScoped, decide_eq_true_eq] at h ⊢
    omega
  | sort level => intro small large hle h; exact h
  | const name levels => intro small large hle h; exact h
  | app f a ihF ihA =>
    intro small large hle h
    simp only [Canonical.sourceScoped, Bool.and_eq_true] at h ⊢
    exact ⟨ihF small large hle h.1, ihA small large hle h.2⟩
  | lam ty body info ihT ihB =>
    intro small large hle h
    simp only [Canonical.sourceScoped, Bool.and_eq_true] at h ⊢
    exact ⟨ihT small large hle h.1, ihB (small+1) (large+1) (by omega) h.2⟩
  | forallE ty body info ihT ihB =>
    intro small large hle h
    simp only [Canonical.sourceScoped, Bool.and_eq_true] at h ⊢
    exact ⟨ihT small large hle h.1, ihB (small+1) (large+1) (by omega) h.2⟩
  | letE ty value body nondep ihT ihV ihB =>
    intro small large hle h
    simp only [Canonical.sourceScoped, Bool.and_eq_true] at h ⊢
    exact ⟨⟨ihT small large hle h.1.1, ihV small large hle h.1.2⟩,
      ihB (small+1) (large+1) (by omega) h.2⟩
  | natLit n => intro small large hle h; rfl
  | strLit text => intro small large hle h; rfl
  | proj name index target ih => intro small large hle h; exact ih small large hle h
  | unfolded source spine body ihS ihP ihB =>
    intro small large hle h
    simp [Canonical.sourceScoped] at h

/-- A raw observation remains encodable under any larger binder depth. -/
theorem raw_encodable (params : List Lean.Name) (small large : Nat) (expression : Expr)
    (term : Canonical) (hle : small ≤ large)
    (h : GoalPinSpecV2.raw params small expression = .ok term) :
    ∃ bytes, Encoding.term large term = some bytes :=
  term_encodable params term large (scoped_mono params term small large hle
    (raw_scoped params small expression term h))

theorem listOf_encodable {A : Type} (encode : A → Option (List Nat)) (items : List A)
    (h : ∀ item ∈ items, ∃ bytes, encode item = some bytes) :
    ∃ bytes, GoalPinSpecV2.EncodingV2.listOf encode items = some bytes := by
  induction items with
  | nil => exact ⟨[0], rfl⟩
  | cons item items ih =>
    obtain ⟨first, hf⟩ := h item (by simp)
    have tail : ∀ item ∈ items, ∃ bytes, encode item = some bytes := by
      intro item hm
      exact h item (by simp [hm])
    obtain ⟨rest, hr⟩ := ih tail
    exact ⟨[1] ++ Encoding.number first.length ++ first ++ rest,
      by simp [GoalPinSpecV2.EncodingV2.listOf, hf, hr]⟩

theorem label_encodable (lab : GoalPinSpecV2.Label)
    (h : ∀ term ∈ lab.rawSyntax,
      ∃ bytes, Encoding.term ((lab.numbers[1]?).getD 0) term = some bytes) :
    ∃ bytes, GoalPinSpecV2.EncodingV2.labelBytes lab = some bytes := by
  obtain ⟨names, hn⟩ := listOf_encodable (fun n => some (Encoding.name n)) lab.names
    (by intro n hm; exact ⟨_, rfl⟩)
  obtain ⟨numbers, hi⟩ := listOf_encodable (fun n => some (Encoding.number n)) lab.numbers
    (by intro n hm; exact ⟨_, rfl⟩)
  obtain ⟨terms, ht⟩ := listOf_encodable (Encoding.term ((lab.numbers[1]?).getD 0)) lab.rawSyntax h
  exact ⟨Encoding.number lab.tag ++ names ++ numbers ++ terms,
    by simp [GoalPinSpecV2.EncodingV2.labelBytes, hn, hi, ht]⟩

def AllLabels (tree : GoalPinSpecV2.Tree) : Prop :=
  ∀ lab children, GoalPinSpecV2.Subtree (.node lab children) tree →
    ∃ bytes, GoalPinSpecV2.EncodingV2.labelBytes lab = some bytes

theorem tree_bytes_from_labels (tree : GoalPinSpecV2.Tree) (good : AllLabels tree) :
    ∃ bytes, GoalPinSpecV2.EncodingV2.treeBytes tree = some bytes := by
  apply GoalPinSpecV2.Tree.rec
    (motive_1 := fun tree => AllLabels tree →
      ∃ bytes, GoalPinSpecV2.EncodingV2.treeBytes tree = some bytes)
    (motive_2 := fun trees => (∀ tree ∈ trees, AllLabels tree) →
      ∃ bytes, GoalPinSpecV2.EncodingV2.forestBytes trees = some bytes)
    ?_ ?_ ?_ tree good
  · intro lab children ih all
    obtain ⟨first, hf⟩ := all lab children .root
    have childGood : ∀ tree ∈ children, AllLabels tree := by
      intro child member inner descendants subtree
      exact all inner descendants (.descend member subtree)
    obtain ⟨rest, hr⟩ := ih childGood
    exact ⟨Encoding.number first.length ++ first ++ rest,
      by simp [GoalPinSpecV2.EncodingV2.treeBytes, hf, hr]⟩
  · intro _
    exact ⟨[0], rfl⟩
  · intro head tail ihHead ihTail all
    have headGood := all head (by simp)
    have tailGood : ∀ tree ∈ tail, AllLabels tree := by
      intro tree member
      exact all tree (by simp [member])
    obtain ⟨first, hf⟩ := ihHead headGood
    obtain ⟨rest, hr⟩ := ihTail tailGood
    exact ⟨[1] ++ Encoding.number first.length ++ first ++ rest,
      by simp [GoalPinSpecV2.EncodingV2.forestBytes, hf, hr]⟩

theorem encode_from_labels (tree : GoalPinSpecV2.Tree) (good : AllLabels tree) :
    ∃ bytes, GoalPinSpecV2.EncodingV2.encode tree = some bytes := by
  obtain ⟨bytes, hb⟩ := tree_bytes_from_labels tree good
  exact ⟨[71, 80, 2, 0] ++ bytes, by simp [GoalPinSpecV2.EncodingV2.encode, hb]⟩


end Solidity.GoalPins.Encode
