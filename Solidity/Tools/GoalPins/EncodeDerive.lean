import Solidity.Tools.GoalPins.EncodeTerms

open Lean Solidity.Goals.GoalPinSpec Solidity.Goals

namespace Solidity.GoalPins.Encode

theorem label_good (t : GoalPinSpecV2.Task) (tag : Nat) (names : List Lean.Name)
    (numbers : List Nat) (extras : List Canonical) (lab : GoalPinSpecV2.Label)
    (extraGood : ∀ term ∈ extras, ∃ bytes, Encoding.term t.locals.length term = some bytes)
    (h : GoalPinSpecV2.label t tag names numbers extras = .ok lab) :
    ∃ bytes, GoalPinSpecV2.EncodingV2.labelBytes lab = some bytes := by
  cases hr : GoalPinSpecV2.raw t.params t.locals.length (GoalPinSpecV2.erase t.expression) with
  | error err => simp [GoalPinSpecV2.label, hr, bind, Except.bind] at h
  | ok source =>
    have eq : (⟨tag, t.params ++ names, t.params.length :: t.locals.length :: numbers,
        source :: extras⟩ : GoalPinSpecV2.Label) = lab := by
      simpa [GoalPinSpecV2.label, hr, bind, Except.bind, Pure.pure, Except.pure] using h
    subst lab
    apply label_encodable
    intro term member
    simp only [List.mem_cons] at member
    rcases member with rfl | member
    · simpa using raw_encodable t.params t.locals.length t.locals.length
        (GoalPinSpecV2.erase t.expression) term (Nat.le_refl _) hr
    · simpa using extraGood term member

theorem folded_good (t : GoalPinSpecV2.Task) (ci : ConstantInfo)
    (args : List GoalPinSpecV2.Task) (lab : GoalPinSpecV2.Label)
    (tasks : List GoalPinSpecV2.Task)
    (h : GoalPinSpecV2.folded t ci args = .ok (lab, tasks)) :
    ∃ bytes, GoalPinSpecV2.EncodingV2.labelBytes lab = some bytes := by
  cases hr : GoalPinSpecV2.raw ci.levelParams 0 ci.type with
  | error err => simp [GoalPinSpecV2.folded, hr, bind, Except.bind] at h
  | ok ty =>
    cases hl : GoalPinSpecV2.label t 1 (ci.name :: ci.levelParams) [ci.levelParams.length] [ty] with
    | error err => simp [GoalPinSpecV2.folded, hr, hl, bind, Except.bind] at h
    | ok found =>
      have pair : found = lab ∧ (args ++ if t.active.contains ci.name then [] else
          [GoalPinSpecV2.template t ci ci.type]) = tasks := by
        simpa [GoalPinSpecV2.folded, hr, hl, bind, Except.bind, Pure.pure, Except.pure] using h
      have eq : found = lab := pair.1
      subst found
      apply label_good t 1 (ci.name :: ci.levelParams) [ci.levelParams.length] [ty] lab
      · intro term member
        simp only [List.mem_singleton] at member
        subst term
        exact raw_encodable ci.levelParams 0 t.locals.length ci.type ty (Nat.zero_le _) hr
      · exact hl

theorem mapM_raw_good (params : List Lean.Name) (depth : Nat) :
    ∀ (expressions : List Expr) (terms : List Canonical),
      expressions.mapM (GoalPinSpecV2.raw params depth) = .ok terms →
      ∀ term ∈ terms, ∃ bytes, Encoding.term depth term = some bytes := by
  intro expressions
  induction expressions with
  | nil =>
    intro terms h term member
    simp [Pure.pure, Except.pure] at h
    subst terms
    simp at member
  | cons expression expressions ih =>
    intro terms h term member
    cases hr : GoalPinSpecV2.raw params depth expression with
    | error err => simp [List.mapM_cons, hr, bind, Except.bind] at h
    | ok first =>
      cases hs : expressions.mapM (GoalPinSpecV2.raw params depth) with
      | error err => simp [List.mapM_cons, hr, hs, bind, Except.bind] at h
      | ok rest =>
        have eq : first :: rest = terms := by
          simpa [List.mapM_cons, hr, hs, bind, Except.bind, Pure.pure, Except.pure] using h
        subst terms
        simp only [List.mem_cons] at member
        rcases member with rfl | member
        · exact raw_encodable params depth depth expression term (Nat.le_refl _) hr
        · exact ih rest hs term member

theorem signature_good (env : Environment) (t : GoalPinSpecV2.Task) (owner : InductiveVal)
    (levels : List Level) (args : List Expr) (name : Lean.Name) (sig : GoalPinSpecV2.Signature)
    (h : GoalPinSpecV2.signature env t owner levels args name = .ok sig) :
    (∃ bytes, Encoding.term t.locals.length sig.source = some bytes) ∧
    (∀ term ∈ sig.requestedIndices, ∃ bytes, Encoding.term t.locals.length term = some bytes) := by
  simp only [GoalPinSpecV2.signature, bind, Except.bind, Pure.pure, Except.pure] at h
  cases hc : env.toKernelEnv.find? name with
  | none =>
    simp [hc] at h
  | some ci =>
    simp only [hc] at h
    cases hu : ci.isUnsafe with
    | true => simp [hu] at h
    | false =>
      simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
      cases hl : (ci.levelParams.length != levels.length) with
      | true => simp [hl] at h
      | false =>
        simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
        cases hr : GoalPinSpecV2.raw ci.levelParams 0 ci.type with
        | error err => simp [hr] at h
        | ok source =>
          simp only [hr] at h
          cases hi : (args.drop owner.numParams |>.take owner.numIndices).mapM
              (GoalPinSpecV2.raw t.params t.locals.length) with
          | error err => simp [hi] at h
          | ok indices =>
            simp only [hi, Except.ok.injEq] at h
            cases h
            constructor
            · exact raw_encodable ci.levelParams 0 t.locals.length ci.type source (Nat.zero_le _) hr
            · exact mapM_raw_good t.params t.locals.length _ indices hi

theorem signatures_good (env : Environment) (t : GoalPinSpecV2.Task) (owner : InductiveVal)
    (levels : List Level) (args : List Expr) : ∀ (names : List Lean.Name) (sigs : List GoalPinSpecV2.Signature),
    names.mapM (GoalPinSpecV2.signature env t owner levels args) = .ok sigs →
    ∀ sig ∈ sigs,
      (∃ bytes, Encoding.term t.locals.length sig.source = some bytes) ∧
      (∀ term ∈ sig.requestedIndices, ∃ bytes, Encoding.term t.locals.length term = some bytes) := by
  intro names
  induction names with
  | nil =>
    intro sigs h sig member
    simp [Pure.pure, Except.pure] at h
    subst sigs
    simp at member
  | cons name names ih =>
    intro sigs h sig member
    cases hr : GoalPinSpecV2.signature env t owner levels args name with
    | error err => simp [List.mapM_cons, hr, bind, Except.bind] at h
    | ok first =>
      cases hs : names.mapM (GoalPinSpecV2.signature env t owner levels args) with
      | error err => simp [List.mapM_cons, hr, hs, bind, Except.bind] at h
      | ok rest =>
        have eq : first :: rest = sigs := by
          simpa [List.mapM_cons, hr, hs, bind, Except.bind, Pure.pure, Except.pure] using h
        subst sigs
        simp only [List.mem_cons] at member
        rcases member with rfl | member
        · exact signature_good env t owner levels args name sig hr
        · exact ih rest hs sig member

theorem signature_extras_good (t : GoalPinSpecV2.Task) (sigs : List GoalPinSpecV2.Signature)
    (good : ∀ sig ∈ sigs,
      (∃ bytes, Encoding.term t.locals.length sig.source = some bytes) ∧
      (∀ term ∈ sig.requestedIndices, ∃ bytes, Encoding.term t.locals.length term = some bytes)) :
    ∀ term ∈ sigs.map (·.source) ++ sigs.flatMap (·.requestedIndices),
      ∃ bytes, Encoding.term t.locals.length term = some bytes := by
  intro term member
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at member
  rcases member with ⟨sig, hm, rfl⟩ | ⟨sig, hm, ht⟩
  · exact (good sig hm).1
  · exact (good sig hm).2 term ht

theorem signature_label_good (t : GoalPinSpecV2.Task) (tag : Nat) (names : List Lean.Name)
    (numbers : List Nat) (params : List Lean.Name) (ty : Expr) (source : Canonical)
    (sigs : List GoalPinSpecV2.Signature) (lab : GoalPinSpecV2.Label)
    (rawType : GoalPinSpecV2.raw params 0 ty = .ok source)
    (good : ∀ sig ∈ sigs,
      (∃ bytes, Encoding.term t.locals.length sig.source = some bytes) ∧
      (∀ term ∈ sig.requestedIndices, ∃ bytes, Encoding.term t.locals.length term = some bytes))
    (h : GoalPinSpecV2.label t tag names numbers
      (source :: sigs.map (·.source) ++ sigs.flatMap (·.requestedIndices)) = .ok lab) :
    ∃ bytes, GoalPinSpecV2.EncodingV2.labelBytes lab = some bytes := by
  apply label_good t tag names numbers
    (source :: sigs.map (·.source) ++ sigs.flatMap (·.requestedIndices)) lab
  · intro term member
    change term ∈ source :: (sigs.map (·.source) ++ sigs.flatMap (·.requestedIndices)) at member
    simp only [List.mem_cons] at member
    rcases member with rfl | member
    · exact raw_encodable params 0 t.locals.length ty term (Nat.zero_le _) rawType
    · exact signature_extras_good t sigs good term member
  · exact h

theorem two_raw_label_good (t : GoalPinSpecV2.Task) (tag : Nat) (names : List Lean.Name)
    (numbers : List Nat) (params : List Lean.Name) (ty value : Expr) (source body : Canonical)
    (lab : GoalPinSpecV2.Label)
    (rawType : GoalPinSpecV2.raw params 0 ty = .ok source)
    (rawValue : GoalPinSpecV2.raw params 0 value = .ok body)
    (h : GoalPinSpecV2.label t tag names numbers [source, body] = .ok lab) :
    ∃ bytes, GoalPinSpecV2.EncodingV2.labelBytes lab = some bytes := by
  apply label_good t tag names numbers [source, body] lab
  · intro term member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact raw_encodable params 0 t.locals.length ty term (Nat.zero_le _) rawType
    · exact raw_encodable params 0 t.locals.length value term (Nat.zero_le _) rawValue
  · exact h

theorem one_raw_label_good (t : GoalPinSpecV2.Task) (tag : Nat) (names : List Lean.Name)
    (numbers : List Nat) (params : List Lean.Name) (ty : Expr) (source : Canonical)
    (lab : GoalPinSpecV2.Label)
    (rawType : GoalPinSpecV2.raw params 0 ty = .ok source)
    (h : GoalPinSpecV2.label t tag names numbers [source] = .ok lab) :
    ∃ bytes, GoalPinSpecV2.EncodingV2.labelBytes lab = some bytes := by
  apply label_good t tag names numbers [source] lab
  · intro term member
    simp only [List.mem_singleton] at member
    subst term
    exact raw_encodable params 0 t.locals.length ty source (Nat.zero_le _) rawType
  · exact h

theorem inspect_scoped (env : Environment) (name : Lean.Name) (d : Definition)
    (h : inspectIn env name = .ok d) :
    d.type.sourceScoped d.levelParams 0 = true ∧ d.value.sourceScoped d.levelParams 0 = true := by
  simp only [inspectIn, bind, Except.bind, Pure.pure, Except.pure] at h
  repeat' (split at h <;> try simp_all)
  all_goals cases h; assumption

theorem root_label_good (env : Environment) (name : Lean.Name)
    (lab : GoalPinSpecV2.Label) (task : GoalPinSpecV2.Task)
    (h : GoalPinSpecV2.root env name = .ok (lab, task)) :
    ∃ bytes, GoalPinSpecV2.EncodingV2.labelBytes lab = some bytes := by
  simp only [GoalPinSpecV2.root, bind, Except.bind, Pure.pure, Except.pure] at h
  cases hi : inspectIn env name with
  | error err => simp [hi, Except.mapError] at h
  | ok d =>
    have scopeProof := inspect_scoped env name d hi
    simp only [hi, Except.mapError] at h
    repeat' (split at h <;> try simp_all)
    obtain ⟨labelEq, _⟩ := h
    subst lab
    apply label_encodable
    intro term member
    change term ∈ [Canonical.const name (d.levelParams.map Level.param), d.type, d.value] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with first | second | third
    · subst term
      have paramsValid : (d.levelParams.map Level.param).all (validLevel d.levelParams) = true := by
        simp only [List.all_eq_true, List.mem_map]
        rintro x ⟨n, hn, rfl⟩
        simpa [validLevel] using hn
      exact term_encodable d.levelParams _ 0 paramsValid
    · subst term
      exact term_encodable d.levelParams d.type 0 scopeProof.1
    · subst term
      exact term_encodable d.levelParams d.value 0 scopeProof.2

theorem nonconst_label_good (env : Environment) (fuel : Nat) (t : GoalPinSpecV2.Task)
    (lab : GoalPinSpecV2.Label) (tasks : List GoalPinSpecV2.Task)
    (notConst : ∀ name levels, (GoalPinSpecV2.erase t.expression).getAppFn ≠ .const name levels)
    (h : GoalPinSpecV2.step env fuel t = .ok (lab, tasks)) :
    ∃ bytes, GoalPinSpecV2.EncodingV2.labelBytes lab = some bytes := by
  simp only [GoalPinSpecV2.step, bind, Except.bind, Pure.pure, Except.pure] at h
  repeat' (split at h <;> try simp_all)
  all_goals try (apply label_good t 0 [] [] [] lab <;> simp_all)

theorem const_def_label_good (env : Environment) (fuel : Nat) (t : GoalPinSpecV2.Task)
    (name : Lean.Name) (levels : List Level) (d : DefinitionVal)
    (lab : GoalPinSpecV2.Label) (tasks : List GoalPinSpecV2.Task)
    (head : (GoalPinSpecV2.erase t.expression).getAppFn = .const name levels)
    (found : env.toKernelEnv.find? name = some (.defnInfo d))
    (h : GoalPinSpecV2.step env fuel t = .ok (lab, tasks)) :
    ∃ bytes, GoalPinSpecV2.EncodingV2.labelBytes lab = some bytes := by
  simp only [GoalPinSpecV2.step, bind, Except.bind, Pure.pure, Except.pure, head, found] at h
  repeat' (split at h <;> try simp_all)
  all_goals first
    | solve | apply two_raw_label_good t _ _ _ d.levelParams d.type d.value _ _ lab <;> assumption
    | solve | apply folded_good t (.defnInfo d) _ lab tasks <;> assumption

theorem signatures_append_good (env : Environment) (t : GoalPinSpecV2.Task) (owner : InductiveVal)
    (levels : List Level) (args : List Expr) (first second : List Lean.Name)
    (sigs : List GoalPinSpecV2.Signature)
    (h : (do
      let left ← first.mapM (GoalPinSpecV2.signature env t owner levels args)
      (left ++ ·) <$> second.mapM (GoalPinSpecV2.signature env t owner levels args)) = .ok sigs) :
    ∀ sig ∈ sigs,
      (∃ bytes, Encoding.term t.locals.length sig.source = some bytes) ∧
      (∀ term ∈ sig.requestedIndices, ∃ bytes, Encoding.term t.locals.length term = some bytes) := by
  apply signatures_good env t owner levels args (first ++ second) sigs
  simpa only [List.mapM_append, bind, Except.bind, Functor.map, Except.map, Pure.pure, Except.pure] using h

theorem const_induct_label_good (env : Environment) (fuel : Nat) (t : GoalPinSpecV2.Task)
    (name : Lean.Name) (levels : List Level) (d : InductiveVal)
    (lab : GoalPinSpecV2.Label) (tasks : List GoalPinSpecV2.Task)
    (head : (GoalPinSpecV2.erase t.expression).getAppFn = .const name levels)
    (found : env.toKernelEnv.find? name = some (.inductInfo d))
    (h : GoalPinSpecV2.step env fuel t = .ok (lab, tasks)) :
    ∃ bytes, GoalPinSpecV2.EncodingV2.labelBytes lab = some bytes := by
  simp only [GoalPinSpecV2.step, bind, Except.bind, Pure.pure, Except.pure, head, found] at h
  repeat' (split at h <;> try simp_all)
  all_goals try (first
    | solve | apply one_raw_label_good t _ _ _ d.levelParams d.type _ lab <;> assumption
    | solve | apply folded_good t (.inductInfo d) _ lab tasks <;> assumption)
  all_goals
    refine signature_label_good t ?_ ?_ ?_ d.levelParams d.type ?_ ?_ lab ?_ ?_ ?_
    rotate_left 7
    · assumption
    · assumption
    · refine signatures_append_good env { t with active := name :: t.active } d levels
        (GoalPinSpecV2.erase t.expression).getAppArgs.toList ?_ ?_ _ ?_
      rotate_left 2
      · assumption

theorem const_other_label_good (env : Environment) (fuel : Nat) (t : GoalPinSpecV2.Task)
    (name : Lean.Name) (levels : List Level) (ci : ConstantInfo)
    (lab : GoalPinSpecV2.Label) (tasks : List GoalPinSpecV2.Task)
    (head : (GoalPinSpecV2.erase t.expression).getAppFn = .const name levels)
    (found : env.toKernelEnv.find? name = some ci)
    (notDef : ∀ d, ci ≠ .defnInfo d)
    (notInduct : ∀ d, ci ≠ .inductInfo d)
    (h : GoalPinSpecV2.step env fuel t = .ok (lab, tasks)) :
    ∃ bytes, GoalPinSpecV2.EncodingV2.labelBytes lab = some bytes := by
  cases ci <;> simp_all
  all_goals
    simp only [GoalPinSpecV2.step, bind, Except.bind, Pure.pure, Except.pure, head, found] at h
    repeat' (split at h <;> try simp_all)
    all_goals
      refine folded_good t ?_ ?_ lab tasks ?_
      rotate_left 2
      assumption

theorem step_label_good (env : Environment) (fuel : Nat) (t : GoalPinSpecV2.Task)
    (lab : GoalPinSpecV2.Label) (tasks : List GoalPinSpecV2.Task)
    (h : GoalPinSpecV2.step env fuel t = .ok (lab, tasks)) :
    ∃ bytes, GoalPinSpecV2.EncodingV2.labelBytes lab = some bytes := by
  by_cases isConst : ∃ name levels, (GoalPinSpecV2.erase t.expression).getAppFn = .const name levels
  · obtain ⟨name, levels, head⟩ := isConst
    cases found : env.toKernelEnv.find? name with
    | none =>
      simp only [GoalPinSpecV2.step, bind, Except.bind, head, found] at h
      repeat' (split at h <;> try simp_all)
    | some ci =>
      by_cases isDef : ∃ d, ci = .defnInfo d
      · obtain ⟨d, rfl⟩ := isDef
        exact const_def_label_good env fuel t name levels d lab tasks head found h
      · by_cases isInduct : ∃ d, ci = .inductInfo d
        · obtain ⟨d, rfl⟩ := isInduct
          exact const_induct_label_good env fuel t name levels d lab tasks head found h
        · have notDef : ∀ d, ci ≠ .defnInfo d := by
            intro d eq; exact isDef ⟨d, eq⟩
          have notInduct : ∀ d, ci ≠ .inductInfo d := by
            intro d eq; exact isInduct ⟨d, eq⟩
          exact const_other_label_good env fuel t name levels ci lab tasks head found notDef notInduct h
  · apply nonconst_label_good env fuel t lab tasks
    · intro name levels head
      exact isConst ⟨name, levels, head⟩
    · exact h

theorem collect_mem : ∀ (values : List (Except GoalPinSpecV2.Error GoalPinSpecV2.Tree)) trees,
    GoalPinSpecV2.collect values = .ok trees → ∀ tree ∈ trees, .ok tree ∈ values := by
  intro values
  induction values with
  | nil =>
    intro trees h tree member
    simp [GoalPinSpecV2.collect] at h
    subst trees
    simp at member
  | cons value values ih =>
    intro trees h tree member
    cases value with
    | error err => simp [GoalPinSpecV2.collect] at h
    | ok first =>
      cases hc : GoalPinSpecV2.collect values with
      | error err => simp [GoalPinSpecV2.collect, hc, Except.map] at h
      | ok rest =>
        have eq : first :: rest = trees := by
          simpa [GoalPinSpecV2.collect, hc, Except.map] using h
        subst trees
        simp only [List.mem_cons] at member ⊢
        rcases member with rfl | member
        · exact Or.inl rfl
        · exact Or.inr (ih rest hc tree member)

theorem derive_allLabels (env : Environment) (fuel : Nat) :
    ∀ task tree, Solidity.GoalPins.derive env fuel task = .ok tree → AllLabels tree := by
  induction fuel with
  | zero =>
    intro task tree h
    simp [Solidity.GoalPins.derive] at h
  | succ fuel ih =>
    intro task tree h
    cases hs : GoalPinSpecV2.step env fuel task with
    | error err => simp [Solidity.GoalPins.derive, hs, bind, Except.bind] at h
    | ok pair =>
      rcases pair with ⟨lab, tasks⟩
      cases hc : GoalPinSpecV2.collect (tasks.map (Solidity.GoalPins.derive env fuel)) with
      | error err => simp [Solidity.GoalPins.derive, hs, hc, bind, Except.bind] at h
      | ok trees =>
        have eq : GoalPinSpecV2.Tree.node lab trees = tree := by
          simpa [Solidity.GoalPins.derive, hs, hc, bind, Except.bind, Pure.pure, Except.pure] using h
        subst tree
        intro inner children subtree
        cases subtree with
        | root => exact step_label_good env fuel task lab tasks hs
        | descend member subtree =>
          have present := collect_mem _ _ hc _ member
          obtain ⟨childTask, childMember, childEq⟩ := List.mem_map.mp present
          have good := ih childTask _ childEq
          exact good inner children subtree

theorem success_encodes (env : Environment) (fuel : Nat) (name : Lean.Name)
    (tree : GoalPinSpecV2.Tree) (graph : GoalPinSpecV2.RootGraph env fuel name (.ok tree)) :
    ∃ bytes, GoalPinSpecV2.EncodingV2.encode tree = some bytes := by
  unfold GoalPinSpecV2.RootGraph at graph
  cases hr : GoalPinSpecV2.root env name with
  | error err => simp [hr] at graph
  | ok pair =>
    rcases pair with ⟨lab, task⟩
    simp only [hr] at graph
    obtain ⟨body, derived, result⟩ := graph
    cases body with
    | error err => simp [Except.map] at result
    | ok inner =>
      have eval : Solidity.GoalPins.derive env fuel task = .ok inner :=
        Solidity.GoalPins.derive_complete env fuel derived
      have innerGood := derive_allLabels env fuel task inner eval
      have eq : GoalPinSpecV2.Tree.node lab [inner] = tree := by
        simpa [Except.map] using result.symm
      subst tree
      apply encode_from_labels
      intro subLab children subtree
      cases subtree with
      | root => exact root_label_good env name lab task hr
      | descend member subtree =>
        simp only [List.mem_singleton] at member
        subst inner
        exact innerGood subLab children subtree


end Solidity.GoalPins.Encode
