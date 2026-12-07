import Solidity.Goals.GoalPinsSpec

/-! Exact graph invariance under membership-equivalent active-name lists. -/
namespace Solidity.GoalPins.ActiveMembership
open Lean Solidity.Goals.GoalPinSpecV2

theorem erase_idem (e : Expr) : erase (erase e) = erase e := by
  induction e <;> simp only [erase, *]
theorem step_erase (env : Environment) (fuel : Nat) (t : Task) :
    step env fuel { t with expression := erase t.expression } = step env fuel t := by
  cases t
  simp only [step, inferred, label, folded, argumentTasks, child, template,
    erase_idem]
  rfl

def TaskRel (a b : Task) : Prop :=
  a.params = b.params ∧ a.locals = b.locals ∧
  a.expression = b.expression ∧ ∀ n, a.active.contains n = b.active.contains n

def SignatureRel (a b : Signature) : Prop :=
  a.params = b.params ∧ a.source = b.source ∧
  a.requestedIndices = b.requestedIndices ∧
  TaskRel a.original b.original ∧ TaskRel a.instantiated b.instantiated

def ResultRel (R : α → β → Prop) : Except Error α → Except Error β → Prop
  | .error e, .error f => e = f
  | .ok a, .ok b => R a b
  | _, _ => False

def PayloadRel (a b : Label × List Task) : Prop :=
  a.1 = b.1 ∧ Pointwise TaskRel a.2 b.2

theorem result_of_eq {x y : Except Error α} (h : x = y) : ResultRel Eq x y := by
  subst y
  cases x <;> rfl

theorem result_bind {R : α → β → Prop} {S : γ → δ → Prop}
    {x : Except Error α} {y : Except Error β}
    {f : α → Except Error γ} {g : β → Except Error δ}
    (h : ResultRel R x y)
    (next : ∀ a b, R a b → ResultRel S (f a) (g b)) :
    ResultRel S (x.bind f) (y.bind g) := by
  cases x with
  | error e =>
    cases y with
    | error f =>
      change e = f at h
      subst f
      rfl
    | ok b => cases h
  | ok a =>
    cases y with
    | error f => cases h
    | ok b => exact next a b h

theorem mapM_rel {R : β → γ → Prop} (f : α → Except Error β)
    (g : α → Except Error γ) (one : ∀ a, ResultRel R (f a) (g a)) :
    ∀ xs : List α, ResultRel (Pointwise R) (xs.mapM f) (xs.mapM g) := by
  intro xs
  induction xs with
  | nil => exact Pointwise.nil
  | cons a xs ih =>
    simp only [List.mapM_cons]
    apply result_bind (one a)
    intro b c hbc
    apply result_bind ih
    intro bs cs hrest
    exact Pointwise.cons hbc hrest

theorem pointwise_append {R : α → β → Prop} {as cs : List α} {bs ds : List β}
    (h : Pointwise R as bs) (k : Pointwise R cs ds) :
    Pointwise R (as ++ cs) (bs ++ ds) := by
  induction h with
  | nil => exact k
  | cons one rest ih => exact Pointwise.cons one ih

theorem pointwise_map {R : β → γ → Prop} (f : α → β) (g : α → γ)
    (one : ∀ a, R (f a) (g a)) (xs : List α) :
    Pointwise R (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact Pointwise.nil
  | cons a xs ih => exact Pointwise.cons (one a) ih

theorem pointwise_map_eq {R : α → β → Prop} {as : List α} {bs : List β}
    (h : Pointwise R as bs) (f : α → γ) (g : β → γ)
    (one : ∀ a b, R a b → f a = g b) : as.map f = bs.map g := by
  induction h with
  | nil => rfl
  | @cons a b as bs hab rest ih =>
    simp only [List.map_cons, one a b hab, ih]

theorem pointwise_flatMap {R : α → β → Prop} {S : γ → δ → Prop}
    {as : List α} {bs : List β} (h : Pointwise R as bs)
    (f : α → List γ) (g : β → List δ)
    (one : ∀ a b, R a b → Pointwise S (f a) (g b)) :
    Pointwise S (as.flatMap f) (bs.flatMap g) := by
  induction h with
  | nil => exact Pointwise.nil
  | @cons a b as bs hab rest ih =>
    exact pointwise_append (one a b hab) ih

theorem task_child {a b : Task} (h : TaskRel a b) (e : Expr) :
    TaskRel (child a e) (child b e) :=
  ⟨h.1, h.2.1, rfl, h.2.2.2⟩

theorem task_prepend {a b : Task} (h : TaskRel a b) (n : Lean.Name) :
    TaskRel { a with active := n :: a.active } { b with active := n :: b.active } :=
  ⟨h.1, h.2.1, h.2.2.1, (fun k => by simp only [List.contains_cons, h.2.2.2 k])⟩

theorem task_binder {a b : Task} (h : TaskRel a b) (ty body : Expr) (bi : BinderInfo) :
    TaskRel { a with locals := ⟨ty, bi⟩ :: a.locals, expression := body }
      { b with locals := ⟨ty, bi⟩ :: b.locals, expression := body } :=
  ⟨h.1, congrArg (fun xs => (⟨ty, bi⟩ : Local) :: xs) h.2.1, rfl, h.2.2.2⟩

theorem task_template {a b : Task} (h : TaskRel a b) (ci : ConstantInfo) (e : Expr) :
    TaskRel (template a ci e) (template b ci e) :=
  ⟨rfl, rfl, rfl, (fun k => by simp only [template, List.contains_cons, h.2.2.2 k])⟩

theorem task_inferred {a b : Task} (h : TaskRel a b) (env : Environment) :
    inferred env a = inferred env b := by
  simp only [inferred, h.2.1, h.2.2.1]

theorem task_label {a b : Task} (h : TaskRel a b) (tag : Nat)
    (names : List Lean.Name) (numbers : List Nat)
    (extras : List Solidity.Goals.GoalPinSpec.Canonical) :
    label a tag names numbers extras = label b tag names numbers extras := by
  simp only [label, h.1, h.2.1, h.2.2.1]

theorem task_arguments {a b : Task} (h : TaskRel a b) (e : Expr) :
    Pointwise TaskRel (argumentTasks a e) (argumentTasks b e) :=
  pointwise_map (child a) (child b) (task_child h) e.getAppArgs.toList

theorem signature_simulation (env : Environment) {a b : Task} (h : TaskRel a b)
    (owner : InductiveVal) (levels : List Level) (args : List Expr) (n : Lean.Name) :
    ResultRel SignatureRel (signature env a owner levels args n)
      (signature env b owner levels args n) := by
  rcases a with ⟨ps, ls, active, e⟩
  rcases b with ⟨qs, ms, running, f⟩
  rcases h with ⟨hp, hl, he, ha⟩
  cases hp
  cases hl
  cases he
  change ∀ n, active.contains n = running.contains n at ha
  have hm : ∀ n, n ∈ active ↔ n ∈ running := by
    intro n
    simpa only [List.contains_iff] using Bool.eq_iff_iff.mp (ha n)
  cases hc : env.toKernelEnv.find? n with
  | none => simp [signature, hc, ResultRel]
  | some ci =>
    by_cases hs : ci.isUnsafe
    · simp [signature, hc, hs, ResultRel, bind, Except.bind]
    · by_cases hu : ci.levelParams.length != levels.length
      · simp [signature, hc, hs, hu, ResultRel, bind, Except.bind, Pure.pure, Except.pure]
      · cases hr : raw ci.levelParams 0 ci.type <;>
          cases hi : ((args.drop owner.numParams).take owner.numIndices).mapM
            (raw ps ls.length) <;>
          simp [signature, hc, hs, hu, hr, hi, ResultRel, SignatureRel,
            TaskRel, template, hm, bind, Except.bind, Pure.pure, Except.pure]

theorem signatures_simulation (env : Environment) {a b : Task} (h : TaskRel a b)
    (owner : InductiveVal) (levels : List Level) (args : List Expr)
    (names : List Lean.Name) :
    ResultRel (Pointwise SignatureRel)
      (names.mapM (signature env a owner levels args))
      (names.mapM (signature env b owner levels args)) :=
  mapM_rel _ _ (signature_simulation env h owner levels args) names

theorem signature_children {as bs : List Signature} (h : Pointwise SignatureRel as bs) :
    Pointwise TaskRel (as.flatMap (fun s => [s.original, s.instantiated]))
      (bs.flatMap (fun s => [s.original, s.instantiated])) := by
  apply pointwise_flatMap h
  intro a b hab
  exact Pointwise.cons hab.2.2.2.1 (Pointwise.cons hab.2.2.2.2 Pointwise.nil)

theorem signature_metadata {as bs : List Signature} (h : Pointwise SignatureRel as bs) :
    as.map (·.params) = bs.map (·.params) ∧
    as.map (·.source) = bs.map (·.source) ∧
    as.map (·.requestedIndices) = bs.map (·.requestedIndices) :=
  ⟨pointwise_map_eq h _ _ (fun _ _ hab => hab.1),
   pointwise_map_eq h _ _ (fun _ _ hab => hab.2.1),
   pointwise_map_eq h _ _ (fun _ _ hab => hab.2.2.1)⟩

theorem folded_simulation {a b : Task} (h : TaskRel a b) (ci : ConstantInfo)
    {as bs : List Task} (args : Pointwise TaskRel as bs) :
    ResultRel PayloadRel (folded a ci as) (folded b ci bs) := by
  have next : Pointwise TaskRel
      (if a.active.contains ci.name then [] else [template a ci ci.type])
      (if b.active.contains ci.name then [] else [template b ci ci.type]) := by
    rw [h.2.2.2 _]
    split
    · exact Pointwise.nil
    · exact Pointwise.cons (task_template h ci ci.type) Pointwise.nil
  unfold folded
  apply result_bind (result_of_eq rfl)
  intro ty other same
  subst other
  apply result_bind (result_of_eq (task_label h 1
    (ci.name :: ci.levelParams) [ci.levelParams.length] [ty]))
  intro lab other same
  exact ⟨same, pointwise_append args next⟩


theorem definition_children {a b : Task} (h : TaskRel a b)
    (n : Lean.Name) (ci : ConstantInfo) (ty value body e : Expr) :
    let nextA := { a with active := n :: a.active, expression := body }
    let nextB := { b with active := n :: b.active, expression := body }
    Pointwise TaskRel
      (argumentTasks a e ++ [template nextA ci ty, template nextA ci value, nextA])
      (argumentTasks b e ++ [template nextB ci ty, template nextB ci value, nextB]) := by
  dsimp only
  have hn := task_child (task_prepend h n) body
  exact pointwise_append (task_arguments h e)
    (Pointwise.cons (task_template hn ci ty)
      (Pointwise.cons (task_template hn ci value) (Pointwise.cons hn Pointwise.nil)))

theorem inductive_children {a b : Task} (h : TaskRel a b)
    (n : Lean.Name) (ci : ConstantInfo) (ty e : Expr)
    {as bs : List Signature} (hs : Pointwise SignatureRel as bs) :
    Pointwise TaskRel
      (argumentTasks a e ++ [template { a with active := n :: a.active } ci ty] ++
        as.flatMap (fun s => [s.original, s.instantiated]))
      (argumentTasks b e ++ [template { b with active := n :: b.active } ci ty] ++
        bs.flatMap (fun s => [s.original, s.instantiated])) := by
  exact pointwise_append
    (pointwise_append (task_arguments h e)
      (Pointwise.cons (task_template (task_prepend h n) ci ty) Pointwise.nil))
    (signature_children hs)

theorem signature_label_fields {as bs : List Signature}
    (h : Pointwise SignatureRel as bs) :
    as.flatMap (·.params) = bs.flatMap (·.params) ∧
    as.map (·.params.length) = bs.map (·.params.length) ∧
    as.map (·.requestedIndices.length) = bs.map (·.requestedIndices.length) ∧
    as.map (·.source) = bs.map (·.source) ∧
    as.flatMap (·.requestedIndices) = bs.flatMap (·.requestedIndices) := by
  obtain ⟨params, sources, indices⟩ := signature_metadata h
  refine ⟨?_, ?_, ?_, sources, ?_⟩
  · exact congrArg List.flatten params
  · simpa only [List.map_map] using congrArg (List.map List.length) params
  · simpa only [List.map_map] using congrArg (List.map List.length) indices
  · exact congrArg List.flatten indices

theorem inductive_label {a b : Task} (h : TaskRel a b)
    (n : Lean.Name) (d : InductiveVal) (ctors fields : List Lean.Name)
    (dt : Solidity.Goals.GoalPinSpec.Canonical)
    {as bs : List Signature} (hs : Pointwise SignatureRel as bs) :
    label a 3 (n :: d.levelParams ++ d.all ++ ctors ++ fields ++ as.flatMap (·.params))
      ([d.levelParams.length, d.all.length, ctors.length, fields.length,
        d.numParams, d.numIndices] ++ as.map (·.params.length) ++
          as.map (·.requestedIndices.length))
      (dt :: as.map (·.source) ++ as.flatMap (·.requestedIndices)) =
    label b 3 (n :: d.levelParams ++ d.all ++ ctors ++ fields ++ bs.flatMap (·.params))
      ([d.levelParams.length, d.all.length, ctors.length, fields.length,
        d.numParams, d.numIndices] ++ bs.map (·.params.length) ++
          bs.map (·.requestedIndices.length))
      (dt :: bs.map (·.source) ++ bs.flatMap (·.requestedIndices)) := by
  obtain ⟨params, lengths, indexLengths, sources, indices⟩ := signature_label_fields hs
  rw [params, lengths, indexLengths, sources, indices]
  exact task_label h 3 _ _ _

/-- Nonconstant child traversal, with the same ordered inference and peeling errors. -/
def nonconstantChildren (env : Environment) (t : Task) (e : Expr) :
    Except Error (List Task) :=
  match e with
  | .app f a => pure [child t f, child t a]
  | .lam _ ty body bi | .forallE _ ty body bi =>
    pure [child t ty, { t with locals := ⟨ty, bi⟩ :: t.locals, expression := body }]
  | .letE _ ty value body _ =>
    pure [child t ty, child t value, child t (body.instantiate1 value)]
  | .proj _ _ target => do
    let targetType ← inferred env (child t target)
    let openType ← peel t.locals.length targetType
    pure [child t target, child t openType]
  | _ => pure []

theorem nonconstant_children (env : Environment) {a b : Task} (h : TaskRel a b)
    (e : Expr) :
    ResultRel (Pointwise TaskRel)
      (nonconstantChildren env a e) (nonconstantChildren env b e) := by
  cases e with
  | app f x =>
    exact Pointwise.cons (task_child h f)
      (Pointwise.cons (task_child h x) Pointwise.nil)
  | lam name ty body bi =>
    exact Pointwise.cons (task_child h ty)
      (Pointwise.cons (task_binder h ty body bi) Pointwise.nil)
  | forallE name ty body bi =>
    exact Pointwise.cons (task_child h ty)
      (Pointwise.cons (task_binder h ty body bi) Pointwise.nil)
  | letE name ty value body nondep =>
    exact Pointwise.cons (task_child h ty)
      (Pointwise.cons (task_child h value)
        (Pointwise.cons (task_child h (body.instantiate1 value)) Pointwise.nil))
  | proj name idx target =>
    unfold nonconstantChildren
    apply result_bind (result_of_eq (task_inferred (task_child h target) env))
    intro typeA typeB same
    subst typeB
    have hp : peel a.locals.length typeA = peel b.locals.length typeA := by rw [h.2.1]
    apply result_bind (result_of_eq hp)
    intro openA openB same
    subst openB
    exact Pointwise.cons (task_child h target)
      (Pointwise.cons (task_child h openA) Pointwise.nil)
  | bvar idx => exact Pointwise.nil
  | fvar id => exact Pointwise.nil
  | mvar id => exact Pointwise.nil
  | sort level => exact Pointwise.nil
  | const name levels => exact Pointwise.nil
  | lit value => exact Pointwise.nil
  | mdata data expr => exact Pointwise.nil


theorem nonconstant_payload (env : Environment) {a b : Task} (h : TaskRel a b)
    (e : Expr) :
    ResultRel PayloadRel
      (do let children ← nonconstantChildren env a e
          pure (← label a 0, children))
      (do let children ← nonconstantChildren env b e
          pure (← label b 0, children)) := by
  apply result_bind (nonconstant_children env h e)
  intro as bs children
  apply result_bind (result_of_eq (task_label h 0 [] [] []))
  intro la lb labels
  exact ⟨labels, children⟩

/-- Active-list order and repetitions do not affect labels, errors or ordered child observations. -/
theorem step_simulation (env : Environment) (fuel : Nat) {a b : Task}
    (h : TaskRel a b) :
    ResultRel PayloadRel (step env fuel a) (step env fuel b) := by
  rcases a with ⟨ps, ls, active, e⟩
  rcases b with ⟨qs, ms, running, f⟩
  rcases h with ⟨hp, hl, he, ha⟩
  cases hp
  cases hl
  cases he
  let a : Task := ⟨ps, ls, active, e⟩
  let b : Task := ⟨ps, ls, running, e⟩
  have h : TaskRel a b := ⟨rfl, rfl, rfl, ha⟩
  change ResultRel PayloadRel (step env fuel a) (step env fuel b)
  unfold step
  apply result_bind (result_of_eq rfl)
  intro source other same
  apply result_bind (result_of_eq (task_inferred h env))
  intro ty other same
  subst other
  apply result_bind (result_of_eq rfl)
  intro family other same
  subst other
  cases head : (erase b.expression).getAppFn <;>
    simp only [bind_pure]
  all_goals try
    have hn := nonconstant_payload env h (erase b.expression)
    cases he : erase b.expression <;>
      simpa only [nonconstantChildren, h.2.2.1, he, bind_assoc, pure_bind] using hn
  case const n levels =>
    cases hc : env.toKernelEnv.find? n with
    | none => simp [ResultRel]
    | some ci =>
      by_cases hu : ci.levelParams.length != levels.length
      · simp [hu, ResultRel, bind, Except.bind]
      · simp only [hu, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, Pure.pure, Except.pure]
        by_cases hUnsafe : ci.isUnsafe
        · simp [hUnsafe, ResultRel]
        · simp only [hUnsafe, Bool.false_eq_true, ↓reduceIte]
          cases ci with
          | defnInfo d =>
            by_cases expand : family && (`Solidity).isPrefixOf n &&
                (env.getProjectionFnInfo? n).isNone
            · simp only [expand, ↓reduceIte]
              apply result_bind (result_of_eq rfl)
              intro dt other same
              subst other
              apply result_bind (result_of_eq rfl)
              intro dv other same
              subst other
              rw [h.2.2.2 n]
              split
              · apply result_bind (result_of_eq (task_label h 4
                  (n :: d.levelParams) [d.levelParams.length] [dt, dv]))
                intro la lb labels
                exact ⟨labels, task_arguments h (erase b.expression)⟩
              · apply result_bind (result_of_eq (task_label h 2
                  (n :: d.levelParams) [d.levelParams.length] [dt, dv]))
                intro la lb labels
                exact ⟨labels, definition_children h n (.defnInfo d) d.type d.value
                  (Expr.beta (d.value.instantiateLevelParams d.levelParams levels)
                    (erase b.expression).getAppArgs) (erase b.expression)⟩
            · simpa only [expand, Bool.false_eq_true, ↓reduceIte, bind_pure] using
                folded_simulation h (.defnInfo d) (task_arguments h (erase b.expression))
          | inductInfo d =>
            by_cases hf : family
            · simp only [hf, ↓reduceIte]
              apply result_bind (result_of_eq rfl)
              intro dt other same
              subst other
              rw [h.2.2.2 n]
              split
              · apply result_bind (result_of_eq (task_label h 4
                  (n :: d.levelParams) [d.numParams, d.numIndices] [dt]))
                intro la lb labels
                exact ⟨labels, task_arguments h (erase b.expression)⟩
              · apply result_bind (result_of_eq rfl)
                intro names other same
                subst other
                rcases names with ⟨ctors, fields⟩
                apply result_bind (signatures_simulation env (task_prepend h n) d levels
                  (erase b.expression).getAppArgs.toList _)
                intro as bs signatures
                apply result_bind (result_of_eq
                  (inductive_label h n d ctors fields dt signatures))
                intro la lb labels
                exact ⟨labels, inductive_children h n (.inductInfo d) d.type
                  (erase b.expression) signatures⟩
            · simpa only [hf, Bool.false_eq_true, ↓reduceIte, bind_pure] using
                folded_simulation h (.inductInfo d) (task_arguments h (erase b.expression))

          | axiomInfo d => simpa only [bind_pure] using folded_simulation h (.axiomInfo d) (task_arguments h (erase b.expression))
          | thmInfo d => simpa only [bind_pure] using folded_simulation h (.thmInfo d) (task_arguments h (erase b.expression))
          | opaqueInfo d => simpa only [bind_pure] using folded_simulation h (.opaqueInfo d) (task_arguments h (erase b.expression))
          | quotInfo d => simpa only [bind_pure] using folded_simulation h (.quotInfo d) (task_arguments h (erase b.expression))
          | ctorInfo d => simpa only [bind_pure] using folded_simulation h (.ctorInfo d) (task_arguments h (erase b.expression))
          | recInfo d => simpa only [bind_pure] using folded_simulation h (.recInfo d) (task_arguments h (erase b.expression))

end Solidity.GoalPins.ActiveMembership

namespace Solidity.GoalPins.Erasure
open Lean Solidity.Goals.GoalPinSpecV2

private def eraseShared : Expr → Expr
  | e@(.app f a) => e.updateApp! (eraseShared f) (eraseShared a)
  | e@(.lam .anonymous t b bi) => e.updateLambda! bi (eraseShared t) (eraseShared b)
  | .lam _ t b bi => .lam .anonymous (eraseShared t) (eraseShared b) bi
  | e@(.forallE .anonymous t b bi) => e.updateForall! bi (eraseShared t) (eraseShared b)
  | .forallE _ t b bi => .forallE .anonymous (eraseShared t) (eraseShared b) bi
  | e@(.letE .anonymous t v b nd) => e.updateLet! (eraseShared t) (eraseShared v) (eraseShared b) nd
  | .letE _ t v b nd => .letE .anonymous (eraseShared t) (eraseShared v) (eraseShared b) nd
  | .mdata _ e => eraseShared e
  | e@(.proj _ _ b) => e.updateProj! (eraseShared b)
  | e => e

private theorem eraseShared_eq (e : Expr) : eraseShared e = erase e := by
  induction e <;>
    simp_all only [eraseShared, erase, Expr.updateApp!, Expr.updateProj!, mkApp, mkProj]
  all_goals cases ‹Lean.Name› <;>
    simp_all only [eraseShared, Expr.updateLambda!, Expr.updateForall!,
      Expr.updateLet!, mkLambda, mkForall]

@[csimp] private theorem erase_eq_shared : erase = eraseShared :=
  funext (fun e => (eraseShared_eq e).symm)

end Solidity.GoalPins.Erasure

namespace Solidity.GoalPins.Streaming
universe u
open Solidity.Goals.GoalPinSpec Solidity.Goals.GoalPinSpecV2

/-- Fold the canonical encoding without constructing concatenated term byte lists. -/
@[specialize] def foldTerm {σ : Type u} (push : σ → Nat → σ) (depth : Nat) : Canonical → σ → Option σ
  | .bvar i, s => if i < depth then some ((Encoding.number i).foldl push (push s 1)) else none
  | .sort u, s => (Encoding.level u).map (fun bs => bs.foldl push (push s 2))
  | .const n us, s => (Encoding.levels us).map
      (fun bs => bs.foldl push ((Encoding.name n).foldl push (push s 3)))
  | .app f a, s => do foldTerm push depth a (← foldTerm push depth f (push s 4))
  | .lam t b bi, s => do
      foldTerm push (depth + 1) b (← foldTerm push depth t (push (push s 5) (Encoding.binder bi)))
  | .forallE t b bi, s => do
      foldTerm push (depth + 1) b (← foldTerm push depth t (push (push s 6) (Encoding.binder bi)))
  | .letE t v b nd, s => do
      let a ← foldTerm push depth t (push (push s 7) (if nd then 1 else 0))
      foldTerm push (depth + 1) b (← foldTerm push depth v a)
  | .natLit n, s => some ((Encoding.number n).foldl push (push s 8))
  | .strLit str, s => some ((Encoding.bytes str).foldl push (push s 9))
  | .proj n i e, s => foldTerm push depth e
      ((Encoding.number i).foldl push ((Encoding.name n).foldl push (push s 10)))
  | .unfolded e spine b, s => do
      let a ← foldTerm push depth e (push s 11)
      foldTerm push depth b (← foldTerm push depth spine a)

theorem foldTerm_eq {σ : Type u} (push : σ → Nat → σ) (e : Canonical) (depth : Nat) (s : σ) :
    foldTerm push depth e s = (Encoding.term depth e).map (fun bs => bs.foldl push s) := by
  induction e generalizing depth s
  case bvar =>
    simp only [foldTerm, Encoding.term]
    split <;> simp_all only [Option.map_some, Option.map_none,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
  all_goals
    simp only [foldTerm, Encoding.term, *, Option.bind_eq_bind, Option.pure_def,
      Option.map_eq_bind, Option.bind_assoc, Function.comp_def, Option.bind_some,
      List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Each framed element is measured before its exact bytes are streamed. -/
@[specialize] def foldFramed {σ : Type u} (size : A → Option Nat) (stream : A → σ → Option σ)
    (push : σ → Nat → σ) : List A → σ → Option σ
  | [], s => some (push s 0)
  | a :: rest, s => (size a).bind fun n =>
      (stream a ((Encoding.number n).foldl push (push s 1))).bind fun next =>
        foldFramed size stream push rest next

theorem foldFramed_eq {σ : Type u} (encode : A → Option (List Nat)) (size : A → Option Nat)
    (stream : A → σ → Option σ) (push : σ → Nat → σ)
    (size_eq : ∀ a, size a = (encode a).map List.length)
    (stream_eq : ∀ a s, stream a s = (encode a).map (fun bs => bs.foldl push s))
    (xs : List A) (s : σ) : foldFramed size stream push xs s =
      (EncodingV2.listOf encode xs).map (fun bs => bs.foldl push s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih =>
    simp only [foldFramed, size_eq, stream_eq, ih, EncodingV2.listOf]
    cases encode a <;> cases EncodingV2.listOf encode rest <;>
      simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_none, Option.bind_some,
        Option.map_none, Option.map_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

@[specialize] def foldLabel {σ : Type u} (termSize : Nat → Canonical → Option Nat)
    (push : σ → Nat → σ) (lab : Label) (s : σ) : Option σ := do
  let names ← foldFramed (fun n => some (Encoding.name n).length)
    (fun n s => some ((Encoding.name n).foldl push s)) push lab.names
    ((Encoding.number lab.tag).foldl push s)
  let numbers ← foldFramed (fun n => some (Encoding.number n).length)
    (fun n s => some ((Encoding.number n).foldl push s)) push lab.numbers names
  foldFramed (termSize ((lab.numbers[1]?).getD 0))
    (foldTerm push ((lab.numbers[1]?).getD 0)) push lab.rawSyntax numbers

theorem foldLabel_eq {σ : Type u} (termSize : Nat → Canonical → Option Nat)
    (correct : ∀ depth e, termSize depth e = (Encoding.term depth e).map List.length)
    (push : σ → Nat → σ) (lab : Label) (s : σ) :
    foldLabel termSize push lab s = (EncodingV2.labelBytes lab).map (fun bs => bs.foldl push s) := by
  have names := foldFramed_eq (fun n => some (Encoding.name n))
    (fun n => some (Encoding.name n).length) (fun n s => some ((Encoding.name n).foldl push s))
    push (by intro n; rfl) (by intro n s; rfl) lab.names
  have numbers := foldFramed_eq (fun n => some (Encoding.number n))
    (fun n => some (Encoding.number n).length) (fun n s => some ((Encoding.number n).foldl push s))
    push (by intro n; rfl) (by intro n s; rfl) lab.numbers
  have terms := foldFramed_eq (Encoding.term ((lab.numbers[1]?).getD 0))
    (termSize ((lab.numbers[1]?).getD 0)) (foldTerm push ((lab.numbers[1]?).getD 0))
    push (correct _) (fun e s => foldTerm_eq push e _ s) lab.rawSyntax
  simp only [foldLabel, names, numbers, terms, EncodingV2.labelBytes,
    Option.bind_eq_bind, Option.pure_def, Option.map_eq_bind, Option.bind_assoc,
    Function.comp_def, Option.bind_some, List.foldl_append]

/-- Proof-facing specification; the compiler substitutes the certified streaming implementation. -/
def framedLabel {σ : Type u} (termSize : Nat → Canonical → Option Nat)
    (_termCorrect : ∀ depth e, termSize depth e = (Encoding.term depth e).map List.length)
    (labelSize : Label → Option Nat)
    (_labelCorrect : ∀ lab, labelSize lab = (EncodingV2.labelBytes lab).map List.length)
    (push : σ → Nat → σ) (lab : Label) (s : σ) : Option σ :=
  (EncodingV2.labelBytes lab).map (fun bs => (Encoding.number bs.length ++ bs).foldl push s)

@[specialize] def framedLabelFast {σ : Type u} (termSize : Nat → Canonical → Option Nat)
    (_termCorrect : ∀ depth e, termSize depth e = (Encoding.term depth e).map List.length)
    (labelSize : Label → Option Nat)
    (_labelCorrect : ∀ lab, labelSize lab = (EncodingV2.labelBytes lab).map List.length)
    (push : σ → Nat → σ) (lab : Label) (s : σ) : Option σ :=
  (labelSize lab).bind fun n =>
    foldLabel termSize push lab ((Encoding.number n).foldl push s)

@[csimp] theorem framedLabel_eq_fast : @framedLabel.{u} = @framedLabelFast.{u} := by
  funext σ termSize termCorrect labelSize labelCorrect push lab s
  simp only [framedLabel, framedLabelFast, labelCorrect, foldLabel_eq termSize termCorrect]
  cases EncodingV2.labelBytes lab <;>
    simp only [Option.bind_none, Option.bind_some,
      Option.map_none, Option.map_some, List.foldl_append]

end Solidity.GoalPins.Streaming

namespace Solidity.GoalPins.RawValidation
open Lean Solidity.Goals.GoalPinSpec Solidity.Goals.GoalPinSpecV2

/-- Binder checking after the reference universe check has already succeeded. -/
private def binderScoped (depth : Nat) : Canonical → Bool
  | .bvar i => decide (i < depth)
  | .sort _ | .const .. => true
  | .app f a => binderScoped depth f && binderScoped depth a
  | .lam t b _ | .forallE t b _ =>
      binderScoped depth t && binderScoped (depth + 1) b
  | .letE t v b _ => binderScoped depth t && binderScoped depth v &&
      binderScoped (depth + 1) b
  | .natLit _ | .strLit _ => true
  | .proj _ _ e => binderScoped depth e
  | .unfolded .. => false

private theorem sourceScoped_eq (params : List Lean.Name) (depth : Nat) (c : Canonical) :
    c.sourceScoped params depth = (universesValid params c && binderScoped depth c) := by
  induction c generalizing depth <;>
    simp only [Canonical.sourceScoped, universesValid, binderScoped, *,
      Bool.true_and, Bool.and_true, Bool.false_and,
      Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]

/-- Keep reference refusal precedence; only avoid checking universes a second time. -/
private def rawFast (params : List Lean.Name) (depth : Nat) (e : Expr) : Except Error Canonical := do
  if e.hasFVar then throw .freeVariable
  if e.hasMVar then throw .metavariable
  let some c := reify e | throw (.definition .malformed)
  if !universesValid params c then throw .invalidUniverse
  if !binderScoped depth c then throw .illScoped
  pure c

@[csimp] private theorem raw_eq_fast : raw = rawFast := by
  funext params depth e
  by_cases hf : e.hasFVar = true
  · simp only [raw, rawFast, hf, ↓reduceIte] <;> rfl
  by_cases hm : e.hasMVar = true
  · simp only [raw, rawFast, hf, hm, ↓reduceIte, bind, Except.bind] <;> rfl
  cases hr : reify e with
  | none => simp only [raw, rawFast, hf, hm, hr, bind, Except.bind] <;> rfl
  | some c =>
    cases hu : universesValid params c <;>
      simp only [raw, rawFast, hf, hm, hr, sourceScoped_eq, hu,
        Bool.true_and, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, bind, Except.bind] <;> rfl

end Solidity.GoalPins.RawValidation

namespace Solidity.GoalPins.ActiveMembership

/-- Identically ordered active paths need no membership searches. -/
def decideSameMembers (active running : List Lean.Name) :
    Decidable (active ⊆ running ∧ running ⊆ active) :=
  if h : active = running then
    isTrue (by cases h; exact ⟨List.Subset.refl _, List.Subset.refl _⟩)
  else inferInstance

/-- Exact decision equality also preserves every dependent branch using the witness. -/
theorem decideSameMembers_eq (active running : List Lean.Name) :
    decideSameMembers active running =
      (inferInstance : Decidable (active ⊆ running ∧ running ⊆ active)) :=
  Subsingleton.elim _ _

end Solidity.GoalPins.ActiveMembership
