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

namespace Solidity.GoalPins.ActiveMembership
open Lean Solidity.Goals.GoalPinSpecV2

/-- Erase metadata and discard irrelevant active names for atomic expressions. -/
def normalizeTask (t : Task) : Task :=
  match erase t.expression with
  | e@(.sort _) | e@(.bvar _) | e@(.lit _) => { t with expression := e, active := [] }
  | e => { t with expression := e }

/-- Reusing an already normalized task preserves its complete value. -/
theorem normalizeTask_idem (t : Task) :
    normalizeTask (normalizeTask t) = normalizeTask t := by
  cases t with
  | mk ps ls active e =>
    simp only [normalizeTask]
    generalize he : erase e = erased
    have hi : erase erased = erased := by simpa only [he] using erase_idem e
    cases erased <;> simp only [hi] <;> rfl

end Solidity.GoalPins.ActiveMembership

namespace Solidity.GoalPins.Streaming
universe u
open Solidity.Goals.GoalPinSpec Solidity.Goals.GoalPinSpecV2

/-- Length of the universe encoding, retaining unsupported metavariable rejection. -/
@[specialize] def levelLength (nameSize : Lean.Name → Nat) : Lean.Level → Option Nat
  | .zero => some 1
  | .succ a => (levelLength nameSize a).bind fun n => some (1 + n)
  | .max a b | .imax a b => (levelLength nameSize a).bind fun n =>
      (levelLength nameSize b).bind fun m => some (1 + n + m)
  | .param n => some (1 + nameSize n)
  | .mvar _ => none

theorem levelLength_eq (nameSize : Lean.Name → Nat)
    (correct : ∀ n, nameSize n = (Encoding.name n).length) (u : Lean.Level) :
    levelLength nameSize u = (Encoding.level u).map List.length := by
  induction u <;>
    simp only [levelLength, Encoding.level, *, Option.bind_eq_bind, Option.pure_def,
      Option.bind_map, Option.map_bind, Option.map_some, Option.map_none, Function.comp_def,
      List.length_append, List.length_cons, List.length_nil, Nat.zero_add]

@[specialize] def levelsLength (nameSize : Lean.Name → Nat) : List Lean.Level → Option Nat
  | [] => some 1
  | u :: us => (levelLength nameSize u).bind fun n =>
      (levelsLength nameSize us).bind fun m => some (1 + n + m)

theorem levelsLength_eq (nameSize : Lean.Name → Nat)
    (correct : ∀ n, nameSize n = (Encoding.name n).length) (us : List Lean.Level) :
    levelsLength nameSize us = (Encoding.levels us).map List.length := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [levelsLength, Encoding.levels, levelLength_eq nameSize correct, ih,
      Option.bind_eq_bind, Option.pure_def, Option.bind_map, Option.map_bind,
      Option.map_some, Function.comp_def, List.length_append, List.length_cons,
      List.length_nil, Nat.zero_add]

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

/-- Map a collected cons through one shared head/tail composition law. -/
theorem collect_map_cons (head : Tree → α) (tail : List Tree → β)
    (combine : α → β → β) (law : ∀ t ts, tail (t :: ts) = combine (head t) (tail ts))
    (x : Except Error Tree) (xs : List (Except Error Tree)) :
    (collect (x :: xs)).map tail =
      (x.map head).bind (fun n => ((collect xs).map tail).map (combine n)) := by
  cases x with
  | error err => rfl
  | ok t => cases h : collect xs <;> simp only [collect, h, Except.map, Except.bind, law]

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

end Solidity.GoalPins.ActiveMembership

namespace Solidity.GoalPins.RecursiveComparator
open Lean

abbrev Cmp (α : Type) := (a b : α) → Option (PLift (a = b))

/-- Fixed arguments keep recursion below the current right-hand expression. -/
def guardedThunk {α : Type} (a b : α) (slow : Unit → Option (PLift (a = b)))
    (self : a = b → (slow ()).isSome = true) : { r // r = slow () } :=
  let hit := withPtrEq a b (fun _ => (slow ()).isSome) self
  if h : hit = true then
    have hab : a = b := by
      have hs : (slow ()).isSome = true := h
      cases he : slow () with
      | none => simp only [he, Option.isSome_none, Bool.false_eq_true] at hs
      | some witness => exact witness.down
    ⟨some ⟨hab⟩, by
      cases he : slow () with
      | none =>
        have hs : (slow ()).isSome = true := h
        simp only [he, Option.isSome_none, Bool.false_eq_true] at hs
      | some witness => rfl⟩
  else
    ⟨none, by
      cases he : slow () with
      | none => rfl
      | some witness =>
        apply False.elim
        apply h
        change (slow ()).isSome = true
        simp only [he, Option.isSome_some]⟩

structure Leaves where
  level : Cmp Level
  levels : Cmp (List Level)
  binder : Cmp BinderInfo
  literal : Cmp Literal

def children : Expr → List Expr
  | .app f a => [f, a]
  | .lam _ t b _ | .forallE _ t b _ => [t, b]
  | .letE _ t v b _ => [t, v, b]
  | .proj _ _ e => [e]
  | _ => []

theorem child_size {c b : Expr} (h : c ∈ children b) : sizeOf c < sizeOf b := by
  cases b with
  | app f a =>
    simp [children] at h
    rcases h with rfl | rfl <;> simp_all <;> omega
  | lam n t b i | forallE n t b i =>
    simp [children] at h
    rcases h with rfl | rfl <;> simp_all <;> omega
  | letE n t v b d =>
    simp [children] at h
    rcases h with rfl | rfl | rfl <;> simp_all <;> omega
  | proj n i b =>
    simp [children] at h
    subst c
    simp_all <;> omega
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ | mdata _ _ =>
    simp [children] at h

/-- One reference-shaped layer; every recursive RHS is an explicit direct child. -/
@[inline] def layer (leaf : Leaves) (a b : Expr)
    (next : (x y : Expr) → y ∈ children b → Option (PLift (x = y))) :
    Option (PLift (a = b)) :=
  match b with
  | .bvar j =>
    match a with
    | .bvar i => if h : i = j then some ⟨congrArg Expr.bvar h⟩ else none
    | _ => none
  | .sort v =>
    match a with
    | .sort u => do
      let h ← leaf.level u v
      pure ⟨congrArg Expr.sort h.down⟩
    | _ => none
  | .const m vs =>
    match a with
    | .const n us => do
      if h : n = m then
        let k ← leaf.levels us vs
        pure ⟨congr (congrArg Expr.const h) k.down⟩
      else none
    | _ => none
  | .app c d =>
    match a with
    | .app f x => do
      let h ← next f c (by simp [children])
      let k ← next x d (by simp [children])
      pure ⟨congr (congrArg Expr.app h.down) k.down⟩
    | _ => none
  | .lam m u c j =>
    match a with
    | .lam n t body i => do
      if hn : n = m then
        let ht ← next t u (by simp [children])
        let hb ← next body c (by simp [children])
        let hi ← leaf.binder i j
        pure ⟨congr (congr (congr (congrArg Expr.lam hn) ht.down) hb.down) hi.down⟩
      else none
    | _ => none
  | .forallE m u c j =>
    match a with
    | .forallE n t body i => do
      if hn : n = m then
        let ht ← next t u (by simp [children])
        let hb ← next body c (by simp [children])
        let hi ← leaf.binder i j
        pure ⟨congr (congr (congr (congrArg Expr.forallE hn) ht.down) hb.down) hi.down⟩
      else none
    | _ => none
  | .letE m u w c e =>
    match a with
    | .letE n t v body d => do
      if hn : n = m then
        if hd : d = e then
          let ht ← next t u (by simp [children])
          let hv ← next v w (by simp [children])
          let hb ← next body c (by simp [children])
          pure ⟨congr (congr (congr (congr (congrArg Expr.letE hn) ht.down) hv.down) hb.down) hd⟩
        else none
      else none
    | _ => none
  | .lit y =>
    match a with
    | .lit x => do
      let h ← leaf.literal x y
      pure ⟨congrArg Expr.lit h.down⟩
    | _ => none
  | .proj m j target =>
    match a with
    | .proj n i source => do
      if hn : n = m then
        if hi : i = j then
          let h ← next source target (by simp [children])
          pure ⟨congr (congr (congrArg Expr.proj hn) hi) h.down⟩
        else none
      else none
    | _ => none
  | .fvar _ | .mvar _ | .mdata _ _ => none

abbrev Unfolds (leaf : Leaves) (ref : Cmp Expr) :=
  ∀ a b, layer leaf a b (fun x y _ => ref x y) = ref a b

private theorem selfBindOne (x : Option α) (f : α → β) :
    (x.bind fun a => some (f a)).isSome = x.isSome := by
  cases x <;> rfl
private theorem selfBindTwo (x : Option α) (y : Option β) (f : α → β → γ) :
    (x.bind fun a => y.bind fun b => some (f a b)).isSome = (x.isSome && y.isSome) := by
  cases x <;> cases y <;> rfl
private theorem selfBindThree (x : Option α) (y : Option β) (z : Option γ)
    (f : α → β → γ → δ) :
    (x.bind fun a => y.bind fun b => z.bind fun c => some (f a b c)).isSome =
      (x.isSome && y.isSome && z.isSome) := by
  cases x <;> cases y <;> cases z <;> rfl
/-- Self-comparison support without redundant expression name/index comparisons. -/
@[specialize leaf] def selfSupport (leaf : Leaves) : Expr → Bool
  | .bvar _ => true
  | .sort u => (leaf.level u u).isSome
  | .const _ us => (leaf.levels us us).isSome
  | .app f a => selfSupport leaf f && selfSupport leaf a
  | .lam _ t b i | .forallE _ t b i =>
      selfSupport leaf t && selfSupport leaf b && (leaf.binder i i).isSome
  | .letE _ t v b _ => selfSupport leaf t && selfSupport leaf v && selfSupport leaf b
  | .lit l => (leaf.literal l l).isSome
  | .proj _ _ e => selfSupport leaf e
  | .fvar _ | .mvar _ | .mdata _ _ => false

theorem selfSupport_eq (leaf : Leaves) (ref : Cmp Expr)
    (unfolds : Unfolds leaf ref) (e : Expr) :
    selfSupport leaf e = (ref e e).isSome := by
  induction e with
  | bvar i =>
    apply Eq.trans ?_ (congrArg Option.isSome (unfolds (Expr.bvar i) (Expr.bvar i)))
    change selfSupport leaf (Expr.bvar i) = ((if _h : i = i then (some (⟨rfl⟩ : PLift ((Expr.bvar i) = (Expr.bvar i)))) else none)).isSome
    rw [dif_pos rfl]
    rfl
  | fvar i =>
    apply Eq.trans ?_ (congrArg Option.isSome (unfolds (Expr.fvar i) (Expr.fvar i)))
    rfl
  | mvar i =>
    apply Eq.trans ?_ (congrArg Option.isSome (unfolds (Expr.mvar i) (Expr.mvar i)))
    rfl
  | sort u =>
    apply Eq.trans ?_ (congrArg Option.isSome (unfolds (Expr.sort u) (Expr.sort u)))
    change selfSupport leaf (Expr.sort u) = ((leaf.level u u).bind fun _ => (some (⟨rfl⟩ : PLift ((Expr.sort u) = (Expr.sort u))))).isSome
    rw [selfBindOne]
    rfl
  | const n us =>
    apply Eq.trans ?_ (congrArg Option.isSome (unfolds (Expr.const n us) (Expr.const n us)))
    change selfSupport leaf (Expr.const n us) = ((if _h : n = n then (leaf.levels us us).bind fun _ => (some (⟨rfl⟩ : PLift ((Expr.const n us) = (Expr.const n us)))) else none)).isSome
    rw [dif_pos rfl]
    rw [selfBindOne]
    rfl
  | app f a hf ha =>
    apply Eq.trans ?_ (congrArg Option.isSome (unfolds (Expr.app f a) (Expr.app f a)))
    change selfSupport leaf (Expr.app f a) = ((ref f f).bind fun _ => (ref a a).bind fun _ => (some (⟨rfl⟩ : PLift ((Expr.app f a) = (Expr.app f a))))).isSome
    rw [selfBindTwo]
    change ((selfSupport leaf f) && (selfSupport leaf a)) = _
    rw [hf, ha]
  | lam n t b i ht hb =>
    apply Eq.trans ?_ (congrArg Option.isSome (unfolds (Expr.lam n t b i) (Expr.lam n t b i)))
    change selfSupport leaf (Expr.lam n t b i) = ((if _h : n = n then (ref t t).bind fun _ => (ref b b).bind fun _ => (leaf.binder i i).bind fun _ => (some (⟨rfl⟩ : PLift ((Expr.lam n t b i) = (Expr.lam n t b i)))) else none)).isSome
    rw [dif_pos rfl]
    rw [selfBindThree]
    change ((selfSupport leaf t) && (selfSupport leaf b) && (leaf.binder i i).isSome) = _
    rw [ht, hb]
  | forallE n t b i ht hb =>
    apply Eq.trans ?_ (congrArg Option.isSome (unfolds (Expr.forallE n t b i) (Expr.forallE n t b i)))
    change selfSupport leaf (Expr.forallE n t b i) = ((if _h : n = n then (ref t t).bind fun _ => (ref b b).bind fun _ => (leaf.binder i i).bind fun _ => (some (⟨rfl⟩ : PLift ((Expr.forallE n t b i) = (Expr.forallE n t b i)))) else none)).isSome
    rw [dif_pos rfl]
    rw [selfBindThree]
    change ((selfSupport leaf t) && (selfSupport leaf b) && (leaf.binder i i).isSome) = _
    rw [ht, hb]
  | letE n t v b d ht hv hb =>
    apply Eq.trans ?_ (congrArg Option.isSome (unfolds (Expr.letE n t v b d) (Expr.letE n t v b d)))
    change selfSupport leaf (Expr.letE n t v b d) = ((if _h : n = n then (if _h : d = d then (ref t t).bind fun _ => (ref v v).bind fun _ => (ref b b).bind fun _ => (some (⟨rfl⟩ : PLift ((Expr.letE n t v b d) = (Expr.letE n t v b d)))) else none) else none)).isSome
    rw [dif_pos rfl, dif_pos rfl]
    rw [selfBindThree]
    change ((selfSupport leaf t) && (selfSupport leaf v) && (selfSupport leaf b)) = _
    rw [ht, hv, hb]
  | lit l =>
    apply Eq.trans ?_ (congrArg Option.isSome (unfolds (Expr.lit l) (Expr.lit l)))
    change selfSupport leaf (Expr.lit l) = ((leaf.literal l l).bind fun _ => (some (⟨rfl⟩ : PLift ((Expr.lit l) = (Expr.lit l))))).isSome
    rw [selfBindOne]
    rfl
  | mdata m e he =>
    apply Eq.trans ?_ (congrArg Option.isSome (unfolds (Expr.mdata m e) (Expr.mdata m e)))
    rfl
  | proj n i e he =>
    apply Eq.trans ?_ (congrArg Option.isSome (unfolds (Expr.proj n i e) (Expr.proj n i e)))
    change selfSupport leaf (Expr.proj n i e) = ((if _h : n = n then (if _h : i = i then (ref e e).bind fun _ => (some (⟨rfl⟩ : PLift ((Expr.proj n i e) = (Expr.proj n i e)))) else none) else none)).isSome
    rw [dif_pos rfl, dif_pos rfl]
    rw [selfBindOne]
    change ((selfSupport leaf e)) = _
    rw [he]

/-- Application-specific erased support extraction, before general assembly. -/
theorem app_support (leaf : Leaves) (ref : Cmp Expr) (f a : Expr)
    (self : (layer leaf (.app f a) (.app f a) (fun x y _ => ref x y)).isSome = true) :
    (ref f f).isSome = true ∧ (ref a a).isSome = true := by
  change ((ref f f).bind fun hf => (ref a a).bind fun ha =>
    some (⟨congr (congrArg Expr.app hf.down) ha.down⟩ :
      PLift ((Expr.app f a) = (Expr.app f a)))).isSome = true at self
  exact ⟨Option.isSome_of_isSome_bind self,
    Option.isSome_of_isSome_bind (Option.isSome_apply_of_isSome_bind self)⟩

/-- Lambda-only support with an explicitly typed reflexive-name branch. -/
theorem lam_support (leaf : Leaves) (ref : Cmp Expr) (n : Name) (t b : Expr) (i : BinderInfo)
    (self : (layer leaf (.lam n t b i) (.lam n t b i) (fun x y _ => ref x y)).isSome = true) :
    (ref t t).isSome = true ∧ (ref b b).isSome = true := by
  change (if hn : n = n then
    (ref t t).bind fun ht => (ref b b).bind fun hb => (leaf.binder i i).bind fun hi =>
      some (⟨congr (congr (congr (congrArg Expr.lam hn) ht.down) hb.down) hi.down⟩ :
        PLift ((Expr.lam n t b i) = (Expr.lam n t b i)))
    else (none : Option (PLift ((Expr.lam n t b i) = (Expr.lam n t b i))))).isSome = true at self
  rw [dif_pos rfl] at self
  exact ⟨Option.isSome_of_isSome_bind self,
    Option.isSome_of_isSome_bind (Option.isSome_apply_of_isSome_bind self)⟩

/-- Universal-binder support with explicitly typed name guard and bind chain. -/
theorem forall_support (leaf : Leaves) (ref : Cmp Expr) (n : Name) (t b : Expr) (i : BinderInfo)
    (self : (layer leaf (.forallE n t b i) (.forallE n t b i) (fun x y _ => ref x y)).isSome = true) :
    (ref t t).isSome = true ∧ (ref b b).isSome = true := by
  change (if hn : n = n then
    (ref t t).bind fun ht => (ref b b).bind fun hb => (leaf.binder i i).bind fun hi =>
      some (⟨congr (congr (congr (congrArg Expr.forallE hn) ht.down) hb.down) hi.down⟩ :
        PLift ((Expr.forallE n t b i) = (Expr.forallE n t b i)))
    else (none : Option (PLift ((Expr.forallE n t b i) = (Expr.forallE n t b i))))).isSome = true at self
  rw [dif_pos rfl] at self
  exact ⟨Option.isSome_of_isSome_bind self,
    Option.isSome_of_isSome_bind (Option.isSome_apply_of_isSome_bind self)⟩

/-- Let support retains name-before-nondependency guard order. -/
theorem let_support (leaf : Leaves) (ref : Cmp Expr) (n : Name) (t v b : Expr) (d : Bool)
    (self : (layer leaf (.letE n t v b d) (.letE n t v b d) (fun x y _ => ref x y)).isSome = true) :
    (ref t t).isSome = true ∧ (ref v v).isSome = true ∧ (ref b b).isSome = true := by
  change (if hn : n = n then
    (if hd : d = d then
      (ref t t).bind fun ht => (ref v v).bind fun hv => (ref b b).bind fun hb =>
        some (⟨congr (congr (congr (congr (congrArg Expr.letE hn) ht.down) hv.down) hb.down) hd⟩ :
          PLift ((Expr.letE n t v b d) = (Expr.letE n t v b d)))
      else (none : Option (PLift ((Expr.letE n t v b d) = (Expr.letE n t v b d)))))
    else (none : Option (PLift ((Expr.letE n t v b d) = (Expr.letE n t v b d))))).isSome = true at self
  rw [dif_pos rfl, dif_pos rfl] at self
  exact ⟨Option.isSome_of_isSome_bind self,
    Option.isSome_of_isSome_bind (Option.isSome_apply_of_isSome_bind self),
    Option.isSome_of_isSome_bind
      (Option.isSome_apply_of_isSome_bind (Option.isSome_apply_of_isSome_bind self))⟩

/-- Projection support retains name-before-index guard order. -/
theorem proj_support (leaf : Leaves) (ref : Cmp Expr) (n : Name) (i : Nat) (b : Expr)
    (self : (layer leaf (.proj n i b) (.proj n i b) (fun x y _ => ref x y)).isSome = true) :
    (ref b b).isSome = true := by
  change (if hn : n = n then
    (if hi : i = i then
      (ref b b).bind fun hb =>
        some (⟨congr (congr (congrArg Expr.proj hn) hi) hb.down⟩ :
          PLift ((Expr.proj n i b) = (Expr.proj n i b)))
      else (none : Option (PLift ((Expr.proj n i b) = (Expr.proj n i b)))))
    else (none : Option (PLift ((Expr.proj n i b) = (Expr.proj n i b))))).isSome = true at self
  rw [dif_pos rfl, dif_pos rfl] at self
  exact Option.isSome_of_isSome_bind self

/-- Assemble the checked constructor cases without unfolding the layer. -/
theorem child_support (leaf : Leaves) (ref : Cmp Expr) (law : Unfolds leaf ref)
    {b c : Expr} (self : (ref b b).isSome = true) (hc : c ∈ children b) :
    (ref c c).isSome = true := by
  have hs : (layer leaf b b (fun x y _ => ref x y)).isSome = true :=
    (congrArg Option.isSome (law b b)).trans self
  cases b with
  | app f a =>
    have h := app_support leaf ref f a hs
    simp [children] at hc
    rcases hc with rfl | rfl
    · exact h.1
    · exact h.2
  | lam n t b i =>
    have h := lam_support leaf ref n t b i hs
    simp [children] at hc
    rcases hc with rfl | rfl
    · exact h.1
    · exact h.2
  | forallE n t b i =>
    have h := forall_support leaf ref n t b i hs
    simp [children] at hc
    rcases hc with rfl | rfl
    · exact h.1
    · exact h.2
  | letE n t v b d =>
    have h := let_support leaf ref n t v b d hs
    simp [children] at hc
    rcases hc with rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  | proj n i b =>
    have h := proj_support leaf ref n i b hs
    simp [children] at hc
    subst c
    exact h
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ | mdata _ _ =>
    simp [children] at hc

/-- Each child call decreases the RHS size; all support transport is proof-only. -/
def recursive (leaf : Leaves) (ref : Cmp Expr) (law : Unfolds leaf ref)
    (b a : Expr) (self : (ref b b).isSome = true) : { r // r = ref a b } :=
  let next : (x y : Expr) → y ∈ children b → { r // r = ref x y } :=
    fun x y hc => recursive leaf ref law y x (child_support leaf ref law self hc)
  let slow : Unit → Option (PLift (a = b)) :=
    fun _ => layer leaf a b (fun x y hc => (next x y hc).val)
  have hs : slow () = ref a b := by
    change layer leaf a b (fun x y hc => (next x y hc).val) = ref a b
    calc
      _ = layer leaf a b (fun x y _ => ref x y) := by
        apply congrArg (layer leaf a b)
        funext x y hc
        exact (next x y hc).property
      _ = ref a b := law a b
  let out : { r // r = slow () } := guardedThunk a b slow (by
    intro hab
    rw [hs]
    cases hab
    exact self)
  ⟨out.val, out.property.trans hs⟩
termination_by sizeOf b
decreasing_by exact child_size hc

/-- The complete Option result is preserved, including failures. -/
theorem recursive_exact (leaf : Leaves) (ref : Cmp Expr) (law : Unfolds leaf ref)
    (a b : Expr) (self : (ref b b).isSome = true) :
    (recursive leaf ref law b a self).val = ref a b :=
  (recursive leaf ref law b a self).property

open Solidity.Goals.GoalPinSpecV2

def listCmp {α : Type} (cmp : Cmp α) : Cmp (List α)
  | [], [] => some ⟨rfl⟩
  | x :: xs, y :: ys => do
    let ⟨hh⟩ ← cmp x y
    let ⟨ht⟩ ← listCmp cmp xs ys
    pure ⟨congr (congrArg List.cons hh) ht⟩
  | _, _ => none

theorem list_support {α : Type} (cmp : Cmp α) (y : α) (ys : List α)
    (self : (listCmp cmp (y :: ys) (y :: ys)).isSome = true) :
    (cmp y y).isSome = true ∧ (listCmp cmp ys ys).isSome = true := by
  change ((cmp y y).bind fun hh => (listCmp cmp ys ys).bind fun ht =>
    some (⟨congr (congrArg List.cons hh.down) ht.down⟩ :
      PLift ((y :: ys) = (y :: ys)))).isSome = true at self
  exact ⟨Option.isSome_of_isSome_bind self,
    Option.isSome_of_isSome_bind (Option.isSome_apply_of_isSome_bind self)⟩

def listLayer {α : Type} (cmp : Cmp α)
    (head : ∀ a b, (cmp b b).isSome = true → { r // r = cmp a b })
    (bs as : List α) (self : (listCmp cmp bs bs).isSome = true)
    (next : ∀ ys xs : List α, ys.length < bs.length →
      (listCmp cmp ys ys).isSome = true → { r // r = listCmp cmp xs ys }) :
    { r // r = listCmp cmp as bs } :=
  match bs, as with
  | [], [] => ⟨some ⟨rfl⟩, rfl⟩
  | [], _ :: _ => ⟨none, rfl⟩
  | _ :: _, [] => ⟨none, rfl⟩
  | y :: ys, x :: xs =>
    have supports := list_support cmp y ys self
    let result : Option (PLift ((x :: xs) = (y :: ys))) := do
      let ⟨hh⟩ ← (head x y supports.1).val
      let ⟨ht⟩ ← (next ys xs (Nat.lt_succ_self ys.length) supports.2).val
      pure ⟨congr (congrArg List.cons hh) ht⟩
    ⟨result, by
      dsimp only [result, listCmp]
      rw [(head x y supports.1).property,
        (next ys xs (Nat.lt_succ_self ys.length) supports.2).property]⟩

def fastList {α : Type} (cmp : Cmp α)
    (head : ∀ a b, (cmp b b).isSome = true → { r // r = cmp a b })
    (bs as : List α) (self : (listCmp cmp bs bs).isSome = true) :
    { r // r = listCmp cmp as bs } :=
  let next : ∀ ys xs : List α, ys.length < bs.length →
      (listCmp cmp ys ys).isSome = true → { r // r = listCmp cmp xs ys } :=
    fun ys xs _ support => fastList cmp head ys xs support
  let compute : Unit → { r // r = listCmp cmp as bs } :=
    fun _ => listLayer cmp head bs as self next
  let out := guardedThunk as bs (fun _ => (compute ()).val) (by
    intro hab
    rw [(compute ()).property, hab]
    exact self)
  ⟨out.val, out.property.trans (compute ()).property⟩
termination_by bs.length
decreasing_by assumption

def localCmp (expr : Cmp Expr) (binder : Cmp BinderInfo) : Cmp Local
  | ⟨t, i⟩, ⟨u, j⟩ => do
    let ⟨ht⟩ ← expr t u
    let ⟨hi⟩ ← binder i j
    pure ⟨congr (congrArg Local.mk ht) hi⟩

def fastLocal (expr : Cmp Expr) (binder : Cmp BinderInfo)
    (fast : ∀ a b, (expr b b).isSome = true → { r // r = expr a b })
    (a b : Local) (self : (localCmp expr binder b b).isSome = true) :
    { r // r = localCmp expr binder a b } :=
  let compute : Unit → { r // r = localCmp expr binder a b } := fun _ => by
    obtain ⟨t, i⟩ := a
    obtain ⟨u, j⟩ := b
    have support : (expr u u).isSome = true := Option.isSome_of_isSome_bind self
    let result : Option (PLift ((Local.mk t i) = (Local.mk u j))) := do
      let ⟨ht⟩ ← (fast t u support).val
      let ⟨hi⟩ ← binder i j
      pure ⟨congr (congrArg Local.mk ht) hi⟩
    exact ⟨result, by
      dsimp only [result, localCmp]
      rw [(fast t u support).property]⟩
  let out := guardedThunk a b (fun _ => (compute ()).val) (by
    intro hab
    rw [(compute ()).property, hab]
    exact self)
  ⟨out.val, out.property.trans (compute ()).property⟩

end Solidity.GoalPins.RecursiveComparator

/-! Executable SHA-256 for the goal-pin digest: word operations, block compression
and the stream buffer's block, each proved equal to its `Solidity.Hashes` reference. -/
namespace Solidity.Hashes

/-- Stack-safe execution of block partitioning; the reference definition stays unchanged. -/
private def blocksRev : Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, acc => acc.reverse
  | k + 1, data, acc => if data.isEmpty then acc.reverse
      else blocksRev k (data.drop 64) (data.take 64 :: acc)

private def blocksTR (k : Nat) (data : List Nat) : List (List Nat) := blocksRev k data []

private theorem blocksRev_eq (k : Nat) (data : List Nat) (acc : List (List Nat)) :
    blocksRev k data acc = acc.reverse ++ blocks k data := by
  induction k generalizing data acc with
  | zero => simp [blocksRev, blocks]
  | succ k ih =>
    by_cases h : data.isEmpty <;>
      simp [blocksRev, blocks, h, ih, List.reverse_cons, List.append_assoc]

/-- The compiler replacement preserves every block, hence both hash algorithms byte for byte. -/
@[csimp] private theorem blocks_eq_blocksTR : blocks = blocksTR := by
  funext k data
  simpa [blocksTR] using (blocksRev_eq k data []).symm
@[macro_inline] private def add32Word (a b : Nat) : Nat :=
  (UInt32.ofNat a + UInt32.ofNat b).toNat
@[macro_inline] private def not32Word (a : Nat) : Nat := (~~~UInt32.ofNat a).toNat
@[noinline] private def rotr32Reference (a n : Nat) : Nat := rotr32 a n
@[noinline] private def wordLimit : Nat := 2^32
@[macro_inline] private def rotr32UInt (a n : Nat) : UInt32 :=
  if a < wordLimit ∧ n < 32 then
    if n = 0 then UInt32.ofNat a else
      (UInt32.ofNat a >>> UInt32.ofNat n) |||
        (UInt32.ofNat a <<< UInt32.ofNat (32-n))
  else UInt32.ofNat (rotr32Reference a n)
@[macro_inline] private def rotr32Word (a n : Nat) : Nat :=
  if a < wordLimit ∧ n < 32 then (rotr32UInt a n).toNat else rotr32Reference a n
private theorem rotr32UInt_eq (a n : Nat) :
    rotr32UInt a n = UInt32.ofNat (rotr32Word a n) := by
  by_cases h : a < wordLimit ∧ n < 32
  · simp only [rotr32Word, if_pos h, UInt32.ofNat_toNat]
  · simp only [rotr32Word, rotr32UInt, if_neg h]
private theorem add32_eq_word : add32 = add32Word := by
  funext a b
  simp [add32, add32Word, Nat.add_mod]
private theorem not32_eq_word : not32 = not32Word := by
  funext a
  simp [not32, not32Word, mask32, UInt32.size]
private theorem rotr32_eq_word : rotr32 = rotr32Word := by
  funext a n
  unfold rotr32Word rotr32UInt wordLimit
  by_cases h : a < 2^32 ∧ n < 32
  · by_cases hn : n = 0
    · simp only [rotr32, if_pos h, if_pos hn, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h.1]
    · have hn32 : n < 2^32 := Nat.lt_trans h.2 (by decide)
      have hsub : 32-n < 32 := Nat.sub_lt (by decide : 0 < 32) (Nat.pos_of_ne_zero hn)
      have hr : a >>> n < 2^32 := Nat.lt_of_le_of_lt (Nat.shiftRight_le a n) h.1
      have shift : UInt32.ofNat a >>> UInt32.ofNat n = UInt32.ofNat (a >>> n) := by
        apply UInt32.toNat_inj.mp
        simp only [UInt32.toNat_shiftRight, UInt32.toNat_ofNat',
          Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt hn32, Nat.mod_eq_of_lt h.2, Nat.mod_eq_of_lt hr]
      simp only [if_pos h, if_neg hn]
      rw [shift, ← UInt32.ofNat_shiftLeft a (32-n) hsub, ← UInt32.ofNat_or]
      simp only [UInt32.toNat_ofNat', rotr32, if_neg hn, mask32, Nat.and_two_pow_sub_one_eq_mod]
  · simp only [if_neg h, rotr32Reference]
end Solidity.Hashes

namespace Solidity.Hashes
private theorem add32Word_apply (a b : Nat) : add32Word a b = add32 a b := congrFun (congrFun (Eq.symm add32_eq_word) a) b
private theorem not32Word_apply (a : Nat) : not32Word a = not32 a := congrFun (Eq.symm not32_eq_word) a
private theorem rotr32Word_apply (a b : Nat) : rotr32Word a b = rotr32 a b := congrFun (congrFun (Eq.symm rotr32_eq_word) a) b
end Solidity.Hashes
namespace Solidity.Hashes.ShaRounds
private theorem getD_toList (w : Array Nat) (i : Nat) :
    w.toList.getD i 0 = w.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, Array.getElem?_toList,
    Array.getD_eq_getD_getElem?]
private theorem getD_toArray (w : List Nat) (i : Nat) :
    w.toArray.getD i 0 = w.getD i 0 := (getD_toList w.toArray i).symm
@[macro_inline] private def scheduleWord (get : Nat → Nat) (t : Nat) : Nat :=
  let i := t + 16
  let x := get (i - 15)
  let y := get (i - 2)
  let s0 := rotr32Word x 7 ^^^ rotr32Word x 18 ^^^ (x >>> 3)
  let s1 := rotr32Word y 17 ^^^ rotr32Word y 19 ^^^ (y >>> 10)
  add32Word (add32Word (get (i - 16)) s0) (add32Word (get (i - 7)) s1)
private def stepList (w : List Nat) (t : Nat) : List Nat :=
  w ++ [scheduleWord (fun i => w.getD i 0) t]
@[macro_inline] private def stepArray (w : Array Nat) (t : Nat) : Array Nat :=
  w.push (scheduleWord (fun i => w.getD i 0) t)
private theorem stepArray_toList (w : Array Nat) (t : Nat) :
    (stepArray w t).toList = stepList w.toList t := by
  simp only [stepArray, stepList, scheduleWord, Array.toList_push, getD_toList]
private def initialWords : Nat → List Nat → List Nat
  | 0, _ => []
  | n + 1, a :: b :: c :: d :: rest => ofBytes [a, b, c, d] :: initialWords n rest
  | n + 1, blk => ofBytes (blk.take 4) :: initialWords n (blk.drop 4)
private theorem initialWords_eq (n : Nat) (blk : List Nat) :
    initialWords n blk = (List.range n).map (fun i => ofBytes ((blk.drop (4 * i)).take 4)) := by
  induction n generalizing blk with
  | zero => rfl
  | succ n ih =>
      have hs : initialWords (n + 1) blk = ofBytes (blk.take 4) :: initialWords n (blk.drop 4) := by
        rcases blk with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> rfl
      rw [hs, ih]
      simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
        Nat.mul_zero, List.drop_zero, Nat.succ_eq_add_one, Nat.mul_succ,
        List.drop_drop, Nat.add_comm]
private def scheduleArray (blk : List Nat) : Array Nat :=
  let w0 := initialWords 16 blk
  (List.range 48).foldl stepArray w0.toArray
private theorem scheduleArray_toList (blk : List Nat) :
    (scheduleArray blk).toList = shaSchedule blk := by
  simp only [scheduleArray, initialWords_eq, shaSchedule]
  have hom :=
    (List.foldl_hom Array.toList (g₁ := stepArray) (g₂ := stepList) (l := List.range 48)
      (init := ((List.range 16).map fun i => ofBytes ((blk.drop (4 * i)).take 4)).toArray)
      (fun w t => (stepArray_toList w t).symm)).symm
  unfold stepList scheduleWord at hom
  simp only [add32Word_apply, rotr32Word_apply] at hom
  simpa only [List.toList_toArray] using hom
private def kArray : Array Nat := shaK.toArray
private structure Work where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  hh : Nat
private def Work.ofList (h : List Nat) : Work :=
  ⟨h.getD 0 0, h.getD 1 0, h.getD 2 0, h.getD 3 0,
    h.getD 4 0, h.getD 5 0, h.getD 6 0, h.getD 7 0⟩
private def Work.toList (v : Work) : List Nat :=
  [v.a, v.b, v.c, v.d, v.e, v.f, v.g, v.hh]
@[simp] private theorem Work.of_to (v : Work) : Work.ofList v.toList = v := by
  cases v; rfl
@[inline] private def roundWork (w : Array Nat) (v : Work) (t : Nat) : Work :=
  let s1 := rotr32Word v.e 6 ^^^ rotr32Word v.e 11 ^^^ rotr32Word v.e 25
  let ch := (v.e &&& v.f) ^^^ (not32Word v.e &&& v.g)
  let t1 := add32Word (add32Word (add32Word v.hh s1) (add32Word ch (kArray.getD t 0))) (w.getD t 0)
  let s0 := rotr32Word v.a 2 ^^^ rotr32Word v.a 13 ^^^ rotr32Word v.a 22
  let maj := (v.a &&& v.b) ^^^ (v.a &&& v.c) ^^^ (v.b &&& v.c)
  let t2 := add32Word s0 maj
  ⟨add32Word t1 t2, v.a, v.b, v.c, add32Word v.d t1, v.e, v.f, v.g⟩
@[inline] private def roundWorkFast (w : Array Nat) (v : Work) (t : Nat) : Work :=
  let u := UInt32.ofNat
  let s1 := rotr32UInt v.e 6 ^^^ rotr32UInt v.e 11 ^^^ rotr32UInt v.e 25
  let ch := (u v.e &&& u v.f) ^^^ (~~~(u v.e) &&& u v.g)
  let t1 := ((u v.hh + s1) + (ch + u (kArray.getD t 0))) + u (w.getD t 0)
  let s0 := rotr32UInt v.a 2 ^^^ rotr32UInt v.a 13 ^^^ rotr32UInt v.a 22
  let maj := (u v.a &&& u v.b) ^^^ (u v.a &&& u v.c) ^^^ (u v.b &&& u v.c)
  let t2 := s0 + maj
  ⟨(t1 + t2).toNat, v.a, v.b, v.c, (u v.d + t1).toNat, v.e, v.f, v.g⟩
@[csimp] private theorem roundWork_eq_fast : roundWork = roundWorkFast := by
  funext w v t
  simp only [roundWork, roundWorkFast, rotr32UInt_eq, add32Word, not32Word,
    UInt32.ofNat_xor, UInt32.ofNat_and, UInt32.ofNat_toNat]
private def roundList (w : Array Nat) (v : List Nat) (t : Nat) : List Nat :=
  (roundWork w (Work.ofList v) t).toList
private theorem fold_normalized (w : Array Nat) (h xs : List Nat) (ne : xs ≠ []) :
    xs.foldl (roundList w) (Work.ofList h).toList = xs.foldl (roundList w) h := by
  cases xs with
  | nil => contradiction
  | cons t ts => simp only [List.foldl_cons, roundList, Work.of_to]
private theorem fold_work (w : Array Nat) (h : List Nat) :
    ((List.range 64).foldl (roundWork w) (Work.ofList h)).toList =
      (List.range 64).foldl (roundList w) h := by
  have hom := (List.foldl_hom Work.toList (l := List.range 64) (init := Work.ofList h)
    (g₁ := roundWork w) (g₂ := roundList w)
    (fun v t => by simp only [roundList, Work.of_to])).symm
  exact hom.trans (fold_normalized w h (List.range 64) (by decide))
private def blockWork (h blk : List Nat) : List Nat :=
  let w := scheduleArray blk
  let v := ((List.range 64).foldl (roundWork w) (Work.ofList h)).toList
  (List.range 8).map fun i => add32Word (h.getD i 0) (v.getD i 0)
private theorem blockWork_eq (h blk : List Nat) : blockWork h blk = shaBlock h blk := by
  unfold blockWork shaBlock
  dsimp only
  rw [← scheduleArray_toList blk, fold_work]
  unfold roundList roundWork Work.ofList Work.toList <;>
    simp only [kArray, getD_toList, getD_toArray, add32Word_apply, not32Word_apply, rotr32Word_apply]
private theorem blockWork_eq_fun : blockWork = shaBlock :=
  funext fun h => funext (blockWork_eq h)
@[csimp] private theorem shaBlock_eq_work : shaBlock = blockWork := (Eq.symm blockWork_eq_fun)
/-! One block read straight from a 64-byte buffer: words built from the array, the schedule
in one preallocated array and the eight words returned without intermediate lists. -/
@[inline] private def bufWord (buf : Array Nat) (i : Nat) : Nat :=
  256 * (256 * (256 * (256 * 0 + buf.getD (4 * i) 0) + buf.getD (4 * i + 1) 0) +
    buf.getD (4 * i + 2) 0) + buf.getD (4 * i + 3) 0
private def scheduleBuf (buf : Array Nat) : Array Nat :=
  let w0 := (List.range 16).foldl (fun a i => a.push (bufWord buf i)) (Array.mkEmpty 64)
  (List.range 48).foldl stepArray w0
def blockBuf (h : List Nat) (buf : Array Nat) : List Nat :=
  let w := scheduleBuf buf
  let v := (List.range 64).foldl (roundWork w) (Work.ofList h)
  [add32Word (h.getD 0 0) v.a, add32Word (h.getD 1 0) v.b, add32Word (h.getD 2 0) v.c,
    add32Word (h.getD 3 0) v.d, add32Word (h.getD 4 0) v.e, add32Word (h.getD 5 0) v.f,
    add32Word (h.getD 6 0) v.g, add32Word (h.getD 7 0) v.hh]
private theorem drop_take_four (l : List Nat) (k : Nat) (hk : k + 4 ≤ l.length) :
    (l.drop k).take 4 = [l.getD k 0, l.getD (k + 1) 0, l.getD (k + 2) 0, l.getD (k + 3) 0] := by
  induction k generalizing l with
  | zero =>
    match l, hk with
    | _ :: _ :: _ :: _ :: _, _ => rfl
  | succ k ih =>
    match l, hk with
    | x :: l', hk =>
      have e := ih l' (by simp only [List.length_cons] at hk; omega)
      simpa only [List.drop_succ_cons, List.getD_cons_succ, Nat.add_right_comm k 1] using e
private theorem bufWord_eq (buf : Array Nat) (i : Nat) (hi : 4 * i + 4 ≤ buf.size) :
    bufWord buf i = ofBytes ((buf.toList.drop (4 * i)).take 4) := by
  rw [drop_take_four _ _ (by simpa only [Array.length_toList] using hi)]
  simp only [bufWord, ofBytes, List.foldl, getD_toList]
private theorem pushWords_toList (buf acc : Array Nat) (l : List Nat) :
    (l.foldl (fun a i => a.push (bufWord buf i)) acc).toList = acc.toList ++ l.map (bufWord buf) := by
  induction l generalizing acc with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldl_cons, ih, Array.toList_push, List.map_cons, List.append_assoc,
      List.singleton_append]
private theorem scheduleBuf_eq (buf : Array Nat) (hs : buf.size = 64) :
    scheduleBuf buf = scheduleArray buf.toList := by
  have hw : (List.range 16).foldl (fun a i => a.push (bufWord buf i)) (Array.mkEmpty 64) =
      (initialWords 16 buf.toList).toArray := by
    apply Array.toList_inj.mp
    rw [pushWords_toList, initialWords_eq]
    have he : (Array.mkEmpty 64 : Array Nat).toList = [] := rfl
    simp only [he, List.nil_append]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    exact bufWord_eq buf i (by omega)
  simp only [scheduleBuf, scheduleArray, hw]
theorem blockBuf_eq (h : List Nat) (buf : Array Nat) (hs : buf.size = 64) :
    blockBuf h buf = shaBlock h buf.toList := by
  rw [← blockWork_eq]
  unfold blockBuf blockWork
  rw [scheduleBuf_eq buf hs]
  generalize (List.range 64).foldl (roundWork (scheduleArray buf.toList)) (Work.ofList h) = v
  simp only [Work.toList, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
end Solidity.Hashes.ShaRounds
