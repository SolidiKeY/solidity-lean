import Solidity.Roadmap.G49Final.CertList
import Solidity.Roadmap.G49Final.FoldedPublic

/-!
# The public pipeline with one entry per compiler transformation

`pipeline` (`FoldedPublic.lean`) has a single entry for the whole
compilation. `CertList.passes` turns a list of certificates into a `PassList`
with one entry each, and `certPipeline` puts them between the lowering and the
execution entries. Its fold has the environment map and the bound of
`pipeline` at `CertList.compilation`, so `g49_g50_of_fold` and
`PublicObligations` apply to a listed compilation as they stand.
-/
namespace Solidity.Roadmap.G49Final

/-- Two pass lists in turn. -/
def PassList.append {a b c : Behaviour} : PassList a b → PassList b c → PassList a c
  | .nil _, ys => ys
  | .cons head tail, ys => .cons head (tail.append ys)

def PassList.length {a b : Behaviour} : PassList a b → Nat
  | .nil _ => 0
  | .cons _ tail => tail.length + 1

theorem PassList.length_append {a b c : Behaviour} : ∀ (xs : PassList a b) (ys : PassList b c),
    (xs.append ys).length = xs.length + ys.length
  | .nil _, _ => (Nat.zero_add _).symm
  | .cons _ tail, ys => by
    simp only [append, length, length_append tail ys, Nat.add_right_comm]

/-- The fold of two lists in turn maps environments through both folds. -/
theorem PassList.fold_append_envAbs {a b c : Behaviour} :
    ∀ (xs : PassList a b) (ys : PassList b c) (e : c.Env),
      (xs.append ys).fold.envAbs e = xs.fold.envAbs (ys.fold.envAbs e)
  | .nil _, _, _ => rfl
  | .cons head tail, ys, e => congrArg head.envAbs (fold_append_envAbs tail ys e)

/-- The fold of two lists in turn has the composed bound. -/
theorem PassList.fold_append_need {a b c : Behaviour} :
    ∀ (xs : PassList a b) (ys : PassList b c) (e : c.Env) (r : a.Res),
      (xs.append ys).fold.need e r = ys.fold.need e (xs.fold.need (ys.fold.envAbs e) r)
  | .nil _, _, _, _ => rfl
  | .cons head tail, ys, e, r => by
    change (tail.append ys).fold.need e (head.need ((tail.append ys).fold.envAbs e) r) = _
    rw [fold_append_need tail ys, fold_append_envAbs tail ys]
    rfl

namespace CertList

/-- One `PassCorrect` per certificate, at a program of the domain. -/
def passes {A B : Lang Event Outcome} {π : Pass A B} :
    CertList π → (p : A.Prog) → (h : π.Dom p) →
      PassList (Behaviour.ofLang A p) (Behaviour.ofLang B (π.run p h))
  | .one c, p, h => .cons (cert_adapter _ c p h _ rfl) (.nil _)
  | .cons head tail closed, p, h =>
    .cons (cert_adapter _ head p h _ rfl) (tail.passes _ (closed p h))

theorem passes_length {A B : Lang Event Outcome} {π : Pass A B} :
    ∀ (l : CertList π) (p : A.Prog) (h : π.Dom p), (l.passes p h).length = l.length
  | .one _, _, _ => rfl
  | .cons _ tail closed, _, h => congrArg (· + 1) (passes_length tail _ (closed _ h))

theorem passes_envAbs {A B : Lang Event Outcome} {π : Pass A B} :
    ∀ (l : CertList π) (p : A.Prog) (h : π.Dom p) (e : B.Env),
      (l.passes p h).fold.envAbs e = π.envAbs e
  | .one _, _, _, _ => rfl
  | .cons (π₁ := π₁) _ tail closed, _, h, e =>
    congrArg π₁.envAbs (passes_envAbs tail _ (closed _ h) e)

/-- The `PassList` fold's bound is the `Cert.comp` fold's. -/
theorem passes_need {A B : Lang Event Outcome} {π : Pass A B} :
    ∀ (l : CertList π) (p : A.Prog) (h : π.Dom p) (e : B.Env) (r : A.Res),
      (l.passes p h).fold.need e r = l.cert.need p h e r
  | .one _, _, _, _, _ => rfl
  | .cons (π₁ := π₁) head tail closed, p, h, e, r => by
    change (tail.passes (π₁.run p h) (closed p h)).fold.need e
      (head.need p h ((tail.passes (π₁.run p h) (closed p h)).fold.envAbs e) r) = _
    rw [passes_need tail, passes_envAbs tail]
    rfl

end CertList

section Pipeline

variable {S : SourceSpec} {I : IntrinsicSpec} {Asm : Lang Event Outcome} {V : EvmSpec}
  (lowering : Lowering S I) {π : Pass I.lang Asm} (l : CertList π)
  (dom : ∀ w, π.Dom (I.ofWorld w)) (execution : Execution Asm V)
  (source : SourceProgram S) (art : Artifact)
  (artifact : execution.assemble ((l.compilation dom).compile
    (lowering.lower source.resolved source.wellFormed source.inProfile art)) = art)

/-- The public pipeline, one entry per listed transformation. -/
def certPipeline : PassList
    (Behaviour.ofLang S.lang (S.meaning source.resolved source.wellFormed source.inProfile art))
    (Behaviour.ofLang V.lang (V.load art)) :=
  .cons (lowering_adapter lowering source.resolved source.wellFormed source.inProfile art)
    ((l.passes _ (dom (lowering.lower source.resolved source.wellFormed source.inProfile art))).append
      (.cons (execution_adapter execution _ art artifact) (.nil _)))

theorem certPipeline_length :
    (certPipeline lowering l dom execution source art artifact).length = l.length + 2 := by
  simp only [certPipeline, PassList.length, PassList.length_append, CertList.passes_length]

/-- The same public environment map as `pipeline`. -/
theorem certPipeline_envAbs (e : V.lang.Env) :
    (certPipeline lowering l dom execution source art artifact).fold.envAbs e =
      (pipeline lowering (l.compilation dom) execution source art artifact).fold.envAbs e := by
  let first := lowering_adapter lowering source.resolved source.wellFormed source.inProfile art
  let last := execution_adapter execution _ art artifact
  let middle := l.passes _ (dom (lowering.lower source.resolved source.wellFormed
    source.inProfile art))
  refine (PassList.fold_append_envAbs (.cons first middle) (.cons last (.nil _)) e).trans ?_
  exact congrArg first.envAbs (CertList.passes_envAbs l _ _ (last.envAbs e))

/-- The same constructive bound as `pipeline`. -/
theorem certPipeline_need (e : V.lang.Env) (r : S.lang.Res) :
    (certPipeline lowering l dom execution source art artifact).fold.need e r =
      (pipeline lowering (l.compilation dom) execution source art artifact).fold.need e r := by
  let first := lowering_adapter lowering source.resolved source.wellFormed source.inProfile art
  let last := execution_adapter execution _ art artifact
  let middle := l.passes _ (dom (lowering.lower source.resolved source.wellFormed
    source.inProfile art))
  refine (PassList.fold_append_need (.cons first middle) (.cons last (.nil _)) e r).trans ?_
  change last.need e (middle.fold.need (last.envAbs e)
    (first.need (middle.fold.envAbs (last.envAbs e)) r)) = _
  rw [CertList.passes_need, CertList.passes_envAbs]
  rfl

end Pipeline

end Solidity.Roadmap.G49Final

/-- info: 'Solidity.Roadmap.G49Final.certPipeline_need' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Roadmap.G49Final.certPipeline_need
