import Solidity.Roadmap.G49Final.CertList
import Solidity.Roadmap.G49Final.FoldedPublic

/-!
# The public pipeline with one entry per compiler transformation

`pipeline` (`FoldedPublic.lean`) has a single entry for the whole
compilation. `CertList.passes` turns a list of certificates into a `PassList`
with one entry each, and `certPipeline` puts them between the lowering and the
execution entries. Its fold has the environment map and the bound of
`pipeline` at `CertList.compilation`.
-/
namespace Solidity.Roadmap.G49Final

/-- Two pass lists in turn. -/
def PassList.append {a b c : Behaviour} : PassList a b → PassList b c → PassList a c
  | .nil _, ys => ys
  | .cons head tail, ys => .cons head (tail.append ys)

/-- The fold of two lists in turn maps environments through both folds and has
the composed bound. -/
theorem PassList.fold_append {a b c : Behaviour} :
    ∀ (xs : PassList a b) (ys : PassList b c) (e : c.Env),
      (xs.append ys).fold.envAbs e = xs.fold.envAbs (ys.fold.envAbs e) ∧
        ∀ r : a.Res, (xs.append ys).fold.need e r =
          ys.fold.need e (xs.fold.need (ys.fold.envAbs e) r)
  | .nil _, _, _ => ⟨rfl, fun _ => rfl⟩
  | .cons head tail, ys, e => by
    obtain ⟨env, need⟩ := fold_append tail ys e
    refine ⟨congrArg head.envAbs env, fun r => ?_⟩
    change (tail.append ys).fold.need e (head.need ((tail.append ys).fold.envAbs e) r) = _
    rw [need, env]
    rfl

namespace CertList

/-- One `PassCorrect` per certificate, at a program of the domain. -/
def passes {A B : Lang Event Outcome} {π : Pass A B} :
    CertList π → (p : A.Prog) → (h : π.Dom p) →
      PassList (Behaviour.ofLang A p) (Behaviour.ofLang B (π.run p h))
  | .one c, p, h => .cons (cert_adapter _ c p h _ rfl) (.nil _)
  | .cons head tail closed, p, h =>
    .cons (cert_adapter _ head p h _ rfl) (tail.passes _ (closed p h))

/-- The `PassList` fold has the pass's environment map and the `Cert.comp`
fold's bound. -/
theorem passes_fold {A B : Lang Event Outcome} {π : Pass A B} :
    ∀ (l : CertList π) (p : A.Prog) (h : π.Dom p) (e : B.Env),
      (l.passes p h).fold.envAbs e = π.envAbs e ∧
        ∀ r : A.Res, (l.passes p h).fold.need e r = l.cert.need p h e r
  | .one _, _, _, _ => ⟨rfl, fun _ => rfl⟩
  | .cons (π₁ := π₁) head tail closed, p, h, e => by
    obtain ⟨env, need⟩ := passes_fold tail (π₁.run p h) (closed p h) e
    refine ⟨congrArg π₁.envAbs env, fun r => ?_⟩
    change (tail.passes (π₁.run p h) (closed p h)).fold.need e
      (head.need p h ((tail.passes (π₁.run p h) (closed p h)).fold.envAbs e) r) = _
    rw [need, env]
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

/-- The same public environment map and constructive bound as `pipeline`. -/
theorem certPipeline_fold (e : V.lang.Env) (r : S.lang.Res) :
    let listed := (certPipeline lowering l dom execution source art artifact).fold
    let whole := (pipeline lowering (l.compilation dom) execution source art artifact).fold
    listed.envAbs e = whole.envAbs e ∧ listed.need e r = whole.need e r := by
  let first := lowering_adapter lowering source.resolved source.wellFormed source.inProfile art
  let last := execution_adapter execution _ art artifact
  let middle := l.passes _ (dom (lowering.lower source.resolved source.wellFormed
    source.inProfile art))
  obtain ⟨env, need⟩ := PassList.fold_append (.cons first middle) (.cons last (.nil _)) e
  obtain ⟨midEnv, midNeed⟩ := CertList.passes_fold l _ (dom (lowering.lower source.resolved
    source.wellFormed source.inProfile art)) (last.envAbs e)
  refine ⟨env.trans (congrArg first.envAbs midEnv), (need r).trans ?_⟩
  change last.need e (middle.fold.need (last.envAbs e)
    (first.need (middle.fold.envAbs (last.envAbs e)) r)) = _
  rw [midNeed, midEnv]
  rfl

end Pipeline

end Solidity.Roadmap.G49Final
