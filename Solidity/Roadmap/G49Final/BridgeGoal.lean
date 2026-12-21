import Solidity.Roadmap.G49Final.PassCorrectAdapters

/-! H68 owner-bridge target type. The five unresolved lane families deliver a
full `PassCorrect` between the canonical languages of their actual programs,
with an independently prescribed environment map `beta`, an independently
prescribed executable bound `nu`, and their ENTIRE original local conclusion
`Local`. This is the existing relation, not a second refinement relation, and
no bridge is assumed: owners prove factories into this type
(`tests/h55/g49-final-theorem/bridge-requests.json`). -/
namespace Solidity.Roadmap.G49Final

/-- The common result type of every H68 owner delivery. -/
abbrev BridgeGoal (A B : Lang Event Outcome)
    (ps : A.Prog) (pt : B.Prog)
    (beta : B.Env → A.Env)
    (nu : B.Env → A.Res → B.Res)
    (Local : Prop) :=
  { pc : PassCorrect (Behaviour.ofLang A ps) (Behaviour.ofLang B pt) //
      pc.envAbs = beta ∧ pc.need = nu ∧ Local }



theorem BridgeGoal.local {A B : Lang Event Outcome} {ps : A.Prog} {pt : B.Prog}
    {beta : B.Env → A.Env} {nu : B.Env → A.Res → B.Res} {Local : Prop}
    (bridge : BridgeGoal A B ps pt beta nu Local) : Local :=
  bridge.property.2.2


end Solidity.Roadmap.G49Final
