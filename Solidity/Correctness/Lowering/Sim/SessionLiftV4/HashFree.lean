import Solidity.Correctness.Lowering.Sim.SessionLiftV4.AddressRefusal

/-! # A counterexample to the session lift

Take an idle environment where the target creation address is the deployer.
Creation checks the sender before executing any constructor. Thus *every*
compilation is hash-free, even one selected to try to evade readiness.
Source independently computes a different creation address and emits it. -/
namespace Solidity.Correctness.Lowering.Sim.SessionLiftV4

open Solidity.Roadmap (Fixed SessionEnv Event)
open Solidity.Semantics.IntrinsicSession
open Solidity.Goals.Shrink.Lowering

section Frames

variable {contracts : List Contract} {main : Nat}
  {roles : Fin contracts.length → ContractWorld.Role}
  {ctor : (k : Fin contracts.length) → Roadmap.Bytes → Option (Prog contracts[k] [] [])}
  {F : Fixed} {r : Bound} {e : SessionEnv}

private theorem self_inputs (w : ContractWorld.World (catalog contracts))
    (k : Fin contracts.length) (body : Prog contracts[k] [] []) :
    (⟨w, .create k (deployContext wire e).sender body, deployContext wire e⟩ :
      Frame (catalog contracts)).inputs.hashed = [] := by
  unfold Frame.inputs
  split
  · simp [Frame.inputsAt, Solidity.Semantics.IntrinsicStorage.Frame.create]
    rfl
  · rfl

private theorem deploy_hashes (self : F.createAddress e.deployer e.deployNonce = e.deployer) :
    (deploy main roles ctor F wire r e).frames.flatMap (fun f => f.inputs.hashed) = [] := by
  unfold deploy
  dsimp only
  rw [self]
  repeat' split
  all_goals first
    | rfl
    | exact List.append_nil _ |>.trans (self_inputs (e := e) _ _ _)

end Frames

/-- The only possible frame in this session rejects creation before hashing. -/
theorem idle_hashes (F : Fixed) (c : Compilation) (e : SessionEnv) (r : Bound)
    (self : F.createAddress e.deployer e.deployNonce = e.deployer)
    (idle : ∀ h i, e.requests h i = none) :
    hashed F (loweredWorld c) e r = [] := by
  let code := loweredCode c
  have stop (h w) : (go code.entry F wire r e h 0 w r.horizon).frames = [] := by
    cases r.horizon <;> simp only [go, idle]
  change (run code.main code.roles code.ctor code.entry F wire .fresh e r).frames.flatMap
    (fun f => f.inputs.hashed) = []
  simp only [run]
  split
  · exact deploy_hashes self
  · simp only [Run.after, stop, List.append_nil]
    exact deploy_hashes self

/-- A fixed hash returning a small constant selects that creation address. -/
def params (a : Roadmap.Address) : Fixed where
  evm := { keccak := fun _ => a.val
           keccak_lt := fun _ => Nat.lt_trans a.isLt (by decide)
           precompile := fun _ _ => none
           precompileGas := fun _ _ => 0 }
  ledger := fun bal _ addr => bal addr
  regionLen := 1
  rootSlots := 1

def idleEnv : SessionEnv where
  deployer := ⟨100, by decide⟩
  deployNonce := ⟨0, by decide⟩
  deployValue := ⟨0, by decide⟩
  deployArgs := []
  balance := fun _ => ⟨0, by decide⟩
  hasCode := fun _ _ => false
  requests := fun _ _ => none
  callee := fun _ => .answer (.success [])

/-- A single empty contract, without functions, initializers or constructor. -/
def emptySource : Source.SrcProg
    (Source.Syn.unit (.cons (.contract false "C" .none .nil .nil) .nil)).env where
  prog := { body := fun _ => none, consts := fun _ => none, inits := fun _ => []
            ctor := fun _ => none, ctorLocals := fun _ => [], baseArgs := fun _ => []
            contracts := ["C"] }
  pipeline := .legacy
  fixed := params ⟨101, by decide⟩
  main := "C"

theorem empty_deploy :
    ((Source.sourceLangEvents _).sem emptySource idleEnv (0 : Nat)).events =
      [deployEvent idleEnv (.success []) (some ⟨101, by decide⟩)] := by rfl

/-- Even the forward clause fails, independently of the resource transport. -/
theorem sessionLift_refuted (D : Diagram) :
    letI : FreshNames := productionNames
    ¬ SessionLift D := by
  letI : FreshNames := productionNames
  intro lift
  have fragment : InFragment emptySource := by
    refine ⟨⟨{ vars := [] }, fun _ => none, fun _ => none⟩, ?_, ?_⟩
    · exact ⟨fun _ _ fn => (nomatch fn.1), fun _ _ mem => (nomatch mem)⟩
    · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
  let F := params idleEnv.deployer
  obtain ⟨c, _, _, _, lifted⟩ := lift F _ emptySource fragment
  have allowed : idleEnv.Allowed :=
    ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  have ready := ready_of_hashed_nil F (loweredWorld c) idleEnv (transport D 0)
    ⟨rfl, fun _ => rfl⟩ (idle_hashes F c idleEnv _ rfl (fun _ _ => rfl))
  exact lift_refused_address D F emptySource c idleEnv 0 allowed ready
    (by change (⟨100, by decide⟩ : Roadmap.Address) ≠ ⟨101, by decide⟩; decide) empty_deploy lifted

theorem not_sessionLift_diagramV4 :
    letI : FreshNames := productionNames
    ¬ SessionLift diagramV4 :=
  sessionLift_refuted diagramV4

end Solidity.Correctness.Lowering.Sim.SessionLiftV4
