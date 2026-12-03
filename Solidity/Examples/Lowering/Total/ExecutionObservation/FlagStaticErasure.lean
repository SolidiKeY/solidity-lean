import Solidity.Examples.Lowering.Total.ExecutionObservation.FlagPipelineReceipt

namespace Solidity.Examples.Lowering.Total.ExecutionObservation.FlagStaticErasure

open Solidity.Correctness.Lowering.Total
open Solidity.Examples.Lowering.Total.ExecutionObservation
open LoopExhaustionReference

private inductive Empty {E R M k} : {Γ Δ : Source.RCtx} → Source.RItems E R M k Γ Δ → Prop
  | nil {Γ} : Empty (.nil (Γ := Γ))

private inductive Single {E R M k A B} (s : Source.RStmt E R M k A B) :
    {Γ Δ : Source.RCtx} → Source.RItems E R M k Γ Δ → Prop
  | stmt : Single s (.stmt s .nil)

private theorem emptyLegacy {E R M k Γ Θ Δ} {first : Source.RItems E R M k Γ Θ}
    {rest : Items E R M k Θ Δ} (h : Empty ((.thenLegacy first rest : Items E R M k Γ Δ).erase)) :
    Empty first := by
  cases first with
  | nil => exact .nil
  | stmt s tail =>
    change Empty (.stmt s (.thenLegacy tail rest : Items E R M k _ _).erase) at h
    cases h
  | unchecked inner tail =>
    change Empty (.unchecked inner (.thenLegacy tail rest : Items E R M _ _ _).erase) at h
    cases h

private theorem noSuccess_emptyPrefix {E R M k Γ Δ} {G : Source.Glob E} {F : Source.Fr}
    {nps : Nat} {ph : Option (Source.Ph E)} {plan : Source.FailureExecution.RuntimePlan}
    {known : Bool} {rest : Items E R M k Γ Δ}
    (child : AnnotationInputProposal.NoSuccessfulRun G F nps ph rest plan known) :
    AnnotationInputProposal.NoSuccessfulRun G F nps ph (.thenLegacy .nil rest) plan known := by
  intro n locals state path out after
  cases n with
  | zero => intro h; cases h
  | succ n =>
    cases n with
    | zero => intro h; cases h
    | succ n =>
      have emptyRun : (Source.execItems G F (n + 1) nps ph
          (.nil : Source.RItems E R M k Γ Γ) locals plan known).run state =
          (.ok (.normal locals), state) := rfl
      simp only [LoopExhaustionReference.run, emptyRun]
      cases h : LoopExhaustionReference.run G F (n + 1) nps ph rest locals state plan known (path ++ [1]) with
      | mk res st =>
        cases res with
        | error why => intro eq; cases eq
        | ok value => exact (child (n + 1) locals state (path ++ [1]) value st h).elim

private theorem noSuccess_singleErasure {E R M k A B} {G : Source.Glob E} {F : Source.Fr}
    {nps : Nat} {ph : Option (Source.Ph E)} {plan : Source.FailureExecution.RuntimePlan}
    {known : Bool} (one : Source.RStmt E R M k A B)
    (payload : AnnotationInputProposal.NoSuccessfulRun G F nps ph (.legacy (.stmt one .nil)) plan known)
    {Γ Δ} (code : Items E R M k Γ Δ) (h : Single one code.erase) :
    AnnotationInputProposal.NoSuccessfulRun G F nps ph code plan known := by
  induction code with
  | legacy code =>
    cases h
    exact payload
  | assume label guard rest ih =>
    exact AnnotationInputProposal.noSuccessfulRun_assume (ih h) label guard
  | thenLegacy first rest ih =>
    cases first with
    | nil => exact noSuccess_emptyPrefix (ih h)
    | stmt s tail =>
      change Single one (.stmt s (.thenLegacy tail rest : Items E R M k _ _).erase) at h
      generalize erasedEq : (.thenLegacy tail rest : Items E R M k _ _).erase = suffix at h
      cases h
      have empty := emptyLegacy (first := tail) (rest := rest) (by
        rw [erasedEq]
        exact Empty.nil)
      cases empty
      exact AnnotationInputProposal.noSuccessfulRun_thenLegacy payload rest
    | unchecked inner tail =>
      change Single one (.unchecked inner (.thenLegacy tail rest : Items E R M _ _ _).erase) at h
      cases h

private theorem flagErasedNoSuccess (a : Program) (erased : a.erase = flagSource)
    (e : SourceExecution a.erase) (static : e.frame.static = true) (n : Nat)
    (out : Source.Out a.env.layout a.before a.after)
    (after : Source.Locals a.env.layout [] × Source.St a.env) :
    execute a e n ≠ (.ok out, after) := by
  cases a with
  | mk env returns modifier control before afterCtx code =>
    change SourceProgram.mk env returns modifier control before afterCtx code.erase = flagSource at erased
    generalize erasureEq : code.erase = plain at erased
    unfold flagSource at erased
    cases erased
    let e' : SourceExecution flagSource :=
      ⟨e.glob, e.frame, e.nps, e.placeholder, e.initial, e.plan, e.calldataKnown⟩
    have base := flag_prefix_no_success e' static []
    obtain ⟨stmt, same⟩ : ∃ stmt : Source.RStmt flagSource.env [] false .body [] [],
        flagSource.items = .stmt stmt .nil := ⟨_, rfl⟩
    change AnnotationInputProposal.NoSuccessfulRun e'.glob e'.frame e'.nps e'.placeholder
      (.legacy flagSource.items) e'.plan e'.calldataKnown at base
    rw [same] at base
    have shape : Single stmt code.erase := by
      rw [erasureEq]
      change Single stmt flagSource.items
      rw [same]
      exact .stmt
    exact noSuccess_singleErasure stmt base code shape n e.initial.1 (.nil, e.initial.2) [] out after

/-- For `flag = true`, every annotation of the exact decoded source fails to
produce a successful exit in a static frame. The actual target write succeeds
for every intrinsic state. A decoder retaining this case cannot satisfy the
proposed full-domain annotation contract if the elaboration kernel is total. -/
theorem flag_proposed_contract_impossible (kernel : Solidity.Goals.elabKernelTotal)
    (spec : AnnotationInputProposal.Specification)
    (rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C)
    (b : SemanticBoundary) (i : RawSourceInterpretation)
    (decode : Request → Option SourceProgram)
    (decoded : decode flagRequest = some flagSource) :
    ¬ AnnotationInputProposal.ProposedContract spec rel b i decode := by
  intro contract
  obtain ⟨after, parts, pipe⟩ := FlagPipelineReceipt.flag_pipeline_from_kernel kernel
  have success : flagRequest.Succeeds := ⟨_, after, parts, _, pipe⟩
  obtain ⟨a, linked, erased⟩ := (contract.decoderAssociation flagRequest flagSource success).mp decoded
  let e : SourceExecution a.erase := erased.symm ▸ flagInput true
  have static : e.frame.static = true := by
    change (erased.symm ▸ flagInput true : SourceExecution a.erase).frame.static = true
    generalize hv : a.erase = plain at erased e ⊢
    cases erased
    rfl
  obtain ⟨m, m', emb, t, N, _, _, _, matched⟩ :=
    contract.execution_witness flagRequest _ after parts ⟨[], flagTarget⟩ a linked pipe e
  obtain ⟨out, targetRun⟩ := flag_target_success t
  have matchedAt := matched 0
  change AnnotationInputProposal.Matches spec a (rel a.erase.env flagRequest.contract)
    m m' emb e (0 + N) (flagTarget.run t) at matchedAt
  rw [targetRun] at matchedAt
  obtain ⟨_, ordinary, forgotten, final⟩ := matchedAt
  cases sourceRun : execute a e (0 + N) with
  | mk result state =>
    cases result with
    | ok value => exact flagErasedNoSuccess a erased e static (0 + N) value state sourceRun
    | error why =>
      rw [sourceRun] at forgotten
      cases why with
      | refused receipt => cases forgotten
      | source halt =>
        change some (.error halt, state) = some ordinary at forgotten
        cases forgotten
        cases halt <;> exact final

/-- In particular, the existing decoder keeps the obstructing input. -/
theorem flag_canonical_contract_impossible (kernel : Solidity.Goals.elabKernelTotal)
    (spec : AnnotationInputProposal.Specification)
    (rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C)
    (b : SemanticBoundary) (i : RawSourceInterpretation) :
    ¬ AnnotationInputProposal.ProposedContract spec rel b i Decode.decode :=
  flag_proposed_contract_impossible kernel spec rel b i Decode.decode flag_decode

end Solidity.Examples.Lowering.Total.ExecutionObservation.FlagStaticErasure
