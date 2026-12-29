import Solidity.Correctness.Elab.KnotStable.RankClosed.AnyHoistV2
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.CustomError

/-! `revertErr` supplies the custom-error revert field of `StatementFamilies`.
The prepared arguments are evaluated eagerly. The failure-data route with reference
parameters uses the standard encoder's named requests and the memory-revert
capture, each at the reader and state of the reached request. The reserved-rank
assembly supplies `WithinV2` and discharges the comparisons. -/

namespace Solidity.ElabKnotLaws.RankClosed.StatementRevertErrorGeneralOrder
open Semantics ElabV2 ElabAgree StmtTraceExistence StmtDecreases
open AnyHoistV2 (WithinV2 low_hoistsV2)
open HoistCallTailDecreases (Requests)
open HoistEncodeConditional (EncodingM)
open StmtArmConditional (StmtSelectedDecreasesAt)

section Encoder
variable {C : Contract} {k : DecodeKnot C} {B : DecodeSite → Prop} {β γ : Type}

/-- Turn reached requests into a compositional certificate for the erased
encoder. Each continuation uses the state and memo from its successful prefix. -/
private def Certified (x : EncodingM C β) : Prop :=
  ∀ sc st memo, (∀ tag s sc' st' memo',
    x.reaches (fun s => k (.stmt s)) sc st memo tag s sc' st' memo' →
      B ⟨.stmt s, sc', st', memo'⟩) →
    Below C k B (fun K => x.run (fun s => K (.stmt s))) sc st memo

private theorem certified_lift (op : ElabM β) :
    Certified (k := k) (B := B) (EncodingM.lift op) :=
  fun sc st memo _ => .const op sc st memo

private theorem certified_pure (a : β) :
    Certified (k := k) (B := B) (pure a : EncodingM C β) :=
  certified_lift (pure a)

private theorem certified_request (tag : HoistEncodeConditional.Site) (s : RawStmt) :
    Certified (k := k) (B := B) (EncodingM.request tag s) :=
  fun sc st memo low => .call _ sc st memo (low tag s sc st memo ⟨rfl, rfl, rfl, rfl, rfl⟩)

private theorem certified_bind {x : EncodingM C β} {next : β → EncodingM C γ}
    (hx : Certified (k := k) (B := B) x)
    (hn : ∀ a, Certified (k := k) (B := B) (next a)) :
    Certified (k := k) (B := B) (x >>= next) := by
  intro sc st memo low
  simp only [Bind.bind, EncodingM.run_bind]
  refine .bind (hx sc st memo (fun _ _ _ _ _ h => low _ _ _ _ _ (.inl h))) ?_
  intro a st' memo' run
  exact hn a sc st' memo' fun _ _ _ _ _ h => low _ _ _ _ _ (.inr ⟨a, st', memo', run, h⟩)

private theorem certified_list (xs : List γ) (init : β) (step : γ → β → EncodingM C (ForInStep β))
    (h : ∀ a b, Certified (k := k) (B := B) (step a b)) :
    Certified (k := k) (B := B) (forIn xs init step) := by
  induction xs generalizing init with
  | nil => exact certified_pure _
  | cons a xs ih =>
    rw [List.forIn_cons]
    refine certified_bind (h a init) fun out => ?_
    cases out with
    | done => exact certified_pure _
    | yield => exact ih _

private theorem certified_stmts (tag : HoistEncodeConditional.Site) (ss : List RawStmt) :
    Certified (k := k) (B := B) (EncodingM.statements tag ss : EncodingM C (SProg C)) := by
  induction ss with
  | nil => exact certified_pure _
  | cons _ _ ih =>
    exact certified_bind (certified_request _ _) fun _ => certified_bind ih fun _ => certified_pure _

local macro "certify_encoder" : tactic => `(tactic|
  (first
    | solve | exact certified_pure _
    | solve | exact certified_lift _
    | solve | apply certified_stmts
    | solve | apply certified_request
    | (refine certified_bind ?_ (fun _ => ?_))
    | (refine certified_list _ _ _ (fun _ _ => ?_))
    | (rw [Std.Range.forIn_eq_forIn_range'])
    | split
    | dsimp only))

variable [FreshNames]

private theorem certified_bytes (tag : HoistEncodeConditional.Site) (a : RawExpr) :
    Certified (k := k) (B := B) (EncodingM.bytes tag a : EncodingM C (SProg C × String)) := by
  unfold EncodingM.bytes
  repeat' certify_encoder

private theorem certified_nested (args : List RawExpr) (marks : List (Option AbiKind))
    (sel : Option RawExpr) :
    Certified (k := k) (B := B) (EncodingM.nested args marks sel : EncodingM C _) := by
  unfold EncodingM.nested
  repeat' first | (solve | apply certified_bytes) | certify_encoder

private theorem certified_standard (args : List RawExpr) (marks : List (Option AbiKind))
    (sel : Option RawExpr) :
    Certified (k := k) (B := B) (EncodingM.standard false args marks sel : EncodingM C _) := by
  unfold EncodingM.standard
  refine certified_bind (certified_nested args marks sel) fun _ => ?_
  extract_lets P base parts len pad words finish start select
  suffices main : ∀ P selW, Certified (k := k) (B := B) (start P selW) by
    dsimp only [select]
    clear_value start
    repeat' first | (solve | apply main) | certify_encoder
  intro P selW
  dsimp only [start]
  refine certified_bind (certified_list _ _ _ (fun _ _ => ?_)) fun _ => ?_
  · repeat' first | (solve | apply certified_bytes) | certify_encoder
  · refine certified_bind (certified_lift (freshCapture "mv")) fun _ => ?_
    refine certified_bind (certified_lift (freshCapture "se")) fun _ => ?_
    refine certified_bind (certified_lift (freshCapture "se")) fun _ => ?_
    cases selW <;> dsimp only
    all_goals repeat' certify_encoder

end Encoder

section Revert
variable [FreshNames] {C : Contract} {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]
  {p : Call → ElabScope → α} {R : RawExpr → RawExpr → Prop}

private abbrev measured (C : Contract) (p : Call → ElabScope → α) :=
  knotWith (ElabV3.weightedRank C p) C

private abbrev expected (C : Contract) (e : String) : List (Option PrimTy) :=
  ((lookupBy e C.errors).map fun d =>
    d.params.map fun (_, T) => match T with | .prim p => some p | _ => none).getD []

/-- A proof-side name for the reference validation action in `elabStmt1With`.
The final-arm proof uses this definition at that action by definitional equality. -/
def referenceMarks (C : Contract) (e : String) (d : FunDecl) (args : List RawExpr) :
    ElabM (List (Option AbiKind)) :=
  (d.params.zip args).mapM fun ((n, T), a) => do
    match T with
    | .prim p => pure (some (AbiKind.ofValue p d.widths n))
    | .ref R =>
      let ws := shapeUnder d.widths n
      unless !errorAbiHasEnum (.ref R) ws "" && (AbiTy.of (.ref R) ws "").isSome do
        throw s!"`{e}`: a custom error's reference type is not ABI-encodable"
      if a.bytesLit?.isSome then
        unless R == bytesR && lookupBy (n ++ "[]#bytes") d.widths == some 1 do
          throw s!"`{e}`: a byte literal needs a bytes/string error parameter"
      else
        match synth C (← nctx) a with
        | .ok (.mpath (.ref S) _) | .ok (.path (.ref S) _) =>
          unless S == R do throw s!"`{e}`: custom error reference type mismatch"
        | _ => throw s!"`{e}`: custom error argument is not a reference place"
        ElabM.lift (shapeCheck C (← ctx) ws a)
      pure none

private abbrev selector (sig : String) : Option RawExpr :=
  some (.num (Semantics.customSelector sig).toNat)

/-- The guards and successful prefix that deliver operands and marks to the
reference-bearing custom-error encoder. -/
structure EncodingReady (C : Contract) (k : DecodeKnot C) (e : String)
    (prepared : List RawExpr) (sc : ElabScope) (sig : String)
    (args : List RawExpr) (marks : List (Option AbiKind)) (st : ECtx × Nat) (memo : CallMemo) : Prop where
  retained : (sc.selfFrame || sc.retainFailureData) = true
  prefixRun : ∃ d P st₀ memo₀ st₁ memo₁,
    errorSignature? C e = some (d, sig) ∧
    d.params.any (fun (_, T) => T matches .ref _) = true ∧
    (d.params.length == args.length) = true ∧
    eagerArgsWith C (callBodyRec C k).hoist prepared false (expected C e) sc st₀ memo₀ =
      .ok (((P, args), st₁), memo₁) ∧
    referenceMarks C e d args sc st₁ memo₁ = .ok ((marks, st), memo)

/-- Comparisons for eager argument requests, the named standard-encoding sites,
and the reached memory capture after its shape check. -/
structure RevertErrorBounds (C : Contract) (R : RawExpr → RawExpr → Prop)
    (p : Call → ElabScope → α) : Prop where
  argument : ∀ e args prepared sc Γ, ErrorArgs C sc Γ e args prepared →
    ∀ a ∈ prepared, ∀ i, Requests C R a i →
      WellFoundedRelation.rel (p i sc) (p (.stmt (.revertErr e args)) sc)
  encode : ∀ e args prepared sc Γ, ErrorArgs C sc Γ e args prepared →
    ∀ sig values marks st memo, EncodingReady C (measured C p) e prepared sc sig values marks st memo →
    ∀ site, EncodingM.StandardBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.stmt (.revertErr e args)) sc)
      (measured C p) false values marks (selector sig) sc st memo site
  memory : ∀ e args prepared sc Γ, ErrorArgs C sc Γ e args prepared →
    ∀ sig values marks st memo, EncodingReady C (measured C p) e prepared sc sig values marks st memo →
    ∀ Q bytes st' memo',
      (callBodyRec C (measured C p)).abiEncode true false values marks (selector sig) sc st memo =
        .ok (((Q, bytes), st'), memo') →
      shapeCheck C st'.1 dynBytesRows bytes = .ok () →
    ∀ tag s sc' st'' memo'',
      (EncodingM.bytes .body bytes).reaches (fun s => measured C p (.stmt s))
        sc st' memo' tag s sc' st'' memo'' →
      Under C p (.revertErr e args) sc ⟨.stmt s, sc', st'', memo''⟩

private theorem final_below (bounds : RevertErrorBounds C R p) (within : WithinV2 C R p)
    {e args prepared sc Γ} (prep : ErrorArgs C sc Γ e args prepared) (st memo) :
    Below C (measured C p) (Under C p (.revertErr e args) sc)
      (fun K => (callBodyRec C K).elabStmt1 (.revertErr e prepared)) sc st memo := by
  refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
  unfold elabStmt1With
  dsimp only
  refine .bind (eager_hoists prepared false (expected C e) sc
    (fun a ha => low_hoistsV2 within (bounds.argument e args prepared sc Γ prep a ha)) st memo)
      fun ⟨P, values⟩ firstState firstMemo eager => ?_
  refine .known (v := firstState.1.toNCtx) (st' := firstState) (memo' := firstMemo) rfl ?_
  refine .known (v := sc) (st' := firstState) (memo' := firstMemo) rfl ?_
  refine .known (v := sc) (st' := firstState) (memo' := firstMemo) rfl ?_
  refine .ite (fun retained => ?_) (fun _ => .const _ _ _ _)
  cases signed : errorSignature? C e with
  | none => exact .const _ _ _ _
  | some signature =>
    obtain ⟨d, sig⟩ := signature
    refine .ite (fun references => ?_) (fun _ => .const _ _ _ _)
    refine .ite (fun arity => ?_) (fun _ => .refused "custom error arity mismatch" _ _ _ _)
    refine .known (v := PUnit.unit) (st' := firstState) (memo' := firstMemo) rfl ?_
    refine .bind (.const (referenceMarks C e d values) _ _ _) fun marks st' memo' marked => ?_
    have ready : EncodingReady C (measured C p) e prepared sc sig values marks st' memo' :=
      ⟨retained, d, P, st, memo, firstState, firstMemo, signed, references, arity, eager, marked⟩
    have encoded : Below C (measured C p) (Under C p (.revertErr e args) sc)
        (fun K => (callBodyRec C K).abiEncode true false values marks (selector sig)) sc st' memo' :=
      .transfer (fun K => congrArg (fun act => act sc st' memo')
        (EncodingM.run_standard K false values marks (selector sig)).symm)
        (certified_standard values marks (selector sig) sc st' memo'
          (fun tag => bounds.encode e args prepared sc Γ prep sig values marks st' memo' ready tag))
    refine .bind encoded fun ⟨Q, bytes⟩ afterState afterMemo run => ?_
    simp only [bind_assoc]
    refine .known (F := ctx) (v := afterState.1) (st' := afterState) (memo' := afterMemo) rfl ?_
    refine .bind (.const (ElabM.lift (shapeCheck C afterState.1 dynBytesRows bytes)) _ _ _)
      fun shapeResult scState scMemo checked => ?_
    cases shapeResult
    obtain ⟨shape, _⟩ := lift_ok checked
    rw [shape] at checked
    cases checked
    have mem : Below C (measured C p) (Under C p (.revertErr e args) sc)
        (fun K => (callBodyRec C K).abiMemBytes bytes) sc afterState afterMemo :=
      .transfer (fun K => congrArg (fun act => act sc afterState afterMemo)
        (EncodingM.run_bytes .body bytes (fun s => K (.stmt s))).symm)
        (certified_bytes .body bytes sc afterState afterMemo
          (bounds.memory e args prepared sc Γ prep sig values marks st' memo' ready
            Q bytes afterState afterMemo run shape))
    exact .bind mem fun _ _ _ _ => .const _ _ _ _

/-- The revertErr field at every statement entry, in any well-founded order. -/
theorem revertErr (bounds : RevertErrorBounds C R p) (within : WithinV2 C R p)
    (e : String) (args : List RawExpr) (sc st memo) :
    StmtSelectedDecreasesAt C p (.revertErr e args) sc st memo :=
  revertErr_route e args sc st memo (fun _ prep => final_below bounds within prep)

/-- The result has the exact type of the corresponding family field. -/
example (families : StatementCasesV2.StatementFamilies C p)
    (bounds : RevertErrorBounds C R p) (within : WithinV2 C R p) :
    StatementCasesV2.StatementFamilies C p :=
  { families with revertErr := revertErr bounds within }

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementRevertErrorGeneralOrder.revertErr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms revertErr

end Revert
end Solidity.ElabKnotLaws.RankClosed.StatementRevertErrorGeneralOrder
