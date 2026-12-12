import Solidity.Correctness.Lowering.Total.OperationOverflowStorageCopyStores
import Solidity.Correctness.Lowering.Total.OperationOverflowLocationIndex

/-! One staged location-evaluation step, parameterized by its recursive calls. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env} {Γ : Source.RCtx}

abbrev LocationExpression (E : Source.Env) (Γ : Source.RCtx) :=
  Nat → {τ : Source.STy} → Source.RExpr E Γ τ → StoreCopyM E Γ (SRVal E.layout τ)

abbrev LocationKey (E : Source.Env) (Γ : Source.RCtx) :=
  Nat → {τ : Source.STy} → SRVal E.layout τ → StoreCopyM E Γ Source.Step

private abbrev byteType : Source.STy := .fixedBytes 1 (by decide)

private def indexBytesLocation (F : Source.Fr) :
    SVal E.layout (.bytes l) → Nat → StoreCopyM E Γ (Source.Loc E.layout Γ byteType)
  | .original (.memRef _ addr), i => pure (.memByte addr i)
  | .original (.storRef proof p), i => do
    let len ← OptionT.mk (SM.lengthOfResolved F (embed (Source.Val.storRef proof p)))
    if i < len then pure (.stor (p.go (.index i)))
    else OptionT.lift (SM.liftSource (Source.panic .index))
  | _, _ => OptionT.lift (SM.halt (.source (.stuck "byte index")))

private def memberLocation (i : Nat) : SVal E.layout (.struct l decl) → Source.R (Source.Loc E.layout Γ τ)
  | .original (.storRef _ p) => .ok (.stor (p.go (.field i)))
  | .original (.memRef _ addr) => .ok (.mem addr i)
  | _ => Source.stuck "member"

/-- The selected predecessor and frame are supplied by the enclosing evaluator.
Zero fuel makes no child call. Each successor branch follows Source evaluation
order and retains the reached state if a child halts or is unavailable. -/
def evalLocation (child : LocationExpression E Γ) (key : LocationKey E Γ) (F : Source.Fr) :
    Nat → Source.RLVal E Γ τ → StoreCopyM E Γ (Source.Loc E.layout Γ τ)
  | 0, _ => OptionT.lift (SM.halt (.source .timeout))
  | _ + 1, .local i => pure (.local i)
  | _ + 1, .state decl _ _ => pure (.stor decl.path)
  | fuel + 1, .indexArray a _ i _ => do
    let base ← OptionT.lift (SM.liftSource (get (← child fuel a)))
    let index ← OptionT.lift (SM.liftSource (amount (← child fuel i)))
    OptionT.mk (SM.indexArrayResolved F base index)
  | fuel + 1, .indexMapping a k => do
    let base ← OptionT.lift (SM.liftSource (get (← child fuel a)))
    match base with
    | .original (.storRef _ path) =>
      let step ← key fuel (← child fuel k)
      pure (.stor (path.go step))
    | _ => OptionT.lift (SM.halt (.source (.stuck "mapping not in storage")))
  | fuel + 1, .indexBytes a _ i _ => do
    let base ← OptionT.lift (SM.liftSource (get (← child fuel a)))
    let index ← OptionT.lift (SM.liftSource (amount (← child fuel i)))
    indexBytesLocation F base index
  | fuel + 1, .member a _ i _ => do
    let base ← OptionT.lift (SM.liftSource (get (← child fuel a)))
    OptionT.lift (SM.liftSource (memberLocation i base))

/-- A Source result lifts into the staged store-copy monad, keeping its relation. -/
theorem liftResult_source {rel : α → β → Prop} {x : Source.R α} {y : Source.R β}
    (same : Unchecked.ResultRel rel x y) :
    StoreCopyRuns (E := E) (Γ := Γ) rel (OptionT.lift (SM.liftSource x)) (Source.EM.lift y) := by
  intro s t state
  cases x with
  | error h =>
    cases y with
    | error k =>
      change h = k at same
      subst k
      exact ⟨.error h, state⟩
    | ok _ => contradiction
  | ok x =>
    cases y with
    | error _ => contradiction
    | ok y => exact ⟨.ok same, state⟩

/-- Reading a related staged value gives a related Source read. -/
theorem get_related {x : SRVal E.layout τ} {y : Source.RVal E.layout τ} (h : projectR x = some y) :
    Unchecked.ResultRel (fun v w => project v = some w) (get x) y.get := by
  cases x with
  | val v =>
    simp only [projectR] at h
    cases pv : project v with
    | none => simp only [pv, Option.map_none, reduceCtorEq] at h
    | some w =>
      simp only [pv, Option.map_some, Option.some.injEq] at h
      subst y
      exact pv
  | const q => cases Option.some.inj h; rfl
  | strLit bytes => cases Option.some.inj h; rfl
  | hex q len => cases Option.some.inj h; rfl
  | tuple vs =>
    simp only [projectR] at h
    cases p : projectRs vs with
    | none => simp only [p, Option.map_none, reduceCtorEq] at h
    | some ws =>
      simp only [p, Option.map_some, Option.some.injEq] at h
      subst y
      rfl

private theorem amount_related {x : SRVal E.layout τ} {y : Source.RVal E.layout τ}
    (h : projectR x = some y) : amount x = y.amount := by
  cases x with
  | val v =>
    cases v with
    | original w =>
      rw [show SRVal.val (SVal.original w) = embedR (.val w) from rfl, projectR_embedR] at h
      have same := Option.some.inj h
      subst y
      exact amount_embedR (.val w)
    | wideInt signed n =>
      cases n with
      | int z bounded =>
        simp only [projectR, project] at h
        split at h
        · cases Option.some.inj h
          rfl
        · contradiction
      | memRef impossible _ => cases impossible
      | storRef impossible _ => cases impossible
      | cdRef impossible _ _ => cases impossible
    | udvt w =>
      simp only [projectR, project] at h
      cases p : project w with
      | none => simp only [p, Option.map_none, reduceCtorEq] at h
      | some v =>
        simp only [p, Option.map_some, Option.some.injEq] at h
        subst y
        rfl
  | const q => cases Option.some.inj h; rfl
  | strLit bs => cases Option.some.inj h; rfl
  | hex q len => cases Option.some.inj h; rfl
  | tuple xs =>
    simp only [projectR] at h
    cases p : projectRs xs with
    | none => simp only [p, Option.map_none, reduceCtorEq] at h
    | some ys =>
      simp only [p, Option.map_some, Option.some.injEq] at h
      subst y
      rfl

private theorem amount_source {x : SRVal E.layout τ} {y : Source.RVal E.layout τ}
    (h : projectR x = some y) :
    StoreCopyRuns (E := E) (Γ := Γ) Eq (OptionT.lift (SM.liftSource (amount x))) (Source.indexNat y) := by
  unfold Source.indexNat
  rw [amount_related h]
  apply liftResult_source
  cases y.amount <;> rfl

private theorem relatedObservation {left : SM E Γ (Option α)} {right : Source.EM E Γ α}
    (law : ∀ s t, StorageCopyStateRep s t →
      (left.run s).1 = ((right.run t).1.map some).mapError StageHalt.source ∧
        ((left.run s).2, (right.run t).2) = (s, t)) :
    StoreCopyRuns Eq (OptionT.mk left) right := by
  intro s t state
  obtain ⟨value, stayed⟩ := law s t state
  change CopyResult E Eq (left.run s).1 (right.run t).1 ∧ _
  have reached : StorageCopyStateRep (left.run s).2 (right.run t).2 := by
    obtain ⟨stageState, sourceState⟩ := Prod.mk.inj stayed
    rw [stageState, sourceState]
    exact state
  rw [value]
  cases (right.run t).1 with
  | ok r => exact ⟨.ok rfl, reached⟩
  | error h => exact ⟨.error h, reached⟩

private def sourceIndexBytes (F : Source.Fr) (v : Source.Val E.layout (.bytes l)) (i : Nat) :
    Source.EM E Γ (Source.Loc E.layout Γ byteType) := do
  match v with
  | .memRef _ addr => pure (.memByte addr i)
  | .storRef _ p =>
    if i < (← Source.readLen F p) then pure (.stor (p.go (.index i))) else Source.EM.lift (Source.panic .index)
  | _ => Source.EM.halt (.stuck "byte index")

private theorem indexBytes_source (F : Source.Fr) {x : SVal E.layout (.bytes l)}
    {y : Source.Val E.layout (.bytes l)} (h : project x = some y) (i : Nat) :
    StoreCopyRuns (E := E) (Γ := Γ) Eq (indexBytesLocation F x i) (sourceIndexBytes F y i) := by
  cases x with
  | original v =>
    rw [show SVal.original v = embed v from rfl, project_embed] at h
    have same := Option.some.inj h
    subst y
    cases v with
    | memRef _ addr => exact fun _ _ state => ⟨.ok rfl, state⟩
    | storRef proof p =>
      apply storeCopyBind_source (relatedObservation (fun s t related =>
        lengthOfResolved_source F s t related (project_embed (Source.Val.storRef proof p))))
      intro x y same
      subst y
      split <;> exact fun _ _ state => ⟨by first | exact .ok rfl | exact .error _, state⟩
    | cdRef _ _ _ => exact fun _ _ state => ⟨.error (.stuck "byte index"), state⟩

private def sourceMemberLocation (i : Nat) :
    Source.Val E.layout (.struct l decl) → Source.EM E Γ (Source.Loc E.layout Γ τ)
  | .storRef _ p => pure (.stor (p.go (.field i)))
  | .memRef _ addr => pure (.mem addr i)
  | _ => Source.EM.halt (.stuck "member")

private theorem member_source {x : SVal E.layout (.struct l decl)}
    {y : Source.Val E.layout (.struct l decl)} (h : project x = some y) (i : Nat) :
    StoreCopyRuns (E := E) (Γ := Γ) Eq (OptionT.lift (SM.liftSource (memberLocation i x)))
      (sourceMemberLocation (τ := τ) i y) := by
  cases x with
  | original v =>
    rw [show SVal.original v = embed v from rfl, project_embed] at h
    have same := Option.some.inj h
    subst y
    cases v with
    | memRef _ _ | storRef _ _ => exact fun _ _ state => ⟨.ok rfl, state⟩
    | cdRef _ _ _ => exact fun _ _ state => ⟨.error (.stuck "member"), state⟩

/-- The same predecessor expressions, source plan, and calldata knowledge flow
through every branch. The hypotheses are the expression and key calls made by
this one evaluator step, to be discharged by their recursive implementations. -/
theorem evalLocation_source (child : LocationExpression E Γ) (key : LocationKey E Γ)
    (G : Source.Glob E) (F : Source.Fr) (n : Nat) (loc : Source.RLVal E Γ τ)
    (plan : Source.FailureExecution.RuntimePlan) (calldataKnown : Bool)
    (childRelated : ∀ {σ} (e : Source.RExpr E Γ σ),
      StoreCopyRuns (fun x y => projectR x = some y) (child n.pred e) (Source.evalE G F n.pred e plan calldataKnown))
    (keyRelated : ∀ {σ} {x : SRVal E.layout σ} {y : Source.RVal E.layout σ}, projectR x = some y →
      StoreCopyRuns Eq (key n.pred x) (Source.keyStep F n.pred y)) :
    StoreCopyRuns Eq (evalLocation child key F n loc) (Source.evalLoc G F n loc plan calldataKnown) := by
  cases n with
  | zero => exact fun _ _ state => ⟨.error .timeout, state⟩
  | succ fuel =>
    cases loc with
    | «local» i => exact fun _ _ state => ⟨.ok rfl, state⟩
    | state d _ _ => exact fun _ _ state => ⟨.ok rfl, state⟩
    | indexArray a _ i _ =>
      apply storeCopyBind_source (childRelated a)
      intro x y raw
      apply storeCopyBind_source (liftResult_source (get_related raw))
      intro av bv base
      apply storeCopyBind_source (childRelated i)
      intro x y raw
      apply storeCopyBind_source (amount_source raw)
      intro k j same
      subst j
      exact relatedObservation (fun s t state => indexArrayResolved_source F s t state base k)
    | indexBytes a _ i _ =>
      apply storeCopyBind_source (childRelated a)
      intro x y raw
      apply storeCopyBind_source (liftResult_source (get_related raw))
      intro av bv base
      apply storeCopyBind_source (childRelated i)
      intro x y raw
      apply storeCopyBind_source (amount_source raw)
      intro k j same
      subst j
      exact indexBytes_source F base k
    | member a _ i _ =>
      apply storeCopyBind_source (childRelated a)
      intro x y raw
      apply storeCopyBind_source (liftResult_source (get_related raw))
      intro av bv base
      exact member_source base i
    | indexMapping a k =>
      apply storeCopyBind_source (childRelated a)
      intro x y raw
      apply storeCopyBind_source (liftResult_source (get_related raw))
      intro av bv base
      cases av with
      | original v =>
        rw [show SVal.original v = embed v from rfl, project_embed] at base
        have same := Option.some.inj base
        subst bv
        cases v with
        | storRef _ p =>
          apply storeCopyBind_source (childRelated k)
          intro x y raw
          apply storeCopyBind_source (keyRelated raw)
          intro x y same
          subst y
          exact fun _ _ state => ⟨.ok rfl, state⟩
        | memRef _ _ | cdRef _ _ _ =>
          exact fun _ _ state => ⟨.error (.stuck "mapping not in storage"), state⟩

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
