import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementCases
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Encode
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Evaluated
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.PushPop
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.PushWrap
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.RequireError
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Slice
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.ValueCall
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.WrapAssign

/-! **Every open family follows from inequalities on the potential**: `openFamilies` gives all
of `RankClosed.StatementCases.OpenFamilies` from `BranchBounds`, `HoistBounds` and `FormBounds`,
at outputs of the measured knot `Within` a relation. Besides the potential, `FormBounds` speaks
of raw syntax, scopes, outcomes of pure passes and, for reference data of an error, runs of its
encoder under the callbacks that `S` admits. A second premise, `calls`, speaks of the measured
knot: `S` admits its calls, which is free when `S` is always true.

That some potential satisfies them all is not shown. An always-true `R` does not do: the
requests of one condition then include its own conditional, and the call premise of a memory
declaration fails at a right-hand side that is not `settled` (`no_bounds_for_all` and
`no_memory_for_all` in `Examples/ElabTotal/StmtDecreases.lean`). And since
`HoistBounds` is taken at every statement here, its `own` at `revertRaw` of the panic bytes
opposes `CallTailBounds` (`RankPotential/Conflicts.lean`). The potential is in
`Nat`: the fields of `RankClosed.StatementCasesV2` at other orders do not follow. Blocks and source
loops are no open family; their theorems take all of `StmtBounds`. This neither defines `rankV3`
nor proves `Solidity.Goals.elabKernelTotal`. -/

namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2
open HoistCallTailDecreases (Requests)
open ElabKnotLaws.RankClosed.StatementCases (OpenFamilies)

/-- The inequalities of the statement forms that do more than hoist, each at the statement's own
reader unless it says otherwise. `Requests C R e` is what hoisting `e` may request. -/
structure FormBounds [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (p : Call → ElabScope → Nat)
    (S : (RawStmt → ElabM (SProg C)) → Prop) : Prop where
  assign : ∀ l r sc Γ l' r', Prepared C sc Γ (.assign l r) (.assign l' r') →
    (∀ i, Requests C R l' i ∨ Reaches C R r' i → p i sc < p (.stmt (.assign l r)) sc) ∧
    ∀ f as, Left R r' (.call f as) → CallBelow C sc f as fun i => p i sc < p (.stmt (.assign l r)) sc
  decl : ∀ T x r sc Γ r', Prepared C sc Γ (.decl T x (some r)) (.decl T x (some r')) →
    (∀ i, Reaches C R r' i → p i sc < p (.stmt (.decl T x (some r))) sc) ∧
    ∀ f as, Left R r' (.call f as) → ∀ res w,
      p (.callRet f as res w false false true false) sc < p (.stmt (.decl T x (some r))) sc
  storage : ∀ T x r sc Γ r', Prepared C sc Γ (.declStorage T x (some r)) (.declStorage T x (some r')) →
    (∀ i, Reaches C R r' i → p i sc < p (.stmt (.declStorage T x (some r))) sc) ∧
    ∀ f as, LeftRef sc R r' (.call f as) →
      p (.callRet f as none 256 false false false false) sc < p (.stmt (.declStorage T x (some r))) sc
  memory : ∀ T x r sc Γ r', Prepared C sc Γ (.declMemory T x (some r)) (.declMemory T x (some r')) →
    (∀ i, Reaches C R r' i → p i sc < p (.stmt (.declMemory T x (some r))) sc) ∧
    ∀ f as, LeftRef sc R r' (.call f as) →
      CallBelow C sc f as fun i => p i sc < p (.stmt (.declMemory T x (some r))) sc
  /-- The base of a calldata slice, hoisted before the passes run on a declaration of its type. -/
  base : ∀ x e sc, let s := RawStmt.declMemory (.named "#sliceBase") x (some e)
    (∀ i, Requests C R e i → p i sc < p (.stmt s) sc) ∧
    ∀ e', R e e' → ∀ T Γ r, Prepared C sc Γ (.declMemory (.array T) x (some e')) (.declMemory (.array T) x (some r)) →
      (∀ i, Reaches C R r i → p i sc < p (.stmt s) sc) ∧
      ∀ f as, LeftRef sc R r (.call f as) → CallBelow C sc f as fun i => p i sc < p (.stmt s) sc
  opAssign : ∀ op l r sc Γ l' r', Prepared C sc Γ (.opAssign op l r) (.opAssign op l' r') →
    (∀ i, Requests C R l' i ∨ Requests C R r' i → p i sc < p (.stmt (.opAssign op l r)) sc) ∧
    (Rewrites op = true → ∀ l₂ r₂ Γ' e, R l' l₂ → HoistCallTailDecreases.Output R r' r₂ →
      narrowWrapNode C sc.unchecked Γ' (.binop op l₂ r₂) = .ok e → isCall e = true →
        p (.stmt (.assign l₂ e)) sc < p (.stmt (.opAssign op l r)) sc)
  /-- The push that `b.push() op= r;`, `b.push()++;` and `b.push()--;` generate in `unchecked`. -/
  wrapped : ∀ s sc Γ s' op b r, sc.unchecked = true → Passed C sc Γ s s' →
    (s' = .pushOpAssign op b r ∨ ∃ step, s' = .pushIncDec step b ∧ op = stepOp step ∧ r = .num 1) →
    ∀ t, Pushes op b r t → p (.stmt t) sc < p (.stmt s) sc
  member : ∀ e m as, m = "push" ∨ m = "pop" → ∀ sc Γ e' as',
    Prepared C sc Γ (.call (.field e m) as) (.call (.field e' m) as') →
    (∀ i, (Reaches C R e' i ∨ ∃ a ∈ as', Requests C R a i) → p i sc < p (.stmt (.call (.field e m) as)) sc) ∧
    ∀ g bs, Left R e' (.call g bs) →
      p (.callRet g bs none 256 false false false false) sc < p (.stmt (.call (.field e m) as)) sc ∧
      ∀ a ∈ as', ∀ b, R a b → ∀ i, Requests C R b i → p i sc < p (.stmt (.call (.field e m) as)) sc
  transfer : ∀ e as sc Γ e' as', Prepared C sc Γ (.call (.field e "transfer") as) (.call (.field e' "transfer") as') →
    ∀ i, (Requests C R e' i ∨ ∃ a ∈ as', Requests C R a i) → p i sc < p (.stmt (.call (.field e "transfer") as)) sc
  named : ∀ f as sc, evaluated C f = false → ∀ Γ as', ArgsPrepared C sc Γ f as as' →
    CallStmtBelow C R sc f as' fun i => p i sc < p (.stmt (.call (.name f) as)) sc
  value : ∀ e as sc, (∀ e', e.orderNamed sc.funs = .ok e' → functionValue e' = true) →
    ∀ Γ as', ArgsPrepared C sc Γ callValueName (e :: as) as' →
    CallStmtBelow C R sc callValueName as' fun i => p i sc < p (.stmt (.call e as)) sc
  builtin : ∀ w g as sc Γ args', evaluatedAs C w = some g → EvalPrepared C sc Γ g as args' →
    ∀ a ∈ args', ∀ i, Requests C R a i → p i sc < p (.stmt (.call w as)) sc
  loop : ∀ a c ss sc Γ a' c', Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) →
    ∀ e ∈ loopHoists a' c', ∀ i, Requests C R e i → p i sc < p (.stmt (.loop a c ss)) sc
  revertErr : ∀ e args sc Γ args', ErrorArgs C sc Γ e args args' →
    (∀ a ∈ args', ∀ i, Requests C R a i → p i sc < p (.stmt (.revertErr e args)) sc) ∧
    ∀ values, HeldArgs R args' values → ∀ s, ErrorData C S e values sc s →
      p (.stmt s) sc < p (.stmt (.revertErr e args)) sc
  requireErr : ∀ c e args sc, (lookupBy e C.errors).isSome = true → ∀ Γ args' w c', Checked C sc Γ e c args args' w c' →
    (∀ i, Requests C R c' i → p i sc < p (.stmt (.requireErr c e args)) sc) ∧
    ∀ t els, w = (.ite · t els) → ∀ s, s ∈ t ∨ s ∈ els →
      p (.stmt s) {sc with top := false} < p (.stmt (.requireErr c e args)) sc
  requireCall : ∀ c e args sc, lookupBy e C.errors = none →
    (∀ Γ c' m', Undeclared C sc Γ e c args c' m' →
      (∀ i, Requests C R c' i ∨ Requests C R m' i → p i sc < p (.stmt (.requireErr c e args)) sc) ∧
      (∀ v x, R m' v → p (.stmt (holder "string" x v)) sc < p (.stmt (.requireErr c e args)) sc) ∧
      (m'.bytesLit?.isSome = true →
        p (.stmt (.revertReason m')) {sc with top := false} < p (.stmt (.requireErr c e args)) sc)) ∧
    ∀ x, p (.stmt (.revertReason (.name x))) {sc with top := false} < p (.stmt (.requireErr c e args)) sc
  send : ∀ T x r a sc Γ x' r' a', Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
    (∀ e, e = r' ∨ e = a' → ∀ i, Requests C R e i → p i sc < p (.stmt (.send T x r a true)) sc) ∧
    (∀ v, R a' v → ∀ d, sc.funs.find? (·.1 == "receive") = some ("receive", d) →
      (d.params.isEmpty && d.rets.isEmpty && d.mods.isEmpty) = true →
      p (.callRet "receive" [v] none 256 true false false true) (receiveReader d sc) < p (.stmt (.send T x r a true)) sc) ∧
    (∀ b, p (.stmt (.assign x' (.bool b))) sc < p (.stmt (.send T x r a true)) sc) ∧
    p (.stmt (.assign x' (.bool false))) {sc with top := false} < p (.stmt (.send T x r a true)) sc
  /-- The declarations of a tuple's names, slices included. -/
  declared : ∀ vs r sc T x, some (T, x) ∈ vs → p (.stmt (.decl T x none)) sc < p (.stmt (.tupleDecl vs r)) sc
  tupleAssign : ∀ ls r sc Γ, Undecoded C sc Γ r → ∀ ls' r', Prepared C sc Γ (.tupleAssign ls r) (.tupleAssign ls' r') →
    TupleBelow C R sc false ls' r' fun i => p i sc < p (.stmt (.tupleAssign ls r)) sc
  tupleDecl : ∀ vs r sc Γ, Undecoded C sc Γ r → ∀ r', Prepared C sc Γ (.tupleDecl vs r) (.tupleDecl vs r') →
    TupleBelow C R sc true (vs.map fun v => v.map fun (_, x) => .name x) r'
      fun i => p i sc < p (.stmt (.tupleDecl vs r)) sc
  /-- The assignments that a tuple from `abi.decode(d, (T, U))` generates. -/
  decodeAssign : ∀ ls r sc Γ r₁ ls₁ ls₂ d ts,
    (RawStmt.tupleAssign ls r).mapExprsM (·.orderNamed sc.funs) = .ok (.tupleAssign ls₁ r₁) →
    (RawStmt.tupleAssign ls₁ r₁).mapExprsM (fnPure C Γ) = .ok (.tupleAssign ls₂ (.call "abi.decode" [d, .tuple ts])) →
    ls₂.length = ts.length → ∀ x, ∀ s ∈ decodeAssigns C x ls₂ d ts, p (.stmt s) sc < p (.stmt (.tupleAssign ls r)) sc
  decodeDecl : ∀ vs r sc Γ r₁ d ts, r.orderNamed sc.funs = .ok r₁ →
    fnPure C Γ r₁ = .ok (.call "abi.decode" [d, .tuple ts]) → vs.length = ts.length →
    ∀ x, ∀ s ∈ decodeDecls C x vs d ts, p (.stmt s) sc < p (.stmt (.tupleDecl vs r)) sc
  /-- A tuple decoded from a calldata slice: what opens the slice, and what its decoding on the
  opened view generates or requests, as for a tuple from `abi.decode` there. -/
  sliceAssign : ∀ ls view rest sc t v pre, inlineSliceOpen t view = .ok (v, pre) →
    let s := RawStmt.tupleAssign ls (.call "#sliceDecode" (view :: rest))
    let r := RawExpr.call "abi.decode" (viewOf v :: rest)
    (∀ q ∈ pre, p (.stmt q) sc < p (.stmt s) sc) ∧
    (∀ Γ r₁ ls₁ ls₂ d ts, (RawStmt.tupleAssign ls r).mapExprsM (·.orderNamed sc.funs) = .ok (.tupleAssign ls₁ r₁) →
      (RawStmt.tupleAssign ls₁ r₁).mapExprsM (fnPure C Γ) = .ok (.tupleAssign ls₂ (.call "abi.decode" [d, .tuple ts])) →
      ls₂.length = ts.length → ∀ x, ∀ q ∈ decodeAssigns C x ls₂ d ts, p (.stmt q) sc < p (.stmt s) sc) ∧
    ∀ Γ ls' r', Undecoded C sc Γ r → Prepared C sc Γ (.tupleAssign ls r) (.tupleAssign ls' r') →
      TupleBelow C R sc false ls' r' fun i => p i sc < p (.stmt s) sc
  sliceDecl : ∀ vs view rest sc t v pre, inlineSliceOpen t view = .ok (v, pre) →
    let s := RawStmt.tupleDecl vs (.call "#sliceDecode" (view :: rest))
    let r := RawExpr.call "abi.decode" (viewOf v :: rest)
    (∀ q ∈ pre, p (.stmt q) sc < p (.stmt s) sc) ∧
    (∀ Γ r₁ d ts, r.orderNamed sc.funs = .ok r₁ → fnPure C Γ r₁ = .ok (.call "abi.decode" [d, .tuple ts]) →
      vs.length = ts.length → ∀ x, ∀ q ∈ decodeDecls C x vs d ts, p (.stmt q) sc < p (.stmt s) sc) ∧
    ∀ Γ r', Undecoded C sc Γ r → Prepared C sc Γ (.tupleDecl vs r) (.tupleDecl vs r') →
      TupleBelow C R sc true (vs.map fun v => v.map fun (_, x) => .name x) r' fun i => p i sc < p (.stmt s) sc

variable [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → Nat}
  {S : (RawStmt → ElabM (SProg C)) → Prop}

/-- **All the open families**, from inequalities on the potential and outputs `Within` `R`. -/
theorem openFamilies (branches : BranchBounds C p) (hoists : HoistBounds C R p fun _ => True)
    (forms : FormBounds C R p S) (out : Within C R p)
    (calls : S fun s => knotWith (ElabV3.weightedRank C p) C (.stmt s)) : OpenFamilies C p := by
  have light (s sc st memo) (one : hoistOnly sc s = true) : StmtArmConditional.StmtSelectedDecreasesAt C p s sc st memo :=
    anyHoist branches hoists out s sc st memo trivial one
  have member (e m as sc st memo) (own : m = "push" ∨ m = "pop") :
      StmtArmConditional.StmtSelectedDecreasesAt C p (.call (.field e m) as) sc st memo :=
    anyMember out e m as own sc st memo (fun Γ e' as' prep => (forms.member e m as own sc Γ e' as' prep).1)
      fun Γ e' as' prep => (forms.member e m as own sc Γ e' as' prep).2
  have transfer (e as sc st memo) : StmtArmConditional.StmtSelectedDecreasesAt C p (.call (.field e "transfer") as) sc st memo :=
    anyTransferArgs out e as sc st memo (forms.transfer e as sc)
  have opAssign (op l r sc st memo) : StmtArmConditional.StmtSelectedDecreasesAt C p (.opAssign op l r) sc st memo :=
    anyOpAssign out op l r sc st memo (fun Γ l' r' prep => (forms.opAssign op l r sc Γ l' r' prep).1)
      fun rewrites Γ l' r' prep => (forms.opAssign op l r sc Γ l' r' prep).2 rewrites
  have call (w as sc st memo) : StmtArmConditional.StmtSelectedDecreasesAt C p (.call w as) sc st memo := by
    rcases callee_cases C sc w with ⟨f, rfl⟩ | ⟨g, builtin⟩ | ⟨e, m, rfl, rfl | own⟩ | value
    · cases called : evaluated C f with
      | true => exact anyEvaluated out _ f as sc st memo (by simp [evaluatedAs, called]) fun Γ args' prep =>
          forms.builtin _ f as sc Γ args' (by simp [evaluatedAs, called]) prep
      | false => exact anyNamedCall out f as sc st memo called (forms.named f as sc called)
    · exact anyEvaluated out w g as sc st memo builtin fun Γ args' prep => forms.builtin w g as sc Γ args' builtin prep
    · exact transfer e as sc st memo
    · exact member e m as sc st memo own
    · exact anyValueCall out w as sc st memo value (forms.value w as sc value)
  have wrapped (s sc st memo) (wraps : sc.unchecked = true)
      (form : (∃ op b r, s = .pushOpAssign op b r) ∨ ∃ op b, s = .pushIncDec op b) :
      StmtArmConditional.StmtSelectedDecreasesAt C p s sc st memo :=
    anyWrappedPush s sc st memo wraps form fun Γ s' op b r => forms.wrapped s sc Γ s' op b r wraps
  exact {
    assign := fun l r sc st memo => anyAssign out l r sc st memo (fun Γ l' r' prep => (forms.assign l r sc Γ l' r' prep).1)
      fun Γ l' r' prep => (forms.assign l r sc Γ l' r' prep).2
    declInit := fun T x e sc st memo => anyDecl out T x e sc st memo (fun Γ r' prep => (forms.decl T x e sc Γ r' prep).1)
      fun Γ r' prep => (forms.decl T x e sc Γ r' prep).2
    declStorageInit := fun T x e sc st memo => anyStorageDecl out T x e sc st memo
      (fun Γ r' prep => (forms.storage T x e sc Γ r' prep).1) fun Γ r' prep => (forms.storage T x e sc Γ r' prep).2
    declMemoryInit := fun T x e plain sc st memo => anyMemoryDecl out T x e sc st memo plain
      (fun Γ r' prep => (forms.memory T x e sc Γ r' prep).1) fun Γ r' prep => (forms.memory T x e sc Γ r' prep).2
    sliceBase := fun x e sc st memo => anySliceBase out x e st memo (forms.base x e sc).1
      (fun e' h T Γ r prep => ((forms.base x e sc).2 e' h T Γ r prep).1)
      fun e' h T Γ r prep => ((forms.base x e sc).2 e' h T Γ r prep).2
    deleteLoud := fun _ _ _ _ _ => light _ _ _ _ rfl
    incDecLoud := fun _ _ _ _ _ _ => light _ _ _ _ rfl
    assignIncDecLoud := fun _ _ _ _ _ _ _ => light _ _ _ _ rfl
    assignPushLoud := fun _ _ _ _ _ _ => light _ _ _ _ rfl
    declPushLoud := fun _ _ _ _ _ _ _ => light _ _ _ _ rfl
    declStoragePushLoud := fun _ _ _ _ _ _ _ => light _ _ _ _ rfl
    opAssignLoud := fun op l r _ sc st memo _ => opAssign op l r sc st memo
    opAssignOther := fun op l r _ sc st memo => opAssign op l r sc st memo
    pushIncDecLoud := fun _ _ _ _ _ checked _ => light _ _ _ _ (by simp [hoistOnly, checked])
    pushIncDecWrapping := fun op b sc st memo wraps => wrapped _ sc st memo wraps (.inr ⟨op, b, rfl⟩)
    pushOpAssignLoud := fun _ _ _ _ _ _ checked _ => light _ _ _ _ (by simp [hoistOnly, checked])
    pushOpAssignWrapping := fun op b r sc st memo wraps => wrapped _ sc st memo wraps (.inl ⟨op, b, r, rfl⟩)
    pushValue := fun b a _ sc st memo => member b "push" [a] sc st memo (.inl rfl)
    pushEmpty := fun b sc st memo => member b "push" [] sc st memo (.inl rfl)
    pushMany := fun b a a' args sc st memo => member b "push" (a :: a' :: args) sc st memo (.inl rfl)
    pop := fun b args sc st memo => member b "pop" args sc st memo (.inr rfl)
    transferLoud := fun r a sc st memo _ => transfer r [a] sc st memo
    transferOther := fun r args _ sc st memo => transfer r args sc st memo
    callName := fun _ args sc st memo => call _ args sc st memo
    callMember := fun _ _ args _ _ _ sc st memo => call _ args sc st memo
    callValue := fun f args _ _ sc st memo => call f args sc st memo
    iteLoud := fun _ _ _ _ _ _ _ => light _ _ _ _ rfl
    requireLoud := fun _ _ _ _ _ => light _ _ _ _ rfl
    assertLoud := fun _ _ _ _ _ => light _ _ _ _ rfl
    evalLoud := fun _ _ _ _ _ => light _ _ _ _ rfl
    requireMsgLoud := fun _ _ _ _ _ _ => light _ _ _ _ rfl
    revertReasonComputed := fun _ _ _ _ _ => light _ _ _ _ rfl
    requireReasonOther := fun _ _ _ _ _ _ => light _ _ _ _ rfl
    revertRaw := fun _ _ _ _ => light _ _ _ _ rfl
    revertErr := fun e args sc st memo => anyRevertData out calls e args sc st memo (forms.revertErr e args sc)
    requireErr := fun c e args sc st memo => by
      cases declared : lookupBy e C.errors with
      | none =>
        exact anyRequireCall out c e args sc st memo declared (forms.requireCall c e args sc declared).1
          (forms.requireCall c e args sc declared).2
      | some =>
        exact anyRequireErr out c e args sc st memo (by simp [declared])
          (forms.requireErr c e args sc (by simp [declared]))
    sendLoud := fun _ _ _ _ _ _ _ _ => light _ _ _ _ rfl
    sendAllGas := fun T x r a sc st memo => anyValueSend out T x r a sc st memo
      (fun Γ x' r' a' prep => (forms.send T x r a sc Γ x' r' a' prep).1)
      (fun Γ x' r' a' prep => (forms.send T x r a sc Γ x' r' a' prep).2.1)
      (fun Γ x' r' a' prep => (forms.send T x r a sc Γ x' r' a' prep).2.2.1)
      fun Γ x' r' a' prep => (forms.send T x r a sc Γ x' r' a' prep).2.2.2
    tupleDecl := fun vs e plain sc st memo => by
      have slice : slicedDecode? (.tupleDecl vs e) = none := by
        unfold slicedDecode?; split <;> simp_all
      rcases decode_cases C sc st.1 e with other | ⟨free, decode⟩
      · exact anyTupleDecl out vs e st memo slice other (forms.declared vs e sc) (forms.tupleDecl vs e sc)
      · exact anyTupleDecodeDecl vs e st memo slice free decode (forms.decodeDecl vs e sc)
    tupleDeclSlice := fun vs view rest sc st memo => anySliceDecodeDecl out vs view rest st memo
      (fun t v pre h => (forms.sliceDecl vs view rest sc t v pre h).1)
      (fun t v pre h => (forms.sliceDecl vs view rest sc t v pre h).2.1) (forms.declared vs _ sc)
      fun t v pre h => (forms.sliceDecl vs view rest sc t v pre h).2.2
    tupleAssign := fun ls e plain sc st memo => by
      have slice : slicedDecode? (.tupleAssign ls e) = none := by
        unfold slicedDecode?; split <;> simp_all
      rcases decode_cases C sc st.1 e with other | ⟨free, decode⟩
      · exact anyTupleAssign out ls e st memo slice other (forms.tupleAssign ls e sc)
      · exact anyTupleDecodeAssign ls e st memo slice free decode (forms.decodeAssign ls e sc)
    tupleAssignSlice := fun ls view rest sc st memo => anySliceDecodeAssign out ls view rest st memo
      (fun t v pre h => (forms.sliceAssign ls view rest sc t v pre h).1)
      (fun t v pre h => (forms.sliceAssign ls view rest sc t v pre h).2.1)
      fun t v pre h => (forms.sliceAssign ls view rest sc t v pre h).2.2
    loopLoud := fun a c ss sc st memo _ => anyLoop branches out a c ss sc st memo (forms.loop a c ss sc) }

/-- info: 'Solidity.ElabAgree.StmtDecreases.openFamilies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms openFamilies

end Solidity.ElabAgree.StmtDecreases
