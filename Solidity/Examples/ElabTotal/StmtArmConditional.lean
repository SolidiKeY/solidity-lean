import Solidity.Correctness.Elab.KnotStable.StmtArmConditional
import Solidity.Correctness.Elab.KnotStable.CallDispatchConditional
import Solidity.Correctness.Elab.KernelAssembly

/-! Controls of the conditional Stmt arm: actual block and unchecked roots whose
selected certificates reach their body callbacks, a potential that pays for them,
a potential that does not, and why the certificate is the discharger's choice. -/
namespace Solidity.Examples.ElabTotal.StmtArmConditional
open Semantics ElabV2 ElabAgree ElabAgree.StmtTraceExistence ElabAgree.StmtArmConditional

variable (C : Contract) [FreshNames]

/-- The export has exactly the shape `stableOfArms` consumes. -/
example {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
    (p : Call → ElabScope → α) (selected : StmtSelectedDecreases C p)
    (hoistArm : ∀ e sc,
      (knotF C (cut (ElabV3.weightedRank C p) (ElabV3.weightedRank C p (.hoist e) sc)
        (knotWith (ElabV3.weightedRank C p) C)) (.hoist e)).run sc =
        (knotF C (knotWith (ElabV3.weightedRank C p) C) (.hoist e)).run sc)
    (callArm : ∀ f args res w t c rn sf sc,
      (knotF C (cut (ElabV3.weightedRank C p)
          (ElabV3.weightedRank C p (.callRet f args res w t c rn sf) sc)
          (knotWith (ElabV3.weightedRank C p) C)) (.callRet f args res w t c rn sf)).run sc =
        (knotF C (knotWith (ElabV3.weightedRank C p) C) (.callRet f args res w t c rn sf)).run sc) :
    Stable (ElabV3.weightedRank C p) (knotF C) (knotWith (ElabV3.weightedRank C p) C) :=
  ElabKnotLaws.stableOfArms C _ hoistArm (stmtArm C p selected) callArm

/-- The export route: a decrease at the export's own selected sites meets the
predicate, and the export's transport gives the same whole-entry equality. -/
example {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : Call → ElabScope → α) (k : DecodeKnot C) (s : RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (decreases : ∀ site ∈ exportSites C k s sc st memo,
      WellFoundedRelation.rel (μ site.entry site.scope) (μ (.stmt s) sc)) :
    SelectedDecreasesAt C μ k s sc st memo ∧
      knotF C k (.stmt s) sc st memo =
        knotF C (cut μ (μ (.stmt s) sc) k) (.stmt s) sc st memo :=
  ⟨.ofExport C μ k s sc st memo decreases, export_cut C μ k s sc st memo decreases⟩

/-- Sites of a statement list are its own statements, at the list's reader. -/
private def ListSite (sc : ElabScope) (ss : List RawStmt) (site : DecodeSite) : Prop :=
  site.scope = sc ∧ ∃ t ∈ ss, site.entry = .stmt t

omit [FreshNames] in
/-- A statement list has a certificate through its actually reached callbacks only. -/
private theorem stmts_sites (k : DecodeKnot C) (sc : ElabScope) (ss : List RawStmt)
    (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k (fun K => elabStmtsPWith C (fun s => K (.stmt s)) ss)
      sc st memo sites ∧ ∀ site ∈ sites, ListSite sc ss site := by
  induction ss generalizing st memo with
  | nil => exact ⟨[], .ofV1 (.constant (pure []) sc st memo), by simp⟩
  | cons s ss ih =>
    have head : ∀ site ∈ [(⟨.stmt s, sc, st, memo⟩ : DecodeSite)], ListSite sc (s :: ss) site := by
      intro site h
      rw [List.mem_singleton.mp h]
      exact ⟨rfl, s, List.mem_cons_self, rfl⟩
    cases run : k (.stmt s) sc st memo with
    | error err =>
      exact ⟨_, .bindError (G := fun K P => do
          let Q ← elabStmtsPWith C (fun s => K (.stmt s)) ss
          pure (P ++ Q)) (.ofV1 (.call (.stmt s) sc st memo)) run, head⟩
    | ok out =>
      obtain ⟨⟨P, next⟩, nextMemo⟩ := out
      obtain ⟨fs, tail, tailSites⟩ := ih next nextMemo
      have lift : ∀ site ∈ fs, ListSite sc (s :: ss) site := fun site h =>
        ⟨(tailSites site h).1, (tailSites site h).2.imp fun t ht => ⟨List.mem_cons_of_mem _ ht.1, ht.2⟩⟩
      have suffix : ∃ gs, DecodeTraceV2 C k (fun K => do
          let Q ← elabStmtsPWith C (fun s => K (.stmt s)) ss
          pure (P ++ Q)) sc next nextMemo gs ∧ ∀ site ∈ gs, ListSite sc (s :: ss) site := by
        cases rest : elabStmtsPWith C (fun s => k (.stmt s)) ss sc next nextMemo with
        | error err => exact ⟨_, .bindError tail rest, lift⟩
        | ok out =>
          obtain ⟨⟨Q, final⟩, finalMemo⟩ := out
          exact ⟨_, .bindOk tail rest (.ofV1 (.constant (pure (P ++ Q)) sc final finalMemo)),
            by simpa using lift⟩
      obtain ⟨gs, traced, sites⟩ := suffix
      refine ⟨_, .bindOk (.ofV1 (.call (.stmt s) sc st memo)) run traced, ?_⟩
      intro site h
      rcases List.mem_append.mp h with h | h
      · exact head site h
      · exact sites site h

/-- A branch's exit: the entry locals with the body's final counter. -/
private def restore (Γ : ECtx) (P : SProg C) : ElabM (SProg C) := do
  let (_, k) ← get
  set (Γ, k)
  pure P

omit [FreshNames] in
/-- A branch reaches its statements at the non-top reader, then restores locals. -/
private theorem branch_sites (k : DecodeKnot C) (sc : ElabScope) (ss : List RawStmt)
    (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k (fun K => elabBranchWith C (fun s => K (.stmt s)) ss)
      sc st memo sites ∧ ∀ site ∈ sites, ListSite {sc with top := false} ss site := by
  obtain ⟨es, traced, sites⟩ := stmts_sites C k {sc with top := false} ss st memo
  have body : ∃ gs, DecodeTraceV2 C k (fun K =>
      withReader (fun sc : ElabScope => {sc with top := false})
        (elabStmtsPWith C (fun s => K (.stmt s)) ss) >>= restore C st.1) sc st memo gs ∧
      ∀ site ∈ gs, ListSite {sc with top := false} ss site := by
    cases run : elabStmtsPWith C (fun s => k (.stmt s)) ss {sc with top := false} st memo with
    | error err => exact ⟨_, .bindError (.reader _ traced) run, sites⟩
    | ok out =>
      obtain ⟨⟨P, next⟩, nextMemo⟩ := out
      exact ⟨_, .bindOk (.reader _ traced) run
        (.ofV1 (.constant (restore C st.1 P) sc next nextMemo)), by simpa using sites⟩
  obtain ⟨gs, traced, sites⟩ := body
  exact ⟨_, .bindOk (F := fun _ => (get : ElabM (ECtx × Nat)))
    (G := fun K x => withReader (fun sc : ElabScope => {sc with top := false})
      (elabStmtsPWith C (fun s => K (.stmt s)) ss) >>= restore C x.1)
    (.ofV1 (.constant get sc st memo)) rfl traced, by simpa using sites⟩

/-- An actual block entry reaches exactly callbacks of its statements. -/
private theorem block_sites (k : DecodeKnot C) (sc : ElabScope) (ss : List RawStmt)
    (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k (fun K => knotF C K (.stmt (.block ss))) sc st memo sites ∧
      ∀ site ∈ sites, ListSite {sc with top := false} ss site := by
  have entry : (fun K : DecodeKnot C => knotF C K (.stmt (.block ss))) =
      fun K => elabBranchWith C (fun s => K (.stmt s)) ss := by
    funext K sc st memo
    exact knotF_block C K ss sc st memo
  rw [entry]
  exact branch_sites C k sc ss st memo

/-- An actual unchecked entry reaches its lowered body under the unchecked reader. -/
private theorem unchecked_sites (k : DecodeKnot C) (sc : ElabScope) (ss body : List RawStmt)
    (st : ECtx × Nat) (memo : CallMemo) (lowered : uncheckStmts ss = .ok body) :
    ∃ sites, DecodeTraceV2 C k (fun K => knotF C K (.stmt (.unchecked ss))) sc st memo sites ∧
      ∀ site ∈ sites, ListSite {sc with unchecked := true, top := false} body site := by
  have entry : (fun K : DecodeKnot C => knotF C K (.stmt (.unchecked ss))) =
      fun K => withReader (fun sc : ElabScope => {sc with unchecked := true})
        (elabBranchWith C (fun s => K (.stmt s)) body) := by
    funext K sc st memo
    rw [StmtConditional.knotF_unchecked, lowered]
    rfl
  rw [entry]
  obtain ⟨sites, traced, selected⟩ := branch_sites C k {sc with unchecked := true} body st memo
  exact ⟨sites, .reader _ traced, selected⟩

/-- `{ unchecked { break; } }` and `unchecked { { break; } }`. -/
private def blockRoot : RawStmt := .block [.unchecked [.brk]]
private def uncheckedRoot : RawStmt := .unchecked [.block [.brk]]

/-- A concrete potential: the statement weight, zero at the other entries. -/
private def height : Call → ElabScope → Nat
  | .stmt s, _ => CalleeKernel.stmtWeight s
  | _, _ => 0

omit [FreshNames] in
private theorem lowered : uncheckStmts [.block [.brk]] = .ok [.block [.brk]] := by
  simp [uncheckStmts, RawStmt.mapExprsM]
  rfl

omit [FreshNames] in
/-- At an unchanged call rank the potential alone pays for a body callback. -/
private theorem pays (sc sc' : ElabScope) (t root : RawStmt)
    (ht : sc'.top = sc.top) (hr : sc'.recs = sc.recs) (hf : sc'.funs = sc.funs)
    (h : CalleeKernel.stmtWeight t < CalleeKernel.stmtWeight root) :
    WellFoundedRelation.rel (ElabV3.weightedRank C height (.stmt t) sc')
      (ElabV3.weightedRank C height (.stmt root) sc) := by
  simp only [ElabV3.weightedRank, height, callRank_eq C ht hr hf]
  exact Prod.Lex.right _ h

/-- The predicate holds at the actual block root: its certificate reaches the
unchecked body callback at the non-top reader, and the height pays for it. -/
theorem block_selected (sc : ElabScope) (top : sc.top = false)
    (st : ECtx × Nat) (memo : CallMemo) :
    StmtSelectedDecreasesAt C height blockRoot sc st memo := by
  obtain ⟨sites, traced, selected⟩ := block_sites C _ sc [.unchecked [.brk]] st memo
  refine ⟨sites, traced, fun site h => ?_⟩
  obtain ⟨scope, t, member, entry⟩ := selected site h
  rw [entry, scope, List.mem_singleton.mp member]
  exact pays C _ _ _ _ top.symm rfl rfl (by decide)

/-- The predicate holds at the actual unchecked root: the selected site is the
lowered block, entered under the unchecked non-top reader. -/
theorem unchecked_selected (sc : ElabScope) (top : sc.top = false)
    (st : ECtx × Nat) (memo : CallMemo) :
    StmtSelectedDecreasesAt C height uncheckedRoot sc st memo := by
  obtain ⟨sites, traced, selected⟩ := unchecked_sites C _ sc _ _ st memo lowered
  refine ⟨sites, traced, fun site h => ?_⟩
  obtain ⟨scope, t, member, entry⟩ := selected site h
  rw [entry, scope, List.mem_singleton.mp member]
  exact pays C _ _ _ _ top.symm rfl rfl (by decide)

/-- Both roots therefore satisfy the arm's equation at the measured knot. -/
example (sc : ElabScope) (top : sc.top = false) (st : ECtx × Nat) (memo : CallMemo)
    (root : RawStmt) (h : root = blockRoot ∨ root = uncheckedRoot) :
    knotF C (cut (ElabV3.weightedRank C height) (ElabV3.weightedRank C height (.stmt root) sc)
        (knotWith (ElabV3.weightedRank C height) C)) (.stmt root) sc st memo =
      knotF C (knotWith (ElabV3.weightedRank C height) C) (.stmt root) sc st memo := by
  rcases h with rfl | rfl
  · exact stmtArm_at C height _ sc st memo (block_selected C sc top st memo)
  · exact stmtArm_at C height _ sc st memo (unchecked_selected C sc top st memo)

omit [FreshNames] in
private theorem rel_irrefl {α : Type} [WellFoundedRelation α] (a : α) :
    ¬ WellFoundedRelation.rel a a := fun h =>
  WellFoundedRelation.wf.induction (C := fun x => ¬ WellFoundedRelation.rel x x) a
    (fun x ih hx => ih x hx hx) h

omit [FreshNames] in
/-- A one-statement branch depends on its callback at the branch reader only. -/
private theorem branch_congr (f g : RawStmt → ElabM (SProg C)) (t : RawStmt)
    (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo)
    (h : f t {sc with top := false} (Γ, n) memo = g t {sc with top := false} (Γ, n) memo) :
    elabBranchWith C f [t] sc (Γ, n) memo = elabBranchWith C g [t] sc (Γ, n) memo := by
  unfold elabBranchWith
  apply CallDispatchConditional.bind_at rfl
  intro v st' memo' returned
  cases returned
  apply CallDispatchConditional.bind_at
  · exact CallDispatchConditional.reader_at _ (CallDispatchConditional.bind_at h (fun _ _ _ _ => rfl))
  · intro _ _ _ _; rfl

private def flat (_ : Call) (_ : ElabScope) : Nat := 0
private def inner : ElabScope := {funs := [], top := false}

/-- **The predicate is not vacuous**: the constant potential does not pay for the
inner block of `{ { } }`, and cutting it turns the actual success into a refusal. -/
theorem flat_refuted : ¬ StmtSelectedDecreases C flat := by
  intro all
  have equal := stmtArm_at C flat (.block [.block []]) inner ([], 0) {} (all _ _ _ _)
  have returned : knotWith (ElabV3.weightedRank C flat) C (.stmt (.block []))
      {inner with top := false} ([], 0) {} = .ok (([], ([], 0)), {}) :=
    (congrFun (congrFun (fix_eq (ElabV3.weightedRank C flat) (knotF C) (.stmt (.block [])) inner)
      ([], 0)) {}).trans (knotF_block C _ [] inner ([], 0) {})
  have refused : cut (ElabV3.weightedRank C flat)
      (ElabV3.weightedRank C flat (.stmt (.block [.block []])) inner)
      (knotWith (ElabV3.weightedRank C flat) C) (.stmt (.block []))
      {inner with top := false} ([], 0) {} = .error "" := by
    have stuck : ¬ WellFoundedRelation.rel
        (ElabV3.weightedRank C flat (.stmt (.block [])) {inner with top := false})
        (ElabV3.weightedRank C flat (.stmt (.block [.block []])) inner) :=
      rel_irrefl (ElabV3.weightedRank C flat (.stmt (.block [])) inner)
    simp only [cut, if_neg stuck]
    rfl
  rw [knotF_block C _ _ inner ([], 0) {}, knotF_block C _ _ inner ([], 0) {}] at equal
  have cutSide := branch_congr C (fun s => cut (ElabV3.weightedRank C flat)
      (ElabV3.weightedRank C flat (.stmt (.block [.block []])) inner)
      (knotWith (ElabV3.weightedRank C flat) C) (Call.stmt s))
    (fun _ _ _ _ => .error "") (.block []) inner [] 0 {} refused
  have fullSide := branch_congr C (fun s => knotWith (ElabV3.weightedRank C flat) C (Call.stmt s))
    (fun _ _ _ _ => .ok (([], ([], 0)), {})) (.block []) inner [] 0 {} returned
  cases cutSide.symm.trans (equal.trans fullSide)

omit [FreshNames] in
/-- Any certificate can be extended by a callback whose refusal is caught: a
certificate records a way of computing the entry, which the entry's results alone
do not determine. -/
theorem caught_site (k : DecodeKnot C) {β : Type} (F : DecodeKnot C → ElabM β)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (sites : List DecodeSite)
    (traced : DecodeTraceV2 C k F sc st memo sites) (i : Call) :
    ∃ more, DecodeTraceV2 C k F sc st memo more ∧ ⟨i, sc, st, memo⟩ ∈ more := by
  have wrap : F = fun K => tryCatch (K i >>= fun _ => (throw "" : ElabM β)) (fun _ => F K) := by
    funext K sc st memo
    change F K sc st memo = Except.tryCatch
      (do let ((_, _), _) ← K i sc st memo; (.error "" : Except String ((β × (ECtx × Nat)) × CallMemo)))
      (fun _ => F K sc st memo)
    cases K i sc st memo <;> rfl
  have probe : ∃ es err, DecodeTraceV2 C k (fun K => K i >>= fun _ => (throw "" : ElabM β))
      sc st memo es ∧ (k i >>= fun _ => (throw "" : ElabM β)) sc st memo = .error err ∧
      ⟨i, sc, st, memo⟩ ∈ es := by
    cases run : k i sc st memo with
    | error err =>
      refine ⟨_, err, .bindError (.ofV1 (.call i sc st memo)) run, ?_, by simp⟩
      change (do let ((_, _), _) ← k i sc st memo; .error "") = _
      rw [run]; rfl
    | ok out =>
      obtain ⟨⟨v, next⟩, nextMemo⟩ := out
      refine ⟨_, "", .bindOk (.ofV1 (.call i sc st memo)) run
        (.ofV1 (.constant (throw "") sc next nextMemo)), ?_, by simp⟩
      change (do let ((_, _), _) ← k i sc st memo; .error "") = _
      rw [run]; rfl
  obtain ⟨es, err, prior, failed, member⟩ := probe
  rw [wrap]
  exact ⟨_, .catchError prior failed traced, List.mem_append.mpr (.inl member)⟩

/-- Hence no rank decreases at the sites of every certificate of an entry: the
decrease is owed at one selected certificate, which `SelectedDecreasesAt` binds. -/
theorem not_every_certificate {α : Type} [WellFoundedRelation α]
    (μ : Call → ElabScope → α) (k : DecodeKnot C) (s : RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ¬ ∀ sites, DecodeTraceV2 C k (fun K => knotF C K (.stmt s)) sc st memo sites →
      ∀ site ∈ sites, WellFoundedRelation.rel (μ site.entry site.scope) (μ (.stmt s) sc) := by
  intro every
  obtain ⟨more, traced, member⟩ := caught_site C k _ sc st memo _
    (exportSites_trace C k s sc st memo) (.stmt s)
  exact rel_irrefl _ (every more traced _ member)

#print axioms block_selected
#print axioms unchecked_selected
#print axioms flat_refuted
#print axioms not_every_certificate

end Solidity.Examples.ElabTotal.StmtArmConditional
