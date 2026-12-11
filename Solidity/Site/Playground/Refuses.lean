import Solidity.Site.Playground
import Std.Data.TreeMap.Raw.Lemmas
import Std.Data.TreeMap.Raw.WF

/-! # `DirectRuntime` refuses every request outside the admitted fragment

`refuses_all : ∀ request, Refuses request` (`Site/Playground.lean`), the third
conjunct of the open goal `Solidity.Goals.playground`.

The proof reads `DirectRuntime.check` as it is written, changing nothing:

* a contract the shared decoder rejects fails the request before any row;
* the identity loop makes the `id`s of the function definitions pairwise
  different, so a row's `sourceId` names one node of the contract;
* each node either is dropped (never a public or external function of an
  unselective request) or pushes exactly one row built by `finishRow`, whose
  `sourceId` is the node's `id` and whose status is the status of the result it
  was built from. Every result is a well-formed JSON object (`WFObj`), so the
  lookups after `setObjVal!` are the inserted values;
* a row whose result is not `skipped` or `unsupported` exists only after the
  decoder read the function and the builder returned its obligation for the name
  the decoder returns, which is the node's `name`: that is `Admitted`.

The decoder, the obligation builder and the verifier stay opaque here. -/

namespace Solidity.Site.Playground.RefusesProof

open Lean Solidity.Frontend Solidity.Frontend.ExecutableAst.Shared
open Solidity.Tools.DirectRuntime Solidity.Site.PlaygroundDraft

/-- Open private declarations of a module by name (no copy): the
module, then its namespace. -/
local elab "open_private " mod:ident ns:ident " in " ids:ident* : command =>
  Lean.Elab.Command.modifyScope fun s => { s with openDecls := ids.toList.map (fun id =>
    Lean.OpenDecl.explicit id.getId
      (Lean.mkPrivateNameCore mod.getId (ns.getId ++ id.getId))) ++ s.openDecls }

/-! ## JSON objects -/

/-- A JSON object whose key map is well formed. -/
def WFObj (j : Json) : Prop := ∃ kvs, j = .obj kvs ∧ kvs.WF

theorem wfObj_mkObj (l : List (String × Json)) : WFObj (Json.mkObj l) :=
  ⟨_, rfl, Std.TreeMap.Raw.WF.ofList⟩

theorem wfObj_set {j : Json} (h : WFObj j) (k : String) (v : Json) :
    WFObj (j.setObjVal! k v) := by
  obtain ⟨kvs, rfl, hw⟩ := h
  exact ⟨_, rfl, hw.insert⟩

theorem get_set {j : Json} (h : WFObj j) (k : String) (v : Json) (k' : String) :
    (j.setObjVal! k v).getObjVal? k' = if k = k' then .ok v else j.getObjVal? k' := by
  obtain ⟨kvs, rfl, hw⟩ := h
  have := Std.TreeMap.Raw.getElem?_insert hw (a := k') (k := k) (v := v)
  simp only [Json.setObjVal!, Json.getObjVal?]
  show (match (kvs.insert k v)[k']? with
    | some v => pure v
    | none => throw s!"property not found: {k'}") = _
  rw [this]
  by_cases hk : k = k'
  · subst hk
    simp only [Std.compare_eq_iff_eq, if_true]
    rfl
  · simp only [Std.compare_eq_iff_eq, hk, if_false]
    rfl

theorem getAs_of_get {α : Type} [FromJson α] {j : Json} {k : String} {v : Json}
    (h : j.getObjVal? k = .ok v) : j.getObjValAs? α k = fromJson? v := by
  simp [Json.getObjValAs?, Json.getObjValD, h, Except.toOption]

/-- `getObjValAs?` reads only the looked-up value. -/
theorem getAs_congr {α : Type} [FromJson α] {j j' : Json} {k k' : String}
    (h : j.getObjVal? k = j'.getObjVal? k') : j.getObjValAs? α k = j'.getObjValAs? α k' := by
  simp [Json.getObjValAs?, Json.getObjValD, h]

theorem toOption_some {α : Type} {x : Except String α} {v : α} (h : x.toOption = some v) :
    x = .ok v := by
  cases x <;> simp_all [Except.toOption]

/-- A missing key is no string and no integer. -/
theorem getAs_none {j : Json} {k : String} (h : (j.getObjVal? k).isOk = false) :
    (j.getObjValAs? String k).toOption = none ∧ (j.getObjValAs? Int k).toOption = none := by
  cases hg : j.getObjVal? k with
  | ok v => simp [hg, Except.isOk, Except.toBool] at h
  | error e => simp [Json.getObjValAs?, Json.getObjValD, hg, Except.toOption]; exact ⟨rfl, rfl⟩

theorem arr_ok {j : Json} {k : String} {A : Array Json} (h : arr j k = .ok A) :
    (j.getObjVal? k).toOption.getD .null = .arr A := by
  unfold arr Json.getObjValAs? Json.getObjValD at h
  generalize (j.getObjVal? k).toOption.getD .null = x at h ⊢
  cases x <;> simp [fromJson?, Array.fromJson?] at h ⊢
  rw [show (Except.ok : Json → Except String Json) = (fun x => pure (id x)) from rfl,
    Array.mapM_pure] at h
  simpa using Except.ok.inj h

/-! ## The identity loop -/

/-- Two function definitions never share an identity. -/
def Apart (a b : Json) : Prop :=
  J.kind a = "FunctionDefinition" → J.kind b = "FunctionDefinition" → J.id? a ≠ J.id? b

theorem loop_apart (f : Json → List Int → Except String (ForInStep (List Int)))
    (hf : ∀ m ids r, f m ids = .ok r → ∃ ids', r = .yield ids' ∧ (∀ i ∈ ids, i ∈ ids') ∧
      (J.kind m = "FunctionDefinition" → ∃ id, J.id? m = some id ∧ id ∉ ids ∧ id ∈ ids')) :
    ∀ (L : List Json) (ids r : List Int), forIn L ids f = .ok r →
      L.Pairwise Apart ∧ (∀ i ∈ ids, i ∈ r) ∧
      ∀ m ∈ L, J.kind m = "FunctionDefinition" → ∃ id, J.id? m = some id ∧ id ∉ ids ∧ id ∈ r := by
  intro L
  induction L with
  | nil =>
    intro ids r h
    cases h
    exact ⟨.nil, fun _ h => h, by simp⟩
  | cons m L ih =>
    intro ids r h
    rw [List.forIn_cons] at h
    cases hm : f m ids with
    | error e => rw [hm] at h; cases h
    | ok s =>
      obtain ⟨ids', rfl, hsub, hid⟩ := hf m ids s hm
      rw [hm] at h
      obtain ⟨hp, hsub', hall⟩ := ih ids' r h
      refine ⟨List.pairwise_cons.mpr ⟨?_, hp⟩, fun i hi => hsub' i (hsub i hi), ?_⟩
      · intro b hb hkm hkb heq
        obtain ⟨id, hidm, _, hin⟩ := hid hkm
        obtain ⟨id', hidb, hnin, _⟩ := hall b hb hkb
        rw [hidm, hidb] at heq
        cases heq
        exact hnin hin
      · intro b hb hkb
        rcases List.mem_cons.mp hb with rfl | hb
        · obtain ⟨id, h1, h2, h3⟩ := hid hkb
          exact ⟨id, h1, h2, hsub' id h3⟩
        · obtain ⟨id, h1, h2, h3⟩ := hall b hb hkb
          exact ⟨id, h1, fun h => h2 (hsub id h), h3⟩

theorem apart_eq {L : List Json} (hp : L.Pairwise Apart) {a b : Json} (ha : a ∈ L) (hb : b ∈ L)
    (hka : J.kind a = "FunctionDefinition") (hkb : J.kind b = "FunctionDefinition")
    (hid : J.id? a = J.id? b) : a = b := by
  induction hp with
  | nil => cases ha
  | @cons c l hhead _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd hid (hhead _ hb' hka hkb)
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd hid.symm (hhead _ ha' hkb hka)
      · exact ih ha' hb'

/-! ## The runtime's private parts -/

open_private Solidity.Tools.DirectRuntime Solidity.Tools.DirectRuntime in RequestPlan RequestPlan.done RequestPlan.listing
  RequestPlan.verify RequestPlan.report finishRow compiledResult requestPlan buildObligation
  hasAnnotatedLoop unrollLoops
open_private Solidity.Frontend.ExecutableAst.Shared.Translate
  Solidity.Frontend.ExecutableAst.Shared in decodeFunction

theorem compiledResult_wf (C : Contract) (φ : Fml C []) : WFObj (compiledResult C φ) := by
  unfold compiledResult directResult
  repeat' split
  all_goals exact wfObj_mkObj _

theorem finishRow_spec {n : Json} {name : String} {sp : Bool} {res row : Json}
    (hw : WFObj res) (h : finishRow n name sp res = .ok row) :
    row.getObjVal? "sourceId" = n.getObjVal? "id" ∧
    row.getObjVal? "status" = res.getObjVal? "status" := by
  unfold finishRow at h
  extract_lets res' at h
  have hr : WFObj res' ∧ res'.getObjVal? "status" = res.getObjVal? "status" := by
    unfold res'
    split
    · exact ⟨hw, rfl⟩
    · split
      · exact ⟨hw, rfl⟩
      · exact ⟨wfObj_set hw _ _, by rw [get_set hw]; simp⟩
  clear_value res'
  cases hid : field n "id" with
  | error e => simp [hid, bind, Except.bind] at h
  | ok v =>
    simp only [hid, bind, Except.bind, pure, Except.pure] at h
    cases h
    have w1 := wfObj_set hr.1 "function" (toJson name)
    have w2 := wfObj_set w1 "sourceId" v
    have w3 := wfObj_set w2 "verification" (toJson "direct")
    have w4 := wfObj_set w3 "reading" (toJson "solc")
    simp [get_set w4, get_set w3, get_set w2, get_set w1, get_set hr.1, ← hr.2]
    exact hid.symm

theorem function_name {n : Json} {avoid name : String} {d : FunDecl}
    (h : function executableReader n avoid = .ok (name, d)) : str n "name" = .ok name := by
  unfold function at h
  cases hd : decodeFunction executableReader n avoid with
  | error e => rw [hd] at h; cases h
  | ok r =>
    rw [hd] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals first | cases h | skip
    unfold decodeFunction at hd
    simp only [bind, Except.bind, pure, Except.pure] at hd
    repeat' split at hd
    all_goals first | (cases hd; assumption) | cases hd

theorem report_done (r : Except String Json) : RequestPlan.report (RequestPlan.done r) = r := rfl

theorem report_listing (g : RequestGoalCapture) (next : Unit → RequestPlan) :
    RequestPlan.report (RequestPlan.listing g next) = RequestPlan.report (next ()) := rfl

theorem report_verify (g : RequestGoalCapture) (next : Json → RequestPlan) :
    RequestPlan.report (RequestPlan.verify g next) =
      RequestPlan.report (next (compiledResult g.contract g.formula)) := rfl

/-- A pushed row carries the node's identity and its result's status. -/
theorem push_spec {n : Json} {name : String} {sp : Bool} {res : Json}
    {next : Array Json → RequestPlan} {rows : Array Json} {out : Json} (hw : WFObj res)
    (h : RequestPlan.report (match finishRow n name sp res with
      | .error reason => RequestPlan.done (.error reason)
      | .ok result => next (rows.push result)) = .ok out) :
    ∃ row, row.getObjVal? "sourceId" = n.getObjVal? "id" ∧
      row.getObjVal? "status" = res.getObjVal? "status" ∧
      RequestPlan.report (next (rows.push row)) = .ok out := by
  cases hf : finishRow n name sp res with
  | error e => rw [hf] at h; cases h
  | ok row => rw [hf] at h; exact ⟨row, (finishRow_spec hw hf).1, (finishRow_spec hw hf).2, h⟩

theorem status_mkObj (s : String) (r : Json) :
    (Json.mkObj [("status", toJson s), ("reason", r)]).getObjValAs? String "status" = .ok s := by
  have : (Json.mkObj [("status", toJson s), ("reason", r)]).getObjVal? "status" = .ok (toJson s) := by
    have := Std.TreeMap.Raw.getElem?_ofList_of_mem (cmp := compare) (k := "status") (k' := "status")
      (l := [("status", toJson s), ("reason", r)]) (v := toJson s) (by simp) (by simp) (by simp)
    show (match (Std.TreeMap.Raw.ofList [("status", toJson s), ("reason", r)] compare)["status"]? with
      | some v => pure v
      | none => throw s!"property not found: {"status"}") = _
    rw [this]
    rfl
  rw [getAs_of_get this]
  rfl

/-- The filter of `entries`. -/
def isEntry (n : Json) : Bool :=
  (n.getObjValAs? String "nodeType").toOption == some "FunctionDefinition" &&
    ((n.getObjValAs? String "visibility").toOption == some "public" ||
      (n.getObjValAs? String "visibility").toOption == some "external")

theorem kind_of_entry {n : Json} (h : isEntry n = true) : J.kind n = "FunctionDefinition" := by
  simp only [isEntry, Bool.and_eq_true, beq_iff_eq] at h
  simp [J.kind, J.str?, h.1]

/-- No selector in the request. -/
def Unselective (request : Json) : Prop :=
  (request.getObjVal? "function").isOk = false ∧ (request.getObjVal? "sourceId").isOk = false

/-- `row` is the row of the function definition `n`: it carries the node's
identity, and it rejects unless the node is admitted. -/
def Produces (source n row : Json) : Prop :=
  J.kind n = "FunctionDefinition" ∧ row.getObjVal? "sourceId" = n.getObjVal? "id" ∧
    (¬ Admitted source n → Rejects row)

/-- What the fold needs of the runtime's step at one node: a successful report
either dropped the node (then it is no entry of an unselective request) or
pushed exactly one row of that node. -/
def StepSpec (U : Prop) (source : Json)
    (step : Json → (Array Json → RequestPlan) → Array Json → RequestPlan) : Prop :=
  ∀ n next rows out, RequestPlan.report (step n next rows) = .ok out →
    ((isEntry n = true → U → False) ∧ RequestPlan.report (next rows) = .ok out) ∨
    ∃ row, Produces source n row ∧ RequestPlan.report (next (rows.push row)) = .ok out

theorem push_produces {source n : Json} {name : String} {sp : Bool} {res : Json}
    {next : Array Json → RequestPlan} {rows : Array Json} {out : Json}
    (hk : J.kind n = "FunctionDefinition") (hw : WFObj res)
    (hrej : ¬ Admitted source n → Rejects res)
    (h : RequestPlan.report (match finishRow n name sp res with
      | .error reason => RequestPlan.done (.error reason)
      | .ok result => next (rows.push result)) = .ok out) :
    ∃ row, Produces source n row ∧ RequestPlan.report (next (rows.push row)) = .ok out := by
  obtain ⟨row, hid, hst, hn⟩ := push_spec hw h
  refine ⟨row, ⟨hk, hid, fun hna => ?_⟩, hn⟩
  unfold Rejects
  rw [getAs_congr hst]
  exact hrej hna

theorem plan_ok {request : Json} {plan : RequestPlan} (h : requestPlan request = .ok plan) :
    ∃ (source : Json) (base : Contract) (nodes : Array Json)
      (step : Json → (Array Json → RequestPlan) → Array Json → RequestPlan)
      (finish : Array Json → RequestPlan), request.getObjVal? "contract" = .ok source ∧
      contract executableReader source = .ok base ∧ arr source "nodes" = .ok nodes ∧
      nodes.toList.Pairwise Apart ∧ plan = nodes.toList.foldr step finish #[] ∧
      (∀ rows out, RequestPlan.report (finish rows) = .ok out → out = Json.arr rows) ∧
      StepSpec (Unselective request) source step := by
  unfold requestPlan at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i x1 source hsource x2 base hbase hsel hselId hlisting x3 nodes hnodes x4 ids hloop
  cases h
  refine ⟨source, base, nodes, _, _, hsource, hbase, hnodes, ?_,
    congrFun (Array.foldr_toList ..).symm #[], ?_, ?_⟩
  · rw [← Array.forIn_toList] at hloop
    refine (loop_apart _ ?_ _ _ _ hloop).1
    intro m ids r hr
    split at hr
    · split at hr
      · split at hr
        · split at hr
          · cases hr
          · cases hr
            rename_i id hid hpos hnc
            exact ⟨_, rfl, fun i hi => List.mem_cons_of_mem _ hi,
              fun _ => ⟨id, hid, by simpa using hnc, List.mem_cons_self⟩⟩
        · cases hr
      · cases hr
    · cases hr
      rename_i hk
      exact ⟨_, rfl, fun _ h => h, fun hk' => absurd hk' (by simpa using hk)⟩
  · intro rows out h
    rw [report_done] at h
    split at h
    · cases h
    · cases h; rfl
  · intro n next rows out hrep
    clear hloop
    simp only [Id.run] at hrep
    split at hrep
    · cases hrep
    · rename_i hselect
      refine .inl ⟨fun he hU => ?_, hrep⟩
      have hf := (getAs_none hU.1).1
      have hi := (getAs_none hU.2).2
      simp only [isEntry, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at he
      obtain ⟨hk, hv⟩ := he
      have hnode : node n = .ok "FunctionDefinition" := toOption_some hk
      have hvis : ∃ vis, str n "visibility" = .ok vis ∧ (vis = "public" ∨ vis = "external") := by
        rcases hv with hv | hv
        · exact ⟨_, toOption_some hv, .inl rfl⟩
        · exact ⟨_, toOption_some hv, .inr rfl⟩
      obtain ⟨vis, hvis, hvv⟩ := hvis
      simp only [hnode, hf, hi, hvis] at hselect
      rcases hvv with rfl | rfl <;> simp at hselect <;> repeat' split at hselect
      all_goals first | cases hselect | trace_state
    · rename_i name clauses hselect
      have hfacts : node n = .ok "FunctionDefinition" ∧ str n "name" = .ok name ∧
          keyClauses (docText n) = .ok clauses := by
        split at hselect; · cases hselect
        split at hselect
        · split at hselect; · cases hselect
          split at hselect; · cases hselect
          split at hselect; · cases hselect
          split at hselect; · cases hselect
          split at hselect
          · split at hselect; · cases hselect
            cases hselect
            exact ⟨by simp_all, by assumption, by assumption⟩
          · cases hselect
        · cases hselect
      obtain ⟨hnode, hname, hclauses⟩ := hfacts
      have hkind : J.kind n = "FunctionDefinition" := by
        simp [J.kind, J.str?, show n.getObjValAs? String "nodeType" = .ok "FunctionDefinition" from hnode,
          Except.toOption]
      right
      split at hrep
      · exact push_produces hkind (wfObj_mkObj _) (fun _ => .inr (status_mkObj _ _)) hrep
      · split at hrep
        · exact push_produces hkind (wfObj_mkObj _) (fun _ => .inl (status_mkObj _ _)) hrep
        · rename_i d goal hinit
          have hadm : Admitted source n := by
            split at hinit; · cases hinit
            split at hinit; · cases hinit
            rename_i _ fd hfun _ φ hobl
            cases hinit
            obtain ⟨fname, d⟩ := fd
            have := function_name hfun
            rw [hname] at this
            cases this
            exact ⟨base, hbase, name, d, hfun, clauses, hclauses, φ, hobl⟩
          have hrej : ∀ res, ¬ Admitted source n → Rejects res := fun _ h => absurd hadm h
          split at hrep
          · simp only [report_listing] at hrep
            exact push_produces hkind (wfObj_mkObj _) (hrej _) hrep
          · simp only [report_verify] at hrep
            split at hrep
            · split at hrep
              · exact push_produces hkind (wfObj_mkObj _) (hrej _) hrep
              · simp only [report_verify] at hrep
                exact push_produces hkind (compiledResult_wf _ _) (hrej _) hrep
            · exact push_produces hkind (compiledResult_wf _ _) (hrej _) hrep

/-- The rows of a successful report: one per node that was not dropped, in order. -/
theorem fold_spec {U : Prop} {source : Json}
    {step : Json → (Array Json → RequestPlan) → Array Json → RequestPlan}
    {finish : Array Json → RequestPlan}
    (hf : ∀ rows out, RequestPlan.report (finish rows) = .ok out → out = Json.arr rows)
    (hs : StepSpec U source step) :
    ∀ (L : List Json) (rows0 : Array Json) (out : Json),
      RequestPlan.report (L.foldr step finish rows0) = .ok out →
      ∃ extra : List Json, out = Json.arr (rows0 ++ extra.toArray) ∧
        (∀ row ∈ extra, ∃ n ∈ L, Produces source n row) ∧
        (U → ∀ n ∈ L, isEntry n = true → ∃ row ∈ extra, Produces source n row) := by
  intro L
  induction L with
  | nil =>
    intro rows0 out h
    exact ⟨[], by simpa using hf _ _ h, by simp, by simp⟩
  | cons n L ih =>
    intro rows0 out h
    rcases hs n _ rows0 out h with ⟨hdrop, h'⟩ | ⟨row, hp, h'⟩
    · obtain ⟨extra, he, h1, h2⟩ := ih rows0 out h'
      refine ⟨extra, he, fun r hr => ?_, fun hU m hm hme => ?_⟩
      · obtain ⟨m, hm, hpm⟩ := h1 r hr
        exact ⟨m, List.mem_cons_of_mem _ hm, hpm⟩
      · rcases List.mem_cons.mp hm with rfl | hm'
        · exact (hdrop hme hU).elim
        · exact h2 hU m hm' hme
    · obtain ⟨extra, he, h1, h2⟩ := ih (rows0.push row) out h'
      refine ⟨row :: extra, by simpa using he, fun r hr => ?_, fun hU m hm hme => ?_⟩
      · rcases List.mem_cons.mp hr with rfl | hr'
        · exact ⟨n, List.mem_cons_self, hp⟩
        · obtain ⟨m, hm, hpm⟩ := h1 r hr'
          exact ⟨m, List.mem_cons_of_mem _ hm, hpm⟩
      · rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨row, List.mem_cons_self, hp⟩
        · obtain ⟨r, hr, hpr⟩ := h2 hU m hm' hme
          exact ⟨r, List.mem_cons_of_mem _ hr, hpr⟩

/-- **`DirectRuntime` refuses every request outside the admitted fragment.** -/
theorem refuses_all : ∀ request, Refuses request := by
  intro request source hsrc
  constructor
  · intro e he
    cases hp : requestPlan request with
    | error r => exact ⟨r, by simp [Solidity.Tools.DirectRuntime.check, hp, Except.bind]⟩
    | ok plan =>
      obtain ⟨source', base, _, _, _, hs', hb, _⟩ := plan_ok hp
      rw [hsrc] at hs'
      cases hs'
      rw [he] at hb
      cases hb
  · intro rows hc member hm hna
    cases hp : requestPlan request with
    | error r => simp [Solidity.Tools.DirectRuntime.check, hp, Except.bind] at hc
    | ok plan =>
      obtain ⟨source', base, nodes, step, finish, hs', hb, hnodes, hapart, rfl, hfin, hstep⟩ :=
        plan_ok hp
      rw [hsrc] at hs'
      cases hs'
      have hrep : RequestPlan.report (nodes.toList.foldr step finish #[]) = .ok rows := by
        simpa [Solidity.Tools.DirectRuntime.check, hp, Except.bind] using hc
      obtain ⟨extra, rfl, h1, h2⟩ := fold_spec hfin hstep _ _ _ hrep
      have hrows : rowsOf (Json.arr (#[] ++ extra.toArray)) = extra := by simp [rowsOf]
      rw [hrows]
      have hmem : member ∈ nodes.toList ∧ isEntry member = true := by
        have hn := arr_ok hnodes
        unfold entries at hm
        rw [hn] at hm
        exact List.mem_filter.mp hm
      have hkm := kind_of_entry hmem.2
      constructor
      · intro hf hi
        obtain ⟨row, hr, hp⟩ := h2 ⟨hf, hi⟩ member hmem.1 hmem.2
        exact ⟨row, hr, hp.2.1⟩
      · intro row hr hid
        obtain ⟨n, hn, hk, hsid, hrej⟩ := h1 row hr
        have hnm : n = member := apart_eq hapart hn hmem.1 hk hkm (by
          simp only [J.id?]
          rw [getAs_congr (hsid.symm.trans hid)])
        subst hnm
        exact hrej hna

end Solidity.Site.Playground.RefusesProof
