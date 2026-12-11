import Solidity.Site.Playground

namespace Solidity.Site.Playground.WitnessedProof

open Lean Solidity.Frontend Solidity.Tools.DirectRuntime Solidity.Site.Playground
  Solidity.Site.PlaygroundDraft

-- Refer to the unchanged private runtime without copying it.
local macro "runtimePlan" : term => return mkIdent (mkPrivateNameCore
  `Solidity.Tools.DirectRuntime `Solidity.Tools.DirectRuntime.RequestPlan)
local macro "runtimeReport" : term => return mkIdent (mkPrivateNameCore
  `Solidity.Tools.DirectRuntime `Solidity.Tools.DirectRuntime.RequestPlan.report)
local macro "runtimeFinishRow" : term => return mkIdent (mkPrivateNameCore
  `Solidity.Tools.DirectRuntime `Solidity.Tools.DirectRuntime.finishRow)
local macro "runtimeCompiledResult" : term => return mkIdent (mkPrivateNameCore
  `Solidity.Tools.DirectRuntime `Solidity.Tools.DirectRuntime.compiledResult)
local macro "unfold_private" x:ident " at " h:ident : tactic => `(tactic| unfold $(mkIdent (mkPrivateNameCore
  `Solidity.Tools.DirectRuntime (`Solidity.Tools.DirectRuntime ++ x.getId))) at $h:ident)
local macro "unfold_private" x:ident : tactic => `(tactic| unfold $(mkIdent (mkPrivateNameCore
  `Solidity.Tools.DirectRuntime (`Solidity.Tools.DirectRuntime ++ x.getId))))

/-- One row satisfies `Witnessed`. -/
def WRow (row : Json) : Prop := ∀ c, statusOf row = .refuted c → c.isSome

theorem statusOf_refuted {row : Json} {c : Option Json} (h : statusOf row = .refuted c) :
    row.getObjValAs? String "status" = .ok "refuted" ∧
      c = (row.getObjVal? "counterexample").toOption := by
  unfold statusOf at h
  split at h <;> cases h; exact ⟨‹_›, rfl⟩

/-- The results the runtime hands to `finishRow`: a non-refuting status, or a
refutation that carries its counterexample. -/
def Shape (r : Json) : Prop :=
  (∃ s reason, s ≠ "refuted" ∧ r = Json.mkObj [("status", toJson s), ("reason", reason)]) ∨
  ∃ reason w, r = Json.mkObj [("status", toJson "refuted"), ("reason", reason), ("counterexample", w)]

theorem shape_other (s : String) (reason : Json) (h : s ≠ "refuted") :
    Shape (Json.mkObj [("status", toJson s), ("reason", reason)]) := .inl ⟨s, reason, h, rfl⟩

theorem directResult_shape (C : Contract) (φ : Fml C []) : Shape (directResult C φ) := by
  unfold directResult
  split
  · exact shape_other _ _ (by decide)
  · split
    · exact shape_other _ _ (by decide)
    · split
      · exact shape_other _ _ (by decide)
      · split
        · exact .inr ⟨_, _, rfl⟩
        · exact shape_other _ _ (by decide)

theorem compiledResult_shape (C : Contract) (φ : Fml C []) : Shape (runtimeCompiledResult C φ) := by
  unfold_private compiledResult
  split
  · exact shape_other _ _ (by decide)
  · exact directResult_shape C φ

/-- Every row `finishRow` builds from a shaped result satisfies `Witnessed`. -/
theorem finishRow_wrow (n : Json) (name : String) (specified : Bool) {r row : Json}
    (hs : Shape r) (h : runtimeFinishRow n name specified r = .ok row) : WRow row := by
  intro c hc
  obtain ⟨hst, rfl⟩ := statusOf_refuted hc
  unfold_private finishRow at h
  cases hid : ExecutableAst.Shared.field n "id" with
  | error e => simp [hid, bind, Except.bind] at h
  | ok id =>
    rcases hs with ⟨s, reason, hne, rfl⟩ | ⟨reason, w, rfl⟩
    · have hc : (Json.mkObj [("status", toJson s), ("reason", reason)]).getObjVal? "counterexample"
          = .error "property not found: counterexample" := rfl
      simp only [hc, hid, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact absurd (Except.ok.inj (Eq.trans rfl hst)) hne
    · have hc : (Json.mkObj [("status", toJson "refuted"), ("reason", reason),
          ("counterexample", w)]).getObjVal? "counterexample" = .ok w := rfl
      cases hw : w.getObjValAs? (Array Json) "arguments" with
      | error e =>
        simp only [hc, hw, hid, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h; rfl
      | ok args =>
        simp only [hc, hw, hid, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h; rfl

theorem push_wrow {n : Json} {name : String} {specified : Bool} {r row : Json}
    (hs : Shape r) (h : runtimeFinishRow n name specified r = .ok row) : WRow row :=
  finishRow_wrow n name specified hs h

local macro "runtimeRequestPlan" : term => return mkIdent (mkPrivateNameCore
  `Solidity.Tools.DirectRuntime `Solidity.Tools.DirectRuntime.requestPlan)

local macro "runtimeDone" : term => return mkIdent (mkPrivateNameCore
  `Solidity.Tools.DirectRuntime `Solidity.Tools.DirectRuntime.RequestPlan.done)
local macro "runtimeListing" : term => return mkIdent (mkPrivateNameCore
  `Solidity.Tools.DirectRuntime `Solidity.Tools.DirectRuntime.RequestPlan.listing)
local macro "runtimeVerify" : term => return mkIdent (mkPrivateNameCore
  `Solidity.Tools.DirectRuntime `Solidity.Tools.DirectRuntime.RequestPlan.verify)

/-- A plan whose successful report is `Witnessed`. -/
def OkW (p : runtimePlan) : Prop := ∀ rows, runtimeReport p = .ok rows → Witnessed rows

/-- Every accumulated row satisfies `Witnessed`. -/
def AllW (rows : Array Json) : Prop := ∀ row ∈ rows.toList, WRow row

theorem okW_error (e : String) : OkW (runtimeDone (.error e)) := nofun

theorem okW_finish {rows : Array Json} (h : AllW rows) :
    OkW (runtimeDone (if rows.isEmpty then .error "no selected functions" else .ok (Json.arr rows))) := by
  intro out hout
  split at hout
  · cases hout
  · cases hout
    exact fun row hr c hc => h row hr c hc

theorem okW_listing {g : RequestGoalCapture} {next : Unit → runtimePlan} (h : OkW (next ())) :
    OkW (runtimeListing g next) := h

theorem okW_verify {g : RequestGoalCapture} {next : Json → runtimePlan}
    (h : ∀ r, Shape r → OkW (next r)) : OkW (runtimeVerify g next) :=
  h _ (compiledResult_shape g.contract g.formula)

theorem allW_push {rows : Array Json} {row : Json} (h : AllW rows) (hr : WRow row) :
    AllW (rows.push row) := by
  intro x hx
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact h x hx
  · exact hr

theorem okW_push {n : Json} {name : String} {specified : Bool} {r : Json} {rows : Array Json}
    {next : Array Json → runtimePlan} (hs : Shape r) (hrows : AllW rows)
    (hnext : ∀ rows', AllW rows' → OkW (next rows')) :
    OkW (match runtimeFinishRow n name specified r with
      | .error reason => runtimeDone (.error reason)
      | .ok result => next (rows.push result)) := by
  split
  · exact okW_error _
  · exact hnext _ (allW_push hrows (finishRow_wrow n name specified hs ‹_›))

theorem foldr_okW {step : Json → (Array Json → runtimePlan) → Array Json → runtimePlan}
    {finish : Array Json → runtimePlan} (hfin : ∀ rows, AllW rows → OkW (finish rows))
    (hstep : ∀ n next rows, AllW rows → (∀ rows', AllW rows' → OkW (next rows')) →
      OkW (step n next rows))
    (l : Array Json) : ∀ rows, AllW rows → OkW ((Array.foldr (β := Array Json → runtimePlan) step finish l) rows) := by
  rw [← Array.foldr_toList]
  induction l.toList with
  | nil => exact hfin
  | cons n l ih => exact fun rows hrows => hstep n _ rows hrows ih

theorem plan_okW (request : Json) (p : runtimePlan) (hp : runtimeRequestPlan request = .ok p) :
    OkW p := by
  unfold_private requestPlan at hp
  simp only [bind, Except.bind] at hp
  repeat' (first | (cases hp; done) | (obtain rfl := Except.ok.inj hp; clear hp) | split at hp)
  all_goals refine foldr_okW (fun rows h => okW_finish h) ?_ _ _ (fun _ h => by cases h)
  all_goals intro n next rows hrows hnext
  all_goals repeat' (first
    | exact okW_error _
    | exact hnext _ hrows
    | exact okW_push (shape_other _ _ (by decide)) hrows hnext
    | exact okW_push ‹Shape _› hrows hnext
    | apply okW_listing
    | (apply okW_verify; intro r hr)
    | split)

/-- Every row the runtime marks refuted carries its counterexample: the second
conjunct of `Solidity.Goals.playground`. -/
theorem check_witnessed : ∀ request rows,
    Solidity.Tools.DirectRuntime.check request = .ok rows → Solidity.Site.Playground.Witnessed rows := by
  intro request rows h
  unfold Solidity.Tools.DirectRuntime.check at h
  cases hp : runtimeRequestPlan request with
  | error e => rw [hp] at h; cases h
  | ok p => rw [hp] at h; exact plan_okW request p hp rows h

end Solidity.Site.Playground.WitnessedProof

