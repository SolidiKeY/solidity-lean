import Solidity.Correctness.Elab.KnotStable.HoistEncodeConditional
import Solidity.Correctness.Elab.CallBodyCut

/-! Conditional cut agreement for the struct-constructor literal arm of
`hoistWith`. The measure, knot and cutoff stay arbitrary; neither `Stable`,
the entry equality nor blanket callback agreement is assumed. -/
namespace Solidity.ElabAgree.HoistStructConditional
open Semantics HoistEncodeConditional

variable (C : Contract) [FreshNames]

/-- The tests `hoistWith` makes on `f(args)` before its struct literal arm,
at the reader scope `sc`. `special` excludes the seven reserved `#` names
outright (production diverts most only at particular argument shapes; none
names a struct); the other fields are spelled as production spells them. -/
structure Arm (sc : ElabScope) (f : String) (args : List RawExpr) : Prop where
  special : f ∉ ["#bytesIndex", "#sliceIndex", "#sliceAt", "#sliceLength", "#sliceDecode",
    "#sliceCopy", "#array"]
  bytesLiteral : (RawExpr.call f args).bytesLit? = none
  bytesPrefix : f.startsWith "#bytesPrefix" = false
  erc : (f == "erc7201") = false
  hash : isHashName f = false
  selector : (f == "abi.encodeWithSelector" || f == "abi.encodeWithSignature" ||
    f == "abi.encodeCall") = false
  encode : (f == "abi.encode" || f == "abi.encodePacked" || f == "string.concat" ||
    f == "bytes.concat") = false
  decode : (f == "abi.decode" || f == abiDecodeName) = false
  address : (f == "address") = false
  enum : lookupBy f C.enums = none
  cast : (castTy? f).isSome = false
  nonFunction : sc.funs.all (·.1 != f) = true
  fields : (C.structFields f).isEmpty = false

/-- One member under `binaryLeftToRight`: a fresh `se` (value) or `mv`
(reference) capture, declared at the member's `rawTyW` type by the callback. -/
def fieldCapture (elabStmtsP : List RawStmt → ElabM (SProg C)) (structName : Name)
    (member : (Name × Ty) × RawExpr) (r : MProd (SProg C) (List RawExpr)) :
    ElabM (ForInStep (MProd (SProg C) (List RawExpr))) := do
  let y := toString (← freshCapture (match member.1.2 with | .prim _ => "se" | .ref _ => "mv"))
  let rawType := rawTyW (structWidths structName) member.1.2 member.1.1
  let declaration := match member.1.2 with
    | .prim _ => RawStmt.decl rawType y (some member.2)
    | .ref _ => RawStmt.declMemory rawType y (some member.2)
  let Q ← elabStmtsP [declaration]
  pure (.yield ⟨r.1 ++ Q, r.2 ++ [.name y]⟩)

/-- The arm over an arbitrary statement callback, in production's order.
`hoistWith_structLiteral` ties it to `Arms.lean`, so it cannot drift. -/
def structLiteral (elabStmtsP : List RawStmt → ElabM (SProg C)) (f : String)
    (args : List RawExpr) : ElabM (SProg C × RawExpr) := do
  let flds := C.structFields f
  unless flds.length == args.length do
    throw s!"{f} has {flds.length} members, not {args.length}"
  let (P, args) ← if C.evalOrder.binaryLeftToRight then do
      let some structName := C.structName? f | throw s!"{f}: a struct declaration"
      let r ← forIn (flds.zip args) (⟨[], []⟩ : MProd (SProg C) (List RawExpr))
        (fieldCapture C elabStmtsP structName)
      pure (r.1, r.2)
    else pure ([], args)
  let x := toString (← freshCapture "mv")
  let Q ← elabStmtsP (.declMemory (.named f) x none ::
    (flds.zip args).map fun member => .assign (.field (.name x) member.1.1) member.2)
  return (P ++ Q, .name x)

private def SameAt {β : Type} (sc : ElabScope) (x y : ElabM β) : Prop := x sc = y sc

omit [FreshNames] in
private theorem sameAt_read {β : Type} (sc : ElabScope) (F : ElabScope → ElabM β) (y : ElabM β)
    (h : SameAt sc (F sc) y) : SameAt sc (read >>= F) y := h

/-- Production reaches exactly the struct literal arm, for every callback
record. A call never folds (`foldConst`), so the input is the call itself. -/
theorem hoistWith_structLiteral (rc : ElabRec C) (sc : ElabScope) (f : String)
    (args : List RawExpr) (arm : Arm C sc f args) :
    hoistWith C rc (.call f args) sc = structLiteral C rc.elabStmtsP f args sc := by
  have hfold : (liftM (RawExpr.call f args).foldConst : ElabM RawExpr) =
      pure (.call f args) := rfl
  obtain ⟨special, hbytes, hprefix, herc, hhash, hsel, henc, hdec, haddr, henum, hcast, hfun,
    hflds⟩ := arm
  change SameAt sc (hoistWith C rc (.call f args)) _
  unfold hoistWith
  rw [hfold, pure_bind]
  dsimp +zetaDelta only
  split
  all_goals try (rename_i heq; cases heq; first | done | (exfalso; simp at special; done))
  all_goals try (exfalso; rename_i h _ _ _; exact h f args rfl)
  rename_i heq
  cases heq
  rw [hbytes]
  dsimp only
  simp -zeta only [hprefix, herc, hhash, hsel, henc, hdec, haddr, henum, hcast, hflds,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.not_false, pure_bind]
  refine sameAt_read sc _ _ ?_
  refine sameAt_read sc _ _ ?_
  simp -zeta only [hfun, ↓reduceIte]
  rfl

variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- The capture base of a member: `se` for a value, `mv` for a reference. -/
def captureBase : Ty → String
  | .prim _ => "se"
  | .ref _ => "mv"

/-- The declaration a member's capture requests, at its actual `rawTyW` type. -/
def captureDecl (structName : Name) (member : (Name × Ty) × RawExpr) (y : String) : RawStmt :=
  match member.1.2 with
  | .prim _ => .decl (rawTyW (structWidths structName) member.1.2 member.1.1) y (some member.2)
  | .ref _ => .declMemory (rawTyW (structWidths structName) member.1.2 member.1.1) y (some member.2)

/-- The final list: the struct's allocation, then one assignment per member. -/
def finalStmts (f : String) (values : List RawExpr) (x : String) : List RawStmt :=
  .declMemory (.named f) x none ::
    ((C.structFields f).zip values).map fun member =>
      .assign (.field (.name x) member.1.1) member.2

/-- Strict decreases of the final list, run after the fresh `mv` capture
taken at the state `st`; a statement counts only once its predecessors succeed. -/
def FinalBelow (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope) (f : String)
    (values : List RawExpr) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  StmtsBelow μ level k sc (finalStmts C f values (toString (Var.fresh "mv" st.2)))
    (st.1, st.2 + 1) memo

/-- Strict decreases along the executed member captures. Each declaration is
named with the counter of the state that reaches it; the next member counts
only at the complete state and memo its predecessor returned; `final` is
asked at the captured names and the loop's actual last state. -/
def FieldsBelow (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope) (structName : Name)
    (final : List RawExpr → ECtx × Nat → CallMemo → Prop) :
    List ((Name × Ty) × RawExpr) → List RawExpr → ECtx × Nat → CallMemo → Prop
  | [], values, st, memo => final values st memo
  | member :: rest, values, st, memo =>
    WellFoundedRelation.rel (μ (.stmt (captureDecl structName member
      (toString (Var.fresh (captureBase member.1.2) st.2)))) sc) level ∧
    ∀ Q st' memo', k (.stmt (captureDecl structName member
        (toString (Var.fresh (captureBase member.1.2) st.2)))) sc (st.1, st.2 + 1) memo =
        .ok ((Q, st'), memo') →
      FieldsBelow μ level k sc structName final rest
        (values ++ [.name (toString (Var.fresh (captureBase member.1.2) st.2))]) st' memo'

/-- Every strict decrease the arm needs from the state `st`: none at a
member-count refusal; the captures and then the final list under
`binaryLeftToRight`; otherwise the final list over the unchanged arguments. -/
def Below (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope) (f : String)
    (args : List RawExpr) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  ((C.structFields f).length == args.length) = true →
    (C.evalOrder.binaryLeftToRight = true → ∀ structName, C.structName? f = some structName →
      FieldsBelow C μ level k sc structName (FinalBelow C μ level k sc f)
        ((C.structFields f).zip args) [] st memo) ∧
    (C.evalOrder.binaryLeftToRight = false → FinalBelow C μ level k sc f args st memo)

omit [DecidableRel (WellFoundedRelation.rel (α := α))] in
/-- Where every statement entry decreases at `sc`, the arm's reached
entries do: `Below` asks nothing beyond the statements it names. -/
theorem Below.of_stmt_decreases (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope) (f : String)
    (args : List RawExpr) (st : ECtx × Nat) (memo : CallMemo)
    (decreases : ∀ s, WellFoundedRelation.rel (μ (.stmt s) sc) level) :
    Below C μ level k sc f args st memo := by
  have stmts (ss : List RawStmt) : ∀ st memo, StmtsBelow μ level k sc ss st memo := by
    induction ss with
    | nil => exact fun _ _ => trivial
    | cons s ss ih => exact fun _ _ => ⟨decreases s, fun _ st' memo' _ => ih st' memo'⟩
  have fields (structName : Name) (members : List ((Name × Ty) × RawExpr)) :
      ∀ values st memo, FieldsBelow C μ level k sc structName (FinalBelow C μ level k sc f)
        members values st memo := by
    induction members with
    | nil => exact fun _ _ _ => stmts _ _ _
    | cons member rest ih =>
      exact fun _ _ _ => ⟨decreases _, fun _ st' memo' _ => ih _ st' memo'⟩
  exact fun _ => ⟨fun _ structName _ => fields structName _ _ _ _, fun _ => stmts _ _ _⟩

omit [FreshNames] in
private theorem run_bind_congr {β γ : Type} (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (x y : ElabM β) (F G : β → ElabM γ) (hx : x sc st memo = y sc st memo)
    (hF : ∀ a st' memo', y sc st memo = .ok ((a, st'), memo') →
      F a sc st' memo' = G a sc st' memo') :
    (x >>= F) sc st memo = (y >>= G) sc st memo := by
  change (do let ((a, s), n) ← x sc st memo; F a sc s n) =
    (do let ((a, s), n) ← y sc st memo; G a sc s n)
  rw [hx]
  cases hr : y sc st memo with
  | error err => rfl
  | ok v =>
    rcases v with ⟨⟨a, st'⟩, memo'⟩
    exact hF a st' memo' hr

omit [FreshNames] in
private theorem run_bind_inv {β γ : Type} (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (x : ElabM β) (F : β → ElabM γ) (v : (γ × (ECtx × Nat)) × CallMemo)
    (h : (x >>= F) sc st memo = .ok v) :
    ∃ a st' memo', x sc st memo = .ok ((a, st'), memo') ∧ F a sc st' memo' = .ok v := by
  change (do let ((a, s), n) ← x sc st memo; F a sc s n) = _ at h
  cases hr : x sc st memo with
  | error err => rw [hr] at h; cases h
  | ok w =>
    rcases w with ⟨⟨a, st'⟩, memo'⟩
    rw [hr] at h
    exact ⟨a, st', memo', rfl, h⟩

omit [FreshNames] in
private theorem run_throw {β γ : Type} (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (message : String) (F : β → ElabM γ) :
    ((throw message : ElabM β) >>= F) sc st memo = .error message := rfl

omit [FreshNames] in
private theorem run_fresh {β : Type} (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (base : String) (F : Var → ElabM β) :
    (freshCapture base >>= F) sc st memo = F (.fresh base st.2) sc (st.1, st.2 + 1) memo := rfl

omit [FreshNames] in
/-- A loop runs alike under two bodies that run alike at each reached step. -/
private theorem forIn_run_congr {β σ : Type} (sc : ElabScope)
    (body₁ body₂ : β → σ → ElabM (ForInStep σ))
    (Inv : List β → σ → ECtx × Nat → CallMemo → Prop)
    (step : ∀ x rest r st memo, Inv (x :: rest) r st memo →
      body₁ x r sc st memo = body₂ x r sc st memo ∧
      ∀ out st' memo', body₂ x r sc st memo = .ok ((out, st'), memo') →
        ∃ r', out = .yield r' ∧ Inv rest r' st' memo')
    (l : List β) (r : σ) (st : ECtx × Nat) (memo : CallMemo) (h : Inv l r st memo) :
    forIn l r body₁ sc st memo = forIn l r body₂ sc st memo ∧
      ∀ r' st' memo', forIn l r body₂ sc st memo = .ok ((r', st'), memo') →
        Inv [] r' st' memo' := by
  induction l generalizing r st memo with
  | nil =>
    refine ⟨rfl, ?_⟩
    intro r' st' memo' hr
    cases hr
    exact h
  | cons x rest ih =>
    obtain ⟨heq, hnext⟩ := step x rest r st memo h
    simp only [List.forIn_cons]
    constructor
    · apply run_bind_congr _ _ _ _ _ _ _ heq
      intro out st' memo' hr
      obtain ⟨r', rfl, hinv⟩ := hnext out st' memo' hr
      exact (ih r' st' memo' hinv).1
    · intro r' st'' memo'' hr
      change (do let ((a, s), n) ← body₂ x r sc st memo
                 (match a with
                   | .done b => pure b
                   | .yield b => forIn rest b body₂ : ElabM σ) sc s n) = _ at hr
      cases hb : body₂ x r sc st memo with
      | error err => rw [hb] at hr; cases hr
      | ok v =>
        rcases v with ⟨⟨out, st'⟩, memo'⟩
        rw [hb] at hr
        obtain ⟨r₁, rfl, hinv⟩ := hnext out st' memo' hb
        exact (ih r₁ st' memo' hinv).2 r' st'' memo'' hr

/-- One member capture: the declaration callback agrees over the cut once
its entry decreases, and a successful capture hands the next member the
returned state and the captured name. -/
private theorem fieldCapture_cut_step (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope) (structName : Name)
    (final : List RawExpr → ECtx × Nat → CallMemo → Prop)
    (member : (Name × Ty) × RawExpr) (rest : List ((Name × Ty) × RawExpr))
    (r : MProd (SProg C) (List RawExpr)) (st : ECtx × Nat) (memo : CallMemo)
    (h : FieldsBelow C μ level k sc structName final (member :: rest) r.2 st memo) :
    fieldCapture C (elabStmtsPWith C (fun s => ElabV2.cut μ level k (.stmt s))) structName
        member r sc st memo =
      fieldCapture C (elabStmtsPWith C (fun s => k (.stmt s))) structName member r sc st memo ∧
    ∀ out st' memo',
      fieldCapture C (elabStmtsPWith C (fun s => k (.stmt s))) structName member r sc st memo =
        .ok ((out, st'), memo') →
      ∃ r', out = .yield r' ∧ FieldsBelow C μ level k sc structName final rest r'.2 st' memo' := by
  obtain ⟨hlt, hnext⟩ := h
  constructor
  · unfold fieldCapture
    rw [run_fresh, run_fresh]
    exact run_bind_congr _ _ _ _ _ _ _
      (stmts_cut_run μ level k sc [captureDecl structName member _] _ _
        ⟨hlt, fun _ _ _ _ => trivial⟩) (fun _ _ _ _ => rfl)
  · intro out st' memo' hr
    unfold fieldCapture at hr
    rw [run_fresh] at hr
    obtain ⟨Q, st₁, memo₁, hstmts, hpure⟩ := run_bind_inv _ _ _ _ _ _ hr
    obtain ⟨Q₁, st₂, memo₂, hk, htail⟩ := run_bind_inv _ _ _ _ _ _ hstmts
    cases htail
    cases hpure
    exact ⟨_, rfl, hnext Q₁ st' memo' hk⟩

/-- **Cut agreement of the arm**: the complete run (error, program, result
name, context, counter and memo) is the same over the cut, from strict
decreases at the reached statement callbacks only. -/
theorem structLiteral_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (f : String) (args : List RawExpr)
    (below : Below C μ level k sc f args st memo) :
    structLiteral C (elabStmtsPWith C (fun s => ElabV2.cut μ level k (.stmt s))) f args
        sc st memo =
      structLiteral C (elabStmtsPWith C (fun s => k (.stmt s))) f args sc st memo := by
  have final (P : SProg C) (values : List RawExpr) (st : ECtx × Nat) (memo : CallMemo)
      (h : FinalBelow C μ level k sc f values st memo) :
      (do
        let x := toString (← freshCapture "mv")
        let Q ← elabStmtsPWith C (fun s => ElabV2.cut μ level k (.stmt s))
          (finalStmts C f values x)
        pure (P ++ Q, RawExpr.name x) : ElabM (SProg C × RawExpr)) sc st memo =
      (do
        let x := toString (← freshCapture "mv")
        let Q ← elabStmtsPWith C (fun s => k (.stmt s)) (finalStmts C f values x)
        pure (P ++ Q, RawExpr.name x) : ElabM (SProg C × RawExpr)) sc st memo := by
    rw [run_fresh, run_fresh]
    exact run_bind_congr _ _ _ _ _ _ _ (stmts_cut_run μ level k sc _ _ _ h) (fun _ _ _ _ => rfl)
  unfold structLiteral
  by_cases hlen : ((C.structFields f).length == args.length) = true
  · obtain ⟨ordered, legacy⟩ := below hlen
    simp only [hlen, ↓reduceIte, pure_bind]
    by_cases hltr : C.evalOrder.binaryLeftToRight = true
    · simp only [hltr, ↓reduceIte]
      cases hs : C.structName? f with
      | none =>
        dsimp only
        rw [run_throw, run_throw]
      | some structName =>
        have loop := forIn_run_congr sc
          (fieldCapture C (elabStmtsPWith C (fun s => ElabV2.cut μ level k (.stmt s))) structName)
          (fieldCapture C (elabStmtsPWith C (fun s => k (.stmt s))) structName)
          (fun l r st memo => FieldsBelow C μ level k sc structName (FinalBelow C μ level k sc f)
            l r.2 st memo)
          (fieldCapture_cut_step C μ level k sc structName _)
          _ ⟨[], []⟩ st memo (ordered hltr structName hs)
        apply run_bind_congr _ _ _ _ _ _ _ loop.1
        intro r st' memo' hr
        exact final r.1 r.2 st' memo' (loop.2 r st' memo' hr)
    · simp only [hltr]
      exact final [] args st memo (legacy (Bool.not_eq_true _ ▸ hltr))
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    rw [run_throw, run_throw]

/-- A member-count mismatch refuses before any fresh name or callback, with
production's message, whatever the callback. -/
theorem structLiteral_memberCount_refusal (elabStmtsP : List RawStmt → ElabM (SProg C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (f : String) (args : List RawExpr)
    (mismatch : ((C.structFields f).length == args.length) = false) :
    structLiteral C elabStmtsP f args sc st memo =
      .error s!"{f} has {(C.structFields f).length} members, not {args.length}" := by
  unfold structLiteral
  simp only [mismatch, Bool.false_eq_true, ↓reduceIte]
  exact run_throw sc st memo _ _

/-- Under `binaryLeftToRight`, a name without a struct declaration refuses
before any fresh name or callback. Inside the arm this has no run
(`structName_of_fields`); it is the operational form's own refusal. -/
theorem structLiteral_structName_refusal (elabStmtsP : List RawStmt → ElabM (SProg C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (f : String) (args : List RawExpr)
    (count : ((C.structFields f).length == args.length) = true)
    (ordered : C.evalOrder.binaryLeftToRight = true) (undeclared : C.structName? f = none) :
    structLiteral C elabStmtsP f args sc st memo = .error s!"{f}: a struct declaration" := by
  unfold structLiteral
  simp only [count, ordered, undeclared, ↓reduceIte, pure_bind]
  exact run_throw sc st memo _ _

omit [FreshNames] in
/-- A name with members names a struct, so inside the arm (`Arm.fields`)
the `structName?` refusal has no run. -/
theorem structName_of_fields (f : String) (fields : (C.structFields f).isEmpty = false) :
    ∃ structName, C.structName? f = some structName := by
  unfold Contract.structFields at fields
  cases h : C.structName? f with
  | none => rw [h] at fields; cases fields
  | some structName => exact ⟨structName, rfl⟩

/-- The `.hoist` entry of the knot's functional at a struct literal is the
arm over the knot's own statement entry. -/
theorem knotF_structLiteral (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (f : String) (args : List RawExpr) (arm : Arm C sc f args) :
    knotF C k (.hoist (.call f args)) sc =
      structLiteral C (elabStmtsPWith C (fun s => k (.stmt s))) f args sc :=
  hoistWith_structLiteral C (callBodyRec C k) sc f args arm

/-- **Conditional helper**: at a struct literal, the knot's functional runs
alike over the cut and over the full knot from the complete state `st` and
`memo`, given only the strict decreases `Below` names. -/
theorem knotF_structLiteral_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (f : String) (args : List RawExpr) (arm : Arm C sc f args)
    (below : Below C μ level k sc f args st memo) :
    knotF C (ElabV2.cut μ level k) (.hoist (.call f args)) sc st memo =
      knotF C k (.hoist (.call f args)) sc st memo := by
  rw [knotF_structLiteral C _ sc f args arm, knotF_structLiteral C k sc f args arm]
  exact structLiteral_cut_run C μ level k sc st memo f args below

end Solidity.ElabAgree.HoistStructConditional
