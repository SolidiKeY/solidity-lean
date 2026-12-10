import Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Nominal

/-! Actual contract/interface capture runs and nominal initializer refusal controls. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.Nominal
open Solidity.Correctness.Lowering.Total.Decode
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source

private def C : Contract := { vars := [] }
private def K : Decl := ⟨.contract, "K", none, true, .contract false "K" .none .nil .nil⟩
private def I : Decl := ⟨.interface, "I", none, true, .interface "I" .nil .nil⟩
private def S : Source.Ctx := { env := ⟨[K, I]⟩, scope := none, locals := [] }
private def input : ECtx := [("f", .val .uint 256 addressRows)]
private def captured : ECtx := [("se1", .val .uint 256 (addressRows ++ addressRows))] ++ input
private def output : SProg C × RawExpr :=
  ([.of input.toNCtx (.declLocal .uint (.fresh "se" 1) (some (.simple (.local .here))))], .name "se1")

private theorem actual_run : captureExpr C (.name "f") { funs := [] } (input, 1) {} =
    .ok ((output, (captured, 2)), {}) :=
  scalar_rows_head_run .uint 256 addressRows

private theorem fresh_correspondence (T : Tables) (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry)
    (path : IdPath) (decl : Decl) (lookup : S.env.lookupPath S.scope path = [decl])
    (kind : decl.kind = .contract ∨ decl.kind = .interface) :
    let τ := STy.contract ⟨decl.scope, decl.name⟩
    Outcome C (.name "f") input 1 output captured 2 ∧
    RetainedContext captured [("se1", τ), ("f", τ)] ∧
    (∃ sd, StmtD.inferSimple S (k := .body) [("f", τ)]
      (.declVar (.varDecl (.userType path) none "se1") (.some (.ident "f"))) =
        some ⟨[("se1", τ), ("f", τ)], sd⟩) ∧
    ∃ d, Typed.infer (S.at [("se1", τ), ("f", τ)]) (.ident "se1") = some ⟨τ, d⟩ := by
  have h := capture_contract_head C S [] T R path decl lookup kind
    "f" .uint 256 addressRows [] actual_run
  rcases h with ⟨_, outcome, _, _, _, kept | fresh⟩
  · cases kept.1
  · rcases fresh with ⟨_, _, _, _, _, declaration, read⟩
    have aligned := (capture_contract_head_context C S [] path decl lookup kind
      "f" .uint 256 addressRows [] actual_run).2
    rcases aligned with good | bad
    · rcases good.2.2.2.2 with kept | fresh
      · cases kept.1
      · exact ⟨outcome, fresh.2.2 .nil, declaration, read⟩
    · rcases bad with bad | bad | bad
      · exact False.elim (bad rfl)
      · exact False.elim (bad rfl)
      · exact False.elim (bad (by decide))

/-- `K se1 = f` follows an actual capture, including all declaration/id child obligations. -/
example (T : Tables) (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    RetainedContext captured [("se1", .contract ⟨none, "K"⟩), ("f", .contract ⟨none, "K"⟩)] :=
  (fresh_correspondence T R ⟨"K", []⟩ K rfl (Or.inl rfl)).2.1

/-- `I se1 = f` retains interface identity through the same address-erased capture. -/
example (T : Tables) (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    RetainedContext captured [("se1", .contract ⟨none, "I"⟩), ("f", .contract ⟨none, "I"⟩)] :=
  (fresh_correspondence T R ⟨"I", []⟩ I rfl (Or.inr rfl)).2.1

/-- A canonical capture name passes through, with its nominal context retained. -/
example : RetainedContext [("se7", .val .uint 256 addressRows)] [("se7", .contract ⟨none, "K"⟩)] := by
  have h := (capture_contract_head_context C S [] ⟨"K", []⟩ K rfl (Or.inl rfl)
    "se7" .uint 256 addressRows [] (sc := { funs := [] }) (next := 1) (memo := {})
    (out := ([], .name "se7")) (locals1 := [("se7", .val .uint 256 addressRows)])
    (next1 := 1) (memo1 := {}) rfl).2
  rcases h with good | bad
  · rcases good.2.2.2.2 with kept | fresh
    · exact kept.2.2 .nil
    · cases fresh.2.1
  · rcases bad with bad | bad | bad
    · exact False.elim (bad rfl)
    · exact False.elim (bad rfl)
    · exact False.elim (bad (by decide))

private theorem succeeds (p : PrimTy) (bits : Nat) (rows : List (String × Nat)) :
    ∃ out locals n, captureExpr C (.name "f") { funs := [] }
      ([("f", .val p bits rows)], 1) {} = .ok ((out, (locals, n)), {}) :=
  ⟨_, _, _, scalar_rows_head_run p bits rows⟩

/-- Wrong width remains successful production, but fails the nominal row candidate. -/
example : (∃ out locals n, captureExpr C (.name "f") { funs := [] }
    ([("f", .val .uint 8 addressRows)], 1) {} = .ok ((out, (locals, n)), {})) ∧
    ¬ RetainedRows .uint addressRows (("", 8) :: addressRows) :=
  ⟨succeeds .uint 8 addressRows, by decide⟩

/-- Conflicting address metadata remains successful production. -/
example : (∃ out locals n, captureExpr C (.name "f") { funs := [] }
    ([("f", .val .uint 256 [("#address", 21)])], 1) {} = .ok ((out, (locals, n)), {})) ∧
    ¬ RetainedRows .uint addressRows [("", 256), ("#address", 21)] :=
  ⟨succeeds .uint 256 [("#address", 21)], by decide⟩

/-- A non-address primitive still produces a successful capture. -/
example : (∃ out locals n, captureExpr C (.name "f") { funs := [] }
    ([("f", .val .bool 256 addressRows)], 1) {} = .ok ((out, (locals, n)), {})) ∧
    PrimTy.bool ≠ .uint :=
  ⟨succeeds .bool 256 addressRows, by decide⟩

/-- Irrelevant and duplicate metadata need not use the canonical row spelling. -/
example : (∃ out locals n, captureExpr C (.name "f") { funs := [] }
    ([("f", .val .uint 256 [("extra", 9), ("#address", 20), ("#address", 21)])], 1) {} =
      .ok ((out, (locals, n)), {})) ∧
    RetainedRows .uint addressRows
      [("", 256), ("extra", 9), ("#address", 20), ("#address", 21)] :=
  ⟨succeeds .uint 256 _, by decide⟩

private def shadow : Contract := { C with enums := [("address", ["A"])] }
/-- Enum shadowing changes raw address elaboration while capture still succeeds. -/
example : elabTyW shadow (.named "address") = .ok (.uint, enumRows) ∧
    captureExpr shadow (.name "f") { funs := [] } (input, 1) {} =
      .ok ((([.of input.toNCtx (.declLocal .uint (.fresh "se" 1)
        (some (.simple (.local .here))))], .name "se1"), (captured, 2)), {}) := by
  constructor
  · rfl
  · simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
      pure, liftM, monadLift, MonadLift.monadLift]
    simp only [RawExpr.isLit, show Var.ofName "f" = .user "f" from rfl, Bool.false_or,
      Bool.false_eq_true, if_false, pure, bind, ReaderT.bind, StateT.bind, ReaderT.pure,
      StateT.pure, StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure,
      input, synth_scalar_cons, TExpr.toVal?]
    rfl

/-- A captured contract cannot implicitly initialize an elementary address. -/
example : StmtD.inferSimple S (k := .body) [("f", .contract ⟨none, "K"⟩)]
    (.declVar (.varDecl (.elem .address) none "se1") (.some (.ident "f"))) = none :=
  contract_head_elementary_refused S [] "f" "se1" ⟨none, "K"⟩ (.address false)

/-- The same successful producer does not authorize an elementary uint declaration. -/
example : StmtD.inferSimple S (k := .body) [("f", .contract ⟨none, "K"⟩)]
    (.declVar (.varDecl (.elem (.int false 256 (by decide))) none "se1")
      (.some (.ident "f"))) = none :=
  contract_head_elementary_refused S [] "f" "se1" ⟨none, "K"⟩ (.integer IntTy.u256)

/-- An unresolved target refuses even when the initializer is an existing contract local. -/
example : StmtD.inferSimple S (k := .body) [("f", .contract ⟨none, "K"⟩)]
    (.declVar (.varDecl (.userType ⟨"Missing", []⟩) none "se1") (.some (.ident "f"))) = none :=
  nominal_target_missing S _ _ _ _ rfl

private def ambiguous : Source.Ctx := { S with env := ⟨[K, K]⟩ }
/-- Ambiguous target lookup is not resolved by capture success. -/
example : StmtD.inferSimple ambiguous (k := .body) [("f", .contract ⟨none, "K"⟩)]
    (.declVar (.varDecl (.userType ⟨"K", []⟩) none "se1") (.some (.ident "f"))) = none :=
  nominal_target_ambiguous ambiguous _ _ _ _ K K [] rfl

private def conditionalRows : List (String × Nat) :=
  [("#address", 20), ("#address", 9), ("#string", 1), ("#hash", 1)]
private def conditionalInput : ECtx := [("f", .val .uint 256 conditionalRows)]
private def conditionalExpr : RawExpr := .ternary (.bool true) (.name "f") (.name "f")

/-- The selected address marker survives; unrelated rows and duplicates are not copied. -/
example : scalarShape C conditionalInput conditionalExpr = addressRows := rfl

-- Executable producer check, not a Source initializer-evaluation theorem.
#guard match (captureExpr C conditionalExpr).runFrom { funs := [] } (conditionalInput, 1) with
  | .ok ((_, .name "se1"), locals, 2) => locals ==
      ("se1", .val .uint 256 addressRows) :: conditionalInput
  | _ => false

/-- Canonical marker absence must not be generalized to arbitrary retained bindings. -/
example : RetainedBinding (.val .uint 256 [("#enum", 1), ("#string", 1), ("#hash", 1)])
    (.enum ⟨none, "E"⟩) :=
  .existing (.enumeration ⟨none, "E"⟩ _ rfl)

example : RetainedRows .uint addressRows
    (("", widthIn C conditionalInput conditionalExpr) ::
      scalarShape C conditionalInput conditionalExpr) := by
  intro key pos
  have eq : key = "" := by simpa [metadataPositions] using pos
  subst key
  simp only [conditionalInput, conditionalExpr]
  rw [scalar_conditional_head_width C "f" .uint 256 conditionalRows [] (.bool true),
    scalar_conditional_head_observation C "f" .uint 256 conditionalRows [] (.bool true)]
  rfl

example : Semantics.lookupBy "#string" addressRows = none ∧
    Semantics.lookupBy "#hash" addressRows = none :=
  AtomModel.scalar_marker_absence AtomModel.address

end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.Nominal
