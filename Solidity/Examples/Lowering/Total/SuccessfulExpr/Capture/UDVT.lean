import Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture

/-! Actual scalar UDVT capture and nominal refusal controls. -/

namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.UDVT
open Solidity.Correctness.Lowering.Total.Decode
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source

private def C : Contract := { vars := [] }
private def D (el : Elem) : Decl := ⟨.udvt, "W", none, true, .udvt "W" el⟩
private def S (el : Elem) : Source.Ctx := { env := ⟨[D el]⟩, scope := none, locals := [] }
private def input (q : PrimTy) (bits : Nat) (rows : List (String × Nat)) : ECtx :=
  [("f", .val q bits rows)]
private def captured (q : PrimTy) (bits : Nat) (rows : List (String × Nat)) : ECtx :=
  [("se1", .val q bits (scalarShape C (input q bits rows) (.name "f")))] ++ input q bits rows
private def output (q : PrimTy) (bits : Nat) (rows : List (String × Nat)) : SProg C × RawExpr :=
  ([.of (input q bits rows).toNCtx (.declLocal q (.fresh "se" 1)
    (some (.simple (.local .here))))], .name "se1")
private theorem actual_run (q : PrimTy) (bits : Nat) (rows : List (String × Nat)) :
    captureExpr C (.name "f") { funs := [] } (input q bits rows, 1) {} =
      .ok ((output q bits rows, (captured q bits rows, 2)), {}) :=
  scalar_rows_head_run q bits rows

private theorem fresh_correspondence (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry)
    (el : Elem) (s : String) (q : PrimTy) (canonical : List (String × Nat))
    (bits : Nat) (rows : List (String × Nat))
    (spelling : AtomSpelling s el) (shape : AtomModel el (.prim q) canonical)
    (aligned : RetainedRows (.prim q) canonical (("", bits) :: rows)) :
    let τ := STy.udvt ⟨none, "W"⟩
    Outcome C (.name "f") (input q bits rows) 1 (output q bits rows) (captured q bits rows) 2 ∧
    RetainedContext (captured q bits rows) [("se1", τ), ("f", τ)] ∧
    (∃ sd, StmtD.inferSimple (S el) (k := .body) [("f", τ)]
      (.declVar (.varDecl (.userType ⟨"W", []⟩) none "se1") (.some (.ident "f"))) =
        some ⟨[("se1", τ), ("f", τ)], sd⟩) ∧
    ∃ d, Typed.infer ((S el).at [("se1", τ), ("f", τ)]) (.ident "se1") = some ⟨τ, d⟩ := by
  have raw := scalar_atom_elab C spelling shape (by rfl)
  have h := capture_udvt_head C (S el) [] T R ⟨"W", []⟩ "W" none true el rfl
    "f" q bits rows [] (actual_run q bits rows)
  rcases h with ⟨_, outcome, _, _, _, kept | fresh⟩
  · cases kept.1
  · rcases fresh with ⟨_, _, _, _, declaration, read⟩
    have checked := (capture_udvt_head_context C (S el) [] ⟨"W", []⟩ "W" none true
      el s q canonical rfl spelling shape "f" q bits rows [] (actual_run q bits rows)).2
    rcases checked with good | bad
    · rcases good with ⟨_, _, _, _, _, _, kept | fresh⟩
      · cases kept.1
      · exact ⟨outcome, fresh.2.2 .nil, declaration, read⟩
    · rcases bad with ⟨err, failure⟩ | ⟨actual, produced, different⟩ | primitive | misaligned
      · rw [raw] at failure
        cases failure
      · exact False.elim (different (Except.ok.inj (produced.symm.trans raw)))
      · exact False.elim (primitive rfl)
      · exact False.elim (misaligned aligned)

example (T : Tables) (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    RetainedContext (captured .bool 256 [("extra", 7)])
      [("se1", .udvt ⟨none, "W"⟩), ("f", .udvt ⟨none, "W"⟩)] :=
  (fresh_correspondence T R .bool "bool" .bool [] 256 [("extra", 7)]
    .boolean .boolean (by decide)).2.1

example (T : Tables) (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    RetainedContext (captured .uint 8 [("extra", 9)])
      [("se1", .udvt ⟨none, "W"⟩), ("f", .udvt ⟨none, "W"⟩)] :=
  (fresh_correspondence T R (.int false 8 (by decide)) "uint8" .uint [("", 8)] 8
    [("extra", 9)] (.integer false 8 (by decide)) (.integer false 8 (by decide)) (by decide)).2.1

example (T : Tables) (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    RetainedContext (captured .int 256 [])
      [("se1", .udvt ⟨none, "W"⟩), ("f", .udvt ⟨none, "W"⟩)] :=
  (fresh_correspondence T R (.int true 256 (by decide)) "int" .int [] 256 []
    .int (.integer true 256 (by decide)) (by decide)).2.1

example (T : Tables) (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    RetainedContext (captured .uint 256 addressRows)
      [("se1", .udvt ⟨none, "W"⟩), ("f", .udvt ⟨none, "W"⟩)] :=
  (fresh_correspondence T R .addressPayable "address" .uint addressRows 256 addressRows
    .payable .payable (by decide)).2.1

example (T : Tables) (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    RetainedContext (captured .uint 8 [("#bytes", 1)])
      [("se1", .udvt ⟨none, "W"⟩), ("f", .udvt ⟨none, "W"⟩)] :=
  (fresh_correspondence T R (.fixedBytes 1 (by decide)) "bytes1" .uint
    [("", 8), ("#bytes", 1)] 8 [("#bytes", 1)] (.fixedBytes 1 (by decide))
    (.fixedBytes 1 (by decide)) (by decide)).2.1

example (T : Tables) (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    RetainedContext (captured .uint 256 [("#bytes", 32)])
      [("se1", .udvt ⟨none, "W"⟩), ("f", .udvt ⟨none, "W"⟩)] :=
  (fresh_correspondence T R (.fixedBytes 32 (by decide)) "bytes32" .uint
    [("#bytes", 32)] 256 [("#bytes", 32)] (.fixedBytes 32 (by decide))
    (.fixedBytes 32 (by decide)) (by decide)).2.1

private theorem kept_correspondence (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry)
    (el : Elem) (s : String) (q : PrimTy) (canonical : List (String × Nat))
    (bits : Nat) (rows : List (String × Nat))
    (spelling : AtomSpelling s el) (shape : AtomModel el (.prim q) canonical)
    (aligned : RetainedRows (.prim q) canonical (("", bits) :: rows)) :
    let τ := STy.udvt ⟨none, "W"⟩
    Outcome C (.name "se7") [("se7", .val q bits rows)] 1
      ([], .name "se7") [("se7", .val q bits rows)] 1 ∧
    RetainedContext [("se7", .val q bits rows)] [("se7", τ)] ∧
    ∃ d, Typed.infer ((S el).at [("se7", τ)]) (.ident "se7") = some ⟨τ, d⟩ := by
  have raw := scalar_atom_elab C spelling shape (by rfl)
  have witness : ErasedWitness C (S el) .memory (.named s) (.prim q) canonical
      (.userType ⟨"W", []⟩) (.udvt ⟨none, "W"⟩) :=
    .udvt ⟨"W", []⟩ "W" none true rfl spelling shape raw
  have binding : RetainedBinding (.val q bits rows) (.udvt ⟨none, "W"⟩) :=
    .scalar C (S el) witness aligned
  have h := capture_udvt_head C (S el) [] T R ⟨"W", []⟩ "W" none true el rfl
    "se7" q bits rows [] (sc := { funs := [] }) (next := 1) (memo := {})
    (out := ([], .name "se7")) (locals1 := [("se7", .val q bits rows)])
    (next1 := 1) (memo1 := {}) rfl
  exact ⟨h.2.1, .cons "se7" binding .nil, h.2.2.2.2.1⟩

example (T : Tables) (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    RetainedContext [("se7", .val .uint 256 [])] [("se7", .udvt ⟨none, "W"⟩)] :=
  (kept_correspondence T R (.int false 256 (by decide)) "uint" .uint [] 256 []
    .uint (.integer false 256 (by decide)) (by decide)).2.1

private def twins : Source.Ctx :=
  { env := ⟨[D (.int false 8 (by decide)),
      ⟨.udvt, "V", none, true, .udvt "V" (.int false 8 (by decide))⟩]⟩,
    scope := none, locals := [] }
example : (∃ out locals n, captureExpr C (.name "f") { funs := [] }
    (input .uint 8 [], 1) {} = .ok ((out, (locals, n)), {})) ∧
    StmtD.inferSimple twins (k := .body) [("f", .udvt ⟨none, "W"⟩)]
      (.declVar (.varDecl (.userType ⟨"V", []⟩) none "se1") (.some (.ident "f"))) = none :=
  ⟨⟨_, _, _, actual_run .uint 8 []⟩,
    udvt_head_distinct_refused twins [] "f" "se1" ⟨none, "W"⟩ ⟨"V", []⟩
      "V" none true (.int false 8 (by decide)) rfl (by decide)⟩

example (el : Elem) (loc : Option DataLoc) :
    StmtD.inferSimple twins (k := .body) [("f", .udvt ⟨none, "W"⟩)]
      (.declVar (.varDecl (.elem el) loc "se1") (.some (.ident "f"))) = none :=
  udvt_head_elem_refused twins [] "f" "se1" ⟨none, "W"⟩ el loc


example : Outcome C (.name "f") (input .uint 256 []) 1
    (output .uint 256 []) (captured .uint 256 []) 2 ∧ PrimTy.uint ≠ .bool := by
  have raw := scalar_atom_elab C .boolean .boolean (by rfl)
  have h := capture_udvt_head_context C (S .bool) [] ⟨"W", []⟩ "W" none true
    .bool "bool" .bool [] rfl .boolean .boolean "f" .uint 256 [] [] (actual_run .uint 256 [])
  rcases h with ⟨outcome, good | bad⟩
  · cases good.2.1
  · refine ⟨outcome, ?_⟩
    rcases bad with ⟨err, failure⟩ | ⟨actual, produced, different⟩ | primitive | misaligned
    · rw [raw] at failure
      cases failure
    · exact False.elim (different (Except.ok.inj (produced.symm.trans raw)))
    · exact primitive
    · exact False.elim (misaligned (by decide))

example : (∃ out locals n, captureExpr C (.name "f") { funs := [] }
    (input .uint 16 [], 1) {} = .ok ((out, (locals, n)), {})) ∧
    ¬ RetainedRows .uint [("", 8)] [("", 16)] :=
  ⟨⟨_, _, _, actual_run .uint 16 []⟩, by decide⟩

example : (∃ out locals n, captureExpr C (.name "f") { funs := [] }
    (input .uint 8 [("#bytes", 2)], 1) {} = .ok ((out, (locals, n)), {})) ∧
    ¬ RetainedRows .uint [("", 8), ("#bytes", 1)] [("", 8), ("#bytes", 2)] :=
  ⟨⟨_, _, _, actual_run .uint 8 [("#bytes", 2)]⟩, by decide⟩

private def shadow : Contract := { C with enums := [("bool", ["A"])] }
example : elabTyW shadow (.named "bool") = .ok (.uint, enumRows) ∧
    captureExpr shadow (.name "f") { funs := [] } (input .bool 256 [], 1) {} =
      .ok ((([.of (input .bool 256 []).toNCtx (.declLocal .bool (.fresh "se" 1)
        (some (.simple (.local .here))))], .name "se1"),
        ([("se1", .val .bool 256 []), ("f", .val .bool 256 [])], 2)), {}) := by
  constructor
  · rfl
  · simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
      pure, liftM, monadLift, MonadLift.monadLift]
    simp only [RawExpr.isLit, show Var.ofName "f" = .user "f" from rfl, Bool.false_or,
      Bool.false_eq_true, if_false, pure, bind, ReaderT.bind, StateT.bind, ReaderT.pure,
      StateT.pure, StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure,
      input, synth_scalar_cons, TExpr.toVal?]
    rfl

end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.UDVT
