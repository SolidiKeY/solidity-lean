import Solidity.Correctness.Elab.UncheckedNegationEntryV2
import Solidity.Correctness.Elab.Total
import Solidity.Correctness.Elab.KnotStable.HoistArrayConditional
import Solidity.Correctness.Elab.KnotStable.HoistStructConditional

/-! Further successful-output bounds. These do not construct public recursion. -/
namespace Solidity.UncheckedNegationEntryV2
open ElabV3 ElabControlProof ElabAgree.HoistConditional
variable [FreshNames]

/-- Actual ordinary ABI encoding returns an atom after its original argument
preparation, independently of callback output shapes. -/
theorem functional_standardEncode_output_potential (w : ExprWeights) (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (args : List RawExpr)
    (sc : ElabScope) (builtin : sc.funs.all (·.1 != "abi.encode") = true)
    (st : ECtx × Nat) (memo : CallMemo) (out : SProg C × RawExpr)
    (st' : ECtx × Nat) (memo' : CallMemo)
    (run : functional C k (.hoist (.call "abi.encode" args)) sc st memo =
      .ok ((out, st'), memo')) : exprPotential w out.2 = w.atom := by
  change hoistWith C (ElabAgree.callBodyRec C k) (.call "abi.encode" args) sc st memo = _ at run
  have read_at (F : ElabScope → ElabM (SProg C × RawExpr)) :
      (read >>= F) sc st memo = F sc sc st memo := rfl
  have fold : (liftM (RawExpr.call "abi.encode" args).foldConst : ElabM RawExpr) =
      pure (.call "abi.encode" args) := rfl
  have hp : "abi.encode".startsWith "#bytesPrefix" = false := by decide
  have he : ("abi.encode" == "erc7201") = false := by decide
  have hh : isHashName "abi.encode" = false := rfl
  have hs : ("abi.encode" == "abi.encodeWithSelector" || "abi.encode" == "abi.encodeWithSignature" ||
      "abi.encode" == "abi.encodeCall") = false := by decide
  have ha : ("abi.encode" == "abi.encode" || "abi.encode" == "abi.encodePacked" ||
      "abi.encode" == "string.concat" || "abi.encode" == "bytes.concat") = true := by decide
  have hn : ("abi.encode" == "abi.encode") = true := rfl
  have ht : ("abi.encode" == "string.concat") = false := by decide
  unfold hoistWith at run
  rw [fold] at run
  simp -zeta only [pure_bind] at run
  change ((read >>= _) : ElabM (SProg C × RawExpr)) sc st memo = _ at run
  rw [read_at] at run
  simp -zeta only [builtin, hp, he, hh, hs, ha, hn, ht, Bool.true_and,
    Bool.false_eq_true, if_false, if_true] at run
  have bound : Obs (do
      let marks ← abiMarks C args
      let (P, args') ← (ElabAgree.callBodyRec C k).hoistArgs
        ((encodeInputs args).map fun (a : RawExpr) => if a.bytesLit?.isSome then .num 0 else a)
      let (Q, e) ← abiEncodeWith C (ElabAgree.callBodyRec C k) true false
        (encodeRestored (encodeInputs args) args') marks none
      pure (P ++ Q, e)) (fun out => exprPotential w out.2 = w.atom) := by
    with_reducible apply obs_any
    intro marks
    with_reducible apply obs_any
    rintro ⟨P, args'⟩
    with_reducible apply obs_bind (encode_output_potential w C _ true false _ marks none)
    rintro ⟨Q, e⟩ he
    with_reducible apply obs_pure
    exact he
  exact bound sc st memo out st' memo' run

/-- The actual reconstructed memory dispatcher returns atom potential on
success, independently of every supplied recursive callback output. -/
theorem recursiveCallbacks_memory_output_potential (w : ExprWeights) (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (h : RawExpr) (ty : String) (args : List RawExpr) :
    Obs ((recursiveCallbacks C k).fnMemoryDispatch h ty args)
      (fun out => exprPotential w out.2 = w.atom) := by
  unfold recursiveCallbacks
  rw [callbacks_memoryDispatch]
  intro sc st memo out st' memo' run
  obtain ⟨x, hx⟩ := memory_dispatch_result_name C _ h ty args sc st memo out st' memo' run
  simp only [hx, exprPotential]

/-- Inline arrays return their allocated name regardless of generated statement
outputs. Type errors and callback failures remain in the observed action. -/
theorem functional_array_output_potential (w : ExprWeights) (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (args : List RawExpr) :
    Obs (functional C k (.hoist (.call "#array" args)))
      (fun out => exprPotential w out.2 = w.atom) := by
  rw [functional_hoist, ElabAgree.hoistWith_array_eq]
  repeat' first
    | (with_reducible apply obs_pure; simp only [exprPotential])
    | (with_reducible apply obs_any; intro value)

/-- Recognized byte literals return their allocated name, without requiring an
invariant on the generated declaration/write callbacks. -/
theorem functional_bytesLiteral_output_potential (w : ExprWeights) (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (f : String) (args : List RawExpr)
    (bs : List Nat) (hb : (RawExpr.call f args).bytesLit? = some bs) :
    Obs (functional C k (.hoist (.call f args)))
      (fun out => exprPotential w out.2 = w.atom) := by
  rw [functional_hoist, ElabAgree.hoistWith_bytesLiteral_eq C _ f args bs hb]
  repeat' first
    | (with_reducible apply obs_pure; simp only [exprPotential])
    | (with_reducible apply obs_any; intro value)

/-- Whole inline-array execution, including the initial type refusal and the
actual generated block's complete state/error result at the advanced counter. -/
theorem functional_array_run (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (args : List RawExpr)
    (sc : ElabScope) (Γ : ECtx) (q : Nat) (memo : CallMemo) :
    functional C k (.hoist (.call "#array" args)) sc (Γ,q) memo =
      match inlineArrayTy C Γ args with
      | .error err => .error err
      | .ok T => ((recursiveCallbacks C k).elabStmtsP
          (ElabAgree.inlineArrayBody T args (toString (Var.fresh "mv" q)))
          sc (Γ,q+1) memo).map fun ((Q, st'), memo') =>
            (((Q, RawExpr.name (toString (Var.fresh "mv" q))), st'), memo') :=
  ElabAgree.hoistWith_array_run C (recursiveCallbacks C k) args sc Γ q memo

/-- Whole recognized-byte execution retains the generated block's exact result,
including failures, after allocating its one capture. -/
theorem functional_bytesLiteral_run (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (f : String) (args : List RawExpr)
    (bs : List Nat) (hb : (RawExpr.call f args).bytesLit? = some bs)
    (sc : ElabScope) (Γ : ECtx) (q : Nat) (memo : CallMemo) :
    functional C k (.hoist (.call f args)) sc (Γ,q) memo =
      ((recursiveCallbacks C k).elabStmtsP
          (ElabAgree.bytesLiteralBody bs (toString (Var.fresh "mv" q)))
          sc (Γ,q+1) memo).map fun ((Q, st'), memo') =>
            (((Q, RawExpr.name (toString (Var.fresh "mv" q))), st'), memo') :=
  ElabAgree.hoistWith_bytesLiteral_run C (recursiveCallbacks C k) f args bs hb sc Γ q memo

/-- Both production struct evaluation schedules return the allocated name.
No bound on member-capture or final-write callback programs is required. -/
theorem structLiteral_output_potential (w : ExprWeights) (C : Contract)
    (stmts : List RawStmt → ElabM (SProg C)) (f : String) (args : List RawExpr) :
    Obs (ElabAgree.HoistStructConditional.structLiteral C stmts f args)
      (fun out => exprPotential w out.2 = w.atom) := by
  unfold ElabAgree.HoistStructConditional.structLiteral
  repeat' first
    | (with_reducible apply obs_pure; simp only [exprPotential])
    | (with_reducible apply obs_throw)
    | (with_reducible apply obs_any; intro value; try cases value)
    | split
    | extract_lets

/-- The selected struct route of the actual functional has atom potential.
The arm data records existing dispatch guards, not public input restrictions. -/
theorem functional_structLiteral_output_potential (w : ExprWeights) (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (f : String) (args : List RawExpr)
    (sc : ElabScope) (arm : ElabAgree.HoistStructConditional.Arm C sc f args)
    (st : ECtx × Nat) (memo : CallMemo) (out : SProg C × RawExpr)
    (st' : ECtx × Nat) (memo' : CallMemo)
    (run : functional C k (.hoist (.call f args)) sc st memo = .ok ((out, st'), memo')) :
    exprPotential w out.2 = w.atom := by
  rw [functional_hoist, ElabAgree.HoistStructConditional.hoistWith_structLiteral C _ sc f args arm] at run
  exact structLiteral_output_potential w C _ f args sc st memo out st' memo' run

/-- The actual slice-copy arm returns a fresh name after preprocessing and its
copy block. This observation adds no invariant on generated statement outputs. -/
theorem functional_sliceCopy_output_potential (w : ExprWeights) (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (view : RawExpr) :
    Obs (functional C k (.hoist (.call "#sliceCopy" [view])))
      (fun out => exprPotential w out.2 = w.atom) := by
  have captured (P : SProg C) (x : String) :
      Obs (pure (P, RawExpr.name x) : ElabM (SProg C × RawExpr))
        (fun out => exprPotential w out.2 = w.atom) := obs_pure rfl
  rw [functional_hoist]
  have fold : (liftM (RawExpr.call "#sliceCopy" [view]).foldConst : ElabM RawExpr) =
      pure (.call "#sliceCopy" [view]) := rfl
  unfold hoistWith
  rw [fold]
  simp -zeta only [pure_bind]
  dsimp +zetaDelta only
  repeat' first
    | contradiction
    | (exfalso; simp_all; done)
    | (with_reducible exact captured _ _)
    | (with_reducible exact obs_throw)
    | (with_reducible apply obs_any; intro value)
    | split
  rename_i hcopy harray heq ob hno
  obtain ⟨rfl, rfl⟩ := RawExpr.call.inj heq
  exact False.elim (hcopy view rfl rfl)

end Solidity.UncheckedNegationEntryV2
