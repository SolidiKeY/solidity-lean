import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAnyRank
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopCodings
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws

/-!
A preparation witness where the capture component rises. Folding the length of a fixed-byte value
changes a declared `#bytesIndex` call into the dedicated form. Its arity in value mode increases,
which the enclosing call reads even when hoisted. The witness is at `OwnEdge.declInitLow`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryCapturePasses
open Semantics ElabV2 ElabAgree
open HoistCallTailDecreases (Dispatched)
open LoopCodings (most)
open StmtDecreases (Prepared)
open StatementAnyRank (OwnEdge)
open Correctness.Lowering.Total.FunctionTypeParserLaws (startsWith_lit)

private theorem prefix_false {s p : String} (h : s.data.take p.length ≠ p.data) :
    s.startsWith p = false :=
  (startsWith_lit s.data p).trans (decide_eq_false h)

private theorem index_prefix : "#bytesIndex".startsWith "#bytesPrefix" = false :=
  prefix_false (by decide)

private theorem index_bytes : bytesTy? "#bytesIndex" = none := by
  unfold bytesTy?
  rw [prefix_false (s := "#bytesIndex") (p := "bytes") (by decide)]
  rfl

private def contract : Contract :=
  { vars := [("b", .prim .uint)]
    widths := [("b#bytes", 1)]
    funs := [
      ("#bytesIndex", { params := [("v", .prim .uint), ("i", .prim .uint), ("n", .prim .uint)]
                        rets := [("r", .prim .uint)], body := [] }),
      ("g", { params := [("v", .prim .uint)], rets := [("r", .prim .bool)], body := [] })] }

private def reader : ElabScope := { funs := contract.funs }

private abbrev width : RawExpr := .field (.name "b") "length"
private abbrev getByte (w : RawExpr) : RawExpr := .call "#bytesIndex" [.num 0, .num 0, w]
private abbrev operand (w : RawExpr) : RawExpr := .call "g" [getByte w]
private abbrev initExpr (w : RawExpr) : RawExpr := .unop .not (operand w)
private abbrev declaration (w : RawExpr) : RawStmt := .decl (.named "bool") "x" (some (initExpr w))

private theorem fn_eq [FreshNames] : fnPure contract [] (operand width) = .ok (operand width) := by
  have field : fnPure contract [] width = .ok width := by
    rw [fnPure_field_old, if_neg (by decide),
      show extMember? contract [] width = none from rfl, (fnPure_other contract []).2.1]
    rfl
  change fnPure contract [] (.call "g" [getByte width]) = _
  rw [fnPure_call_cons _ _ _ _ _ (by decide) (by decide) (by decide)]
  change (do pure (RawExpr.call "g" ((← fnPure contract [] (getByte width)) :: []))) = _
  have inner : fnPure contract [] (getByte width) = .ok (getByte width) := by
    change fnPure contract [] (.call "#bytesIndex" [_, _, _]) = _
    rw [fnPure_call_cons _ _ _ _ _ (by decide) (by decide) (by decide)]
    simp only [List.mapM_cons, List.mapM_nil, field, (fnPure_other contract []).1]
    rfl
  rw [inner]
  rfl

private theorem bytes_eq [FreshNames] : bytesPure contract [] (operand width) = .ok (operand (.num 1)) := by
  have field : bytesPure contract [] width = .ok (.num 1) := by
    have bytes : bytesOf? contract [] (.name "b") = some 1 := by
      rw [bytesOf?_name]
      change lookupBy ("b" ++ "#bytes") contract.widths = _
      rw [show "b" ++ "#bytes" = "b#bytes" by decide]
      rfl
    rw [bytesPure_field_length, bytes]
    simp only [RawExpr.hasIncDec, RawExpr.any]
    rfl
  have inner : bytesPure contract [] (getByte width) = .ok (getByte (.num 1)) := by
    change bytesPure contract [] (.call "#bytesIndex" [_, _, _]) = _
    rw [bytesPure_call _ _ _ _ (by decide)]
    have declared : (lookupBy "#bytesIndex" contract.funs).isNone = false := rfl
    simp only [List.mapM_cons, List.mapM_nil, field, (bytesPure_other contract []).1, index_bytes,
      declared, Bool.and_false, Bool.false_eq_true, if_false]
    rfl
  change bytesPure contract [] (.call "g" [_]) = _
  rw [bytesPure_call _ _ _ _ (by decide)]
  simp only [List.mapM_cons, List.mapM_nil, inner]
  rfl

private theorem narrow_eq [FreshNames] : narrowPure contract reader.unchecked [] (operand (.num 1)) =
    .ok (operand (.num 1)) := by
  have inner : narrowPure contract reader.unchecked [] (getByte (.num 1)) = .ok (getByte (.num 1)) := by
    change narrowPure contract reader.unchecked [] (.call "#bytesIndex" [_, _, _]) = _
    rw [narrowPure_call]
    simp only [List.mapM_cons, List.mapM_nil, (narrowPure_other contract reader.unchecked []).1]
    rfl
  change narrowPure contract reader.unchecked [] (.call "g" [_]) = _
  rw [narrowPure_call]
  simp only [List.mapM_cons, List.mapM_nil, inner]
  rfl

private theorem prepared [FreshNames] :
    Prepared contract reader [] (declaration width) (declaration (.num 1)) := by
  refine ⟨declaration width, declaration width, declaration (.num 1), ?_, ?_, ?_, ?_⟩
  · have step : (initExpr width).orderNamed reader.funs = .ok (initExpr width) := rfl
    simp [declaration, RawStmt.mapExprsM, step, pure, Except.pure, bind, Except.bind] <;> rfl
  · have step : fnPure contract [] (initExpr width) = .ok (initExpr width) := by
      rw [fnPure_unop, fn_eq] <;> rfl
    simp [declaration, RawStmt.mapExprsM, step, pure, Except.pure, bind, Except.bind] <;> rfl
  · have step : bytesPure contract [] (initExpr width) = .ok (initExpr (.num 1)) := by
      rw [bytesPure_unop, bytes_eq] <;> rfl
    simp [bytesStmt, declaration, RawStmt.mapExprsM, step, pure, Except.pure, bind, Except.bind,
      toBytesAt?] <;> rfl
  · have step : narrowPure contract reader.unchecked [] (initExpr (.num 1)) =
        .ok (initExpr (.num 1)) := by
      rw [narrowPure_unop, narrow_eq] <;> rfl
    simp [declaration, RawStmt.mapExprsM, step, pure, Except.pure, bind, Except.bind] <;> rfl

private theorem innerDispatch : Dispatched contract reader "#bytesIndex" [.num 0, .num 0, width] := by
  refine ⟨⟨rfl, rfl, rfl⟩, ?_, rfl⟩
  have noCast : castTy? "#bytesIndex" = none := by
    unfold castTy? narrowTy?
    rw [prefix_false (s := "#bytesIndex") (p := "uint") (by decide),
      prefix_false (s := "#bytesIndex") (p := "int") (by decide)]
    rfl
  simp only [Conversion.select, show Conversion.dedicated "#bytesIndex" [.num 0, .num 0, width] = false from rfl,
    show (RawExpr.call "#bytesIndex" [.num 0, .num 0, width]).bytesLit? = none from rfl,
    show reader.funs.all (·.1 != "#bytesIndex") = false from rfl, noCast]
  rfl

private theorem outerDispatch (w : RawExpr) : Dispatched contract reader "g" [getByte w] :=
  ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The preparation witness keeps the reader and changes the dispatch guard at arity three.
The resulting enclosing call is the exact request compared by `EntryCaptureFront.own`. -/
theorem prepared_dispatch_switch [FreshNames] :
    ∃ (C : Contract) (sc : ElabScope),
      Prepared C sc [] (declaration width) (declaration (.num 1)) ∧
      sc.funs.any (·.1 == "#bytesIndex") = true ∧
      Dispatched C sc "#bytesIndex" [.num 0, .num 0, width] ∧
      Conversion.dedicated "#bytesIndex" [.num 0, .num 0, .num 1] = true ∧
      StmtDecreases.requests C (initExpr (.num 1)) = [operand (.num 1)] :=
  ⟨contract, reader, prepared, rfl, innerDispatch, rfl, rfl⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryCapturePasses.prepared_dispatch_switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prepared_dispatch_switch

/-- The kept dispatched and dedicated value equations force a strict increase at this own site.
All comparisons use the same reader. In a plain declaration, the statement component is the
maximum of the original initializer in the two modes. -/
theorem bytesPure_raises_own [FreshNames] (g : Bool → RawExpr → Nat)
    (num : ∀ v n, g v (.num n) = 0)
    (name : ∀ v x, g v (.name x) = 0)
    (field : ∀ v e m, g v (.field e m) = g true e)
    (unary : ∀ v e, g v (.unop .not e) = g true e)
    (freeCall : ∀ v f as, Dispatched contract reader f as →
      reader.funs.any (·.1 == f) = true → f ≠ callValueName →
      (encodeBuiltin f || f == "ecrecover" || f == "erc7201" ||
        (bytesTy? f).isSome || f.startsWith "#bytesPrefix") = false →
      g v (.call f as) = most (g true) as)
    (dedicatedValue : ∀ f as, Conversion.dedicated f as = true →
      g true (.call f as) = if as.isEmpty then most (g true) as
        else max (most (g true) as) 1 + (as.length - 1)) :
    ∃ (C : Contract) (sc : ElabScope) (s : RawStmt) (e : RawExpr),
      OwnEdge (C := C) (R := Eq) .declInitLow (.hoist e) sc s sc ∧
      C = contract ∧ sc = reader ∧
      s = declaration width ∧ e = operand (.num 1) ∧
      max (g false (initExpr width)) (g true (initExpr width)) < g false e := by
  have inner v : g v (getByte width) = 0 := by
    have notHeld : (encodeBuiltin "#bytesIndex" || "#bytesIndex" == "ecrecover" ||
        "#bytesIndex" == "erc7201" || (bytesTy? "#bytesIndex").isSome ||
        "#bytesIndex".startsWith "#bytesPrefix") = false := by
      rw [index_prefix, index_bytes]
      decide
    rw [freeCall _ _ _ innerDispatch rfl (by decide) notHeld]
    simp only [most, num, field, name, Nat.max_self]
  have source v : g v (operand width) = 0 := by
    rw [freeCall _ _ _ (outerDispatch width) rfl (by decide) (by decide)]
    simp only [most, inner, Nat.max_self]
  have target : g false (operand (.num 1)) = 3 := by
    rw [freeCall _ _ _ (outerDispatch _) rfl (by decide) (by decide)]
    simp only [most, Nat.max_zero]
    rw [dedicatedValue _ _ rfl]
    simp only [most, num]
    decide
  refine ⟨contract, reader, declaration width, operand (.num 1), ?_, rfl, rfl, rfl, rfl, ?_⟩
  · exact .declInitLow prepared (.inl (.operand (.head _) (.call _ _)))
  · rw [unary, unary, source, target]; decide

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryCapturePasses.bytesPure_raises_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bytesPure_raises_own

end Solidity.ElabKnotLaws.RankClosed.EntryCapturePasses
