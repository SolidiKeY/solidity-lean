import Solidity.Correctness.Lowering.Total.OperationOverflowNativeArithmetic

/-! Original Source compatibility of the checked integer result boundary. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {D : Source.Layout} {t : Source.IntTy}

private theorem fitsNative {z : Int} (bounds : t.lo ≤ z ∧ z ≤ t.hi) :
    (nativeTy t).lo ≤ z ∧ z ≤ (nativeTy t).hi := by
  have implicitWidening : t.implicit (nativeTy t) = true := by
    simp only [Source.IntTy.implicit, nativeTy, native256, beq_self_eq_true,
      Bool.true_and, decide_eq_true t.valid.2.2, Bool.true_or]
  let includes := Source.implicit_int_range implicitWidening
  exact ⟨Int.le_trans includes.1 bounds.1, Int.le_trans bounds.2 includes.2⟩

/-- The Source view of a reached checked result. An out-of-range value has
Source's arithmetic panic. The staged evaluator still owns its placement and
policy, including refusal or assertion before projection to the Source view. -/
def sourceCheckedNarrow (v : Source.Val D (.int (nativeTy t))) : Source.R (Source.Val D (.int t)) :=
  match project (.wideInt t.signed v) with
  | none => Source.panic .arithmetic
  | some value => .ok value

theorem sourceCheckedNarrow_intRes (t : Source.IntTy) (z : Int) :
    ((Source.intRes (D := D) (nativeTy t) true z) >>= sourceCheckedNarrow) = Source.intRes t true z := by
  by_cases wide : (nativeTy t).lo ≤ z ∧ z ≤ (nativeTy t).hi
  · by_cases declared : t.lo ≤ z ∧ z ≤ t.hi
    · simp only [Source.intRes, dif_pos wide, dif_pos declared, pure, Pure.pure, Except.pure, bind, Except.bind,
        sourceCheckedNarrow, project]
    · simp only [Source.intRes, dif_pos wide, dif_neg declared, if_true, pure, Pure.pure, Except.pure, bind, Except.bind,
        sourceCheckedNarrow, project]
  · have declared : ¬ (t.lo ≤ z ∧ z ≤ t.hi) := fun h => wide (fitsNative h)
    simp only [Source.intRes, dif_neg wide, dif_neg declared, if_true, bind, Except.bind, Source.panic]

private theorem nativeOperand_projected {value : SVal D (.int t)} {original : Source.Val D (.int t)}
    (related : project value = some original) : nativeOperand value = some (widenNativeInteger original) := by
  cases value with
  | original v =>
    change some v = some original at related
    cases Option.some.inj related
    rfl
  | wideInt signed wide =>
    cases wide with
    | int z range =>
      by_cases bounds : t.lo ≤ z ∧ z ≤ t.hi
      · have same := related
        simp only [project, dif_pos bounds, Option.some.injEq] at same
        subst original
        simp only [nativeOperand, dif_pos (fitsNative bounds)]
        rfl
      · simp only [project, dif_neg bounds, reduceCtorEq] at related
    | memRef impossible _ => cases impossible
    | storRef impossible _ => cases impossible
    | cdRef impossible _ _ => cases impossible

/-- Widen already evaluated Source operands, preserving every mathematical
operand, the operator, and any shift amount. -/
def Operation.widenInteger : Operation D (.int t) → Operation D (.int (nativeTy t))
  | .binary op a b => .binary op (widenNativeInteger a) (widenNativeInteger b)
  | .unary op a => .unary op (widenNativeInteger a)
  | .bump increment a => .bump increment (widenNativeInteger a)
  | .shift op k a => .shift op k (widenNativeInteger a)

theorem StageOperation.toNative_of_project {staged : StageOperation D (.int t)}
    {original : Operation D (.int t)} (related : staged.project = some original) :
    staged.toNative = some original.widenInteger := by
  cases staged with
  | binary op a b =>
    cases ha : Candidate.project a with
    | none => simp only [StageOperation.project, ha, bind, Option.bind, reduceCtorEq] at related
    | some x =>
      cases hb : Candidate.project b with
      | none => simp only [StageOperation.project, ha, hb, bind, Option.bind, reduceCtorEq] at related
      | some y =>
        simp only [StageOperation.project, ha, hb, bind, Option.bind, pure, Pure.pure, Option.some.injEq] at related
        subst original
        simp only [StageOperation.toNative, nativeOperand_projected ha, nativeOperand_projected hb,
          bind, Option.bind, pure, Pure.pure, Operation.widenInteger]
  | unary op a =>
    cases ha : Candidate.project a with
    | none => simp only [StageOperation.project, ha, Option.map_none, reduceCtorEq] at related
    | some x =>
      simp only [StageOperation.project, ha, Option.map_some, Option.some.injEq] at related
      subst original
      simp only [StageOperation.toNative, nativeOperand_projected ha, Option.map_some, Operation.widenInteger]
  | bump increment a =>
    cases ha : Candidate.project a with
    | none => simp only [StageOperation.project, ha, Option.map_none, reduceCtorEq] at related
    | some x =>
      simp only [StageOperation.project, ha, Option.map_some, Option.some.injEq] at related
      subst original
      simp only [StageOperation.toNative, nativeOperand_projected ha, Option.map_some, Operation.widenInteger]
  | shift op k a =>
    cases ha : Candidate.project a with
    | none => simp only [StageOperation.project, ha, Option.map_none, reduceCtorEq] at related
    | some x =>
      simp only [StageOperation.project, ha, Option.map_some, Option.some.injEq] at related
      subst original
      simp only [StageOperation.toNative, nativeOperand_projected ha, Option.map_some, Operation.widenInteger]

/-- Integer operations whose checked Source result is a direct range test,
with the original divide and remainder zero checks still performed first. -/
def Operation.checkedResultRange : Operation D (.int t) → Prop
  | .binary op _ _ => op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨ op = .mod
  | .unary op _ => op = .neg
  | .bump _ _ => True
  | .shift _ _ _ => False

private theorem originalInteger (v : Source.Val D (.int t)) :
    ∃ (z : Int) (range : t.lo ≤ z ∧ z ≤ t.hi), v = Source.Val.int z range := by
  cases v with
  | int z range => exact ⟨z, range, rfl⟩
  | memRef impossible _ => cases impossible
  | storRef impossible _ => cases impossible
  | cdRef impossible _ _ => cases impossible

theorem Operation.widenInteger_checked_source (op : Operation D (.int t)) (selected : op.checkedResultRange) :
    (op.widenInteger.source true >>= sourceCheckedNarrow) = op.source true := by
  cases op with
  | binary bin a b =>
    obtain ⟨x, _, rfl⟩ := originalInteger a
    obtain ⟨y, _, rfl⟩ := originalInteger b
    change (Source.intBin (nativeTy t) true bin x y >>= sourceCheckedNarrow) = Source.intBin t true bin x y
    change bin = .add ∨ bin = .sub ∨ bin = .mul ∨ bin = .div ∨ bin = .mod at selected
    rcases selected with rfl | rfl | rfl | rfl | rfl
    · exact sourceCheckedNarrow_intRes t (x + y)
    · exact sourceCheckedNarrow_intRes t (x - y)
    · exact sourceCheckedNarrow_intRes t (x * y)
    · by_cases zero : y = 0
      · simp only [Source.intBin, if_pos zero, bind, Except.bind, Source.panic]
      · simpa only [Source.intBin, if_neg zero] using (sourceCheckedNarrow_intRes (D := D) t (x.tdiv y))
    · by_cases zero : y = 0
      · simp only [Source.intBin, if_pos zero, bind, Except.bind, Source.panic]
      · simpa only [Source.intBin, if_neg zero] using (sourceCheckedNarrow_intRes (D := D) t (x.tmod y))
  | unary op value =>
    change op = .neg at selected
    subst op
    obtain ⟨x, _, rfl⟩ := originalInteger value
    exact sourceCheckedNarrow_intRes t (-x)
  | bump increment value =>
    obtain ⟨x, _, rfl⟩ := originalInteger value
    exact sourceCheckedNarrow_intRes t (if increment then x + 1 else x - 1)
  | shift _ _ _ => cases selected

/-- This compatibility check observes the already evaluated staged operands.
It preserves native failures and leaves unavailable transport distinct. -/
def StageOperation.sourceViewCheckedNarrow (op : StageOperation D (.int t)) :
    Option (Source.R (Source.Val D (.int t))) :=
  op.toNative.map fun native => native.source true >>= sourceCheckedNarrow

theorem StageOperation.checkedNarrow_source {staged : StageOperation D (.int t)}
    {original : Operation D (.int t)} (related : staged.project = some original)
    (selected : original.checkedResultRange) :
    staged.sourceViewCheckedNarrow = some (original.source true) := by
  simp only [sourceViewCheckedNarrow, staged.toNative_of_project related, Option.map_some,
    original.widenInteger_checked_source selected]

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
