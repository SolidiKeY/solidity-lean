import Solidity.Backend.Aggregates.BoolArrays
import Solidity.Lowering.V07.Scalar
/-! G18.04/.05 arbitrary-width integer calldata-array value/frame consumer.
Development prerequisite: exact V07 Scalar checkpoint5d45c086, validated in a
private source-keyed stage. No admission, general frame/compiler, machine gas,
or fetched-EVM correspondence follows. Source widths remain in Source values;
the target uses V07's actual signed/unsigned intrinsic primitive. -/
namespace Solidity.Backend.Aggregates.IntegerArrays
open Solidity Lowering.V07
abbrev runtimeTy (t : Source.IntTy) : RefTy := .array (.prim (integerPrim t))
abbrev sourceTy (t : Source.IntTy) : Source.STy := .array .memory (.int t) none

def value {D : Source.Layout} (t : Source.IntTy) : Source.Val D (.int t) → (integerPrim t).Denote
  | .int n h => integerValue t n h
  | .memRef impossible _ => nomatch impossible
  | .storRef impossible _ => nomatch impossible
  | .cdRef impossible _ _ => nomatch impossible

theorem capacity {E : Source.Env} (t : Source.IntTy) (frame : Source.Fr)
    (selector data : Roadmap.Bytes) (selector_length : selector.length = 4)
    (input : frame.cd = selector ++ data) {index offset length : Nat}
    (entry : Source.cdTail data index 32 = .ok (offset,length))
    {values : List (Source.Val E.layout (.int t))}
    (validation : (List.range length).mapM (fun j => Source.decodeWord E.layout
      (Source.cdWordAt frame (offset+32*j)) (.int t)) = .ok values) :
    (values.map (value t)).length < 2^256 := by
  rw [List.length_map, Source.cdToMem_array_length frame (.int t) offset length validation]
  exact Nat.lt_trans (BoolArrays.entry_geometry frame selector data selector_length input entry).1 (by decide)

def object {D : Source.Layout} (H : HTy) (t : Source.IntTy)
    (values : List (Source.Val D (.int t)))
    (room : (values.map (value t)).length < 2^256) : MObj H (runtimeTy t) :=
  ⟨values.map (value t),room⟩

def lower {D : Source.Layout} {C : Contract} {Γ : Ctx} (target : State C Γ)
    (t : Source.IntTy) (values : List (Source.Val D (.int t)))
    (room : (values.map (value t)).length < 2^256) : State C (.mem (runtimeTy t) :: Γ) :=
  target.allocPush (object target.H t values room)

def lowerCopy {E : Source.Env} {C : Contract} {Γ : Ctx} (target : State C Γ)
    (t : Source.IntTy) (frame : Source.Fr) (selector data : Roadmap.Bytes)
    (selector_length : selector.length = 4) (input : frame.cd = selector ++ data)
    {index offset length : Nat} (entry : Source.cdTail data index 32 = .ok (offset,length)) :
    Except Source.Halt (State C (.mem (runtimeTy t) :: Γ)) :=
  match validation : (List.range length).mapM (fun j => Source.decodeWord E.layout
      (Source.cdWordAt frame (offset+32*j)) (.int t)) with
  | .error halt => .error halt
  | .ok values => .ok (lower target t values
      (capacity t frame selector data selector_length input entry validation))

/-- Reflect exact Source diagnostics in both directions, retaining the unchanged
full original state on validation failure.
ABI entry is certified; no target halt/resource/world claim is made. -/
theorem error_iff_copy_error {E : Source.Env} {Λ : Source.RCtx} {C : Contract} {Γ : Ctx}
    (source : Source.EMState E Λ) (target : State C Γ) (t : Source.IntTy)
    (frame : Source.Fr) (selector data : Roadmap.Bytes)
    (selector_length : selector.length = 4) (input : frame.cd = selector ++ data)
    {index offset length : Nat} (entry : Source.cdTail data index 32 = .ok (offset,length))
    (halt : Source.Halt) :
    lowerCopy (E := E) target t frame selector data selector_length input entry = .error halt ↔
      (Source.cdToMem frame (sourceTy t) offset length).run source = (.error halt,source) := by

  rw [(Source.cdToMem_array_run (σ := .int _))]
  unfold lowerCopy
  split
  · rename_i actual observed
    rw [observed]
    constructor
    · intro same
      cases same
      rfl
    · intro same
      have equality := Except.error.inj (congrArg Prod.fst same)
      cases equality
      rfl
  · rename_i values observed
    constructor
    · intro impossible
      cases impossible
    · intro impossible
      have wrong := congrArg Prod.fst impossible
      rw [observed] at wrong
      cases wrong


/-- Client of actual Source argument decoding followed by its existing
calldata-to-memory conversion, at the existing conversion budget zero. -/
def sourceCopy {E : Source.Env} {Λ : Source.RCtx} (t : Source.IntTy) (frame : Source.Fr)
    (data : Roadmap.Bytes) (index : Nat) : Source.EM E Λ (Source.RVal E.layout (sourceTy t)) := do
  let argument ← Source.decodeArg data index (.array .calldata (.int t) none)
  Source.convRV frame 0 (sourceTy t) (.val argument)

/-- Header failure precedes conversion; successful headers invoke the real
Source copy on the reached typed argument, without a new evaluator. -/
theorem sourceCopy_run {E : Source.Env} {Λ : Source.RCtx} (t : Source.IntTy) (frame : Source.Fr)
    (data : Roadmap.Bytes) (index : Nat) (source : Source.EMState E Λ) :
    (sourceCopy t frame data index).run source =
      match Source.cdTail data index 32 with
      | .error halt => (.error halt,source)
      | .ok (offset,length) => (Source.cdToMem frame (sourceTy t) offset length).run source := by

  unfold sourceCopy
  rw [Source.Hoare.run_bind, Source.decodeArg_cdArray_run data index (.int t) rfl source]
  rw [Source.cdHeadBytes_of_word (τ := .int t) rfl]
  unfold Source.cdArg
  cases Source.cdTail data index 32 with
  | error halt => rfl
  | ok pair => cases pair; rfl

/-- Execute actual ABI entry before word validation; both error channels are
Source diagnostics rather than machine halts. -/
def lowerEntry {E : Source.Env} {C : Contract} {Γ : Ctx} (target : State C Γ)
    (t : Source.IntTy) (frame : Source.Fr) (selector data : Roadmap.Bytes)
    (selector_length : selector.length = 4) (input : frame.cd = selector ++ data) (index : Nat) :
    Except Source.Halt (State C (.mem (runtimeTy t) :: Γ)) :=
  match entry : Source.cdTail data index 32 with
  | .error halt => .error halt
  | .ok (_offset,_length) => lowerCopy (E := E) target t frame selector data selector_length input entry

/-- Exact Source diagnostics and unchanged full state, reflected both ways
for actual argument decoding/conversion. No successful ABI entry is assumed.
Selector/frame consistency is retained; this is not machine correspondence. -/
theorem entry_error_iff_source_error {E : Source.Env} {Λ : Source.RCtx} {C : Contract} {Γ : Ctx}
    (source : Source.EMState E Λ) (target : State C Γ) (t : Source.IntTy) (frame : Source.Fr)
    (selector data : Roadmap.Bytes) (selector_length : selector.length = 4)
    (input : frame.cd = selector ++ data) (index : Nat) (halt : Source.Halt) :
    lowerEntry (E := E) target t frame selector data selector_length input index = .error halt ↔
      (sourceCopy t frame data index).run source = (.error halt,source) := by

  rw [sourceCopy_run]
  unfold lowerEntry
  split
  · rename_i actual observed
    conv => rhs; rw [observed]
    constructor
    · intro same
      cases same
      rfl
    · intro same
      have equality := Except.error.inj (congrArg Prod.fst same)
      cases equality
      rfl
  · rename_i offset length observed
    conv => rhs; rw [observed]
    exact error_iff_copy_error source target t frame selector data selector_length input observed halt


/-! Actual typed Source expression/client transport; Source budgets below
are not EVM gas or a producer of physical runtime-frame admission. -/
namespace Expression
abbrev argumentTy (t : Source.IntTy) : Source.STy := .array .calldata (.int t) none

/-- Derive the existing Source implicit conversion judgment for every width.
Explicit decidable equality avoids reducing the generated equality machinery. -/
theorem conversion_allowed (E : Source.Env) (t : Source.IntTy) :
    (argumentTy t).implicit E.isBase E.mapFree (sourceTy t) = true := by
  change (decide (t = t) && true && true && (false || true)) = true
  simp only [Bool.and_true, Bool.or_true, decide_eq_true_eq]

def expr {E : Source.Env} {caller : Source.RCtx} (t : Source.IntTy) :
    Source.RExpr E (argumentTy t :: caller) (sourceTy t) :=
  .conv (.local .here) (.inl (conversion_allowed E t))


end Expression



/-! Typed selected-element calldata observations versus an already validated
imported snapshot. This is not general calldata-read compilation: eager
whole-array validation is strictly stronger than selecting one element. -/
namespace CalldataRead

def expr {E : Source.Env} {caller : Source.RCtx} (t : Source.IntTy) :
    Source.RExpr E (Expression.argumentTy t :: .int Source.IntTy.u256 :: caller) (.int t) :=
  .indexArray (.local .here) (.local (.there .here)) rfl

theorem eval_read_run {E : Source.Env} {caller : Source.RCtx} (t : Source.IntTy) (G : Source.Glob E)
    (frame : Source.Fr) (n offset length index : Nat) (bound : index < length)
    (typed : Source.IntTy.u256.lo ≤ (index : Int) ∧ (index : Int) ≤ Source.IntTy.u256.hi)
    (tail : Source.Locals E.layout caller) (state : Source.St E) :
    let before : Source.EMState E (Expression.argumentTy t :: .int Source.IntTy.u256 :: caller) :=
      (.cons (.cdRef rfl offset length) (.cons (.int index typed) tail),state)
    (Source.evalE G frame (n+2) (expr t)).run before =
      ((Source.decodeWord E.layout (Source.cdWordAt frame (offset+32*index)) (.int t)).map
        Source.RVal.val,before) := by

  simp only [expr, Source.eval_cdIndex_run, Source.indexLoc, Source.lengthOf, pure_bind,
    if_pos bound, Source.STy.isValueTy, Source.STy.oneWord, if_true]
  simp only [Source.readLoc]
  cases Source.decodeWord E.layout (Source.cdWordAt frame (offset+32*index)) (.int t) <;> rfl
theorem selected_success_import_error {E : Source.Env} {caller : Source.RCtx} {C : Contract} {Γ : Ctx}
    (t : Source.IntTy) (G : Source.Glob E) (frame : Source.Fr) (n : Nat)
    (selector data : Roadmap.Bytes) (selector_length : selector.length = 4)
    (input : frame.cd = selector ++ data) {entryIndex offset length : Nat}
    (entry : Source.cdTail data entryIndex 32 = .ok (offset,length))
    (tail : Source.Locals E.layout caller) (state : Source.St E) (target : State C Γ)
    (index : Fin length) (selected : Source.Val E.layout (.int t)) (halt : Source.Halt)
    (selected_ok : Source.decodeWord E.layout (Source.cdWordAt frame (offset+32*index.val)) (.int t) = .ok selected)
    (validation_error : (List.range length).mapM (fun j => Source.decodeWord E.layout
      (Source.cdWordAt frame (offset+32*j)) (.int t)) = .error halt) :
    ∃ typed : Source.IntTy.u256.lo ≤ (index.val : Int) ∧ (index.val : Int) ≤ Source.IntTy.u256.hi,
      let before : Source.EMState E (Expression.argumentTy t :: .int Source.IntTy.u256 :: caller) :=
        (.cons (.cdRef rfl offset length) (.cons (.int index.val typed) tail),state)
      (Source.evalE G frame (n+2) (expr t)).run before = (.ok (.val selected),before) ∧
      lowerEntry (E := E) target t frame selector data selector_length input entryIndex = .error halt := by

  have small : index.val < 2^256 := Nat.lt_trans
    (Nat.lt_trans index.isLt (BoolArrays.entry_geometry frame selector data selector_length input entry).1)
    (by decide)
  have typed : Source.IntTy.u256.lo ≤ (index.val : Int) ∧ (index.val : Int) ≤ Source.IntTy.u256.hi := by
    change (0 : Int) ≤ (index.val : Int) ∧ (index.val : Int) ≤ ((2^256-1 : Nat) : Int)
    omega
  let before : Source.EMState E (Expression.argumentTy t :: .int Source.IntTy.u256 :: caller) :=
    (.cons (.cdRef rfl offset length) (.cons (.int index.val typed) tail),state)
  refine ⟨typed,?_,?_⟩
  · rw [eval_read_run t G frame n offset length index.val index.isLt typed tail state, selected_ok]
    rfl
  · apply (entry_error_iff_source_error before target t frame selector data selector_length input entryIndex halt).2
    simp only [sourceCopy_run, entry]
    rw [(Source.cdToMem_array_run (σ := .int _)), validation_error]
end CalldataRead
end Solidity.Backend.Aggregates.IntegerArrays
