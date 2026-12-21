import Solidity.Evm.Sim
import Solidity.Backend.Passes.Bytes.FullMachine.ReadDependencies

/-!
# Indexed local-read provenance in the existing core compiler

Prerequisite for `Solidity.Goals.compilerTotal`: every emitted indexed load
comes from a source local dependency. This is a list-membership theorem, not
runtime read independence or a byte-layout contract. The unchanged core fallback
for memory/modular/hash constructors emits no instructions; no reverse coverage
or memory-compiler certificate theorem is inferred for those constructors.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.CompiledReads

open Evm
variable {C : Contract} {Γ : Ctx}

private theorem addRep_free (cell n : Nat) : Instr.mload cell ∉ addRep n := by
  induction n with
  | zero => simp only [addRep, List.not_mem_nil, not_false_eq_true]
  | succ n ih =>
    simpa only [addRep, List.mem_append, List.mem_cons, List.not_mem_nil,
      reduceCtorEq, false_or] using ih

private theorem expLoop_free (cell n : Nat) : Instr.mload cell ∉ expLoop n := by
  induction n with
  | zero => simp only [expLoop, List.not_mem_nil, not_false_eq_true]
  | succ n ih =>
    simpa only [expLoop, expBody, assertTop, List.mem_append, List.mem_cons,
      List.not_mem_nil, reduceCtorEq, false_or] using ih

private theorem expCode_free (cell : Nat) : Instr.mload cell ∉ expCode := by
  simpa only [expCode, expNonzero, expGeneral, assertTop, List.mem_append,
    List.mem_cons, List.not_mem_nil, reduceCtorEq, false_or, or_false]
    using expLoop_free cell 255

private theorem tail_free (cell : Nat) (p : PrimTy) (op : BinOp) :
    Instr.mload cell ∉ binTail p op := by
  cases p <;> cases op <;>
    simp only [binTail, uTail, sTail, sarCode, assertTop, List.mem_append,
      List.mem_cons, List.not_mem_nil, reduceCtorEq, false_or, or_false,
      not_false_eq_true, expCode_free]

/-- Arithmetic suffixes reuse no indexed source-local cell. -/
theorem tail_load_free (cell : Nat) (p : PrimTy) (op : BinOp) :
    Instr.mload cell ∉ binTail p op := tail_free cell p op

/-- Literal and environment code cannot invent an indexed local load. -/
theorem simple_load (b : Nat) {p : PrimTy} (e : Simple C Γ p) {cell : Nat}
    (load : Instr.mload cell ∈ compileSimple b e) :
    ∃ (t : LTy) (i : Idx Γ t), cell = cellOf b i ∧ e.readsLocal i.toNat = true := by
  cases e with
  | «local» i =>
    simp only [compileSimple, List.mem_cons, List.not_mem_nil, or_false,
      Instr.mload.injEq] at load
    exact ⟨_, i, load, by simp only [Simple.readsLocal, beq_self_eq_true]⟩
  | env key hp => cases key <;> simp only [compileSimple, envInstr, List.mem_cons,
      List.not_mem_nil, reduceCtorEq, or_self] at load
  | lit => simp only [compileSimple, List.mem_cons, List.not_mem_nil,
      reduceCtorEq, or_self] at load
  | bool => simp only [compileSimple, List.mem_cons, List.not_mem_nil,
      reduceCtorEq, or_self] at load

mutual

/-- Indexed storage-alias reads retain their exact source index and coordinate. -/
theorem path_load (b : Nat) {T : Ty} (e : SPath C Γ T) {cell : Nat}
    (load : Instr.mload cell ∈ compileSPath b e) :
    ∃ (t : LTy) (i : Idx Γ t), cell = cellOf b i ∧ e.readsLocal i.toNat = true := by
  match e with
  | .alias i =>
    simp only [compileSPath, List.mem_cons, List.not_mem_nil, or_false,
      Instr.mload.injEq] at load
    exact ⟨_, i, load, by simp only [SPath.readsLocal, beq_self_eq_true]⟩
  | .loc l => exact location_load b l load
termination_by sizeOf e

/-- Storage-address arithmetic and bounds checks add no indexed local loads. -/
theorem location_load (b : Nat) {T : Ty} (e : Loc C Γ T) {cell : Nat}
    (load : Instr.mload cell ∈ compileLoc b e) :
    ∃ (t : LTy) (i : Idx Γ t), cell = cellOf b i ∧ e.readsLocal i.toNat = true := by
  match e with
  | .root _ _ => simp only [compileLoc, List.mem_cons, List.not_mem_nil,
      reduceCtorEq, or_self] at load
  | .field q _ _ =>
    have h : Instr.mload cell ∈ compileSPath b q := by
      simpa only [compileLoc, List.mem_append, List.mem_cons, List.not_mem_nil,
        reduceCtorEq, false_or, or_false] using load
    exact path_load b q h
  | .index it q v =>
    have h : Instr.mload cell ∈ compileSPath b q ∨ Instr.mload cell ∈ compileVal b v := by
      cases it with
      | map => simpa only [compileLoc, List.mem_append, List.mem_cons,
          List.not_mem_nil, reduceCtorEq, or_false] using load
      | arr ar =>
        cases ar <;> simpa only [compileLoc, boundsCheck, fixedCheck, assertTop,
          elemSlot, fixedSlot, List.mem_append, List.mem_cons, List.not_mem_nil,
          reduceCtorEq, false_or, or_false, addRep_free] using load
    rcases h with h | h
    · obtain ⟨t, i, coordinate, dependency⟩ := path_load b q h
      exact ⟨t, i, coordinate, by simp only [Loc.readsLocal, dependency, Bool.true_or]⟩
    · obtain ⟨t, i, coordinate, dependency⟩ := value_load b v h
      exact ⟨t, i, coordinate, by simp only [Loc.readsLocal, dependency, Bool.or_true]⟩
termination_by sizeOf e

/-- Every indexed load emitted by the core value compiler has source provenance.
Unsupported core constructors remain vacuous here; this is not reverse coverage. -/
theorem value_load (b : Nat) {p : PrimTy} (e : Val C Γ p) {cell : Nat}
    (load : Instr.mload cell ∈ compileVal b e) :
    ∃ (t : LTy) (i : Idx Γ t), cell = cellOf b i ∧ e.readsLocal i.toNat = true := by
  match e with
  | .simple s => exact simple_load b s load
  | .read l =>
    have h : Instr.mload cell ∈ compileLoc b l := by
      simpa only [compileVal, List.mem_append, List.mem_cons, List.not_mem_nil,
        reduceCtorEq, or_self, or_false] using load
    exact location_load b l h
  | .binop op _ _ x y =>
    have h : Instr.mload cell ∈ compileVal b x ∨ Instr.mload cell ∈ compileVal b y := by
      cases op <;> simpa only [compileVal, List.mem_append, List.mem_cons,
        List.not_mem_nil, reduceCtorEq, false_or, or_false, tail_free] using load
    rcases h with h | h
    · obtain ⟨t, i, coordinate, dependency⟩ := value_load b x h
      exact ⟨t, i, coordinate, by simp only [Val.readsLocal, dependency, Bool.true_or]⟩
    · obtain ⟨t, i, coordinate, dependency⟩ := value_load b y h
      exact ⟨t, i, coordinate, by simp only [Val.readsLocal, dependency, Bool.or_true]⟩
  | .unop op _ _ x =>
    have h : Instr.mload cell ∈ compileVal b x := by
      cases op <;> simpa only [compileVal, negCode, assertTop, List.mem_append,
        List.mem_cons, List.not_mem_nil, reduceCtorEq, false_or, or_false] using load
    exact value_load b x h
  | .ternary c x y =>
    have h : (Instr.mload cell ∈ compileVal b c ∨ Instr.mload cell ∈ compileVal b x) ∨
        Instr.mload cell ∈ compileVal b y := by
      simpa only [compileVal, List.mem_append, List.mem_cons, List.not_mem_nil,
        reduceCtorEq, false_or, or_false] using load
    rcases h with (h | h) | h
    · obtain ⟨t, i, coordinate, dependency⟩ := value_load b c h
      exact ⟨t, i, coordinate, by simp only [Val.readsLocal, dependency, Bool.true_or]⟩
    · obtain ⟨t, i, coordinate, dependency⟩ := value_load b x h
      exact ⟨t, i, coordinate, by simp only [Val.readsLocal, dependency, Bool.or_true,
        Bool.true_or]⟩
    · obtain ⟨t, i, coordinate, dependency⟩ := value_load b y h
      exact ⟨t, i, coordinate, by simp only [Val.readsLocal, dependency, Bool.or_true]⟩
  | .len q _ =>
    have h : Instr.mload cell ∈ compileSPath b q := by
      simpa only [compileVal, List.mem_append, List.mem_cons, List.not_mem_nil,
        reduceCtorEq, or_self, or_false] using load
    exact path_load b q h
  | .readMem _ => exact (List.not_mem_nil load).elim
  | .mlen .. => exact (List.not_mem_nil load).elim
  | .modular .. => exact (List.not_mem_nil load).elim
  | .hash .. => exact (List.not_mem_nil load).elim
termination_by sizeOf e

end

/-- Each selected simple dependency is present in the actual emitted code. -/
theorem simple_emits (b : Nat) {p : PrimTy} (e : Simple C Γ p)
    {t : LTy} (i : Idx Γ t) (read : e.readsLocal i.toNat = true) :
    Instr.mload (cellOf b i) ∈ compileSimple b e := by
  cases e with
  | «local» j =>
    have position : j.toNat = i.toNat := by
      simpa only [Simple.readsLocal, beq_iff_eq] using read
    simp only [compileSimple, List.mem_cons, List.not_mem_nil, or_false,
      Instr.mload.injEq, cellOf, lvl, position]
  | lit => cases read
  | bool => cases read
  | env => cases read

mutual

/-- Reverse storage-path provenance uses the unchanged core admission test. -/
theorem path_emits (b : Nat) (F : Frag Γ) (free : Bool) {T : Ty}
    (e : SPath C Γ T) (accepted : spathIn F free e = true)
    {t : LTy} (i : Idx Γ t) (read : e.readsLocal i.toNat = true) :
    Instr.mload (cellOf b i) ∈ compileSPath b e := by
  match e with
  | .alias j =>
    have position : j.toNat = i.toNat := by
      simpa only [SPath.readsLocal, beq_iff_eq] using read
    simp only [compileSPath, List.mem_cons, List.not_mem_nil, or_false,
      Instr.mload.injEq, cellOf, lvl, position]
  | .loc l => exact location_emits b F free l accepted i read
termination_by sizeOf e

/-- Accepted storage paths emit both base and index dependencies. -/
theorem location_emits (b : Nat) (F : Frag Γ) (free : Bool) {T : Ty}
    (e : Loc C Γ T) (accepted : locIn F free e = true)
    {t : LTy} (i : Idx Γ t) (read : e.readsLocal i.toNat = true) :
    Instr.mload (cellOf b i) ∈ compileLoc b e := by
  match e with
  | .root _ _ => cases read
  | .field q _ _ =>
    have hq : spathIn F free q = true := (Bool.and_eq_true_iff.mp accepted).2
    exact List.mem_append_left _ (path_emits b F free q hq i read)
  | .index it q v =>
    have children : spathIn F free q = true ∧ valIn F v = true := by
      cases it with
      | map => exact ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).2,
          (Bool.and_eq_true_iff.mp accepted).2⟩
      | arr ar => cases ar <;> exact
          ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).2,
           (Bool.and_eq_true_iff.mp accepted).2⟩
    have member : Instr.mload (cellOf b i) ∈ compileSPath b q ++ compileVal b v := by
      rcases Bool.or_eq_true_iff.mp read with hq | hv
      · exact List.mem_append_left _ (path_emits b F free q children.1 i hq)
      · exact List.mem_append_right _ (value_emits b F v children.2 i hv)
    cases it with
    | map => exact List.mem_append_left _ member
    | arr ar => cases ar <;> exact List.mem_append_left _ (List.mem_append_left _ member)
termination_by sizeOf e

/-- Reverse coverage is stated on the original core fragment, not on its empty
fallback clauses. This leaves every compiler refusal and accepted domain intact. -/
theorem value_emits (b : Nat) (F : Frag Γ) {p : PrimTy} (e : Val C Γ p)
    (accepted : valIn F e = true) {t : LTy} (i : Idx Γ t)
    (read : e.readsLocal i.toNat = true) :
    Instr.mload (cellOf b i) ∈ compileVal b e := by
  match e with
  | .simple s => exact simple_emits b s i read
  | .read l => exact List.mem_append_left _ (location_emits b F false l accepted i read)
  | .binop op _ _ x y =>
    have hx : valIn F x = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).2
    have hy : valIn F y = true := (Bool.and_eq_true_iff.mp accepted).2
    have member : Instr.mload (cellOf b i) ∈ compileVal b x ∨
        Instr.mload (cellOf b i) ∈ compileVal b y := by
      rcases Bool.or_eq_true_iff.mp read with rx | ry
      · exact Or.inl (value_emits b F x hx i rx)
      · exact Or.inr (value_emits b F y hy i ry)
    cases op <;> simpa only [compileVal, List.mem_append, List.mem_cons,
      List.not_mem_nil, reduceCtorEq, false_or, or_false, tail_free] using member
  | .unop op _ _ x =>
    exact List.mem_append_left _ (value_emits b F x (Bool.and_eq_true_iff.mp accepted).2 i read)
  | .ternary c x y =>
    have hc : valIn F c = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).1
    have hx : valIn F x = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).2
    have hy : valIn F y = true := (Bool.and_eq_true_iff.mp accepted).2
    have member : (Instr.mload (cellOf b i) ∈ compileVal b c ∨
        Instr.mload (cellOf b i) ∈ compileVal b x) ∨
        Instr.mload (cellOf b i) ∈ compileVal b y := by
      rcases Bool.or_eq_true_iff.mp read with r | ry
      · rcases Bool.or_eq_true_iff.mp r with rc | rx
        · exact Or.inl (Or.inl (value_emits b F c hc i rc))
        · exact Or.inl (Or.inr (value_emits b F x hx i rx))
      · exact Or.inr (value_emits b F y hy i ry)
    simpa only [compileVal, List.mem_append, List.mem_cons, List.not_mem_nil,
      reduceCtorEq, false_or, or_false] using member
  | .len q _ => exact List.mem_append_left _ (path_emits b F false q accepted i read)
  | .readMem _ => cases accepted
  | .mlen .. => cases accepted
  | .modular .. => cases accepted
  | .hash .. => cases accepted
termination_by sizeOf e

end

/-- Exact indexed-load/source-dependency correspondence on the existing core
accepted fragment; dynamic heap loads are not classified as local cells. -/
theorem value_load_iff (b : Nat) (F : Frag Γ) {p : PrimTy} (e : Val C Γ p)
    (accepted : valIn F e = true) {t : LTy} (i : Idx Γ t) :
    Instr.mload (cellOf b i) ∈ compileVal b e ↔ e.readsLocal i.toNat = true := by
  constructor
  · intro load
    obtain ⟨u, j, coordinate, dependency⟩ := value_load b e load
    have position : i.toNat = j.toNat := (lvl_eq_iff b i j).mp coordinate
    simpa only [position] using dependency
  · exact value_emits b F e accepted i

/-- Compose actual compiler-load correspondence with source dependency soundness.
This changes only the source environment; it is not a runtime machine simulation. -/
theorem source_agrees (source : Solidity.State C Γ) (env : TEnv C source.H Γ)
    (b : Nat) (F : Frag Γ) {p : PrimTy} (e : Val C Γ p)
    (accepted : valIn F e = true)
    (agree : ∀ {t} (i : Idx Γ t), Instr.mload (cellOf b i) ∈ compileVal b e →
      env.get i = source.env.get i) :
    e.evalT { source with env := env } = e.evalT source :=
  ReadDependencies.value source env e fun i read => agree i (value_emits b F e accepted i read)

#print axioms simple_emits
#print axioms path_emits
#print axioms location_emits
#print axioms value_emits
#print axioms value_load_iff
#print axioms source_agrees

#print axioms simple_load
#print axioms path_load
#print axioms location_load
#print axioms value_load

end Solidity.Backend.Passes.Bytes.FullMachine.V2.CompiledReads
