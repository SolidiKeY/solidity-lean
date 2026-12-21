import Solidity.Backend.Passes.Bytes.FullMachine.CompiledReads
import Solidity.Evm.MemoryCompile
import Solidity.Evm.MemoryObjectValues

/-!
# Indexed local reads of the existing memory compilers

Both certificate families retain their original admission rules. These proofs
identify syntactically emitted indexed loads, including untaken branches.
Dynamic `mloadAt` accesses are distinct; no heap footprint, physical layout,
or full-machine execution agreement is inferred from this correspondence.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.MemoryReads
open Evm Memory
variable {C : Contract} {Γ : Ctx}

private theorem local_load (b : Nat) {t u : LTy} (i : Idx Γ t) (j : Idx Γ u) :
    Instr.mload (cellOf b i) ∈ [.mload (cellOf b j)] ↔ (j.toNat == i.toNat) = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Instr.mload.injEq,
    lvl_eq_iff, beq_iff_eq]
  exact eq_comm

private theorem array_free (cell : Nat) : Instr.mload cell ∉ readArrayStackCode := by
  simp only [readArrayStackCode, arrayAddrStackCode, assertTop, List.mem_append,
    List.mem_cons, List.not_mem_nil, reduceCtorEq, false_or, not_false_eq_true]

private theorem field_free (cell offset : Nat) : Instr.mload cell ∉ readFieldCode offset := by
  simp only [readFieldCode, fieldAddrCode, List.mem_append, List.mem_cons,
    List.not_mem_nil, reduceCtorEq, false_or, not_false_eq_true]

private theorem binary_load (cell : Nat) (p : PrimTy) (op : BinOp) (left right : List Instr) :
    Instr.mload cell ∈ binaryCode p op left right ↔
      Instr.mload cell ∈ left ∨ Instr.mload cell ∈ right := by
  cases op <;> simp only [binaryCode, List.mem_append, List.mem_cons, List.not_mem_nil,
    reduceCtorEq, false_or, or_false, CompiledReads.tail_load_free]

private theorem unary_load (cell : Nat) (op : UnOp) (code : List Instr) :
    Instr.mload cell ∈ unaryCode op code ↔ Instr.mload cell ∈ code := by
  cases op <;> simp only [unaryCode, negCode, assertTop, List.mem_append, List.mem_cons,
    List.not_mem_nil, reduceCtorEq, false_or, or_false]

private theorem conditional_load (cell : Nat) (cond left right : List Instr) :
    Instr.mload cell ∈ conditionalCode cond left right ↔
      (Instr.mload cell ∈ cond ∨ Instr.mload cell ∈ left) ∨ Instr.mload cell ∈ right := by
  simp only [conditionalCode, List.mem_append, List.mem_cons, List.not_mem_nil,
    reduceCtorEq, false_or, or_false]

/-- The original pointer certificate reads precisely its source pointer locals. -/
theorem pointer {b : Nat} {R : RefTy} {e : MPath C Γ (.ref R)} {code : List Instr}
    (cert : Memory.PtrFrag b e code) {t : LTy} (i : Idx Γ t) :
    Instr.mload (cellOf b i) ∈ code ↔ e.readsLocal i.toNat = true := by
  induction cert with
  | «local» src hm => exact local_load b i src
  | field src hf code hs ih =>
    simpa only [List.mem_append, field_free, or_false, MPath.readsLocal, MLoc.readsLocal] using ih

/-- Recursive memory expressions retain exact indexed local dependencies. -/
theorem value {b : Nat} {F : Frag Γ} {p : PrimTy} {e : Val C Γ p} {code : List Instr}
    (cert : Memory.ValFrag b F e code) {t : LTy} (i : Idx Γ t) :
    Instr.mload (cellOf b i) ∈ code ↔ e.readsLocal i.toNat = true := by
  induction cert with
  | core e he => exact CompiledReads.value_load_iff b F e he i
  | read src hm idx index hi ih =>
    simp only [readLocalValueCode, List.mem_append, array_free, or_false,
      local_load, ih, Val.readsLocal, MLoc.readsLocal, MPath.readsLocal, Bool.or_eq_true_iff]
  | length src hm =>
    simpa only [lengthLocalCode, List.mem_cons, List.not_mem_nil, reduceCtorEq,
      false_or, or_false, Val.readsLocal, MPath.readsLocal] using local_load b i src
  | field src hm hf =>
    simp only [readLocalFieldCode, List.mem_append, field_free, or_false,
      local_load, Val.readsLocal, MLoc.readsLocal, MPath.readsLocal]
  | pathRead src ptr hp idx index hi ih =>
    simp only [List.mem_append, array_free, or_false, pointer hp i, ih,
      Val.readsLocal, MLoc.readsLocal, Bool.or_eq_true_iff]
  | pathLength src ptr hp =>
    simpa only [List.mem_append, List.mem_cons, List.not_mem_nil, reduceCtorEq,
      or_self, or_false, Val.readsLocal] using pointer hp i
  | pathField src hf ptr hp =>
    simpa only [List.mem_append, field_free, or_false, Val.readsLocal,
      MLoc.readsLocal] using pointer hp i
  | binary op hop hacc x y left right hx hy ihx ihy =>
    simp only [binary_load, ihx, ihy, Val.readsLocal, Bool.or_eq_true_iff]
  | unary op hop hacc x code hx ih =>
    simpa only [unary_load, Val.readsLocal] using ih
  | conditional c x y cond left right hc hx hy ihc ihx ihy =>
    simp only [conditional_load, ihc, ihx, ihy, Val.readsLocal, Bool.or_eq_true_iff]

/-- Compose the actual memory-certificate code with full source evaluation. -/
theorem source_agrees (source : Solidity.State C Γ) (env : TEnv C source.H Γ)
    {b : Nat} {F : Frag Γ} {p : PrimTy} {e : Val C Γ p} {code : List Instr}
    (cert : Memory.ValFrag b F e code)
    (agree : ∀ {t} (i : Idx Γ t), Instr.mload (cellOf b i) ∈ code →
      env.get i = source.env.get i) :
    e.evalT {source with env := env} = e.evalT source :=
  ReadDependencies.value source env e fun i read => agree i ((value cert i).mpr read)

private theorem object_array_free (cell : Nat) {A : RefTy} {E : Ty} (a : ArrTy A E) :
    Instr.mload cell ∉ Objects.readCode a := by
  cases a with
  | dyn => exact array_free cell
  | fixed =>
    unfold Objects.readCode Objects.addressCode Objects.fixedAddrCode
    dsimp only
    split <;> simp only [assertTop, List.mem_append, List.mem_cons, List.not_mem_nil,
      reduceCtorEq, false_or, not_false_eq_true]

/-- Object pointers additionally admit array-element reference paths, with the
original core admission condition on their index expressions. -/
theorem object_pointer {b : Nat} {F : Frag Γ} {R : RefTy}
    {e : MPath C Γ (.ref R)} {code : List Instr}
    (cert : Objects.PtrFrag b F e code) {t : LTy} (i : Idx Γ t) :
    Instr.mload (cellOf b i) ∈ code ↔ e.readsLocal i.toNat = true := by
  induction cert with
  | «local» src hm => exact local_load b i src
  | field src hf code hs ih =>
    simpa only [List.mem_append, field_free, or_false, MPath.readsLocal, MLoc.readsLocal] using ih
  | index a src ptr hs idx hi ih =>
    simp only [List.mem_append, object_array_free, or_false, ih,
      CompiledReads.value_load_iff b F idx hi i, MPath.readsLocal, MLoc.readsLocal,
      Bool.or_eq_true_iff]

/-- The object compiler keeps its distinct accepted index domain and both array
layouts; this does not assert that every source expression has a certificate. -/
theorem object_value {b : Nat} {F : Frag Γ} {p : PrimTy} {e : Val C Γ p} {code : List Instr}
    (cert : Objects.ValFrag b F e code) {t : LTy} (i : Idx Γ t) :
    Instr.mload (cellOf b i) ∈ code ↔ e.readsLocal i.toNat = true := by
  induction cert with
  | core e he => exact CompiledReads.value_load_iff b F e he i
  | read a src ptr hp idx hi =>
    simp only [List.mem_append, object_array_free, or_false, object_pointer hp i,
      CompiledReads.value_load_iff b F idx hi i, Val.readsLocal, MLoc.readsLocal,
      Bool.or_eq_true_iff]
  | field src hf ptr hp =>
    simpa only [List.mem_append, field_free, or_false, Val.readsLocal,
      MLoc.readsLocal] using object_pointer hp i
  | length src ptr hp =>
    simpa only [List.mem_append, List.mem_cons, List.not_mem_nil, reduceCtorEq,
      or_self, or_false, Val.readsLocal] using object_pointer hp i
  | binary op hop hacc x y left right hx hy ihx ihy =>
    simp only [binary_load, ihx, ihy, Val.readsLocal, Bool.or_eq_true_iff]
  | unary op hop hacc x code hx ih =>
    simpa only [unary_load, Val.readsLocal] using ih
  | conditional c x y cond left right hc hx hy ihc ihx ihy =>
    simp only [conditional_load, ihc, ihx, ihy, Val.readsLocal, Bool.or_eq_true_iff]

/-- Agreement on actual object-compiler indexed loads preserves source results. -/
theorem object_source_agrees (source : Solidity.State C Γ) (env : TEnv C source.H Γ)
    {b : Nat} {F : Frag Γ} {p : PrimTy} {e : Val C Γ p} {code : List Instr}
    (cert : Objects.ValFrag b F e code)
    (agree : ∀ {t} (i : Idx Γ t), Instr.mload (cellOf b i) ∈ code →
      env.get i = source.env.get i) :
    e.evalT {source with env := env} = e.evalT source :=
  ReadDependencies.value source env e fun i read => agree i ((object_value cert i).mpr read)

/-- Pointer code cannot introduce indexed cells outside the source context. -/
theorem pointer_cell {b : Nat} {R : RefTy} {e : MPath C Γ (.ref R)} {code : List Instr}
    (cert : Memory.PtrFrag b e code) {cell : Nat} (load : Instr.mload cell ∈ code) :
    ∃ (t : LTy) (i : Idx Γ t), cell = cellOf b i := by
  induction cert with
  | «local» src hm =>
    exact ⟨_, src, by simpa only [List.mem_cons, List.not_mem_nil, or_false,
      Instr.mload.injEq] using load⟩
  | field src hf code hs ih =>
    exact ih (by simpa only [List.mem_append, field_free, or_false] using load)

/-- Every indexed load emitted by a memory value names an original local. -/
theorem value_cell {b : Nat} {F : Frag Γ} {p : PrimTy} {e : Val C Γ p} {code : List Instr}
    (cert : Memory.ValFrag b F e code) {cell : Nat} (load : Instr.mload cell ∈ code) :
    ∃ (t : LTy) (i : Idx Γ t), cell = cellOf b i := by
  induction cert with
  | core e he =>
    obtain ⟨t, i, coordinate, _⟩ := CompiledReads.value_load b e load
    exact ⟨t, i, coordinate⟩
  | read src hm idx index hi ih =>
    simp only [readLocalValueCode, List.mem_append, array_free, or_false,
      List.mem_cons, List.not_mem_nil, Instr.mload.injEq] at load
    rcases load with load | load
    · exact ⟨_, src, load⟩
    · exact ih load
  | length src hm =>
    exact ⟨_, src, by simpa only [lengthLocalCode, List.mem_cons,
      List.not_mem_nil, reduceCtorEq, false_or, or_false, Instr.mload.injEq] using load⟩
  | field src hm hf =>
    exact ⟨_, src, by simpa only [readLocalFieldCode, List.mem_append, field_free,
      List.mem_cons, List.not_mem_nil, or_false, Instr.mload.injEq] using load⟩
  | pathRead src ptr hp idx index hi ih =>
    rcases (by simpa only [List.mem_append, array_free, or_false] using load :
      Instr.mload cell ∈ ptr ∨ Instr.mload cell ∈ index) with h | h
    · exact pointer_cell hp h
    · exact ih h
  | pathLength src ptr hp =>
    exact pointer_cell hp (by simpa only [List.mem_append, List.mem_cons,
      List.not_mem_nil, reduceCtorEq, or_self, or_false] using load)
  | pathField src hf ptr hp =>
    exact pointer_cell hp (by simpa only [List.mem_append, field_free, or_false] using load)
  | binary op hop hacc x y left right hx hy ihx ihy =>
    exact ((binary_load cell _ op left right).mp load).elim ihx ihy
  | unary op hop hacc x code hx ih => exact ih ((unary_load cell op code).mp load)
  | conditional c x y cond left right hc hx hy ihc ihx ihy =>
    exact ((conditional_load cell cond left right).mp load).elim (fun h => h.elim ihc ihx) ihy

/-- Object pointer indexing likewise introduces no alien indexed local cell. -/
theorem object_pointer_cell {b : Nat} {F : Frag Γ} {R : RefTy}
    {e : MPath C Γ (.ref R)} {code : List Instr}
    (cert : Objects.PtrFrag b F e code) {cell : Nat} (load : Instr.mload cell ∈ code) :
    ∃ (t : LTy) (i : Idx Γ t), cell = cellOf b i := by
  induction cert with
  | «local» src hm =>
    exact ⟨_, src, by simpa only [List.mem_cons, List.not_mem_nil, or_false,
      Instr.mload.injEq] using load⟩
  | field src hf code hs ih =>
    exact ih (by simpa only [List.mem_append, field_free, or_false] using load)
  | index a src ptr hs idx hi ih =>
    rcases (by simpa only [List.mem_append, object_array_free, or_false] using load :
      Instr.mload cell ∈ ptr ∨ Instr.mload cell ∈ Evm.compileVal b idx) with h | h
    · exact ih h
    · obtain ⟨t, i, coordinate, _⟩ := CompiledReads.value_load b idx h
      exact ⟨t, i, coordinate⟩

/-- Both object array layouts preserve indexed local-load provenance. -/
theorem object_value_cell {b : Nat} {F : Frag Γ} {p : PrimTy}
    {e : Val C Γ p} {code : List Instr} (cert : Objects.ValFrag b F e code)
    {cell : Nat} (load : Instr.mload cell ∈ code) :
    ∃ (t : LTy) (i : Idx Γ t), cell = cellOf b i := by
  induction cert with
  | core e he =>
    obtain ⟨t, i, coordinate, _⟩ := CompiledReads.value_load b e load
    exact ⟨t, i, coordinate⟩
  | read a src ptr hp idx hi =>
    rcases (by simpa only [List.mem_append, object_array_free, or_false] using load :
      Instr.mload cell ∈ ptr ∨ Instr.mload cell ∈ Evm.compileVal b idx) with h | h
    · exact object_pointer_cell hp h
    · obtain ⟨t, i, coordinate, _⟩ := CompiledReads.value_load b idx h
      exact ⟨t, i, coordinate⟩
  | field src hf ptr hp =>
    exact object_pointer_cell hp (by simpa only [List.mem_append, field_free, or_false] using load)
  | length src ptr hp =>
    exact object_pointer_cell hp (by simpa only [List.mem_append, List.mem_cons,
      List.not_mem_nil, reduceCtorEq, or_self, or_false] using load)
  | binary op hop hacc x y left right hx hy ihx ihy =>
    exact ((binary_load cell _ op left right).mp load).elim ihx ihy
  | unary op hop hacc x code hx ih => exact ih ((unary_load cell op code).mp load)
  | conditional c x y cond left right hc hx hy ihc ihx ihy =>
    exact ((conditional_load cell cond left right).mp load).elim (fun h => h.elim ihc ihx) ihy

/-- Complete static indexed-load provenance, including arbitrary candidate cells. -/
theorem value_load_iff {b : Nat} {F : Frag Γ} {p : PrimTy} {e : Val C Γ p} {code : List Instr}
    (cert : Memory.ValFrag b F e code) (cell : Nat) :
    Instr.mload cell ∈ code ↔
      ∃ (t : LTy) (i : Idx Γ t), cell = cellOf b i ∧ e.readsLocal i.toNat = true := by
  constructor
  · intro load
    obtain ⟨t, i, rfl⟩ := value_cell cert load
    exact ⟨t, i, rfl, (value cert i).mp load⟩
  · rintro ⟨t, i, rfl, read⟩
    exact (value cert i).mpr read

/-- Complete static indexed-load provenance for the object compiler certificates. -/
theorem object_value_load_iff {b : Nat} {F : Frag Γ} {p : PrimTy}
    {e : Val C Γ p} {code : List Instr} (cert : Objects.ValFrag b F e code) (cell : Nat) :
    Instr.mload cell ∈ code ↔
      ∃ (t : LTy) (i : Idx Γ t), cell = cellOf b i ∧ e.readsLocal i.toNat = true := by
  constructor
  · intro load
    obtain ⟨t, i, rfl⟩ := object_value_cell cert load
    exact ⟨t, i, rfl, (object_value cert i).mp load⟩
  · rintro ⟨t, i, rfl, read⟩
    exact (object_value cert i).mpr read

#print axioms pointer_cell
#print axioms value_cell
#print axioms object_pointer_cell
#print axioms object_value_cell
#print axioms value_load_iff
#print axioms object_value_load_iff

#print axioms object_pointer
#print axioms object_value
#print axioms object_source_agrees

#print axioms pointer
#print axioms value
#print axioms source_agrees
end Solidity.Backend.Passes.Bytes.FullMachine.V2.MemoryReads
