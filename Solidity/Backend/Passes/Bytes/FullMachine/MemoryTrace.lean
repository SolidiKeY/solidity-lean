import Solidity.Backend.Passes.Bytes.FullMachine.Overlap
import Solidity.Backend.Passes.Bytes.FullMachine.RawRun

/-! Fetched byte traces compose the existing memory/hash/environment list run.
Arbitrary surrounding bytes and exact failure are retained; this is raw trace
agreement, not a gas/stack-cap or source/compiler acceptance assertion. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

/-- Existing memory-component instructions plus the proved scalar overlap. -/
def MemoryFamily (i : Instr) : Prop :=
  component i = .memory ∨ Environment.cryptoInstruction i = true

theorem effect_memory_family (code : List UInt8) (i : Instr) (s : State)
    (family : MemoryFamily i) :
    effect code i s = (memoryStep i s).map (fun t => (t, none)) := by
  rcases family with kind | crypto
  · simp only [effect, kind]
  · exact effect_crypto code i s crypto

theorem memoryStep_pc (i : Instr) (s t : State) (actual : memoryStep i s = some t) :
    t.pc = s.pc + i.size := by
  change (transport (Environment.LoadV2.step s.frame i) s.data).map (s.withData i.size) = some t at actual
  obtain ⟨data, _, reached⟩ := Option.map_eq_some_iff.mp actual
  rw [← reached]
  rfl

theorem memoryRun_nil (s : State) : memoryRun [] s = some s := by
  simp only [memoryRun, liftData, transport, Environment.LoadV2.run, Option.map_some,
    NumericSlice.of_to, size, List.map_nil, List.sum_nil, State.withData, Nat.add_zero]

/-- The whole instruction-list computation equals actual fetched byte execution,
including refusal and the full reached state, in arbitrary byte context. -/
theorem memory_bytes_run (p : Program) (before after : List UInt8) (s : State)
    (family : ∀ i ∈ p, MemoryFamily i) (pc : s.pc = before.length) :
    advance p.length (before ++ (encode p ++ after)) s =
      (memoryRun p s).map (fun t => (t, none)) := by
  induction p generalizing before s with
  | nil => rw [memoryRun_nil]; rfl
  | cons i p ih =>
      have firstFamily : MemoryFamily i := family i List.mem_cons_self
      have fetched : Creation.fetch ((before ++ (encode (i :: p) ++ after)).drop s.pc) =
          some (i, encode p ++ after) := by
        rw [pc]
        simpa only [encode_cons, List.append_assoc] using LabelExec.fetch_prefix before i (encode p ++ after)
      have first : step (before ++ (encode (i :: p) ++ after)) s =
          (memoryStep i s).map (fun t => (t, none)) := by
        rw [step_fetch _ s i _ fetched]
        exact effect_memory_family _ i s firstFamily
      simp only [List.length_cons, advance, runFor, first, memoryRun_cons]
      cases actual : memoryStep i s with
      | none => simp only [actual, Option.map_none, Option.bind_none]
      | some t =>
          simp only [actual, Option.map_some, Option.bind_some, resume]
          have nextPC : t.pc = (before ++ i.encode).length := by
            rw [memoryStep_pc i s t actual, pc, List.length_append, Instr.length_encode]
          have remaining := ih (before ++ i.encode) t
            (fun j member => family j (List.mem_cons_of_mem i member)) nextPC
          simpa only [advance, encode_cons, List.append_assoc] using remaining

/-- Bidirectional agreement with the original byte-memory run, without projection. -/
theorem memory_bytes_some_iff (p : Program) (before after : List UInt8) (s : State)
    (t : NumericSlice) (family : ∀ i ∈ p, MemoryFamily i) (pc : s.pc = before.length) :
    advance p.length (before ++ (encode p ++ after)) s =
        some (s.withData (size p) t, none) ↔
      Environment.LoadV2.run s.frame p s.data.toEnvironment = some t.toEnvironment := by
  rw [memory_bytes_run p before after s family pc, ← memoryRun_iff p s t]
  cases memoryRun p s <;> simp

theorem memory_bytes_none_iff (p : Program) (before after : List UInt8) (s : State)
    (family : ∀ i ∈ p, MemoryFamily i) (pc : s.pc = before.length) :
    advance p.length (before ++ (encode p ++ after)) s = none ↔
      Environment.LoadV2.run s.frame p s.data.toEnvironment = none := by
  rw [memory_bytes_run p before after s family pc, Option.map_eq_none_iff, memoryRun_none_iff]

/-- Successful original steps establish family membership; it is not assumed. -/
theorem environment_step_family (frame : Environment.Frame) (i : Instr)
    (s t : Environment.Slice) (actual : Environment.LoadV2.step frame i s = some t) :
    MemoryFamily i := by
  cases i with
  | push width imm => exact .inr rfl
  | op opcode =>
      cases opcode <;> first | exact .inl rfl | exact .inr rfl | cases actual

theorem environment_run_family (frame : Environment.Frame) (p : Program)
    (s t : Environment.Slice) (actual : Environment.LoadV2.run frame p s = some t) :
    ∀ i ∈ p, MemoryFamily i := by
  induction p generalizing s with
  | nil => intro i member; cases member
  | cons i p ih =>
      cases first : Environment.LoadV2.step frame i s with
      | none => simp only [Environment.LoadV2.run, first, Option.bind_none, reduceCtorEq] at actual
      | some u =>
          have rest : Environment.LoadV2.run frame p u = some t := by
            simpa only [Environment.LoadV2.run, first, Option.bind_some] using actual
          intro j member
          cases member with
          | head => exact environment_step_family frame i s u first
          | tail _ member => exact ih u rest j member

/-- Existing memory-run success supplies its own coverage, with no extra family premise. -/
theorem memory_bytes_of_run (p : Program) (before after : List UInt8) (s : State)
    (t : NumericSlice) (pc : s.pc = before.length)
    (actual : Environment.LoadV2.run s.frame p s.data.toEnvironment = some t.toEnvironment) :
    advance p.length (before ++ (encode p ++ after)) s =
      some (s.withData (size p) t, none) :=
  (memory_bytes_some_iff p before after s t
    (environment_run_family s.frame p s.data.toEnvironment t.toEnvironment actual) pc).mpr actual

#print axioms effect_memory_family
#print axioms memoryStep_pc
#print axioms memoryRun_nil
#print axioms memory_bytes_run
#print axioms memory_bytes_some_iff
#print axioms memory_bytes_none_iff
#print axioms environment_step_family
#print axioms environment_run_family
#print axioms memory_bytes_of_run

end Solidity.Backend.Passes.Bytes.FullMachine.V2
