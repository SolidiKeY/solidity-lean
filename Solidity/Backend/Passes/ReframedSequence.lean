import Solidity.Backend.Passes.Frame
import Solidity.Backend.Passes.Divergence

/-! Frame-sensitive proof adapters over ACTUAL Compilation and Instr.
The prefix and suffix keep different reservation predicates. No frame/state/IR
representation changes; shrinking does not erase local or code capacity. -/
namespace Solidity.Backend.Passes
open Evm Evm.Compiler
variable {C : Contract} {b L beforeFrame afterFrame : Nat} {Γ Δ Ξ : Ctx}
  {F : Frag Γ} {P : Prog C Γ Δ} {Q : Prog C Δ Ξ}

/-- Full existing heap ownership survives a smaller reservation only if ALL
current locals fit. Heap bounds follow from the old separation, not a new map. -/
theorem memory_state_shrink {base : Nat → Fin W} {σ : State C Γ} {m : Machine}
    (h : Memory.StateRepr L b beforeFrame F σ base m)
    (smaller : afterFrame ≤ beforeFrame) (locals : b + Γ.length ≤ afterFrame) :
    Memory.StateRepr L b afterFrame F σ base m :=
  memory_frame h locals
    (fun r => Nat.le_trans smaller (h.heap.above r))
    (fun r => Nat.le_trans smaller (h.structs.above r))

/-- A physical boundary can reserve a DIFFERENT suffix frame. Both relations
retain their original frame, selected map, source and target successes. -/
def ReframedLink (left : Compilation b F P) (right : Compilation b left.frag Q)
    (L beforeFrame afterFrame : Nat) (base : Nat → Fin W)
    (σ : State C Γ) (m : Machine) : Prop :=
  ∀ (o : Solidity.Out C σ.H Δ) (mid : Machine) (selected : Nat → Fin W),
    P.run σ = .ok o → run left.code m = .ok mid 0 →
    MappedOutput left (L + Evm.Prog.pushes P) beforeFrame base σ m o.st mid selected →
    right.Input (L + Evm.Prog.pushes P) afterFrame selected o.st mid

theorem memoryCalls_shrinking_link (left : Memory.Calls.Program b F P)
    (pushFree : Evm.Prog.pushes P = 0) (right : Memory.CompiledProg b left.frag Q)
    {base : Nat → Fin W} {σ : State C Γ} {m : Machine}
    (smaller : afterFrame ≤ beforeFrame) (locals : b + Δ.length ≤ afterFrame)
    (codeRoom : b + Memory.frameNeedProg Q ≤ afterFrame)
    (noAlloc : Memory.hasAllocation Q = false) :
    ReframedLink (.memoryCalls left pushFree) (.memory right)
      L beforeFrame afterFrame base σ m := by
  intro o mid selected _ _ output
  exact ⟨memory_state_shrink output.1 smaller locals,codeRoom,
    .inl (Memory.allocationCostProg_zero Q noAlloc o.st)⟩

theorem compilation_reframed_shared
    (left : Compilation b F P) (right : Compilation b left.frag Q)
    {base : Nat → Fin W} {σ : State C Γ} {m : Machine}
    (hi : left.Input L beforeFrame base σ m) (empty : m.stack = [])
    (link : ReframedLink left right L beforeFrame afterFrame base σ m)
    (hp : Evm.Prog.pays P = false) (hq : Evm.Prog.pays Q = false)
    {o : Solidity.Out C σ.H Δ} (hs : P.run σ = .ok o)
    {u : Solidity.Out C o.st.H Ξ} (hu : Q.run o.st = .ok u) :
    ∃ (mb nb : Nat → Fin W) (mid final : Machine),
      (P.join Q).run σ = .ok ⟨u.st,o.ext.trans u.ext⟩ ∧
      mid.stack = [] ∧ final.stack = [] ∧ ∀ tail,
      left.Input L beforeFrame base σ {m with stack := tail} ∧
      run left.code {m with stack := tail} = .ok {mid with stack := tail} 0 ∧
      MappedOutput left (L + Evm.Prog.pushes P) beforeFrame base σ
        {m with stack := tail} o.st {mid with stack := tail} mb ∧
      right.Input (L + Evm.Prog.pushes P) afterFrame mb o.st {mid with stack := tail} ∧
      run right.code {mid with stack := tail} = .ok {final with stack := tail} 0 ∧
      MappedOutput right ((L + Evm.Prog.pushes P) + Evm.Prog.pushes Q)
        afterFrame mb o.st {mid with stack := tail} u.st {final with stack := tail} nb ∧
      run (left.code ++ right.code) {m with stack := tail} =
        .ok {final with stack := tail} 0 := by
  obtain ⟨mid, hm, sm, ml⟩ := compilation_success left hi hp hs
  obtain ⟨mb, ml⟩ := (mapped_output_iff left _ _ _ _ _ _ _).mp ml
  have ir := link o mid mb hs hm ml
  obtain ⟨final, hf, sf, mr⟩ := compilation_success right ir hq hu
  obtain ⟨nb, mr⟩ := (mapped_output_iff right _ _ _ _ _ _ _).mp mr
  have sm' : mid.stack = [] := sm.trans empty
  have sf' : final.stack = [] := sf.trans sm'
  refine ⟨mb,nb,mid,final,?_,sm',sf',?_⟩
  · rw [DeferredSource.join_run]
    simp only [TRun.seq,hs,hu,Except.map]
  · intro tail
    have transport (code : List Instr) (x y : Machine)
        (hx : x.stack = []) (hy : y.stack = []) (h : run code x = .ok y 0) :
        run code {x with stack := tail} = .ok {y with stack := tail} 0 := by
      have htail := run_tail code x tail (by rw [h]; intro bad; cases bad)
      simpa only [h,appendOut,appendTail,hx,hy,List.nil_append] using htail
    have hleft := transport left.code m mid empty sm' hm
    have hright := transport right.code mid final sm' sf' hf
    exact ⟨compilation_input_stack left hi tail,hleft,
      mapped_output_stack left ml tail tail,compilation_input_stack right ir tail,hright,
      mapped_output_stack right mr tail tail,by rw [run_append_ok hleft];exact hright⟩

end Solidity.Backend.Passes
