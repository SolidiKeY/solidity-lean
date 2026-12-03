import Solidity.Source.WellTyped

namespace Solidity.Source.Preservation
open EM
variable {E : Env} {Γ Δ : RCtx} {α : Type}

theorem relocalize {H : HeapTy} {l : Locals E.layout Γ} {s : St E}
    (h : MemOK E H (l, s)) (l' : Locals E.layout Δ)
    (hl : LocalsOK E s.heap.ty l') : MemOK E H (l', s) :=
  ⟨⟨h.1.1, hl⟩, h.2⟩

theorem sub_locals (l : Locals E.layout Γ) (s : St E)
    (l' : Locals E.layout Δ) (m : EM E Δ α) :
    ((sub l' m : EM E Γ (α × Locals E.layout Δ)).run (l, s)).2.1 = l := by
  simp only [EM.sub, ExceptT.run, ExceptT.mk]
  split <;> rfl

example {E : Env} {Γ Δ : RCtx} {α : Type} (l : Locals E.layout Γ) (s : St E)
    (l' : Locals E.layout Δ) (m : EM E Δ α) :
    ((sub l' m : EM E Γ (α × Locals E.layout Δ)).run (l,s)).2.2 = (m.run (l',s)).2.2 := by
  simp only [EM.sub, ExceptT.run, ExceptT.mk]
  split <;> rename_i reached <;> exact (congrArg (fun result => result.2.2) reached).symm

theorem sub_mem {H : HeapTy} (l' : Locals E.layout Δ) (m : EM E Δ α)
    (hm : ∀ H', Hoare (MemOK E H') m (fun _ y => MemOK E H' y)
      (fun _ y => MemOK E H' y)) :
    Hoare (fun y => MemOK E H y ∧ LocalsOK E y.2.heap.ty l')
      (sub l' m : EM E Γ (α × Locals E.layout Δ))
      (fun _ y => MemOK E H y) (fun _ y => MemOK E H y) := by
  refine Hoare.sub' ?_
  intro l ⟨ly, s⟩ ⟨hly, ho, hi⟩
  change ly = l' at hly
  have finish (y : EMState E Δ) (h : MemOK E s.heap.ty y) : MemOK E H (l, y.2) :=
    relocalize (h.weaken ho.le) l (LocalsOK.mono h.le l ho.1.2)
  exact Hoare.conseq (hm s.heap.ty) (fun _ h => h)
    (fun _ y h => finish y h) (fun _ y h => finish y h)
    (ly, s) (relocalize ho.self ly (hly.symm ▸ hi))

#print axioms sub_mem
#print axioms sub_locals
end Solidity.Source.Preservation
