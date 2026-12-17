import Solidity.Semantics.Run

namespace Solidity.MappingSum
abbrev Word := PrimTy.uint.Denote
abbrev MapTy := Ty.ref (.mapping .uint (.prim .uint))
structure MapSlot (C : Contract) where
  name : Name
  typed : C.rootType name = some MapTy
variable {C : Contract}
def MapSlot.cell (m : MapSlot C) (k : Word) : SRef C (.prim .uint) := ⟨m.name, m.typed, .key k .nil⟩
def readWord (s : Storage C) (p : SRef C (.prim .uint)) : Int :=
  match s.find p with | some (.prim v) => v.val | none => 0
/-- KeY-style mathematical sum on [0,n), extended by zero outside the word domain. -/
def bsum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => bsum f n + f n
def extend (f : Word → Int) (i : Nat) : Int :=
  if h : i < 2^256 then f ⟨i, PrimTy.inRange_uint_of_lt h⟩ else 0
def MapSlot.sum (m : MapSlot C) (s : Storage C) : Int :=
  bsum (extend fun k => readWord s (m.cell k)) (2^256)
def equals (m : MapSlot C) (p : SRef C (.prim .uint)) (s : Storage C) := m.sum s = readWord s p
def conserved (hm : C.rootType "balanceOf" = some MapTy)
    (hp : C.rootType "totalSupply" = some (.prim .uint)) : Storage C → Prop :=
  equals ⟨"balanceOf", hm⟩ (.ofRoot "totalSupply" hp)
/-- Preservation on committed calls. Panic freedom is a separate Spec.box obligation. -/
def Keeps {Γ Δ : Ctx} (I : Storage C → Prop) (P : Prog C Γ Δ) : Prop :=
  ∀ (σ : State C Γ) (o : Out C σ.H Δ), I σ.storage → Prog.run σ P = .ok o → I o.st.storage
end Solidity.MappingSum
