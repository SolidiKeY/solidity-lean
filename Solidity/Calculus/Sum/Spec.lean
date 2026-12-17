import Solidity.Semantics.Run

/-! Storage predicates with mathematical (non-wrapping) bounded sums. -/
namespace Solidity.MappingSum

abbrev Word := PrimTy.uint.Denote
abbrev MapTy := Ty.ref (.mapping .uint (.prim .uint))

/-- A mapping declared at contract scope, e.g. `balanceOf`. -/
structure MapSlot (C : Contract) where
  name : Name
  typed : C.rootType name = some MapTy

variable {C : Contract}

def MapSlot.cell (m : MapSlot C) (k : Word) : SRef C (.prim .uint) :=
  ⟨m.name, m.typed, .key k .nil⟩

/-- At the roots and mapping keys used here the read always succeeds. -/
def readWord (s : Storage C) (p : SRef C (.prim .uint)) : Int :=
  match s.find p with
  | some (.prim v) => v.val
  | none => 0

/-- KeY's bounded sum on the half-open interval [0,n). -/
def bsum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => bsum f n + f n

def extend (f : Word → Int) (i : Nat) : Int :=
  if h : i < 2^256 then f ⟨i, PrimTy.inRange_uint_of_lt h⟩ else 0

/-- Mathematical sum of observations, independent of representation order. -/
def MapSlot.sum (m : MapSlot C) (s : Storage C) : Int :=
  bsum (extend fun k => readWord s (m.cell k)) (2^256)

/-- A sum equality atom interpreted on intrinsic storage. -/
def equals (m : MapSlot C) (p : SRef C (.prim .uint)) (s : Storage C) : Prop :=
  m.sum s = readWord s p

def conserved (hm : C.rootType "balanceOf" = some MapTy)
    (hp : C.rootType "totalSupply" = some (.prim .uint)) : Storage C → Prop :=
  equals ⟨"balanceOf", hm⟩ (.ofRoot "totalSupply" hp)

/-- Partial correctness over committed runs. Unlike `Spec.box`, this does
not assert panic freedom. Failed transactions commit no state change. -/
def Keeps {Γ Δ : Ctx} (I : Storage C → Prop) (P : Prog C Γ Δ) : Prop :=
  ∀ (σ : State C Γ) (o : Out C σ.H Δ), I σ.storage → Prog.run σ P = .ok o → I o.st.storage

end Solidity.MappingSum
