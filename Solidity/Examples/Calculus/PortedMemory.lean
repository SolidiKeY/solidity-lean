import Solidity.Calculus.PortedMemory.Delab
import Solidity.Calculus.ChainKit
import Solidity.Calculus.Surface

/-!
# The ported memory taclets: their lines, and one derivation each

`Calculus/PortedMemory.lean` states solkey's memory capture taclets that the
strategy does not fire.  Here each line is printed back
(`Calculus/PortedMemory/Delab.lean`), and each rule is used once: a
statement's line leads to (`Fml.Leads`, a line holds where the next does)
the line with the taclet's `\replacewith` in its place, for any modality
`m` and postcondition `φ`.  The fresh local is the rule's, at the index 1.
-/

namespace Solidity.Examples.Calculus.PortedMemory

open scoped Scoped

/-! ## The lines -/

/--
info: @PortedMemoryTaclet.memoryFieldRead_unfold_rightSndResult : ∀ {C : Contract} {k : Nat} {m : Modality} {Γ : Ctx}
  {x : PrimTy} {nlhs : Loc C Γ (Ty.prim x)} {x_1 : Name} {mv : Idx Γ (LTy.mem (RefTy.struct x_1))}
  {hmv : (Ty.ref (RefTy.struct x_1)).mapFree = true} {fld : Name},
  dl[PortedMemoryTaclet C k]{ ⟨[ nlhs = mv.fld; ]⟩ ⇝ ⟨[ T se = mv.fld; nlhs = se; ]⟩ }
-/
#guard_msgs in #check @PortedMemoryTaclet.memoryFieldRead_unfold_rightSndResult

/--
info: @PortedMemoryTaclet.memoryFieldRead_unfold_rightSndResultMemory : ∀ {C : Contract} {k : Nat} {m : Modality} {Γ : Ctx}
  {x : PrimTy} {mloc : MLoc C Γ (Ty.prim x)} {x_1 : Name} {mv : Idx Γ (LTy.mem (RefTy.struct x_1))}
  {hmv : (Ty.ref (RefTy.struct x_1)).mapFree = true} {fld : Name},
  dl[PortedMemoryTaclet C k]{ ⟨[ mloc = mv.fld; ]⟩ ⇝ ⟨[ T se = mv.fld; mloc = se; ]⟩ }
-/
#guard_msgs in #check @PortedMemoryTaclet.memoryFieldRead_unfold_rightSndResultMemory

/--
info: @PortedMemoryTaclet.memoryIndexRead_unfold_rightSndResult : ∀ {C : Contract} {k : Nat} {m : Modality} {Γ : Ctx}
  {x : PrimTy} {nlhs : Loc C Γ (Ty.prim x)} {x_1 : RefTy} {mk : ArrTy x_1 (Ty.prim x)} {mv : Idx Γ (LTy.mem x_1)}
  {hmv : (Ty.ref x_1).mapFree = true} {ie : Simple C Γ PrimTy.uint},
  dl[PortedMemoryTaclet C k]{ ⟨[ nlhs = mv[ie]; ]⟩ ⇝ ⟨[ T se = mv[ie]; nlhs = se; ]⟩ }
-/
#guard_msgs in #check @PortedMemoryTaclet.memoryIndexRead_unfold_rightSndResult

/--
info: @PortedMemoryTaclet.memoryIndexRead_unfold_rightSndResultMemory : ∀ {C : Contract} {k : Nat} {m : Modality} {Γ : Ctx}
  {x : PrimTy} {mloc : MLoc C Γ (Ty.prim x)} {x_1 : RefTy} {mk : ArrTy x_1 (Ty.prim x)} {mv : Idx Γ (LTy.mem x_1)}
  {hmv : (Ty.ref x_1).mapFree = true} {ie : Simple C Γ PrimTy.uint},
  dl[PortedMemoryTaclet C k]{ ⟨[ mloc = mv[ie]; ]⟩ ⇝ ⟨[ T se = mv[ie]; mloc = se; ]⟩ }
-/
#guard_msgs in #check @PortedMemoryTaclet.memoryIndexRead_unfold_rightSndResultMemory

/--
info: @PortedMemoryTaclet.memoryFieldWriteCaptureSrc : ∀ {C : Contract} {k : Nat} {m : Modality} {Γ : Ctx} {x : Name}
  {mv₁ : Idx Γ (LTy.mem (RefTy.struct x))} {hmv₁ : (Ty.ref (RefTy.struct x)).mapFree = true} {fld : Name} {x_1 : RefTy}
  {nmp : MPath C Γ (Ty.ref x_1)},
  dl[PortedMemoryTaclet C k]{ ⟨[ mv₁.fld = nmp; ]⟩ ⇝ ⟨[ T memory mv = nmp; mv₁.fld = mv; ]⟩ }
-/
#guard_msgs in #check @PortedMemoryTaclet.memoryFieldWriteCaptureSrc

/--
info: @PortedMemoryTaclet.memoryIndexWriteMemRefRhsCapture : ∀ {C : Contract} {k : Nat} {m : Modality} {Γ : Ctx}
  {x x_1 : RefTy} {mk : ArrTy x (Ty.ref x_1)} {mv₁ : Idx Γ (LTy.mem x)} {hmv₁ : (Ty.ref x).mapFree = true}
  {ie : Simple C Γ PrimTy.uint} {nmp : MPath C Γ (Ty.ref x_1)},
  dl[PortedMemoryTaclet C k]{ ⟨[ mv₁[ie] = nmp; ]⟩ ⇝ ⟨[ T memory mv = nmp; mv₁[ie] = mv; ]⟩ }
-/
#guard_msgs in #check @PortedMemoryTaclet.memoryIndexWriteMemRefRhsCapture

/-- The side conditions the last two lines carry out of sight. -/
example {C : Contract} {k : Nat} {m : Modality} {Γ : Ctx} {s : Name}
    {mv₁ : Idx Γ (.mem (.struct s))} {hmv₁ : (Ty.ref (.struct s)).mapFree = true} {fld : Name}
    {R : RefTy} {hfld : C.fieldType s fld = some (.ref R)} {nmp : MPath C Γ (.ref R)}
    (hnmp : nmp.isSimple = false) (hnmp_b : nmp.isBindable = true) :
    PortedMemoryTaclet C k m (.assignMem (.field (.var mv₁ hmv₁) fld hfld) (.ref nmp))
      (.captureMV (.fresh "mv" k) nmp
        (.assignMem (.field (.var mv₁.there hmv₁) fld hfld) (.ref (.var .here nmp.mapFree)))) :=
  .memoryFieldWriteCaptureSrc hnmp hnmp_b

/-! ## One derivation each -/

/-- A state variable and a struct in storage; memory objects are declared
by each line's `where`. -/
def Ported : Contract := contract!{
  uint total;
  Person alice;
}

local instance : InContract := ⟨Ported⟩

variable (m : Modality)

/-- `alice.account.balance = carol.age;`: the member read into a fresh local,
then stored. -/
theorem memoryFieldRead_unfold_rightSndResult (φ : Post Ported [.mem (.struct "Person")]) :
    Fml.Leads
      (dl![m]{ ⟨[ alice.account.balance = carol.age; ]⟩ φ where Person memory carol })
      (dl![m]{ ⟨[ uint se1 = carol.age; alice.account.balance = se1; ]⟩ φ
        where Person memory carol }) := by
  intro σ h v
  exact PortedMemoryTaclet.sound (k := 1) .memoryFieldRead_unfold_rightSndResult _ .nil .nil _ (h v)

/-- `carol.account.balance = david.age;`: the same into a member of a memory
object. -/
theorem memoryFieldRead_unfold_rightSndResultMemory
    (φ : Post Ported [.mem (.struct "Person"), .mem (.struct "Person")]) :
    Fml.Leads
      (dl![m]{ ⟨[ carol.account.balance = david.age; ]⟩ φ
        where Person memory carol, Person memory david })
      (dl![m]{ ⟨[ uint se1 = david.age; carol.account.balance = se1; ]⟩ φ
        where Person memory carol, Person memory david }) := by
  intro σ h v₁ v₂
  exact PortedMemoryTaclet.sound (k := 1) .memoryFieldRead_unfold_rightSndResultMemory _ .nil .nil _
    (h v₁ v₂)

/-- `alice.age = values[2];`: the element read into a fresh local, then
stored. -/
theorem memoryIndexRead_unfold_rightSndResult (φ : Post Ported [.mem (.array (.prim .uint))]) :
    Fml.Leads
      (dl![m]{ ⟨[ alice.age = values[2]; ]⟩ φ where uint[] memory values })
      (dl![m]{ ⟨[ uint se1 = values[2]; alice.age = se1; ]⟩ φ where uint[] memory values }) := by
  intro σ h v
  exact PortedMemoryTaclet.sound (k := 1) .memoryIndexRead_unfold_rightSndResult _ .nil .nil _ (h v)

/-- `carol.age = values[2];`: the same into a member of a memory object. -/
theorem memoryIndexRead_unfold_rightSndResultMemory
    (φ : Post Ported [.mem (.array (.prim .uint)), .mem (.struct "Person")]) :
    Fml.Leads
      (dl![m]{ ⟨[ carol.age = values[2]; ]⟩ φ where Person memory carol, uint[] memory values })
      (dl![m]{ ⟨[ uint se1 = values[2]; carol.age = se1; ]⟩ φ
        where Person memory carol, uint[] memory values }) := by
  intro σ h v₁ v₂
  exact PortedMemoryTaclet.sound (k := 1) .memoryIndexRead_unfold_rightSndResultMemory _ .nil .nil _
    (h v₁ v₂)

/-- `carol.account = david.account;`: the reference `david.account` holds is
captured in a fresh memory local, then written. -/
theorem memoryFieldWriteCaptureSrc
    (φ : Post Ported [.mem (.struct "Person"), .mem (.struct "Person")]) :
    Fml.Leads
      (dl![m]{ ⟨[ carol.account = david.account; ]⟩ φ
        where Person memory carol, Person memory david })
      (dl![m]{ ⟨[ Account memory mv1 = david.account; carol.account = mv1; ]⟩ φ
        where Person memory carol, Person memory david }) := by
  intro σ h v₁ v₂
  exact PortedMemoryTaclet.sound (k := 1) .memoryFieldWriteCaptureSrc _ .nil .nil _ (h v₁ v₂)

/-- `accounts[2] = david.account;`: the same into an element. -/
theorem memoryIndexWriteMemRefRhsCapture
    (φ : Post Ported [.mem (.struct "Person"), .mem (.array (.ref (.struct "Account")))]) :
    Fml.Leads
      (dl![m]{ ⟨[ accounts[2] = david.account; ]⟩ φ
        where Account[] memory accounts, Person memory david })
      (dl![m]{ ⟨[ Account memory mv1 = david.account; accounts[2] = mv1; ]⟩ φ
        where Account[] memory accounts, Person memory david }) := by
  intro σ h v₁ v₂
  exact PortedMemoryTaclet.sound (k := 1) .memoryIndexWriteMemRefRhsCapture _ .nil .nil _ (h v₁ v₂)

/-- info: 'Solidity.Examples.Calculus.PortedMemory.memoryFieldWriteCaptureSrc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms memoryFieldWriteCaptureSrc

end Solidity.Examples.Calculus.PortedMemory
