import Solidity.Yul.Views.PathIntValues
import Solidity.Yul.Views.PathScalarValues

namespace Solidity.Yul.Views

/-- Typed primitive families; this indexes certificates, never source state or
an alternate execution language. Integer and scalar source types stay distinct. -/
inductive PathPrimitiveKind where
  | integer (t : Source.IntTy)
  | scalar (k : DynamicScalarKind)
  deriving DecidableEq

def PathPrimitiveHeader (E : Source.Env) (p : Source.SPath) (k : PathPrimitiveKind) (cursor : Nat) : Prop :=
  match k with
  | .integer t => PathIntHeader E p t cursor
  | .scalar k => PathScalarHeader E p k cursor

def PathPrimitiveHeader.registration {E p k cursor} (h : PathPrimitiveHeader E p k cursor)
    (a : Roadmap.Address) : ScalarPath E.layout (E.lay a) :=
  match k,h with
  | .integer _,h => PathIntHeader.registration h a
  | .scalar _,h => PathScalarHeader.registration h a

def PathPrimitiveHeader.elements {E p k cursor} (h : PathPrimitiveHeader E p k cursor)
    (fixed : Roadmap.Evm.Fixed) (a : Roadmap.Address) (n : Roadmap.Word) : List (ScalarPath E.layout (E.lay a)) :=
  match k,h with
  | .integer _,h => PathIntHeader.elements h fixed a n
  | .scalar _,h => PathScalarHeader.elements h fixed a n

def StorageDeclaration.pathPrimitive? {E τ} (d : StorageDeclaration E τ) : Option PathPrimitiveKind :=
  StorageDeclaration.casesOn (motive := fun _ _ => Option PathPrimitiveKind) d
    (fun _ => none) (some (.integer .u256)) (fun t _ _ => some (.integer t))
    (fun t _ => some (.integer t)) (fun k => some (.scalar k))

theorem StorageDeclaration.pathPrimitive_sound {E τ} (d : StorageDeclaration E τ)
    (p a cursor cs stop k) (typed : E.pathTy p = some τ)
    (success : d.pack p a cursor = .ok (cs,stop)) (selected : d.pathPrimitive? = some k) :
    ∃ h : PathPrimitiveHeader E p k cursor, cs = [h.registration a] := by
  cases d with
  | fixed fixed => cases selected
  | uintArray =>
    cases selected
    obtain ⟨h,same,_⟩ := path_integer_header_of_packed typed success
    exact ⟨h,same⟩
  | packedUnsignedArray t unsigned packed =>
    cases selected
    obtain ⟨h,same,_⟩ := path_integer_header_of_packed typed success
    exact ⟨h,same⟩
  | signedArray t signed =>
    cases selected
    obtain ⟨h,same,_⟩ := path_integer_header_of_packed typed success
    exact ⟨h,same⟩
  | scalarArray kind =>
    cases selected
    obtain ⟨h,same,_⟩ := path_scalar_header_of_packed typed success
    exact ⟨h,same⟩

theorem PathPrimitiveHeader.proof_irrel {E p k cursor} (h g : PathPrimitiveHeader E p k cursor) : h = g := by
  cases k with
  | integer t => cases h; cases g; rfl
  | scalar k => cases h; cases g; rfl

theorem PathPrimitiveHeader.registration_path {E p k cursor} (h : PathPrimitiveHeader E p k cursor)
    (a : Roadmap.Address) : (h.registration a).path = p := by
  cases k <;> rfl

theorem PathPrimitiveHeader.registration_cell {E p k cursor} (h : PathPrimitiveHeader E p k cursor)
    (a : Roadmap.Address) : E.lay a (h.registration a).path = .int .u256 := by
  cases k with
  | integer t => exact path_integer_header_cell (PathIntHeader.declared h)
  | scalar k => exact path_scalar_header_cell (PathScalarHeader.declared h)

theorem PathPrimitiveHeader.readLen_view {E p k cursor Γ} (h : PathPrimitiveHeader E p k cursor)
    (F : Source.Fr) (s : Source.EMState E Γ) (m : SlotView)
    (bank : E.transientRoot p = false)
    (view : scalarPathView (h.registration F.this).path (h.registration F.this).codec
      (h.registration F.this).slot (s.2.ex.world.accounts F.this).storage m) :
    (Source.readLen F p).run s = (.ok (m (h.registration F.this).slot).val,s) := by
  cases k with
  | integer t => exact h.readLen F s _ bank (h.view_length_cell F.this _ m view)
  | scalar k => exact h.readLen F s _ bank (h.view_length_cell F.this _ m view)

theorem PathPrimitiveHeader.elements_root {E p k cursor} (h : PathPrimitiveHeader E p k cursor)
    (fixed : Roadmap.Evm.Fixed) (a : Roadmap.Address) (n : Roadmap.Word) (c)
    (member : c ∈ h.elements fixed a n) : c.path.root = (h.registration a).path.root := by
  cases k with
  | integer t =>
    obtain ⟨i,_,same⟩ := (h.elements_member fixed a n c).mp member
    subst c
    rfl
  | scalar k =>
    obtain ⟨i,_,same⟩ := (h.elements_member fixed a n c).mp member
    subst c
    rfl

/-- Metadata classification only; not a second layout traversal. -/
def StorageDeclaration.primitiveDynamic {E τ} (d : StorageDeclaration E τ) : Bool :=
  StorageDeclaration.casesOn (motive := fun _ _ => Bool) d
    (fun _ => false) true (fun _ _ _ => true) (fun _ _ => true) (fun _ => true)

abbrev PathHeaderEntry := Source.SPath × PathPrimitiveKind × Nat

def StorageDeclaration.pathHeaders {E τ} (d : StorageDeclaration E τ) (p : Source.SPath) (cursor : Nat) : List PathHeaderEntry :=
  match d.pathPrimitive? with
  | none => []
  | some kind => [(p,kind,cursor)]

theorem StorageDeclaration.pathHeaders_sound {E τ} (d : StorageDeclaration E τ)
    (p a cursor cs stop) (typed : E.pathTy p = some τ)
    (success : d.pack p a cursor = .ok (cs,stop)) (entry : PathHeaderEntry)
    (member : entry ∈ d.pathHeaders p cursor) :
    ∃ h : PathPrimitiveHeader E entry.1 entry.2.1 entry.2.2, h.registration a ∈ cs := by
  unfold pathHeaders at member
  cases selected : d.pathPrimitive? with
  | none => rw [selected] at member; cases member
  | some k =>
    rw [selected] at member
    have same := List.mem_singleton.mp member
    subst entry
    obtain ⟨h,equal⟩ := d.pathPrimitive_sound p a cursor cs stop k typed success selected
    exact ⟨h,by rw [equal]; exact List.mem_singleton_self _⟩

end Solidity.Yul.Views
