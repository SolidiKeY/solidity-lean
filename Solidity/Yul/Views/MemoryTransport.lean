import Solidity.Yul.Views.CanonicalMemory

/-! Transport existing intrinsic images and actual owned candidates after a
same-type heap write. Addresses/types, not stale child contents, determine a
pointer word. No replacement state, assumed inverse or new semantic profile. -/
namespace Solidity.Yul.Views

theorem MemoryElement.transport {D : Source.Layout} {h h' : Source.Heap D}
    {p : Placement h} (q : Placement h') (types : h'.ty = h.ty) (addresses : q.address = p.address)
    {τ : Source.STy} {v : Source.Val D τ} {w : Roadmap.Word} (e : MemoryElement p v w) : MemoryElement q v w := by
  cases e with
  | scalar v w read => exact .scalar v w read
  | pointer loc a σ owned shape =>
    have ht : h'.ty a = some σ := by rw [types]; exact owned
    have eq : ownedPointerWord q a σ ht = ownedPointerWord p a σ owned := Fin.ext (congrFun addresses a)
    rw [← eq]
    exact .pointer loc a σ ht shape

theorem MemoryFields.transport {D : Source.Layout} {h h' : Source.Heap D}
    {p : Placement h} (q : Placement h') (types : h'.ty = h.ty) (addresses : q.address = p.address)
    {τs : List Source.STy} {fs : Source.DataList D τs} {ws : List Roadmap.Word} (e : MemoryFields p fs ws) : MemoryFields q fs ws := by
  induction e with
  | nil => exact .nil
  | cons v w encoded fs ws rest ih => exact .cons v w (encoded.transport q types addresses) fs ws ih

theorem MemoryObjectWords.transport {D : Source.Layout} {h h' : Source.Heap D}
    {p : Placement h} (q : Placement h') (types : h'.ty = h.ty) (addresses : q.address = p.address)
    {τ : Source.STy} {d : Source.Data D τ} {ws : List Roadmap.Word} (e : MemoryObjectWords p d ws) : MemoryObjectWords q d ws := by
  cases e with
  | value v w encoded => exact .value v w (encoded.transport q types addresses)
  | array n hl bound vs ws encoded => exact .array n hl bound vs ws (fun i => (encoded i).transport q types addresses)
  | strct fs ws encoded => exact .strct fs ws (encoded.transport q types addresses)

def MemoryImage.transport {D : Source.Layout} {h h' : Source.Heap D}
    {p : Placement h} (q : Placement h') (types : h'.ty = h.ty) (addresses : q.address = p.address)
    {τ : Source.STy} {d : Source.Data D τ} (image : MemoryImage p d) : MemoryImage q d := by
  cases image with
  | bytes bs bound => exact .bytes bs bound
  | string bs bound => exact .string bs bound
  | words d ws encoded => exact .words d ws (encoded.transport q types addresses)










end Solidity.Yul.Views
