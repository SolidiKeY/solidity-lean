import Solidity.Yul.Views.RetainedArrayAgreement
import Solidity.Yul.Views.RecursiveSnapshot
import Solidity.Yul.Views.Generic.Plan

namespace Solidity.Yul.Views

/-- The checked write over a retained array. The same visited indices select old and new
children, so an outer shrink cannot revoke a retained child. -/
abbrev RetainedOwnershipPlan {E τ b child active Γ} (F : Source.Fr)
    (layout : @RetainedArrayLayout E τ b child active F.this) (fixed : Roadmap.Evm.Fixed)
    (visits : Nat → List Nat) (written value : Roadmap.Word)
    (s : Source.EMState E Γ) (r : ResidualJournal complementCarrierOwnership) :=
  Generic.OwnershipPlan F (layout.traversal fixed visits) written value s r

namespace RetainedOwnershipPlan
variable {E : Source.Env} {τ : Source.STy} {b : Bool} {child : RecursiveStorageDeclaration E τ b} {active : String}
  {Γ : Source.RCtx} {F : Source.Fr} {layout : @RetainedArrayLayout E τ b child active F.this}
  {fixed : Roadmap.Evm.Fixed} {visits : Nat → List Nat} {written value : Roadmap.Word}
  {s : Source.EMState E Γ} {r : ResidualJournal complementCarrierOwnership}

/-- Agreeing index selections make the same plan. -/
def revisit (p : RetainedOwnershipPlan F layout fixed visits written value s r) {visits' : Nat → List Nat}
    (same : ∀ n, visits' n = visits n) : RetainedOwnershipPlan F layout fixed visits' written value s r :=
  ⟨p.toCheckedWrite,(funext same : visits' = visits) ▸ p.oldComputed,(funext same : visits' = visits) ▸ p.nextComputed⟩

/-- Revisiting changes no computed field, so concrete steps need not be evaluated. -/
theorem revisit_step (p : RetainedOwnershipPlan F layout fixed visits written value s r) {visits' : Nat → List Nat}
    (same : ∀ n, visits' n = visits n) : (p.revisit same).step = p.step := rfl

theorem header_mem (p : RetainedOwnershipPlan F layout fixed visits written value s r) : layout.header ∈ p.next := by
  obtain ⟨image,_,same⟩ := Option.bind_eq_some_iff.mp p.nextComputed
  exact Option.some.inj same ▸ List.mem_cons_self

/-- A descendant header of a packed element reads back the written map. -/
theorem retained_header_read (p : RetainedOwnershipPlan F layout fixed visits written value s r) (static : F.static = false)
    (image : RetainedArrayImage layout fixed visits (p.nextRaw layout.header.slot))
    (element : {element // element ∈ image.elements})
    (entry : {entry // entry ∈ child.headers (layout.path.go (.index element.val.1)) (layout.childCursor fixed element.val.1)}) :
    (Source.readLen F entry.val.1).run p.step.1.2 =
      (.ok (p.nextRaw ((element.val.2.header entry).registration F.this).slot).val,p.step.1.2) := by
  let h := element.val.2.header entry
  have hm := element.val.2.header_member entry
  have bank : E.transientRoot entry.val.1 = false := by
    have rootBank : E.transientRoot (layout.path.go (.index element.val.1)) = false := layout.bank
    have hb := element.val.2.bank rootBank _ hm
    rw [PathPrimitiveHeader.registration_path] at hb
    exact hb
  have next : image.snapshot p.nextRaw = p.next :=
    Option.some.inj ((layout.snapshot_image fixed visits p.nextRaw image).symm.trans p.nextComputed)
  have member : h.registration F.this ∈ p.next :=
    next ▸ List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨element.val,element.property,List.mem_append_left _ hm⟩))
  exact h.readLen_view F _ p.nextRaw bank (p.view static _ member)

end RetainedOwnershipPlan
end Solidity.Yul.Views
