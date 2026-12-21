import Solidity.Hash.CollisionBound
import Solidity.Roadmap.Contracts

namespace Solidity.Hash.Bridge

open Solidity.Roadmap



theorem premise_unit_rootFree {F : Fixed} {xs ys : List Bytes}
    (hL : F.regionLen = 1) (hR : F.rootSlots = 0)
    (hx : CollisionFree F.hash xs) (hy : CollisionFree F.hash ys) :
    HashPremise F xs ys := by
  refine ⟨hx, ?_, ?_⟩
  · intro a ha b hb hne hn
    have haN := (F.hash a).isLt
    have hbN := (F.hash b).isLt
    have he : (F.hash a).val = (F.hash b).val := by
      unfold Near at hn
      rw [hL] at hn
      dsimp only at hn
      omega
    exact hne (hy a ha b hb (Fin.ext he))
  · intro a _ r hr
    rw [hR] at hr
    cases hr

theorem transfer {V : EvmSpec} {p : V.lang.Prog} {e : V.lang.Env}
    {r : V.lang.Res} {P : Prop} (guarded : V.lang.Guard p e r → P)
    (premise : HashPremise V.fixed (V.hashed p e r) (V.slotHashed p e r)) : P :=
  guarded ((V.guard_iff p e r).mpr premise)

theorem transfer_prefix {V : EvmSpec} {p : V.lang.Prog} {e : V.lang.Env}
    {r r' : V.lang.Res} {P : Prop} (guarded : V.lang.Guard p e r → P)
    (hx : V.hashed p e r <+: V.hashed p e r')
    (hy : V.slotHashed p e r <+: V.slotHashed p e r')
    (premise : HashPremise V.fixed (V.hashed p e r') (V.slotHashed p e r')) : P :=
  transfer guarded (HashPremise.of_prefix hx hy premise)






theorem premise_congr {F : Fixed} {xs xs' ys ys' : List Bytes}
    (hx : ∀ b, b ∈ xs ↔ b ∈ xs') (hy : ∀ b, b ∈ ys ↔ b ∈ ys') :
    HashPremise F xs ys ↔ HashPremise F xs' ys' :=
  ⟨fun h => ⟨(collisionFree_congr hx).mp h.1, (regionsDisjoint_congr hy).mp h.2⟩,
    fun h => ⟨(collisionFree_congr hx).mpr h.1, (regionsDisjoint_congr hy).mpr h.2⟩⟩

theorem premise_dedup (F : Fixed) (xs ys : List Bytes) :
    HashPremise F (dedup xs) (dedup ys) ↔ HashPremise F xs ys :=
  premise_congr (fun _ => mem_dedup) (fun _ => mem_dedup)


end Solidity.Hash.Bridge

/-- info: 'Solidity.Hash.Bridge.premise_unit_rootFree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Hash.Bridge.premise_unit_rootFree
/-- info: 'Solidity.Hash.Bridge.transfer_prefix' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Hash.Bridge.transfer_prefix

/-- info: 'Solidity.Hash.Bridge.premise_dedup' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Hash.Bridge.premise_dedup
