import Solidity.Goals.SpecCollections
import Solidity.Calculus.SpecCollections.Sequence
import Solidity.Calculus.SpecCollections.Sets
import Solidity.Calculus.SpecCollections.Maps
import Solidity.Examples.SpecCollections.Sort
import Solidity.Examples.SpecCollections.Members

/-! Kernel proof of the goal of the specification-only collections. -/

namespace Solidity.Examples.Goals.SpecCollections

open Solidity.SpecCollections Solidity.Examples.SpecCollections.Sort
  Solidity.Examples.SpecCollections.Members

theorem spec_collections : Solidity.Goals.specCollections := by
  refine ⟨fun C Γ Δ => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, sort_spec, members_init, add_spec⟩
  · refine ⟨fun _ _ _ o o' x y => ⟨wdUnary o x, fun h => wdBinary o' h x y⟩, ?_⟩
    intro p q k v c d x S g s i j a n m key w T body c' e t cond l r
    exact ⟨wdIte cond l r, wdSeqGet s i, wdSeqSub s i j, wdSeqUpd s i a, wdMsetUpd n a i,
      wdMapUpdate m key w, wdMapGet m key, wdFilter d x S g, wdImage e x S t, wdMapForeach x T body, wdAll d x S g⟩
  · intro p s t i j k x
    exact ⟨lenOfSeqUpd s i x, lenOfSeqSingleton x, lenOfSeqConcat s t, lenOfSeqSub s i j,
      getOfSeqUpd s i j x, getOfSeqSingleton x i, getOfSeqConcat s t i, getOfSeqSub s i j k,
      subSeqSplit s i, subSeqSnoc s i, seqConcatWithSeqEmpty1 s, memToSeqGet x s,
      memOfSeqConcat x s t,
      equalityToSeqGetAndSeqLen s t⟩
  · intro p c d S s t x y
    exact ⟨elementOfSingleton x y, elementOfUnion x s t, elementOfIntersect x s t, elementOfSetMinus x s t,
      elementOfSetOf d x S, subsetToElementOf s t, equalityToElementOf s t, cardOfUnion s t,
      cardOfInsert s x, cardOfSetOf d S⟩
  · intro p s t m n i j x y
    exact ⟨elementOfMset x m, countOfSingleton x y, countOfMsetUnion m n x, countOfMsetInter m n x,
      countOfMsetMinus m n x, countOfMsetUpd m x y i, cardOfMsetUnion m n, cardOfMsetOf .seq s,
      msetOfSeqConcat s t, equalityToCount m n, countOfSeqUpd s i x y,
      seqSwapPreservesMultiset s i j⟩
  · intro k v m n x a y z g
    exact ⟨inDomainOfMapUpdate m x a y, inDomainOfMapRemove m x a, inDomainOfMapOverride m n a,
      getOfMapUpdate m x a y, getOfMapRemove m x a, getOfMapOverride m n a,
      getOfMapFilter z m g a, defMapEquality m n⟩
  · intro p q k v c c' d e x S g a t b T body key w s i
    exact ⟨allToForall d x S g, existsToExists d x S g, elementOfFilter d x S g a,
      cardOfFilter d x S g, elementOfImage e x S t b, lenOfSeqDef x s t, getOfSeqDef x s t i b,
      inDomainOfMapForeach x T body key,
      getOfMapForeach x T body key w⟩
  · intro R p a st r d i x
    exact ⟨wdArray2seq a st r, lenOfArray2seq st d, getOfArray2seq a st r i,
      array2seqOfGet a st r i, array2seqOfSave a st r i x, array2seqOfPush st d x,
      array2seqOfPop st d,
      fun _ q y h => array2seqOfSaveFrame a st q y r h,
      fun _ q y h => array2seqOfPushFrame a st q y r h⟩
  · intro R p a m o d i x
    exact ⟨wdMemory2seq a m o, lenOfMemory2seq m d, getOfMemory2seq a m o i,
      memory2seqOfGet a m o i, memory2seqOfWrite a m o i x,
      fun _ _ b o' y s σ ρ => memory2seqOfWriteFrame a b m o o' i y s σ ρ⟩
  · refine ⟨fun _ _ _ => Iff.rfl, fun φ ψ => ⟨baseNot φ, baseAnd φ ψ, baseImp φ ψ⟩,
      fun x _ φ => baseAll x φ,
      fun _ m P φ => baseModal m P φ, condToBase, fun p a b x items vals g st r m o => ?_⟩
    exact ⟨eqToBase a b, memOfSetLit a items, memOfFilterLit x a vals g, memOfArray2seq a st r,
      memOfMemory2seq a m o⟩

/--
info: proved Solidity.Goals.specCollections ← Solidity.Examples.Goals.SpecCollections.spec_collections plan dv7-spec-collections
-/
#guard_msgs in
#roadmap_goal Solidity.Goals.specCollections

/--
info: 'Solidity.Examples.Goals.SpecCollections.spec_collections' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms spec_collections

end Solidity.Examples.Goals.SpecCollections
