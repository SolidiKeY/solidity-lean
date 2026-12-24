import Solidity.Frontend.Testing
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers
import Solidity.Tools.Run
import Solidity.Examples.Stress.Eip712Hashing.ByteRun

/-! # Stress test: EIP-712 hashing (work in progress) -/

solc_import "Eip712Hashing/Eip712Hashing.ast.json" hash 0xb175a0ac8481a883
  as Solidity.Examples.Stress.Eip712Hashing.Eip712Hashing testing

namespace Solidity.Examples.Stress.Eip712Hashing

/-- An ASCII string's bytes. -/
def ascii (s : String) : List UInt8 := s.toList.map fun c => c.toNat.toUInt8

def itemType : List UInt8 := ascii "Item(address token,uint256 amount)"

/-- `hashStruct`: the type hash, then the members. -/
def structHash (type : List UInt8) (members : List Value) : Word :=
  hashBytes (word32 (hashBytes type) ++ encs members)

theorem hashItem_run (σ : State Eip712Hashing []) (token amount : Word) :
    Ends ((σ.push (t := .val .uint) token).push (t := .val .uint) amount) Eip712Hashing.hashItem fun s =>
      s.storage = σ.storage ∧ returned 2 s = some (structHash itemType [.word (addr token), .word amount]) := by
  unfold Eip712Hashing.hashItem
  refine .start ?_
  refine Ends.literal (xs := [(.there .here, amount), (.there (.there .here), token)]) ?_
    [73, 116, 101, 109, 40, 97, 100, 100, 114, 101, 115, 115, 32, 116, 111, 107, 101, 110, 44, 117, 105, 110,
      116, 50, 53, 54, 32, 97, 109, 111, 117, 110, 116, 41] (by decide) fun _ h => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl) <;> rfl
  refine h.hash fun _ h => ?_
  rw [hashWords_bytes] at h
  generalize hT : hashBytes _ = T at h
  refine h.copy 0 rfl fun _ h => ?_
  refine h.copy 3 rfl fun _ h => ?_
  refine h.copy 3 rfl fun _ h => ?_
  refine h.lit fun _ h => ?_
  refine h.alloc 0 96 rfl (by decide) rfl fun _ h => ?_
  refine h.lit fun _ h => ?_
  refine Live.word 4 32 0 9 (hw := by decide) (hp := by decide) [] (List.replicate 64 (PrimTy.dflt .uint))
    rfl h rfl fun σw h => ?_
  dsimp only [pushN, up, shiftN, shift, List.map] at σw h
  refine Live.word 3 20 44 41 (hw := by decide) (hp := by decide) (be T 32 ++ List.replicate 12 (PrimTy.dflt .uint))
    (List.replicate 32 (PrimTy.dflt .uint)) rfl h rfl fun σw h => ?_
  dsimp only [pushN, up, shiftN, shift, List.map] at σw h
  refine Live.word 2 32 64 61 (hw := by decide) (hp := by decide)
    (be T 32 ++ (List.replicate 12 (PrimTy.dflt .uint) ++ be token 20)) [] rfl h rfl fun σw h => ?_
  dsimp only [pushN, up, shiftN, shift, List.map] at σw h
  refine h.hash fun _ h => ?_
  refine h.assign 0 rfl fun _ hs hr => .nil ⟨hs, ?_⟩
  refine (show _ = some _ from congrArg some hr).trans (congrArg some ?_)
  have ht : T = hashBytes itemType := hT.symm.trans (congrArg hashBytes (by decide))
  rw [structHash, ← ht, ← hashWords_bytes]
  simp only [List.map_append, encs, Value.enc, word32_addr, List.append_nil, List.append_assoc]
  rw [word32_be, word32_be]

theorem recover_high (σ : State Eip712Hashing []) (digest v r s : Word)
    (hs : 57896044618658097711785492504343953926418782139537452191302581570759080747168 < s.1) :
    Ends ((((σ.push (t := .val .uint) digest).push (t := .val .uint) v).push (t := .val .uint) r).push (t := .val .uint) s)
      Eip712Hashing.recover fun o => o.storage = σ.storage ∧ returned 4 o = some (PrimTy.dflt .uint) := by
  unfold Eip712Hashing.recover
  exact .start (.cons _ rfl (.cons _ rfl (.cons _ (run_highS _ _ _ _ _ hs) (.nil ⟨rfl, rfl⟩))))
end Solidity.Examples.Stress.Eip712Hashing
