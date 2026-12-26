import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Prepared
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncodingNesting

/-! Why the order starts with a count of codec calls. The statements of an encoder nest deeper than its
call as the type nests (`encoder_nest_rises`) and those of the decoder may nest as deep
(`decoder_nest_same`), so `nest` cannot come first. The count drops from an encoder or `#abiDecode` to
every statement whose expressions hold no codec call (`codec_drops`), and does not rise along
`#sliceDecode`, `abi.decode`, `#abiDecode` (`codec_decode_chain`). That the statements production
generates are such is not proved here, and neither is `Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabAgree.HoistBuiltinDecreases

attribute [local instance] codecRanks

/-- **The decoder of `int256` does not lower `nest`**: its first statement reads a byte, which
nests as deep as the call `#abiDecode(b, int256, i, n)` at names. -/
theorem decoder_nest_same (d : ByteSrc) (b w : String) (i n : Nat) : ∃ e ss v,
    abiDecodeAt "int256" d w (.num (32 * i)) = some (.decl (.named "uint") w (some e) :: ss, v) ∧
      nest (.call abiDecodeName [.name b, .name "int256", .num i, .num n]) ≤ nest e := by
  refine ⟨_, _, _, rfl, ?_⟩
  have plain : (castName abiDecodeName || hashName abiDecodeName) = false := by
    have : codecRank abiDecodeName = 1 := rfl
    simp [castName, hashName, this]
  simp only [nest, nests, plain, abiByte, Bool.false_eq_true, if_false]; omega

/-- A statement that declares an expression nested at least `n` deep, in a loop or not. -/
inductive Deep (n : Nat) : RawStmt → Prop
  | here (T : RawTy) (x : String) {e : RawExpr} (h : n ≤ nest e) : Deep n (.decl T x (some e))
  | loop {s : RawStmt} {body : List RawStmt} (a : RawLoopSpec) (c : RawExpr) (hs : s ∈ body)
      (h : Deep n s) : Deep n (.whileLoop a c body)

/-- **The encoder raises `nest`**: under `n` arrays it reads `v` nested `n` deeper, while the call
`abi.encode(v)` nests one deeper than `v`. From two arrays on, `nest` rises. -/
theorem encoder_nest_rises [FreshNames] (r : String) (n : Nat) (v : RawExpr) (p : String) :
    Always (abiWriteGen r (nestedArray n) v p) fun ss => ∃ s ∈ ss, Deep (n + nest v) s := by
  induction n generalizing v p with
  | zero =>
    rw [nestedArray, abiWriteGen_eq]
    exact fresh_always.bind fun _ _ => .pure ⟨_, List.mem_cons_self, .here _ _ (by
      simp only [AbiKind.word]; omega)⟩
  | succ n ih =>
    have step (i : String) {s : RawStmt} (h : Deep (n + nest (.index v (.name i))) s) :
        Deep (n + 1 + nest v) s := by
      rwa [show n + nest (.index v (.name i)) = n + 1 + nest v by simp only [nest]; omega] at h
    rw [nestedArray, abiWriteGen_eq]
    refine fresh_always.bind fun _ _ => fresh_always.bind fun _ _ => ?_
    refine .bind (Q := fun ss => ∃ s ∈ ss, Deep (n + 1 + nest v) s) ?_ fun _ ⟨s, hs, h⟩ =>
      .pure ⟨s, List.mem_append_right _ hs, h⟩
    rw [abiSeqWriteGen_eq]
    refine fresh_always.bind fun i _ => fresh_always.bind fun _ _ => ?_
    dsimp only
    split
    · exact (ih _ _).bind fun _ ⟨s, hs, h⟩ => .pure
        ⟨_, .tail _ (.head _), .loop _ _ (s := s) (by simp [hs]) (step i h)⟩
    · exact (Always.done PUnit.unit).bind fun _ _ => fresh_always.bind fun _ _ =>
        fresh_always.bind fun _ _ => (ih _ _).bind fun _ ⟨s, hs, h⟩ =>
          (size_always n _).bind fun _ _ => .pure
            ⟨_, .tail _ (.tail _ (.head _)), .loop _ _ (s := s) (by simp [hs]) (step i h)⟩

/-- **`codec` drops at every codec call**, to whatever codec calls nest no deeper than in its
arguments: what an encoder or a decoder writes over them. -/
theorem codec_drops {f : String} (h : codecRank f ≠ 0) {args : List RawExpr} {e : RawExpr}
    (over : codec e ≤ codecs args) : codec e < codec (.call f args) := by
  have : 0 < Ranks.call f := Nat.pos_of_ne_zero h
  simp only [codec_eqs]; omega

/-- **`#sliceDecode` → `abi.decode` → `#abiDecode` drops at each step**, where opening a view nests
codec calls no deeper than the view. -/
theorem codec_decode_chain {view data b T : RawExpr} {rest : List RawExpr} (i n : Nat)
    (opened : codec data ≤ codec view) :
    codec (.call "abi.decode" (data :: rest)) < codec (.call "#sliceDecode" (view :: rest)) ∧
    codec (.call abiDecodeName [b, T, .num i, .num n]) < codec (.call "abi.decode" [b, T]) := by
  simp only [codec_eqs, codecs_eqs, show @Ranks.call codecRanks "abi.decode" = 2 from rfl,
    show @Ranks.call codecRanks "#sliceDecode" = 3 from rfl, show @Ranks.call codecRanks abiDecodeName = 1 from rfl]
  omega

/-- `ecrecover` and `erc7201` drop to the `abi.encode` they write. -/
theorem codec_hash_drops (args : List RawExpr) (a : RawExpr) :
    codec (.call "abi.encode" args) < codec (.call "ecrecover" args) ∧
    codec (.call "uint256" [.call "keccak256" [.call "abi.encode"
      [.binop .subW (.call "uint256" [.call "keccak256" [a]]) (.num 1)]]]) <
      codec (.call "erc7201" [a]) := by
  simp only [codec_eqs, codecs_eqs, opRank, show @Ranks.call codecRanks "abi.encode" = 1 from rfl,
    show @Ranks.call codecRanks "ecrecover" = 2 from rfl, show @Ranks.call codecRanks "erc7201" = 2 from rfl,
    show @Ranks.call codecRanks "uint256" = 0 from rfl, show @Ranks.call codecRanks "keccak256" = 0 from rfl]
  omega
end Solidity.ElabKnotLaws.RankPotential
