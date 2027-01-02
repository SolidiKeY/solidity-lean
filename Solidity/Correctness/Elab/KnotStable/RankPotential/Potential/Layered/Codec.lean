import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Prepared
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncodingNesting

/-! For `nestedArray n`, `encoder_nest_rises` supplies a generator statement containing an
initializer of nesting at least `n + nest v`. For `int256`, `decoder_nest_same` bounds the
first byte read from below by the nesting of the displayed `#abiDecode` call.
`codec_drops` requires a nonzero callee rank and `codec e ≤ codecs args`.
`codec_decode_chain` and `codec_hash_drops` compare the displayed call expressions. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabAgree.HoistBuiltinDecreases

attribute [local instance] codecRanks

/-- The first initializer returned by `abiDecodeAt "int256"` is a byte read whose nesting is
at least that of the displayed `#abiDecode(b, int256, i, n)` call. -/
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

/-- The statements from `abiWriteGen` on `nestedArray n` include a declaration, possibly
inside a loop, whose initializer has nesting at least `n + nest v`. -/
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

/-- `codec` decreases from a codec call to an expression bounded by the source arguments. -/
theorem codec_drops {f : String} (h : codecRank f ≠ 0) {args : List RawExpr} {e : RawExpr}
    (over : codec e ≤ codecs args) : codec e < codec (.call f args) := by
  have : 0 < Ranks.call f := Nat.pos_of_ne_zero h
  simp only [codec_eqs]; omega

/-- Two codec comparisons for the displayed decoder call expressions. The slice comparison
uses `codec data ≤ codec view`; the internal comparison uses the displayed argument lists. -/
theorem codec_decode_chain {view data b T : RawExpr} {rest : List RawExpr} (i n : Nat)
    (opened : codec data ≤ codec view) :
    codec (.call "abi.decode" (data :: rest)) < codec (.call "#sliceDecode" (view :: rest)) ∧
    codec (.call abiDecodeName [b, T, .num i, .num n]) < codec (.call "abi.decode" [b, T]) := by
  simp only [codec_eqs, codecs_eqs, show @Ranks.call codecRanks "abi.decode" = 2 from rfl,
    show @Ranks.call codecRanks "#sliceDecode" = 3 from rfl, show @Ranks.call codecRanks abiDecodeName = 1 from rfl]
  omega

/-- Compare `codec` of the constructed expressions: `abi.encode` on the same arguments
is below `ecrecover`, and the displayed wrapped hash is below `erc7201` on `a`. -/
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
