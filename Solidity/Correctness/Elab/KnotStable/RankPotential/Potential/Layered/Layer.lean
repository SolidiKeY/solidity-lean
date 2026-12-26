import Solidity.Correctness.Elab.KnotStable.RankPotential.Weight
import Solidity.Syntax.Elab.MeasureV3.Foundation
import Solidity.Syntax.Elab.NarrowPreprocessingTraversal

/-! # Three measures of an expression that the preprocessing barely moves

`potential` fails to put what a statement requests below it where the preprocessing makes the
expression heavier, as at an index into a `bytesN` (`own_conflict`). No potential in `Nat` has both
`StmtBounds` and `MemberBounds` at a transitive output relation that admits what `narrowPure` writes
(`narrow_conflict`). The measures here are meant for a potential in a lexicographic order:

* `codec`: how deep the calls or operators that some `Ranks` count nest. `codecRanks` counts the calls
  written as further codec calls or as loops over an ABI type, `powerRanks` checked powers, which
  write a source loop.
* `nest`: how deep the nodes nest that no pass writes.
* `layer C N`: the weight of the parts nested at least `N` deep. Everything shallower is free, so a
  pass that writes a conversion around or above a node pays only at the deepest level.

`Pass C P e e'` says that `e'` does not exceed `e` in the first two and weighs at most `P` times as
much. No pass, bound or decrease is proved here, and nothing here proves
`Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics

/-- The ABI encoders, inside whose arguments `fnPure` writes conversions. -/
def encoder (f : String) : Bool := f == "abi.encodeCall" || encodeBuiltin f

/-- How many further codec calls production writes for a call, itself included: `erc7201` and `ecrecover`
write `abi.encode`, `#sliceDecode` writes `abi.decode`, which writes `#abiDecode`. -/
def codecRank : String → Nat
  | "#sliceDecode" => 3
  | "erc7201" | "ecrecover" | "abi.decode" => 2
  | "#abiDecode" | "abi.encode" | "abi.encodePacked" | "string.concat" | "bytes.concat"
  | "abi.encodeWithSelector" | "abi.encodeWithSignature" | "abi.encodeCall" => 1
  | _ => 0

/-- What `codec` counts: a rank for each call, none for a call with no codec rank, one for `**`, and
one for the source loops around a statement. -/
class Ranks where
  call : String → Nat
  power : Nat
  loop : Nat
  free : ∀ {f}, codecRank f = 0 → call f = 0

/-- The codec calls. -/
abbrev codecRanks : Ranks := ⟨codecRank, 0, 0, id⟩

/-- Checked powers and source loops. A power writes a source loop, and lowering that loop is a step of
its own: two. -/
abbrev powerRanks : Ranks := ⟨fun _ => 0, 2, 1, fun _ => rfl⟩

/-- The rank of an operator. -/
def opRank [Ranks] : BinOp → Nat
  | .pow => Ranks.power
  | _ => 0

/-- What `codec` charges: calls and operators only. `RankClosed.level` and
`RankClosed.OutputCodings.codings` are `ElabV3.exprPotential` at other weights. -/
def codecWeights [Ranks] : ElabV3.ExprWeights :=
  ⟨0, 0, opRank, 0, 0, opRank, Ranks.call, 0, 0⟩

/-- How deep the counted calls and operators nest, by their ranks. -/
def codec [Ranks] (e : RawExpr) : Nat := ElabV3.exprPotential codecWeights e
/-- The maximum of a list. -/
def codecs [Ranks] (args : List RawExpr) : Nat := ElabV3.exprPotentials codecWeights args

theorem codec_eqs [Ranks] : ((∀ n, codec (.num n) = 0) ∧ (∀ x, codec (.name x) = 0) ∧
    (∀ b, codec (.bool b) = 0) ∧ ∀ v, codec (.env v) = 0) ∧
    ((∀ a f, codec (.field a f) = codec a) ∧ (∀ op a, codec (.unop op a) = codec a) ∧
      (∀ op a, codec (.incDec op a) = codec a) ∧ ∀ T a, codec (.newArr T a) = codec a) ∧
    ((∀ a b, codec (.index a b) = max (codec a) (codec b)) ∧
      (∀ a b, codec (.assign a b) = max (codec a) (codec b)) ∧
      (∀ op a b, codec (.binop op a b) = opRank op + max (codec a) (codec b)) ∧
      ∀ op a b, codec (.opAssign op a b) = opRank op + max (codec a) (codec b)) ∧
    ((∀ c a b, codec (.ternary c a b) = max (codec c) (max (codec a) (codec b))) ∧
      ∀ m c a b, codec (.modular m c a b) = max (codec c) (max (codec a) (codec b))) ∧
    (∀ f args, codec (.call f args) = Ranks.call f + codecs args) ∧
    (∀ f ns args, codec (.named f ns args) = Ranks.call f + codecs args) ∧
    (∀ args, codec (.tuple args) = codecs args) := by
  simp [codec, codecs, ElabV3.exprPotential, codecWeights]

theorem codecs_eqs [Ranks] : codecs [] = 0 ∧
    ∀ a args, codecs (a :: args) = max (codec a) (codecs args) := by
  simp [codec, codecs, ElabV3.exprPotentials]

/-- Calls a pass writes around an operand, which generate no statement about it. -/
def castName (f : String) : Bool := codecRank f == 0 &&
  (f == "address" || f == "bool" || f == "bytes" || f.startsWith "#abiBytes" || (castTy? f).isSome ||
    (List.range 257).any fun n => f == tyName .uint n || f == tyName .int n)

/-- Calls a pass writes around an operand that production declares as a statement of its own. -/
def hashName (f : String) : Bool := codecRank f == 0 &&
  (f == "keccak256" || f.startsWith "#bytesPrefix" || (bytesTy? f).isSome)

/-- The operators no pass writes: `/` by anything but a literal among them. -/
def outer : BinOp → RawExpr → Bool
  | .pow, _ | .and, _ | .or, _ => true
  | .div, .num _ => false
  | .div, _ => true
  | _, _ => false

mutual
/-- The nesting of the nodes no pass writes. -/
def nest : RawExpr → Nat
  | .num _ | .name _ | .bool _ | .env _ => 0
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => nest a
  | .index a b => 1 + max (nest a) (nest b)
  | .binop op a b => (if outer op b then 1 else 0) + max (nest a) (nest b)
  | .ternary c a b | .modular _ c a b => max (nest c) (max (nest a) (nest b))
  | .assign a b | .opAssign _ a b => 1 + max (nest a) (nest b)
  | .call f args => (if castName f || hashName f then 0 else 1) + nests args
  | .named _ _ args => 1 + nests args
  | .tuple args => nests args
/-- The maximum nesting of a list. -/
def nests : List RawExpr → Nat
  | [] => 0
  | a :: args => max (nest a) (nests args)
end

/-- What a node outside the first `N` levels adds. -/
def gate (N n v : Nat) : Nat := if n < N then 0 else v

/-- What a call that no pass writes around its operand reserves; `#bytesIndex(b, i, n)`, which
`bytesPure` writes for `b[i]`, only what `b[i]` does, and a literal of bytes, which a power loop and
a dispatch write, little. -/
def seat (C : Contract) (f : String) (args : Nat) : Nat :=
  if f = bytesIndexName then 8 else if f = bytesLitName then 1024 else
    unit C * 4096 ^ (ElabCallHeight.cost f + 2) + if f = callValueName then args else 0

mutual
/-- The weight of the parts of an expression whose nesting is at least `N`. -/
def layer (C : Contract) (N : Nat) : RawExpr → Nat
  | .num _ | .name _ | .bool _ | .env _ => gate N 0 1
  | .field a _ => gate N (nest a) (8 + layer C N a)
  | .unop _ a | .incDec _ a | .newArr _ a => gate N (nest a) (1 + layer C N a)
  | .index a b => gate N (1 + max (nest a) (nest b)) (8 + max (layer C N a) (layer C N b))
  | .binop op a b => gate N ((if outer op b then 1 else 0) + max (nest a) (nest b))
      ((if outer op b then (if op = .div then 8 else 4096 ^ 2) else 1) +
        max (layer C N a) (layer C N b))
  | .ternary c a b => gate N (max (nest c) (max (nest a) (nest b)))
      (4096 * (2 + max (layer C N c) (max (layer C N a) (layer C N b))))
  | .assign a b => gate N (1 + max (nest a) (nest b)) (4096 ^ 2 + max (layer C N a) (layer C N b))
  | .opAssign _ a b => gate N (1 + max (nest a) (nest b)) (4096 ^ 4 + max (layer C N a) (layer C N b))
  | .modular _ a b k => gate N (max (nest a) (max (nest b) (nest k)))
      (1 + max (layer C N a) (max (layer C N b) (layer C N k)))
  | .call f args => gate N ((if castName f || hashName f then 0 else 1) + nests args)
      (if castName f then 1 + layers C N args else if hashName f then 4096 * (2 + layers C N args)
        else seat C f args.length + layers C N args)
  | .named f ns args => gate N (1 + nests args)
      (2 + seat C f (max ns.length (C.structFields f).length) + layers C N args)
  | .tuple args => gate N (nests args) (1 + layers C N args)
/-- The maximum weight of a list. -/
def layers (C : Contract) (N : Nat) : List RawExpr → Nat
  | [] => 0
  | a :: args => max (layer C N a) (layers C N args)
end

/-- A pass left `e'` of `e`: it nests no deeper, neither do the calls and operators that count, and at
the deepest level it weighs at most `P` times as much. -/
def Pass [Ranks] (C : Contract) (P : Nat) (e e' : RawExpr) : Prop :=
  ∀ N, nest e ≤ N → nest e' ≤ N ∧ codec e' ≤ codec e ∧ layer C N e' ≤ P * layer C N e

variable {C : Contract} {N : Nat}

theorem seat_pos (C : Contract) (f : String) (n : Nat) : 1 ≤ seat C f n := by
  have := Nat.mul_pos (n := unit C) (by unfold unit; omega)
    (Nat.pow_pos (n := ElabCallHeight.cost f + 2) (show 0 < 4096 by decide))
  unfold seat; repeat' split
  all_goals omega

theorem seat_mono (C : Contract) (f : String) {n m : Nat} (h : n ≤ m) : seat C f n ≤ seat C f m := by
  unfold seat; repeat' split
  all_goals omega

/-- Below its level nothing is weighed. -/
theorem layer_low {e : RawExpr} (h : nest e < N) : layer C N e = 0 := by
  cases e <;> simp only [nest] at h <;> simp only [layer, gate, if_pos h]

/-- At its own level an expression weighs something. -/
theorem layer_pos {e : RawExpr} (h : nest e = N) : 0 < layer C N e := by
  cases e <;> simp only [nest] at h <;> simp only [layer, gate, h, Nat.lt_irrefl, if_false]
  case call f args =>
    have := seat_pos C f args.length
    split <;> (try split) <;> omega
  case binop => split <;> (try split) <;> omega
  all_goals omega

private theorem width_codec : (List.range 257).all (fun n =>
    codecRank (tyName .uint n) == 0 && codecRank (tyName .int n) == 0) = true := by decide +kernel

theorem cast_width (p : PrimTy) (hp : p = .int ∨ p = .uint) (n : Nat) : castName (tyName p n) = true := by
  have hm : min n 256 ∈ List.range 257 := List.mem_range.mpr (by omega)
  have eq : tyName p n = tyName p (min n 256) := by
    unfold tyName
    by_cases h : n < 256
    · rw [Nat.min_eq_left (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  have free := List.all_eq_true.mp width_codec _ hm
  have named : (List.range 257).any (fun k => tyName p n == tyName .uint k || tyName p n == tyName .int k) :=
    List.any_eq_true.mpr ⟨_, hm, by rcases hp with rfl | rfl <;> simp [← eq]⟩
  have own : (codecRank (tyName p (min n 256)) == 0) = true := by
    simp only [Bool.and_eq_true] at free
    rcases hp with rfl | rfl
    · exact free.2
    · exact free.1
  unfold castName
  rw [named, Bool.or_true, Bool.and_true, eq, own]

/-- One rewritten node: it nests no deeper and adds at most `k`, nothing where nothing was. -/
def Wrap [Ranks] (C : Contract) (k : Nat) (e e' : RawExpr) : Prop :=
  codec e' ≤ codec e ∧ ∀ N, nest e ≤ N → nest e' ≤ N ∧ layer C N e' ≤ layer C N e + k

theorem uint_cast : castName "uint" = true := cast_width .uint (.inr rfl) 256
theorem int_cast : castName "int" = true := cast_width .int (.inl rfl) 256
theorem intN_cast (n : Nat) : castName (tyName .int n) = true := cast_width .int (.inl rfl) n

theorem cast_rank [Ranks] {f : String} (h : castName f = true) : Ranks.call f = 0 := by
  simp only [castName, Bool.and_eq_true, beq_iff_eq] at h; exact Ranks.free h.1
theorem hash_rank [Ranks] {f : String} (h : hashName f = true) : Ranks.call f = 0 := by
  simp only [hashName, Bool.and_eq_true, beq_iff_eq] at h; exact Ranks.free h.1
theorem uint_rank [Ranks] : Ranks.call "uint" = 0 := Ranks.free rfl
theorem int_rank [Ranks] : Ranks.call "int" = 0 := Ranks.free rfl
theorem intN_rank [Ranks] (n : Nat) : Ranks.call (tyName .int n) = 0 := cast_rank (intN_cast n)

/-- An operator that adds no level has no rank. -/
theorem outer_rank [Ranks] {op : BinOp} {e : RawExpr} (h : outer op e = false) : opRank op = 0 := by
  cases op <;> first | rfl | cases h

theorem layer_facts (C : Contract) (N : Nat) (e : RawExpr) :
    nest e < N ∧ layer C N e = 0 ∨ N ≤ nest e :=
  (Nat.lt_or_ge (nest e) N).imp_left fun h => ⟨h, layer_low h⟩

/-- `simp` with the definitions, then `omega` in each case. -/
scoped macro "weigh" : tactic => `(tactic|
  (simp only [nest, nests, layer, layers, gate, outer, uint_cast, int_cast, intN_cast, Bool.true_or,
     Bool.false_eq_true, if_false, if_true, Nat.max_zero, Nat.zero_add] at *
   repeat' split
   all_goals omega))

/-- `simp` with `codec` over the names a pass writes, then `omega`. -/
scoped macro "ranks" : tactic => `(tactic|
  (simp only [codec_eqs, codecs_eqs, opRank, uint_rank, int_rank, intN_rank, Nat.zero_add, Nat.max_zero] at *; try omega))

theorem wrap_refl [Ranks] (e : RawExpr) (k : Nat) : Wrap C k e e :=
  ⟨Nat.le_refl _, fun _ h => ⟨h, Nat.le_add_right ..⟩⟩

end Solidity.ElabKnotLaws.RankPotential
