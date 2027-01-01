import Solidity.Examples.Benchmark.Bytes.Bytes32Cast
import Solidity.Examples.Benchmark.Bytes.EncodePackedLength
import Solidity.Examples.TotalSpecs.Support
import Solidity.Lowering.V08.SelectorObservations
import Solidity.Source.ValueProgress
import Solidity.Yul.DirtyReadback
import Solidity.Yul.Views.MemoryScalarCodec

/-!
# Total specifications of `EncodePackedLength` and `Bytes32Cast`

Total specifications with `requires true` and frame `true` for the two stateless benchmark ports,
with Source encoder and cast laws. The calculus diamonds accept exhaustion (decision 15).

* `encodePacked_length`: the packed length of static value types is the sum of their widths.
  It excludes functions (`externalFn_stuck`) and newtypes (`udvt_padded`).
* `documented_total` (18) and `packedValues_total` (5). For `packedValues_encoded`, symbolic
  execution checks the folded width sum and the encoder law identifies it with the byte count.
* `packedValues_injective`, and `dynamic_collision`: not so with `bytes` arguments.
* The casts are inverse and injective on the Source semantics' bytes (`uint_bytes_uint`,
  `bytes_uint_bytes`, `toBytes32_injective`, `toUint256_injective`), and in calculus diamonds
  (`toUint256_toBytes32`, `toBytes32_toUint256`, `toBytes32_apart`, `toUint256_apart`), where
  the calculus has a `bytes32` as its number: the contract specifications are about numbers.
-/

namespace Solidity.Examples.TotalSpecs.PackedBytes

open scoped Scoped

namespace EncodePackedLength
section Encoder
open Solidity.Source
open Solidity.Roadmap (Bytes)

/-- The static value types of the law: all but functions and user-defined value types
(`udvt_padded`). -/
def packedValue : STy → Bool
  | .int _ | .bool | .address _ | .fixedBytes .. | .fixed _ | .enum _ | .contract _ => true
  | _ => false

variable {E : Env} {Γ : RCtx}

theorem loc_none {τ : STy} (h : packedValue τ = true) : τ.loc? = none := by
  cases τ <;> first | rfl | cases h

/-- One value: the encoder returns, with as many bytes as the type is wide. -/
theorem encodeOne_length (F : Fr) (n : Nat) {τ : STy} (h : packedValue τ = true)
    (v : RVal E.layout τ) : ∃ bs : Bytes, bs.length = τ.packedWidth ∧
      (encodeOne F n true v : EM E Γ _) = pure (false, bs) := by
  cases v with
  | val x =>
    cases x with
    | bool | address | contract | enum =>
      exact ⟨_, by simp only [List.length_drop, wordBytes_length, STy.packedWidth], rfl⟩
    | @int t | @fixed t =>
      refine ⟨_, ?_, rfl⟩
      have := t.valid
      simp only [List.length_drop, wordBytes_length, STy.packedWidth]
      omega
    | @fixedBytes k hk =>
      refine ⟨_, ?_, rfl⟩
      simp only [List.length_take, wordBytes_length, STy.packedWidth]
      omega
    | udvt | internalFn | externalFn => cases h
    | memRef hl | storRef hl | cdRef hl => rw [loc_none h] at hl; cases hl
  | _ => cases h

/-- **The general law**, by the structure of the encoder: `abi.encodePacked` of any list of
these value types returns, with as many bytes as the types are wide together. -/
theorem encodePacked_length (F : Fr) (n : Nat) : {τs : List STy} →
    (∀ τ ∈ τs, packedValue τ = true) → (vs : RVals E.layout τs) →
    ∃ bs : Bytes, bs.length = (τs.map STy.packedWidth).sum ∧
      (encodeVals F n true vs : EM E Γ _) = pure bs := by
  have parts : {τs : List STy} → (∀ τ ∈ τs, packedValue τ = true) → (vs : RVals E.layout τs) →
      ∃ ps : List (Bool × Bytes),
        (ps.foldr (fun p acc => p.2 ++ acc) []).length = (τs.map STy.packedWidth).sum ∧
        (encodeParts F n true vs : EM E Γ _) = pure ps := by
    intro τs h vs
    induction τs with
    | nil => cases vs; exact ⟨[], rfl, rfl⟩
    | cons τ τs ih =>
      cases vs with
      | cons v vs =>
        obtain ⟨b, hb, eb⟩ := encodeOne_length (Γ := Γ) F n (h τ (.head _)) v
        obtain ⟨ps, hp, ep⟩ := ih (fun σ m => h σ (.tail _ m)) vs
        refine ⟨(false, b) :: ps, ?_, ?_⟩
        · simp only [List.foldr_cons, List.length_append, hb, hp, List.map_cons, List.sum_cons]
        · simp only [encodeParts, eb, ep, pure_bind]
  intro τs h vs
  obtain ⟨ps, hp, ep⟩ := parts h vs
  exact ⟨_, hp, by simp only [encodeVals, ep, pure_bind, if_true]⟩

def int16 : IntTy := ⟨true, 16, by decide⟩
def uint16 : IntTy := ⟨false, 16, by decide⟩
abbrev bytes1 : STy := .fixedBytes 1 (by decide)

/-- The arguments of `packedValues`. -/
def args {D : Layout} (a : Source.Val D (.int int16)) (b : Source.Val D bytes1) (c : Source.Val D (.int uint16)) :
    RVals D [.int int16, bytes1, .int uint16] := .cons (.val a) (.cons (.val b) (.cons (.val c) .nil))

/-- Their packed bytes: the low two of the `int16`'s word, the high one of the `bytes1`'s,
the low two of the `uint16`'s. -/
def packed (a : Int) (b : Bytes) (c : Int) : Bytes :=
  (beBytes 32 (intWord a).val).drop 30 ++
    ((wordBytes (toWord (beValue (b ++ List.replicate (32 - b.length) 0)))).take 1 ++
      ((beBytes 32 (intWord c).val).drop 30 ++ []))

theorem encodeOne_int (F : Fr) (n : Nat) {t : IntTy} {a : Int} (h) :
    (encodeOne F n true (.val (.int a h) : RVal E.layout (.int t)) : EM E Γ _) =
      pure (false, (wordBytes (intWord a)).drop (32 - t.bits / 8)) := rfl

theorem encodeOne_fixedBytes (F : Fr) (n : Nat) {k : Nat} {hk} {b : Bytes} (h) :
    (encodeOne F n true (.val (.fixedBytes b h) : RVal E.layout (.fixedBytes k hk)) : EM E Γ _) =
      pure (false,
        (wordBytes (toWord (beValue (b ++ List.replicate (32 - b.length) 0)))).take k) := rfl

theorem encode_args (F : Fr) (n : Nat) {a c : Int} {b : Bytes} (ha hb hc) :
    (encodeVals F n true (args (D := E.layout) (.int a ha) (.fixedBytes b hb) (.int c hc)) :
      EM E Γ _) = pure (packed a b c) := by
  simp only [encodeVals, args, encodeParts, encodeOne_int, encodeOne_fixedBytes, pure_bind,
    if_true, List.foldr_cons, List.foldr_nil, packed, wordBytes, int16, uint16, Nat.reduceDiv,
    Nat.reduceSub]

theorem beBytes_drop (j k n : Nat) : (beBytes (j + k) n).drop j = beBytes k n := by
  rw [Lowering.V08.SelectorObservations.beBytes_split]
  exact List.drop_left' (beBytes_length j _)

/-- Equal low bytes: equal numbers modulo their width. -/
theorem mod_eq_of_beBytes {k m n : Nat} (h : beBytes k m = beBytes k n) :
    m % 256 ^ k = n % 256 ^ k := by
  have hp : 0 < 256 ^ k := Nat.pow_pos (by decide)
  rw [← Lowering.V08.beBytes_mod k m, ← Lowering.V08.beBytes_mod k n] at h
  replace h := congrArg beValue h
  rwa [beValue_beBytes _ _ (Nat.mod_lt _ hp), beValue_beBytes _ _ (Nat.mod_lt _ hp)] at h

theorem fixedBytes_take {k : Nat} {bs : List UInt8} (hk : k ≤ 32) (h : bs.length = k) :
    (wordBytes (toWord (beValue (bs ++ List.replicate (32 - bs.length) 0)))).take k = bs := by
  rw [Yul.Views.wordBytes_toWord_padded bs (by omega)]
  exact List.take_left' h

/-- **`abi.encodePacked` is injective at `(int16, bytes1, uint16)`**: runs from the same
state (which always return, `encodePacked_length`) with one result have the same arguments. -/
theorem packedValues_injective (F : Fr) (n : Nat) (s : EMState E Γ)
    {a a' : Source.Val E.layout (.int int16)} {b b' : Source.Val E.layout bytes1}
    {c c' : Source.Val E.layout (.int uint16)}
    (h : (encodeVals F n true (args a b c)).run s = (encodeVals F n true (args a' b' c')).run s) :
    a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨a, ha, rfl⟩ := a.eq_int
  obtain ⟨a', ha', rfl⟩ := a'.eq_int
  obtain ⟨b, hb, rfl⟩ := b.eq_fixedBytes
  obtain ⟨b', hb', rfl⟩ := b'.eq_fixedBytes
  obtain ⟨c, hc, rfl⟩ := c.eq_int
  obtain ⟨c', hc', rfl⟩ := c'.eq_int
  rw [encode_args, encode_args] at h
  replace h : packed a b c = packed a' b' c' := Except.ok.inj (congrArg Prod.fst h)
  rw [packed, packed, beBytes_drop 30 2, beBytes_drop 30 2, beBytes_drop 30 2, beBytes_drop 30 2,
    fixedBytes_take (by decide) hb, fixedBytes_take (by decide) hb', List.append_nil,
    List.append_nil] at h
  obtain ⟨h1, h⟩ := List.append_inj h (by rw [beBytes_length, beBytes_length])
  obtain ⟨h2, h3⟩ := List.append_inj h (by rw [hb, hb'])
  subst h2
  replace h1 := mod_eq_of_beBytes h1
  replace h3 := mod_eq_of_beBytes h3
  have la : -((2 ^ 15 : Nat) : Int) ≤ a ∧ a ≤ ((2 ^ 15 - 1 : Nat) : Int) := ha
  have la' : -((2 ^ 15 : Nat) : Int) ≤ a' ∧ a' ≤ ((2 ^ 15 - 1 : Nat) : Int) := ha'
  have lc : 0 ≤ c ∧ c ≤ ((2 ^ 16 - 1 : Nat) : Int) := hc
  have lc' : 0 ≤ c' ∧ c' ≤ ((2 ^ 16 - 1 : Nat) : Int) := hc'
  simp only [intWord, toWord] at h1 h3
  obtain rfl : a = a' := by omega
  obtain rfl : c = c' := by omega
  exact ⟨rfl, rfl, rfl⟩

/-- `type Small is uint8;` -/
def smallEnv : Env := ⟨[⟨.udvt, "Small", none, true, .udvt "Small" (.int false 8 (by decide))⟩]⟩

/-- **Outside the law**: `abi.encodePacked` of a `Small` over `uint8`, which the typing admits
(`STy.abiArg`), takes 32 bytes here. -/
theorem udvt_padded (F : Fr) (n : Nat) :
    Source.AbiKind.argsOK smallEnv.isBase smallEnv.mapFree .encodePacked [.udvt ⟨none, "Small"⟩] = true ∧
    (encodeVals F n true (.cons (.val (.udvt (.int 7 (by decide)))) .nil :
      RVals smallEnv.layout [.udvt ⟨none, "Small"⟩]) : EM smallEnv Γ _) =
        pure (List.replicate 31 0 ++ [7]) := ⟨rfl, rfl⟩

/-- The typing admits an external function, but the packed encoder gets stuck. -/
theorem externalFn_stuck (F : Fr) (n : Nat) :
    Source.AbiKind.argsOK E.isBase E.mapFree .encodePacked [.fn true [] [] none] = true ∧
    (encodeVals F n true (.cons (.val (.externalFn F.this [0,0,0,0] rfl)) .nil :
      RVals E.layout [.fn true [] [] none]) : EM E Γ _) =
        EM.halt (.stuck "not ABI-encodable") := ⟨rfl, rfl⟩

/-- A memory holding `"a"`, `"bc"`, `"ab"` and `"c"`, at the addresses `0` to `3`. -/
def strings {D : Layout} : Source.Heap D :=
  [[97], [98, 99], [97, 98], [99]].foldl
    (fun h bs => (h.alloc ⟨.bytes .memory, .bytes bs⟩).1) .empty

/-- Two `bytes memory` arguments, the objects at `p` and `q`. -/
def pair {D : Layout} (p q : Nat) : RVals D [.bytes .memory, .bytes .memory] :=
  .cons (.val (.memRef rfl p)) (.cons (.val (.memRef rfl q)) .nil)

/-- **No injectivity with dynamic arguments**: the encoder at `bytes memory`
objects holding `"a"`, `"bc"` and at others holding `"ab"`, `"c"` reads different arguments (the first two
runs) and returns the same bytes, `"abc"` (the last two). -/
theorem dynamic_collision (F : Fr) (n : Nat) (l : Locals E.layout Γ) (s : St E) :
    let y : EMState E Γ := (l, { s with heap := strings })
    (encodeParts F n true (pair 0 1)).run y = (.ok [(true, [97]), (true, [98, 99])], y) ∧
    (encodeParts F n true (pair 2 3)).run y = (.ok [(true, [97, 98]), (true, [99])], y) ∧
    (encodeVals F n true (pair 0 1)).run y = (.ok [97, 98, 99], y) ∧
    (encodeVals F n true (pair 2 3)).run y = (.ok [97, 98, 99], y) := ⟨rfl, rfl, rfl, rfl⟩

end Encoder
open Solidity.Examples.Benchmark.Bytes.EncodePackedLength
local instance : InContract := ⟨EncodePackedLength⟩

def documentedCall : Fml EncodePackedLength [] := dl!{ [ uint n = documented(); ] true }
def packedValuesCall : Fml EncodePackedLength [] :=
  dl!{ [ uint n = packedValues(int16(a), bytes1(b), uint16(c)); ] true }

/-- Total specification of `documented` with result 18 on normal completion. -/
theorem documented_total :
    TotalSpec (call_part% 1 documentedCall) (call_part% 2 documentedCall)
      cdlIn![]{ true }
      cdlIn![old, oldNet, uint n]{ n = 18 }
      cdlIn![old, oldNet, uint n]{ true } := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 documentedCall) ?_, fun _ h => absurd trivial h⟩
  sol_symex; sol_decide

/-- Casting a local `int` to `uint256` evaluates successfully. -/
theorem toUint_ok {C : Contract} {Γ : Ctx} (σ : State C Γ) (i : Idx Γ (.val .int)) :
    ∃ d, (Val.unop .toUint rfl rfl (.simple (.local i)) : Val C Γ .uint).evalT σ = .ok d := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp
    (Solidity.Decide.toUint_isSome rfl ((Simple.local i : Simple C Γ .int).evalT σ))
  exact ⟨d, congrArg TRes.ofOpt hd⟩

/-- Prepend a successful local initializer to a diamond contract. -/
theorem contract_declThen {C : Contract} {Γ Γ' rs ps Γf : Ctx} {ret : CallRet Γ rs Γ'}
    {p : PrimTy} {x : Var} {v : Val C (rs ++ ps) p} {P : Prog C (.val p :: (rs ++ ps)) Γf}
    {req : Fml C ps} {ens : Fml C (rs ++ (Olds ++ ps))} (ψ : Fml C Γf)
    (hv : ∀ σ, ∃ d, v.evalT σ = .ok d)
    (h : ∀ σ, holds σ (.modal .diamond P .nil ψ))
    (hψ : ∀ n s (τ : State C Γf), holds τ ψ →
      holds ((τ.drop (Prog.cons (.declLocal p x (some v)) P).ext).withOlds rs n s) ens) :
    FunContract ret (.cons (.declLocal p x (some v)) P) req ens .diamond := by
  intro σ _
  have hb : holds (ret.enterT σ).st
      (.modal .diamond (.cons (.declLocal p x (some v)) P) .nil ψ) := by
    rw [holds_modal_cons_iff]
    obtain ⟨d, hd⟩ := hv (ret.enterT σ).st
    unfold Stmt.runSt
    rw [show Stmt.run (ret.enterT σ).st (.declLocal p x (some v)) =
      (v.evalT (ret.enterT σ).st).bind _ from rfl, hd]
    exact ⟨h _, nofun⟩
  rw [holds_modal_iff] at hb
  unfold Prog.runSt at hb
  revert hb
  cases Prog.run (ret.enterT σ).st (.cons (.declLocal p x (some v)) P) with
  | ok o => exact fun hb => ⟨hψ _ _ _ hb.1, nofun⟩
  | error e => exact fun hb => ⟨hb.1, fun he => hb.2 (by cases he; rfl)⟩

/-- Validity at the five locals after the first statement, from the closed formula. -/
theorem valid_locals {C : Contract} {a b c n w : Var}
    {φ : Fml C [.val .uint, .val .uint, .val .uint, .val .uint, .val .int]}
    (h : Fml.Valid (.all a .int (.all b .uint (.all c .uint (.all n .uint (.all w .uint φ)))))) (σ) :
    holds σ φ :=
  h (σ.withEnv ()) σ.env.2.2.2.2.1 σ.env.2.2.2.1 σ.env.2.2.1 σ.env.2.1 σ.env.1

/-- `n = k`, for the return `n` of `packedValues`. -/
def returns (k : Nat) (h : PrimTy.uint.inRange k = true) :
    Fml EncodePackedLength ([.val .uint] ++ (Olds ++ [.val .uint, .val .uint, .val .int])) :=
  .eq (.pvV .here) (.app0 (.lit (PrimTy.ofLit (p := .uint) k h)))

/-- The total contract for a given packed length. -/
abbrev lengthSpec (k : Nat) (h : PrimTy.uint.inRange k = true) : Prop :=
  TotalSpec (call_part% 1 packedValuesCall) (call_part% 2 packedValuesCall)
    cdlIn![int se1, uint se2, uint se3]{ true } (returns k h)
    cdlIn![int se1, uint se2, uint se3, old, oldNet, uint n]{ true }

/-- Use the encoder's length equality in the calculus postcondition. -/
private theorem packedValues_spec_length {E : Source.Env} {Γ : Source.RCtx} (F : Source.Fr) (n : Nat)
    (a : Source.Val E.layout (.int int16)) (b : Source.Val E.layout bytes1)
    (c : Source.Val E.layout (.int uint16)) :
    ∃ bs, (Source.encodeVals F n true (args a b c) : Source.EM E Γ _) = pure bs ∧ bs.length = 5 ∧ ∃ h,
      lengthSpec bs.length h := by
  obtain ⟨bs, hl, he⟩ := encodePacked_length (Γ := Γ) F n
    (τs := [.int int16, bytes1, .int uint16]) (by simp [packedValue]) (args a b c)
  let width := ([.int int16, bytes1, .int uint16].map Source.STy.packedWidth).sum
  have folded : width = 5 := rfl
  have hr : PrimTy.uint.inRange bs.length = true := by rw [show bs.length = 5 from hl]; rfl
  let retIdx := Idx.ext (t := .val .uint) .here (call_part% 2 packedValuesCall).ext
  refine ⟨bs, he, hl, hr, contract_declThen
    (.eq (.pvV retIdx) (.app0 (.lit (PrimTy.ofLit (p := .uint) 5 rfl))))
    (fun σ => toUint_ok σ _) ?_ ?_, fun _ h => absurd trivial h⟩
  case refine_2 =>
    intro _ _ τ h
    refine ⟨(holds_eq_pvV_lit _ .here (PrimTy.ofLit .uint bs.length hr)).mpr ?_, trivial⟩
    change TEnv.get .here (TEnv.drop (call_part% 2 packedValuesCall).ext τ.env) = _
    rw [← TEnv.get_ext_drop]
    exact ((holds_eq_pvV_lit _ retIdx _).mp h).trans (Subtype.ext
      (congrArg Int.ofNat (folded.symm.trans hl.symm)))
  case refine_1 =>
    clear hr folded width hl he bs a b c F n
    refine valid_locals (a := .user "a") (b := .user "b") (c := .user "c") (n := .user "n") (w := .user "w") ?_
    dsimp [retIdx]
    sol_symex; sol_decide

/-- Total specification of `packedValues` with result 5 on normal completion. -/
theorem packedValues_total :
    TotalSpec (call_part% 1 packedValuesCall) (call_part% 2 packedValuesCall)
      cdlIn![int se1, uint se2, uint se3]{ true }
      cdlIn![int se1, uint se2, uint se3, old, oldNet, uint n]{ n = 5 }
      cdlIn![int se1, uint se2, uint se3, old, oldNet, uint n]{ true } := by
  obtain ⟨bs, _, hl, hs⟩ := packedValues_spec_length (E := ⟨[]⟩) (Γ := [])
    {this := 0, sender := 0, value := 0, static := false, contract := ""} 0
    (.int 0 (by decide)) (.fixedBytes [0] rfl) (.int 0 (by decide))
  rw [hl] at hs
  exact hs.choose_spec

/-- For every typed Source triple, the total specification equates the normal result to the encoder's byte count. -/
theorem packedValues_encoded {E : Source.Env} {Γ : Source.RCtx} (F : Source.Fr) (n : Nat)
    (a : Source.Val E.layout (.int int16)) (b : Source.Val E.layout bytes1)
    (c : Source.Val E.layout (.int uint16)) :
    ∃ bs, (Source.encodeVals F n true (args a b c) : Source.EM E Γ _) = pure bs ∧ ∃ h,
      lengthSpec bs.length h := by
  obtain ⟨bs, he, _, hs⟩ := packedValues_spec_length (Γ := Γ) F n a b c
  exact ⟨bs, he, hs⟩

end EncodePackedLength

namespace Bytes32Cast
section Casts
open Solidity.Source
open Solidity.Source.STy (bytes32)

variable {D : Layout}

abbrev uint256 : STy := .int .u256

theorem fitBytes_self {n : Nat} {bs : List UInt8} (h : bs.length = n) : fitBytes n bs = bs :=
  List.take_left' h

/-- `uint256(bytes32(x)) = x`. -/
theorem uint_bytes_uint (x : Source.Val D uint256) :
    (convExplicitVal bytes32 x >>= convExplicitVal uint256) = .ok x := by
  obtain ⟨x, h, rfl⟩ := x.eq_int
  have hw : wrapBits false 256 x = x := Yul.DirtyReadback.intWrap_of_range .u256 x h
  have hx : 0 ≤ x ∧ x ≤ ((2 ^ 256 - 1 : Nat) : Int) := h
  show Except.ok (intWrap .u256 (bytesNat (fitBytes 32 (natBytes 32 (wrapBits false 256 x).toNat)))) = _
  have hv : bytesNat (fitBytes 32 (natBytes 32 (wrapBits false 256 x).toNat)) = x.toNat := by
    rw [hw, natBytes, fitBytes_self (n := 32) (beBytes_length 32 _)]
    exact beValue_beBytes 32 _ (by omega)
  rw [hv]
  simp only [intWrap, Int.toNat_of_nonneg hx.1, Yul.DirtyReadback.intWrap_of_range .u256 x h]

/-- `bytes32(uint256(b)) = b`. -/
theorem bytes_uint_bytes (b : Source.Val D bytes32) :
    (convExplicitVal uint256 b >>= convExplicitVal bytes32) = .ok b := by
  obtain ⟨b, hb, rfl⟩ := b.eq_fixedBytes
  have lt := Yul.Views.scalar_beValue_bound b
  rw [hb] at lt
  have hw : IntTy.u256.wrap (beValue b : Int) = beValue b :=
    Yul.DirtyReadback.intWrap_of_range _ _ ⟨Int.natCast_nonneg _, by
      show (beValue b : Int) ≤ ((2 ^ 256 - 1 : Nat) : Int)
      omega⟩
  have hv : fitBytes 32 (natBytes 32 (wrapBits false 256 (IntTy.u256.wrap (beValue b))).toNat) = b := by
    rw [hw, show wrapBits false 256 (beValue b : Int) = beValue b from hw, Int.toNat_natCast, natBytes, fitBytes_self (beBytes_length 32 _)]
    have := Yul.Views.scalar_beBytes_value b
    rwa [hb] at this
  show Except.ok (mkBytes (natBytes 32 (wrapBits false 256 (IntTy.u256.wrap (beValue b))).toNat)) = _
  simp only [mkBytes, hv]

/-- `bytes32(·)` is injective: `uint256(·)` undoes it. -/
theorem toBytes32_injective {x y : Source.Val D uint256}
    (h : convExplicitVal bytes32 x = convExplicitVal bytes32 y) : x = y :=
  Except.ok.inj ((uint_bytes_uint x).symm.trans (h ▸ uint_bytes_uint y))

/-- `uint256(·)` is injective: `bytes32(·)` undoes it. -/
theorem toUint256_injective {b c : Source.Val D bytes32}
    (h : convExplicitVal uint256 b = convExplicitVal uint256 c) : b = c :=
  Except.ok.inj ((bytes_uint_bytes b).symm.trans (h ▸ bytes_uint_bytes c))

end Casts
open Solidity.Examples.Benchmark.Bytes.Bytes32Cast
local instance : InContract := ⟨Bytes32Cast⟩

def toBytes32Call : Fml Bytes32Cast [] := dl!{ [ bytes32 b = toBytes32(x); ] true }
def toUint256Call : Fml Bytes32Cast [] := dl!{ [ uint x = toUint256(b); ] true }
def uintRoundTripCall : Fml Bytes32Cast [] := dl!{ [ uint y = uintRoundTrip(x); ] true }
def bytesRoundTripCall : Fml Bytes32Cast [] := dl!{ [ bytes32 c = bytesRoundTrip(b); ] true }

/-- Postcondition equating the result word with the input word. -/
abbrev sameWord : Fml Bytes32Cast ([.val .uint] ++ (Olds ++ [.val .uint])) :=
  cdlIn![uint se1, old, oldNet, uint n]{ n = se1 }

/-- The total specification with `requires true` of the called function, by its body. -/
local macro "total_of_call " c:ident : tactic => `(tactic| (
  refine ⟨FunContract.ofValid' (args := call_part% 0 $c) ?_, fun _ h => absurd trivial h⟩
  sol_symex; sol_close))

/-- Total specification of `toBytes32` with numeric result `x` on normal completion. -/
theorem toBytes32_total :
    TotalSpec (call_part% 1 toBytes32Call) (call_part% 2 toBytes32Call)
      cdlIn![uint se1]{ true }
      sameWord
      cdlIn![uint se1, old, oldNet, uint n]{ true } := by total_of_call toBytes32Call

/-- Total specification of `toUint256` with numeric result `b` on normal completion. -/
theorem toUint256_total :
    TotalSpec (call_part% 1 toUint256Call) (call_part% 2 toUint256Call)
      cdlIn![uint se1]{ true }
      sameWord
      cdlIn![uint se1, old, oldNet, uint n]{ true } := by total_of_call toUint256Call

/-- Total specification of `uintRoundTrip` with result `x` on normal completion. -/
theorem uintRoundTrip_total :
    TotalSpec (call_part% 1 uintRoundTripCall) (call_part% 2 uintRoundTripCall)
      cdlIn![uint se1]{ true }
      sameWord
      cdlIn![uint se1, old, oldNet, uint n]{ true } := by total_of_call uintRoundTripCall

/-- Total specification of `bytesRoundTrip` with numeric result `b` on normal completion. -/
theorem bytesRoundTrip_total :
    TotalSpec (call_part% 1 bytesRoundTripCall) (call_part% 2 bytesRoundTripCall)
      cdlIn![uint se1]{ true }
      sameWord
      cdlIn![uint se1, old, oldNet, uint n]{ true } := by total_of_call bytesRoundTripCall

def toUint256_toBytes32Call : Fml Bytes32Cast [] :=
  dl!{ ⟨ b = toBytes32(x); y = toUint256(b); ⟩ y == x }

/-- Diamond for the composition, with `toUint256(toBytes32(x)) == x` on normal completion. -/
theorem toUint256_toBytes32 : ⊨ᶠ toUint256_toBytes32Call := by
  have h : TotalSpec (call_part% 1 toUint256_toBytes32Call) (call_part% 2 toUint256_toBytes32Call) _ _ _ :=
    ⟨toBytes32_total.normal, toBytes32_total.revert⟩
  unfold toUint256_toBytes32Call
  total_contract .pure h <;> (sol_symex; sol_close)

def toBytes32_toUint256Call : Fml Bytes32Cast [] :=
  dl!{ ⟨ x = toUint256(b); c = toBytes32(x); ⟩ c == b }

/-- Diamond for the composition, with `toBytes32(toUint256(b)) == b` on normal completion. -/
theorem toBytes32_toUint256 : ⊨ᶠ toBytes32_toUint256Call := by
  have h : TotalSpec (call_part% 1 toBytes32_toUint256Call) (call_part% 2 toBytes32_toUint256Call) _ _ _ :=
    ⟨toUint256_total.normal, toUint256_total.revert⟩
  unfold toBytes32_toUint256Call
  total_contract .pure h <;> (sol_symex; sol_close)

def toBytes32_apartCall : Fml Bytes32Cast [] :=
  dl!{ ⟨ b = toBytes32(x); c = toBytes32(y); ⟩ (b == c → x == y) }

/-- Diamond for two `toBytes32` calls, with injectivity on normal completion. -/
theorem toBytes32_apart : ⊨ᶠ toBytes32_apartCall := by
  have h : TotalSpec (call_part% 1 toBytes32_apartCall) (call_part% 2 toBytes32_apartCall) _ _ _ :=
    ⟨toBytes32_total.normal, toBytes32_total.revert⟩
  unfold toBytes32_apartCall
  total_contract .pure h <;> (sol_symex; sol_close)

def toUint256_apartCall : Fml Bytes32Cast [] :=
  dl!{ ⟨ x = toUint256(b); y = toUint256(c); ⟩ (x == y → b == c) }

/-- Diamond for two `toUint256` calls, with injectivity on normal completion. -/
theorem toUint256_apart : ⊨ᶠ toUint256_apartCall := by
  have h : TotalSpec (call_part% 1 toUint256_apartCall) (call_part% 2 toUint256_apartCall) _ _ _ :=
    ⟨toUint256_total.normal, toUint256_total.revert⟩
  unfold toUint256_apartCall
  total_contract .pure h <;> (sol_symex; sol_close)

end Bytes32Cast

/-- info: 'Solidity.Examples.TotalSpecs.PackedBytes.EncodePackedLength.documented_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms EncodePackedLength.documented_total
/-- info: 'Solidity.Examples.TotalSpecs.PackedBytes.EncodePackedLength.packedValues_encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms EncodePackedLength.packedValues_encoded
/-- info: 'Solidity.Examples.TotalSpecs.PackedBytes.EncodePackedLength.packedValues_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms EncodePackedLength.packedValues_injective
/-- info: 'Solidity.Examples.TotalSpecs.PackedBytes.EncodePackedLength.udvt_padded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms EncodePackedLength.udvt_padded
/-- info: 'Solidity.Examples.TotalSpecs.PackedBytes.EncodePackedLength.externalFn_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms EncodePackedLength.externalFn_stuck
/-- info: 'Solidity.Examples.TotalSpecs.PackedBytes.EncodePackedLength.packedValues_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms EncodePackedLength.packedValues_total
/-- info: 'Solidity.Examples.TotalSpecs.PackedBytes.EncodePackedLength.dynamic_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms EncodePackedLength.dynamic_collision
/-- info: 'Solidity.Examples.TotalSpecs.PackedBytes.Bytes32Cast.toBytes32_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Bytes32Cast.toBytes32_injective
/-- info: 'Solidity.Examples.TotalSpecs.PackedBytes.Bytes32Cast.toUint256_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Bytes32Cast.toUint256_injective
/-- info: 'Solidity.Examples.TotalSpecs.PackedBytes.Bytes32Cast.uintRoundTrip_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Bytes32Cast.uintRoundTrip_total
/-- info: 'Solidity.Examples.TotalSpecs.PackedBytes.Bytes32Cast.bytesRoundTrip_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Bytes32Cast.bytesRoundTrip_total
/-- info: 'Solidity.Examples.TotalSpecs.PackedBytes.Bytes32Cast.toUint256_toBytes32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Bytes32Cast.toUint256_toBytes32
/-- info: 'Solidity.Examples.TotalSpecs.PackedBytes.Bytes32Cast.toBytes32_toUint256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Bytes32Cast.toBytes32_toUint256
/-- info: 'Solidity.Examples.TotalSpecs.PackedBytes.Bytes32Cast.toBytes32_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Bytes32Cast.toBytes32_apart
/-- info: 'Solidity.Examples.TotalSpecs.PackedBytes.Bytes32Cast.toUint256_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Bytes32Cast.toUint256_apart
end Solidity.Examples.TotalSpecs.PackedBytes
