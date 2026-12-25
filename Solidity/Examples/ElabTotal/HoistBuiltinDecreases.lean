import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.CallEntry
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncodingNesting

/-! `BuiltinBounds` is satisfiable for every hoisted output (`simple`), but that
instance conflicts with a statement's descent to its initializer, which needs a
relation `R` bounding the outputs. `layered`, in `Nat × Nat`, meets the bounds of
every covered route together at one `R` (`Tame`; for raw slices, given `TamePrelude`)
and descends into loop bodies and initializers. That a production knot's outputs lie
in `Tame` is not proved here. Neither potential is `rankV3`, and nothing here proves
`Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.Examples.ElabTotal.HoistBuiltinDecreases
open Semantics ElabAgree ElabAgree.HoistBuiltinDecreases ElabCallHeight ElabCaptureProof

/-- Height on expressions and zero on statements. -/
def simple : Potential
  | .hoist e, _ => height e
  | _, _ => 0

theorem simple_bounds : BuiltinBounds (fun _ _ => True) simple where
  request _ _ _ := request_height
  statement _ e _ _ := height_pos e

/-- If every output is admitted, no potential also descends from a memory
declaration to its initializer: the hash input may be the call itself. -/
theorem unbounded_outputs_conflict {p : Potential} (B : BuiltinBounds (fun _ _ => True) p)
    (sc : ElabScope) :
    ¬∀ T x e, p (.hoist e) sc < p (.stmt (.declMemory T x (some e))) sc := fun init =>
  Nat.lt_asymm (init _ "x" _) (B.statement sc (.call "keccak256" [.num 0]) _
    (.hashBytes .keccak "x" trivial))

/-- The loop descent `encoding_unbounded` assumes holds for syntax size, so
its refutation is not vacuous. -/
theorem size_loop (a : RawLoopSpec) (c : RawExpr) (body : List RawStmt) (s : RawStmt)
    (h : s ∈ body) : sizeOf s < sizeOf (RawStmt.whileLoop a c body) := by
  have := List.sizeOf_lt_of_mem h
  simp only [RawStmt.whileLoop.sizeOf_spec]
  omega

/-! ## A potential in `Nat × Nat`

Its first component weighs only syntax that generates statements, so loops of
plain captures, however deep, stay below the expression that generated them. The
second is a height. -/
/-- Calls weigh thrice their `cost`; byte literals and the byte conversion encoders
emit weigh less. -/
def callWeight (f : String) : Nat := if f == "uint8" || f == bytesLitName then 1 else 3 * cost f

/-- A `#slice` not opened yet. -/
def isSlice : RawExpr → Bool
  | .call f args => f == "#slice" && args.length == 3
  | _ => false

/-- Whether the first argument is one. -/
def headSlice : List RawExpr → Bool
  | a :: _ => isSlice a
  | [] => false

/-- What decoding and slices add. A decoder's statements convert to any type name, so
its calls outweigh every conversion, told apart by their arity. Opening a raw slice
rewrites `#slice` inside it, so the forms reading one weigh their rewrites. -/
def decodeWeight (f : String) (args : List RawExpr) : Nat :=
  if f == abiDecodeName && args.length == 4 then 27
  else if f == "abi.decode" && headSlice args then 100
  else if f == "abi.decode" && args.length == 2 then 60
  else if f == "#sliceDecode" && args.length == 2 then 90
  else if f == "#slice" && args.length == 3 then 30 else 0

/-- What the index of `a[k]` pays when `a` is a `#slice`. -/
def indexWeight (a : RawExpr) : Nat := if isSlice a then 18 else 0

mutual
/-- The nesting of statement-generating syntax. -/
def generating : RawExpr → Nat
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => generating a
  | .index a b => max (generating a) (indexWeight a + generating b)
  | .binop op a b => (if op == .pow || op.shortCircuits then 4 else 0) +
      max (generating a) (generating b)
  | .assign a b | .opAssign _ a b => 3 + max (generating a) (generating b)
  | .ternary a b c => 1 + max (generating a) (max (generating b) (generating c))
  | .modular _ a b c => max (generating a) (max (generating b) (generating c))
  | .call f args => callWeight f + decodeWeight f args + generatings args
  | .named f _ args => callWeight f + 100 + generatings args
  | .tuple args => generatings args
  | .num _ | .name _ | .bool _ | .env _ => 0
/-- The maximum over a list. -/
def generatings : List RawExpr → Nat
  | [] => 0
  | a :: args => max (generating a) (generatings args)
end

mutual
/-- `c` per statement level above the largest `w` of the expressions within, on
the statements the covered routes generate. -/
def stmtWeight (w : RawExpr → Nat) (c : Nat) : RawStmt → Nat
  | .decl _ _ (some e) | .declMemory _ _ (some e) | .require e | .revertRaw e => c + w e
  | .assign l r | .opAssign _ l r => c + max (w l) (w r)
  | .ite e s t => c + max (w e) (max (stmtsWeight w c s) (stmtsWeight w c t))
  | .whileLoop _ e s => c + max (w e) (stmtsWeight w c s)
  | _ => c
/-- The maximum over a list. -/
def stmtsWeight (w : RawExpr → Nat) (c : Nat) : List RawStmt → Nat
  | [] => 0
  | s :: ss => max (stmtWeight w c s) (stmtsWeight w c ss)
end

/-- Generating syntax first, then height. -/
def layered : ElabV2.Call → ElabScope → Nat × Nat
  | .hoist e, _ => (generating e, height e)
  | .stmt s, _ => (stmtWeight generating 0 s, stmtWeight height 1 s)
  | _, _ => (0, 0)

/-- The hoisted values `layered` admits: no more generating syntax than the source. -/
def Tame (e a : RawExpr) : Prop := generating a ≤ generating e

theorem layered_trans : Transitive (Nat × Nat) := by
  rintro ⟨a, a'⟩ ⟨b, b'⟩ ⟨c, c'⟩ h h'
  have (x y : Nat × Nat) : WellFoundedRelation.rel x y ↔ Prod.Lex (· < ·) (· < ·) x y := Iff.rfl
  simp only [this, Prod.lex_def] at *
  omega

private theorem lex {x y : Nat × Nat} (h : x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2) :
    WellFoundedRelation.rel x y := (Prod.lex_def).mpr h

private theorem cost_pos (f : String) : 0 < cost f := by
  unfold cost; split <;> first | decide | (split <;> decide)

private theorem decodeWeight_le (f : String) (args : List RawExpr) :
    decodeWeight f args ≤ 100 := by
  unfold decodeWeight; repeat' split
  all_goals omega

@[simp] private theorem indexWeight_name (x : String) : indexWeight (.name x) = 0 := rfl

@[simp] private theorem indexWeight_index (a k : RawExpr) : indexWeight (.index a k) = 0 := rfl

private theorem indexWeight_le (e : RawExpr) : indexWeight e ≤ generating e := by
  unfold indexWeight isSlice
  split
  · split <;> simp_all [generating, decodeWeight, abiDecodeName]
    omega
  · exact Nat.zero_le _

private theorem callWeight_pos (f : String) : 0 < callWeight f := by
  have := cost_pos f
  unfold callWeight; split <;> omega

private theorem generating_mem {a : RawExpr} {args : List RawExpr} (h : a ∈ args) :
    generating a ≤ generatings args := by
  induction args with
  | nil => cases h
  | cons b args ih =>
    simp only [generatings]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

private theorem generatings_le {n : Nat} {args : List RawExpr}
    (h : ∀ a ∈ args, generating a ≤ n) : generatings args ≤ n := by
  induction args with
  | nil => exact Nat.zero_le _
  | cons b args ih =>
    have := h b List.mem_cons_self
    have := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    simp only [generatings]; omega

/-- A re-issued expression has no more generating syntax. -/
theorem request_generating {e a : RawExpr} (h : Request e a) :
    generating a ≤ generating e := by
  cases h with
  | operand h =>
    cases e <;> simp only [operands, List.mem_cons, List.not_mem_nil, or_false] at h
    case call f args => have := generating_mem h; simp only [generating]; omega
    all_goals first | (rcases h with rfl | rfl | rfl) | (rcases h with rfl | rfl) | subst h
    all_goals simp only [generating]; omega
  | named f ns args args' h =>
    have := generatings_le (n := generatings args) fun a ha => (h a ha).elim generating_mem
      (by rintro rfl; exact Nat.zero_le _)
    have := decodeWeight_le f args'
    simp only [generating]; omega
  | ecrecover args =>
    have : decodeWeight "abi.encode" args = 0 := rfl
    have : callWeight "ecrecover" = 6 ∧ callWeight "abi.encode" = 3 := ⟨rfl, rfl⟩
    simp only [generating]; omega

/-- A byte literal is one call on numbers. -/
private theorem lit_generating (bs : List Nat) : generating (.bytesLit bs) ≤ 1 := by
  have := generatings_le (n := 0) (args := bs.map RawExpr.num) (by
    intro a ha; obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact Nat.le_refl _)
  have : callWeight bytesLitName = 1 := rfl
  have : decodeWeight bytesLitName (bs.map RawExpr.num) = 0 := rfl
  simp only [RawExpr.bytesLit, generating]; omega

/-- An atom is plain, or a byte literal. -/
private theorem atom_generating {e : RawExpr} (h : CaptureAtom e) : generating e ≤ 1 := by
  rcases captureAtom_cases e h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨bs, rfl⟩
  case inr.inr.inr.inr => exact lit_generating bs
  all_goals simp only [generating]; omega

/-- Every generated statement has strictly less generating syntax. -/
theorem generated_generating {e : RawExpr} {s : RawStmt} (h : Generated Tame e s) :
    stmtWeight generating 0 s < generating e := by
  cases h with
  | power hx hy body hs =>
    have := atom_generating hx
    have := atom_generating hy
    cases body
    have := lit_generating ((Semantics.encodePanic 0x11).map UInt8.toNat)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;>
      simp [stmtWeight, stmtsWeight, generating, BinOp.shortCircuits] <;> omega
  | shortLeft b x short h =>
    simp only [Tame] at h
    simp only [stmtWeight, generating, short, Bool.or_true, if_true]; omega
  | @shortRight op a b x short =>
    simp only [stmtWeight, stmtsWeight, generating, short, Bool.or_true, if_true]
    split <;> simp only [generating] <;> omega
  | conditional h body hs =>
    simp only [Tame] at h
    cases body <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    all_goals first | (rcases hs with rfl | rfl) | subst hs
    all_goals simp only [stmtWeight, stmtsWeight, generating]; omega
  | assign l h held =>
    simp only [Tame] at h
    rcases held with rfl | held
    · simp only [stmtWeight, generating]; omega
    · have := atom_generating held; simp only [stmtWeight, generating]; omega
  | opAssign => simp only [stmtWeight, generating]; omega
  | @array T args x s hs =>
    have := callWeight_pos "#array"
    simp only [inlineArrayBody, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨a, i⟩, h, rfl⟩
    · simp only [stmtWeight, generating]; omega
    · have := generating_mem (List.fst_mem_of_mem_zipIdx h)
      simp only [stmtWeight, generating, indexWeight_name] at *; omega
  | @bytes f x args bs s _ hs =>
    have := callWeight_pos f
    simp only [bytesLiteralBody, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨a, i⟩, _, rfl⟩ <;>
      simp only [stmtWeight, generating, indexWeight_name] <;> omega
  | hashBytes kind x h =>
    have := callWeight_pos kind.toStr
    simp only [Tame] at h
    simp only [stmtWeight, generating, generatings]; omega
  | recoverBytes x h =>
    have : callWeight "ecrecover" = 6 ∧ callWeight "abi.encode" = 3 := ⟨rfl, rfl⟩
    simp only [Tame, generating, show ∀ n, decodeWeight "abi.encode" n = 0 from fun _ => rfl] at h
    simp only [stmtWeight, generating]; omega
  | hashWord kind =>
    have := callWeight_pos kind.toStr
    simp only [stmtWeight, generating]; omega

/-- `layered` meets the bounds of the structural routes, literals and hashes. -/
theorem layered_bounds {C : Contract} :
    BuiltinBoundsV2 (MemberRequest C) (Generated Tame) layered where
  request _ _ _ h := lex (by
    have := request_generating h.request; have := request_height h.request
    simp only [layered]; omega)
  statement _ _ _ h := lex (.inl (generated_generating h))

/-- The masking expression is seven levels above its argument, `erc7201` eight. -/
private theorem erc7201_height (a : RawExpr) :
    height (erc7201Synth a) < height (.call "erc7201" [a]) := by
  have : cost "erc7201" = 8 ∧ cost "uint256" = 1 ∧ cost "keccak256" = 1 ∧
    cost "abi.encode" = 1 := ⟨rfl, rfl, rfl, rfl⟩
  simp only [erc7201Synth, height, heights]; omega

/-- `layered` meets the bounds of the early built-ins. -/
theorem layered_early : BuiltinBoundsV2 EarlyRequest (EarlyGenerated Tame) layered where
  request _ e a h := lex (by
    cases h with
    | erc7201 a =>
      have := erc7201_height a
      have : callWeight "erc7201" = 24 ∧ callWeight "uint256" = 3 ∧
        callWeight "keccak256" = 3 ∧ callWeight "abi.encode" = 3 := ⟨rfl, rfl, rfl, rfl⟩
      left
      simp [layered, erc7201Synth, generating, generatings, decodeWeight, headSlice, isSlice,
        BinOp.shortCircuits]; omega
    | @prefixWord f a n w hf hn =>
      have := prefix_cost hf
      have : callWeight (tyName .uint (8 * n)) ≤ 3 :=
        (by decide : ∀ n ≤ 32, callWeight (tyName .uint (8 * n)) ≤ 3) n hn
      left
      simp [layered, generating, generatings, decodeWeight, headSlice, isSlice]; omega)
  statement _ _ _ h := lex (.inl (by
    cases h with
    | @prefixBytes f a a' x hf h =>
      have := prefix_cost hf
      have : generating (HoistBytesPrefix.operand a) ≤ generating a := by
        unfold HoistBytesPrefix.operand
        split
        · simp only [generating, generatings]; omega
        · exact Nat.le_refl _
      simp only [Tame] at h
      simp only [layered, stmtWeight, generating, generatings]; omega
    | @prefixStep f w b a n s hf hn hs =>
      have := prefix_cost hf
      have : callWeight "uint8" = 1 := rfl
      simp only [HoistBytesPrefix.stmts, List.mem_cons, List.mem_map] at hs
      rcases hs with rfl | ⟨i, _, rfl⟩ <;>
        simp [layered, HoistBytesPrefix.step, stmtWeight, stmtsWeight, generating, generatings,
          decodeWeight, headSlice, isSlice, BinOp.shortCircuits] <;> omega))
where
  prefix_cost {f : String} (hf : f.startsWith "#bytesPrefix" = true) : 4 ≤ callWeight f := by
    have : 2 ≤ cost f := by unfold cost; split <;> first | decide | simp [hf]
    have : (f == "uint8" || f == bytesLitName) = false := Bool.eq_false_iff.mpr fun h => by
      rcases Bool.or_eq_true _ _ ▸ h with h | h <;> rw [beq_iff_eq.mp h] at hf
      · exact absurd hf (by
          rw [HoistConditional.prefix_first_ne_export _ _ (by decide) (by decide)]; decide)
      · exact absurd hf (by unfold bytesLitName; decide)
    simp only [callWeight, this, Bool.false_eq_true, if_false]; omega

/-- An encoder's input has less generating syntax than the call, by up to
three levels of the call's weight. -/
theorem input_generating {f : String} {args : List RawExpr} {a : RawExpr} {n : Nat}
    (hf : n ≤ callWeight f) (hn : n ≤ 3) (h : EncodeInput (.call f args) a) :
    generating a + n ≤ generating (.call f args) := by
  cases h with
  | argument h | marked h =>
    have := generating_mem h; simp only [generating, generatings] at *; omega
  | member h | markedMember h =>
    have := generating_mem h; simp only [generating, generatings] at *; omega
  | number | receiver => simp only [generating, generatings]; omega
  | signature =>
    have : callWeight "abi.encodeWithSignature" = 9 ∧ callWeight "keccak256" = 3 := ⟨rfl, rfl⟩
    simp [generating, generatings, decodeWeight, headSlice, isSlice, BinOp.shortCircuits]; omega
  | functionValue => simp [generating, generatings, BinOp.shortCircuits]; omega

/-- Plain words weigh no more than their inputs. -/
private theorem word_generating {V : RawExpr → Prop} {n : Nat} (hV : ∀ v, V v → generating v ≤ n)
    {e : RawExpr} (h : Word V e) : generating e ≤ n := by
  induction h with
  | input h => exact hV _ h
  | num | name => exact Nat.zero_le _
  | cell => simp only [generating, indexWeight_name]; omega
  | @row e => have := indexWeight_le e; simp only [generating]; omega
  | @item e => have := indexWeight_le e; simp only [generating]; omega
  | arith plain => simp only [generating, plain, Bool.false_eq_true, if_false]; omega
  | _ => simp only [generating]; omega

private theorem stmts_le {n : Nat} {ss : List RawStmt}
    (h : ∀ s ∈ ss, stmtWeight generating 0 s ≤ n) : stmtsWeight generating 0 ss ≤ n := by
  induction ss with
  | nil => exact Nat.zero_le _
  | cons s ss ih =>
    have := h s List.mem_cons_self
    have := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    simp only [stmtsWeight]; omega

/-- Encoder statements weigh one conversion more, at any nesting of loops. -/
private theorem encoded_generating {V : RawExpr → Prop} {n : Nat}
    (hV : ∀ v, V v → generating v ≤ n) : ∀ {s : RawStmt}, Encoded V s →
      stmtWeight generating 0 s ≤ n + 1
  | _, .word T x k h => by
    have := word_generating hV h
    cases k <;> simp only [AbiKind.word, stmtWeight, generating] <;> omega
  | _, .memory T x h => by have := word_generating hV h; simp only [stmtWeight]; omega
  | _, .assign h h' => by
    have := word_generating hV h; have := word_generating hV h'
    simp only [stmtWeight]; omega
  | _, .byte m h h' => by
    have := word_generating hV h
    have := word_generating (n := 0) (fun _ h => h.elim) h'
    have : callWeight "uint8" = 1 := rfl
    simp [stmtWeight, generating, generatings, decodeWeight, headSlice, isSlice,
      BinOp.shortCircuits]; omega
  | _, .loop h body => by
    have := word_generating hV h
    have := stmts_le fun s hs => encoded_generating hV (body s hs)
    simp only [stmtWeight]; omega

/-- Inputs are shorter than their call. -/
private theorem input_height {e a : RawExpr} (h : EncodeInput e a) : height a < height e := by
  cases h with
  | @argument f args _ h | @marked f _ args _ h =>
    have := mem_height_le h; have := cost_pos f
    simp only [height, heights] at *; omega
  | @member f _ _ _ h | @markedMember f _ _ _ _ h =>
    have := mem_height_le h; have := cost_pos f
    simp only [height, heights] at *; omega
  | @number f _ a => have := cost_pos f; have := height_pos a; simp only [height, heights]; omega
  | receiver f => have := cost_pos f; simp only [height, heights]; omega
  | signature =>
    have : cost "abi.encodeWithSignature" = 3 ∧ cost "keccak256" = 1 := ⟨rfl, rfl⟩
    simp only [height, heights]; omega
  | functionValue =>
    have : cost "abi.encodeCall" = 4 := rfl
    simp only [height, heights]; omega

/-- `layered` meets the bounds of the encodings, at every `AbiTy`. -/
theorem layered_encode : BuiltinBoundsV2 EncodeInput (EncodeGenerated Tame) layered where
  request _ e a h := lex (by
    have := input_height h
    cases e with
    | call f args =>
      have := input_generating (callWeight_pos f) (by decide) h
      simp only [layered]; omega
    | _ => cases h)
  statement _ _ _ h := lex (.inl (by
    obtain ⟨hf, h⟩ := h
    rename_i s f args
    have weight : 3 ≤ callWeight f := by
      simp only [isEncoder, Bool.or_eq_true, beq_iff_eq] at hf
      unfold callWeight
      rw [if_neg (by
        rcases hf with ((rfl | rfl) | rfl) | ((rfl | rfl) | rfl) | rfl <;> decide)]
      exact Nat.mul_le_mul_left 3 (cost_pos f)
    have := encoded_generating (n := generating (.call f args) - 2) (fun v hv => by
      cases hv with
      | literal h => have := input_generating weight (Nat.le_refl _) h; omega
      | hoisted h r =>
        have := input_generating weight (Nat.le_refl _) h; simp only [Tame] at r; omega
      | atom h => have := atom_generating h; simp only [generating]; omega) h
    simp only [layered, generating] at *; omega))

private theorem callWeight_le (f : String) : callWeight f ≤ 27 := by
  have : cost f ≤ 9 := by unfold cost; split <;> first | decide | (split <;> decide)
  unfold callWeight; split <;> omega

/-- A decoder's read weighs its input, or one conversion. -/
private theorem read_generating {V : RawExpr → Prop} {n : Nat} (hV : ∀ v, V v → generating v ≤ n)
    {e : RawExpr} (h : Read V e) : generating e ≤ n + 27 := by
  cases h with
  | word h => have := word_generating hV h; omega
  | cast f x =>
    have := callWeight_le f
    simp [generating, generatings, decodeWeight, headSlice, isSlice]; omega

/-- Decoder statements weigh one conversion more, at any nesting of loops. -/
private theorem decoded_generating {V : RawExpr → Prop} {n : Nat}
    (hV : ∀ v, V v → generating v ≤ n) : ∀ {s : RawStmt}, Decoded V s →
      stmtWeight generating 0 s ≤ n + 27
  | _, .decl _ _ h | _, .memory _ _ h => by
    have := read_generating hV h; simp only [stmtWeight]; omega
  | _, .allocate _ _ | _, .revert => Nat.zero_le _
  | _, .assign h h' => by
    have := word_generating hV h; have := read_generating hV h'; simp only [stmtWeight]; omega
  | _, .require h => by have := word_generating hV h; simp only [stmtWeight]; omega
  | _, .sign h h' => by
    have := word_generating hV h; have := word_generating hV h'
    simp [stmtWeight, generating, BinOp.shortCircuits]; omega
  | _, .loop h body => by
    have := word_generating hV h
    have := stmts_le fun s hs => decoded_generating hV (body s hs)
    simp only [stmtWeight]; omega

/-- `layered` meets the bounds of the decoder, at every `AbiTy`. -/
theorem layered_decode : BuiltinBoundsV2 DecodeRequest (DecodeGenerated Tame) layered where
  request _ _ _ h := lex (.inl (by
    cases h
    have : callWeight abiDecodeName ≤ callWeight "abi.decode" := by decide
    simp [layered, generating, generatings, decodeWeight, abiDecodeName] at *
    split <;> omega))
  statement _ _ _ h := lex (.inl (by
    have weight := callWeight_pos abiDecodeName
    cases h with
    | source T i n x h =>
      simp only [Tame] at h
      simp [layered, stmtWeight, generating, generatings, decodeWeight]; omega
    | @reader b s T i n h =>
      have := decoded_generating (n := generating b) (fun v hv => by
        cases hv <;> subst_vars <;> simp only [generating, generatings] <;> omega) h
      simp [layered, generating, generatings, decodeWeight]; omega))

private theorem sub_generating (e o : RawExpr) :
    generating (sliceSub e o) ≤ max (generating e) (generating o) := by
  unfold sliceSub
  split <;> simp [generating, BinOp.shortCircuits] <;> omega

private theorem add_generating (o k : RawExpr) :
    generating (sliceAdd o k) ≤ max (generating o) (generating k) := by
  unfold sliceAdd
  split <;> simp [generating, BinOp.shortCircuits] <;> omega

/-- A view's parts weigh no more than the view, an opaque raw slice's included. -/
private theorem view_generating {t : String} {view : RawExpr} {v : SliceView}
    {pre : List RawStmt} (h : inlineSliceOpen t view = .ok (v, pre)) :
    generating v.off ≤ generating view ∧ generating v.len ≤ generating view := by
  have := sub_generating v.fin v.off
  unfold SliceView.len
  rcases inlineSliceOpen_cases t view v pre h with ⟨rfl, -⟩ | ⟨b, i, j, rfl⟩
  · simp only [generating, generatings]; omega
  · have atom {e} (h : ElabSliceOpen.BoundAtom e) : generating e = 0 := by
      cases e <;> try exact h.elim
      case field a _ => cases a <;> first | rfl | exact h.elim
      all_goals rfl
    obtain ⟨ho, hf⟩ := ElabSliceOpen.inlineSliceOpen_raw_atoms t b i j v pre h
    have := atom ho; have := atom hf
    omega

/-- What `layered` needs of the raw-slice opener: its statements weigh no more than
the view. The opener is `partial`, so the kernel can neither prove nor refute this. It
is an assumption, supported only by evaluation; an explicit descriptor has no statement. -/
def TamePrelude : Prop := ∀ t view v pre, inlineSliceOpen t view = .ok (v, pre) →
  ∀ s ∈ pre, stmtWeight generating 0 s ≤ generating view

/- The opener rewrites a slice inside a bound to `#sliceAt` or `#sliceDecode`, which
the weights of `#slice` must cover: `xs[ys[1:2][0]:]` and a decode in its place. -/
#guard [RawExpr.index (.call "#slice" [.name "ys", .num 1, .num 2]) (.num 0),
    .call "abi.decode" [.call "#slice" [.name "ys", .num 1, .num 2], .name "uint"]].all fun i =>
  let view := .call "#sliceRaw" [.name "xs", i, .call "#sliceEnd" []]
  match inlineSliceOpen "t" view with
  | .ok (_, pre) => pre.length == 3 &&
      pre.all fun s => stmtWeight generating 0 s ≤ generating view
  | .error _ => false

/-- `layered` meets the bounds of the slices, given `TamePrelude`. -/
theorem layered_slice (tame : TamePrelude) :
    BuiltinBoundsV2 (SliceRequest Tame) (SliceGenerated Tame) layered where
  request _ _ _ h := lex (.inl (by
    cases h with
    | shifted n hb hi =>
      have := callWeight_pos "#bytesIndex"
      have held {a a'} (h : Held Tame a a') : generating a' ≤ generating a := by
        rcases h with h | ⟨_, rfl⟩
        · exact h
        · exact Nat.zero_le _
      have := held hb; have := held hi
      simp [layered, generating, generatings, BinOp.shortCircuits]; omega
    | @offset off len ix past xv h =>
      have := callWeight_pos "#sliceIndex"
      have := add_generating off xv
      have : generating xv = 0 := by rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
      simp only [layered, generating, generatings]; omega
    | element ix h =>
      have := view_generating h
      have : callWeight "#sliceAt" = 18 ∧ callWeight "#sliceIndex" = 9 := ⟨rfl, rfl⟩
      simp [layered, generating, generatings, decodeWeight, headSlice, isSlice,
        abiDecodeName]; omega
    | length h =>
      have := view_generating h
      have := callWeight_pos "#sliceLength"
      simp only [layered, generating, generatings]; omega
    | @decode t view v pre rest h =>
      have := view_generating h
      have weights : callWeight "#sliceDecode" = 15 ∧ callWeight "abi.decode" = 6 ∧
        callWeight sliceViewName = 3 := ⟨rfl, rfl, rfl⟩
      have : 3 ≤ generating view := by
        rcases inlineSliceOpen_cases t view v pre h with ⟨rfl, -⟩ | ⟨b, i, j, rfl⟩
        · have : callWeight "#sliceDesc" = 3 := rfl
          simp only [generating]; omega
        · have : callWeight "#sliceRaw" = 3 := rfl
          simp only [generating]; omega
      simp [layered, generating, generatings, decodeWeight, headSlice, isSlice,
        abiDecodeName, sliceViewName] at *
      split <;> omega))
  statement _ _ _ h := lex (.inl (by
    cases h with
    | held off len past x h =>
      have := callWeight_pos "#sliceIndex"
      simp only [Tame] at h
      simp only [layered, stmtWeight, generating, generatings]; omega
    | @prelude f t view v pre _ rest hf h hs =>
      have := callWeight_pos f
      have := tame t view v pre h _ hs
      simp only [layered, generating, generatings]; omega
    | @copy t view v pre copy s T L j r h hc hs =>
      have := callWeight_pos "#sliceCopy"
      have := view_generating h
      have add := add_generating v.off (.name j)
      have : generating (.name j) = 0 := rfl
      have inner : stmtsWeight generating 0 copy ≤ generating view := by
        cases hc <;> simp [stmtsWeight, stmtWeight, generating, BinOp.shortCircuits] <;> omega
      have append (ss ts) : stmtsWeight generating 0 (ss ++ ts) =
          max (stmtsWeight generating 0 ss) (stmtsWeight generating 0 ts) := by
        induction ss with
        | nil => simp [stmtsWeight]
        | cons s ss ih => simp only [List.cons_append, stmtsWeight, ih]; omega
      simp only [sliceCopyBody, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;>
        simp [layered, stmtWeight, stmtsWeight, append, generating, generatings,
          BinOp.shortCircuits] <;> omega))

/-- **One potential for every route before the tail**, given `TamePrelude`. -/
theorem layered_call {C : Contract} (tame : TamePrelude) : CallBounds C Tame layered :=
  ⟨layered_trans, layered_bounds, layered_early, layered_encode, layered_decode,
    layered_slice tame⟩

/-- If every output is admitted, no order meets the slice bounds: the captured base of
a byte index may be the call itself. So `R` must bound the outputs. -/
theorem unbounded_slices_conflict {C : Contract} {α : Type} [WellFoundedRelation α]
    {p : ElabV2.Call → ElabScope → α} : ¬CallBounds C (fun _ _ => True) p := fun B =>
  have sc : ElabScope := { funs := [] }
  have up {e a} (h : a ∈ operands e) := B.structural.request sc e a (.operand h)
  have self := B.trans (up List.mem_cons_self) (B.trans (up List.mem_cons_self)
    (B.slice.request sc _ _ (.shifted (b := .num 0) (b' := .call "#bytesIndex" [.num 0, .num 0,
      .num 1]) (i := .num 0) (i' := .num 0) 1 (.inl trivial) (.inl trivial))))
  have acc : ∀ x : α, ¬WellFoundedRelation.rel x x := fun x =>
    WellFoundedRelation.wf.induction
      (C := fun x => ¬WellFoundedRelation.rel x x) x fun x ih h => ih x h h
  acc _ self

/-- Hoisted values no higher than their source. That a production knot's outputs are
is not proved here. -/
def Shorter (e a : RawExpr) : Prop := height a ≤ height e

/-- Without the descent into loops, `CallBounds` needs no hypothesis: `simple`
meets it, raw slices included. -/
theorem simple_call {C : Contract} : CallBounds C Shorter simple where
  trans := fun h h' => Nat.lt_trans h h'
  structural := ⟨fun _ _ _ h => request_height h.request, fun _ e _ _ => height_pos e⟩
  early := ⟨fun _ _ _ h => by
    cases h with
    | erc7201 a => exact erc7201_height a
    | @prefixWord f a n w hf hn =>
      have : 2 ≤ cost f := by unfold cost; split <;> first | decide | simp [hf]
      have := height_pos a
      have : cost (tyName .uint (8 * n)) ≤ 1 :=
        (by decide : ∀ n ≤ 32, cost (tyName .uint (8 * n)) ≤ 1) n hn
      show height _ < height _
      simp only [height, heights]; omega, fun _ e _ _ => height_pos e⟩
  encode := ⟨fun _ _ _ => input_height, fun _ e _ _ => height_pos e⟩
  decode := ⟨fun _ _ _ h => by
    obtain ⟨b, T, n⟩ := h
    have : cost "abi.decode" = 2 ∧ cost abiDecodeName = 1 := ⟨rfl, rfl⟩
    have := height_pos b
    show height _ < height _
    simp only [height, heights]; omega, fun _ e _ _ => height_pos e⟩
  slice := ⟨fun _ _ _ h => by
    show height _ < height _
    cases h with
    | @shifted b b' i i' n hb hi =>
      have : cost "#bytesIndex" = 6 := rfl
      have held {a a'} (h : Held Shorter a a') : height a' ≤ height a := by
        rcases h with h | ⟨_, rfl⟩
        · exact h
        · have := height_pos a; simp only [height]; omega
      have := held hb; have := held hi
      simp only [height, heights]; omega
    | @offset off len ix past xv h =>
      have : cost "#sliceIndex" = 3 := rfl
      have : height (sliceAdd off xv) ≤ 1 + max (height off) (height xv) := by
        unfold sliceAdd; split <;> simp only [height] <;> omega
      have : height xv = 1 := by rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
      have := height_pos ix
      simp only [height, heights]; omega
    | element ix h =>
      rcases inlineSliceOpen_cases _ _ _ _ h with ⟨rfl, -⟩ | ⟨b, i, j, rfl⟩
      · exact descriptor_at_request_lt ..
      · have := inlineSliceOpen_raw_height _ _ _ _ _ _ h
        exact raw_at_request_lt _ _ _ _ _ this.1 this.2
    | length h =>
      rcases inlineSliceOpen_cases _ _ _ _ h with ⟨rfl, -⟩ | ⟨b, i, j, rfl⟩
      · exact descriptor_length_request_lt ..
      · exact raw_length_request_lt _ _ _ _ (inlineSliceOpen_raw_height _ _ _ _ _ _ h).2
    | decode rest h =>
      rcases inlineSliceOpen_cases _ _ _ _ h with ⟨rfl, -⟩ | ⟨b, i, j, rfl⟩
      · exact descriptor_decode_request_lt ..
      · have := inlineSliceOpen_raw_height _ _ _ _ _ _ h
        exact raw_decode_request_lt _ _ _ _ _ this.1 this.2, fun _ e _ _ => height_pos e⟩

/-- The call entry at `layered`, on a knot whose outputs lie in `Tame`. -/
example [FreshNames] {C : Contract} (tame : TamePrelude) {k : DecodeKnot C}
    (out : OutputsWithin Tame k) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (tail : HoistConditional.CallTailBelow
      (ElabV3.weightedRank C layered)
      (ElabV3.weightedRank C layered (.hoist (.call f args)) sc) k f args sc st memo) :=
  callEntry_belowV2 (layered_call tame) out f args sc st memo fun _ _ _ => tail

/-- `layered` also descends from a loop to its body, the edge no natural-number
potential combines with a bound on the nested writer at every type
(`encoding_unbounded`). -/
theorem layered_loop (sc : ElabScope) (a : RawLoopSpec) (c : RawExpr) (body : List RawStmt)
    (s : RawStmt) (h : s ∈ body) :
    WellFoundedRelation.rel (layered (.stmt s) sc) (layered (.stmt (.whileLoop a c body)) sc) := by
  have mem (w c) : stmtWeight w c s ≤ stmtsWeight w c body := by
    induction body with
    | nil => cases h
    | cons b body ih =>
      simp only [stmtsWeight]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h; omega
  have := mem generating 0
  have := mem height 1
  exact lex (by simp only [layered, stmtWeight]; omega)

/-- And from a memory declaration to its initializer, which is impossible while
every output is admitted (`unbounded_outputs_conflict`): `Tame` bounds them. -/
theorem layered_init (sc : ElabScope) (T : RawTy) (x : String) (e : RawExpr) :
    WellFoundedRelation.rel (layered (.hoist e) sc)
      (layered (.stmt (.declMemory T x (some e))) sc) :=
  lex (by simp only [layered, stmtWeight]; omega)

/-- info: 'Solidity.ElabAgree.HoistBuiltinDecreases.callEntry_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms callEntry_below
/-- info: 'Solidity.Examples.ElabTotal.HoistBuiltinDecreases.simple_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms simple_bounds
/-- info: 'Solidity.Examples.ElabTotal.HoistBuiltinDecreases.unbounded_outputs_conflict' depends on axioms: [propext] -/
#guard_msgs in #print axioms unbounded_outputs_conflict
/-- info: 'Solidity.ElabAgree.HoistBuiltinDecreases.encoding_unbounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms encoding_unbounded
/-- info: 'Solidity.ElabAgree.HoistBuiltinDecreases.genericCall_early' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms genericCall_early
/-- info: 'Solidity.Examples.ElabTotal.HoistBuiltinDecreases.layered_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms layered_bounds
/-- info: 'Solidity.ElabAgree.HoistBuiltinDecreases.genericCall_encoding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms genericCall_encoding
/-- info: 'Solidity.Examples.ElabTotal.HoistBuiltinDecreases.layered_encode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms layered_encode
/-- info: 'Solidity.Examples.ElabTotal.HoistBuiltinDecreases.layered_early' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms layered_early
/-- info: 'Solidity.ElabAgree.HoistBuiltinDecreases.genericCall_decoding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms genericCall_decoding
/-- info: 'Solidity.ElabAgree.HoistBuiltinDecreases.sliceEntry_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sliceEntry_below
/-- info: 'Solidity.ElabAgree.HoistBuiltinDecreases.callEntry_belowV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms callEntry_belowV2
/-- info: 'Solidity.Examples.ElabTotal.HoistBuiltinDecreases.layered_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms layered_decode
/-- info: 'Solidity.Examples.ElabTotal.HoistBuiltinDecreases.layered_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms layered_call
/-- info: 'Solidity.Examples.ElabTotal.HoistBuiltinDecreases.simple_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms simple_call

end Solidity.Examples.ElabTotal.HoistBuiltinDecreases
