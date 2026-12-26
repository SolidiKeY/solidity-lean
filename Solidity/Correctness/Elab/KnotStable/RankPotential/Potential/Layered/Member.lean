import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Rank
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Named
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Names
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Builtin

/-! `layered` at the Hoist arm: every request and every generated statement of the structural traversal
and of the built-in calls is below the expression (`layered_memberBounds`, `layered_structuralBounds`),
at the output relation `Kept`, which production's outputs are not proved to meet. Nothing here proves `Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabV2 ElabAgree ElabCaptureProof StmtDecreases HoistBuiltinDecreases

variable {C : Contract} {sc : ElabScope} {c l N W : Nat}

/-- An expression within two counts and a nesting, whose deepest level weighs at most `W`. -/
def Fits (C : Contract) (c l N W : Nat) (e : RawExpr) : Prop :=
  @codec codecRanks e ≤ c ∧ @codec powerRanks e ≤ l ∧ nest e ≤ N ∧ layer C N e ≤ W

/-- The same for a statement. -/
def Light (C : Contract) (sc : ElabScope) (c l N W : Nat) (s : RawStmt) : Prop :=
  @depth codecRanks sc s ≤ c ∧ @depth powerRanks sc s ≤ l ∧ height sc s ≤ N ∧ heavy C sc N s ≤ W

theorem Fits.self (e : RawExpr) :
    Fits C (@codec codecRanks e) (@codec powerRanks e) (nest e) (layer C (nest e) e) e :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem Fits.mono {e : RawExpr} {c' l' W' : Nat} (h : Fits C c l N W e) (hc : c ≤ c') (hl : l ≤ l')
    (hw : W ≤ W') : Fits C c' l' N W' e :=
  ⟨Nat.le_trans h.1 hc, Nat.le_trans h.2.1 hl, h.2.2.1, Nat.le_trans h.2.2.2 hw⟩

/-- Below its level an expression weighs nothing. -/
theorem Fits.free {e : RawExpr} (hc : @codec codecRanks e ≤ c) (hl : @codec powerRanks e ≤ l)
    (hn : nest e < N) (W : Nat) : Fits C c l N W e :=
  ⟨hc, hl, Nat.le_of_lt hn, by rw [layer_low hn]; exact Nat.zero_le _⟩

theorem Fits.bare {e : RawExpr} (h : Fits C c l N W e) : Fits C c l N W (bare sc e) := by
  cases e with
  | call f args =>
    by_cases known : f = bytesLitName ∨ sc.funs.any (·.1 == f) = true
    · rw [RankPotential.bare, if_pos known]
      obtain ⟨hc, hl, hn, hw⟩ := h
      have := seat_pos C f args.length
      simp only [codec_eqs, nest] at hc hl hn
      refine ⟨by simp only [codec_eqs]; omega, by simp only [codec_eqs]; omega, by simp only [nest]; omega,
        Nat.le_trans ?_ hw⟩
      simp only [layer, gate]
      by_cases low : nests args < N
      · rw [if_pos low]; exact Nat.zero_le _
      · rw [if_neg low, if_neg (by omega)]
        split
        · exact Nat.le_refl _
        · split <;> omega
    · rw [RankPotential.bare, if_neg known]; exact h
  | _ => exact h

theorem Light.of {s : RawStmt} (leaf : sourceLoop s = false)
    (own : ∀ e ∈ reads sc s, Fits C c l N W e) (few : factor s * W ≤ 64 * W)
    (inner : ∀ b ∈ s.blocks, ∀ t ∈ b, Light C sc c l N (64 * W) t) : Light C sc c l N (64 * W) s := by
  have h (k n : Nat) (f : RawStmt → Nat) (hf : f s ≤ n) (hb : ∀ b ∈ s.blocks, ∀ t ∈ b, most k f t ≤ n) :
      most k f s ≤ n := most_le.mpr (by
    simp only [leaf, Bool.false_eq_true, if_false, Nat.zero_add]
    exact ⟨hf, fun b h => mosts_le.mpr (hb b h)⟩)
  exact ⟨h _ _ _ ((@codecs_le codecRanks _ _).mpr fun e he => (own e he).1) fun b hb t ht => (inner b hb t ht).1,
    h _ _ _ ((@codecs_le powerRanks _ _).mpr fun e he => (own e he).2.1) fun b hb t ht => (inner b hb t ht).2.1,
    h _ _ _ (nests_le.mpr fun e he => (own e he).2.2.1) fun b hb t ht => (inner b hb t ht).2.2.1,
    h _ _ _ (Nat.le_trans (Nat.mul_le_mul_left _ (layers_le.mpr fun e he => (own e he).2.2.2)) few)
      fun b hb t ht => (inner b hb t ht).2.2.2⟩

/-- A light statement is below whatever weighs more at that nesting. -/
theorem Light.below {s : RawStmt} (h : Light C sc c l N W s) {w z : Nat} (hw : W < w) :
    WellFoundedRelation.rel (layered C (.stmt s) sc) ((c, l, N, w, z) : Rank) :=
  rank_lt h.1 h.2.1 h.2.2.1 fun _ _ same => .inl (by rw [same]; exact Nat.lt_of_le_of_lt h.2.2.2 hw)

theorem Fits.below {e : RawExpr} (h : Fits C c l N W e) {w z : Nat} (hw : W < w) :
    WellFoundedRelation.rel (layered C (.hoist e) sc) ((c, l, N, w, z) : Rank) :=
  rank_lt h.1 h.2.1 h.2.2.1 fun _ _ same => .inl (by rw [same]; exact Nat.lt_of_le_of_lt h.2.2.2 hw)

theorem operand_codec [Ranks] {e a : RawExpr} (h : a ∈ operands e) : codec a ≤ codec e := by
  cases e <;> simp only [operands, List.mem_cons, List.not_mem_nil, or_false] at h
  case call f args =>
    have := codecs_le.mp (Nat.le_refl _) a h
    simp only [codec_eqs]; omega
  all_goals
    simp only [codec_eqs]
    first
      | (subst h; omega)
      | (rcases h with rfl | rfl <;> omega)
      | (rcases h with rfl | rfl | rfl <;> omega)

private theorem gate_self (N v : Nat) : gate N N v = v := if_neg (Nat.lt_irrefl N)

theorem operand_layer {e a : RawExpr} (h : a ∈ operands e) :
    nest a ≤ nest e ∧ layer C (nest e) a < layer C (nest e) e := by
  generalize hN : nest e = N
  cases e <;> simp only [operands, List.mem_cons, List.not_mem_nil, or_false] at h
  case call f args =>
    have := nests_le.mp (Nat.le_refl (nests args)) a h
    have := layers_le.mp (Nat.le_refl (layers C N args)) a h
    have := seat_pos C f args.length
    simp only [nest] at hN
    rw [layer, hN, gate_self]
    refine ⟨by omega, ?_⟩
    split
    · omega
    · split <;> omega
  all_goals
    simp only [nest] at hN
    rw [layer, hN, gate_self]
  all_goals
    first
      | (subst h; omega)
      | (rcases h with rfl | rfl <;> omega)
      | (rcases h with rfl | rfl | rfl <;> omega)
      | (refine ⟨by rcases h with rfl | rfl <;> omega, ?_⟩
         have : 0 < (if outer ‹BinOp› ‹_› then (if ‹BinOp› = .div then 8 else 4096 ^ 2) else 1 : Nat) := by
           split <;> (try split) <;> omega
         rcases h with rfl | rfl <;> omega)

/-- **The requests of the Hoist arm**: operands, the call of a named construction, the encoding that
`ecrecover` hashes. -/
theorem layered_request (C : Contract) (sc : ElabScope) (e a : RawExpr) (r : MemberRequest C e a) :
    WellFoundedRelation.rel (layered C (.hoist a) sc) (layered C (.hoist e) sc) := by
  cases r with
  | operand h =>
    have ⟨n, w⟩ := operand_layer (C := C) h
    exact Fits.below ⟨@operand_codec codecRanks _ _ h, @operand_codec powerRanks _ _ h, n, Nat.le_refl _⟩ w
  | named f ns args =>
    have mem (a) (ha : a ∈ ((C.structFields f).map (·.1)).map fun g => (lookupBy g (ns.zip args)).getD (.num 0)) :
        a ∈ args ∨ a = .num 0 := by
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp ha
      cases h : lookupBy g (ns.zip args) with
      | none => exact .inr rfl
      | some a => exact .inl (List.of_mem_zip (lookupBy_eq_some_mem h)).2
    have size : (((C.structFields f).map (·.1)).map fun g =>
        (lookupBy g (ns.zip args)).getD (.num 0)).length = (C.structFields f).length := by simp
    unfold namedCall
    generalize ((C.structFields f).map (·.1)).map _ = outs at mem size
    have flat [Ranks] : codecs outs ≤ codecs args := codecs_le.mpr fun a ha => by
      rcases mem a ha with h | rfl
      · exact codecs_le.mp (Nat.le_refl _) a h
      · exact Nat.zero_le _
    have low : nests outs ≤ nests args := nests_le.mpr fun a ha => by
      rcases mem a ha with h | rfl
      · exact nests_le.mp (Nat.le_refl _) a h
      · exact Nat.zero_le _
    have free : layers C (1 + nests args) outs = 0 := Nat.le_zero.mp (layers_le.mpr fun a ha => by
      rw [layer_low (Nat.lt_of_le_of_lt (nests_le.mp (Nat.le_refl _) a ha) (by omega))]; exact Nat.zero_le _)
    have := seat_mono C f (show outs.length ≤ max ns.length (C.structFields f).length by omega)
    refine Fits.below (e := .call f outs) (W := 1 + seat C f outs.length)
      ⟨by have := @flat codecRanks; simp only [codec_eqs]; omega,
        by have := @flat powerRanks; simp only [codec_eqs]; omega, ?_, ?_⟩ ?_
    · simp only [nest]; split <;> omega
    · simp only [layer, nest]
      cases c : castName f <;> cases d : hashName f <;>
        simp only [gate, free, Bool.or_true, Bool.or_false, Bool.or_self, Bool.false_eq_true,
          if_false, if_true] <;> repeat' split
      all_goals omega
    · simp only [layer, nest, gate_self]; omega
  | ecrecover args =>
    refine .left _ _ ?_
    show @codec codecRanks _ < @codec codecRanks _
    simp only [codec_eqs, show @Ranks.call codecRanks "ecrecover" = 2 from rfl,
      show @Ranks.call codecRanks "abi.encode" = 1 from rfl]
    omega

theorem nums_free (bs : List Nat) : (∀ [Ranks], codecs (bs.map RawExpr.num) = 0) ∧
    nests (bs.map .num) = 0 ∧ layers C N (bs.map .num) ≤ 1 := by
  refine ⟨fun {_} => Nat.le_zero.mp (codecs_le.mpr ?_), Nat.le_zero.mp (nests_le.mpr ?_), layers_le.mpr ?_⟩ <;>
    intro a ha <;> obtain ⟨n, _, rfl⟩ := List.mem_map.mp ha
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · simp only [layer, gate]; split <;> omega

theorem lit_plain : castName bytesLitName = false ∧ hashName bytesLitName = false :=
  ⟨builtin_plain (by decide), builtin_open (by decide)⟩

theorem lit_facts (bs : List Nat) : (∀ [Ranks], codec (.bytesLit bs) = 0) ∧
    nest (.bytesLit bs) = 1 ∧ layer C 1 (.bytesLit bs) ≤ 1025 := by
  have ⟨k, n, w⟩ := nums_free (C := C) (N := 1) bs
  have := lit_plain
  refine ⟨?_, ?_, ?_⟩
  · intro _; simp only [RawExpr.bytesLit, codec_eqs, k, Ranks.free (show codecRank bytesLitName = 0 from rfl)]
  · simp only [RawExpr.bytesLit, nest, n, this, Bool.or_false, Bool.false_eq_true, if_false]
  · simp only [RawExpr.bytesLit, layer, n, this, gate, Bool.or_false, Bool.false_eq_true, if_false,
      seat, show bytesLitName ≠ bytesIndexName by decide, if_true]
    split <;> omega

private theorem atom_facts {e : RawExpr} (h : CaptureAtom e) : (∀ r : Ranks, @codec r e = 0) ∧ nest e ≤ 1 := by
  rcases captureAtom_cases e h with ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨x, rfl⟩ | ⟨bs, rfl⟩
  case inr.inr.inr.inr => have := lit_facts (C := default) bs; exact ⟨fun r => @this.1 r, Nat.le_of_eq this.2.1⟩
  all_goals exact ⟨fun _ => rfl, Nat.zero_le _⟩

/-- What one written by the passes or hoisted from `e` fits, `e` does. -/
theorem Kept.fits {e e' : RawExpr} (h : Kept C e e') (f : Fits C c l N W e) : Fits C c l N W e' :=
  ⟨Nat.le_trans (@Pass.codecs_le codecRanks _ _ _ _ h.1) f.1,
    Nat.le_trans (@Pass.codecs_le powerRanks _ _ _ _ h.2) f.2.1, (h.1 N f.2.2.1).1,
    Nat.le_trans (h.1 N f.2.2.1).2.2 (by rw [Nat.one_mul]; exact f.2.2.2)⟩

/-- A statement whose expressions nest less than `e` weighs nothing at the level of `e`. -/
theorem Light.free {e : RawExpr} {s : RawStmt}
    (h : Light C sc (@codec codecRanks e) (@codec powerRanks e) (nest e) (64 * 0) s) :
    WellFoundedRelation.rel (layered C (.stmt s) sc) (layered C (.hoist e) sc) := h.below (layer_pos rfl)

/-- Compute the fields of a small expression. -/
scoped macro "fits" : tactic => `(tactic|
  (refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [codec_eqs, codecs_eqs, opRank, nest, nests, layer, layers, gate, outer, Bool.false_eq_true, if_false,
      Nat.max_zero, Nat.zero_add, Nat.max_self] <;>
    (repeat' split) <;> omega))

/-- Read a small statement off: its expressions, its factor, its blocks. -/
scoped macro "light" : tactic => `(tactic|
  (refine Light.of rfl ?_ (Nat.le_refl _) ?_ <;>
    simp only [reads, RawStmt.exprs, RawStmt.blocks, Option.toList, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true]))

/-- The block of a checked power holds one loop, and no codec call but those of its operands. -/
theorem power_depth [Ranks] {x y : RawExpr} {B : Nat} {ss : List RawStmt} {s : RawStmt} (body : PowerBody x y ss)
    (hs : s ∈ ss) (hx : codec x ≤ B) (hy : codec y ≤ B) : depth sc s ≤ Ranks.loop + B := by
  have ⟨lit, _⟩ := lit_facts (C := default) ((encodePanic 0x11).map UInt8.toNat)
  have up {n : Nat} (h : n ≤ B) : n ≤ Ranks.loop + B := Nat.le_trans h (Nat.le_add_left ..)
  cases body
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;>
    simp only [depth, most, mosts, reads, bare, RawStmt.exprs, RawLoopSpec.exprs, Option.toList, codec_eqs, codecs_eqs,
      opRank, lit, List.flatMap_nil, List.nil_append, Nat.zero_add, Nat.max_le, Nat.add_le_add_iff_left,
      Nat.zero_le, and_true, hx, hy, up]

theorem power_height {x y : RawExpr} {B : Nat} {ss : List RawStmt} {s : RawStmt} (body : PowerBody x y ss)
    (hs : s ∈ ss) (one : 1 ≤ B) (hx : nest x ≤ B) (hy : nest y ≤ B) : height sc s ≤ B := by
  have ⟨_, lit, _⟩ := lit_facts (C := default) ((encodePanic 0x11).map UInt8.toNat)
  cases body
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;>
    simp only [height, most, mosts, reads, bare, RawStmt.exprs, RawLoopSpec.exprs, Option.toList, nest, nests,
      outer, lit, List.flatMap_nil, List.nil_append, Bool.false_eq_true, if_false, Nat.zero_add, Nat.max_le,
      Nat.zero_le, and_true, one, hx, hy]

/-- The block of a checked power is below the power, whose count is two and not one, for operands that
exceed those of the power in no count and no nesting. -/
theorem power_below {a b x y : RawExpr} {ss : List RawStmt} {s : RawStmt} (body : PowerBody x y ss)
    (hs : s ∈ ss) (hx : @codec codecRanks x ≤ @codec codecRanks a ∧ @codec powerRanks x ≤ @codec powerRanks a)
    (hy : @codec codecRanks y ≤ @codec codecRanks b ∧ @codec powerRanks y ≤ @codec powerRanks b)
    (nx : nest x ≤ max 1 (nest a)) (ny : nest y ≤ max 1 (nest b)) :
    WellFoundedRelation.rel (layered C (.stmt s) sc) (layered C (.hoist (.binop .pow a b)) sc) := by
  have c := @power_depth sc codecRanks _ _ _ _ _ body hs (Nat.le_trans hx.1 (Nat.le_max_left ..))
    (Nat.le_trans hy.1 (Nat.le_max_right ..))
  have l := @power_depth sc powerRanks _ _ _ _ _ body hs (Nat.le_trans hx.2 (Nat.le_max_left ..))
    (Nat.le_trans hy.2 (Nat.le_max_right ..))
  have l' : @depth powerRanks sc s < @codec powerRanks (.binop .pow a b) := by
    have : @depth powerRanks sc s ≤ 1 + max _ _ := l
    simp only [codec_eqs, show @opRank powerRanks .pow = 2 from rfl]; omega
  refine rank_lt ?_ (Nat.le_of_lt l') ?_ fun _ same => absurd same (Nat.ne_of_lt l')
  · have : @depth codecRanks sc s ≤ 0 + max _ _ := c
    simp only [codec_eqs, show @opRank codecRanks .pow = 0 from rfl]; omega
  · simp only [nest, outer, if_true]
    exact power_height body hs (by omega) (by omega) (by omega)

theorem seat_big (C : Contract) {f : String} (n : Nat) (index : f ≠ bytesIndexName)
    (lit : f ≠ bytesLitName) : 4096 ^ 2 ≤ seat C f n := by
  have : 0 < 4096 ^ ElabCallHeight.cost f := Nat.pow_pos (by decide)
  have : 4096 ^ 2 ≤ 4096 ^ (ElabCallHeight.cost f + 2) := by rw [Nat.pow_add]; exact Nat.le_mul_of_pos_left _ this
  have := Nat.le_mul_of_pos_left (4096 ^ (ElabCallHeight.cost f + 2)) (show 0 < unit C by unfold unit; omega)
  rw [seat, if_neg index, if_neg lit]
  omega

theorem codec_plain {f : String} (h : codecRank f ≠ 0) : castName f = false ∧ hashName f = false := by
  have : (codecRank f == 0) = false := beq_eq_false_iff_ne.mpr h
  simp [castName, hashName, this]

/-- **A call that is no cast has room**, by more than the factor of a statement, for one over its
arguments. -/
theorem call_room (C : Contract) {f : String} (args : List RawExpr) (cast : castName f = false)
    (index : f ≠ bytesIndexName) (lit : f ≠ bytesLitName) :
    ∃ W, 64 * (10 + W) < layer C (nest (.call f args)) (.call f args) ∧
      ∀ a ∈ args, Fits C (@codec codecRanks (.call f args)) (@codec powerRanks (.call f args))
        (nest (.call f args)) W a := by
  have big := seat_big C args.length index lit
  have count [Ranks] {a} (h : a ∈ args) : codec a ≤ codec (.call f args) :=
    operand_codec (e := .call f args) h
  have low {a} (h : a ∈ args) := nests_le.mp (Nat.le_refl (nests args)) a h
  cases hash : hashName f with
  | true =>
    have same : nest (.call f args) = nests args := by simp [nest, cast, hash]
    refine ⟨layers C (nests args) args, ?_, fun a h => ⟨@count codecRanks a h, @count powerRanks a h, ?_, ?_⟩⟩
    · rw [same]; simp only [layer, cast, hash, Bool.or_true, if_true, Nat.zero_add, gate_self,
        Bool.false_eq_true, if_false]; omega
    · rw [same]; exact low h
    · rw [same]; exact layers_le.mp (Nat.le_refl _) a h
  | false =>
    have same : nest (.call f args) = 1 + nests args := by simp [nest, cast, hash]
    refine ⟨0, ?_, fun a h => .free (@count codecRanks a h) (@count powerRanks a h) ?_ 0⟩
    · rw [same]; simp only [layer, cast, hash, Bool.or_false, gate_self, Bool.false_eq_true, if_false]; omega
    · have := low h; omega

/-- **The statements the Hoist arm generates.** -/
theorem layered_generated (C : Contract) (sc : ElabScope) (e : RawExpr) (s : RawStmt)
    (g : Generated (Kept C) e s) :
    WellFoundedRelation.rel (layered C (.stmt s) sc) (layered C (.hoist e) sc) := by
  cases g with
  | @power a b x y ss s hx hy body hs =>
    have ⟨cx, nx⟩ := atom_facts hx
    have ⟨cy, ny⟩ := atom_facts hy
    exact power_below body hs (by rw [cx, cx]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩)
      (by rw [cy, cy]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩) (by omega) (by omega)
  | @shortLeft op a a' b x short h =>
    have low : outer op b = true := by cases op <;> first | rfl | cases short
    refine Light.free (by
      light
      refine h.fits (.free ?_ ?_ ?_ 0) <;> simp only [codec_eqs, nest, low, if_true] <;> omega)
  | @shortRight op a b x short =>
    have low : outer op b = true := by cases op <;> first | rfl | cases short
    have right : Fits C (@codec codecRanks (.binop op a b)) (@codec powerRanks (.binop op a b))
        (nest (.binop op a b)) 0 b := by
      refine .free ?_ ?_ ?_ 0 <;> simp only [codec_eqs, nest, low, if_true] <;> omega
    have pos : 0 < nest (.binop op a b) := by simp only [nest, low, if_true]; omega
    refine Light.free (by
      light
      · split <;> exact .free (Nat.zero_le _) (Nat.zero_le _) pos 0
      · light
        exact ⟨.free (Nat.zero_le _) (Nat.zero_le _) pos 0, right.bare⟩)
  | @conditional c c' a b ss s h body hs =>
    generalize hN : nest (.ternary c a b) = N
    generalize hW : max (layer C N c) (max (layer C N a) (layer C N b)) = W
    have fit {x : RawExpr} (hx : x = c ∨ x = a ∨ x = b) : Fits C (@codec codecRanks (.ternary c a b))
        (@codec powerRanks (.ternary c a b)) N W x := by
      subst hN hW
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [codec_eqs, nest] <;> rcases hx with rfl | rfl | rfl <;> omega
    have room : 64 * (1 + W) < layer C N (.ternary c a b) := by
      simp only [nest] at hN
      rw [layer, hN, gate_self]; omega
    have name (x : String) : Fits C (@codec codecRanks (.ternary c a b))
        (@codec powerRanks (.ternary c a b)) N (1 + W) (.name x) :=
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by simp only [layer, gate]; split <;> omega⟩
    have fit {x : RawExpr} (hx : x = c ∨ x = a ∨ x = b) := (fit hx).mono (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_add_left W 1)
    suffices low : Light C sc (@codec codecRanks (.ternary c a b)) (@codec powerRanks (.ternary c a b)) N
        (64 * (1 + W)) s by
      show WellFoundedRelation.rel _ ((_, _, nest (.ternary c a b), layer C (nest _) _, 1) : Rank)
      rw [hN]; exact low.below room
    cases body <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    all_goals
      first
        | (rcases hs with rfl | rfl)
        | subst hs
    all_goals light
    all_goals first
      | exact h.fits (fit (.inl rfl))
      | (refine ⟨?_, ?_⟩ <;> light
         · exact ⟨name _, (fit (.inr (.inl rfl))).bare⟩
         · exact ⟨name _, (fit (.inr (.inr rfl))).bare⟩)
  | @assign r r' v l h held =>
    have ⟨lc, lp, ln⟩ : @codec codecRanks l ≤ @codec codecRanks (.assign l r) ∧
      @codec powerRanks l ≤ @codec powerRanks (.assign l r) ∧ nest l < nest (.assign l r) := by
        simp only [codec_eqs, nest]; omega
    have right : Fits C (@codec codecRanks (.assign l r)) (@codec powerRanks (.assign l r))
        (nest (.assign l r)) 0 r := by
      refine .free ?_ ?_ ?_ 0 <;> simp only [codec_eqs, nest] <;> omega
    refine Light.free (by
      light
      refine ⟨.free lc lp ln 0, ?_⟩
      rcases held with rfl | atom
      · exact (h.fits right).bare
      · rcases captureAtom_cases v atom with ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨x, rfl⟩ | ⟨bs, rfl⟩
        case inr.inr.inr.inr =>
          have ⟨k, n, _⟩ := nums_free (C := C) (N := 0) bs
          rw [RawExpr.bytesLit, RankPotential.bare, if_pos (.inl rfl)]
          refine .free ?_ ?_ ?_ 0
          · simp only [codec_eqs, k]; omega
          · simp only [codec_eqs, k]; omega
          · simp only [nest, n]; omega
        all_goals exact .free (Nat.zero_le _) (Nat.zero_le _) (Nat.lt_of_le_of_lt (Nat.zero_le _) ln) 0)
  | opAssign op l r =>
    have nested : nest (.binop op l r) ≤ nest (.opAssign op l r) := by
      simp only [nest]; split <;> omega
    refine rank_lt ?_ ?_ ?_ fun _ _ same => .inl ?_
    · simp only [depth, most, reads, codecs_eqs, codec_eqs]; omega
    · simp only [depth, most, reads, codecs_eqs, codec_eqs]; omega
    · simp only [height, most, reads, nests]; omega
    · rw [same]
      have zl : layer C (nest (.opAssign op l r)) l = 0 := layer_low (by simp only [nest]; omega)
      have zr : layer C (nest (.opAssign op l r)) r = 0 := layer_low (by simp only [nest]; omega)
      have big : layer C (nest (.opAssign op l r)) (.opAssign op l r) = 4096 ^ 4 := by
        have eq : 1 + max (nest l) (nest r) = nest (.opAssign op l r) := by simp only [nest]
        rw [layer, eq, gate_self, zl, zr]; rfl
      rw [big]
      simp only [heavy, most, reads, layers, layer, factor, zl, zr, gate]
      repeat' split
      all_goals omega
  | @array T args x s hs =>
    have ⟨W, room, fit⟩ := call_room C (f := "#array") args (builtin_plain (by decide)) (by decide) (by decide)
    have pos : 1 ≤ nest (.call "#array" args) := by
      simp only [nest, builtin_plain (f := "#array") (by decide), builtin_open (f := "#array") (by decide),
        Bool.or_false, Bool.false_eq_true, if_false]; omega
    refine Light.below (W := 64 * (10 + W)) ?_ room
    simp only [inlineArrayBody, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨a, i⟩, hm, rfl⟩
    · light
    · light
      refine ⟨⟨Nat.zero_le _, Nat.zero_le _, pos, ?_⟩, ((fit a ?_).mono (Nat.le_refl _) (Nat.le_refl _)
        (Nat.le_add_left ..)).bare⟩
      · simp only [layer, gate]; repeat' split
        all_goals omega
      · exact List.mem_zipIdx' hm |>.2 ▸ List.getElem_mem _
  | @bytes f x args bs s literal hs =>
    rw [bytesLit_shape _ _ literal]
    have ⟨k, n, _⟩ := lit_facts (C := C) bs
    have room : 64 * 10 < layer C (nest (.bytesLit bs)) (.bytesLit bs) := by
      rw [n]
      have := lit_plain
      simp only [RawExpr.bytesLit, layer, (nums_free (C := C) (N := 1) bs).2.1, this, Bool.or_false,
        Bool.false_eq_true, if_false, seat, show bytesLitName ≠ bytesIndexName by decide, if_true, gate]
      split <;> omega
    refine Light.below (W := 64 * 10) ?_ room
    rw [n]
    simp only [bytesLiteralBody, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨a, i⟩, hm, rfl⟩
    · light
      exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    · light
      exact ⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.le_refl _, by simp only [layer, gate, nest]; decide⟩,
        Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | @hashBytes kind a a' x h =>
    have ⟨W, room, fit⟩ := call_room C (f := kind.toStr) [a] (by
      cases kind <;> first | exact builtin_plain (by decide) | exact (codec_plain (by decide)).1)
      (by cases kind <;> decide) (by cases kind <;> decide)
    refine Light.below (W := 64 * (10 + W)) ?_ room
    light
    exact h.fits ((fit a List.mem_cons_self).mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_add_left ..))
  | @recoverBytes args a' x h =>
    have e := codec_plain (f := "abi.encode") (by decide)
    have r := codec_plain (f := "ecrecover") (by decide)
    have ⟨a, b, c, _⟩ := h.fits (Fits.self (.call "abi.encode" args))
    have drop : @codec codecRanks (.call "abi.encode" args) < @codec codecRanks (.call "ecrecover" args) := by
      show 1 + _ < 2 + _; omega
    have same : nest (.call "abi.encode" args) = nest (.call "ecrecover" args) := by simp only [nest, e, r]
    have pow : @codec powerRanks (.call "abi.encode" args) = @codec powerRanks (.call "ecrecover" args) := rfl
    refine rank_lt ?_ ?_ ?_ fun eq => ?_
    all_goals
      simp only [depth, height, most, reads, RawStmt.exprs, Option.toList, codecs_eqs, nests] at *
      omega
  | hashWord kind args T x b g =>
    have ⟨W, room, _⟩ := call_room C (f := kind.toStr) args (by
      cases kind <;> first | exact builtin_plain (by decide) | exact (codec_plain (by decide)).1)
      (by cases kind <;> decide) (by cases kind <;> decide)
    refine Light.below (W := 64 * (10 + W)) ?_ room
    light
    refine ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, ?_⟩
    simp only [layer, gate]; repeat' split
    all_goals omega

/-- **The bounds of the Hoist arm at the built-in calls** (version 2), whose request for
a named construction is the one production writes (`MemberRequest`). -/
theorem layered_memberBounds (C : Contract) :
    BuiltinBoundsV2 (MemberRequest C) (Generated (Kept C)) (layered C) where
  request := layered_request C
  statement := layered_generated C

/-- **The bounds of the structural traversal**, in full. -/
theorem layered_structuralBounds (C : Contract) (sc : ElabScope) :
    HoistStructuralDecreases.StructuralBounds C (Kept C) (layered C) sc where
  operand e _ a ha := layered_request C sc e a (.operand ha)
  named f ns args := layered_request C sc _ _ (.named f ns args)
  statement e _ s g := layered_generated C sc e s g
end Solidity.ElabKnotLaws.RankPotential
