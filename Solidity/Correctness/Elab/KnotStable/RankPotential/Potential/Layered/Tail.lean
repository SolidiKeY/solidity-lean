import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Statement
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Dispatch
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.CallTail

/-! `layered` at the generic call tail: `NamedTailBounds`, the inequalities of the call
tail in any order, most with a condition on the callee's name (`layered_tailBounds`), at `Kept`, which production's outputs are not proved
to meet. Nothing here proves `Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabV2 ElabAgree HoistCallTailDecreases CallArm

variable {C : Contract} {sc : ElabScope} {args : List RawExpr}

theorem output_small {a b : RawExpr} (h : Output (Kept C) a b) :
    (@codec codecRanks b ≤ @codec codecRanks a ∧ @codec powerRanks b ≤ @codec powerRanks a) ∧
      nest b ≤ nest a := by
  rcases h with ⟨x, rfl⟩ | h
  · exact ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, Nat.zero_le _⟩
  · exact ⟨⟨@Pass.codecs_le codecRanks _ _ _ _ h.1, @Pass.codecs_le powerRanks _ _ _ _ h.2⟩,
      (h.1 _ (Nat.le_refl _)).1⟩

/-- What a structural node writes at the call tail, whose operands are outputs and no atoms. -/
theorem layered_tail_generated {e : RawExpr} {s : RawStmt} (g : HoistCallTailDecreases.Generated (Kept C) e s) :
    WellFoundedRelation.rel (layered C (.stmt s) sc) (layered C (.hoist e) sc) := by
  cases g with
  | @power a b a' b' s T r i ha hb hs =>
    have ⟨ka, na⟩ := output_small ha
    have ⟨kb, nb⟩ := output_small hb
    have below {s} (h) := power_below (C := C) (sc := sc) (s := s) (.intro 256 r i) h ka kb (by omega) (by omega)
    simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · change WellFoundedRelation.rel (layered C (.stmt (.decl (.named (tyName .uint 256)) r (some (.num 1)))) sc) _
      exact below (.head _)
    · exact below (.tail _ (.head _))
  | @shortCircuit op a b a' s x short ha hs =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact layered_generated C sc _ _ (.shortLeft b x short ha)
    · exact layered_generated C sc _ _ (.shortRight a b x short)
  | @ternary c a b c' s T x hc hs =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact layered_generated C sc _ (.declMemory (.named "string") x none) (.conditional hc (.string x) (.head _))
    · exact layered_generated C sc _ (.declMemory (.named "string") x none) (.conditional hc (.string x) (.head _))
    · exact layered_generated C sc _ _ (.conditional hc (.copy x) (.head _))
  | @assign l r r' hr =>
    rcases hr with ⟨x, rfl⟩ | hr
    · exact layered_generated C sc _ _ (.assign l (Kept.refl r) (.inr (.inr ⟨x, rfl⟩)))
    · exact layered_generated C sc _ _ (.assign l hr (.inl rfl))
  | opAssign op l r => exact layered_generated C sc _ _ (.opAssign op l r)

/-- What hoisting an expression requests, at the call tail, is the expression or below it. -/
theorem layered_tail_requests {e : RawExpr} {i : Call} (r : Requests C (Kept C) e i) :
    i = .hoist e ∨ WellFoundedRelation.rel (layered C i sc) (layered C (.hoist e) sc) := by
  induction r with
  | call f args => exact .inl rfl
  | named f ns args => exact .inr (layered_request C sc _ _ (.named f ns args))
  | @operand e a i h _ ih =>
    have step : WellFoundedRelation.rel (layered C (.hoist a) sc) (layered C (.hoist e) sc) := by
      cases e <;> simp only [HoistCallTailDecreases.operands, List.not_mem_nil] at h
      all_goals exact layered_request C sc _ a (.operand (by simpa [HoistBuiltinDecreases.operands] using h))
    rcases ih with rfl | ih
    · exact .inr step
    · exact .inr (rank_trans ih step)
  | generated g => exact .inr (layered_tail_generated g)

/-- An argument is below its call, whatever the call. -/
theorem argument_below {f : String} {a : RawExpr} (h : a ∈ args) :
    WellFoundedRelation.rel (layered C (.hoist a) sc) (layered C (.hoist (.call f args)) sc) :=
  layered_request C sc _ a (.operand h)

/-- The names the tail may dispatch: no conversion, no hash of the passes, no index or literal of bytes. -/
def Plain (f : String) : Prop :=
  castName f = false ∧ hashName f = false ∧ f ≠ bytesIndexName ∧ f ≠ bytesLitName

/-- **A call that is no conversion has room** for flat statements over its operands. -/
theorem tail_room (C : Contract) {f : String} (args : List RawExpr) (cast : castName f = false) :
    ∃ W, 64 * W < layer C (nest (.call f args)) (.call f args) ∧
      (∀ a ∈ args, Fits C (@codec codecRanks (.call f args)) (@codec powerRanks (.call f args))
        (nest (.call f args)) W a) ∧
      ∀ e, (∀ r : Ranks, @codec r e = 0) → nest e = 0 → layer C 0 e ≤ 10 →
        Fits C (@codec codecRanks (.call f args)) (@codec powerRanks (.call f args))
          (nest (.call f args)) W e := by
  by_cases special : f = bytesIndexName ∨ f = bytesLitName
  · have open_ : hashName f = false := by
      rcases special with rfl | rfl
      · exact index_plain.2
      · exact lit_plain.2
    have deep : nest (.call f args) = 1 + nests args := by simp [nest, cast, open_]
    refine ⟨0, layer_pos rfl, fun a ha => ?_, fun e hc hn _ => fits_flat hc hn (by omega)⟩
    have := nests_le.mp (Nat.le_refl _) a ha
    exact .free (@operand_codec codecRanks (.call f args) a ha)
      (@operand_codec powerRanks (.call f args) a ha) (by omega) 0
  · obtain ⟨W, room, fit⟩ := call_room C args cast (fun h => special (.inl h)) (fun h => special (.inr h))
    refine ⟨10 + W, room, fun a ha => (fit a ha).mono (Nat.le_refl _) (Nat.le_refl _) (by omega),
      fun e hc hn small => ?_⟩
    by_cases flat : nest (.call f args) = 0
    · rw [flat]; exact ⟨by rw [hc]; exact Nat.zero_le _, by rw [hc]; exact Nat.zero_le _, by omega, by omega⟩
    · exact fits_flat hc hn (by omega)

/-- **The inequalities of the call tail with conditions on the callee's name**, in any order. Seven of the
nine fields of `CallTailBounds` have one:

* `callRet`, of an undeclared callee, asks a `Plain` name, and of `#callValue` no more arguments than
  written (`prepared_length_conflict`);
* `lateCopy`, `structCapture`, `structWrite` and `dispatchCapture` ask a callee whose name is no
  conversion;
* `dispatchTree` asks a `Plain` callee (`dispatch_literal_conflict` for a literal);
* `redirect` asks a declared function not named like a counted call.

`CallTailBoundsV2` has no such condition, and `layered` does not meet it: a declared `address(x)` weighs
less than its late copy, and a declared `ecrecover(x)` more than `#callValue(ecrecover, x)`. Its fields
`conversion`, `argument`, `base` and `declaredResult` follow from the fields here without a condition on
names, `push` is the same, and the others follow at callees that meet the conditions.
`callTailBelow_of_outputsV2` takes `CallTailBoundsV2` at all scopes, so it cannot use this structure:
the Hoist arm needs a condition on the declared names, or another potential. -/
structure NamedTailBounds {α : Type} [WellFoundedRelation α] (C : Contract)
    (R : RawExpr → RawExpr → Prop) (p : Call → ElabScope → α) : Prop where
  argument : ∀ sc f args a i, a ∈ args → Requests C R a i →
    WellFoundedRelation.rel (p i sc) (p (.hoist (.call f args)) sc)
  callRet : ∀ sc f args args' res w resNew, Prepared R args args' →
    (sc.funs.any (·.1 == f) = true ∨ Plain f) → (f = callValueName → args'.length ≤ args.length) →
    WellFoundedRelation.rel (p (.callRet f args' res w false false resNew false) sc) (p (.hoist (.call f args)) sc)
  lateCopy : ∀ sc f args T y x, castName f = false →
    WellFoundedRelation.rel (p (.stmt (.declMemory T y (some (.name x)))) sc) (p (.hoist (.call f args)) sc)
  structCapture : ∀ sc f args a n m y, castName f = false → a ∈ args →
    WellFoundedRelation.rel (p (.stmt (ElabV3.StructLiterals.capture n (m, a) y)) sc) (p (.hoist (.call f args)) sc)
  structWrite : ∀ sc f args values x s, castName f = false →
    (values = args ∨ ∃ ys : List String, values = ys.map .name) →
    s ∈ ElabV3.StructLiterals.writes C f values x →
    WellFoundedRelation.rel (p (.stmt s) sc) (p (.hoist (.call f args)) sc)
  push : ∀ sc b b' T x, R b b' → WellFoundedRelation.rel (p (.stmt (.declStoragePush T x b')) sc)
    (p (.hoist (.call callValueName [.field b "push"])) sc)
  redirect : ∀ sc g rest, sc.funs.any (·.1 == g) = true → codecRank g = 0 →
    WellFoundedRelation.rel (p (.hoist (.call g rest)) sc) (p (.hoist (.call callValueName (.name g :: rest))) sc)
  dispatchCapture : ∀ sc f args h rest, Callee sc f args h rest → castName f = false → ∀ T y e s,
    (e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) →
    s ∈ [.decl T y (some e), .declMemory T y (some e), .declStorage T y (some e), .declMemory T y none] →
    WellFoundedRelation.rel (p (.stmt s) sc) (p (.hoist (.call f args)) sc)
  dispatchTree : ∀ sc f args h rest, Callee sc f args h rest → Plain f →
    ∀ tag dst fail (ys : List String) cands, (tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t) →
    (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) →
    fail ∈ [.revert, .revertRaw (.bytesLit ((encodePanic 0x51).map UInt8.toNat))] →
    WellFoundedRelation.rel (p (.stmt (memoryChain tag dst (ys.map .name) fail cands)) sc)
      (p (.hoist (.call f args)) sc)

/-- What a dispatch reads is an operand of the call. -/
theorem callee_operand {f : String} {h e : RawExpr} {rest : List RawExpr} (c : Callee sc f args h rest)
    (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) : Operand args e := by
  rcases c with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases he with rfl | he | he
  · exact .inl (.head _)
  · exact .inl (.tail _ he)
  · exact .inr he
  · exact .inr ⟨_, rfl⟩
  · exact .inl he
  · exact .inr he

/-- The level of a `Plain` call is that of its `callRet`. -/
theorem plain_facts {f : String} (h : Plain f) (args : List RawExpr) :
    nest (.call f args) = 1 + nests args ∧ layer C (1 + nests args) (.call f args) = seat C f args.length := by
  obtain ⟨cast, hash, _, _⟩ := h
  have zero : layers C (1 + nests args) args = 0 := Nat.le_zero.mp (layers_le.mpr fun a ha => by
    have := nests_le.mp (Nat.le_refl _) a ha
    rw [layer_low (by omega)]; exact Nat.le_refl _)
  exact ⟨by simp [nest, cast, hash], by simp [layer, gate, cast, hash, zero]⟩

/-- Preparing arguments raises no count, no nesting, and no weight at the level of the source. -/
theorem prepared_small {args' : List RawExpr} (h : Prepared (Kept C) args args') :
    @codecs codecRanks args' ≤ @codecs codecRanks args ∧ @codecs powerRanks args' ≤ @codecs powerRanks args ∧
      nests args' ≤ nests args ∧ layers C (nests args) args' ≤ layers C (nests args) args := by
  have self : ∀ a ∈ args, Fits C (@codecs codecRanks args) (@codecs powerRanks args) (nests args)
      (layers C (nests args) args) a := fun a ha =>
    ⟨(@codecs_le codecRanks _ _).mp (Nat.le_refl _) a ha, (@codecs_le powerRanks _ _).mp (Nat.le_refl _) a ha,
      nests_le.mp (Nat.le_refl _) a ha, layers_le.mp (Nat.le_refl _) a ha⟩
  have all : ∀ b ∈ args', Fits C (@codecs codecRanks args) (@codecs powerRanks args) (nests args)
      (layers C (nests args) args) b := fun b hb => by
    rcases h b hb with hb | ⟨a, ha, ⟨x, rfl⟩ | out⟩
    · exact self b hb
    · refine ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, ?_⟩
      simp only [layer, gate]
      split
      · exact Nat.zero_le _
      · have := layer_pos (C := C) (e := a) (N := nests args) (by have := (self a ha).2.2.1; omega)
        have := (self a ha).2.2.2; omega
    · exact out.fits (self a ha)
  exact ⟨(@codecs_le codecRanks _ _).mpr fun b hb => (all b hb).1,
    (@codecs_le powerRanks _ _).mpr fun b hb => (all b hb).2.1,
    nests_le.mpr fun b hb => (all b hb).2.2.1, layers_le.mpr fun b hb => (all b hb).2.2.2⟩

/-- **The requests of the Hoist arm at the call tail.** -/
theorem layered_tailBounds (C : Contract) : NamedTailBounds C (Kept C) (layered C) where
  argument sc f args a i ha r := by
    rcases layered_tail_requests (sc := sc) r with rfl | l
    · exact argument_below ha
    · exact rank_trans l (argument_below ha)
  callRet sc f args args' res w resNew h known count := by
    have ⟨c, l, n, low⟩ := prepared_small h
    have c' : @codecs codecRanks args' ≤ @codec codecRanks (.call f args) := by simp only [codec_eqs]; omega
    have l' : @codecs powerRanks args' ≤ @codec powerRanks (.call f args) := by simp only [codec_eqs]; omega
    simp only [layered]
    split
    · rename_i declared
      refine rank_lt c' l' (by simp only [nest]; omega) fun _ _ same => ?_
      have known : (castName f || hashName f) = true := by
        cases k : castName f || hashName f
        · simp only [nest, k, Bool.false_eq_true, if_false] at same; omega
        · rfl
      simp only [nest, known, if_true, Nat.zero_add] at same ⊢
      rw [same]
      simp only [layer, known, if_true, Nat.zero_add, gate, Nat.lt_irrefl, if_false]
      cases cast : castName f
      · rw [cast, Bool.false_or] at known
        simp only [known, if_true, Bool.false_eq_true, if_false]; omega
      · simp only [if_true]; omega
    · rename_i open_
      have plain : Plain f := by
        rcases known with known | plain
        · by_cases h : f = callValueName
          · subst h
            exact ⟨builtin_plain (by decide), builtin_open (by decide), by decide, by decide⟩
          · exact absurd ⟨h, known⟩ open_
        · exact plain
      have ⟨deep, weight⟩ := plain_facts (C := C) plain args
      rw [deep, weight]
      refine rank_lt c' l' (by omega) fun _ _ _ => ?_
      have : reserve C f args'.length ≤ seat C f args.length := by
        unfold reserve seat
        rw [if_neg plain.2.2.1, if_neg plain.2.2.2]
        split
        · have := count ‹_›; omega
        · omega
      omega
  lateCopy sc f args T y x cast := by
    obtain ⟨W, room, _, flat⟩ := tail_room C args cast
    refine Light.below (W := 64 * W) ?_ room
    light
    exact flat _ (fun _ => rfl) rfl (by simp only [layer, gate]; split <;> omega)
  structCapture sc f args a n m y cast ha := by
    obtain ⟨W, room, fit, _⟩ := tail_room C args cast
    refine Light.below (W := 64 * W) ?_ room
    unfold ElabV3.StructLiterals.capture
    split <;> light <;> exact fit a ha
  structWrite sc f args values x s cast hv hs := by
    obtain ⟨W, room, fit, flat⟩ := tail_room C args cast
    refine Light.below (W := 64 * W) ?_ room
    have name (z : String) := flat (.name z) (fun _ => rfl) rfl (by simp only [layer, gate]; split <;> omega)
    simp only [ElabV3.StructLiterals.writes, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨m, a⟩, hm, rfl⟩
    · light
    · light
      refine ⟨flat _ (fun _ => rfl) rfl (by simp only [layer, gate, nest]; repeat' split
                                            all_goals omega), Fits.bare ?_⟩
      have ha := (List.of_mem_zip hm).2
      rcases hv with rfl | ⟨ys, rfl⟩
      · exact fit a ha
      · obtain ⟨z, _, rfl⟩ := List.mem_map.mp ha
        exact name z
  push sc b b' T x h := by
    have ⟨⟨c, l⟩, n⟩ := output_small (.inr h)
    have cast := builtin_plain (f := callValueName) (by decide)
    have hash := builtin_open (f := callValueName) (by decide)
    refine Light.below (W := 64 * 0) ?_ (layer_pos rfl)
    light
    refine .free ?_ ?_ ?_ _ <;> simp only [codec_eqs, codecs_eqs, nest, nests, cast, hash] <;> simp <;> omega
  redirect sc g rest hg free := by
    have value : Plain callValueName := ⟨builtin_plain (by decide), builtin_open (by decide), by decide, by decide⟩
    have ⟨deep, weight⟩ := plain_facts (C := C) value (.name g :: rest)
    have same : nests (.name g :: rest) = nests rest := by simp only [nests, nest]; omega
    have seat_eq : seat C callValueName (rest.length + 1) = reserve C callValueName (rest.length + 1) := by
      unfold reserve seat; rw [if_neg value.2.2.1, if_neg value.2.2.2]
    simp only [layered]
    rw [deep, weight, same]
    refine rank_lt ?_ ?_ (by simp only [nest]; split <;> omega) fun _ _ level => .inl ?_
    · simp only [codec_eqs, codecs_eqs, show @Ranks.call codecRanks g = 0 from free]; omega
    · simp only [codec_eqs, codecs_eqs, show @Ranks.call powerRanks g = 0 from rfl]; omega
    · have open_ : (castName g || hashName g) = false := by
        cases k : castName g || hashName g
        · rfl
        · simp only [nest, k, if_true] at level; omega
      have ⟨cast, hash⟩ := Bool.or_eq_false_iff.mp open_
      have big := reserve_big C callValueName (rest.length + 1)
      have : layer C (nest (.call g rest)) (.call g rest) = seat C g rest.length := by
        rw [level]
        have zero : layers C (1 + nests rest) rest = 0 := Nat.le_zero.mp (layers_le.mpr fun a ha => by
          have := nests_le.mp (Nat.le_refl _) a ha
          rw [layer_low (by omega)]; exact Nat.le_refl _)
        simp [layer, gate, cast, hash, zero]
      rw [this, List.length_cons, seat_eq]
      by_cases h : g = callValueName
      · subst h
        rw [show seat C callValueName rest.length = reserve C callValueName rest.length by
          unfold reserve seat; rw [if_neg value.2.2.1, if_neg value.2.2.2], reserve_args C rest.length,
          reserve_args C (rest.length + 1)]
        omega
      · have := reserve_low C h rest.length (rest.length + 1)
        have := reserve_big C g rest.length
        unfold seat
        split
        · omega
        split
        · omega
        · simp only [reserve, if_neg h] at *; omega
  dispatchCapture sc f args h rest callee cast T y e s he hs := by
    obtain ⟨W, room, fit, flat⟩ := tail_room C args cast
    refine Light.below (W := 64 * W) ?_ room
    have own : Fits C (@codec codecRanks (.call f args)) (@codec powerRanks (.call f args))
        (nest (.call f args)) W e := by
      rcases callee_operand callee he with ha | ⟨z, rfl⟩
      · exact fit e ha
      · exact flat _ (fun _ => rfl) rfl (by simp only [layer, gate]; split <;> omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> light <;> exact own
  dispatchTree sc f args h rest callee plain tag dst fail ys cands ht hc hf := by
    have ⟨deep, weight⟩ := plain_facts (C := C) plain args
    have chain : Room C sc args 1025 (memoryChain tag dst (ys.map .name) fail cands) := by
      refine room_memoryChain dst (callee_operand callee ht) ?_ ?_ cands hc
      · intro a ha; obtain ⟨z, _, rfl⟩ := List.mem_map.mp ha; exact ⟨z, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact room_revert _
        · exact room_panic
    have := seat_big C args.length plain.2.2.1 plain.2.2.2
    simp only [layered]
    rw [deep, weight]
    refine rank_lt (Nat.le_trans chain.1 ?_) (Nat.le_trans chain.2.1 ?_) chain.2.2.1 fun _ _ same => .inl ?_
    · simp only [codec_eqs]; omega
    · simp only [codec_eqs]; omega
    · rw [same]; have := chain.2.2.2; omega
end Solidity.ElabKnotLaws.RankPotential
