import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Member
import Solidity.Correctness.Elab.KnotStable.CallDecreasesV2.Bounds

/-! `layered` at one parent call, `CallBoundsV2`: all fields at `#callValue`, for
fresh names that spell neither `#callValue` nor a counted call (`layered_callBounds_callValue`), as the
default ones (`fresh_layered`). The goal quantifies over all `FreshNames`. At any other callee that no
function in scope has, `named` and `captured` are hypotheses (`layered_callBounds`), and `named` is
false at some arguments, as at `h(h)`: `layered` puts the call by the argument's name no lower.
Nothing here proves `Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional CallArm

variable {C : Contract} {sc : ElabScope} {args : List RawExpr}

/-- A statement a dispatch over `args` may write: its expressions nest less than the call. -/
def Room (C : Contract) (sc : ElabScope) (args : List RawExpr) (W : Nat) (s : RawStmt) : Prop :=
  Light C sc (@codecs codecRanks args) (@codecs powerRanks args) (1 + nests args) (64 * W) s

/-- The callee runs no body: `#callValue`, or a name no function in scope has. -/
def Dispatched (sc : ElabScope) (f : String) : Prop := f ≠ callValueName → sc.funs.any (·.1 == f) = false

theorem Room.below {W : Nat} {s : RawStmt} (h : Room C sc args W s) {f : String} (d : Dispatched sc f)
    (hw : 64 * W < reserve C f args.length) {res w t c rn sf} :
    WellFoundedRelation.rel (layered C (.stmt s) sc) (layered C (.callRet f args res w t c rn sf) sc) := by
  have : ¬ (f ≠ callValueName ∧ sc.funs.any (·.1 == f) = true) := fun ⟨a, b⟩ => by simp [d a] at b
  simp only [layered, if_neg this]
  exact Light.below h hw

theorem reserve_big (C : Contract) (f : String) (n : Nat) : 64 * 1025 < reserve C f n := by
  have : 0 < 4096 ^ ElabCallHeight.cost f := Nat.pow_pos (by decide)
  have : 4096 ^ 2 ≤ 4096 ^ (ElabCallHeight.cost f + 2) := by rw [Nat.pow_add]; exact Nat.le_mul_of_pos_left _ this
  have := Nat.le_mul_of_pos_left (4096 ^ (ElabCallHeight.cost f + 2)) (show 0 < unit C by unfold unit; omega)
  unfold reserve
  omega

/-- What nests less than the call costs nothing at its level. -/
theorem fits_operand {e : RawExpr} (h : Operand args e) (W : Nat) :
    Fits C (@codecs codecRanks args) (@codecs powerRanks args) (1 + nests args) W e := by
  rcases h with h | ⟨z, rfl⟩
  · exact .free ((@codecs_le codecRanks _ _).mp (Nat.le_refl _) e h)
      ((@codecs_le powerRanks _ _).mp (Nat.le_refl _) e h)
      (by have := nests_le.mp (Nat.le_refl _) e h; omega) W
  · exact .free (Nat.zero_le _) (Nat.zero_le _) (by simp only [nest]; omega) W

/-- A flat expression: no counted call or operator, no nesting. -/
theorem fits_flat {e : RawExpr} (hc : ∀ r : Ranks, @codec r e = 0) (hn : nest e = 0) {c l N W : Nat}
    (hN : 0 < N) : Fits C c l N W e :=
  .free (by rw [hc]; exact Nat.zero_le _) (by rw [hc]; exact Nat.zero_le _) (by omega) W

/-- A capture of an operand. -/
theorem room_capture {e : RawExpr} (h : Operand args e) (T : RawTy) (y : String) (W : Nat) :
    Room C sc args W (.decl T y (some e)) ∧ Room C sc args W (.declMemory T y (some e)) ∧
      Room C sc args W (.declStorage T y (some e)) := by
  refine ⟨?_, ?_, ?_⟩ <;> light <;> exact fits_operand h W

theorem names_flat {as : List RawExpr} (h : DispatchNames as) :
    (∀ r : Ranks, @codecs r as = 0) ∧ nests as = 0 := by
  refine ⟨fun r => Nat.le_zero.mp ((@codecs_le r _ _).mpr ?_), Nat.le_zero.mp (nests_le.mpr ?_)⟩ <;>
    (intro a ha; obtain ⟨x, rfl⟩ := h a ha; exact Nat.zero_le _)

/-- The call of a function in scope on names. -/
theorem fits_candidate {g : String} {as : List RawExpr} (known : sc.funs.any (·.1 == g) = true)
    (h : DispatchNames as) {c l N W : Nat} (hN : 0 < N) : Fits C c l N W (bare sc (.call g as)) := by
  rw [bare, if_pos (.inr known)]
  exact fits_flat (fun r => by simp only [codec_eqs, (names_flat h).1 r])
    (by simp only [nest, (names_flat h).2]) hN

theorem room_candidate [FreshNames] {res : Option (Var × PrimTy)} {g : String} {as : List RawExpr}
    {W : Nat} (h : Fits C (@codecs codecRanks args) (@codecs powerRanks args) (1 + nests args) W
      (bare sc (.call g as))) : Room C sc args W (candidateCall res as g) := by
  cases res with
  | none => change Light _ _ _ _ _ _ (.call (.name g) as); light; exact h
  | some r =>
    change Light _ _ _ _ _ _ (.assign (.name _) (.call g as)); light
    exact ⟨fits_flat (fun _ => rfl) rfl (by omega), h⟩

theorem room_revert (W : Nat) : Room C sc args W .revert := by light

theorem room_panic : Room C sc args 1025 panicRevert := by
  have ⟨k, n, w⟩ := lit_facts (C := C) ((encodePanic 0x51).map UInt8.toNat)
  unfold panicRevert
  light
  refine ⟨by rw [@k codecRanks]; exact Nat.zero_le _, by rw [@k powerRanks]; exact Nat.zero_le _, by omega, ?_⟩
  by_cases top : nests args = 0
  · rw [top]; exact w
  · rw [layer_low (by omega)]; exact Nat.zero_le _

/-- A test of an operand against a number. -/
theorem fits_test {e : RawExpr} (h : Operand args e) (n W : Nat) :
    Fits C (@codecs codecRanks args) (@codecs powerRanks args) (1 + nests args) W (.binop .eqB e (.num n)) := by
  have ⟨a, b, _, _⟩ := fits_operand (C := C) h W
  have low : nest e ≤ nests args := by
    rcases h with h | ⟨z, rfl⟩
    · exact nests_le.mp (Nat.le_refl _) e h
    · exact Nat.zero_le _
  refine .free ?_ ?_ ?_ W
  · simp only [codec_eqs, opRank]; omega
  · simp only [codec_eqs, opRank]; omega
  · simp only [nest, outer, Bool.false_eq_true, if_false]; omega

/-- The test chain of a memory dispatch. -/
theorem room_memoryChain {tag : RawExpr} {as : List RawExpr} {fail : RawStmt} (dst : String)
    (ht : Operand args tag) (hn : DispatchNames as) (hf : Room C sc args 1025 fail) :
    ∀ cands : List (String × Nat), (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) →
      Room C sc args 1025 (memoryChain tag dst as fail cands)
  | [], _ => hf
  | (g, t) :: cands, hc => by
    have rest := room_memoryChain dst ht hn hf cands fun c h => hc c (.tail _ h)
    change Light _ _ _ _ _ _ (.ite (.binop .eqB tag (.num t)) [.assign (.name dst) (.call g as)]
      [memoryChain tag dst as fail cands])
    light
    · exact fits_test ht t _
    refine ⟨?_, rest⟩
    light
    exact ⟨fits_flat (fun _ => rfl) rfl (by omega), fits_candidate (hc _ (.head _)) hn (by omega)⟩

theorem room_extCall {r : RawExpr} {g : String} {as : List RawExpr} {s : RawStmt} {W : Nat}
    (hr : Fits C (@codecs codecRanks args) (@codecs powerRanks args) (1 + nests args) W r)
    (ha : ∀ a ∈ as, Operand args a) (h : GeneratedExtCall r g as s) : Room C sc args W s := by
  have fail := room_revert (C := C) (sc := sc) (args := args) W
  cases h <;> light
  · exact ⟨hr, fun a h => fits_operand (ha a h) W⟩
  · simpa using fail
  · exact ⟨hr, fun a h => fits_operand (ha a h) W⟩
  · refine ⟨?_, fail, fail, fail⟩
    light
    exact ⟨fits_flat (fun _ => rfl) rfl (by omega), fits_flat (fun _ => rfl) rfl (by omega)⟩

/-- The selector chain of an external dispatch. -/
theorem room_selectorChain {r sl : String} {as : List RawExpr} {n W : Nat} {s : RawStmt}
    (ha : ∀ a ∈ as, Operand args a) (h : SelectorChain r sl as n s) : Room C sc args W s := by
  induction h with
  | other h =>
    exact room_extCall (fits_operand (.inr ⟨r, rfl⟩) W) (List.forall_mem_cons.mpr ⟨.inr ⟨sl, rfl⟩, ha⟩) h
  | test g sel _ h ih =>
    unfold Room
    light
    · exact fits_test (.inr ⟨sl, rfl⟩) sel W
    · exact ⟨room_extCall (fits_operand (.inr ⟨r, rfl⟩) W) ha h, ih⟩

/-- **The reserve of a parent call**, but for the two fields that enter a call by a name of its own.
They are hypotheses, and fail for some callees and arguments (`h(h)`). -/
theorem layered_callBounds [FreshNames] {f : String} (d : Dispatched sc f) (res : Option (Var × PrimTy))
    (w : Nat) (t c rn sf : Bool)
    (named : ∀ g as, args = .name g :: as → WellFoundedRelation.rel
      (layered C (.callRet g as res w false false rn false) sc) (layered C (.callRet f args res w t c rn sf) sc))
    (captured : sc.top = false → ∀ h as k, args = h :: as → WellFoundedRelation.rel
      (layered C (.stmt (candidateCall res as (seName k))) sc) (layered C (.callRet f args res w t c rn sf) sc)) :
    CallBoundsV2 C (layered C) sc f args res w rn (layered C (.callRet f args res w t c rn sf) sc) := by
  have big := reserve_big C f args.length
  have flat {T y e} (hc : ∀ r : Ranks, @codec r e = 0) (hn : nest e = 0) :
      Room C sc args 1025 (.decl T y (some e)) := by light; exact fits_flat hc hn (by omega)
  have plain : castName "address" = true := rfl
  refine { named := named, captured := captured, capture := ?_, destination := ?_, memoryChain := ?_, member := ?_
           candidate := ?_, address := ?_, selector := ?_, receiver := ?_, selectorChain := ?_ }
  · intro e he T y
    have ⟨a, b, c⟩ := room_capture (C := C) (sc := sc) he T y 1025
    exact ⟨a.below d big, b.below d big, c.below d big⟩
  · intro T y; exact Room.below (W := 1025) (by light) d big
  · intro tag dst as cands ht hn _ _ hc
    refine (room_memoryChain dst ht hn ?_ cands hc).below d big
    unfold memoryFail; split
    · exact room_panic
    · exact room_revert _
  · rintro _ r r' g as s rfl hr hs
    refine (room_extCall (W := 1025) ?_ (fun a h => .inl (.tail _ h)) hs).below d big
    rcases hr with rfl | rfl
    · refine .free ?_ ?_ ?_ _ <;> simp only [codecs_eqs, codec_eqs, nests, nest] <;> omega
    · exact fits_flat (fun _ => rfl) rfl (by omega)
  · intro _ g as hg hn _
    exact (room_candidate (W := 1025) (fits_candidate hg hn (by omega))).below d big
  · intro _ T y; exact (flat (fun _ => rfl) rfl).below d big
  · intro _ T y a; exact (flat (fun _ => rfl) rfl).below d big
  · intro _ T y a
    exact (flat (fun r => by simp [codec_eqs, codecs_eqs, cast_rank plain])
      (by simp [nest, nests, plain])).below d big
  · intro _ r sl as n s ha _ _ hs; exact (room_selectorChain (W := 1025) ha hs).below d big

/-- The callee of highest cost is `#callValue`. -/
theorem cost_lt {f : String} (h : f ≠ callValueName) : ElabCallHeight.cost f ≤ 8 := by
  unfold ElabCallHeight.cost
  split <;> first | exact absurd rfl h | decide | (split <;> decide)

/-- Every other callee reserves much less. -/
theorem reserve_low (C : Contract) {g : String} (h : g ≠ callValueName) (n m : Nat) :
    4096 * reserve C g n ≤ reserve C callValueName m := by
  have := Nat.pow_le_pow_right (show 0 < 4096 by decide)
    (show ElabCallHeight.cost g + 2 + 1 ≤ ElabCallHeight.cost callValueName + 2 from
      Nat.add_le_add_right (cost_lt h) 3)
  rw [Nat.pow_succ] at this
  have := Nat.mul_le_mul_left (unit C) this
  simp only [reserve, if_neg h, Nat.add_zero, if_true]
  rw [Nat.mul_comm 4096, Nat.mul_assoc]
  exact Nat.le_trans this (Nat.le_add_right ..)

theorem reserve_args (C : Contract) (n : Nat) :
    reserve C callValueName n = reserve C callValueName 0 + n := by
  simp only [reserve, if_true, Nat.add_zero]

/-- **The reserve of a parent `#callValue(…)`**, all clauses, for fresh names that spell neither
`#callValue` (as for `potential`, `captured_fails_callValue`) nor a counted call. -/
theorem layered_callBounds_callValue [FreshNames]
    (fresh : ∀ k, seName k ≠ callValueName ∧ codecRank (seName k) = 0)
    (res : Option (Var × PrimTy)) (w : Nat) (t c rn sf : Bool) :
    CallBoundsV2 C (layered C) sc callValueName args res w rn
      (layered C (.callRet callValueName args res w t c rn sf) sc) := by
  have d : Dispatched sc callValueName := fun h => absurd rfl h
  refine layered_callBounds d res w t c rn sf ?_ ?_
  · rintro g as rfl
    simp only [layered]
    rw [if_neg (show ¬ (callValueName ≠ callValueName ∧ _) from fun h => h.1 rfl)]
    split
    · exact rank_lt (by simp only [codecs_eqs]; omega) (by simp only [codecs_eqs]; omega)
        (by simp only [nests]; omega) fun _ _ same => by simp only [nests] at same; omega
    · refine rank_lt (by simp only [codecs_eqs]; omega) (by simp only [codecs_eqs]; omega)
        (by simp only [nests]; omega) fun _ _ _ => .inl ?_
      by_cases h : g = callValueName
      · subst h; rw [List.length_cons, reserve_args C as.length, reserve_args C (as.length + 1)]; omega
      · have := reserve_low C h as.length (as.length + 1)
        have := reserve_big C g as.length
        simp only [List.length_cons]; omega
  · rintro _ h as k rfl
    have ⟨name, rank⟩ := fresh k
    refine (room_candidate (W := 1025 + reserve C (seName k) 0) ?_).below d (by
      have := reserve_low C name 0 (h :: as).length
      have := reserve_big C (seName k) 0
      omega)
    refine Fits.bare ?_
    have k₁ : @Ranks.call codecRanks (seName k) = 0 := rank
    have k₂ : @Ranks.call powerRanks (seName k) = 0 := rfl
    have deep : nests as < 1 + nests (h :: as) := by simp only [nests]; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [codec_eqs, codecs_eqs, k₁]; omega
    · simp only [codec_eqs, codecs_eqs, k₂]; omega
    · simp only [nest, nests]; split <;> omega
    · have zero : layers C (1 + nests (h :: as)) as = 0 := Nat.le_zero.mp (layers_le.mpr fun a ha => by
        have := nests_le.mp (Nat.le_refl _) a ha
        rw [layer_low (by omega)]; exact Nat.le_refl _)
      have seat : seat C (seName k) as.length ≤ 1025 + reserve C (seName k) 0 := by
        unfold seat reserve
        rw [if_neg name, if_neg name]
        repeat' split
        all_goals omega
      have big := reserve_big C (seName k) 0
      simp only [layer, zero, gate]
      repeat' split
      all_goals omega

/-- The default names are such. -/
theorem fresh_layered (k : Nat) :
    @seName (.ofPrefixes "se" "sp" "ie" "mv") k ≠ callValueName ∧
      codecRank (@seName (.ofPrefixes "se" "sp" "ie" "mv") k) = 0 := by
  let f := @seName (.ofPrefixes "se" "sp" "ie" "mv") k
  change f ≠ callValueName ∧ codecRank f = 0
  have head : f.data.take 2 = ['s', 'e'] := rfl
  have differs {g : String} (prefixNe : g.data.take 2 ≠ ['s', 'e']) : f ≠ g :=
    fun eq => prefixNe (eq ▸ head)
  have noCodec (g : String) (mem : g ∈ codecNames) : f ≠ g := by
    have checked : codecNames.all (fun g => g.data.take 2 != ['s', 'e']) = true := by decide
    exact differs (by simpa using List.all_eq_true.mp checked g mem)
  have noEncode : encodeBuiltin f = false := by
    apply Bool.eq_false_iff.mpr
    intro enc
    simp only [encodeBuiltin, List.contains_iff_mem] at enc
    exact noCodec f (List.mem_append_right
      ["#sliceDecode", "erc7201", "ecrecover", "abi.decode", "#abiDecode"] enc) rfl
  refine ⟨differs (by decide), ?_⟩
  simp [codecRank, noEncode, noCodec abiDecodeName (by decide),
    noCodec "erc7201" (by decide), noCodec "ecrecover" (by decide),
    noCodec "abi.decode" (by decide), noCodec "#sliceDecode" (by decide)]
end Solidity.ElabKnotLaws.RankPotential
