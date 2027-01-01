import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.Surface
import Solidity.Calculus.SurfaceSpec
import Solidity.Examples.Stress.StringsLib.Contract
import Solidity.Examples.Stress.StringsLib.Run
import Solidity.Examples.TotalSpecs.Support

/-!
# StringsLib: `toDecimalString` returns the decimal digits

Direct proofs on the run of the imported program, since the clause language cannot name a
returned string: the string holds the characters of `Nat.toDigits 10 value`, so reading its digits
gives `value` back, and the call always returns.
-/

namespace Solidity.StringsLib
variable {C : Contract} {Γ : Ctx}

/-- The characters `l`, one word each. -/
def codes (l : List Char) : List PrimTy.uint.Denote := l.map fun c => U c.toNat

/-- `n` words, the last `j` of them written: the low digits of `v`. -/
abbrev filled (n b v j : Nat) : List PrimTy.uint.Denote :=
  List.replicate (n - j) (U 0) ++ codes (low b v j)

theorem filled_length {n b v j : Nat} (h : j ≤ n) : (filled n b v j).length = n := by
  rw [List.length_append, List.length_replicate, codes, List.length_map, low_length]; omega

/-- One more digit, written before those there. -/
theorem filled_set {n b v j : Nat} (h : j < n) :
    (filled n b v j).set (n - (j + 1)) (U (Nat.digitChar (v / b ^ j % b)).toNat) = filled n b v (j + 1) := by
  obtain ⟨m, hm⟩ : ∃ m, n - j = m + 1 := ⟨n - j - 1, by omega⟩
  have hm' : n - (j + 1) = m := by omega
  rw [filled, filled, hm, hm', List.set_append_left _ _ (by rw [List.length_replicate]; omega),
    List.replicate_succ', List.set_append_right _ _ (by rw [List.length_replicate]; omega),
    List.length_replicate, Nat.sub_self, List.append_assoc]
  rfl

theorem digit_code : ∀ d, d < 10 → (Nat.digitChar d).toNat = 48 + d := by decide

/-! ### The programs, as the import writes them -/

/-- The body of `decimalLength` and `hexLength`: `b` is the base, `s` divides the rest by it. -/
def lengthT (b : Val C (.val .uint :: .val .uint :: .val .uint :: .val .uint :: Γ) .uint)
    (s : TStep C (.val .uint :: .val .uint :: .val .uint :: .val .uint :: Γ)
      (.val .uint :: .val .uint :: .val .uint :: .val .uint :: Γ)) :
    TStep C (.val .uint :: .val .uint :: Γ) (.val .uint :: .val .uint :: .val .uint :: .val .uint :: Γ) :=
  TRun.seq (TRun.declLocal .uint (some (loc (.there .here)))) <|
  TRun.seq (TRun.declLocal .uint (some (num 1))) <|
  TRun.seq (TRun.loop (cmp .ge (loc (.there .here)) b) .refl
    (TRun.seq s (TRun.seq (TRun.assignLocal .here (bin .addW (loc .here) (num 1))) TRun.nil))) <|
  TRun.seq (TRun.assignLocal (.there (.there .here)) (loc .here)) TRun.nil

theorem length_run {σ : State C (.val .uint :: .val .uint :: Γ)} {v K b : Nat} {c s} (hv : v < 2 ^ 256)
    (hσ : σ.env.2.1 = U v) (hb : 2 ≤ b) (hb' : b < 2 ^ 256) (hK : Top b v K) (hc : ∀ τ, c.evalT τ = .ok (U b))
    (hs : ∀ τ x, x < 2 ^ 256 → τ.env.2.1 = U x →
      Runs τ s (· = τ.setLocal (t := .val .uint) (.there .here) (U (x / b)))) :
    Runs σ (lengthT c s) fun τ => τ = ((σ.setLocal .here (U (K + 1))).push (t := .val .uint)
      (U (v / b ^ K))).push (t := .val .uint) (U (K + 1)) := by
  have hd : ∀ j, v / b ^ j < 2 ^ 256 := fun j => Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv
  have hK' := hK.lt hb hv
  let f j : State C _ := (σ.push (t := .val .uint) (U (v / b ^ j))).push (t := .val .uint) (U (j + 1))
  have hc j : (cmp .ge (loc (.there .here)) c).evalT (f j) = .ok (decide (b ≤ v / b ^ j) : Bool) :=
    (ev_cmp (x := v / b ^ j) (y := b) rfl (hc _) (hd j) hb').1
  refine run_seq (run_decl (w := U (v / b ^ 0)) ?_ (run_seq (run_decl (ev_lit 1 rfl) (run_seq (run_loop f K rfl
    (fun k hk => by rw [hc, decide_eq_true (hK.2 k hk)])
    (by rw [hc, decide_eq_false (by have := hK.1; omega)]) (fun k hk => ?_)
    (run_seq (run_set (w := U (K + 1)) rfl (runs_nil.2 rfl))))))))
  · rw [Nat.pow_zero, Nat.div_one, ← hσ]; rfl
  · refine run_seq (run_mono (hs _ (v / b ^ k) (hd k) rfl) ?_)
    rintro _ rfl
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    exact run_seq (run_set (w := U (k + 1 + 1)) (ev_op (x := k + 1) (y := 1) _ rfl (ev_lit 1 rfl) (by omega)
      (by decide) rfl (wrap_U (by omega) (by omega)) (by omega)) (runs_nil.2 rfl))

/-- The body of the library's `toString(uint256)`, with the names of its call. -/
def toStringT (x y : Var) : TStep C (.mem bytesR :: .val .uint :: Γ)
    (.mem bytesR :: .val .uint :: .mem bytesR :: .val .uint :: Γ) :=
  TRun.seq (TRun.declLocal .uint none) <|
  TRun.seq (TRun.call (.snoc .nil .uint x (loc (.there (.there .here)))) (.val .uint y (some .here))
    (.push (.push .refl)) (lengthT (num 10) (TRun.opAssign .div (.local (.there .here)) (num 10)))) <|
  TRun.seq (TRun.declMem bytesR (some (.newArr (.local .here) rfl)) rfl) <|
  TRun.seq (TRun.loop (cmp .neB (loc (.there .here)) (num 0)) (.push (.push .refl))
    (TRun.seq (TRun.assignLocal (.there .here) (bin .subW (loc (.there .here)) (num 1))) <|
     TRun.seq (TRun.declLocal .uint (some (bin .mod (bin .addW (num 48)
       (bin .mod (loc (.there (.there (.there .here)))) (num 10))) (num 256)))) <|
     TRun.seq (TRun.declLocal .uint (some (loc .here))) <|
     TRun.seq (TRun.assignMem (.index .dyn (.var (.there (.there .here)) rfl) (loc (.there (.there (.there .here)))))
       (.val (loc .here))) <|
     TRun.seq (TRun.opAssign .div (.local (.there (.there (.there (.there (.there .here)))))) (num 10)) TRun.nil)) <|
  TRun.seq (TRun.rebindMem (.there (.there .here)) (.alias (.var .here rfl))) TRun.nil

/-- In the loop: the new string holds `w`, the cursor is `c`, the value `x`. -/
abbrev filling (τ : State C (.mem bytesR :: .val .uint :: Γ)) (w : List PrimTy.uint.Denote) (hw : w.length < 2 ^ 256)
    (c x : Nat) : State C (.mem bytesR :: .val .uint :: .mem bytesR :: .val .uint :: Γ) :=
  let e := TEnv.wk (List.prefix_append τ.H [bytesR]) _ τ.env
  (τ.allocPush (wordsObj τ.H w hw)).withEnv (some (τ.heap.alloc (wordsObj τ.H w hw)).2, U c, e.1, U x, e.2.2)

theorem filling_eq {τ : State C (.mem bytesR :: .val .uint :: Γ)} {w w' : List PrimTy.uint.Denote} (h : w = w')
    {hw hw'} {c x : Nat} : filling τ w hw c x = filling τ w' hw' c x := by subst h; rfl

/-- **The library's `toString(uint256)` returns a new string, the decimal digits of its argument.** -/
theorem toString_run {τ : State C (.mem bytesR :: .val .uint :: Γ)} {v : Nat} (hv : v < 2 ^ 256)
    (hτ : τ.env.2.1 = U v) (x y : Var) :
    Runs τ (toStringT x y) (Holds (.there (.there .here)) (codes (Nat.toDigits 10 v))) := by
  obtain ⟨K, hK⟩ := top_exists (b := 10) (by decide) v
  have hK' := hK.lt (by decide) hv
  have hd : ∀ j, v / 10 ^ j < 2 ^ 256 := fun j => Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv
  have hw : ∀ {j}, j ≤ K + 1 → (filled (K + 1) 10 v j).length < 2 ^ 256 :=
    fun h => by rw [filled_length h]; omega
  let g j h : State C _ := filling τ (filled (K + 1) 10 v j) (hw h) (K + 1 - j) (v / 10 ^ j)
  let f j : State C _ := if h : j ≤ K + 1 then g j h else g 0 (Nat.zero_le _)
  have hf {j} (h : j ≤ K + 1) : f j = g j h := dif_pos h
  have hc {j} (h : j ≤ K + 1) : (cmp .neB (loc (.there .here)) (num 0)).evalT (f j) =
      .ok (!decide (K + 1 - j = 0) : Bool) := by
    rw [hf h]
    exact (ev_cmp (x := K + 1 - j) (y := 0) rfl (ev_lit 0 rfl) (by omega) (by decide)).2.2.2
  refine run_seq (runs_none.2 (run_seq (run_call (a := (U v, ())) ?_
    (run_mono (length_run hv rfl (by decide) (by decide) hK (fun _ => ev_lit 10 rfl)
      fun _ _ h1 h2 => run_opSet h2 (ev_lit 10 rfl) h1 (by decide) rfl rfl (by omega) rfl) ?_))))
  · show Except.ok _ = _
    rw [← hτ]; rfl
  · rintro _ rfl e
    have he : TEnv.wk e _ (τ.push (t := .val .uint) (PrimTy.dflt .uint)).env = (PrimTy.dflt .uint, τ.env) :=
      TEnv.wk_self e _ _
    show Runs (τ.withEnv (TEnv.set (t := .val .uint) .here (U (K + 1)) (TEnv.wk e _ _))) _ _
    rw [he]
    refine run_seq (run_newBytes (n := K + 1) (by omega) rfl fun hz => run_seq ?_)
    refine run_loop f (K + 1) ?_ ?_ ?_ (fun j hj => ?_) (run_seq ?_)
    · rw [hf (Nat.zero_le _)]
      have h1 : (TEnv.wk (List.prefix_append τ.H [bytesR]) _ τ.env).2.1 = U (v / 10 ^ 0) := by
        rw [Nat.pow_zero, Nat.div_one, ← hτ]; rfl
      have h2 : filled (K + 1) 10 v 0 = List.replicate (K + 1) (U 0) := List.append_nil _
      refine Eq.trans ?_ (filling_eq h2.symm (hw := hz))
      simp only [filling, ← h1]
      rfl
    · intro k hk
      rw [hc (by omega), decide_eq_false (by omega)]; rfl
    · rw [hc (Nat.le_refl _), Nat.sub_self]; rfl
    · rw [hf (by omega), hf hj]
      have hm : K + 1 - (j + 1) < 2 ^ 256 := by omega
      have hr : v / 10 ^ j % 10 < 10 := Nat.mod_lt _ (by decide)
      have hn : 48 + v / 10 ^ j % 10 = (Nat.digitChar (v / 10 ^ j % 10)).toNat := (digit_code _ hr).symm
      refine run_seq (run_set (w := U (K + 1 - (j + 1))) (ev_op (x := K + 1 - j) (y := 1) _ rfl (ev_lit 1 rfl)
        (by omega) (by decide) rfl (wrap_U (by omega) hm) hm) ?_)
      refine run_seq (run_decl (w := U (48 + v / 10 ^ j % 10)) (ev_op (x := 48 + v / 10 ^ j % 10) (y := 256) _
        (ev_op (x := 48) (y := v / 10 ^ j % 10) _ (ev_lit 48 rfl)
          (ev_op (x := v / 10 ^ j) (y := 10) _ rfl (ev_lit 10 rfl) (hd j) (by decide) rfl rfl (by omega))
          (by decide) (by omega) rfl (wrap_U rfl (by omega)) (by omega))
        (ev_lit 256 rfl) (by omega) (by decide) rfl
        (by show ((_ % 256 : Nat) : Int) = _; rw [Nat.mod_eq_of_lt (by omega)]) (by omega)) ?_)
      refine run_seq (run_decl (w := U (48 + v / 10 ^ j % 10)) rfl ?_)
      refine run_seq (run_write (τ := τ) (m := K + 1 - (j + 1)) (hw := hw (by omega)) rfl rfl rfl
        (by rw [filled_length (by omega)]; omega) fun hw' => ?_)
      refine run_seq (run_opSet (x := v / 10 ^ j) (y := 10) (n := v / 10 ^ (j + 1)) rfl (ev_lit 10 rfl) (hd j)
        (by decide) rfl ?_ (hd _) (runs_nil.2 ?_))
      · rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; rfl
      · have hs := filled_set (n := K + 1) (b := 10) (v := v) (Nat.lt_of_succ_le hj)
        rw [← hn] at hs
        exact filling_eq (τ := τ) (c := K + 1 - (j + 1)) (x := v / 10 ^ (j + 1)) hs (hw := hw') (hw' := hw hj)
    · rw [hf (Nat.le_refl _)]
      refine ⟨_, rfl, runs_nil.2 ⟨_, rfl, ?_⟩⟩
      refine (wordsAt_new _ _ (hw (Nat.le_refl _))).trans ?_
      rw [filled, Nat.sub_self, toDigits_low (by decide) hK]; rfl

/-! ### The external function -/

local instance : InContract := ⟨StringsLib⟩
open scoped Scoped
open Examples.TotalSpecs.Support

/-- The body of the imported `toDecimalString`: its return, its argument, then what it declares. -/
def toDecimalString := call_part% 2 dl!{ ∀ uint value; [ string memory s = toDecimalString(value); ] true }

/-- **`toDecimalString(value)` returns, and the string holds the decimal digits of `value`.** -/
theorem toDecimalString_digits (σ : State StringsLib [.mem bytesR, .val .uint]) :
    ∃ o, Prog.run σ toDecimalString = .ok o ∧ ∃ r, (Out.st o).env.2.1 = some r ∧
      wordsAt (Out.st o).heap r = codes (Nat.toDigits 10 σ.env.2.1.1.toNat) := by
  obtain ⟨hv, hlt⟩ := word_U σ.env.2.1
  rw [Prog.run, Prog.runR_eq]
  exact run_result (i := .here) (a := show TEnv _ _ [.val .uint] from (σ.env.2.1, ())) rfl (toString_run hlt (by exact hv) _ _)

/-- The characters of a string. -/
def text {H : HTy} (hp : Heap H) (r : HRef H bytesR) : List Char :=
  (wordsAt hp r).map fun w => Char.ofNat w.1.toNat

theorem text_codes {H : HTy} {hp : Heap H} {r : HRef H bytesR} {l : List Char} (h : wordsAt hp r = codes l) :
    text hp r = l := by
  have hc (c : Char) : Char.ofNat (U c.toNat).1.toNat = c := by
    rw [U_toNat (Nat.lt_trans (show c.toNat < 2 ^ 32 from c.val.toNat_lt) (by decide)), Char.ofNat_toNat]
  rw [text, h, codes, List.map_map]
  exact (List.map_congr_left fun c _ => hc c).trans (List.map_id l)

/-- **Its digits, read back, are `value`.** -/
theorem toDecimalString_reads (σ : State StringsLib [.mem bytesR, .val .uint]) :
    ∃ o, Prog.run σ toDecimalString = .ok o ∧ ∃ r, (Out.st o).env.2.1 = some r ∧
      read 10 (text (Out.st o).heap r) = σ.env.2.1.1.toNat := by
  obtain ⟨o, h, r, hr, hw⟩ := toDecimalString_digits σ
  exact ⟨o, h, r, hr, by rw [text_codes hw, read_toDigits (by decide) (by decide)]⟩


end Solidity.StringsLib
