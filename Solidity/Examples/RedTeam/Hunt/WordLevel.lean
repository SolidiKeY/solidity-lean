import Solidity.Evm.Correct
import Solidity.WordLevel.Extension.IntrinsicRun
import Solidity.WordLevel.Extension.LocalArithmetic
import Solidity.WordLevel.Extension.StoragePaths

/-!
# Word-level hunt: the pipeline from typed programs to EVM code

**Claim.** `wordLevelPipeline` (`Solidity/Goals/WordLevel.lean`): for a contract in `Frag`, over
every geometric view, Pass A, Pass B and their composition have certificates. **Result.** No false
claim found.

| Attack | What holds | Premise that excludes the rest, and what happens without it |
|---|---|---|
| 1. packed write | `neighbour_kept` (word level) | `WStmt.Words`: `packed_disagrees` |
| 2. unclean bits | `signed_clean`, `minus_one` | `Allowed`: `dirty_refused`, `dirty_disagrees` |
| 3. colliding slots | `distinct_paths` | `Frag`, each half: `layout_needed`, `bound_needed` |
| 3. colliding keys | `keySlot_ne` | its `RegionsDisjoint`: `hash_needed` |
| 4. array index | see the limits | `Frag`: `array_refused`, `length_clobbered` |
| 4. length near `2 ^ 256` | `DynAt.save` | its `hsep`: `long_array`, `hsep_needed` |
| 5. failure after a write | `revert_after_write` | `WStmt.Words`, for a bad width: `refusal_disagrees` |
| 6. another program | `same_code` | none beyond `Frag`: it holds of every certificate |

Mapping keys, array elements and `revert_after_write` belong to `Solidity/WordLevel/Extension/`: the
pilot has no such paths and no operation that fails, and Pass A emits no packed write.

**Limits of the model**, not false claims:
* `slots_unobserved`: a certificate also accepts code that writes a hashed slot, as only root slots
  are observed (the goal's docstring says so).
* `failure_silent`: the EVM level shows a revert and a fault as it shows an unfinished run.
* `dyn_at_length`, `fixed_at_length`: the view checks no index: it reads and writes at the length.
* `bool` is the only type narrower than a word, so narrow signed types cannot be tested.
-/

namespace Solidity.HuntWordLevel
open Solidity.WordLevel Solidity.Goals.Shrink Solidity.Yul.Views
open Solidity.Roadmap (Cert Pass Event)
open Semantics (structDef lookupBy nodupKeysB)
variable {C : Contract} {V : LayoutView} (hg : V.Geometric) (P : Params)

/-! ## What a certificate says -/
/-- A certified pass from typed programs ends, on an allowed machine, with the typed run's trees.
`pipeline_correct` certifies such a pass: Pass A followed by Pass B. -/
theorem Cert.final {G : Geometry} {π : Pass (typedLang C) (evmLang G P C)} (c : Cert π)
    (p : TStmt C) (h : π.Dom p) (e : Evm.Machine) (he : (evmLang G P C).Allowed e) (r : Nat) :
    ((evmLang G P C).sem (π.run p h) e r).final = some (SFields.trees (p.run (π.envAbs e))) :=
  congrArg Roadmap.Prefix.final
    ((c.need_ok p h e r he trivial trivial trivial).2.2.2.final_eq (o := _) rfl)
/-- Pass A with its domain opened to every program. -/
noncomputable def openA (G : Geometry) (P : Params) (C : Contract) :
    Pass (typedLang C) (wordLang G P C) :=
  { passA G P C with Dom := fun _ => True, run := fun p _ => p.compile G P }
theorem trees_inj : ∀ {fs : List (Name × Ty)} (x y : SFields fs),
    fs.all (fun f => (Ty.layout? f.2).isSome) = true → SFields.trees x = SFields.trees y → x = y
  | _, .nil, .nil, _, _ => rfl
  | _, .cons v x, .cons w y, hl, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hl
    simp only [SFields.trees, List.cons.injEq] at h
    rw [SVal.tree?_inj hl.1 v w h.1, trees_inj x y hl.2 h.2]
theorem trees_at : ∀ {fs : List (Name × Ty)} {T : Ty} (x : SFields fs) (i : Pos fs T),
    (SFields.trees x)[i.toNat]? = some (SVal.tree? (SFields.at x i))
  | _, _, .cons _ _, .here => rfl
  | _, _, .cons _ x, .there i => trees_at x i
theorem physTrees_at (G : Geometry) (m : Phys) : ∀ {fs : List (Name × Ty)} {T : Ty} (i : Pos fs T)
    (s : Nat), (physTrees G P fs s m)[i.toNat]? = some ((Ty.layout? T).bind fun L =>
      G.read P L ⟨.storage, (toWord (s + i.slot)).val, 0⟩ m)
  | _, _, .here, s => rfl
  | _, _, @Pos.there _ U _ _ i, s => by
    simp only [Pos.toNat, Pos.slot, physTrees, List.getElem?_cons_succ, physTrees_at, Nat.add_assoc]

/-! ## Helpers -/
/-- `uint n;` -/
def one : Contract := { vars := [("n", .prim .uint)] }
theorem one_frag : Frag one := ⟨by decide, by decide⟩
/-- `bool b;` -/
def flag : Contract := { vars := [("b", .prim .bool)] }
theorem flag_frag : Frag flag := ⟨by decide, by decide⟩
/-- `int x;` -/
def ints : Contract := { vars := [("x", .prim .int)] }
theorem ints_frag : Frag ints := ⟨by decide, by decide⟩
def uint (n : Nat) (h : n < 2 ^ 256 := by decide) : PrimTy.uint.Denote := uintOfWord n h
theorem bool_word (b : PrimTy.bool.Denote) : PrimTy.word .bool b ≠ 2 := by cases b <;> decide
theorem member_lt (hf : Frag C) {n : Name} {p : PrimTy} (i : Pos C.vars (.ref (.struct n)))
    (j : Pos (structDef n) (.prim p)) : j.toNat < Ty.slots (.ref (.struct n)) :=
  slots_struct (struct_all_prim i rfl hf) ▸ Pos.toNat_lt j
theorem addr_lt (hf : Frag C) {p : PrimTy} : ∀ q : TPath C p, q.addr < 2 ^ 256
  | .root i => Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Pos.slot_add_le i)) hf.2
  | .member i j => Nat.lt_of_le_of_lt (Nat.le_trans
      (Nat.add_le_add_left (Nat.le_of_lt (member_lt hf i j)) _) (Pos.slot_add_le i)) hf.2
theorem same_root {T T' : Ty} (i : Pos C.vars T) (i' : Pos C.vars T') (k k' : Nat)
    (hk : k < Ty.slots T) (hk' : k' < Ty.slots T') (h : i.slot + k = i'.slot + k') :
    T = T' ∧ HEq i i' := Pos.eq_of_toNat i i'
  (Decidable.byContradiction fun e => Pos.disjoint i i' k k' e hk hk' h)
/-- The name of `n` letters `a`. -/
def letters (n : Nat) : Name := String.mk (List.replicate n 'a')
/-- `N` variables `uint a…a;`, of `N - 1, …, 0` letters. -/
def cells : Nat → List (Name × Ty)
  | 0 => []
  | n + 1 => (letters n, .prim .uint) :: cells n
theorem cells_fresh (n : Nat) : ∀ N, N ≤ n → lookupBy (letters n) (cells N) = none
  | 0, _ => rfl
  | N + 1, h => by
    have hk : letters n ≠ letters N := fun e => Nat.ne_of_gt h
      (by simpa [letters] using congrArg List.length (String.mk.inj e))
    simpa only [cells, lookupBy, if_neg hk] using cells_fresh n N (Nat.le_of_succ_le h)
theorem cells_nodup : ∀ N, nodupKeysB (cells N) = true
  | 0 => rfl
  | N + 1 => Bool.and_eq_true_iff.2
    ⟨congrArg Option.isNone (cells_fresh N N (Nat.le_refl N)), cells_nodup N⟩
theorem cells_all (f : Name × Ty → Bool) (h : ∀ n, f (n, .prim .uint) = true) :
    ∀ N, (cells N).all f = true
  | 0 => rfl
  | N + 1 => Bool.and_eq_true_iff.2 ⟨h _, cells_all f h N⟩
theorem cells_sum : ∀ N, slotSum (cells N) = N
  | 0 => rfl
  | N + 1 => (Nat.add_comm 1 _).trans (congrArg (· + 1) (cells_sum N))
theorem cells_pos : ∀ N k, k < N → ∃ i : Pos (cells N) (.prim .uint), i.toNat = k ∧ i.slot = k
  | _ + 1, 0, _ => ⟨.here, rfl, rfl⟩
  | N + 1, k + 1, h =>
    let ⟨i, ht, hs⟩ := cells_pos N k (Nat.lt_of_succ_lt_succ h)
    ⟨.there i, congrArg (· + 1) ht, (congrArg (1 + ·) hs).trans (Nat.add_comm 1 k)⟩
theorem cells_zero : ∀ N {T : Ty} (i : Pos (cells N) T), T = .prim .uint ∧
    SVal.tree? (SFields.at (SFields.dflt (cells N)) i) = some (.leaf 0)
  | _ + 1, _, .here => ⟨rfl, rfl⟩
  | N + 1, _, .there i => cells_zero N i
def many (N : Nat) : Contract where
  vars := cells N
  vars_ok := cells_all _ (fun _ => rfl) N
  vars_nodup := cells_nodup N
theorem compile_locals (G : Geometry) : ∀ (s : TStmt C) (ws ws' : WState),
    (s.compile G P).run G P ws = some ws' → ∀ x, x ≠ tmp → ws'.locals x = ws.locals x
  | .skip, _, _, h, _, _ => by cases h; rfl
  | .seq a b, ws, ws', h, x, hx => by
    obtain ⟨w, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    exact (compile_locals G b w ws' h2 x hx).trans (compile_locals G a ws w h1 x hx)
  | .write q e, ws, ws', h, x, hx => by
    simp only [TStmt.compile, WStmt.run, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.map_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, ⟨_, _, rfl⟩, _, _, _, _, rfl⟩ := h
    exact if_neg hx

/-! ## 6. A certificate for a different program -/
/-- Two programs that a certified pass gives one code leave the same storage, from every storage. -/
theorem same_code (hf : Frag C) {G : Geometry} {π : Pass (typedLang C) (evmLang G P C)}
    (c : Cert π) {p q : TStmt C} (hp : π.Dom p) (hq : π.Dom q) (h : π.run p hp = π.run q hq)
    (σ : Storage C) : p.run σ = q.run σ := by
  obtain ⟨e, he, rfl⟩ := c.envOnto σ trivial
  have hp' := Cert.final P c p hp e he 0
  rw [h, Cert.final P c q hq e he 0] at hp'
  exact trees_inj _ _ hf.1 (Option.some.inj hp').symm
/-- The slot of `m[0]`, for a mapping `m` at slot `0`. -/
def entry : Evm.Slot := .hash ⟨0, Evm.W_pos⟩ (.root 0) 0
/-- `m[0] = 1;`, as code. -/
def stray : List Evm.Instr := [.push (.val ⟨1, by decide⟩), .push (.slot entry), .sstore]
theorem stray_run (e : Evm.Machine) :
    Evm.run stray e = .ok { e with store := Evm.WordStore.write e.store entry 1 } 0 := rfl
/-- Pass B, each program followed by a write to a mapping's slot. -/
def strayB (G : Geometry) (P : Params) (C : Contract) : Pass (wordLang G P C) (evmLang G P C) :=
  { passB G P C with run := fun p _ => p.toEvm ++ stray }

include hg
/-- **Limit.** The pass that also overwrites a mapping's slot has a certificate, though its code
always leaves `1` there. -/
theorem slots_unobserved : Nonempty (Cert (strayB V.geometry P C)) ∧
    ∀ (p : WStmt) (_ : p.Words) (e : Evm.Machine), (evmLang V.geometry P C).Allowed e →
      ∃ e', Evm.run (p.toEvm ++ stray) e = .ok e' 0 ∧ e'.store entry = 1 := by
  have key : ∀ (p : WStmt) (_ : p.Words) (e : Evm.Machine), (evmLang V.geometry P C).Allowed e →
      (∃ e', Evm.run (p.toEvm ++ stray) e = .ok e' 0 ∧ e'.store entry = 1) ∧ ∀ r : Nat,
        (wordLang V.geometry P C).sem p (physOf e) r =
          (evmLang V.geometry P C).sem (p.toEvm ++ stray) e r := fun p hp e he => by
    obtain ⟨_, e', _, hc, _⟩ := WStmt.toEvm_run hg P p hp ⟨fun _ => 0, physOf e⟩ e
      ⟨rfl, fun x => by rw [he.2.2 x]; rfl, fun _ => Nat.pow_pos (by decide)⟩
    have h : Evm.run p.toEvm e = .ok e' 0 := by
      simpa only [List.append_nil, Evm.exec_nil] using hc []
    have h' := (Evm.run_append_ok (c₂ := stray) h).trans (stray_run e')
    refine ⟨⟨_, h', Evm.WordStore.write_same_of_lt _ entry 1 (by decide)⟩, fun r => ?_⟩
    rw [semB_eq hg P p hp e he r r]
    show constant _ r = constant _ r
    simp only [h, h']; rfl
  let c := certB (C := C) hg P
  exact ⟨⟨⟨c.envSound, c.envOnto, fun _ _ _ r => r,
    fun p h e r he _ _ _ => ⟨trivial, trivial, trivial, (key p h e he).2 r ▸ .refl _⟩,
    fun p h e r he _ _ => ⟨r, trivial, trivial, (key p h e he).2 r ▸ .refl _⟩⟩⟩,
    fun p hp e he => (key p hp e he).1⟩

/-! ## 1. A packed write and its neighbour -/
/-- A byte of slot `0`. -/
def byte0 : Goals.Shrink.Loc := ⟨.storage, 0, 0⟩
/-- The one-byte field at offset `0`, and its neighbour. -/
def low : Field := ⟨0, 1, by decide, by decide⟩
def high : Field := ⟨1, 1, by decide, by decide⟩
/-- A one-byte write of `1` to slot `0`. -/
def packed : WStmt := .store 1 byte0 (.lit 1)
/-- The word level writes the byte and keeps its neighbour. -/
theorem neighbour_kept (ws : WState) : ∃ ws', packed.run V.geometry P ws = some ws' ∧
    low.findWord (ws'.phys.storage 0) = ⟨1, by decide⟩ ∧
    high.findWord (ws'.phys.storage 0) = high.findWord (ws.phys.storage 0) := by
  have h := (hg.scalar P .storage low 0 ws.phys trivial).2.1 ⟨1, by decide⟩
  refine ⟨⟨ws.locals, ws.phys.withStorage
    (patchScalarSlot ws.phys.storage 0 low ⟨1, by decide⟩)⟩, ?_, ?_, ?_⟩
  · show (V.geometry.write P (.scalar 1) byte0 (.leaf 1) ws.phys).bind _ = _
    simp only [Geometry.write]
    rw [if_pos (by decide)]
    exact congrArg (fun o => Option.bind o _) h
  · simp only [Phys.withStorage, patchScalarSlot, find_saveSlot, Field.find_saveWord]
  · simp only [Phys.withStorage, patchScalarSlot, find_saveSlot]
    exact Fin.ext (Field.find_save_disjoint low high _ _ (.inl (by decide)))
/-- A machine whose slot `0` holds `n`, and every other slot `0`. -/
def world (n : Nat) (h : n < 2 ^ 256 := by decide) : Evm.Machine :=
  encode (C := one) (.cons (.prim (uint n h)) .nil)

/-- **`Words` is needed**: slot `0` holds `512`, so the neighbour byte is `2`. Pass B's code writes
the whole slot and clears it, and the two levels end differently. -/
theorem packed_disagrees (r : Nat) : ¬ packed.Words ∧
    (evmLang V.geometry P one).Allowed (world 512) ∧
    ((wordLang V.geometry P one).sem packed (physOf (world 512)) r).final ≠
      ((evmLang V.geometry P one).sem packed.toEvm (world 512) r).final := by
  refine ⟨fun h => absurd h.1 (by decide),
    ⟨⟨⟨_, encode_rel hg P one_frag _⟩, physOf_clean _⟩, rfl, fun _ => rfl⟩, fun h => ?_⟩
  obtain ⟨ws', hw, _, hk⟩ := neighbour_kept hg P ⟨fun _ => 0, physOf (world 512)⟩
  obtain ⟨e', he, h0⟩ : ∃ e', Evm.run packed.toEvm (world 512) = .ok e' 0 ∧
    high.findWord ((physOf e').storage 0) ≠ high.findWord ((physOf (world 512)).storage 0) :=
      ⟨_, rfl, by decide +kernel⟩
  simp only [wordLang, evmLang, constant, hw, he, Option.map_some, physTrees, one, Ty.layout?,
    Option.bind_some, Option.some.injEq, List.cons.injEq, and_true, read32 hg P,
    Tree.leaf.injEq] at h
  exact h0 (Fin.ext h ▸ hk)

/-! ## 2. Unclean high bits -/
/-- `Allowed` refuses a machine where the slot of `b` holds `2`, the word of no `bool`. -/
theorem dirty_refused : ¬ (evmLang V.geometry P flag).Allowed (world 2) := by
  intro ⟨⟨⟨σ, h⟩, _⟩, _⟩
  have h := (rel_iff hg P flag_frag.2 σ _).1 h _ .here
  rw [SVal.tree?_prim] at h
  exact bool_word _ (Tree.leaf.inj (Option.some.inj h)).symm

/-- The premise is needed: there even the empty program ends, at the EVM level, with trees that no
typed run of any program has. -/
theorem dirty_disagrees (p : TStmt flag) (σ : Storage flag) (r : Nat) :
    ((evmLang V.geometry P flag).sem (WStmt.toEvm (TStmt.compile V.geometry P (.skip : TStmt flag)))
      (world 2) r).final ≠ some (SFields.trees (p.run σ)) := fun h => by
  change some [V.geometry.read P (.scalar 32) ⟨.storage, (toWord 0).val, 0⟩ _] = _ at h
  rw [read32 hg P] at h
  have h := (congrArg (·[0]?) (Option.some.inj h)).trans (trees_at (p.run σ) .here)
  rw [SVal.tree?_prim] at h
  exact bool_word _ (Tree.leaf.inj (Option.some.inj (Option.some.inj h))).symm

omit hg in
/-- Every word is the word of an `int`: a signed slot has no unclean value. -/
theorem signed_clean (w : Roadmap.Word) : ∃ v : PrimTy.int.Denote, PrimTy.word .int v = w.val := by
  have h := Evm.sgn_range w.isLt
  refine ⟨⟨Evm.sgn w.val, ?_⟩, (int_word_eq _).trans (Evm.toWord_sgn w.isLt)⟩
  simp only [PrimTy.inRange, decide_eq_true_eq]
  exact h
/-- `x = -1;` -/
def minusOne : TStmt ints := .write (.root .here) (.lit ⟨-1, by decide⟩)
omit hg in
/-- A certified pass ends `x = -1;` with all bits of the slot set. -/
theorem minus_one {G : Geometry} {π : Pass (typedLang ints) (evmLang G P ints)} (c : Cert π)
    (h : π.Dom minusOne) (e : Evm.Machine) (he : (evmLang G P ints).Allowed e) (r : Nat) :
    ((evmLang G P ints).sem (π.run _ h) e r).final = some [some (.leaf (2 ^ 256 - 1))] := by
  rw [Cert.final P c minusOne h e he r]
  rcases π.envAbs e with _ | ⟨v, _ | _⟩
  exact congrArg (fun n => some [some (Tree.leaf n)])
    (show PrimTy.word .int ⟨-1, by decide⟩ = 2 ^ 256 - 1 by decide +kernel)

/-! ## 3. Storage paths whose slots collide -/
/-- In the fragment two paths with one location are one path. -/
theorem distinct_paths (hf : Frag C) {p p' : PrimTy} (q : TPath C p) (q' : TPath C p')
    (h : q.loc V.geometry P = q'.loc V.geometry P) : p = p' ∧ HEq q q' := by
  rw [TPath.loc_eq hg P hf.2, TPath.loc_eq hg P hf.2] at h
  have h := toWord_inj (addr_lt hf q) (addr_lt hf q') (Fin.ext (Loc.mk.inj h).2.1)
  cases q with
  | root i => cases q' with
    | root i' =>
      obtain ⟨he, hi⟩ := same_root i i' 0 0 Nat.one_pos Nat.one_pos h
      cases he; cases hi; exact ⟨rfl, .rfl⟩
    | member i' j' => exact nomatch (same_root i i' 0 _ Nat.one_pos (member_lt hf i' j') h).1
  | member i j => cases q' with
    | root i' => exact nomatch (same_root i i' _ 0 (member_lt hf i j) Nat.one_pos h).1
    | member i' j' =>
      obtain ⟨he, hi⟩ := same_root i i' _ _ (member_lt hf i j) (member_lt hf i' j') h
      cases he; cases hi
      obtain ⟨he, hj⟩ := Pos.eq_of_toNat j j' (Nat.add_left_cancel h)
      cases he; cases hj; exact ⟨rfl, .rfl⟩

/-- Where a path has the location of another variable, Pass A has no certificate that covers it. -/
theorem collision (i : Pos C.vars (.prim .uint)) (q : TPath C .uint)
    (hl : q.loc V.geometry P = rootLoc i)
    (hq : ∀ v σ, SFields.at (q.set v σ) i = SFields.at σ i)
    (hm : ∃ m, (wordLang V.geometry P C).Allowed m) :
    ¬ Nonempty (Cert (openA V.geometry P C)) := fun ⟨c⟩ => by
  obtain ⟨m, hm⟩ := hm
  generalize hx : PrimTy.word .uint (SVal.prim! (SFields.at (decode V.geometry P C m) i)) = x
  obtain ⟨v, hv⟩ : ∃ v : PrimTy.uint.Denote, PrimTy.word .uint v ≠ x := by
    by_cases h : x = 0
    · exact ⟨uint 1, by rw [h]; decide⟩
    · exact ⟨uint 0, fun e => h (e.symm.trans rfl)⟩
  have h : ((WStmt.run V.geometry P (TStmt.compile V.geometry P (.write q (.lit v)))
      ⟨fun _ => 0, m⟩).map fun s => physTrees V.geometry P C.vars 0 s.phys) =
      some (SFields.trees (q.set v (decode V.geometry P C m))) :=
    congrArg Roadmap.Prefix.final ((c.need_ok (.write q (.lit v)) trivial m (0 : Nat) hm trivial
      trivial trivial).2.2.2.final_eq (o := _) rfl)
  have hw : (WStmt.run V.geometry P (TStmt.compile V.geometry P (.write q (.lit v)))
      ⟨fun _ => 0, m⟩) = some ⟨fun y => if y = tmp then PrimTy.word .uint v else 0,
        m.withStorage (saveSlot m.storage (toWord i.slot) (toWord (PrimTy.word .uint v)))⟩ := by
    simp only [TStmt.compile, TExpr.compile, WStmt.run, WExpr.eval, Option.map_some,
      Option.bind_some, if_true, hl, rootLoc]
    show (V.geometry.write P (.scalar 32) _ (.leaf _) m).bind _ = _
    rw [write32 hg P _ _ (PrimTy.word_lt .uint v)]; rfl
  rw [hw] at h
  have h := congrArg (fun l => l[i.toNat]?) (Option.some.inj h)
  simp only [trees_at, physTrees_at, hq, SVal.tree?_prim, Ty.layout?, Option.bind_some,
    read32 hg P, Nat.zero_add, Phys.withStorage, find_saveSlot, hx,
    toWord_val (PrimTy.word_lt .uint v)] at h
  exact hv (Tree.leaf.inj (Option.some.inj (Option.some.inj h)))
/-- `Wallet w; uint n;`, where `struct Wallet { uint owner; mapping(uint => uint) stash; }`. -/
def wallet : Contract := { vars := [("w", .ref (.struct "Wallet")), ("n", .prim .uint)] }
/-- A machine whose storage is all zeroes. -/
def zeros : Phys := physOf Evm.Machine.init
/-- **`Frag`'s first half is needed**: the pilot gives `Wallet` no slot, so `w.owner` has the slot
of `n`. -/
theorem layout_needed : ¬ Frag wallet ∧ slotSum wallet.vars < 2 ^ 256 ∧
    ¬ Nonempty (Cert (openA V.geometry P wallet)) := by
  have hb : slotSum wallet.vars < 2 ^ 256 := by decide
  refine ⟨fun h => absurd h.1 (by decide), hb,
    collision hg P (.there .here) (.member (n := "Wallet") .here .here) ?_
      (fun _ _ => SFields.at_put_other _ .here (.there .here) _ (by decide)) ?_⟩
  · rw [TPath.loc_eq hg P hb]; rfl
  · refine ⟨zeros, ⟨.cons (.struct (.cons (.prim (uint 0)) (.cons (.map .nil (.prim (uint 0)))
      .nil))) (.cons (.prim (uint 0)) .nil), ?_⟩, physOf_clean _⟩
    rw [rel_iff hg P hb]
    exact fun T i => match i with | .here => rfl | .there .here => rfl

/-- **`Frag`'s second half is needed**: past `2 ^ 256` variables the slot of number `2 ^ 256` is
slot `0`, though every variable has a layout. (`Frag` also refuses exactly `2 ^ 256`.) -/
theorem bound_needed (N : Nat) (hN : 2 ^ 256 < N) : ¬ Frag (many N) ∧
    (many N).vars.all (fun f => (Ty.layout? f.2).isSome) = true ∧
      ¬ Nonempty (Cert (openA V.geometry P (many N))) := by
  obtain ⟨i, hi, hs⟩ := cells_pos N 0 (by omega)
  obtain ⟨j, hj, ht⟩ := cells_pos N (2 ^ 256) hN
  have hne : j.toNat ≠ i.toNat := by rw [hi, hj]; exact Nat.ne_of_gt (Nat.pow_pos (by decide))
  refine ⟨fun h => Nat.lt_asymm hN (Nat.lt_of_le_of_lt (Nat.le_of_eq (cells_sum N).symm) h.2),
    cells_all _ (fun _ => rfl) N, collision (C := many N) hg P i (.root j) ?_
      (fun _ _ => SFields.at_put_other _ j i _ hne)
      ⟨zeros, ⟨SFields.dflt _, fun T i => ?_⟩, physOf_clean _⟩⟩
  · simp only [TPath.loc, rootLoc]
    rw [hs, ht]
    exact congrArg (fun n => Loc.mk .storage n 0) (Nat.mod_self _)
  · obtain ⟨rfl, h⟩ := cells_zero _ i
    refine Eq.trans ?_ h.symm
    simp only [Ty.layout?, Option.bind_some, rootLoc, read32 hg P]; rfl

omit hg in
/-- **`RegionsDisjoint` is needed**: with a constant hash every two keys have one slot. -/
theorem hash_needed : ∃ H : Storage.Pre → Nat, (∀ p, H p < 2 ^ 256) ∧
    ∀ base k k', keySlot H base k = keySlot H base k' :=
  ⟨fun _ => 0, fun _ => Nat.pow_pos (by decide), fun _ _ _ => rfl⟩

/-! ## 4. An index at the length, and a length near `2 ^ 256` -/
omit hg in
/-- The fragment refuses every array and mapping. -/
theorem array_refused {R : RefTy} (i : Pos C.vars (.ref R)) (h : ∀ n, R ≠ .struct n) :
    ¬ Frag C := fun hf => by
  have := Frag.layout hf.1 hf.1 i
  cases R with
  | struct n => exact h n rfl
  | _ => cases this
/-- `uint[] a; uint n;` -/
def arr : Contract := { vars := [("a", .ref (.array (.prim .uint))), ("n", .prim .uint)] }
/-- What the refusal prevents: the array gets no slot, so a write of `n` sets its length. -/
theorem length_clobbered (m : Phys) (v : Nat) (hv : v < 2 ^ 256) : ¬ Frag arr ∧
    ∃ m', V.geometry.write P (.scalar 32) ((TPath.root (C := arr) (.there .here)).loc V.geometry P)
        (.leaf v) m = some m' ∧ V.geometry.length P (rootLoc (C := arr) .here) m' = v :=
  ⟨array_refused (C := arr) .here (fun _ h => by cases h), _, write32 hg P 0 v hv m,
    (hg.length P .storage 0 0 _).1.trans (toWord_val hv)⟩
/-- The view reads and writes the word `s` at the location `l`. -/
abbrev Accessible (G : Geometry) (P : Params) (l : Goals.Shrink.Loc) (s : Roadmap.Word)
    (m : Phys) :=
  G.read P (.scalar 32) l m = some (.leaf (m.storage s).val) ∧ ∀ v, v < 2 ^ 256 →
    G.write P (.scalar 32) l (.leaf v) m = some (m.withStorage (saveSlot m.storage s (toWord v)))
variable {p : PrimTy} {n : Nat} {base : Roadmap.Word} {m : Phys} {e : SVec (.prim p) n}
  {sh : SList (.prim p)}
/-- At the length the typed read of a dynamic array fails. **Limit:** the view reads the slot past
the end, and writes it. -/
theorem dyn_at_length (h : DynAt m.storage P.hash base e sh) (hn : n < 2 ^ 256) :
    (SVal.array e sh hn).findLive (.at (uint n hn) .nil) = none ∧
    Accessible V.geometry P ((LeafPath.dyn n).loc V.geometry P base m) (dynSlot P.hash base n) m :=
  ⟨(h.find hn _).1.2 (by rw [h.1]; exact Nat.le_of_eq (Int.toNat_natCast n).symm),
    (LeafPath.dyn n).access hg P base m⟩

/-- At the length the typed read and write of a fixed array fail. **Limit:** the view reads and
writes the slot past the array. -/
theorem fixed_at_length (hn : n < 2 ^ 256) (y : SVal (.prim p)) :
    (SVal.fixed e).find (.atF (uint n hn) .nil) = none ∧
    (SVal.fixed e).save (.atF (uint n hn) .nil) y = none ∧
    Accessible V.geometry P ((LeafPath.fixed n n).loc V.geometry P base m)
      (toWord (base.val + n)) m := by
  have hi : (uint n hn).1.toNat = n := Int.toNat_natCast n
  refine ⟨?_, ?_, (LeafPath.fixed n n).access hg P base m⟩
  · rw [find_fixed, hi, List.getElem?_eq_none_iff, SVec.length_toList]; exact Nat.le_refl n
  · rw [save_fixed, hi, if_neg (Nat.lt_irrefl n)]

omit hg in
/-- An array of any length `n < 2 ^ 256` is related to a storage whose length slot holds `n`. -/
theorem long_array (st : SlotView) (H : Storage.Pre → Nat) (base : Roadmap.Word) :
    ∃ (n : Nat) (e : SVec (.prim .uint) n), n = (st base).val ∧ DynAt st H base e .nil := by
  let l : List (SVal (.prim .uint)) := (List.range (st base).val).map fun i =>
    .prim (uintOfWord (st (dynSlot H base i)).val (st (dynSlot H base i)).isLt)
  have hl : l.length = (st base).val := by simp [l]
  refine ⟨_, SVec.ofList l, hl, hl.symm, fun i x hx => ?_⟩
  simp only [SVec.toList_ofList, SList.toList_nil, List.append_nil, l, List.getElem?_map,
    Option.map_eq_some_iff] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  simp only [List.getElem_range]; exact (Int.toNat_natCast _).symm

omit hg in
/-- **`hsep` of `DynAt.save` is needed**: at the greatest length `2 ^ 256 - 1`, unless the data
starts just past the length slot, an index below the length has the length slot, and after a write
there of another word no array of that length is related. -/
theorem hsep_needed (H : Storage.Pre → Nat) (hn : n = 2 ^ 256 - 1)
    (hd : dynSlot H base n ≠ base) : ∃ i, i < n ∧ dynSlot H base i = base ∧
      ∀ (st : SlotView) (v : Nat), v < 2 ^ 256 → v ≠ n →
        ¬ DynAt (saveSlot st (dynSlot H base i) (toWord v)) H base e sh := by
  have hb := base.isLt; have h0 := (dynSlot H base 0).isLt
  obtain ⟨i, hi, h⟩ : ∃ i, i < 2 ^ 256 ∧ dynSlot H base i = base := by
    refine ⟨(base.val + (2 ^ 256 - (dynSlot H base 0).val)) % 2 ^ 256, Nat.mod_lt _ (by decide),
      Fin.ext ?_⟩
    rw [dynSlot_val, Nat.add_mod_mod, ← Nat.add_sub_assoc (Nat.le_of_lt h0), Nat.add_sub_cancel'
      (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  have : i ≠ n := fun e => hd (e ▸ h)
  refine ⟨i, by omega, h, fun st v hv hne hr => hne ?_⟩
  have h1 := hr.1; rwa [h, find_saveSlot, toWord_val hv] at h1

/-! ## 5. A failure after a successful write -/
/-- A full-word write of `1` to slot `0`, then a write of width `0`. -/
def refused : WStmt := .seq (.store 32 byte0 (.lit 1)) (.store 0 byte0 (.lit 2))
/-- The word level refuses the second write and reports no state; the EVM code succeeds with `2`.
`Words` excludes the program. -/
theorem refusal_disagrees (r : Nat) : ¬ refused.Words ∧
    ((wordLang V.geometry P one).sem refused (physOf (world 0)) r).final = none ∧
    ((evmLang V.geometry P one).sem refused.toEvm (world 0) r).final = some [some (.leaf 2)] := by
  refine ⟨fun h => absurd h.2.1 (by decide), ?_, ?_⟩
  · show (((V.geometry.write P (.scalar 32) ⟨.storage, (0 : Roadmap.Word).val, 0⟩ (.leaf 1)
      (physOf (world 0))).bind _).bind _).map _ = none
    rw [write32 hg P _ _ (by decide)]; rfl
  · show some [V.geometry.read P (.scalar 32) ⟨.storage, (toWord 0).val, 0⟩ _] = _
    rw [read32 hg P]; rfl

omit hg in
/-- **Limit.** A revert after a write and a fault both show no events and no final state. -/
theorem failure_silent (G : Geometry) (e : Evm.Machine) (he : (evmLang G P C).Allowed e) (r : Nat) :
    (evmLang G P C).sem (stray ++ [.revert]) e r = ⟨[], none⟩ ∧
    (evmLang G P C).sem [.pop] e r = ⟨[], none⟩ := by
  have h : Evm.run [.pop] e = .fault := by
    simp only [Evm.run, Evm.exec, Evm.Instr.step, he.2.1]; rfl
  exact ⟨rfl, by simp only [evmLang, constant, h]⟩

/-- Storage writes, then a checked operation that fails on two locals: the writes land at the word
level, and then all three levels end without a state (typed and EVM: a revert). -/
theorem revert_after_write (hf : Frag C) (s : TStmt C) {Γ : Ctx} (σ : State C Γ)
    {base : Nat} (hb : 0 < base) {ws : WState} {e : Evm.Machine}
    (hr : Rel V.geometry P C σ.storage ws.phys) (hm : SimB ws e) (hl : LocalRel base σ.env ws)
    {p : PrimTy} {op : BinOp} (hop : Evm.binInFrag op p = true) (hand : op ≠ .and) (hor : op ≠ .or)
    (hacc : op.accepts p = true) (dst : Idx Γ (.val (op.ret p))) (a b : Idx Γ (.val p))
    (hfail : op.evalT hacc (TEnv.get a σ.env) (TEnv.get b σ.env) = none) :
    (∃ ws', (s.compile V.geometry P).run V.geometry P ws = some ws' ∧
      Rel V.geometry P C (s.run σ.storage) ws'.phys ∧
      runLocalBin p op hacc (Evm.lvl base dst) (Evm.lvl base a) (Evm.lvl base b) ws' = none) ∧
    Evm.run ((s.compile V.geometry P).toEvm ++
      localBinCode p op (Evm.lvl base dst) (Evm.lvl base a) (Evm.lvl base b)) e = .revert ∧
    Prog.run σ (s.embed (.cons (.assignLocal dst
      (.binop op hacc rfl (.simple (.local a)) (.simple (.local b)))) .nil)) = .error .revert := by
  obtain ⟨ws', h1, h2⟩ := TStmt.compile_run hg P hf s σ.storage ws.phys ws.locals hr
  obtain ⟨w, m, h3, hc, hs, _⟩ := WStmt.toEvm_run hg P _ (TStmt.compile_words hg P hf s) ws e hm
  cases h1.symm.trans h3
  have hl' : LocalRel base σ.env ws' := fun q i => by
    rw [compile_locals P V.geometry s ws ws' h1 _ (by simp only [Evm.lvl, tmp]; omega)]
    exact hl q i
  have ht := local_bin_assign hl' hs hop hand hor hacc dst a b
  rw [hfail] at ht
  refine ⟨⟨ws', h1, h2, ht.1⟩, (hc _).trans ht.2, ?_⟩
  have hs' : op.shortT (TEnv.get a σ.env) = none := by
    cases op <;> cases p <;> simp_all only [BinOp.shortT, ne_eq, not_true_eq_false]
  rw [TStmt.embed_run]
  apply Evm.Prog.run_cons_error; show TRun.assignLocal dst _ _ = _
  simp only [TRun.assignLocal, Val.evalT, Simple.evalT, State.withStorage, bind, Except.bind, hs',
    hfail, TRes.ofOpt]
open Lean Elab Command in
run_elab do
  for (target, _) in (← getEnv).constants.map₂.toList do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntWordLevel
