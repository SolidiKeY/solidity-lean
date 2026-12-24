import Solidity.Examples.SumInvariants.Accounting
import Solidity.Examples.Benchmark.Governance.Voting
import Solidity.Calculus.Sum.Syntax

/-! # Voting: the tallies sum to the weight of the addresses that have voted
This is the direct-vote variant without delegation of `Benchmark/Governance/Voting.lean`, not the full Ballot.
* Cast weight: `castWeight` is `bsum` over all word keys `a` of `weight[a]` where `voted[a]`, with the update laws
  `castWeight_vote`, `castWeight_weight` and `castWeight_frame`. `readFlag` reads the bool cells.
* Invariant `Conserved`: `initial`, `constructor_establishes`, `giveRightToVote_keeps`, `vote_keeps`, for committed
  calls as in every `Keeps`. Consequences: `tally_le_castWeight` and `vote_adds_one`.
* Overflow: the keys are all 2^256 words, so the invariant alone does not exclude it (`almost_control`).
  `vote_overflow_iff` is the exact condition; one other key that has not voted excludes it (`vote_succeeds`).
* Proposals at or above `proposalCount` keep tally 0: `unused_initial`, `constructor_establishes`,
  `giveRightToVote_unused`, `vote_unused`. Control for the invariant: `broken_control` with `full_reverts`. -/
namespace Solidity.Examples.SumInvariants.Voting
open MappingSum Operations Accounting
open Solidity.Examples.Benchmark.Governance.Voting (Voting)
attribute [local irreducible] bsum
attribute [local semireducible] Path.append Path.index

section CastWeight
variable {C : Contract} {s t : Storage C} {f g : Word → Int} {k : Word}
/-- One changed key changes the sum over all word keys by its difference. -/
theorem bsum_word_replace (frame : ∀ j, j ≠ k → g j = f j) :
    bsum (extend g) (2^256) = bsum (extend f) (2^256) - f k + g k := by
  have hk := word_bounds k; unfold Semantics.uintBound at hk
  have e := bsum_replace (f := extend f) (g := extend g) (k := k.val.toNat) (fun i hi => by
    unfold extend; split
    · apply frame; intro e; apply hi; rw [← e]; exact (Int.toNat_natCast i).symm
    · rfl) (2^256)
  rwa [if_pos (by omega), extend_word, extend_word] at e
/-- Summands at most 1 sum to at most the length. The sum reaches the length only if all are 1. -/
theorem bsum_le_length {f : Nat → Int} {n : Nat} (h : ∀ i, i < n → f i ≤ 1) :
    bsum f n ≤ n ∧ (bsum f n = n ↔ ∀ i, i < n → f i = 1) := by
  induction n with
  | zero => simp [bsum_empty]
  | succ n ih => have := ih fun i hi => h i (by omega); have := h n (by omega); rw [bsum_step]; grind
/-- The same bound over all word keys. -/
theorem bsum_word_le (h : ∀ a, f a ≤ 1) : bsum (extend f) (2^256) ≤ Semantics.uintBound ∧
    (bsum (extend f) (2^256) = Semantics.uintBound ↔ ∀ a, f a = 1) := by
  have hN : ((2^256 : Nat) : Int) = Semantics.uintBound := by unfold Semantics.uintBound; omega
  have e := bsum_le_length (f := extend f) (n := 2^256) fun i _ => by
    unfold extend; split
    · exact h _
    · omega
  rw [hN] at e; refine ⟨e.1, e.2.trans ⟨fun hi a => ?_, fun ha i hi => ?_⟩⟩
  · have hk := word_bounds a; unfold Semantics.uintBound at hk
    rw [← extend_word f a]; exact hi _ (by omega)
  · unfold extend; rw [dif_pos hi]; exact ha _
theorem bsum_word_zero (h : ∀ a, f a = 0) : bsum (extend f) (2^256) = 0 := by
  refine Eq.trans (congrArg (fun f => bsum f (2^256)) (funext fun i => ?_)) (bsum_zero (2^256))
  unfold extend; split <;> first | exact h _ | rfl
/-- A bool mapping root. `MapSlot` covers only uint cells. -/
structure FlagSlot (C : Contract) where
  name : Name
  typed : C.rootType name = some (.ref (.mapping .uint (.prim .bool)))
def FlagSlot.cell (m : FlagSlot C) (k : Word) : SRef C (.prim .bool) := ⟨m.name, m.typed, .key k .nil⟩
/-- The bool counterpart of `readWord`. -/ def readFlag (s : Storage C) (p : SRef C (.prim .bool)) : Bool :=
  match s.find p with | some (.prim b) => boolT b | none => false
/-- Sum of `weight[a]` over the word keys `a` with `voted[a]`. -/
def castWeight (w : MapSlot C) (m : FlagSlot C) (s : Storage C) : Int :=
  bsum (extend fun a => if readFlag s (m.cell a) then readWord s (w.cell a) else 0) (2^256)
theorem diverges_root {T U : Ty} {r : SRef C T} {q : SRef C U} (ne : r.root ≠ q.root) :
    Theory.diverges r.labels q.labels = true := by
  rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
  simp only [Semantics.Selector.root.injEq]; exact ne
theorem diverges_key {n : Name} {T : Ty} {h h' : C.rootType n = some (.ref (.mapping .uint T))} {j : Word}
    (ne : k ≠ j) : Theory.diverges (SRef.labels (⟨n, h, .key k .nil⟩ : SRef C T))
      (SRef.labels (⟨n, h', .key j .nil⟩ : SRef C T)) = true := by
  unfold SRef.labels; change Theory.diverges [.root n, .key ⟨.uint, k⟩] [.root n, .key ⟨.uint, j⟩] = true
  simp [Theory.diverges, ne]
theorem flag_save {p : SRef C (.prim .bool)} {b : PrimTy.bool.Denote} (h : s.save p (.prim b) = some t) :
    readFlag t p = boolT b := by unfold readFlag; rw [Storage.find_save_same h]
theorem flag_frame {T : Ty} {r : SRef C T} {v : SVal T} {p : SRef C (.prim .bool)}
    (hd : Theory.diverges r.labels p.labels = true) (h : s.save r v = some t) :
    readFlag t p = readFlag s p := by unfold readFlag; rw [Storage.find_save_frame hd h]
variable {w : MapSlot C} {m : FlagSlot C}
/-- Setting `voted[k]` from false to true adds `weight[k]`. -/
theorem castWeight_vote (ne : m.name ≠ w.name) (hk : readFlag s (m.cell k) = false)
    (hs : s.save (m.cell k) (.prim (p := .bool) true) = some t) :
    castWeight w m t = castWeight w m s + readWord s (w.cell k) := by
  have hr (a) : readWord t (w.cell a) = readWord s (w.cell a) := read_frame (diverges_root ne) hs
  unfold castWeight
  rw [bsum_word_replace (k := k) (f := fun a => if readFlag s (m.cell a) then readWord s (w.cell a) else 0)]
  · simp only [hk, flag_save hs, boolT, hr, Bool.false_eq_true, ↓reduceIte]; omega
  · intro j hj; simp only [hr]; rw [flag_frame (p := m.cell j) (diverges_key (Ne.symm hj)) hs]
/-- Writing `weight[k]` while `voted[k]` is false changes nothing. -/
theorem castWeight_weight (ne : w.name ≠ m.name) (hk : readFlag s (m.cell k) = false) {v : Word}
    (hs : s.save (w.cell k) (.prim v) = some t) : castWeight w m t = castWeight w m s := by
  unfold castWeight; congr 2; funext a
  rw [flag_frame (diverges_root (r := w.cell k) (q := m.cell a) ne) hs]
  by_cases e : k = a
  · subst a; rw [hk]; rfl
  · rw [read_frame (p := w.cell a) (diverges_key e) hs]
/-- Writes to other variables change nothing. -/
theorem castWeight_frame {T : Ty} {r : SRef C T} {x : SVal T} (nw : r.root ≠ w.name) (nm : r.root ≠ m.name)
    (hs : s.save r x = some t) : castWeight w m t = castWeight w m s := by
  unfold castWeight; congr 2; funext a
  rw [flag_frame (diverges_root (q := m.cell a) nm) hs, read_frame (diverges_root (q := w.cell a) nw) hs]
/-- Every key reads the default in the initial storage. -/
theorem find_initial {n : Name} {p : PrimTy} (h : C.rootType n = some (.ref (.mapping .uint (.prim p)))) (k : Word) :
    (Storage.init C).find ⟨n, h, .key k .nil⟩ = some (.prim (PrimTy.dflt p)) := by
  unfold Storage.find Storage.init; dsimp only
  have hd : SVal.dflt (.ref (.mapping .uint (.prim p))) = .map .nil (.prim (PrimTy.dflt p)) := rfl
  rw [SFields.dflt_get h, hd, SVal.find_key, SMap.toList_nil]; rfl
theorem read_initial (k : Word) : readWord (Storage.init C) (w.cell k) = 0 := by
  unfold readWord MapSlot.cell; rw [find_initial w.typed]; rfl
theorem castWeight_initial : castWeight w m (Storage.init C) = 0 := bsum_word_zero fun a => by
  rw [if_neg]; unfold readFlag FlagSlot.cell; rw [find_initial m.typed]; decide
end CastWeight
section Steps
variable {C : Contract} {Γ Δ Ξ : Ctx} {σ : State C Γ}
/-- The storage that a run leaves. -/
def left {H : HTy} (r : TRes (Out C H Γ)) : TRes (Storage C) := r.map (·.st.storage)
theorem left_seq {P : TStep C Γ Δ} {Q : TStep C Δ Ξ} :
    left (TRun.seq P Q σ) = P σ >>= fun o => left (Q o.st) := by
  unfold TRun.seq left; cases P σ with | error e => rfl | ok o => rw [ok_bind]; dsimp only; cases Q o.st <;> rfl
theorem left_last {P : TStep C Γ Δ} : left (TRun.seq P TRun.nil σ) = left (P σ) := by
  rw [left_seq]; cases P σ <;> rfl
/-- A final call leaves what its body leaves, stated over the storage, the transaction and the arguments. -/
theorem left_call {ps Γf : Ctx} {args : Args C Γ ps} {ext : Ext ps Γf} {body : TStep C ps Γf} {a : TEnv C σ.H ps}
    {G : Storage C → TTx → {H : HTy} → TEnv C H ps → TRes (Storage C)} (ha : args.evalT σ = .ok a)
    (h : ∀ τ : State C ps, left (body τ) = G τ.storage τ.tx τ.env) :
    left (TRun.seq (TRun.call args (.rets .nil) ext body) TRun.nil σ) = G σ.storage σ.tx a := by
  rw [left_last]; refine Eq.trans ?_ (h (σ.withEnv a)); unfold TRun.call left; rw [ha]
  change Except.map _ ((body (σ.withEnv a)) >>= _) = _; cases body (σ.withEnv a) <;> rfl
theorem left_require {c : Val C Γ .bool} {b : Bool} {Q : TStep C Γ Δ} (h : c.evalT σ = .ok b) :
    left (TRun.seq (TRun.require c) Q σ) = if b then left (Q σ) else .error .revert := by
  rw [left_seq]; unfold TRun.require; rw [h]; cases b <;> rfl
theorem left_assign {p : PrimTy} {l : Loc C Γ (.prim p)} {e : Val C Γ p} {r : SRef C (.prim p)} {v : p.Denote}
    {t : Storage C} {Q : TStep C Γ Δ} (hl : l.resolveT σ = .ok r) (he : e.evalT σ = .ok v)
    (hs : σ.storage.save r (.prim v) = some t) :
    left (TRun.seq (TRun.assign l (.val e)) Q σ) = left (Q (σ.withStorage t)) := by
  have hv : (Src.val e).valueT σ = .ok (.prim v) := by
    change (e.evalT σ >>= fun x => pure (SVal.prim x)) = _; rw [he]; rfl
  have hw : σ.storage.write r (.prim v) = some t := hs
  rw [left_seq]; unfold TRun.assign; rw [hv, ok_bind, hl, ok_bind, hw]; rfl
/-- A write to a mapping cell succeeds in every typed store. -/
theorem save_cell {n : Name} {p : PrimTy} (h : C.rootType n = some (.ref (.mapping .uint (.prim p)))) (s : Storage C)
    (k : Word) (v : p.Denote) : ∃ t, s.save ⟨n, h, .key k .nil⟩ (.prim v) = some t := by
  have hv (y : SVal (.prim p)) : y.saveM .nil (.prim v) = some (.prim v) := by cases y; rfl
  unfold Storage.save; dsimp only; cases s.get h with
  | map e d => rw [SVal.save_eq_saveM]; unfold SVal.saveM; split <;> rw [hv] <;> exact ⟨_, rfl⟩
theorem save_root {n : Name} {p : PrimTy} (h : C.rootType n = some (.prim p)) (s : Storage C) (v : p.Denote) :
    ∃ t, s.save (.ofRoot n h) (.prim v) = some t := by
  unfold Storage.save SRef.ofRoot; dsimp only; cases s.get h; exact ⟨_, rfl⟩
/-- A uint cell as a word. -/
def wordAt (s : Storage C) (p : SRef C (.prim .uint)) : Word := ⟨readWord s p, decide_eq_true (bounds s p)⟩
theorem find_word {s : Storage C} {p : SRef C (.prim .uint)} (h : (s.find p).isSome = true) :
    s.find p = some (.prim (wordAt s p)) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h; cases x with
  | prim v => exact hx.trans (congrArg (fun v => some (SVal.prim v)) (Subtype.ext 
      (show v.val = readWord s p by unfold readWord; rw [hx])))
theorem root_total {n : Name} (h : C.rootType n = some (.prim .uint)) (s : Storage C) :
    (s.find (.ofRoot n h)).isSome = true := by unfold Storage.find SRef.ofRoot; cases s.get h; rfl
theorem find_flag (m : FlagSlot C) (s : Storage C) (k : Word) :
    s.find (m.cell k) = some (.prim (p := .bool) (readFlag s (m.cell k))) := by
  have h : (s.find (m.cell k)).isSome = true := by
    change ((s.get m.typed).find (.key k .nil)).isSome = true
    cases s.get m.typed with | map e d => rw [SVal.find_key]; split <;> rfl
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h; cases x with | prim b => unfold readFlag; rw [hx]
variable {x y : Word}
theorem read_ok {p : PrimTy} {l : Loc C Γ (.prim p)} {r : SRef C (.prim p)} {v : p.Denote} (hl : l.resolveT σ = .ok r)
    (hf : σ.storage.find r = some (.prim v)) : (Val.read l).evalT σ = .ok v := by
  rw [Val.evalT, hl, ok_bind, hf]; rfl
/-- A comparison of two evaluated words. -/
theorem cmp_ok {op : BinOp} {a b : Val C Γ .uint} {h} {h' : op.ret .uint = .bool} (z : Bool) (ha : a.evalT σ = .ok x)
    (hb : b.evalT σ = .ok y) (hs : op.shortT x = none) 
    (hz : (h' ▸ TRes.ofOpt (op.evalT h x y) : TRes PrimTy.bool.Denote) = .ok z) :
    (Val.binop op h h' a b).evalT σ = .ok z := by
  rw [Val.evalT, ha, ok_bind, hs]; dsimp only; rw [hb, ok_bind]; exact hz
theorem not_ok {a : Val C Γ .bool} {h} {h' : UnOp.not.ret .bool = .bool} {b : Bool} (ha : a.evalT σ = .ok b) :
    (Val.unop .not h h' a).evalT σ = .ok (!b) := by
  rw [Val.evalT, ha, ok_bind]; rfl
/-- A compound assignment to a mapping cell, with its operand evaluated. -/
theorem opAssign_cell {n : Name} {h : C.rootType n = some MapTy} {op : BinOp} {k : Simple C Γ .uint}
    {a : Val C Γ .uint} (ha : a.evalT σ = .ok x) :
    left (TRun.opAssign op (.index .map (.loc (.root n h)) k) a σ) = TRes.ofOpt (do
      let v ← compoundT op .uint (readWord σ.storage ((MapSlot.mk n h).cell (k.evalT σ))) x.val
      σ.storage.save ((MapSlot.mk n h).cell (k.evalT σ)) (.prim v)) := by
  unfold TRun.opAssign; rw [ha, ok_bind]
  change left (opStoreT σ op ((MapSlot.mk n h).cell (k.evalT σ)) x) = _
  unfold opStoreT; rw [find_word ((MapSlot.mk n h).total _ _)]
  change left (TRes.ofOpt (compoundT op .uint (readWord σ.storage _) x.val) >>= _) = _
  cases compoundT op .uint (readWord σ.storage _) x.val with
  | none => rfl
  | some v => obtain ⟨t, ht⟩ := save_cell h σ.storage (k.evalT σ) v
              change left (TRes.ofOpt (σ.storage.save _ _) >>= _) = TRes.ofOpt (σ.storage.save _ _)
              unfold MapSlot.cell; rw [ht]; rfl
/-- Three nested tests are one conjunction. -/ theorem guards {α : Type} {P : Prop} [Decidable P] {a b c : Bool}
    {X Y E : α} (hP : P ↔ a = true ∧ b = true ∧ c = true) (h : X = Y) :
    (if a then if b then if c then X else E else E else E) = if P then Y else E := by
  subst h; simp only [hP]; cases a <;> cases b <;> cases c <;> rfl
end Steps
abbrev weight : MapSlot Voting := ⟨"weight", rfl⟩
abbrev voted : FlagSlot Voting := ⟨"voted", rfl⟩
abbrev choice : MapSlot Voting := ⟨"choice", rfl⟩
abbrev tally : MapSlot Voting := ⟨"tally", rfl⟩
abbrev count : SRef Voting (.prim .uint) := .ofRoot "proposalCount" rfl
abbrev chair : SRef Voting (.prim .uint) := .ofRoot "chairperson" rfl
/-- The writes of a vote for `p` by `c`, in order: the flag, the choice, the tally by checked addition. -/
def voteStore (s : Storage Voting) (c p : Word) : Option (Storage Voting) := do
  let t ← s.save (voted.cell c) (.prim (p := .bool) true)
  let u ← t.save (choice.cell c) (.prim p)
  let v ← compoundT .add .uint (readWord u (tally.cell p)) (readWord u (weight.cell c))
  u.save (tally.cell p) (.prim v)
theorem voteStore_eq {s t u : Storage Voting} {c p : Word} 
    (ht : s.save (voted.cell c) (.prim (p := .bool) true) = some t) (hu : t.save (choice.cell c) (.prim p) = some u) :
    voteStore s c p = (compoundT .add .uint (readWord u (tally.cell p)) (readWord u (weight.cell c))).bind
        fun v => u.save (tally.cell p) (.prim v) := by
  unfold voteStore; simp only [ht, hu, Option.bind_eq_bind, Option.bind_some]
/-- The three `require`s of `vote`. -/ abbrev MayVote (s : Storage Voting) (c p : Word) : Prop :=
  readWord s (weight.cell c) ≠ 0 ∧ readFlag s (voted.cell c) = false ∧ p.val < readWord s count
/-- The word 1. -/ abbrev one : Word := ⟨1, by decide⟩
local macro "body" : tactic => `(tactic| (unfold Prog.run; rw [Prog.runR_eq]; simp only [Prog.runC, Stmt.runC]))
/-- `vote` reverts unless its three `require`s hold and the checked addition fits; otherwise it leaves `voteStore`. -/
theorem vote_run (σ : State Voting [.old, .val .uint]) : left (Prog.run σ sumCall[Voting]{ vote }) =
    if MayVote σ.storage σ.tx.msgSender σ.env.2.1 then TRes.ofOpt (voteStore σ.storage σ.tx.msgSender σ.env.2.1)
    else .error .revert := by
  body
  refine left_call (ps := [.val .uint]) (a := (σ.env.2.1, ())) (G := fun s x _ e =>
    if MayVote s x.msgSender e.1 then TRes.ofOpt (voteStore s x.msgSender e.1) else .error .revert) rfl fun τ => ?_
  dsimp only
  rw [left_require (cmp_ok (!decide (readWord τ.storage (weight.cell τ.tx.msgSender) = 0))
    (read_ok rfl (find_word (weight.total ..))) (y := PrimTy.dflt .uint) rfl rfl rfl)]
  rw [left_require (not_ok (read_ok rfl (find_flag voted ..)))]
  rw [left_require (cmp_ok (decide (τ.env.1.val < readWord τ.storage count))
    (x := τ.env.1) rfl (read_ok rfl (find_word (root_total ..))) rfl rfl)]
  obtain ⟨t, ht⟩ := save_cell voted.typed τ.storage τ.tx.msgSender true
  obtain ⟨u, hu⟩ := save_cell choice.typed t τ.tx.msgSender τ.env.1
  rw [left_assign (p := .bool) (v := true) rfl rfl ht, left_assign (p := .uint) (v := τ.env.1) rfl rfl hu,
    left_last, opAssign_cell (read_ok rfl (find_word (weight.total ..)))]
  refine guards ?_ (by rw [voteStore_eq ht hu]; rfl)
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; rfl
/-- The three `require`s of `giveRightToVote`. -/ abbrev MayGive (s : Storage Voting) (c v : Word) : Prop :=
  c.val = readWord s chair ∧ readFlag s (voted.cell v) = false ∧ readWord s (weight.cell v) = 0
/-- `giveRightToVote(v)` reverts unless its three `require`s hold; otherwise it writes `weight[v] = 1`. -/
theorem give_run (σ : State Voting [.val .uint]) : left (Prog.run σ sumCall[Voting]{ giveRightToVote }) =
    if MayGive σ.storage σ.tx.msgSender σ.env.1 then TRes.ofOpt (σ.storage.save (weight.cell σ.env.1) (.prim one))
    else .error .revert := by
  body
  refine left_call (ps := [.val .uint]) (a := (σ.env.1, ())) (G := fun s x _ e =>
    if MayGive s x.msgSender e.1 then TRes.ofOpt (s.save (weight.cell e.1) (.prim one)) else .error .revert) rfl
    fun τ => ?_
  dsimp only
  rw [left_require (cmp_ok (decide (τ.tx.msgSender.val = readWord τ.storage chair))
    (x := τ.tx.msgSender) rfl (read_ok rfl (find_word (root_total ..))) rfl rfl)]
  rw [left_require (not_ok (read_ok rfl (find_flag voted ..)))]
  rw [left_require (cmp_ok (decide (readWord τ.storage (weight.cell τ.env.1) = 0))
    (read_ok rfl (find_word (weight.total ..))) (y := PrimTy.dflt .uint) rfl rfl rfl)]
  obtain ⟨t, ht⟩ := save_cell weight.typed τ.storage τ.env.1 one
  rw [left_assign (p := .uint) (v := one) rfl rfl ht]
  refine guards ?_ (by unfold MapSlot.cell; rw [ht]; rfl)
  simp only [Bool.not_eq_true', decide_eq_true_eq]; rfl
/-- The writes of the constructor called by `c` with `n` proposals. -/
def deployStore (s : Storage Voting) (c n : Word) : Option (Storage Voting) :=
  (s.save chair (.prim c)).bind fun t => (t.save count (.prim n)).bind fun u => u.save (weight.cell c) (.prim one)
theorem deploy_run (σ : State Voting [.val .uint]) : left (Prog.run σ sumCall[Voting]{ constructor }) =
    TRes.ofOpt (deployStore σ.storage σ.tx.msgSender σ.env.1) := by
  body
  refine left_call (ps := [.val .uint]) (a := (σ.env.1, ())) 
    (G := fun s x _ e => TRes.ofOpt (deployStore s x.msgSender e.1)) rfl fun τ => ?_
  dsimp only
  obtain ⟨t, ht⟩ : ∃ t, τ.storage.save chair (.prim τ.tx.msgSender) = some t := save_root ..
  obtain ⟨u, hu⟩ : ∃ u, t.save count (.prim τ.env.1) = some u := save_root ..
  obtain ⟨x, hx⟩ := save_cell weight.typed u τ.tx.msgSender one
  rw [left_assign (p := .uint) (v := τ.tx.msgSender) rfl rfl ht]
  rw [left_assign (p := .uint) (v := τ.env.1) rfl rfl hu]
  rw [left_assign (p := .uint) (v := one) rfl rfl hx]
  unfold deployStore MapSlot.cell; simp only [ht, hu, hx, Option.bind_some]; rfl
/-- From a run equation: the guards of a successful run held and its writes landed. -/
theorem guarded {C : Contract} {H : HTy} {Γ : Ctx} {r : TRes (Out C H Γ)} {o : Out C H Γ} {P : Prop} [Decidable P]
    {x : Option (Storage C)} (h : left r = if P then TRes.ofOpt x else .error .revert) (hr : r = .ok o) :
    P ∧ x = some o.st.storage := by
  subst hr; split at h
  · exact ⟨‹P›, TRes.ofOpt_ok h.symm⟩
  · cases h

/-- The tallies sum to the cast weight, and every weight is at most 1. -/
def Conserved (s : Storage Voting) : Prop :=
  tally.sum s = castWeight weight voted s ∧ ∀ a, readWord s (weight.cell a) ≤ 1
/-- Different state variables. -/
local macro "apart" : term => `(by first | decide | (dsimp only [MapSlot.cell, FlagSlot.cell, SRef.ofRoot]; decide))
variable {s t : Storage Voting} {c p v : Word}
/-- The writes of a vote by a caller that has not voted: both sums grow by the caller's weight. -/
theorem vote_effect (hc : readFlag s (voted.cell c) = false) (h : voteStore s c p = some t) :
    tally.sum t = tally.sum s + readWord s (weight.cell c) ∧
    castWeight weight voted t = castWeight weight voted s + readWord s (weight.cell c) ∧
    (∀ a, readWord t (weight.cell a) = readWord s (weight.cell a)) ∧ readWord t count = readWord s count ∧
    ∀ q, q ≠ p → readWord t (tally.cell q) = readWord s (tally.cell q) := by
  obtain ⟨a, ha⟩ := save_cell voted.typed s c true
  obtain ⟨b, hb⟩ := save_cell choice.typed a c p
  rw [voteStore_eq ha hb] at h; obtain ⟨x, hx, ht⟩ := Option.bind_eq_some_iff.1 h
  have frame {T : Ty} {r : SRef Voting T} {y : SVal T} {s t : Storage Voting} {q : SRef Voting (.prim .uint)}
      (h : s.save r y = some t) (ne : r.root ≠ q.root) : readWord t q = readWord s q :=
    read_frame (diverges_root ne) h
  have hw (a') : readWord b (weight.cell a') = readWord s (weight.cell a') :=
    (frame hb apart).trans (frame ha apart)
  have hv := checked (x := readWord b (tally.cell p) + readWord b (weight.cell c)) hx
  refine ⟨?_, ?_, fun a' => (frame ht apart).trans (hw a'), ?_, fun q hq => ?_⟩
  · rw [tally.sum_save _ _ _ _ ht, hv, hw, tally.frame apart hb, tally.frame apart ha]; omega
  · rw [castWeight_frame apart apart ht, castWeight_frame apart apart hb]
    exact castWeight_vote apart hc ha
  · exact (frame ht apart).trans ((frame hb apart).trans (frame ha apart))
  · exact (read_frame (diverges_key (Ne.symm hq)) ht).trans ((frame hb apart).trans (frame ha apart))
/-- Zero tallies, zero cast weight. -/ theorem initial : Conserved (Storage.init Voting) := by
  exact ⟨by rw [tally.initial, castWeight_initial], fun a => by rw [read_initial]; decide⟩
/-- Granting weight 1 to an address that has not voted. -/
theorem grant (hi : Conserved s) (hv : readFlag s (voted.cell v) = false)
    (h : s.save (weight.cell v) (.prim one) = some t) : Conserved t := by
  refine ⟨?_, fun a => ?_⟩
  · rw [tally.frame apart h, castWeight_weight apart hv h]; exact hi.1
  · by_cases e : v = a
    · subst a; rw [read_save h]; decide
    · rw [read_frame (p := weight.cell a) (diverges_key e) h]; exact hi.2 a
theorem deploy_effect (h : deployStore (Storage.init Voting) c p = some t) :
    Conserved t ∧ ∀ q, readWord t (tally.cell q) = 0 := by
  unfold deployStore at h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
  have other {n : Name} {hn} {x : Word} {s t : Storage Voting} (h : s.save (.ofRoot n hn) (.prim x) = some t)
      (h1 : n ≠ "weight") (h2 : n ≠ "voted") (h3 : n ≠ "tally") (hi : Conserved s) : Conserved t := by
    refine ⟨?_, fun a => ?_⟩
    · rw [tally.frame h3 h, castWeight_frame h1 h2 h]; exact hi.1
    · rw [read_frame (diverges_root (q := weight.cell a) h1) h]; exact hi.2 a
  have hv : readFlag b (voted.cell c) = false := by
    rw [flag_frame (diverges_root apart) hb, flag_frame (diverges_root apart) ha]
    unfold readFlag FlagSlot.cell; rw [find_initial voted.typed]; rfl
  refine ⟨grant (other hb apart apart apart (other ha apart apart apart initial)) hv h, fun q => ?_⟩
  rw [read_frame (diverges_root apart) h, read_frame (diverges_root apart) hb, read_frame (diverges_root apart) ha]
  exact read_initial q
/-- Proposals at or above `proposalCount` have no votes. -/
def Unused (s : Storage Voting) : Prop := ∀ q : Word, readWord s count ≤ q.val → readWord s (tally.cell q) = 0
theorem unused_initial : Unused (Storage.init Voting) := fun q _ => read_initial q
/-- A successful deployment from the initial storage establishes both invariants. -/
theorem constructor_establishes (σ : State Voting [.val .uint]) (o) (h0 : σ.storage = Storage.init Voting)
    (hr : Prog.run σ sumCall[Voting]{ constructor } = .ok o) : Conserved o.st.storage ∧ Unused o.st.storage := by
  have h := deploy_run σ; rw [hr, h0] at h
  have e := deploy_effect (TRes.ofOpt_ok h.symm); exact ⟨e.1, fun q _ => e.2 q⟩
theorem giveRightToVote_keeps : Keeps Conserved sumCall[Voting]{ giveRightToVote } := by
  intro σ o hi hr; obtain ⟨hg, hs⟩ := guarded (give_run σ) hr; exact grant hi hg.2.1 hs
theorem vote_keeps : Keeps Conserved sumCall[Voting]{ vote } := by
  intro σ o hi hr; obtain ⟨hg, hs⟩ := guarded (vote_run σ) hr; obtain ⟨h1, h2, h3, _⟩ := vote_effect hg.2.1 hs
  exact ⟨by rw [h1, h2, hi.1], fun a => by rw [h3]; exact hi.2 a⟩
theorem giveRightToVote_unused : Keeps Unused sumCall[Voting]{ giveRightToVote } := by
  intro σ o hi hr q hq; have hs := (guarded (give_run σ) hr).2
  rw [read_frame (diverges_root apart) hs] at hq ⊢; exact hi q hq
/-- The guard `proposal < proposalCount` keeps the votes off unused proposals. -/
theorem vote_unused : Keeps Unused sumCall[Voting]{ vote } := by
  intro σ o hi hr q hq; obtain ⟨hg, hs⟩ := guarded (vote_run σ) hr
  obtain ⟨_, _, _, h4, h5⟩ := vote_effect hg.2.1 hs; rw [h4] at hq
  rw [h5 q fun e => by have := hg.2.2; subst e; omega]; exact hi q hq
/-- Every tally is at most the cast weight. -/
theorem tally_le_castWeight {s : Storage Voting} (hi : Conserved s) (p : Word) :
    readWord s (tally.cell p) ≤ castWeight weight voted s := hi.1 ▸ tally.le_sum s p
/-- With weights at most 1, a caller with a nonzero weight has weight 1. -/
theorem weight_one {s : Storage Voting} {c : Word} (hi : Conserved s) (h : readWord s (weight.cell c) ≠ 0) :
    readWord s (weight.cell c) = 1 := by have := hi.2 c; have := (bounds s (weight.cell c)).1; omega
/-- A successful vote raises the sum of the tallies by exactly 1. -/
theorem vote_adds_one (σ : State Voting [.old, .val .uint]) (o) (hi : Conserved σ.storage)
    (hr : Prog.run σ sumCall[Voting]{ vote } = .ok o) : tally.sum o.st.storage = tally.sum σ.storage + 1 := by
  obtain ⟨hg, hs⟩ := guarded (vote_run σ) hr; rw [(vote_effect hg.2.1 hs).1, weight_one hi hg.1]

/-- Checked addition fails exactly at the word bound. -/ theorem add_none {x y : Int} (h : 0 ≤ x + y) :
    compoundT .add .uint x y = none ↔ Semantics.uintBound ≤ x + y := by
  change PrimTy.uint.ofInt? (x + y) = none ↔ _
  simp only [PrimTy.ofInt?, PrimTy.inRange, decide_eq_true_eq]; split <;> simp only [reduceCtorEq, false_iff, true_iff]
    <;> unfold Semantics.uintBound at * <;> omega
/-- With all three guards true, `vote` reverts exactly when the checked addition to the tally fails. -/
theorem vote_reverts_iff (σ : State Voting [.old, .val .uint])
    (hg : MayVote σ.storage σ.tx.msgSender σ.env.2.1) :
    left (Prog.run σ sumCall[Voting]{ vote }) = .error .revert ↔
      compoundT .add .uint (readWord σ.storage (tally.cell σ.env.2.1))
        (readWord σ.storage (weight.cell σ.tx.msgSender)) = none := by
  rw [vote_run, if_pos hg]
  obtain ⟨a, ha⟩ := save_cell voted.typed σ.storage σ.tx.msgSender true
  obtain ⟨b, hb⟩ := save_cell choice.typed a σ.tx.msgSender σ.env.2.1
  rw [voteStore_eq ha hb, read_frame (diverges_root apart) hb, read_frame (diverges_root apart) ha,
    read_frame (diverges_root apart) hb, read_frame (diverges_root apart) ha]
  cases compoundT .add .uint _ _ with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some v => obtain ⟨t, ht⟩ := save_cell tally.typed b σ.env.2.1 v
              rw [Option.bind_some, show b.save (tally.cell _) _ = _ from ht]; exact ⟨nofun, nofun⟩
/-- With weights at most 1, a caller that has not voted keeps the cast weight below the word bound. It is one below
exactly if every other word key has voted with weight 1. -/
theorem castWeight_lt (hi : ∀ a, readWord s (weight.cell a) ≤ 1) (hc : readFlag s (voted.cell c) = false) :
    castWeight weight voted s + 1 ≤ Semantics.uintBound ∧ (castWeight weight voted s + 1 = Semantics.uintBound ↔
      ∀ a, a ≠ c → readFlag s (voted.cell a) = true ∧ readWord s (weight.cell a) = 1) := by
  let f := fun a => if readFlag s (voted.cell a) then readWord s (weight.cell a) else 0
  have e := bsum_word_replace (f := f) (g := fun a => if a = c then 1 else f a) (k := c) fun j hj => if_neg hj
  have hf : f c = 0 := by unfold f; rw [hc]; rfl
  dsimp only at e; rw [hf, if_pos rfl, Int.sub_zero] at e
  have hle (a) : (if a = c then 1 else f a) ≤ 1 := by
    have := hi a; unfold f; split <;> (try split) <;> omega
  have b := bsum_word_le hle; rw [e] at b
  refine ⟨b.1, b.2.trans (forall_congr' fun a => ?_)⟩
  by_cases ha : a = c
  · simp only [ha, ↓reduceIte, ne_eq, not_true_eq_false, false_implies]
  · rw [if_neg ha]; unfold f
    cases readFlag s (voted.cell a) <;> simp [ha]
/-- One tally is the whole sum exactly if every other tally is 0. -/
theorem sum_eq_tally : tally.sum s = readWord s (tally.cell p) ↔
    ∀ q, q ≠ p → readWord s (tally.cell q) = 0 := by
  obtain ⟨t, ht⟩ := save_cell tally.typed s p (PrimTy.dflt .uint)
  have hs := tally.sum_save _ _ _ _ ht; have h0 : (PrimTy.dflt .uint).val = 0 := rfl
  have hr (q) (hq : q ≠ p) : readWord t (tally.cell q) = readWord s (tally.cell q) :=
    read_frame (diverges_key (Ne.symm hq)) ht
  rw [h0] at hs; constructor
  · intro h q hq; have := tally.le_sum t q; have := (bounds t (tally.cell q)).1; rw [← hr q hq]; omega
  · intro h
    have : tally.sum t = 0 := bsum_word_zero fun q => by
      by_cases e : q = p
      · rw [e]; exact (read_save ht).trans h0
      · rw [hr q e]; exact h q e
    omega
/-- The exact overflow condition. Under the invariant, a vote that passes the three guards reverts exactly if all
other word keys have voted with weight 1, all for the same proposal `p`. -/
theorem vote_overflow_iff (σ : State Voting [.old, .val .uint]) (hi : Conserved σ.storage)
    (hg : MayVote σ.storage σ.tx.msgSender σ.env.2.1) :
    left (Prog.run σ sumCall[Voting]{ vote }) = .error .revert ↔
      (∀ a, a ≠ σ.tx.msgSender →
        readFlag σ.storage (voted.cell a) = true ∧ readWord σ.storage (weight.cell a) = 1) ∧
      ∀ q, q ≠ σ.env.2.1 → readWord σ.storage (tally.cell q) = 0 := by
  have hb := bounds σ.storage (tally.cell σ.env.2.1); have hl := tally_le_castWeight hi σ.env.2.1
  obtain ⟨hc, hiff⟩ := castWeight_lt hi.2 hg.2.1
  rw [vote_reverts_iff σ hg, weight_one hi hg.1, add_none (by omega), ← hiff, ← sum_eq_tally, hi.1]; omega
/-- One other word key that has not voted is enough for the vote to succeed. -/
theorem vote_succeeds (σ : State Voting [.old, .val .uint]) (hi : Conserved σ.storage)
    (hg : MayVote σ.storage σ.tx.msgSender σ.env.2.1) {a : Word} (ha : a ≠ σ.tx.msgSender)
    (hv : readFlag σ.storage (voted.cell a) = false) : ∃ t, left (Prog.run σ sumCall[Voting]{ vote }) = .ok t := by
  have h := mt (vote_overflow_iff σ hi hg).1 fun h => by have := (h.1 a ha).1; rw [hv] at this; cases this
  rw [vote_run, if_pos hg] at h ⊢
  cases hs : voteStore σ.storage σ.tx.msgSender σ.env.2.1 with
  | none => rw [hs] at h; exact absurd rfl h | some t => exact ⟨t, rfl⟩

/-- The largest word, with the bound kept symbolic. -/
def top : Word := ⟨Semantics.uintBound - 1, decide_eq_true (by unfold Semantics.uintBound; omega)⟩
/-- One proposal with the largest tally, weight 1 everywhere, and the given `voted` mapping. -/
def full (m : SMap .uint (.prim .bool)) (d : Bool) : Storage Voting :=
  .cons (.prim (PrimTy.dflt .uint)) (.cons (.prim one) (.cons (.map .nil (.prim one))
    (.cons (.map m (.prim (p := .bool) d)) (.cons (.map .nil (.prim (PrimTy.dflt .uint)))
      (.cons (.map (.cons (PrimTy.dflt .uint) (.prim top) .nil) (.prim (PrimTy.dflt .uint))) .nil)))))
variable {m : SMap .uint (.prim .bool)} {d : Bool}
theorem full_weight (a : Word) : readWord (full m d) (weight.cell a) = 1 := by with_unfolding_all rfl
theorem full_count : readWord (full m d) count = 1 := by with_unfolding_all rfl
theorem full_tally : readWord (full m d) (tally.cell (PrimTy.dflt .uint)) = Semantics.uintBound - 1 := by
  with_unfolding_all rfl
theorem full_others (q : Word) (hq : q ≠ PrimTy.dflt .uint) : readWord (full m d) (tally.cell q) = 0 := by
  have h : SFields.get (full m d) tally.typed =
      .map (.cons (PrimTy.dflt .uint) (.prim top) .nil) (.prim (PrimTy.dflt .uint)) := by with_unfolding_all rfl
  unfold readWord Storage.find; dsimp only [MapSlot.cell]
  rw [h, SVal.find_key, SMap.toList_cons, SMap.toList_nil, Semantics.lookupBy, if_neg hq]; rfl
theorem full_sum : tally.sum (full m d) = Semantics.uintBound - 1 := (sum_eq_tally.2 full_others).trans full_tally
theorem full_voted (a : Word) : (full m d).find (voted.cell a) =
    (SVal.map m (.prim (p := .bool) d)).find (.key a .nil) := by
  have h : SFields.get (full m d) voted.typed = .map m (.prim (p := .bool) d) := by with_unfolding_all rfl
  unfold Storage.find; dsimp only [FlagSlot.cell]; rw [h]
/-- In `full`, a caller that has not voted passes the guards of a vote for proposal 0, which reverts at the checked
addition. -/
theorem full_reverts (σ : State Voting [.old, .val .uint]) (hs : σ.storage = full m d)
    (hp : σ.env.2.1 = PrimTy.dflt .uint) (hc : readFlag σ.storage (voted.cell σ.tx.msgSender) = false) :
    MayVote σ.storage σ.tx.msgSender σ.env.2.1 ∧ compoundT .add .uint (readWord σ.storage (tally.cell σ.env.2.1))
      (readWord σ.storage (weight.cell σ.tx.msgSender)) = none ∧
      left (Prog.run σ sumCall[Voting]{ vote }) = .error .revert := by
  have hg : MayVote σ.storage σ.tx.msgSender σ.env.2.1 :=
    ⟨by rw [hs, full_weight]; decide, hc, by rw [hs, hp, full_count]; decide⟩
  rw [vote_reverts_iff σ hg, and_self]; refine ⟨hg, ?_⟩
  rw [hs, hp, full_tally, full_weight, add_none] <;> unfold Semantics.uintBound <;> omega
/-- Control for the invariant. Nobody has voted, yet proposal 0 has the largest tally: the invariant fails, and by
`full_reverts` the vote of every caller reverts at the checked addition. -/
theorem broken_control : ¬ Conserved (full .nil false) ∧
    ∀ a, readFlag (full .nil false) (voted.cell a) = false := by
  have hv (a) : readFlag (full .nil false) (voted.cell a) = false := by
    unfold readFlag; rw [full_voted, SVal.find_key, SMap.toList_nil]; rfl
  refine ⟨fun hi => ?_, hv⟩
  have h := (castWeight_lt hi.2 (hv (PrimTy.dflt .uint))).2.1 (by rw [← hi.1, full_sum]; omega) one (by decide)
  rw [hv] at h; cases h.1
/-- The invariant alone does not exclude the overflow. Everybody but `c` has voted for proposal 0: the invariant holds,
and by `full_reverts` the vote of `c` reverts. No claim is made that calls can reach this store. -/
theorem almost_control (c : Word) : let s := full (.cons c (.prim (p := .bool) false) .nil) true
    Conserved s ∧ readFlag s (voted.cell c) = false := by
  intro s
  have hv (a) : readFlag s (voted.cell a) = !decide (a = c) := by
    unfold readFlag s; rw [full_voted, SVal.find_key, SMap.toList_cons, SMap.toList_nil, Semantics.lookupBy]
    by_cases e : a = c <;> simp only [e, ↓reduceIte, decide_true, decide_false] <;> rfl
  have hc : readFlag s (voted.cell c) = false := by rw [hv, decide_eq_true rfl]; rfl
  have hw (a) : readWord s (weight.cell a) ≤ 1 := Int.le_of_eq (full_weight a)
  have h := (castWeight_lt hw hc).2.2 fun a ha => ⟨by rw [hv, decide_eq_false ha]; rfl, full_weight a⟩
  exact ⟨⟨by rw [full_sum]; omega, hw⟩, hc⟩
/-- The results named in the header, for one axiom check. -/
def results := And.intro @castWeight_vote (And.intro @castWeight_weight (And.intro @initial
  (And.intro @constructor_establishes (And.intro @giveRightToVote_keeps (And.intro @vote_keeps
  (And.intro @tally_le_castWeight (And.intro @vote_adds_one (And.intro @vote_overflow_iff (And.intro @vote_succeeds
  (And.intro @unused_initial (And.intro @giveRightToVote_unused (And.intro @vote_unused
  (And.intro @full_reverts (And.intro @broken_control @almost_control))))))))))))))
/-- info: 'Solidity.Examples.SumInvariants.Voting.results' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms results
end Solidity.Examples.SumInvariants.Voting
