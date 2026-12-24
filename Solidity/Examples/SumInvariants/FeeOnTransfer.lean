import Solidity.Calculus.Sum.Syntax
import Solidity.Examples.SumInvariants.Accounting
import Solidity.Examples.Benchmark.TokenExtensions.FeeOnTransfer

/-! # Fee-on-transfer token: the sum of all balances is the supply

The port `Benchmark/TokenExtensions/FeeOnTransfer.lean` states that three balances keep their sum
where `src`, `dst` and `address(0)` are distinct, and leaves that leaf unknown. Here the sum of the
whole mapping is kept without that premise, since each write re-reads its balance.

`transferFrom_runs`, `transfer_runs` and `constructor_runs` say exactly which storages a committed
call ends in. The results follow from them: `constructor_conserved`, `transferFrom_keeps`,
`transfer_keeps`, `no_overflow`, `transferFrom_commits`, `transfer_commits`, `transferFrom_three`,
`transfer_three`, and the runs `self_transfer` and `sink_transfer`. The port's obligations are not
proved here. The section `General` is not specific to this contract. -/
namespace Solidity.Examples.SumInvariants.FeeOnTransfer
open MappingSum Accounting Solidity.Examples.Benchmark.TokenExtensions.FeeOnTransfer
attribute [local semireducible] Path.append Path.index
/-- Two state variables with different names. -/
local macro "roots!" : term => `(by exact of_decide_eq_true (rfl : decide ((_ : String) ≠ _) = true))
/-- The port's contract. -/
local notation "Tok" => TransferFeeToken
section General
variable {C : Contract} {Γ Δ Ξ : Ctx} {m : MapSlot C} {s t u : Storage C} {k : Word} {d e : Int}
/-- The word a storage reference holds. -/
def word (s : Storage C) (p : SRef C (.prim .uint)) : Word := ⟨readWord s p, decide_eq_true (bounds s p)⟩
/-- One checked write `m[k] = m[k] + d`, from `s` to `t`. -/
def Adds (m : MapSlot C) (s : Storage C) (k : Word) (d : Int) (t : Storage C) : Prop :=
  ∃ v : Word, v.val = readWord s (m.cell k) + d ∧ s.save (m.cell k) (.prim v) = some t
/-- The sum moves by the amount. -/ theorem Adds.sum (h : Adds m s k d t) : m.sum t = m.sum s + d := by
  obtain ⟨v, hv, hs⟩ := h; rw [m.sum_save s t k v hs, hv]; omega
/-- A write leaves the words below every other state variable. -/
theorem read_root {T : Ty} {r : SRef C T} {x : SVal T} {p : SRef C (.prim .uint)} (ne : r.root ≠ p.root)
    (hs : s.save r x = some t) : readWord t p = readWord s p := by
  apply read_frame _ hs; rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
  simp only [Semantics.Selector.root.injEq]; exact ne
/-- Words outside the mapping are kept. -/
theorem Adds.frame (h : Adds m s k d t) {p : SRef C (.prim .uint)} (hp : p.root ≠ m.name) :
    readWord t p = readWord s p := by
  obtain ⟨_, _, hs⟩ := h; exact read_root (Ne.symm hp) hs
/-- Other entries are kept. -/
theorem Adds.other (h : Adds m s k d t) {j : Word} (ne : j ≠ k) : readWord t (m.cell j) = readWord s (m.cell j) := by
  obtain ⟨_, _, hs⟩ := h; apply read_frame _ hs; unfold SRef.labels
  change Theory.diverges [.root m.name, .key ⟨.uint, k⟩] [.root m.name, .key ⟨.uint, j⟩] = true
  simp [Theory.diverges, ne.symm]
/-- A defined word takes a checked value exactly when that value is in range. -/
theorem save_iff {p : SRef C (.prim .uint)} (hf : (s.find p).isSome = true) {x : Int} :
    (∃ t, ∃ v : Word, v.val = x ∧ s.save p (.prim v) = some t) ↔ 0 ≤ x ∧ x < Semantics.uintBound := by
  refine ⟨fun ⟨_, v, hv, _⟩ => hv ▸ word_bounds v, fun h => ?_⟩
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ((Decide.Storage.save_isSome s p (.prim ⟨x, decide_eq_true h⟩)).trans hf)
  exact ⟨t, _, rfl, ht⟩
/-- A write moves the gap between sum and supply, from any gap: `balanceFirst` starts at none. -/
theorem Adds.gap {hm : C.rootType "balanceOf" = some MapTy}
    {hp : C.rootType "totalSupply" = some (.prim .uint)} (h : Adds (balances hm) s k e t) (hi : Gap hm hp s d) :
    Gap hm hp t (d + e) := by
  unfold Gap at *; rw [h.sum, h.frame roots!, hi]; omega
/-- `bsum_replace` at a word key. -/
theorem sum_replace {f g : Word → Int} (k : Word) (frame : ∀ j, j ≠ k → g j = f j) :
    bsum (extend g) (2^256) = bsum (extend f) (2^256) - f k + g k := by
  have hk := word_bounds k; unfold Semantics.uintBound at hk
  have e := bsum_replace (f := extend f) (g := extend g) (k := k.val.toNat) (fun i hi => by
    unfold extend; split
    · exact frame _ fun e => hi (by rw [← e]; exact (Int.toNat_natCast i).symm)
    · rfl) (2^256)
  rwa [if_pos (by omega), extend_word, extend_word] at e
/-- Entries that differ only at `keys`: the sum moves by the changes there. With `f` and `g` the entries of
one mapping in two storages, the two `bsum`s are `MapSlot.sum`. -/
theorem sum_support : ∀ {keys : List Word} {f g : Word → Int}, keys.Nodup → (∀ j, j ∉ keys → g j = f j) →
    bsum (extend g) (2^256) = bsum (extend f) (2^256) + (keys.map fun j => g j - f j).sum
  | [], f, g, _, hf => by rw [show g = f from funext fun j => hf j List.not_mem_nil]; exact (Int.add_zero _).symm
  | k :: ks, f, g, nd, hf => by
    obtain ⟨hk, nd⟩ := List.nodup_cons.1 nd
    let h := fun j => if j = k then f k else g j
    have hm : (ks.map fun j => h j - f j) = ks.map fun j => g j - f j := List.map_congr_left (by grind)
    have ih := sum_support (f := f) (g := h) nd (by grind)
    rw [sum_replace (f := h) k fun j hj => (if_neg hj).symm, ih, hm, show h k = f k from if_pos rfl,
      List.map_cons, List.sum_cons]; omega
/-- The step commits in a state satisfying `Q`. The rules below are exact, unlike those of `After`. -/
def Runs (σ : State C Γ) (P : TStep C Γ Δ) (Q : State C Δ → Prop) : Prop := ∃ o, P σ = .ok o ∧ Q o.st
variable {σ : State C Γ} {P : TStep C Γ Δ} {Q : State C Γ → Prop} {p : PrimTy} {c : Val C Γ .bool}
/-- A step that evaluates `x` first. -/ theorem runs_bind {α β : Type} {x : TRes α} {f : α → TRes β} {A : β → Prop} :
    (∃ o, (x >>= f) = .ok o ∧ A o) ↔ ∃ v, x = .ok v ∧ ∃ o, f v = .ok o ∧ A o := by
  cases x <;> simp [bind, Except.bind]
/-- A step that has its result. -/ theorem runs_pure {β : Type} {b : β} {A : β → Prop} : (∃ o, (.ok b : TRes β) = .ok o ∧ A o) ↔ A b :=
  ⟨fun ⟨_, h, q⟩ => by cases h; exact q, fun q => ⟨_, rfl, q⟩⟩
/-- Empty program. -/ theorem runs_nil : Runs σ TRun.nil Q ↔ Q σ := runs_pure
/-- Sequence. -/ theorem runs_seq {N : TStep C Δ Ξ} {R : State C Ξ → Prop} :
    Runs σ (TRun.seq P N) R ↔ Runs σ P fun t => Runs t N R := by
  unfold Runs TRun.seq
  cases P σ with
  | error e => simp
  | ok a => cases h : N a.st <;> simp [h, Except.map]
/-- `require`. -/ theorem runs_require {b : Bool} (hc : c.evalT σ = .ok b) :
    Runs σ (TRun.require c) Q ↔ b = true ∧ Q σ := by
  unfold Runs TRun.require; rw [hc]; cases b <;> simp [bind, Except.bind, boolT, pure, Except.pure]
/-- `if`. -/ theorem runs_ite {a : Ext Γ Δ} {b : Ext Γ Ξ} {N : TStep C Γ Ξ} {v : Bool} (hc : c.evalT σ = .ok v) :
    Runs σ (TRun.ite c a P b N) Q ↔
      if v then Runs σ P fun t => Q (t.drop a) else Runs σ N fun t => Q (t.drop b) := by
  unfold Runs TRun.ite; rw [hc]; cases v
  · cases N σ <;> simp [bind, Except.bind, boolT, Except.map]
  · cases P σ <;> simp [bind, Except.bind, boolT, Except.map]
/-- Uninitialized local. -/ theorem runs_none {R : State C (.val p :: Γ) → Prop} :
    Runs σ (TRun.declLocal p none) R ↔ R (σ.push (t := .val p) (PrimTy.dflt p)) := runs_pure
variable {e : Val C Γ p} {H : p.Denote → Prop} (he : ∀ v, e.evalT σ = .ok v ↔ H v)
include he
/-- Initialized local. -/ theorem runs_decl {R : State C (.val p :: Γ) → Prop} :
    Runs σ (TRun.declLocal p (some e)) R ↔ ∃ v, H v ∧ R (σ.push (t := .val p) v) :=
  runs_bind.trans <| exists_congr fun v => and_congr (he v) runs_pure
/-- Local write. -/ theorem runs_local {i : Idx Γ (.val p)} :
    Runs σ (TRun.assignLocal i e) Q ↔ ∃ v, H v ∧ Q (σ.setLocal i v) :=
  runs_bind.trans <| exists_congr fun v => and_congr (he v) runs_pure
omit he
/-- Storage write. -/ theorem runs_write {l : Loc C Γ (.prim .uint)} {r : SRef C (.prim .uint)} {e : Val C Γ .uint}
    {H : Word → Prop} (hl : l.resolveT σ = .ok r) (he : ∀ v, e.evalT σ = .ok v ↔ H v) :
    Runs σ (TRun.assign l (.val e)) Q ↔
      ∃ t, (∃ v, H v ∧ σ.storage.save r (.prim v) = some t) ∧ Q (σ.withStorage t) := by
  have w (v : Word) : σ.storage.write r (.prim v) = σ.storage.save r (.prim v) := rfl
  simp only [← he]; unfold Runs TRun.assign Src.valueT; rw [hl]
  cases he : e.evalT σ <;> simp [he, bind, Except.bind, pure, Except.pure, w]
  next v => cases h : σ.storage.save r (.prim v) <;> simp [TRes.ofOpt]
/-- Call whose continuation reads the storage alone. -/ theorem runs_call {ps rs Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Δ} {ext : Ext (rs ++ ps) Γf}
    {body : TStep C (rs ++ ps) Γf} {R : State C Δ → Prop} {I : Storage C → Prop} {a : TEnv C σ.H ps}
    (ha : args.evalT σ = .ok a) (hR : ∀ t, R t ↔ I t.storage) :
    Runs σ (TRun.call args ret ext body) R ↔ Runs (ret.enterT (σ.withEnv a)).st body fun t => I t.storage := by
  unfold Runs TRun.call; rw [ha]
  cases h : body (ret.enterT (σ.withEnv a)).st <;> simp [bind, Except.bind, h, pure, Except.pure, hR]
  rfl
/-- A simple value evaluates to itself. -/ theorem simple_ok {e : Simple C Γ p} {v : p.Denote} : (Val.simple e).evalT σ = .ok v ↔ v = e.evalT σ :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ rfl⟩
/-- A value expression has one value. -/ theorem eval_ok {e : Val C Γ p} {x : p.Denote} (h : e.evalT σ = .ok x) (v : p.Denote) : e.evalT σ = .ok v ↔ v = x := by
  rw [h]; exact ⟨fun h => by cases h; rfl, fun h => h ▸ rfl⟩
/-- Reading a resolved word. -/ theorem read_ok {l : Loc C Γ (.prim .uint)} {r : SRef C (.prim .uint)} (hl : l.resolveT σ = .ok r)
    (hf : (σ.storage.find r).isSome = true) : (Val.read l).evalT σ = .ok (word σ.storage r) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hf
  cases x with
  | prim v =>
    unfold Val.evalT; rw [hl]; simp only [bind, Except.bind, hx, TRes.ofOpt, pure, Except.pure]
    congr 1; apply Subtype.ext; change v.val = readWord _ _; unfold readWord; rw [hx]
/-- The range check returns its argument. -/ theorem ofInt_ok {x : Int} {v : Word} : TRes.ofOpt (PrimTy.uint.ofInt? x) = .ok v ↔ v.val = x := by
  constructor
  · intro h; exact checked (TRes.ofOpt_ok h)
  · intro h; have hv : PrimTy.uint.ofInt? v.val = some v := dif_pos v.property
    rw [← h, hv]; rfl
variable {a b : Val C Γ .uint} {x y v : Word}
/-- Checked `+`, the right operand checked too. -/
theorem add_ok {h hq} {H : Word → Prop} (ha : a.evalT σ = .ok x) (hb : ∀ w, b.evalT σ = .ok w ↔ H w) :
    (Val.binop .add h hq a b).evalT σ = .ok v ↔ ∃ w, H w ∧ v.val = x.val + w.val := by
  simp only [← hb]; cases h : b.evalT σ with
  | error => refine iff_of_false (fun h' => ?_) (by simp); unfold Val.evalT at h'; rw [ha, h] at h'; cases h'
  | ok w => simp only [Except.ok.injEq, exists_eq_left']; unfold Val.evalT; rw [ha, h]; exact ofInt_ok
/-- Checked `-`. -/ theorem sub_ok {h hq} (ha : a.evalT σ = .ok x) (hb : b.evalT σ = .ok y) :
    (Val.binop .sub h hq a b).evalT σ = .ok v ↔ v.val = x.val - y.val := by
  unfold Val.evalT; rw [ha, hb]; exact ofInt_ok
/-- `>=`. -/ theorem ge_ok {h hq} (ha : a.evalT σ = .ok x) (hb : b.evalT σ = .ok y) :
    (Val.binop .ge h hq a b : Val C Γ .bool).evalT σ = .ok (decide (y.val ≤ x.val)) := by unfold Val.evalT; rw [ha, hb]; rfl
/-- `!=`. -/ theorem ne_ok {h hq} (ha : a.evalT σ = .ok x) (hb : b.evalT σ = .ok y) :
    (Val.binop .neB h hq a b : Val C Γ .bool).evalT σ = .ok (!decide (x.val = y.val)) := by unfold Val.evalT; rw [ha, hb]; rfl
/-- `&&`. -/ theorem and_ok {a b : Val C Γ .bool} {x y : Bool} {h hq} (ha : a.evalT σ = .ok x) (hb : b.evalT σ = .ok y) :
    (Val.binop .and h hq a b : Val C Γ .bool).evalT σ = .ok (x && y) := by unfold Val.evalT; rw [ha, hb]; cases x <;> cases y <;> rfl
end General
/-- The token's storage. -/ abbrev Store := Storage Tok
/-- `balanceOf[k]`. -/ abbrev bal (s : Store) (k : Word) : Int := readWord s ((balances rfl).cell k)
/-- The slot `fee`: the model keeps an immutable in storage. -/ abbrev feeRef : SRef Tok (.prim .uint) := .ofRoot "fee" rfl
/-- `fee`. -/ abbrev fee (s : Store) : Int := readWord s feeRef
/-- The slot `allowance[i][j]`. -/
def allowRef (i j : Word) : SRef Tok (.prim .uint) := ⟨"allowance", rfl, .key i (.key j .nil)⟩
/-- The infinite allowance. -/ def maxWord : Word := ⟨115792089237316195423570985008687907853269984665640564039457584007913129639935, by decide⟩
/-- `address(0)`, the sink. -/ def zero : Word := ⟨0, by decide⟩
/-- Every allowance is defined. -/ theorem allow_total (s : Store) (i j : Word) : (s.find (allowRef i j)).isSome = true :=
  Option.isSome_iff_ne_none.2 (Storage.find_ne_none_total s (allowRef i j) rfl)
/-- The allowance branch: a third party's finite allowance is spent, anything else changes nothing. -/
def Spent (s : Store) (src caller wad : Word) (u : Store) : Prop :=
  if src ≠ caller ∧ readWord s (allowRef src caller) ≠ maxWord.val then
    ∃ v : Word, v.val = readWord s (allowRef src caller) - wad.val ∧
      s.save (allowRef src caller) (.prim v) = some u
  else u = s
/-- The three balance writes, each reading the storage that the one before it left, end in `R`. The checked
`wad - fee` is a word, so the fee is at most `wad`. -/
def Paid (s : Store) (caller src dst wad : Word) (R : Store → Prop) : Prop :=
  wad.val ≤ bal s src ∧ ∃ a, Spent s src caller wad a ∧ ∃ u, Adds (balances rfl) a src (-wad.val) u ∧
    ∃ w, (∃ net : Word, net.val = wad.val - fee u ∧ Adds (balances rfl) u dst net.val w) ∧
    ∃ t, Adds (balances rfl) w zero (fee w) t ∧ R t
section Reads
variable {Γ : Ctx} {σ : State Tok Γ} {i j w : Simple Tok Γ .uint}
/-- Read `balanceOf[i]`. -/ theorem bal_ok {e : Val Tok Γ .uint} {k : Word} (he : e.evalT σ = .ok k) {h} :
    (Val.read (.index .map (.loc (.root "balanceOf" h)) e)).evalT σ = .ok (word σ.storage ((balances rfl).cell k)) :=
  read_ok (by simp only [Loc.resolveT, SPath.resolveT, he]; rfl) ((balances rfl).total ..)
/-- Read `fee`. -/ theorem fee_ok {h} :
    (Val.read (.root "fee" h)).evalT σ = .ok (word σ.storage feeRef) := read_ok (r := feeRef) rfl rfl
/-- `allowance[i][j]` as a location. -/
abbrev allowLoc (i j : Simple Tok Γ .uint) : Loc Tok Γ (.prim .uint) :=
  .index .map (.loc (.index .map (.loc (.root "allowance" rfl)) (.simple i))) (.simple j)
/-- Resolve `allowance[i][j]`. -/ theorem allowLoc_ok :
    (allowLoc i j).resolveT σ = .ok (allowRef (i.evalT σ) (j.evalT σ)) := by
  have c := CloseS.checkIndex_map_total σ.storage "allowance" (C := Tok) rfl (.key (i.evalT σ) .nil) rfl (j.evalT σ)
  simp only [Loc.resolveT, SPath.resolveT, Val.evalT]
  change (TRes.ofOpt (Storage.checkIndex _ _ _ _) >>= fun _ => _) = _
  erw [c]; rfl
/-- Read `allowance[i][j]`. -/ theorem allow_ok :
    (Val.read (allowLoc i j)).evalT σ = .ok (word σ.storage (allowRef (i.evalT σ) (j.evalT σ))) :=
  read_ok allowLoc_ok (allow_total ..)
/-- The allowance branch commits exactly along `Spent`. -/ theorem runs_spent {a b : Ext Γ Γ} {Q : State Tok Γ → Prop} (ha : ∀ t : State Tok Γ, t.drop a = t)
    (hb : ∀ t : State Tok Γ, t.drop b = t) :
    Runs σ (TRun.ite (.binop .and rfl rfl (.binop .neB rfl rfl (.simple i) (.simple (.env .msgSender rfl)))
        (.binop .neB rfl rfl (.read (allowLoc i (.env .msgSender rfl))) (.simple (.lit maxWord.val rfl)))) a
      (TRun.seq (TRun.require (.binop .ge rfl rfl (.read (allowLoc i (.env .msgSender rfl))) (.simple w)))
        (TRun.seq (TRun.assign (allowLoc i (.env .msgSender rfl))
          (.val (.binop .sub rfl rfl (.read (allowLoc i (.env .msgSender rfl))) (.simple w)))) TRun.nil)) b TRun.nil) Q ↔
      ∃ u, Spent σ.storage (i.evalT σ) σ.tx.msgSender (w.evalT σ) u ∧ Q (σ.withStorage u) := by
  have e : (i.evalT σ).val = σ.tx.msgSender.val ↔ i.evalT σ = σ.tx.msgSender := ⟨Subtype.ext, congrArg _⟩
  refine (runs_ite (and_ok (ne_ok rfl rfl) (ne_ok allow_ok rfl))).trans ?_
  simp only [ha, hb]; unfold Spent
  by_cases h : i.evalT σ ≠ σ.tx.msgSender ∧ readWord σ.storage (allowRef (i.evalT σ) σ.tx.msgSender) ≠ maxWord.val
  · rw [if_pos (by simpa [← e] using h)]; simp only [if_pos h]
    refine runs_seq.trans <| (runs_require (ge_ok allow_ok rfl)).trans ?_
    rw [decide_eq_true_eq]
    refine (and_congr_right' <| runs_seq.trans <| (runs_write allowLoc_ok fun v => sub_ok allow_ok rfl).trans <|
      exists_congr fun t => and_congr_right' runs_nil).trans ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨_, ⟨v, hv, _⟩, _⟩ := h; have := (word_bounds v).1; exact Int.sub_nonneg.1 (hv ▸ this)
  · rw [if_neg (by simpa [← e] using h)]; simp only [if_neg h, exists_eq_left]; exact runs_nil
end Reads
/-- The body of `transferFrom`, inlined in both calls. -/ local macro "body_runs" : tactic => `(tactic| (
  refine runs_seq.trans <| (runs_require (ge_ok (bal_ok rfl) rfl)).trans ?_
  rw [decide_eq_true_eq]
  refine and_congr_right' ?_
  refine runs_seq.trans <| (runs_spent (fun _ => rfl) (fun _ => rfl)).trans <|
    exists_congr fun a => and_congr_right' ?_
  refine runs_seq.trans <| (runs_write (r := (balances rfl).cell _) rfl fun v => sub_ok (bal_ok rfl) rfl).trans ?_
  refine exists_congr fun u => and_congr Iff.rfl ?_
  refine runs_seq.trans <| (runs_write (r := (balances rfl).cell _) rfl fun v =>
    add_ok (bal_ok rfl) fun n => sub_ok rfl fee_ok).trans ?_
  refine exists_congr fun w => and_congr ⟨fun ⟨v, ⟨n, hn, hv⟩, hs⟩ => ⟨n, hn, v, hv, hs⟩,
    fun ⟨n, hn, v, hv, hs⟩ => ⟨v, ⟨n, hn, hv⟩, hs⟩⟩ ?_
  refine runs_seq.trans <| (runs_decl (eval_ok fee_ok)).trans ?_
  rw [exists_eq_left]
  refine runs_seq.trans <| (runs_decl fun v => (add_ok (bal_ok rfl) fun _ => simple_ok).trans exists_eq_left).trans ?_
  refine (exists_congr fun v => and_congr_right' <| runs_seq.trans <|
    (runs_write (r := (balances rfl).cell zero) rfl fun _ => simple_ok).trans <|
      exists_congr fun t => and_congr exists_eq_left (runs_seq.trans <| (runs_local fun _ => simple_ok).trans <| exists_eq_left.trans runs_nil)).trans ?_
  exact ⟨fun ⟨v, hv, t, hs, r⟩ => ⟨t, ⟨v, hv, hs⟩, r⟩, fun ⟨t, ⟨v, hv, hs⟩, r⟩ => ⟨v, hv, t, hs, r⟩⟩))
/-- The state of the call `transferFrom(src, dst, wad)`. -/
abbrev FromState := State Tok [.old, .val .uint, .val .uint, .val .uint]
/-- The state of the call `transfer(dst, wad)`. -/
abbrev SendState := State Tok [.old, .val .uint, .val .uint]
/-- `src`. -/ abbrev Src (σ : FromState) : Word := TEnv.get (.there (.there (.there .here))) σ.env
/-- `dst`. -/ abbrev Dst {Γ} (σ : State Tok (.old :: .val .uint :: .val .uint :: Γ)) : Word :=
  TEnv.get (.there (.there .here)) σ.env
/-- `wad`. -/ abbrev Wad {Γ} (σ : State Tok (.old :: .val .uint :: Γ)) : Word := TEnv.get (.there .here) σ.env
/-- From a program's run to its steps. -/
theorem run_iff {Γ Δ : Ctx} {P : Prog Tok Γ Δ} {R : Store → Prop} {σ : State Tok Γ} :
    (∃ o, Prog.run σ P = .ok o ∧ R o.st.storage) ↔ Runs σ P.runC fun t => R t.storage := by
  unfold Prog.run Runs; rw [Prog.runR_eq]
/-- `transferFrom` commits exactly where `Paid` says. -/
theorem transferFrom_runs (σ : FromState) (R : Store → Prop) :
    (∃ o, Prog.run σ sumCall[TransferFeeToken]{ transferFrom } = .ok o ∧ R o.st.storage) ↔
      Paid σ.storage σ.tx.msgSender (Src σ) (Dst σ) (Wad σ) R := by
  rw [run_iff]; simp only [Prog.runC, Stmt.runC]
  refine runs_seq.trans <| runs_none.trans <| runs_seq.trans <| (runs_call (σ := σ.push (t := .val .bool) false) (I := R)
    (a := show TEnv Tok σ.H [.val .uint, .val .uint, .val .uint] from (Wad σ, Dst σ, Src σ, ())) rfl fun t => ?_).trans ?_
  · exact runs_seq.trans <| (runs_local fun _ => simple_ok).trans <| exists_eq_left.trans runs_nil
  body_runs
/-- `transfer` commits exactly where its caller pays; the allowance branch is not taken. -/
theorem transfer_runs (σ : SendState) (R : Store → Prop) :
    (∃ o, Prog.run σ sumCall[TransferFeeToken]{ transfer } = .ok o ∧ R o.st.storage) ↔
      Paid σ.storage σ.tx.msgSender σ.tx.msgSender (Dst σ) (Wad σ) R := by
  rw [run_iff]; simp only [Prog.runC, Stmt.runC]
  refine runs_seq.trans <| runs_none.trans <| runs_seq.trans <| (runs_call (σ := σ.push (t := .val .bool) false) (I := R)
    (a := show TEnv Tok σ.H [.val .uint, .val .uint] from (Wad σ, Dst σ, ())) rfl fun t => ?_).trans ?_
  · exact runs_seq.trans <| (runs_local fun _ => simple_ok).trans <| exists_eq_left.trans runs_nil
  refine runs_seq.trans <| (runs_decl fun _ => simple_ok).trans ?_
  rw [exists_eq_left]
  refine runs_seq.trans <| runs_none.trans <| runs_seq.trans <| (runs_call (I := R) rfl fun t => ?_).trans ?_
  · exact runs_seq.trans <| (runs_local fun _ => simple_ok).trans <| exists_eq_left.trans runs_nil
  body_runs
/-- The constructor commits exactly along its three writes. -/
theorem constructor_runs (σ : State Tok [.val .uint, .val .uint]) (R : Store → Prop) :
    (∃ o, Prog.run σ sumCall[TransferFeeToken]{ constructor } = .ok o ∧ R o.st.storage) ↔
      ∃ t, (∃ v, v = TEnv.get (.there .here) σ.env ∧ σ.storage.save (supply rfl) (.prim v) = some t) ∧
      ∃ u, (∃ v, v = TEnv.get (.there .here) σ.env ∧ t.save ((balances rfl).cell σ.tx.msgSender) (.prim v) = some u) ∧
      ∃ w, (∃ v, v = TEnv.get .here σ.env ∧ u.save feeRef (.prim v) = some w) ∧ R w := by
  rw [run_iff]; simp only [Prog.runC, Stmt.runC]
  refine runs_seq.trans <| (runs_call (I := R) (a := show TEnv Tok σ.H [.val .uint, .val .uint] from
      (TEnv.get .here σ.env, TEnv.get (.there .here) σ.env, ())) rfl fun t => runs_nil).trans ?_
  refine runs_seq.trans <| (runs_write rfl fun _ => simple_ok).trans <| exists_congr fun t => and_congr Iff.rfl ?_
  refine runs_seq.trans <| (runs_write (r := (balances rfl).cell _) rfl fun _ => simple_ok).trans <|
    exists_congr fun u => and_congr Iff.rfl ?_
  exact runs_seq.trans <| (runs_write (r := feeRef) rfl fun _ => simple_ok).trans <|
    exists_congr fun u => and_congr Iff.rfl runs_nil
/-- `sum(balanceOf) == totalSupply`. -/ abbrev inv := conserved (C := Tok) rfl rfl
/-- `sum(balanceOf) == totalSupply + d`. -/
abbrev gap (d : Int) (s : Store) : Prop := Gap (C := Tok) rfl rfl s d
/-- The library's sum, at `balanceOf`. -/ abbrev total (s : Store) : Int := (balances rfl).sum s
/-- `totalSupply`. -/ abbrev sup (s : Store) : Int := readWord s (supply rfl)
/-- `omega` past the abbreviations. -/
local macro "arith" : tactic => `(tactic| ((try dsimp only [bal, fee, sup, total] at *); omega))
section Effects
variable {s t u w : Store} {src dst caller wad k : Word} {d : Int}
/-- The allowance branch keeps every other variable. -/ theorem Spent.frame (h : Spent s src caller wad t) {p : SRef Tok (.prim .uint)}
    (hp : p.root ≠ "allowance") : readWord t p = readWord s p := by
  unfold Spent at h; split at h
  · obtain ⟨_, _, hs⟩ := h; exact read_root (Ne.symm hp) hs
  · rw [h]
/-- The allowance branch keeps the sum. -/ theorem Spent.sum (h : Spent s src caller wad t) : total t = total s := by
  unfold Spent at h; split at h
  · obtain ⟨_, _, hs⟩ := h; exact MapSlot.frame _ roots! hs
  · rw [h]
/-- The allowance branch commits for the owner, for the infinite allowance, or for enough allowance. -/ theorem spent_exists : (∃ t, Spent s src caller wad t) ↔ src = caller ∨
    readWord s (allowRef src caller) = maxWord.val ∨ wad.val ≤ readWord s (allowRef src caller) := by
  have hb := bounds s (allowRef src caller); have := word_bounds wad
  unfold Spent; split
  · next h => rw [save_iff (allow_total ..)]; simp only [h.1, h.2, false_or]; omega
  · next h => exact iff_of_true ⟨s, rfl⟩ (by simpa only [or_assoc] using Or.inl (Classical.not_not.1 fun e => h (not_or.1 e)))
/-- A transfer keeps the gap between sum and supply, for every aliasing. -/ theorem Paid.gap (h : Paid s caller src dst wad (t = ·)) (hi : Gap rfl rfl s d) : Gap rfl rfl t d := by
  obtain ⟨_, a, ha, u, hu, w, ⟨n, hn, hw⟩, _, ht, rfl⟩ := h
  have ga : Gap rfl rfl a d := by
    unfold Gap at *; rw [ha.frame roots!]; exact ha.sum.trans hi
  have g := ht.gap (hw.gap (hu.gap ga))
  have hf : fee w = fee u := hw.frame roots!
  unfold Gap at *; arith
/-- A transfer keeps the supply. -/ theorem Paid.sup_eq (h : Paid s caller src dst wad (t = ·)) : sup t = sup s := by
  obtain ⟨_, a, ha, u, hu, w, ⟨_, _, hw⟩, _, ht, rfl⟩ := h
  have e : (supply (C := Tok) rfl).root ≠ "balanceOf" := roots!
  exact (ht.frame e).trans <| (hw.frame e).trans <| (hu.frame e).trans <| (ha.frame roots!)
/-- A transfer keeps every other balance. -/ theorem Paid.other (h : Paid s caller src dst wad (t = ·)) (hs : k ≠ src) (hd : k ≠ dst) (hz : k ≠ zero) :
    bal t k = bal s k := by
  obtain ⟨_, a, ha, u, hu, w, ⟨_, _, hw⟩, _, ht, rfl⟩ := h
  exact (ht.other hz).trans <| (hw.other hd).trans <| (hu.other hs).trans <| ha.frame roots!
/-- Under conservation neither balance addition leaves the word range. The debit leaves the sum `wad`
below the supply, and no balance is above the sum. -/
theorem no_overflow (hi : Gap rfl rfl s 0) (hu : Adds (balances rfl) s src (-wad.val) u) :
    bal u dst + (wad.val - fee u) < Semantics.uintBound ∧
      ∀ w, Adds (balances rfl) u dst (wad.val - fee u) w → bal w zero + fee w < Semantics.uintBound := by
  have g := hu.gap hi
  have hb := bounds u (supply rfl); have hl := (balances rfl).le_sum u dst; have h0 := bounds u feeRef
  unfold Gap at g
  refine ⟨by arith, fun w hw => ?_⟩
  have g' := hw.gap g
  have hb := bounds w (supply rfl); have hl := (balances rfl).le_sum w zero
  rw [fee, hw.frame roots!]
  unfold Gap at g'; arith
/-- What a transfer needs, under conservation. -/
theorem paid_exists (hi : inv s) : Paid s caller src dst wad (fun _ => True) ↔
    wad.val ≤ bal s src ∧ fee s ≤ wad.val ∧
      (src = caller ∨ readWord s (allowRef src caller) = maxWord.val ∨ wad.val ≤ readWord s (allowRef src caller)) := by
  have fees {a u} (ha : Spent s src caller wad a) (hu : Adds (balances rfl) a src (-wad.val) u) : fee u = fee s :=
    (hu.frame roots!).trans (ha.frame roots!)
  constructor
  · rintro ⟨h, a, ha, u, hu, w, ⟨n, hn, _⟩, _⟩
    have := fees ha hu; have := (word_bounds n).1; exact ⟨h, by arith, spent_exists.1 ⟨a, ha⟩⟩
  · rintro ⟨h, hf, hs⟩
    obtain ⟨a, ha⟩ := spent_exists.2 hs
    have hab : bal a src = bal s src := ha.frame roots!
    have ga : Gap rfl rfl a 0 := by
      unfold Gap; rw [ha.frame roots!]
      exact (ha.sum.trans hi).trans (Int.add_zero _).symm
    have hw := word_bounds wad; have hb := bounds a ((balances rfl).cell src)
    obtain ⟨u, hu⟩ := (save_iff ((balances (C := Tok) rfl).total ..)).2 (show _ ∧ _ from ⟨by arith, by arith⟩ : 0 ≤ bal a src + -wad.val ∧ _)
    have hf : fee u ≤ wad.val := fees ha hu ▸ hf
    have hr : 0 ≤ wad.val - fee u ∧ wad.val - fee u < Semantics.uintBound := by have := bounds u feeRef; arith
    let net : Word := ⟨wad.val - fee u, decide_eq_true hr⟩
    have o := no_overflow (dst := dst) ga hu
    obtain ⟨w, hw⟩ := (save_iff ((balances (C := Tok) rfl).total ..)).2 ⟨by have := bounds u ((balances rfl).cell dst); arith, o.1⟩
    obtain ⟨t, ht⟩ := (save_iff ((balances (C := Tok) rfl).total ..)).2 ⟨by have := bounds w ((balances rfl).cell zero); have := bounds w feeRef; arith, o.2 w hw⟩
    exact ⟨h, a, ha, u, hu, w, ⟨net, rfl, hw⟩, t, ht, trivial⟩
/-- For distinct keys the three balances keep their sum: `Paid.gap` and `Paid.sup_eq` keep the sum of all
balances, `Paid.other` keeps the other entries. -/
theorem Paid.three (h : Paid s caller src dst wad (t = ·))
    (h1 : src ≠ dst) (h2 : src ≠ zero) (h3 : dst ≠ zero) :
    bal t src + bal t dst + bal t zero = bal s src + bal s dst + bal s zero := by
  have keep := h.gap (d := total s - sup s) (by unfold Gap; arith)
  have e : total t = total s + _ := sum_support (f := bal s) (g := bal t) (keys := [src, dst, zero]) (by simp [h1, h2, h3])
    fun j hj => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj; exact h.other hj.1 hj.2.1 hj.2.2
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e
  have := h.sup_eq; unfold Gap at keep; arith
end Effects

section Calls
variable {σ : FromState} {τ : SendState} {d : Int}
/-- A committed `transferFrom` is `Paid`. -/ theorem transferFrom_paid {o} (h : Prog.run σ sumCall[TransferFeeToken]{ transferFrom } = .ok o) :
    Paid σ.storage σ.tx.msgSender (Src σ) (Dst σ) (Wad σ) (o.st.storage = ·) :=
  (transferFrom_runs σ (o.st.storage = ·)).1 ⟨o, h, rfl⟩
/-- A committed `transfer` is `Paid` by its caller. -/ theorem transfer_paid {o} (h : Prog.run τ sumCall[TransferFeeToken]{ transfer } = .ok o) :
    Paid τ.storage τ.tx.msgSender τ.tx.msgSender (Dst τ) (Wad τ) (o.st.storage = ·) :=
  (transfer_runs τ (o.st.storage = ·)).1 ⟨o, h, rfl⟩
/-- `transferFrom` keeps the gap between sum and supply from every state, conserved or not. No premise
on `src`, `dst`, the caller or the allowance. -/
theorem transferFrom_gap : Keeps (gap d) sumCall[TransferFeeToken]{ transferFrom } :=
  fun _ _ hi h => (transferFrom_paid h).gap hi
/-- `transfer` keeps the gap between sum and supply. -/
theorem transfer_gap : Keeps (gap d) sumCall[TransferFeeToken]{ transfer } :=
  fun _ _ hi h => (transfer_paid h).gap hi
/-- Conservation is the gap zero. -/ theorem inv_iff {s : Store} : inv s ↔ gap 0 s := by
  unfold gap Gap; rw [Int.add_zero]; exact Iff.rfl
/-- **`transferFrom` keeps `sum(balanceOf) == totalSupply`.** -/
theorem transferFrom_keeps : Keeps inv sumCall[TransferFeeToken]{ transferFrom } :=
  fun σ o hi h => inv_iff.2 (transferFrom_gap σ o (inv_iff.1 hi) h)
/-- **`transfer` keeps `sum(balanceOf) == totalSupply`.** -/
theorem transfer_keeps : Keeps inv sumCall[TransferFeeToken]{ transfer } :=
  fun σ o hi h => inv_iff.2 (transfer_gap σ o (inv_iff.1 hi) h)
/-- **Deployment conserves**: from the initial storage every balance is zero, so the caller's is the sum. -/
theorem constructor_conserved (σ : State Tok [.val .uint, .val .uint]) (o)
    (h0 : σ.storage = Storage.init Tok)
    (h : Prog.run σ sumCall[TransferFeeToken]{ constructor } = .ok o) : inv o.st.storage := by
  obtain ⟨t, ⟨_, rfl, ht⟩, u, ⟨_, rfl, hu⟩, w, ⟨_, _, hw⟩, e⟩ :=
    (constructor_runs σ (o.st.storage = ·)).1 ⟨o, h, rfl⟩
  rw [e]
  have hs : total t = 0 := (MapSlot.frame _ roots! ht).trans (h0 ▸ MapSlot.initial _)
  have hz := (balances rfl).le_sum t σ.tx.msgSender
  have hb := bounds t ((balances rfl).cell σ.tx.msgSender)
  have hu' := MapSlot.sum_save (balances rfl) t u _ _ hu
  change total w = sup w
  rw [total, MapSlot.frame _ roots! hw, sup, read_root roots! hw, read_root roots! hu, read_save ht]
  unfold total at hs; arith
/-- **When `transferFrom` commits**, under conservation. The causes of failure that remain are a balance
below `wad`, a fee above `wad`, and a third party's finite allowance below `wad`. -/
theorem transferFrom_commits (hi : inv σ.storage) :
    (∃ o, Prog.run σ sumCall[TransferFeeToken]{ transferFrom } = .ok o) ↔
      (Wad σ).val ≤ bal σ.storage (Src σ) ∧ fee σ.storage ≤ (Wad σ).val ∧
      (Src σ = σ.tx.msgSender ∨ readWord σ.storage (allowRef (Src σ) σ.tx.msgSender) = maxWord.val ∨
        (Wad σ).val ≤ readWord σ.storage (allowRef (Src σ) σ.tx.msgSender)) := by
  rw [← paid_exists (dst := Dst σ) hi]
  simpa only [and_true] using transferFrom_runs σ fun _ => True
/-- **When `transfer` commits**, under conservation: only a balance below `wad` or a fee above `wad`
makes it fail. -/
theorem transfer_commits (hi : inv τ.storage) :
    (∃ o, Prog.run τ sumCall[TransferFeeToken]{ transfer } = .ok o) ↔
      (Wad τ).val ≤ bal τ.storage τ.tx.msgSender ∧ fee τ.storage ≤ (Wad τ).val := by
  have h := paid_exists (src := τ.tx.msgSender) (caller := τ.tx.msgSender) (dst := Dst τ) (wad := Wad τ) hi
  simp only [true_or, and_true] at h; rw [← h]
  simpa only [and_true] using transfer_runs τ fun _ => True
/-- **The port's three-balance clause**, on committed runs. It uses the three disequalities and no
conservation, since `transferFrom_gap` keeps the sum from every state (`Paid.three`). The clause's `\old` is the storage before the call. -/
theorem transferFrom_three {o} (h : Prog.run σ sumCall[TransferFeeToken]{ transferFrom } = .ok o)
    (h1 : Src σ ≠ Dst σ) (h2 : Src σ ≠ zero) (h3 : Dst σ ≠ zero) :
    bal o.st.storage (Src σ) + bal o.st.storage (Dst σ) + bal o.st.storage zero =
      bal σ.storage (Src σ) + bal σ.storage (Dst σ) + bal σ.storage zero := by
  exact (transferFrom_paid h).three h1 h2 h3
/-- The same clause of `transfer`. -/
theorem transfer_three {o} (h : Prog.run τ sumCall[TransferFeeToken]{ transfer } = .ok o)
    (h1 : τ.tx.msgSender ≠ Dst τ) (h2 : τ.tx.msgSender ≠ zero) (h3 : Dst τ ≠ zero) :
    bal o.st.storage τ.tx.msgSender + bal o.st.storage (Dst τ) + bal o.st.storage zero =
      bal τ.storage τ.tx.msgSender + bal τ.storage (Dst τ) + bal τ.storage zero := by
  exact (transfer_paid h).three h1 h2 h3
end Calls

section Concrete
attribute [local irreducible] bsum
/-- A word literal. -/ def lit (n : Int) (h : PrimTy.uint.inRange n = true := by decide) : Word := ⟨n, h⟩
/-- Address 7 deploys with a supply of 1000 and a fee of 3. -/
def deploy : State Tok [.val .uint, .val .uint] :=
  { State.init Tok with env := (lit 3, lit 1000, ()), tx := { msgSender := lit 7 } }
/-- The deployed storage. -/ def deployed : Store :=
  match Prog.run deploy sumCall[TransferFeeToken]{ constructor } with
  | .ok o => o.st.storage | .error _ => Storage.init _
/-- The deployment commits, so it conserves. -/
theorem deployed_inv : inv deployed := by
  have h : (Prog.run deploy sumCall[TransferFeeToken]{ constructor }).isOk = true := by decide +kernel
  unfold deployed; cases e : Prog.run deploy sumCall[TransferFeeToken]{ constructor } with
  | ok o => exact constructor_conserved deploy o rfl e
  | error => rw [e] at h; cases h
/-- Address 7 sends 100 of its own balance to `dst`. -/ def from7 (dst : Word) : FromState :=
  { State.init Tok with
    storage := deployed, env := (deployed, lit 100, dst, lit 7, ()), tx := { msgSender := lit 7 } }
/-- An evaluated run keeps the sum at 1000. -/ theorem from7_sum {dst : Word} {x : Int × Int}
    (h : (Prog.run (from7 dst) sumCall[TransferFeeToken]{ transferFrom }).toOption.map
      (fun o => (bal o.st.storage (lit 7), bal o.st.storage zero)) = some x) :
    ∃ o, Prog.run (from7 dst) sumCall[TransferFeeToken]{ transferFrom } = .ok o ∧
      (bal o.st.storage (lit 7), bal o.st.storage zero) = x ∧
      total deployed = 1000 ∧ total o.st.storage = 1000 := by
  have hs : sup deployed = 1000 := by decide +kernel
  cases e : Prog.run (from7 dst) sumCall[TransferFeeToken]{ transferFrom } with
  | error => rw [e] at h; cases h
  | ok o =>
    rw [e] at h
    exact ⟨o, rfl, Option.some.inj h, deployed_inv.trans hs, Eq.trans (transferFrom_keeps _ o deployed_inv e)
      ((transferFrom_paid e).sup_eq.trans hs)⟩
/-- `src == dst`: the sender ends with 1000 - 100 + 97, the sink with 3; the sum stays 1000. -/
theorem self_transfer : ∃ o, Prog.run (from7 (lit 7)) sumCall[TransferFeeToken]{ transferFrom } = .ok o ∧
    (bal o.st.storage (lit 7), bal o.st.storage zero) = (997, 3) ∧
    total deployed = 1000 ∧ total o.st.storage = 1000 := from7_sum (by decide +kernel)
/-- `dst == address(0)`: the sink gets both 97 and 3; the sum stays 1000. -/
theorem sink_transfer : ∃ o, Prog.run (from7 zero) sumCall[TransferFeeToken]{ transferFrom } = .ok o ∧
    (bal o.st.storage (lit 7), bal o.st.storage zero) = (900, 100) ∧
    total deployed = 1000 ∧ total o.st.storage = 1000 := from7_sum (by decide +kernel)
end Concrete
/-- The results, for one pin. -/
def results := And.intro @constructor_conserved <| And.intro @transferFrom_keeps <| And.intro @transfer_keeps <|
  And.intro @no_overflow <| And.intro @transferFrom_commits <| And.intro @transfer_commits <|
  And.intro @transferFrom_three <| And.intro @transfer_three <| And.intro self_transfer sink_transfer
/--
info: 'Solidity.Examples.SumInvariants.FeeOnTransfer.results' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms results
end Solidity.Examples.SumInvariants.FeeOnTransfer
