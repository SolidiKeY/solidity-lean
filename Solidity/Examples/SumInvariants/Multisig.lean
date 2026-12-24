import Solidity.Examples.SumInvariants.Burnable
import Solidity.Examples.Benchmark.Governance.Multisig

/-!
# Multisig: `confirmations[id]` is the number of owners that confirmed `id`

`count s id` is the bounded sum `MappingSum.bsum`, over all word keys `a`, of 1 where
`confirmed[id][a]` is true and 0 otherwise; `Inv` says that it is `confirmations[id]`, for every `id`.

**Which ids.** `Inv` covers ids at or above `transactionCount` too. `submit` resets
`confirmations[id]` at the new id but clears only the two owners' flags there: another key's flag
would stay and be counted. So `Inv` also has to say, of ids not yet used, that only owners have flags.

These theorems speak of successful runs from storage with `Inv`. They are not proofs of
`submit_obligation` or `confirm_obligation` of the benchmark, which stay unknown.
-/
namespace Solidity.Examples.SumInvariants.Multisig
open Operations MappingSum Solidity.Examples.Benchmark.Governance.Multisig
open Accounting (checked)
open Burnable (enter steps)
attribute [local irreducible] bsum
attribute [local semireducible] Path.append Path.index

section General
variable {C : Contract} {Γ : Ctx} {σ : State C Γ} {R : State C Γ → Prop} {q : PrimTy}
  {s t : Storage C}

/-- The primitive value at a reference, `false` or zero where the read fails. At a word it is
`readWord` (`value_word`); it is needed for the cells `confirmed[id][a]`, which are no words. -/
def value (s : Storage C) (p : SRef C (.prim q)) : q.Denote :=
  match s.find p with | some (.prim v) => v | none => PrimTy.dflt q

theorem value_word (s : Storage C) (p : SRef C (.prim .uint)) : (value s p).val = readWord s p := by
  unfold value readWord; cases s.find p with | none => rfl | some x => cases x; rfl

theorem value_save {p : SRef C (.prim q)} {v : q.Denote} (h : s.save p (.prim v) = some t) :
    value t p = v := by unfold value; rw [Storage.find_save_same h]

theorem value_frame {T : Ty} {r : SRef C T} {x : SVal T} {p : SRef C (.prim q)}
    (hd : Theory.diverges r.labels p.labels = true) (h : s.save r x = some t) :
    value t p = value s p := by unfold value; rw [Storage.find_save_frame hd h]

/-- A write at another state variable. -/
theorem value_off {T : Ty} {r : SRef C T} {x : SVal T} (h : s.save r x = some t)
    {p : SRef C (.prim q)} (ne : decide (r.root = p.root) = false := by rfl) :
    value t p = value s p := by
  apply value_frame _ h
  rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
  simp only [Semantics.Selector.root.injEq]; exact of_decide_eq_false ne

theorem value_init {p : SRef C (.prim q)} (total : p.path.total = true) :
    value (Storage.init C) p = PrimTy.dflt q := by
  unfold value; rw [Storage.find_init_total _ total]; rfl

/-- `require(c)` passes only where `c` holds. -/
theorem requireTrue {c : Val C Γ .bool} (h : c.evalT σ = .ok true → R σ) :
    After σ (TRun.require c) R := by
  intro o hr; obtain ⟨v, hv, hr⟩ := tbind_ok_inv hr
  cases v <;> cases hr; exact h hv

/-- An assignment to a primitive location whose reference and value are known. -/
theorem assign {l : Loc C Γ (.prim q)} {e : Val C Γ q} {p : SRef C (.prim q)} {v : q.Denote}
    (hl : l.resolveT σ = .ok p) (he : e.evalT σ = .ok v)
    (h : ∀ t, σ.storage.save p (.prim v) = some t → R (σ.withStorage t)) :
    After σ (TRun.assign l (.val e)) R := by
  intro o hr; obtain ⟨x, hx, hr⟩ := tbind_ok_inv hr
  obtain ⟨r, hr', hr⟩ := tbind_ok_inv hr; rw [hl] at hr'; cases hr'
  obtain ⟨t, ht, hc⟩ := tbind_ok_inv hr; cases hc
  obtain ⟨w, hw, hc⟩ := tbind_ok_inv hx; cases hc; rw [he] at hw; cases hw
  exact h t (TRes.ofOpt_ok ht)

/-- Reading a state variable. -/
theorem read_root {n : Name} {h : C.rootType n = some (.prim q)} :
    (Val.read (.root n h)).evalT σ = .ok (value σ.storage (.ofRoot n h)) := by
  change (do let v ← TRes.ofOpt (some (σ.storage.get h)); pure v.view) = _
  unfold value; rw [show σ.storage.find (.ofRoot n h) = some (σ.storage.get h) from rfl]
  cases σ.storage.get h; rfl

/-- Reading a resolved location. -/
theorem read_at {l : Loc C Γ (.prim q)} {p : SRef C (.prim q)} (hl : l.resolveT σ = .ok p)
    (hp : p.path.total = true := by rfl) : (Val.read l).evalT σ = .ok (value σ.storage p) := by
  have hs : (σ.storage.find p).isSome := by
    rw [Option.isSome_iff_ne_none, Storage.find, SVal.find_eq_findM]
    exact SVal.findM_total _ _ hp
  unfold value; simp only [Val.evalT, hl, ok_bind]
  cases h : σ.storage.find p with
  | none => rw [h] at hs; cases hs
  | some x => cases x; rfl

section Conditions
variable {x y : Word} {c d : PrimTy.bool.Denote} {e₁ e₂ : Val C Γ .uint} {b₁ b₂ : Val C Γ .bool}

/-- A comparison of two words, computed on their integers. -/
theorem eval_word {op : BinOp} {ha : op.accepts .uint = true} {hq : op.ret .uint = q}
    (hs : op.shortT x = none) (h₁ : e₁.evalT σ = .ok x) (h₂ : e₂.evalT σ = .ok y) :
    (Val.binop op ha hq e₁ e₂).evalT σ = hq ▸ TRes.ofOpt (op.evalT ha x y) := by
  subst hq; simp only [Val.evalT, h₁, h₂, ok_bind, hs]

theorem eval_or {ha} {hq : BinOp.or.ret .bool = .bool} (h₁ : b₁.evalT σ = .ok c) (h₂ : b₂.evalT σ = .ok d) :
    (Val.binop .or ha hq b₁ b₂).evalT σ = .ok (show Bool from boolT c || boolT d) := by
  simp only [Val.evalT, h₁, h₂, ok_bind]; cases c <;> rfl

theorem eval_and {ha} {hq : BinOp.and.ret .bool = .bool} (h₁ : b₁.evalT σ = .ok c) (h₂ : b₂.evalT σ = .ok d) :
    (Val.binop .and ha hq b₁ b₂).evalT σ = .ok (show Bool from boolT c && boolT d) := by
  simp only [Val.evalT, h₁, h₂, ok_bind]; cases c <;> rfl

theorem eval_not {ha} {hq : UnOp.not.ret .bool = .bool} (h₁ : b₁.evalT σ = .ok c) :
    (Val.unop .not ha hq b₁).evalT σ = .ok (show Bool from !boolT c) := by
  simp only [Val.evalT, h₁, ok_bind]; rfl
end Conditions

/-- Writing a word function at one key changes the bounded sum by the difference at that key. -/
theorem bsum_key {f g : Word → Int} {k : Word} (frame : ∀ j, j ≠ k → g j = f j) :
    bsum (extend g) (2^256) = bsum (extend f) (2^256) - f k + g k := by
  have hk := word_bounds k; unfold Semantics.uintBound at hk
  have e := bsum_replace (f := extend f) (g := extend g) (k := k.val.toNat) (fun i hi => by
    unfold extend; split
    · apply frame; intro e; apply hi; rw [← e]; exact (Int.toNat_natCast i).symm
    · rfl) (2^256)
  rwa [if_pos (by omega), extend_word, extend_word] at e

/-- `m[i]` for a mapping `m` that is a state variable. -/
theorem resolve_key {V : Ty} {n : Name} {h : C.rootType n = some (.ref (.mapping .uint V))}
    {i : Val C Γ .uint} {k : Word} (hi : i.evalT σ = .ok k) :
    (Loc.index .map (.loc (.root n h)) i).resolveT σ = .ok ⟨n, h, .key k .nil⟩ := by
  simp only [Loc.resolveT, SPath.resolveT, hi, ok_bind]; rfl

/-- `m[i][j]` for a mapping `m` that is a state variable. -/
theorem resolve_keys {V : Ty} {n : Name}
    {h : C.rootType n = some (.ref (.mapping .uint (.ref (.mapping .uint V))))}
    {i j : Val C Γ .uint} {k l : Word} (hi : i.evalT σ = .ok k) (hj : j.evalT σ = .ok l) :
    (Loc.index .map (.loc (.index .map (.loc (.root n h)) i)) j).resolveT σ =
      .ok ⟨n, h, .key k (.key l .nil)⟩ := by
  rw [Loc.resolveT, SPath.resolveT, resolve_key hi]; simp only [hj, ok_bind]
  change (do TRes.ofOpt (σ.storage.checkIndex ((SRef.ofRoot n h).append (.key k .nil)) .map l); pure _) = _
  rw [CloseS.checkIndex_map_total _ _ _ _ rfl]; rfl

/-- The bounded sum of a function that vanishes at every key. -/
theorem bsum_none {f : Word → Int} (off : ∀ j, f j = 0) : bsum (extend f) (2^256) = 0 := by
  rw [show extend f = fun _ => 0 by funext i; unfold extend; split <;> first | exact off _ | rfl]
  exact bsum_zero _

/-- The bounded sum of a function that vanishes outside two keys. -/
theorem bsum_pair {f : Word → Int} {a b : Word} (ne : a ≠ b)
    (off : ∀ j, j ≠ a → j ≠ b → f j = 0) : bsum (extend f) (2^256) = f a + f b := by
  have h₁ := bsum_key (f := fun _ => 0) (g := fun j => if j = a then f a else 0) (k := a)
    fun j hj => if_neg hj
  have h₂ := bsum_key (f := fun j => if j = a then f a else 0) (g := f) (k := b) fun j hj => by
    dsimp only; split
    · rename_i e; rw [e]
    · rename_i e; exact off j e hj
  rw [h₂, h₁, bsum_none fun _ => rfl]; dsimp only; rw [if_pos rfl, if_neg (Ne.symm ne)]; omega

end General

/-! ## The count and the invariant -/

/-- `firstOwner`. -/
abbrev first : SRef Multisig (.prim .uint) := .ofRoot "firstOwner" rfl
/-- `secondOwner`. -/
abbrev second : SRef Multisig (.prim .uint) := .ofRoot "secondOwner" rfl
/-- `threshold`. -/
abbrev needed : SRef Multisig (.prim .uint) := .ofRoot "threshold" rfl
/-- `transactionCount`. -/
abbrev next : SRef Multisig (.prim .uint) := .ofRoot "transactionCount" rfl
/-- `confirmations`. -/
abbrev confirmations : MapSlot Multisig := ⟨"confirmations", rfl⟩
/-- `confirmed[id][a]`. -/
def flag (id a : Word) : SRef Multisig (.prim .bool) := ⟨"confirmed", rfl, .key id (.key a .nil)⟩
/-- `1` for a confirmation, `0` otherwise. -/
def tally (b : PrimTy.bool.Denote) : Int := if boolT b then 1 else 0
/-- The number of word keys `a` with `confirmed[id][a]`. -/
def count (s : Storage Multisig) (id : Word) : Int :=
  bsum (extend fun a => tally (value s (flag id a))) (2^256)

variable {s t u : Storage Multisig} {id a k : Word} {b : PrimTy.bool.Denote}

/-- `a` is one of the two owners. -/
def Owner (s : Storage Multisig) (a : Word) : Prop := a = value s first ∨ a = value s second

/-- The invariant. `counted` and `owned` range over every id, used or not. -/
structure Inv (s : Storage Multisig) : Prop where
  distinct : value s first ≠ value s second
  firstNonzero : (value s first).val ≠ 0
  secondNonzero : (value s second).val ≠ 0
  threshold : readWord s needed = 1 ∨ readWord s needed = 2
  counted : ∀ id, readWord s (confirmations.cell id) = count s id
  owned : ∀ id a, value s (flag id a) = true → Owner s a

theorem flag_save (h : s.save (flag id a) (.prim b) = some t) (i j : Word) :
    value t (flag i j) = if i = id ∧ j = a then b else value s (flag i j) := by
  split
  · rename_i e; rw [e.1, e.2]; exact value_save h
  · rename_i e
    apply value_frame _ h; unfold SRef.labels
    change Theory.diverges [.root "confirmed", .key ⟨.uint, id⟩, .key ⟨.uint, a⟩]
      [.root "confirmed", .key ⟨.uint, i⟩, .key ⟨.uint, j⟩] = true
    by_cases h₁ : id = i
    · by_cases h₂ : a = j
      · exact (e ⟨h₁.symm, h₂.symm⟩).elim
      · simp [Theory.diverges, h₁, h₂]
    · simp [Theory.diverges, h₁]

theorem confirmations_save {v : Word} (h : s.save (confirmations.cell id) (.prim v) = some t)
    (i : Word) : readWord t (confirmations.cell i) =
      if i = id then v.val else readWord s (confirmations.cell i) := by
  split
  · rename_i e; rw [e]; exact read_save h
  · exact (Moved.entry (p := next) (d := v.val - readWord s (confirmations.cell id)) rfl
      (by decide) (by omega) h).others i ‹_›

/-- One write of a flag changes the count of its id by the difference, and no other count. -/
theorem count_save (h : s.save (flag id a) (.prim b) = some t) (i : Word) :
    count t i = if i = id then count s i - tally (value s (flag i a)) + tally b else count s i := by
  unfold count; split
  · rename_i e; subst e
    rw [bsum_key (f := fun a => tally (value s (flag i a))) (k := a) fun j hj => by
      rw [flag_save h, if_neg (fun e => hj e.2)], flag_save h, if_pos ⟨rfl, rfl⟩]
  · rename_i e; congr 2; funext j; rw [flag_save h, if_neg (fun h => e h.1)]

theorem count_off {T : Ty} {r : SRef Multisig T} {x : SVal T} (h : s.save r x = some t)
    (ne : decide (r.root = "confirmed") = false := by rfl) (i : Word) : count t i = count s i := by
  unfold count; congr 2; funext j; rw [value_off h (p := flag i j) ne]

/-- Two distinct owners and no other flags: the count is the sum of the owners' two flags. -/
theorem Inv.count_eq (h : Inv s) (id : Word) : count s id =
    tally (value s (flag id (value s first))) + tally (value s (flag id (value s second))) :=
  bsum_pair h.distinct fun j h₁ h₂ => by
    cases e : value s (flag id j)
    · rfl
    · rcases h.owned id j e with e | e <;> contradiction

/-- The invariant moves along writes that keep the owners and the threshold, give the counts of
the new storage, and set flags of owners only. -/
theorem Inv.move (h : Inv s) (e₁ : value t first = value s first)
    (e₂ : value t second = value s second) (e₃ : value t needed = value s needed)
    (counted : ∀ i, readWord t (confirmations.cell i) = count t i)
    (owned : ∀ i j, value t (flag i j) = true → Owner s j) : Inv t := by
  obtain ⟨h₁, h₂, h₃, h₄, -, -⟩ := h
  rw [← value_word, ← e₃, value_word] at h₄; rw [← e₁] at h₁ h₂; rw [← e₂] at h₁ h₃
  exact ⟨h₁, h₂, h₃, h₄, counted, fun i j hj => by unfold Owner; rw [e₁, e₂]; exact owned i j hj⟩

/-- A write at a state variable the invariant does not read. -/
theorem Inv.off {T : Ty} {r : SRef Multisig T} {x : SVal T} (h : Inv s) (hs : s.save r x = some t)
    (hr : decide (r.root ∈ ["firstOwner", "secondOwner", "threshold", "confirmations",
      "confirmed"]) = false := by rfl) : Inv t := by
  have hr := of_decide_eq_false hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hr
  have fr {q} {p : SRef Multisig (.prim q)} (ne : r.root ≠ p.root) := value_off hs (decide_eq_false ne)
  refine h.move (fr h₁) (fr h₂) (fr h₃) (fun i => ?_) fun i j hj =>
    h.owned i j (fr (p := flag i j) h₅ ▸ hj)
  rw [← value_word, fr h₄, value_word, count_off hs (decide_eq_false h₅)]; exact h.counted i

/-- The four writes of the constructor. -/
theorem Inv.deploy {t₁ t₂ t₃ t₄ : Storage Multisig} {x y z w : Word}
    (h₁ : (Storage.init Multisig).save first (.prim x) = some t₁)
    (h₂ : t₁.save second (.prim y) = some t₂) (h₃ : t₂.save needed (.prim z) = some t₃)
    (h₄ : t₃.save next (.prim w) = some t₄) (ne : ¬ x.val = y.val) (hx : ¬ x.val = 0)
    (hy : ¬ y.val = 0) (hz : 0 < z.val) (hz' : z.val ≤ 2) : Inv t₄ := by
  have e₁ : value t₄ first = x := by
    rw [value_off h₄, value_off h₃, value_off h₂, value_save h₁]
  have e₂ : value t₄ second = y := by rw [value_off h₄, value_off h₃, value_save h₂]
  have e₃ : value t₄ needed = z := by rw [value_off h₄, value_save h₃]
  have fl (i j) : value t₄ (flag i j) = false := by
    rw [value_off h₄, value_off h₃, value_off h₂, value_off h₁, value_init rfl]; rfl
  refine ⟨?_, by rw [e₁]; exact hx, by rw [e₂]; exact hy, ?_, fun i => ?_, fun i j hj => ?_⟩
  · rw [e₁, e₂]; exact fun e => ne (congrArg _ e)
  · rw [← value_word, e₃]; omega
  · rw [← value_word, value_off h₄, value_off h₃, value_off h₂, value_off h₁, value_init rfl]
    exact (bsum_none fun j => by rw [fl]; rfl).symm
  · rw [fl] at hj; cases hj

/-- An owner's flag is written, and `confirmations[id]` follows by the difference. -/
theorem Inv.vote {v : Word} {c : PrimTy.bool.Denote} {d : Int} (h : Inv s) (ha : Owner s a)
    (old : value s (flag id a) = c) (hs : s.save (flag id a) (.prim b) = some t)
    (hv : v.val = readWord t (confirmations.cell id) + d)
    (hu : t.save (confirmations.cell id) (.prim v) = some u) (hd : d = tally b - tally c := by rfl) :
    Inv u := by
  refine h.move ((value_off hu).trans (value_off hs)) ((value_off hu).trans (value_off hs))
    ((value_off hu).trans (value_off hs)) (fun i => ?_) fun i j hj => ?_
  · have he (i) : readWord t (confirmations.cell i) = readWord s (confirmations.cell i) := by
      rw [← value_word, value_off hs, value_word]
    rw [confirmations_save hu, count_off hu, count_save hs, hv, he, he, h.counted, h.counted]
    split
    · rename_i e; rw [e, old, hd]; omega
    · rfl
  · rw [value_off hu, flag_save hs] at hj
    split at hj
    · rename_i e; rw [e.2]; exact ha
    · exact h.owned i j hj

/-- The four middle writes of `submit`, at an id `id` for which nothing is assumed: the owners' flags
are the only ones that can be set, so no flag of `id` is left. -/
theorem Inv.fresh {t₁ t₂ t₃ t₄ : Storage Multisig} {v : Word} {x : SVal (.prim .bool)} (h : Inv s)
    (hv : v.val = 0) (h₁ : s.save (confirmations.cell id) (.prim v) = some t₁)
    (h₂ : t₁.save ⟨"executed", rfl, .key k .nil⟩ x = some t₂)
    (h₃ : t₂.save (flag id (value t₂ first)) (.prim false) = some t₃)
    (h₄ : t₃.save (flag id (value t₃ second)) (.prim false) = some t₄) : Inv t₄ := by
  rw [value_off h₂, value_off h₁] at h₃; rw [value_off h₃, value_off h₂, value_off h₁] at h₄
  have fl (i j) : value t₄ (flag i j) = true → i ≠ id ∧ value s (flag i j) = true := by
    rw [flag_save h₄, flag_save h₃, value_off h₂, value_off h₁]
    intro hj
    split at hj
    · cases hj
    split at hj
    · cases hj
    rename_i n₂ n₁
    exact ⟨fun e => (h.owned i j hj).elim (fun o => n₁ ⟨e, o⟩) fun o => n₂ ⟨e, o⟩, hj⟩
  refine h.move ?_ ?_ ?_ (fun i => ?_) fun i j hj => h.owned i j (fl i j hj).2
  iterate 3 rw [value_off h₄, value_off h₃, value_off h₂, value_off h₁]
  rw [← value_word, value_off h₄, value_off h₃, value_off h₂, value_word, confirmations_save h₁]
  split
  · rename_i e; rw [hv]; refine (bsum_none fun j => ?_).symm
    cases hj : value t₄ (flag i j)
    · rfl
    · exact ((fl i j hj).1 e).elim
  · rename_i e
    rw [count_save h₄, if_neg e, count_save h₃, if_neg e, count_off h₂, count_off h₁]
    exact h.counted i

/-- The caller check of the four functions. -/
theorem guard {Γ : Ctx} {σ : State Multisig Γ}
    (h : (Val.binop .or rfl rfl
      (.binop .eqB rfl rfl (.simple (.env .msgSender rfl)) (.read (.root "firstOwner" rfl)))
      (.binop .eqB rfl rfl (.simple (.env .msgSender rfl)) (.read (.root "secondOwner" rfl)))
      ).evalT σ = .ok true) : Owner σ.storage σ.tx.msgSender := by
  have e := (eval_or (eval_word rfl rfl read_root) (eval_word rfl rfl read_root)).symm.trans h
  have e : (decide (σ.tx.msgSender.val = (value σ.storage first).val) ||
    decide (σ.tx.msgSender.val = (value σ.storage second).val)) = true := Except.ok.inj e
  simp only [Bool.or_eq_true, decide_eq_true_eq] at e
  exact e.imp Subtype.ext Subtype.ext

/-! ## The constructor and the four functions -/

/-- `submit`. -/
theorem submit_keeps : Keeps Inv sumCall[Multisig]{ submit } := by
  intro σ o hi hr
  refine steps (Q := fun u => Inv u.storage) ?_ hr
  simp only [Prog.runC, Stmt.runC]
  apply seq; refine enter fun e he τ hτ => ?_; cases he
  replace hi : Inv τ.storage := hτ ▸ hi
  apply seq; refine requireTrue fun _ => ?_
  apply seq; refine assign (resolve_key read_root) rfl fun t₁ h₁ => ?_
  apply seq; refine assign (resolve_key read_root) rfl fun t₂ h₂ => ?_
  replace hi := (hi.off h₁).off h₂
  apply seq; refine assign (resolve_key read_root) rfl fun t₃ h₃ => ?_
  apply seq; refine assign (resolve_key read_root) rfl fun t₄ h₄ => ?_
  apply seq; refine assign (resolve_keys read_root read_root) rfl fun t₅ h₅ => ?_
  apply seq; refine assign (resolve_keys read_root read_root) rfl fun t₆ h₆ => ?_
  have n₄ : value t₄ next = value t₂ next := (value_off h₄).trans (value_off h₃)
  have n₅ : value t₅ next = value t₂ next := (value_off h₅).trans n₄
  replace hi := hi.fresh rfl h₃ h₄ (n₄ ▸ h₅) (n₅ ▸ h₆)
  apply seq; refine rootOp fun _ t₇ _ h₇ => ?_
  apply MappingSum.done; intro g; apply MappingSum.done
  exact hi.off h₇

/-- `confirm`. -/
theorem confirm_keeps : Keeps Inv sumCall[Multisig]{ confirm } := by
  intro σ o hi hr
  refine steps (Q := fun u => Inv u.storage) ?_ hr
  simp only [Prog.runC, Stmt.runC]
  apply seq; refine enter fun e he τ hτ => ?_; cases he
  replace hi : Inv τ.storage := hτ ▸ hi
  apply seq; refine requireTrue fun c => ?_
  have ha := guard c
  apply seq; apply MappingSum.require; apply seq; apply MappingSum.require
  apply seq; refine requireTrue fun c => ?_
  have c := Except.ok.inj ((eval_not (read_at (resolve_keys rfl rfl))).symm.trans c)
  apply seq; refine assign (resolve_keys rfl rfl) rfl fun t h => ?_
  apply seq; refine mapOp fun v u hv hu => ?_
  apply MappingSum.done; intro g; apply MappingSum.done
  exact hi.vote ha ((Bool.not_eq_true' _).mp c) h (checked (x := _ + 1) hv) hu

/-- `revoke`. -/
theorem revoke_keeps : Keeps Inv sumCall[Multisig]{ revoke } := by
  intro σ o hi hr
  refine steps (Q := fun u => Inv u.storage) ?_ hr
  simp only [Prog.runC, Stmt.runC]
  apply seq; refine enter fun e he τ hτ => ?_; cases he
  replace hi : Inv τ.storage := hτ ▸ hi
  apply seq; refine requireTrue fun c => ?_
  have ha := guard c
  apply seq; apply MappingSum.require; apply seq; apply MappingSum.require
  apply seq; refine requireTrue fun c => ?_
  have c := Except.ok.inj ((read_at (resolve_keys rfl rfl)).symm.trans c)
  apply seq; refine assign (resolve_keys rfl rfl) rfl fun t h => ?_
  apply seq; refine mapOp fun v u hv hu => ?_
  apply MappingSum.done; intro g; apply MappingSum.done
  exact hi.vote ha c h ((checked (x := _ - 1) hv).trans Int.sub_eq_add_neg) hu

/-- The constructor, from the initial storage. -/
theorem constructor_establishes {σ : State Multisig [.val .uint, .val .uint, .val .uint]} {o}
    (hs : σ.storage = Storage.init Multisig)
    (hr : Prog.run σ sumCall[Multisig]{ constructor } = .ok o) : Inv o.st.storage := by
  refine steps (Q := fun u => Inv u.storage) ?_ hr
  simp only [Prog.runC, Stmt.runC]
  apply seq; refine enter fun e he τ hτ => ?_; cases he
  replace hs : τ.storage = Storage.init Multisig := hτ ▸ hs
  apply seq; refine requireTrue fun c₁ => ?_
  apply seq; refine requireTrue fun c₂ => ?_
  have c₁ := Except.ok.inj ((eval_and (eval_word rfl rfl rfl)
    (eval_and (eval_word rfl rfl rfl) (eval_word rfl rfl rfl))).symm.trans c₁)
  have c₂ := Except.ok.inj ((eval_and (eval_word rfl rfl rfl) (eval_word rfl rfl rfl)).symm.trans c₂)
  obtain ⟨n₁, c₁⟩ := (Bool.and_eq_true _ _).mp c₁; obtain ⟨n₂, n₃⟩ := (Bool.and_eq_true _ _).mp c₁
  obtain ⟨p₁, p₂⟩ := (Bool.and_eq_true _ _).mp c₂
  have not {P : Prop} [Decidable P] (h : (!decide P) = true) : ¬ P :=
    of_decide_eq_false ((Bool.not_eq_true' _).mp h)
  apply seq; refine assign rfl rfl fun t₁ h₁ => ?_
  apply seq; refine assign rfl rfl fun t₂ h₂ => ?_
  apply seq; refine assign rfl rfl fun t₃ h₃ => ?_
  apply seq; refine assign rfl rfl fun t₄ h₄ => ?_
  apply MappingSum.done; intro g; apply MappingSum.done
  exact Inv.deploy (hs ▸ h₁) h₂ h₃ h₄ (not n₁) (not n₂) (not n₃)
    (of_decide_eq_true p₁) (of_decide_eq_true p₂)

/-- info: 'Solidity.Examples.SumInvariants.Multisig.constructor_establishes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms constructor_establishes
/-- info: 'Solidity.Examples.SumInvariants.Multisig.submit_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms submit_keeps
/-- info: 'Solidity.Examples.SumInvariants.Multisig.confirm_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms confirm_keeps
/-- info: 'Solidity.Examples.SumInvariants.Multisig.revoke_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms revoke_keeps
end Solidity.Examples.SumInvariants.Multisig
