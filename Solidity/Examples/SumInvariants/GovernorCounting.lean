import Solidity.Calculus.Sum.Syntax
import Solidity.Examples.Benchmark.Governance.GovernorCounting
import Solidity.Examples.SumInvariants.Burnable
import Solidity.Examples.SumInvariants.Vault

/-!
# GovernorCounting: the three tallies of a proposal sum to the voting power of its voters

About `Benchmark/Governance/GovernorCounting.lean`, unchanged.

* Cast power: `castPower s p` is `bsum` over all word keys `a` of `votingPower[a]` where `voted[p][a]`.
  `MapSlot` covers only word cells of a simple mapping, so `hasVoted` reads the one nested bool cell
  `ballot p a` directly; there is no general nested or bool slot, and no second bounded sum.
* Update laws: `castPower_vote`, `castPower_other`, `castPower_tally`.
* Invariant `Counted`: `initial` and `castVote_keeps`, for every vote type, on successful runs as in every
  `Keeps`. A vote type above 2 always reverts (`castVote_unsupported`).
* **The invariant depends on `votingPower` being fixed.** By inspection, no function of this port writes it. A write to the
  power of an account that has voted breaks the invariant (`power_write_breaks`).
* Consequences: `tally_le` and `no_votes`.
* Overflow, exactly and without the invariant: `quorumReached_reverts_iff`, and `castVote_overflow_iff` for a caller
  that has not voted and a vote type of at most 2 (`castVote_reverts_iff` covers all callers and types).
  `quorumReached_counted_iff` restates the second under the invariant. The invariant alone excludes neither
  overflow (`counted_overflow`); no claim is made that calls can reach those stores.
* Control: `uncounted_reverts`, a typed store without the invariant where `quorumReached` reverts at its addition.

`castVote_run` and `quorumReached_run` give the storage result of every run, failed ones included. In the model
`support` is any word: `uint8` parameters are not range-checked here, so the results cover more than the source.
-/
namespace Solidity.Examples.SumInvariants.GovernorCounting
open MappingSum Operations Accounting
open Semantics (uintBound)
open Solidity.Examples.Benchmark.Governance.GovernorCounting (GovernorCounting)
attribute [local irreducible] bsum
abbrev Store := Storage GovernorCounting
abbrev Slot := MapSlot GovernorCounting
/-- A state that calls `castVote(proposalId, support)`. -/
abbrev Voter := State GovernorCounting [.old, .val .uint, .val .uint]
/-- A state that calls `quorumReached(proposalId)`. -/
abbrev Asker := State GovernorCounting [.val .uint]
variable {s t u : Store} {p q a b v : Word}

/-- `votingPower`. -/
abbrev power : Slot := ⟨"votingPower", rfl⟩
/-- `againstVotes`. -/
abbrev against : Slot := ⟨"againstVotes", rfl⟩
/-- `forVotes`. -/
abbrev fors : Slot := ⟨"forVotes", rfl⟩
/-- `abstainVotes`. -/
abbrev abstain : Slot := ⟨"abstainVotes", rfl⟩
/-- The cell `voted[p][a]`. -/
def ballot (p a : Word) : SRef GovernorCounting (.prim .bool) := ⟨"voted", rfl, .key p (.key a .nil)⟩
/-- `voted[p][a]`. The bool counterpart of `readWord`, at this one nested cell. -/
def hasVoted (s : Store) (p a : Word) : Bool :=
  match s.find (ballot p a) with | some (.prim b) => boolT b | none => false
/-- `votingPower[a]` if `a` has voted on `p`, else 0. -/
def share (s : Store) (p a : Word) : Int := if hasVoted s p a then readWord s (power.cell a) else 0
/-- The cast power of `p`: the sum of the shares over all word keys. -/
def castPower (s : Store) (p : Word) : Int := bsum (extend (share s p)) (2^256)

theorem hasVoted_save {b : Bool} (hs : s.save (ballot p a) (.prim (p := .bool) b) = some t) :
    hasVoted t p a = b := by unfold hasVoted; rw [Storage.find_save_same hs]
theorem hasVoted_other {x : SVal (.prim .bool)} (hs : s.save (ballot p a) x = some t)
    (ne : ¬ (p = q ∧ a = b)) : hasVoted t q b = hasVoted s q b := by
  unfold hasVoted; rw [Storage.find_save_frame _ hs]; unfold SRef.labels
  change Theory.diverges [.root "voted", .key ⟨.uint, p⟩, .key ⟨.uint, a⟩]
    [.root "voted", .key ⟨.uint, q⟩, .key ⟨.uint, b⟩] = true
  by_cases e : p = q <;> simp_all [Theory.diverges]
theorem hasVoted_frame {T : Ty} {r : SRef GovernorCounting T} {x : SVal T} (ne : r.root ≠ "voted")
    (hs : s.save r x = some t) : hasVoted t p a = hasVoted s p a := by
  unfold hasVoted; rw [Storage.find_save_frame _ hs]; rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
  simp only [Semantics.Selector.root.injEq]; exact ne
/-- A write at another key of the same word mapping. -/
theorem cell_other {m : Slot} (ne : q ≠ p) (hs : s.save (m.cell p) (.prim v) = some t) :
    readWord t (m.cell q) = readWord s (m.cell q) :=
  read_frame (by
    unfold SRef.labels; change Theory.diverges [.root m.name, .key ⟨.uint, p⟩] [.root m.name, .key ⟨.uint, q⟩] = true
    simp [Theory.diverges, Ne.symm ne]) hs
theorem castPower_congr (hv : ∀ a, hasVoted t p a = hasVoted s p a)
    (hw : ∀ a, hasVoted s p a = true → readWord t (power.cell a) = readWord s (power.cell a)) :
    castPower t p = castPower s p := by
  unfold castPower; congr 2; funext a; unfold share; rw [hv]; split
  · exact hw a ‹_›
  · rfl
theorem castPower_frame {T : Ty} {r : SRef GovernorCounting T} {x : SVal T} (nv : r.root ≠ "voted")
    (nw : r.root ≠ "votingPower") (hs : s.save r x = some t) (p : Word) : castPower t p = castPower s p :=
  castPower_congr (fun _ => hasVoted_frame nv hs) fun _ _ => Burnable.root_frame nw hs
theorem power_ballot {x : SVal (.prim .bool)} (hs : s.save (ballot p a) x = some t) (b : Word) :
    readWord t (power.cell b) = readWord s (power.cell b) :=
  Burnable.root_frame (by exact (by decide : "voted" ≠ "votingPower")) hs
/-- A write to `voted[p][a]` leaves the cast power of every other proposal. -/
theorem castPower_other {x : SVal (.prim .bool)} (hs : s.save (ballot p a) x = some t) (ne : q ≠ p) :
    castPower t q = castPower s q :=
  castPower_congr (fun _ => hasVoted_other hs fun e => ne e.1.symm) fun b _ => power_ballot hs b
/-- If only the share of `a` changes, the cast power changes by the difference. -/
theorem castPower_replace (h : ∀ b, b ≠ a → share t p b = share s p b) :
    castPower t p = castPower s p - share s p a + share t p a := by
  have hk := word_bounds a; unfold uintBound at hk
  have e := bsum_replace (f := extend (share s p)) (g := extend (share t p)) (k := a.val.toNat) (fun i hi => by
    unfold extend; split
    · exact h _ fun e => hi (by rw [← e]; exact (Int.toNat_natCast i).symm)
    · rfl) (2^256)
  rw [if_pos (by omega), extend_word, extend_word] at e; exact e
/-- Setting `voted[p][a]` from false to true adds `votingPower[a]` to the cast power of `p`. -/
theorem castPower_vote (hn : hasVoted s p a = false) (hs : s.save (ballot p a) (.prim (p := .bool) true) = some t) :
    castPower t p = castPower s p + readWord s (power.cell a) := by
  rw [castPower_replace (s := s) (a := a) fun b hb => by
    unfold share; rw [hasVoted_other hs fun e => hb e.2.symm, power_ballot hs]]
  unfold share; rw [hn, hasVoted_save hs, power_ballot hs]; simp only [Bool.false_eq_true, ↓reduceIte, Int.sub_zero]
/-- Writing the voting power of an account that has voted on `p` changes the cast power of `p`. -/
theorem castPower_power (hv : hasVoted s p a = true) (hs : s.save (power.cell a) (.prim v) = some t) :
    castPower t p = castPower s p - readWord s (power.cell a) + v.val := by
  have hf (b) : hasVoted t p b = hasVoted s p b := hasVoted_frame (by exact (by decide : "votingPower" ≠ "voted")) hs
  rw [castPower_replace (s := s) (a := a) fun b hb => by unfold share; rw [hf, cell_other hb hs]]
  unfold share; rw [hf, hv, read_save hs]; rfl
/-- Without voters the cast power is zero. -/
theorem castPower_none (h : ∀ a, hasVoted s p a = false) : castPower s p = 0 := by
  refine Eq.trans (congrArg (fun f => bsum f (2^256)) (funext fun i => ?_)) (bsum_zero (2^256))
  unfold extend; split
  · unfold share; rw [h]; rfl
  · rfl
/-- For every proposal the three tallies, added as integers, are the cast power. -/
def Counted (s : Store) : Prop := ∀ p,
  readWord s (against.cell p) + readWord s (fors.cell p) + readWord s (abstain.cell p) = castPower s p
theorem hasVoted_init (p a : Word) : hasVoted (Storage.init _) p a = false := by
  unfold hasVoted ballot; rw [Storage.find_init_total _ rfl]; rfl
/-- The initial storage. -/
theorem initial : Counted (Storage.init _) := fun p => by
  rw [Vault.initial_read _ rfl, Vault.initial_read _ rfl, Vault.initial_read _ rfl, castPower_none (hasVoted_init p)]; rfl

/-- The invariant needs `votingPower` to stay fixed: changing the power of an account that has voted breaks it. -/
theorem power_write_breaks (hi : Counted s) (hv : hasVoted s p a = true) (ne : v.val ≠ readWord s (power.cell a))
    (hs : s.save (power.cell a) (.prim v) = some t) : ¬ Counted t := by
  intro ht; have h := ht p; have := hi p
  rw [castPower_power hv hs, Burnable.root_frame (by exact (by decide : "votingPower" ≠ "againstVotes")) hs,
    Burnable.root_frame (by exact (by decide : "votingPower" ≠ "forVotes")) hs,
    Burnable.root_frame (by exact (by decide : "votingPower" ≠ "abstainVotes")) hs] at h
  omega

section Run
attribute [local semireducible] Path.append Path.index
theorem find_cell (m : Slot) (s : Store) (p : Word) :
    ∃ v : Word, s.find (m.cell p) = some (.prim v) ∧ v.val = readWord s (m.cell p) := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (s.find_ne_none_total (m.cell p) rfl)
  cases x with | prim v => exact ⟨v, hx, by unfold readWord; rw [hx]⟩
theorem find_ballot (s : Store) (p a : Word) : s.find (ballot p a) = some (.prim (p := .bool) (hasVoted s p a)) := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (s.find_ne_none_total (ballot p a) rfl)
  cases x with | prim b => unfold hasVoted; rw [hx]
/-- The tally that a vote type selects. -/
def selected (x : Word) : Option Slot :=
  if x.val = 0 then some against else if x.val = 1 then some fors else if x.val = 2 then some abstain else none
abbrev tallies : List Slot := [against, fors, abstain]
theorem selected_mem {x : Word} {m : Slot} (h : selected x = some m) : m ∈ tallies := by
  unfold selected at h; split at h; (cases h; simp); split at h; (cases h; simp); split at h; (cases h; simp); cases h
/-- A vote for 0, 1 or 2 selects a tally, any other does not. -/
theorem selected_none {x : Word} : selected x = none ↔ 2 < x.val := by
  have := (word_bounds x).1; unfold selected; split; (simp; omega); split; (simp; omega); split <;> simp <;> omega
/-- The tallies are neither `voted` nor `votingPower`. -/
theorem tally_root {m : Slot} (h : m ∈ tallies) : m.name ≠ "voted" ∧ m.name ≠ "votingPower" := by
  simp at h; rcases h with rfl | rfl | rfl <;> decide
/-- The writes of a vote of `a` on `p` with vote type `x`: the ballot, then the checked addition to the tally. -/
def castStore (s : Store) (a p x : Word) : Option Store :=
  if hasVoted s p a then none else do
    let t ← s.save (ballot p a) (.prim (p := .bool) true)
    let m ← selected x
    let v ← compoundT .add .uint (readWord t (m.cell p)) (readWord s (power.cell a))
    t.save (m.cell p) (.prim v)
/-- The vote type, the last parameter. -/
abbrev support (σ : Voter) : Word := σ.env.2.1
/-- The proposal, the first parameter. -/
abbrev proposal (σ : Voter) : Word := σ.env.2.2.1
/-- A checked addition to `m[p]`, by its storage effect. -/
theorem add_cell {Γ : Ctx} {τ : State GovernorCounting Γ} (m : Slot) (w : Word) :
    (opStoreT τ .add (m.cell p) w).map (·.st.storage) = TRes.ofOpt (do
      let v ← compoundT .add .uint (readWord τ.storage (m.cell p)) w.val
      τ.storage.save (m.cell p) (.prim v)) := by
  obtain ⟨o, ho, he⟩ := find_cell m τ.storage p
  unfold opStoreT; rw [ho, ← he]
  change ((TRes.ofOpt (compoundT .add .uint o.val w.val) >>= _ : TRes _)).map _ = _
  cases compoundT .add .uint o.val w.val with
  | none => rfl
  | some v =>
    change ((TRes.ofOpt (τ.storage.save (m.cell p) (.prim v)) >>= _ : TRes _)).map _ =
      TRes.ofOpt (τ.storage.save (m.cell p) (.prim v))
    cases τ.storage.save (m.cell p) (.prim v) <;> rfl
section Steps
variable {C : Contract} {Γ Δ Ξ : Ctx} {σ : State C Γ}
/-- The storage that a run leaves. -/
def left {H : HTy} (r : TRes (Out C H Γ)) : TRes (Storage C) := r.map (·.st.storage)
theorem left_seq {P : TStep C Γ Δ} {Q : TStep C Δ Ξ} (τ : State C Δ) (h : ∃ e, P σ = .ok ⟨τ, e⟩) :
    left (TRun.seq P Q σ) = left (Q τ) := by
  obtain ⟨_, h⟩ := h; unfold TRun.seq left; rw [h]; dsimp only; cases Q τ <;> rfl
/-- What follows `P` only reads the storage. -/
theorem left_tail {P : TStep C Γ Δ} {Q : TStep C Δ Ξ} (h : ∀ τ : State C Δ, left (Q τ) = .ok τ.storage) :
    left (TRun.seq P Q σ) = left (P σ) := by
  unfold TRun.seq; cases P σ with
  | error e => rfl
  | ok o => refine Eq.trans ?_ (h o.st); unfold left; dsimp only; cases Q o.st <;> rfl
theorem left_last {P : TStep C Γ Δ} : left (TRun.seq P TRun.nil σ) = left (P σ) := left_tail fun _ => rfl
theorem left_ite {c : Val C Γ .bool} {a : Ext Γ Δ} {b : Ext Γ Ξ} {P : TStep C Γ Δ} {Q : TStep C Γ Ξ} {v : Bool}
    (h : c.evalT σ = .ok v) : left (TRun.ite c a P b Q σ) = if v then left (P σ) else left (Q σ) := by
  unfold TRun.ite left; rw [h, ok_bind]; cases v
  · change Except.map _ (Except.map _ (Q σ)) = Except.map _ (Q σ); cases Q σ <;> rfl
  · change Except.map _ (Except.map _ (P σ)) = Except.map _ (P σ); cases P σ <;> rfl
theorem left_call {ps rs Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Δ} {ext : Ext (rs ++ ps) Γf}
    {body : TStep C (rs ++ ps) Γf} {a : TEnv C σ.H ps} (ha : args.evalT σ = .ok a) :
    left (TRun.call args ret ext body σ) = left (body (ret.enterT (σ.withEnv a)).st) := by
  unfold TRun.call left; rw [ha, ok_bind]
  change Except.map _ ((body (ret.enterT (σ.withEnv a)).st) >>= _) = _
  cases body (ret.enterT (σ.withEnv a)).st <;> rfl
theorem read_ok {q : PrimTy} {l : Loc C Γ (.prim q)} {r : SRef C (.prim q)} {v : q.Denote} (hl : l.resolveT σ = .ok r)
    (hf : σ.storage.find r = some (.prim v)) : (Val.read l).evalT σ = .ok v := by
  rw [Val.evalT, hl, ok_bind, hf]; rfl
/-- `T x = l;`. -/
theorem read_decl {q : PrimTy} {l : Loc C Γ (.prim q)} {r : SRef C (.prim q)} {v : q.Denote}
    (hl : l.resolveT σ = .ok r) (hf : σ.storage.find r = some (.prim v)) :
    ∃ e, TRun.declLocal q (some (.read l)) σ = .ok ⟨σ.push (t := .val q) v, e⟩ := by
  refine ⟨List.prefix_refl _, ?_⟩; unfold TRun.declLocal; dsimp only; rw [read_ok hl hf]; rfl
/-- `require(!l);`. -/
theorem require_not {l : Loc C Γ (.prim .bool)} {r : SRef C (.prim .bool)} {b : Bool} {h h'} {Q : TStep C Γ Δ}
    (hl : l.resolveT σ = .ok r) (hf : σ.storage.find r = some (.prim (p := .bool) b)) :
    left (TRun.seq (TRun.require (.unop .not h h' (.read l))) Q σ) =
      if b then .error .revert else left (Q σ) := by
  have e : (Val.unop .not h h' (.read l)).evalT σ = .ok (show PrimTy.bool.Denote from !b) := by
    rw [Val.evalT, read_ok hl hf, ok_bind]; rfl
  cases b
  · refine left_seq σ ⟨List.prefix_refl _, ?_⟩; unfold TRun.require; rw [e]; rfl
  · unfold TRun.seq TRun.require; rw [e]; rfl
/-- `i = (l <= l₁ + l₂)` on word cells leaves the storage and fails exactly if the checked addition does. -/
theorem left_leSum {i : Idx Γ (.val .bool)} {l l₁ l₂ : Loc C Γ (.prim .uint)} {r r₁ r₂ : SRef C (.prim .uint)}
    {x x₁ x₂ : Word} {h h' g g'} (hl : l.resolveT σ = .ok r) (hf : σ.storage.find r = some (.prim x))
    (hl₁ : l₁.resolveT σ = .ok r₁) (hf₁ : σ.storage.find r₁ = some (.prim x₁))
    (hl₂ : l₂.resolveT σ = .ok r₂) (hf₂ : σ.storage.find r₂ = some (.prim x₂)) :
    left (TRun.assignLocal i (.binop .le h h' (.read l) (.binop .add g g' (.read l₁) (.read l₂))) σ) =
      (TRes.ofOpt (compoundT .add .uint x₁.val x₂.val)).map fun _ => σ.storage := by
  have e : (Val.binop .add g g' (.read l₁) (.read l₂)).evalT σ = TRes.ofOpt (compoundT .add .uint x₁.val x₂.val) := by
    rw [Val.evalT, read_ok hl₁ hf₁, ok_bind]; dsimp only [BinOp.shortT]; rw [read_ok hl₂ hf₂]; rfl
  unfold TRun.assignLocal; rw [Val.evalT, read_ok hl hf, ok_bind]; dsimp only [BinOp.shortT]; rw [e]
  cases compoundT .add .uint x₁.val x₂.val <;> rfl
end Steps
/-- The parameters as `castVote` receives them. -/
abbrev args (σ : Voter) :
    TEnv GovernorCounting σ.H [.val .uint, .val .uint] := (support σ, proposal σ, ())
/-- `voted[p][a]` resolves in every typed store: a missing row reads as the default. -/
theorem resolve_ballot {Γ : Ctx} {τ : State GovernorCounting Γ} {h} {i j : Simple GovernorCounting Γ .uint} :
    (Loc.index .map (.loc (.index .map (.loc (.root "voted" h)) (.simple i))) (.simple j)).resolveT τ =
      .ok (ballot (i.evalT τ) (j.evalT τ)) := by
  have e := CloseS.checkIndex_map_total τ.storage "voted" h (Path.index .map (i.evalT τ)) rfl (j.evalT τ)
  change (TRes.ofOpt (τ.storage.checkIndex ((SRef.ofRoot "voted" h).append _) .map (j.evalT τ)) >>= _) = _
  rw [e]; rfl
/-- Every run of `castVote`: it leaves `castStore`, and reverts where that is undefined. -/
theorem castVote_run (σ : Voter) : left (Prog.run σ sumCall[GovernorCounting]{ castVote }) =
      TRes.ofOpt (castStore σ.storage σ.tx.msgSender (proposal σ) (support σ)) := by
  obtain ⟨w, hw, he⟩ := find_cell power σ.storage σ.tx.msgSender
  have hb := find_ballot σ.storage (proposal σ) σ.tx.msgSender
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1
    (σ.storage.save_ne_none_total (ballot (proposal σ) σ.tx.msgSender) rfl (.prim (p := .bool) true))
  unfold Prog.run castStore; rw [Prog.runR_eq]; simp only [Prog.runC, Stmt.runC]
  refine Eq.trans (left_last.trans (left_call (a := args σ) rfl)) ?_
  let τ := (σ.withEnv (args σ)).push (t := .val .uint) w
  refine Eq.trans (left_seq τ (read_decl (r := power.cell σ.tx.msgSender) ?_ hw)) ?_
  · rfl
  refine Eq.trans (require_not (r := ballot (proposal σ) σ.tx.msgSender) resolve_ballot hb) ?_
  cases hv : hasVoted σ.storage (proposal σ) σ.tx.msgSender with
  | true => rfl
  | false =>
    rw [if_neg (by decide), if_neg (by decide), ht, Option.bind_eq_bind, Option.bind_some, ← he]
    refine Eq.trans (left_seq (τ.withStorage t) ⟨List.prefix_refl _, ?_⟩) ?_
    · unfold TRun.assign; rw [resolve_ballot]
      change (TRes.ofOpt (σ.storage.save (ballot (proposal σ) σ.tx.msgSender) (.prim (p := .bool) true)) >>= _) = _
      rw [ht]; rfl
    refine Eq.trans (left_last.trans (left_ite (v := decide ((support σ).val = 0)) ?_)) ?_
    · rfl
    rw [left_last, left_last, left_ite (v := decide ((support σ).val = 1)) rfl, left_last, left_last,
      left_ite (v := decide ((support σ).val = 2)) rfl, left_last]
    unfold selected; simp only [decide_eq_true_eq]
    split; · exact add_cell against w
    split; · exact add_cell fors w
    split; · exact add_cell abstain w
    rfl
/-- The checked addition of two cells succeeds exactly below the word bound. -/
theorem add_some {s t : Store} {a b : SRef GovernorCounting (.prim .uint)} :
    (∃ v, compoundT .add .uint (readWord s a) (readWord t b) = some v) ↔
      readWord s a + readWord t b < uintBound := by
  have ha := bounds s a; have hb := bounds t b; refine ⟨fun ⟨v, hv⟩ => ?_, fun h => ?_⟩
  · have := (word_bounds v).2; rwa [checked (x := _ + _) hv] at this
  · exact ⟨⟨_, decide_eq_true ⟨by omega, h⟩⟩, dif_pos (decide_eq_true ⟨by omega, h⟩)⟩
/-- The parameter of `quorumReached`. -/
abbrev queried (σ : Asker) : Word := σ.env.1
abbrev quorum : SRef GovernorCounting (.prim .uint) := .ofRoot "quorumVotes" rfl
/-- Every run of `quorumReached`: it leaves the storage, and reverts if its addition leaves the word range. -/
theorem quorumReached_run (σ : Asker) : left (Prog.run σ sumCall[GovernorCounting]{ quorumReached }) =
      if readWord σ.storage (fors.cell (queried σ)) + readWord σ.storage (abstain.cell (queried σ)) < uintBound
        then .ok σ.storage else .error .revert := by
  obtain ⟨f, hf, ef⟩ := find_cell fors σ.storage (queried σ)
  obtain ⟨g, hg, eg⟩ := find_cell abstain σ.storage (queried σ)
  obtain ⟨⟨x⟩, hx⟩ := Option.ne_none_iff_exists'.1 (σ.storage.find_ne_none_total quorum rfl)
  unfold Prog.run; rw [Prog.runR_eq]; simp only [Prog.runC, Stmt.runC]
  refine Eq.trans (left_seq (σ.push (t := .val .bool) false) ⟨List.prefix_refl _, ?_⟩) ?_
  · rfl
  refine Eq.trans (left_tail ?_) ?_; · exact fun _ => rfl
  let a : TEnv GovernorCounting σ.H [.val .uint] := (queried σ, ())
  refine Eq.trans (left_call (σ := σ.push (t := .val .bool) false) (a := a) ?_) (Eq.trans left_last (Eq.trans
    (left_leSum (x := x) (x₁ := f) (x₂ := g) (r := quorum) (r₁ := fors.cell (queried σ))
      (r₂ := abstain.cell (queried σ)) ?_ ?_ ?_ ?_ ?_ ?_) ?_))
  · rfl
  iterate 3 (· rfl); (· first | exact hx | exact hf | exact hg)
  rw [ef, eg]; split
  · obtain ⟨v, hv⟩ := (add_some (a := fors.cell (queried σ)) (b := abstain.cell (queried σ))).2 ‹_›; rw [hv]; rfl
  · rename_i hlt; rw [Option.eq_none_iff_forall_ne_some.2 fun v hv => hlt (add_some.1 ⟨v, hv⟩)]; rfl
end Run

/-- The effect of a vote of `a` on `p` counted in `m`, on every tally, cast power and ballot. -/
structure Cast (s t : Store) (m : Slot) (a p : Word) : Prop where
  fresh : hasVoted s p a = false
  tally : ∀ n ∈ tallies, ∀ q, readWord t (n.cell q) =
    readWord s (n.cell q) + if n.name = m.name ∧ q = p then readWord s (power.cell a) else 0
  cast : ∀ q, castPower t q = castPower s q + if q = p then readWord s (power.cell a) else 0
  power : ∀ b, readWord t (power.cell b) = readWord s (power.cell b)
  ballots : ∀ q b, ¬ (p = q ∧ a = b) → hasVoted t q b = hasVoted s q b
/-- `castStore` succeeds exactly if `a` has not voted on `p`, the vote type selects a tally, and that tally with the
voting power of `a` stays below the word bound. -/
theorem castStore_iff {x : Word} : (∃ t, castStore s a p x = some t) ↔ hasVoted s p a = false ∧
    ∃ m, selected x = some m ∧ readWord s (m.cell p) + readWord s (power.cell a) < uintBound := by
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 (s.save_ne_none_total (ballot p a) rfl (.prim (p := .bool) true))
  unfold castStore; cases hasVoted s p a with
  | true => simp
  | false =>
    cases hm : selected x with
    | none => simp [ht]
    | some m =>
      have hr : readWord t (m.cell p) = readWord s (m.cell p) :=
        Burnable.root_frame (r := ballot p a) (p := m.cell p) (Ne.symm (tally_root (selected_mem hm)).1) ht
      simp only [ht, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
        exists_eq_left', true_and, ← add_some, hr]
      constructor
      · rintro ⟨u, hu⟩; obtain ⟨v, hv, _⟩ := Option.bind_eq_some_iff.1 hu; exact ⟨v, hv⟩
      · rintro ⟨v, hv⟩; rw [hv]; exact Option.ne_none_iff_exists'.1 (t.save_ne_none_total (m.cell p) rfl _)
/-- A defined `castStore` has the effect `Cast` for the selected tally. -/
theorem castStore_cast {x : Word} (h : castStore s a p x = some u) : ∃ m, selected x = some m ∧ Cast s u m a p := by
  unfold castStore at h; split at h; · cases h
  rename_i hn; replace hn := Bool.eq_false_iff.2 hn
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨v, hv, hu⟩ := Option.bind_eq_some_iff.1 h; refine ⟨m, hm, ?_⟩
  have mem := selected_mem hm; have ne := tally_root mem
  have hb : ∀ n ∈ tallies, ∀ q, readWord t (n.cell q) = readWord s (n.cell q) := fun n hn q =>
    Burnable.root_frame (r := ballot p a) (p := n.cell q) (Ne.symm (tally_root hn).1) ht
  have hv := checked (x := readWord t (m.cell p) + readWord s (power.cell a)) hv
  rw [hb m mem] at hv
  refine ⟨hn, fun n hn q => ?_, fun q => ?_, fun b => ?_, fun q b h => ?_⟩
  · split
    · rename_i e; obtain ⟨e, rfl⟩ := e
      have e : n = m := by cases n; cases m; cases e; rfl
      subst e; rw [read_save hu, hv]
    · rename_i e; rw [Int.add_zero, ← hb n hn]
      by_cases en : n.name = m.name
      · have en' : n = m := by cases n; cases m; cases en; rfl
        subst en'; exact cell_other (fun h => e ⟨rfl, h⟩) hu
      · exact Burnable.root_frame (r := m.cell p) (p := n.cell q) (Ne.symm en) hu
  · rw [castPower_frame ne.1 ne.2 hu]; split
    · rename_i e; subst e; exact castPower_vote hn ht
    · rw [Int.add_zero]; exact castPower_other ht ‹_›
  · exact (Burnable.root_frame ne.2 hu).trans (power_ballot ht b)
  · exact (hasVoted_frame ne.1 hu).trans (hasVoted_other ht h)
/-- Writes to the three tallies leave the cast power of every proposal. -/
theorem castPower_tally {m : Slot} (hm : m ∈ tallies) (hs : s.save (m.cell a) (.prim v) = some t)
    (p : Word) : castPower t p = castPower s p :=
  castPower_frame (tally_root hm).1 (tally_root hm).2 hs p
/-- A vote keeps the invariant. -/
theorem Cast.keeps {m : Slot} (hm : m ∈ tallies) (h : Cast s t m a p) (hi : Counted s) : Counted t := by
  intro q; have hq := hi q
  rw [h.tally against (by simp), h.tally fors (by simp), h.tally abstain (by simp), h.cast]
  simp at hm; by_cases e : q = p <;> rcases hm with rfl | rfl | rfl <;> simp [e] at hq ⊢ <;> omega

theorem run_error {σ : State GovernorCounting Γ} {Δ : Ctx} {P : Prog GovernorCounting Γ Δ} :
    Prog.run σ P = .error .revert ↔ left (Prog.run σ P) = .error .revert := by
  unfold left; cases Prog.run σ P <;> simp [Except.map]
/-- `castVote` keeps the invariant, for all three vote types. -/
theorem castVote_keeps : Keeps Counted sumCall[GovernorCounting]{ castVote } := by
  intro σ o hi hr; have h := castVote_run σ; rw [hr] at h
  obtain ⟨m, hm, hc⟩ := castStore_cast (TRes.ofOpt_ok h.symm); exact hc.keeps (selected_mem hm) hi
/-- `castVote` reverts unless the caller has not voted, the vote type is 0, 1 or 2, and the addition fits. -/
theorem castVote_reverts_iff (σ : Voter) : Prog.run σ sumCall[GovernorCounting]{ castVote } = .error .revert ↔
      ¬ (hasVoted σ.storage (proposal σ) σ.tx.msgSender = false ∧ ∃ m, selected (support σ) = some m ∧
        readWord σ.storage (m.cell (proposal σ)) + readWord σ.storage (power.cell σ.tx.msgSender) < uintBound) := by
  rw [run_error, castVote_run, ← castStore_iff]
  cases castStore σ.storage σ.tx.msgSender (proposal σ) (support σ) <;> simp [TRes.ofOpt]
/-- A vote type above 2 has no successful run. -/
theorem castVote_unsupported (σ : Voter) (h : 2 < (support σ).val) :
    Prog.run σ sumCall[GovernorCounting]{ castVote } = .error .revert := by
  rw [castVote_reverts_iff, selected_none.2 h]; rintro ⟨_, _, h, _⟩; cases h
/-- The exact overflow condition of `quorumReached`, for every typed store. -/
theorem quorumReached_reverts_iff (σ : Asker) :
    Prog.run σ sumCall[GovernorCounting]{ quorumReached } = .error .revert ↔ uintBound ≤
      readWord σ.storage (fors.cell (queried σ)) + readWord σ.storage (abstain.cell (queried σ)) := by
  rw [run_error, quorumReached_run]; split <;> simp <;> omega
/-- Each tally is at most the cast power. -/
theorem tally_le (hi : Counted s) {m : Slot} (hm : m ∈ tallies) (p : Word) :
    readWord s (m.cell p) ≤ castPower s p := by
  have := hi p; have := (bounds s (against.cell p)).1; have := (bounds s (fors.cell p)).1
  have := (bounds s (abstain.cell p)).1; simp at hm; rcases hm with rfl | rfl | rfl <;> omega
/-- If nobody has voted on `p`, its three tallies are zero. -/
theorem no_votes (hi : Counted s) (h : ∀ a, hasVoted s p a = false) {m : Slot} (hm : m ∈ tallies) :
    readWord s (m.cell p) = 0 := Int.le_antisymm (castPower_none h ▸ tally_le hi hm p) (bounds _ _).1
/-- The exact overflow condition of `castVote`: once the caller may vote and the vote type selects the tally `m`,
only the checked addition can fail. -/
theorem castVote_overflow_iff (σ : Voter)
    (hn : hasVoted σ.storage (proposal σ) σ.tx.msgSender = false) {m} (hm : selected (support σ) = some m) :
    Prog.run σ sumCall[GovernorCounting]{ castVote } = .error .revert ↔ uintBound ≤
      readWord σ.storage (m.cell (proposal σ)) + readWord σ.storage (power.cell σ.tx.msgSender) := by
  rw [castVote_reverts_iff]; simp only [hn, hm, Option.some.injEq, exists_eq_left', true_and, Int.not_lt]
/-- Under the invariant the same condition reads: the cast power minus the votes against leaves the word range. -/
theorem quorumReached_counted_iff (σ : Asker) (hi : Counted σ.storage) :
    Prog.run σ sumCall[GovernorCounting]{ quorumReached } = .error .revert ↔ uintBound ≤
      castPower σ.storage (queried σ) - readWord σ.storage (against.cell (queried σ)) := by
  rw [quorumReached_reverts_iff, ← hi (queried σ)]; omega
abbrev zero : Word := PrimTy.dflt .uint
def one : Word := ⟨1, by decide⟩
/-- The largest word. -/
def top : Word := ⟨uintBound - 1, decide_eq_true (p := _ ∧ _ < uintBound) (by
  have := (word_bounds one).2; change 1 < _ at this; omega)⟩
theorem save_cell (m : Slot) (s : Store) (p v : Word) : ∃ t, s.save (m.cell p) (.prim v) = some t :=
  Option.ne_none_iff_exists'.1 (s.save_ne_none_total (m.cell p) rfl _)
/-- Control: proposal 0 has `forVotes` at the largest word and `abstainVotes` 1, and nobody has voted. The invariant
fails and `quorumReached` reverts at its checked addition. -/
theorem uncounted_reverts : ∃ σ : Asker, ¬ Counted σ.storage ∧
    compoundT .add .uint (readWord σ.storage (fors.cell (queried σ)))
      (readWord σ.storage (abstain.cell (queried σ))) = none ∧
    Prog.run σ sumCall[GovernorCounting]{ quorumReached } = .error .revert := by
  obtain ⟨s, hs⟩ := save_cell fors (Storage.init _) zero top
  obtain ⟨t, ht⟩ := save_cell abstain s zero one
  have hf : readWord t (fors.cell zero) = uintBound - 1 :=
    (Burnable.root_frame (by exact (by decide : "abstainVotes" ≠ "forVotes")) ht).trans (read_save hs)
  have ha : readWord t (abstain.cell zero) = 1 := read_save ht
  have hv (a) : hasVoted t zero a = false :=
    (hasVoted_frame (by exact (by decide : "abstainVotes" ≠ "voted")) ht).trans
      ((hasVoted_frame (by exact (by decide : "forVotes" ≠ "voted")) hs).trans (hasVoted_init ..))
  let σ : Asker := { State.init GovernorCounting with storage := t, env := (zero, ()) }
  have hr : Prog.run σ sumCall[GovernorCounting]{ quorumReached } = .error .revert :=
    (quorumReached_reverts_iff σ).2 (by change _ ≤ readWord t (fors.cell zero) + readWord t (abstain.cell zero); omega)
  refine ⟨σ, fun hi => ?_, ?_, hr⟩
  · have := no_votes hi hv (m := abstain) (by simp); change readWord t _ = 0 at this; omega
  · refine Option.eq_none_iff_forall_ne_some.2 fun v h => ?_
    have := add_some.1 ⟨v, h⟩; change readWord t (fors.cell zero) + readWord t (abstain.cell zero) < _ at this
    omega
/-- The invariant alone excludes neither overflow: one proposal and voting powers `2^256 - 1` and 1.
The second vote reverts if both are for; if the second abstains instead, `quorumReached` reverts. -/
theorem counted_overflow : (∃ σ : Voter, Counted σ.storage ∧
      hasVoted σ.storage (proposal σ) σ.tx.msgSender = false ∧ (support σ).val = 1 ∧
      Prog.run σ sumCall[GovernorCounting]{ castVote } = .error .revert) ∧ ∃ σ : Asker, Counted σ.storage ∧
      Prog.run σ sumCall[GovernorCounting]{ quorumReached } = .error .revert := by
  obtain ⟨a, ha⟩ := save_cell power (Storage.init _) zero top
  obtain ⟨b, hb⟩ := save_cell power a one one
  have ne : one ≠ zero := by decide
  have p0 : readWord b (power.cell zero) = uintBound - 1 := (cell_other (Ne.symm ne) hb).trans (read_save ha)
  have p1 : readWord b (power.cell one) = 1 := read_save hb
  have hv (p a') : hasVoted b p a' = false :=
    (hasVoted_frame (by exact (by decide : "votingPower" ≠ "voted")) hb).trans
      ((hasVoted_frame (by exact (by decide : "votingPower" ≠ "voted")) ha).trans (hasVoted_init ..))
  have h0 : ∀ m ∈ tallies, ∀ p, readWord b (m.cell p) = 0 := fun m hm p =>
    (Burnable.root_frame (Ne.symm (tally_root hm).2) hb).trans
      ((Burnable.root_frame (Ne.symm (tally_root hm).2) ha).trans (Vault.initial_read _ rfl))
  have hi : Counted b := fun p => by
    rw [h0 against (by simp), h0 fors (by simp), h0 abstain (by simp), castPower_none (hv p)]; rfl
  obtain ⟨c, hc⟩ := (castStore_iff (s := b) (a := zero) (p := zero) (x := one)).2
    ⟨hv .., fors, rfl, by rw [h0 fors (by simp), p0]; omega⟩
  obtain ⟨_, hm, hc⟩ := castStore_cast hc; cases hm
  have ic := hc.keeps (by simp) hi
  have c1 : readWord c (fors.cell zero) = uintBound - 1 := by rw [hc.tally fors (by simp), h0 fors (by simp), p0]; simp
  have c2 : readWord c (abstain.cell zero) = 0 := by rw [hc.tally abstain (by simp), h0 abstain (by simp)]; rfl
  have c3 : readWord c (power.cell one) = 1 := (hc.power one).trans p1
  have c4 : hasVoted c zero one = false := (hc.ballots _ _ fun e => ne e.2.symm).trans (hv ..)
  let two : Word := ⟨2, by decide⟩
  obtain ⟨d, hd⟩ := (castStore_iff (s := c) (a := one) (p := zero) (x := two)).2
    ⟨c4, abstain, rfl, by rw [c2, c3]; exact (word_bounds one).2⟩
  obtain ⟨_, hm, hd⟩ := castStore_cast hd; cases hm
  have d1 : readWord d (fors.cell zero) = uintBound - 1 := by rw [hd.tally fors (by simp), c1]; simp
  have d2 : readWord d (abstain.cell zero) = 1 := by rw [hd.tally abstain (by simp), c2, c3]; simp
  let σ : Voter := { State.init GovernorCounting with
      storage := c, tx := { (State.init GovernorCounting).tx with msgSender := one }, env := (c, one, zero, ()) }
  let ρ : Asker := { State.init GovernorCounting with storage := d, env := (zero, ()) }
  refine ⟨⟨σ, ic, c4, rfl, (castVote_overflow_iff σ c4 (m := fors) rfl).2 ?_⟩, ρ, hd.keeps (by simp) ic,
    (quorumReached_reverts_iff ρ).2 ?_⟩
  · change _ ≤ readWord c (fors.cell zero) + readWord c (power.cell one); omega
  · change _ ≤ readWord d (fors.cell zero) + readWord d (abstain.cell zero); omega

/-- The results named in the header, for one axiom check. -/
def results :=
  And.intro @castPower_vote <| And.intro @castPower_other <| And.intro @castPower_tally <| And.intro
  @power_write_breaks <| And.intro @initial <| And.intro @castVote_run <| And.intro @castVote_keeps <| And.intro
  @castVote_unsupported <| And.intro @tally_le <| And.intro @no_votes <| And.intro @castVote_overflow_iff <|
  And.intro @quorumReached_run <| And.intro @quorumReached_reverts_iff <| And.intro @quorumReached_counted_iff
  <| And.intro @uncounted_reverts <| @counted_overflow
/-- info: 'Solidity.Examples.SumInvariants.GovernorCounting.results' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms results
end Solidity.Examples.SumInvariants.GovernorCounting
