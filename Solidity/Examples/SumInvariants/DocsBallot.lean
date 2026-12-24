import Solidity.Examples.SumInvariants.Voting
import Solidity.Examples.SumInvariants.PaymentSplitter
import Solidity.Examples.SumInvariants.ERC721Ownership
import Solidity.Examples.Benchmark.SolkeyMisc.DocsBallot
import Solidity.Examples.SumInvariants.WrappedEther
import Solidity.Semantics.RunFuel

/-! # DocsBallot: the counts, the weights, and what delegation does to their sums
The full delegated Ballot of `Benchmark/SolkeyMisc/DocsBallot.lean`. Sum terms cover mappings only and `proposals` is an
array, so `total` is defined here: `bsum` of the counts up to `proposals.length`. Voters are all word keys.
* The equation one expects, `Tally`: the counts sum to the weights of those who have voted. The constructor establishes
  it, `giveRightToVote` and `vote` keep it (`give_keeps`, `vote_keeps`). It is false of `delegate`: `delegate_breaks`
  is a run. A `delegate` leaves it off by the caller's weight exactly if the final delegate has not voted
  (`delegate_tally`).
* `Inv` holds instead: the counts and the weights of those who have not voted sum to the number of voters with a weight,
  and the counts to at most the weights of those who have voted. `constructor_establishes`, `give_keeps`, `vote_keeps`,
  `delegate_keeps` and `views_keep` cover every function of the port. `Keeps` is about runs that return.
* `vote_exact`: a vote that returns raises one count, by the caller's weight, and marks the caller. `voted_blocks`: a
  marked caller's `vote` and `delegate` do not return; `voted_stays`: no function unmarks. `give_exact`: giving the
  right to vote changes no count.
* Overflow: `vote_overflow`: a vote whose sum is no word does not return. `room`: `Inv` and one key without a weight
  exclude that. The keys are all 2^256 words, so `Inv` alone is not claimed to.
* Control: `unmarked`, `vote` without `sender.voted = true`; two calls break both statements (`unmarked_breaks`).
The clauses `delegate_obligation`, `winningProposal_obligation` and `winnerName_obligation` stay unknown. -/
namespace Solidity.Examples.SumInvariants.DocsBallot
open MappingSum Operations
open Voting (readFlag bsum_word_replace bsum_word_zero bsum_word_le flag_save flag_frame find_word wordAt read_ok cmp_ok
  not_ok one)
open PaymentSplitter (guarded assignValue assignLocal called counted looped weaken)
open Solidity.Examples.Benchmark.SolkeyMisc.DocsBallot (DocsBallot)
attribute [local irreducible] bsum
attribute [local semireducible] Path.append Path.index

/-! ## The cells and the view of a store -/
abbrev VoterTy : RefTy := .struct "Voter{weight:uint;voted:bool;delegate:address;vote:uint}"
abbrev ProposalTy : RefTy := .struct "Proposal{name:uint;voteCount:uint}"
/-- `voters[a]`. -/ abbrev voter (a : Word) : SRef DocsBallot (.ref VoterTy) := ⟨"voters", rfl, .key a .nil⟩
abbrev member (a : Word) (f : Name) {q : PrimTy} (h : DocsBallot.fieldType "Voter{weight:uint;voted:bool;delegate:address;vote:uint}" f = some (.prim q)) :
    SRef DocsBallot (.prim q) := ⟨"voters", rfl, .key a (.field h .nil)⟩
/-- `voters[a].weight`. -/ abbrev weight (a : Word) := member (q := .uint) a "weight" rfl
/-- `voters[a].voted`. -/ abbrev voted (a : Word) := member (q := .bool) a "voted" rfl
/-- `voters[a].delegate`. -/ abbrev proxy (a : Word) := member (q := .uint) a "delegate" rfl
/-- `voters[a].vote`. -/ abbrev choice (a : Word) := member (q := .uint) a "vote" rfl
/-- `proposals`. -/ abbrev polls : SRef DocsBallot (.ref (.array (.ref ProposalTy))) := .ofRoot "proposals" rfl
/-- `proposals[i].voteCount`. -/ abbrev count (i : Word) : SRef DocsBallot (.prim .uint) :=
  ⟨"proposals", rfl, .at i (.field (f := "voteCount") rfl .nil)⟩
/-- `chairperson`. -/ abbrev chair : SRef DocsBallot (.prim .uint) := .ofRoot "chairperson" rfl
/-- What the invariants read of a store: the weights, the flags, the counts and `proposals.length`. -/
structure View where (W : Word → Int) (V : Word → Bool) (K : Word → Int) (n : Nat)
def view (s : Storage DocsBallot) : View := ⟨fun a => readWord s (weight a), fun a => readFlag s (voted a),
  fun i => readWord s (count i), match s.len polls with | some n => n.val.toNat | none => 0⟩
/-- `f` with the value `v` at `k`. -/
def upd {α : Type} (f : Word → α) (k : Word) (v : α) : Word → α := fun a => if a = k then v else f a
/-- The labels of two cells diverge. -/
local macro "apart" : tactic => `(tactic| (unfold SRef.labels; simp [SRef.segments, SRef.ofRoot, Path.segments,
  RefSegments.labels, Semantics.Segs.labels, Semantics.Segs.labelsM, Semantics.Seg.label, Theory.diverges, Theory.lengthSeg, *]))
section Views
variable {α : Type} {f g : Word → α} {v : α} {s t : Storage DocsBallot} {a k p : Word}
theorem upd_same : upd f k v k = v := if_pos rfl
theorem upd_ne (h : a ≠ k) : upd f k v a = f a := if_neg h
theorem upd_eq (h : g k = v) (h' : ∀ a, a ≠ k → g a = f a) : g = upd f k v := by
  funext a; by_cases e : a = k; exact e ▸ h.trans upd_same.symm; exact (h' a e).trans (upd_ne e).symm
/-- A part of a view that the write `h` leaves. -/
local macro "same " h:term : tactic => `(tactic| first
  | (rw [Storage.len_save_frame ?_ $h]; apart)
  | (funext a; first | refine read_frame ?_ $h | refine flag_frame ?_ $h
     apart))
theorem view_voted {b : PrimTy.bool.Denote} (h : s.save (voted k) (.prim b) = some t) :
    view t = { view s with V := upd (view s).V k (boolT b) } := by
  unfold view; congr 1; · same h
  · exact upd_eq (flag_save h) fun a e => flag_frame (by have := Ne.symm e; apart) h
  all_goals same h
theorem view_weight {v : Word} (h : s.save (weight k) (.prim v) = some t) :
    view t = { view s with W := upd (view s).W k v.val } := by
  unfold view; congr 1; · exact upd_eq (read_save h) fun a e => read_frame (by have := Ne.symm e; apart) h
  all_goals same h
theorem view_count {v : Word} (h : s.save (count k) (.prim v) = some t) :
    view t = { view s with K := upd (view s).K k v.val } := by
  unfold view; congr 1; · same h
  · same h
  · exact upd_eq (read_save h) fun a e => read_frame (by have := Ne.symm e; apart) h
  · same h
/-- Writes to `voters[k].delegate` and `voters[k].vote`. -/
theorem view_member {f : Name} {T : Ty} {hf : DocsBallot.fieldType _ f = some T} {x : SVal T} (h1 : f ≠ "weight")
    (h2 : f ≠ "voted") (h : s.save (⟨"voters", rfl, .key k (.field hf .nil)⟩ : SRef DocsBallot T) x = some t) :
    view t = view s := by unfold view; congr 1 <;> same h
theorem view_name {x : SVal (.prim .uint)}
    (h : s.save ⟨"proposals", rfl, .at k (.field (f := "name") rfl .nil)⟩ x = some t) : view t = view s := by
  unfold view; congr 1 <;> same h
theorem view_chair {x : SVal (.prim .uint)} (h : s.save chair x = some t) : view t = view s := by
  unfold view; congr 1 <;> same h
theorem polls_found (s : Storage DocsBallot) : ∃ (n : Nat) (e : SVec _ n) (sh : _) (hn : _),
    s.find polls = some (.array e sh hn) := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (s.find_ne_none_total polls rfl)
  cases x with | array e sh hn => exact ⟨_, e, sh, hn, hx⟩
/-- A checked index is below the length. -/
theorem in_range (h : s.checkIndex polls (.arr .dyn) p = some ()) : p.val.toNat < (view s).n := by
  obtain ⟨n, e, sh, hn, hx⟩ := polls_found s
  unfold Storage.checkIndex at h; rw [hx] at h; unfold view Storage.len; rw [hx]
  change (if p.val.toNat < n then some () else none) = _ at h; split at h; assumption; cases h
/-- The count of a slot of the stored array, 0 past its end. -/
def slot (x : Option (SVal (.ref ProposalTy))) : Int :=
  match x.bind fun x => x.find (.field (f := "voteCount") rfl .nil) with | some (.prim v) => v.val | none => 0
theorem count_read {n : Nat} {e : SVec _ n} {sh : SList _} {hn : n < 2^256} (hx : s.find polls = some (.array e sh hn))
    (i : Word) : (view s).K i = slot (e.toList ++ sh.toList)[i.val.toNat]? := by
  change readWord s (count i) = _; unfold readWord slot
  rw [show count i = polls.append (.at i (.field (f := "voteCount") rfl .nil)) from rfl, Storage.find_append, hx,
    Option.bind_some, SVal.find_at]; cases (e.toList ++ sh.toList)[i.val.toNat]? <;> rfl
/-- `proposals.push()` changes the length alone: the new slot reads as it did before. -/
theorem view_push (h : s.push polls some = some t) : ∃ n, view t = { view s with n := n } := by
  obtain ⟨n, e, sh, hn, hx⟩ := polls_found s; have hc := count_read hx; unfold Storage.push at h
  simp only [hx, Option.bind_eq_bind, Option.bind_some, SVal.view_array] at h; split at h; case isFalse => cases h
  refine ⟨(view t).n, ?_⟩; have hc' := count_read (Storage.find_save_same h)
  unfold view; congr 1; · same h
  · same h
  funext i; refine (hc' i).trans (Eq.trans ?_ (hc i).symm); rw [SVec.toList_ofList]
  cases sh.toList with
  | cons a l => simp [pushSlot, Ty.isPrimitive]
  | nil =>
    simp only [pushSlot, SList.toList_ofList, List.append_nil]; by_cases h1 : i.val.toNat < e.toList.length
    · rw [List.getElem?_append_left h1]
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt h1), List.getElem?_append_right (Nat.le_of_not_lt h1)]
      cases i.val.toNat - e.toList.length <;> rfl
end Views

/-! ## The sums, on views -/
section Sums
variable {x y : View} {k c d p v a : Word} {φ : Bool → Int → Int}
/-- The total of the counts of the live proposals. `MapSlot.sum` covers mappings only, so this is `bsum` up to the
array's length: the slots past it, which the model still stores, are not summed. -/
def total (x : View) : Int := bsum (extend x.K) x.n
/-- The sum over all word keys `a` of `φ voters[a].voted voters[a].weight`. -/
def over (φ : Bool → Int → Int) (x : View) : Int := bsum (extend fun a => φ (x.V a) (x.W a)) (2^256)
/-- The weights of the voters who have voted. -/ def cast (x : View) : Int := over (fun v w => if v then w else 0) x
/-- The weights of the voters who have not. -/ def pending (x : View) : Int := over (fun v w => if v then 0 else w) x
/-- The number of voters with a nonzero weight. -/ def holders (x : View) : Int := over (fun _ w => if w = 0 then 0 else 1) x
/-- A change at one voter changes the sum by its difference. -/
theorem over_step (hW : ∀ a, a ≠ k → y.W a = x.W a) (hV : ∀ a, a ≠ k → y.V a = x.V a) :
    over φ y = over φ x - φ (x.V k) (x.W k) + φ (y.V k) (y.W k) :=
  bsum_word_replace (f := fun a => φ (x.V a) (x.W a)) fun a ha => by rw [hW a ha, hV a ha]
theorem over_voted {b : Bool} : over φ { x with V := upd x.V k b } = over φ x - φ (x.V k) (x.W k) + φ b (x.W k) :=
  (over_step (x := x) (y := { x with V := upd x.V k b }) (fun _ _ => rfl) fun a ha => upd_ne ha).trans
    (by dsimp only; rw [upd_same])
theorem over_weight {w : Int} : over φ { x with W := upd x.W k w } = over φ x - φ (x.V k) (x.W k) + φ (x.V k) w :=
  (over_step (x := x) (y := { x with W := upd x.W k w }) (fun a ha => upd_ne ha) fun _ _ => rfl).trans
    (by dsimp only; rw [upd_same])
theorem total_count {w : Int} (h : k.val.toNat < x.n) : total { x with K := upd x.K k w } = total x - x.K k + w := by
  have e := bsum_replace (f := extend x.K) (g := extend (upd x.K k w)) (k := k.val.toNat) (fun i hi => by
    unfold extend; split
    · apply upd_ne; intro e; apply hi; rw [← e]; exact (Int.toNat_natCast i).symm
    · rfl) x.n
  rwa [if_pos h, extend_word, extend_word, upd_same] at e
/-- The equation one expects: the counts sum to the weights of the voters who have voted. `delegate` breaks it. -/
def Tally (x : View) : Prop := total x = cast x
/-- The invariant every function keeps: the counts and the weights of those who have not voted sum to the number of
voters with a weight, and the counts to at most the weights of those who have voted. -/
def Inv (x : View) : Prop := total x + pending x = holders x ∧ total x ≤ cast x
theorem Inv.step (h : Inv x) {w u : Int} (h1 : total y = total x + w) (h2 : cast y = cast x + u) (hw : w ≤ u)
    (h3 : w + pending y = pending x + (holders y - holders x)) : Inv y := by obtain ⟨a, b⟩ := h; constructor <;> omega
/-- The voter `c` is marked and the count `p` grows by the weight of `c`. -/
def View.votes (x : View) (c p : Word) : View := { x with V := upd x.V c true, K := upd x.K p (x.K p + x.W c) }
/-- The voter `c` is marked and the weight of `d` grows by the weight of `c`. -/
def View.hands (x : View) (c d : Word) : View := { x with V := upd x.V c true, W := upd x.W d (x.W d + x.W c) }
/-- `v` gets the weight 1. -/ def View.gives (x : View) (v : Word) : View := { x with W := upd x.W v 1 }
theorem votes_sums (hc : x.V c = false) (hp : p.val.toNat < x.n) : total (x.votes c p) = total x + x.W c ∧
    cast (x.votes c p) = cast x + x.W c ∧ (Inv x → Inv (x.votes c p)) := by
  have ho {φ : Bool → Int → Int} : over φ (x.votes c p) = over φ x - φ (x.V c) (x.W c) + φ true (x.W c) := over_voted
  have h1 : total (x.votes c p) = total x + x.W c := by
    have := total_count (x := x) (w := x.K p + x.W c) hp; unfold View.votes total at *; dsimp only at *; omega
  have h2 : cast (x.votes c p) = cast x + x.W c := by unfold cast; rw [ho]; simp [hc]
  refine ⟨h1, h2, fun h => h.step h1 h2 (Int.le_refl _) ?_⟩; simp only [pending, holders]; rw [ho, ho]; simp [hc]; omega
theorem hands_sums (hc : x.V c = false) (hd : x.V d = false) (ne : d ≠ c) (h1 : 1 ≤ x.W d) (h0 : 0 ≤ x.W c) :
    cast (x.hands c d) = cast x + x.W c ∧ (Inv x → Inv (x.hands c d)) := by
  have ho {φ : Bool → Int → Int} : over φ (x.hands c d) =
      over φ x - φ false (x.W c) + φ true (x.W c) - φ false (x.W d) + φ false (x.W d + x.W c) := by
    have h2 := over_weight (φ := φ) (x := { x with V := upd x.V c true }) (k := d) (w := x.W d + x.W c)
    dsimp only at h2; rw [over_voted, upd_ne ne, hc, hd] at h2; exact h2
  have h2 : cast (x.hands c d) = cast x + x.W c := by unfold cast; rw [ho]; simp
  refine ⟨h2, fun h => h.step (Int.add_zero _).symm h2 h0 ?_⟩
  simp only [pending, holders]; rw [ho, ho]; simp; split <;> split <;> omega
theorem gives_sums (hv : x.V v = false) (h0 : x.W v = 0) :
    (Tally x → Tally (x.gives v)) ∧ (Inv x → Inv (x.gives v)) := by
  have ho {φ : Bool → Int → Int} : over φ (x.gives v) = over φ x - φ (x.V v) (x.W v) + φ (x.V v) 1 := over_weight
  have h2 : cast (x.gives v) = cast x := by unfold cast; rw [ho]; simp [hv]
  refine ⟨fun h => h.trans h2.symm, fun h => h.step (Int.add_zero _).symm (h2.trans (Int.add_zero _).symm) (by decide) ?_⟩
  simp only [pending, holders]; rw [ho, ho]; simp [hv, h0]; omega
/-- No count, no weight, no marked voter, `n` proposals. -/
def View.zero (n : Nat) : View := ⟨fun _ => 0, fun _ => false, fun _ => 0, n⟩
theorem zero_sums (n : Nat) : total (.zero n) = 0 ∧ Tally (.zero n) ∧ Inv (.zero n) := by
  have z {φ : Bool → Int → Int} (e : φ false 0 = 0) : over φ (.zero n) = 0 := bsum_word_zero fun _ => e
  have h : total (.zero n) = 0 := by
    unfold total; rw [show extend (View.zero n).K = fun _ => 0 by funext i; unfold extend View.zero; simp]; exact bsum_zero _
  unfold Tally Inv cast pending holders; rw [h, z rfl, z rfl, z rfl]; decide
theorem le_bsum {f : Word → Int} (h : ∀ a, 0 ≤ f a) (n : Nat) :
    0 ≤ bsum (extend f) n ∧ ∀ a : Word, a.val.toNat < n → f a ≤ bsum (extend f) n := by
  have h (i : Nat) : 0 ≤ extend f i := by unfold extend; split; exact h _; omega
  suffices k : 0 ≤ bsum (extend f) n ∧ ∀ i, i < n → extend f i ≤ bsum (extend f) n from
    ⟨k.1, fun a ha => extend_word f a ▸ k.2 _ ha⟩
  induction n with
  | zero => exact ⟨by rw [bsum_empty]; decide, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih => rw [bsum_step]; have := h n; grind
/-- With the invariant and one word key without a weight, every live count stays below the word bound. -/
theorem Inv.small (hi : Inv x) (hW : ∀ a, 0 ≤ x.W a) (hK : ∀ i, 0 ≤ x.K i) (h0 : x.W a = 0)
    (hp : p.val.toNat < x.n) : x.K p < Semantics.uintBound := by
  have h1 := (le_bsum hK x.n).2 p hp
  have h2 : 0 ≤ pending x := (le_bsum (fun a => by dsimp only; split; omega; exact hW a) _).1
  have b := bsum_word_le (f := fun a => if x.W a = 0 then 0 else 1) fun a => by dsimp only; split <;> omega
  have hh : holders x < Semantics.uintBound := Int.lt_iff_le_and_ne.2 ⟨b.1, fun e => by simpa [h0] using b.2.1 e a⟩
  have h3 := hi.1; unfold total at h3; omega
end Sums

/-! ## Rules -/
section Rules
variable {C : Contract} {Γ Δ Ξ : Ctx} {σ : State C Γ}
/-- A guard that passed, with its value. -/
theorem passed {c : Val C Γ .bool} {b : Bool} {R : State C Γ → Prop} (hc : c.evalT σ = .ok b) (h : b = true → R σ) :
    After σ (TRun.require c) R := guarded fun e => h (Except.ok.inj (hc.symm.trans e))
/-- A storage alias bound to a resolved path. -/
theorem aliased {R : RefTy} {p : SPath C Γ (.ref R)} {r : SRef C (.ref R)} {Q : State C (.alias R :: Γ) → Prop}
    (hp : p.resolveT σ = .ok r) (h : Q (σ.push (t := .alias R) (some r))) :
    After σ (TRun.declStorage R (some (.path p))) Q := by
  intro o hr; unfold TRun.declStorage at hr; simp only [ARhs.evalT, hp, ok_bind] at hr; cases hr; exact h
/-- A loop invariant on states. The condition is false at the end. -/
theorem iterated {c : Val C Γ .bool} {ext : Ext Γ Ξ} {body : TStep C Γ Ξ} {I : State C Γ → Prop} (hi : I σ)
    (h : ∀ t, I t → After t body fun u => I (u.drop ext)) :
    After σ (TRun.loop c ext body) fun u => I u ∧ c.evalT u = .ok false := by
  intro o hr; unfold TRun.loop at hr
  refine TLoop.run_induct (P := fun o : Out C σ.H Γ => I o.st)
    (Q := fun r => ∀ o, r = .ok o → I o.st ∧ c.evalT o.st = .ok false) hi (fun τ ht => ?_) (fun _ h => nomatch h) o hr
  cases hc : c.evalT τ.st with | error => simp only [TLoop.step, hc]; exact fun _ h => nomatch h | ok b => cases b with
    | false => simp only [TLoop.step, hc]; intro _ h; cases h; exact ⟨ht, hc⟩
    | true => cases hb : body τ.st with | error => simp only [TLoop.step, hc, hb]; exact fun _ h => nomatch h | ok u =>
      simp only [TLoop.step, hc, hb]; exact h _ ht u hb
/-- A local bound to an evaluated value. -/
theorem declared {p : PrimTy} {e : Val C Γ p} {v : p.Denote} {Q : State C (.val p :: Γ) → Prop} (he : e.evalT σ = .ok v)
    (h : Q (σ.push (t := .val p) v)) : After σ (TRun.declLocal p (some e)) Q := by
  intro o hr; obtain ⟨x, hx, hr⟩ := tbind_ok_inv hr; rw [he] at hx; cases hx; cases hr; exact h
/-- Split a test and keep its value. -/
theorem branched {c : Val C Γ .bool} {b : Bool} {e₁ : Ext Γ Δ} {e₂ : Ext Γ Ξ} {P : TStep C Γ Δ} {P' : TStep C Γ Ξ}
    {R : State C Γ → Prop} (hc : c.evalT σ = .ok b) (yes : b = true → After σ P fun t => R (t.drop e₁))
    (no : b = false → After σ P' fun t => R (t.drop e₂)) : After σ (TRun.ite c e₁ P e₂ P') R := by
  intro o hr; obtain ⟨v, hv, hr⟩ := tbind_ok_inv hr; rw [hc] at hv; cases hv
  cases b <;> obtain ⟨x, hx, rfl⟩ := tmap_ok_inv hr
  · exact no rfl x hx
  · exact yes rfl x hx
/-- A memory alias leaves the storage and the transaction. -/
theorem memory {C : Contract} {Γ : Ctx} {σ : State C Γ} {R : RefTy} {q : MPath C Γ (.ref R)} {hm} {s : Storage C} (h : σ.storage = s) :
    After σ (TRun.declMem R (some (.alias q)) hm) fun u => u.storage = s ∧ u.tx = σ.tx := by
  intro o hr; obtain ⟨g, hg, he⟩ := tbind_ok_inv hr; cases he
  obtain ⟨a, _, he⟩ := tbind_ok_inv hg; cases he; exact ⟨h, rfl⟩
end Rules
variable {s t : Storage DocsBallot} {p : Word}
/-- A flag cell holds the flag that `readFlag` reads. -/
theorem find_bool (s : Storage DocsBallot) (a : Word) :
    s.find (voted a) = some (.prim (p := .bool) (readFlag s (voted a))) := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (s.find_ne_none_total (voted a) rfl)
  cases x with | prim b => unfold readFlag; rw [hx]
/-- `proposals[i].voteCount += w` that commits: the index is live, the sum is a word, and it is stored. -/
theorem raised {Γ : Ctx} {σ : State DocsBallot Γ} {i a : Val DocsBallot Γ .uint} {w : Word} {R : State DocsBallot Γ → Prop}
    {x : View} {m : Int} (e : view σ.storage = x) (hw : w.val = m) (hi : i.evalT σ = .ok p) (ha : a.evalT σ = .ok w)
    (h : ∀ t, p.val.toNat < x.n → x.K p + m < Semantics.uintBound → view t = { x with K := upd x.K p (x.K p + m) } →
      R (σ.withStorage t)) :
    After σ (TRun.opAssign .add (.field (.loc (.index (.arr .dyn) (.loc (.root "proposals" rfl)) i)) "voteCount" rfl) a) R := by
  subst e hw; intro o hr; obtain ⟨_, e, hr⟩ := tbind_ok_inv hr; rw [ha] at e; cases e
  obtain ⟨r, e, hr⟩ := tbind_ok_inv hr; obtain ⟨_, e', e⟩ := tbind_ok_inv e; cases e
  obtain ⟨_, e, e'⟩ := tbind_ok_inv e'; cases e; obtain ⟨j, hj, e'⟩ := tbind_ok_inv e'; rw [hi] at hj; cases hj
  obtain ⟨_, hc, e'⟩ := tbind_ok_inv e'; cases e'
  refine store (R := R) (x := w) (op := .add) (p := count p) (fun v t hv ht => ?_) o hr
  have e := Accounting.checked (x := (view σ.storage).K p + w.val) hv
  exact h t (in_range (TRes.ofOpt_ok hc)) (e ▸ (word_bounds v).2) (e ▸ view_count ht)
/-- The opening of `vote` and `delegate`: the alias of the caller `c` and the two guards on it. -/
local macro "opening " s:ident c:ident h1:ident h2:ident : tactic => `(tactic| (
  apply seq; refine aliased (r := voter $c) rfl ?_
  apply seq; refine passed (cmp_ok (!decide (readWord $s (weight $c) = 0)) (read_ok (r := weight $c) rfl
    (find_word rfl)) (y := PrimTy.dflt .uint) rfl rfl rfl) fun h => ?_
  have $h1 : (view $s).W $c ≠ 0 := by simpa using h
  apply seq; refine passed (not_ok (read_ok (r := voted $c) rfl (find_bool ..))) fun h => ?_
  have $h2 : (view $s).V $c = false := by simpa using h))
/-- `sender.voted = true`, then the write of the member `r`, then what is left: `e` is the view of the store `b`. -/
local macro "marking " s:ident c:ident r:ident b:ident ha:ident hb:ident e:ident : tactic => `(tactic| (
  apply seq; refine assignValue (r := voted $c) rfl fun x a hx' $ha => ?_; cases hx'
  apply seq; refine assignValue (r := $r $c) rfl fun x $b hx' $hb => ?_; cases hx'
  have $e : view $b = { view $s with V := upd (view $s).V $c true } :=
    (view_member (by decide) (by decide) $hb).trans (view_voted $ha)))

/-! ## What a committed run does -/
/-- `giveRightToVote(v)`: the guards on `v` held and the one write landed. -/
theorem give_ran (σ : State DocsBallot [.old, .val .uint]) (o)
    (hr : Prog.run σ sumCall[DocsBallot]{ giveRightToVote } = .ok o) :
    ((view σ.storage).V σ.env.2.1 = false ∧ (view σ.storage).W σ.env.2.1 = 0) ∧
      view o.st.storage = (view σ.storage).gives σ.env.2.1 := by
  refine Runs.runs (Q := fun t => _ ∧ view t.storage = _) ?_ hr; simp only [Prog.runC, Stmt.runC]
  apply seq; refine called fun a ha => ?_; cases ha; apply seq; refine guarded fun _ => ?_
  apply seq; refine passed (not_ok (read_ok rfl (find_bool σ.storage σ.env.2.1))) fun h2 => ?_
  apply seq; refine passed (cmp_ok (decide (readWord σ.storage (weight σ.env.2.1) = 0))
    (read_ok rfl (find_word rfl)) (y := PrimTy.dflt .uint) rfl rfl rfl) fun h3 => ?_
  apply seq; refine assignValue rfl fun x t hx ht => ?_; cases hx
  exact MappingSum.done fun _ => MappingSum.done ⟨⟨by simpa using h2, of_decide_eq_true h3⟩, view_weight ht⟩
/-- `vote(p)`: its guards held, and it marked the caller and raised one count by the caller's weight, without a wrap. -/
theorem vote_ran (σ : State DocsBallot [.old, .val .uint]) (o) (hr : Prog.run σ sumCall[DocsBallot]{ vote } = .ok o) :
    let x := view σ.storage; let c := σ.tx.msgSender; let p := σ.env.2.1
    x.W c ≠ 0 ∧ x.V c = false ∧ p.val.toNat < x.n ∧ x.K p + x.W c < Semantics.uintBound ∧
      view o.st.storage = x.votes c p := by
  obtain ⟨s, H, hp, ⟨old, p, _⟩, net, bal, tx⟩ := σ; let c := tx.msgSender
  refine Runs.runs (Q := fun t => _ ∧ _ ∧ _ ∧ _ ∧ view t.storage = _) ?_ hr; simp only [Prog.runC, Stmt.runC]
  apply seq; refine called fun a ha => ?_; cases ha
  opening s c h1 h2
  marking s c choice b ha hb e
  apply seq; refine declared (v := wordAt b (weight c)) (read_ok rfl (find_word rfl)) ?_
  apply seq; exact raised e (congrFun (congrArg View.W e) c) (p := p) rfl rfl fun t h3 h4 h5 =>
    MappingSum.done fun _ => MappingSum.done ⟨h1, h2, h3, h4, h5⟩
/-- What a committed `delegate` of `c` did, for the final delegate `d`, who delegates to nobody. If `d` had voted, the
count that `d` voted for grows; otherwise the weight of `d` grows. -/
def Handed (s : Storage DocsBallot) (c d : Word) (t : Storage DocsBallot) : Prop :=
  d ≠ c ∧ (view s).W c ≠ 0 ∧ (view s).V c = false ∧ 1 ≤ (view s).W d ∧ readWord s (proxy d) = 0 ∧
    if (view s).V d then ∃ p : Word, p.val = readWord s (choice d) ∧ p.val.toNat < (view s).n ∧ view t = (view s).votes c p
    else view t = (view s).hands c d
theorem delegate_ran (σ : State DocsBallot [.old, .val .uint]) (o)
    (hr : Prog.run σ sumCall[DocsBallot]{ delegate } = .ok o) : ∃ d, Handed σ.storage σ.tx.msgSender d o.st.storage := by
  obtain ⟨s, H, hp, ⟨old, to, _⟩, net, bal, tx⟩ := σ; let c : Word := tx.msgSender
  refine Runs.runs (Q := fun t => ∃ d, Handed s c d t.storage) ?_ hr; simp only [Prog.runC, Stmt.runC]
  have ne_ok {Γ : Ctx} {τ : State DocsBallot Γ} {a b : Val DocsBallot Γ .uint} {x y : Word} (ha : a.evalT τ = .ok x)
      (hb : b.evalT τ = .ok y) : (Val.binop .neB rfl rfl a b).evalT τ = .ok (!decide (x.val = y.val)) :=
    cmp_ok _ ha hb rfl rfl
  have parts (d e : Word) (h : (!decide (d.val = e.val)) = true) : d ≠ e := by rintro rfl; simp at h
  apply seq; refine called fun a ha => ?_; cases ha
  opening s c h1 h2
  apply seq; refine passed (ne_ok (x := to) (y := c) rfl rfl) fun h3 => ?_
  apply seq
  refine weaken (iterated (I := fun u : State DocsBallot [.alias _, .val .uint] => s = u.storage ∧ tx = u.tx ∧
    some (voter c) = u.env.1 ∧ u.env.2.1 ≠ c) ⟨rfl, rfl, rfl, parts _ _ h3⟩ ?_) ?_
  · rintro ⟨s, H, hp, ⟨al, d, _⟩, net, bal, tx⟩ ⟨rfl, rfl, rfl, -⟩; apply seq; refine assignLocal fun d' _ => ?_
    apply seq; exact passed (ne_ok (x := d') (y := c) rfl rfl) fun h => MappingSum.done ⟨rfl, rfl, rfl, parts _ _ h⟩
  rintro ⟨s, H, hp, ⟨al, d, _⟩, net, bal, tx⟩ ⟨⟨rfl, rfl, rfl, ne⟩, hx⟩
  have hx := hx.symm.trans (ne_ok (x := wordAt s (proxy d)) (y := PrimTy.dflt .uint) (read_ok rfl (find_word rfl)) rfl)
  have hx : readWord s (proxy d) = 0 := Decidable.byContradiction fun h =>
    nomatch (Except.ok.inj hx).trans (congrArg not (decide_eq_false h))
  apply seq; refine aliased (r := voter d) rfl ?_
  apply seq; refine passed (cmp_ok (decide (readWord s (weight d) ≥ 1)) (read_ok (r := weight d) rfl (find_word rfl))
    (y := one) rfl rfl rfl) fun h4 => ?_
  marking s c proxy b ha hb e
  have hW (a) : (wordAt b (weight a)).val = (view s).W a := congrFun (congrArg View.W e) a
  have hV : readFlag b (voted d) = (view s).V d := (congrFun (congrArg View.V e) d).trans (upd_ne ne)
  apply seq; refine weaken (Q := fun t => Handed s c d t.storage) ?_
    fun t ht => MappingSum.done fun _ => MappingSum.done ⟨d, ht⟩
  refine branched (read_ok (r := voted d) rfl (find_bool ..)) (fun hv => ?_) fun hv => ?_ <;> replace hv := hV.symm.trans hv <;>
    apply seq <;> refine declared (v := wordAt b (weight c)) (read_ok rfl (find_word rfl)) ?_ <;> apply seq
  · refine raised e (hW c) (read_ok (r := choice d) rfl (find_word rfl)) rfl fun t h5 _ h7 => MappingSum.done
      ⟨ne, h1, h2, of_decide_eq_true h4, hx, ?_⟩
    rw [if_pos hv]; refine ⟨_, ?_, h5, h7⟩
    exact (read_frame (by apart) hb).trans (read_frame (by apart) ha)
  · refine weaken (Q := fun t => Handed s c d t.storage) (fun o hr => Operations.store (R := fun t => Handed s c d t.storage)
      (op := .add) (p := weight d) (x := wordAt b (weight c)) (fun x t hc ht => ?_) o hr) fun t ht => MappingSum.done ht
    refine ⟨ne, h1, h2, of_decide_eq_true h4, hx, ?_⟩; rw [hv, if_neg Bool.false_ne_true]
    have h7 : view t = { view b with W := upd (view b).W d x.val } := view_weight ht
    rw [Accounting.checked (x := (wordAt b (weight d)).val + _) hc, hW, hW, e] at h7; exact h7

/-! ## The constructor and the views -/
/-- `proposals.push()`. -/
theorem pushed {Γ : Ctx} {σ : State DocsBallot Γ} {R : State DocsBallot Γ → Prop}
    (hR : ∀ t, σ.storage.push polls some = some t → R (σ.withStorage t)) :
    After σ (TRun.push (E := .ref (.struct "Proposal{name:uint;voteCount:uint}")) (.loc (.root "proposals" rfl)) none) R := by
  intro o hr; obtain ⟨_, he, hr⟩ := tbind_ok_inv hr; cases he; change (if _ then _ else _) = _ at hr
  split at hr
  · cases hr
  · obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he; exact hR t (TRes.ofOpt_ok ht)
/-- A write to a member of `proposals[j]`, for the `j` that `i` gives. -/
theorem slot_write {Γ : Ctx} {σ : State DocsBallot Γ} {f : Name} {hf : DocsBallot.fieldType _ f = some (.prim .uint)}
    {e i : Val DocsBallot Γ .uint} {R : State DocsBallot Γ → Prop} (hR : ∀ (j v : Word) t, e.evalT σ = .ok v →
      σ.storage.save ⟨"proposals", rfl, .at j (.field (f := f) hf .nil)⟩ (.prim v) = some t → R (σ.withStorage t)) :
    After σ (TRun.assign (.field (.loc (.index (.arr .dyn) (.loc (.root "proposals" rfl)) i)) f hf) (.val e)) R := by
  intro o hr; obtain ⟨x, hx, hr⟩ := tbind_ok_inv hr; obtain ⟨v, hv, he⟩ := tbind_ok_inv hx; cases he
  obtain ⟨r, hr', hr⟩ := tbind_ok_inv hr; obtain ⟨b, hb, he⟩ := tbind_ok_inv hr'; cases he
  obtain ⟨_, h1, hb⟩ := tbind_ok_inv hb; cases h1; obtain ⟨j, _, hb⟩ := tbind_ok_inv hb
  obtain ⟨_, _, hb⟩ := tbind_ok_inv hb; cases hb
  obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he; exact hR j v t hv (TRes.ofOpt_ok ht)
theorem init_view : view (Storage.init DocsBallot) = .zero 0 := by
  unfold view View.zero; congr 1 <;> funext a
  · unfold readWord; rw [Storage.find_init_total _ rfl]; rfl
  · unfold readFlag; rw [Storage.find_init_total _ rfl]; rfl
  · exact (count_read (s := Storage.init DocsBallot) (e := .nil) (sh := .nil) (hn := by decide) rfl a).trans (by simp [slot, SVec.toList, SList.toList])
/-- The constructor leaves no count and no marked voter, and only the deployer has a weight, 1. -/
theorem deployed (σ : State DocsBallot [.mem (.array (.prim .uint))]) (o) (h0 : σ.storage = Storage.init DocsBallot)
    (hr : Prog.run σ sumCall[DocsBallot]{ constructor } = .ok o) :
    ∃ n, view o.st.storage = (View.zero n).gives σ.tx.msgSender := by
  let J := fun t : Storage DocsBallot => ∃ n, view t = (View.zero n).gives σ.tx.msgSender
  refine Runs.runs (Q := fun t => J t.storage) ?_ hr
  simp only [Prog.runC, Stmt.runC]
  apply seq; refine weaken (memory h0) fun u hu => ?_; obtain ⟨hu, htx⟩ := hu
  apply seq; refine called fun a _ => ?_
  apply seq; refine assignValue (r := chair) rfl fun v b hv hb => ?_; cases hv
  apply seq; refine assignValue (r := weight u.tx.msgSender) ?_ fun v c hv hc => ?_
  · simp only [Loc.resolveT, SPath.resolveT]
    rw [show (Val.read _).evalT _ = _ from read_ok (r := chair) (v := u.tx.msgSender) rfl (Storage.find_save_same hb)]; rfl
  cases hv
  have hJ : J c := ⟨0, by
    have e : view c = { view b with W := upd (view b).W u.tx.msgSender 1 } := view_weight hc
    rw [show view b = .zero 0 from (view_chair hb).trans ((congrArg view hu).trans init_view), htx] at e; exact e⟩
  apply seq; refine weaken (memory rfl) fun u hu => ?_
  apply seq; apply MappingSum.decl; intro _
  apply seq; refine weaken (looped (I := J) (by change J u.storage; rw [hu.1]; exact hJ)
    fun t ht => ?_) fun _ hu => MappingSum.done fun _ => MappingSum.done hu
  obtain ⟨n, ht⟩ := ht
  apply seq; apply pushed; intro a ha; obtain ⟨m, ha⟩ := view_push ha
  apply seq; apply slot_write; intro _ _ b _ hb; have hb := view_name hb; rw [show view (t.withStorage a).storage = _ from ha, ht] at hb
  apply seq; apply slot_write; intro j z d hz hd; cases hz
  apply seq; apply counted; intro _; refine MappingSum.done ⟨m, (view_count hd).trans ?_⟩
  rw [show view (State.storage _) = _ from hb]
  exact congrArg (fun k => (⟨_, _, k, m⟩ : View)) (funext fun a => by unfold upd; split <;> rfl)
local macro "views " I:term : tactic => `(tactic| (
  apply seq; apply MappingSum.decl; intro _; apply seq; apply MappingSum.decl; intro _
  apply seq; refine weaken (looped (I := $I) (by assumption) fun t ht => ?_)
    fun _ hu => MappingSum.done hu
  apply seq; apply MappingSum.branch
  · apply seq; apply MappingSum.localWrite; intro _; apply seq; apply MappingSum.localWrite; intro _; apply MappingSum.done
    apply seq; apply counted; intro _; exact MappingSum.done ht
  · apply MappingSum.done; apply seq; apply counted; intro _; exact MappingSum.done ht))
/-- `winningProposal` and `winnerName` keep every storage predicate: they write no storage. -/
theorem views_keep {I : Storage DocsBallot → Prop} : Keeps I sumCall[DocsBallot]{ winningProposal } ∧
    Keeps I sumCall[DocsBallot]{ winnerName } := by
  constructor <;> apply keeps <;> intro σ hi <;> simp only [Prog.runC, Stmt.runC] <;> apply seq <;>
    apply MappingSum.decl <;> intro _ <;> apply seq <;> refine invoke (I := I) hi ?_ fun _ hu =>
      MappingSum.seq (MappingSum.localWrite fun _ => MappingSum.done hu)
  · intro s hs; views I
  · intro s hs; apply seq; apply MappingSum.decl; intro _
    apply seq; refine invoke (I := I) hs ?_ fun _ hu => MappingSum.seq (MappingSum.localWrite fun _ => MappingSum.done hu)
    intro s hs; views I

/-! ## The results -/
/-- The invariant of a store. -/ abbrev inv (s : Storage DocsBallot) : Prop := Inv (view s)
/-- The naive equation of a store. -/ abbrev tally (s : Storage DocsBallot) : Prop := Tally (view s)
theorem weight_nonneg (s : Storage DocsBallot) (a : Word) : 0 ≤ (view s).W a := (MappingSum.bounds s (weight a)).1
theorem count_nonneg (s : Storage DocsBallot) (i : Word) : 0 ≤ (view s).K i := (MappingSum.bounds s (count i)).1
/-- The constructor, run from the initial storage, establishes both. -/
theorem constructor_establishes (σ : State DocsBallot [.mem (.array (.prim .uint))]) (o)
    (h0 : σ.storage = Storage.init DocsBallot) (hr : Prog.run σ sumCall[DocsBallot]{ constructor } = .ok o) :
    tally o.st.storage ∧ inv o.st.storage := by
  obtain ⟨n, e⟩ := deployed σ o h0 hr; unfold inv tally; rw [e]; obtain ⟨_, z⟩ := zero_sums n
  have g := gives_sums (x := .zero n) (v := σ.tx.msgSender) rfl rfl; exact ⟨g.1 z.1, g.2 z.2⟩
/-- `giveRightToVote` changes no count, no length and no flag. -/
theorem give_exact (σ : State DocsBallot [.old, .val .uint]) (o)
    (hr : Prog.run σ sumCall[DocsBallot]{ giveRightToVote } = .ok o) : let t := view o.st.storage
    t.K = (view σ.storage).K ∧ t.n = (view σ.storage).n ∧ t.V = (view σ.storage).V := by
  intro t; rw [show t = _ from (give_ran σ o hr).2]; exact ⟨rfl, rfl, rfl⟩
/-- `giveRightToVote` keeps both. -/
theorem give_keeps : Keeps inv sumCall[DocsBallot]{ giveRightToVote } ∧ Keeps tally sumCall[DocsBallot]{ giveRightToVote } := by
  constructor <;> intro σ o hi hr <;> obtain ⟨⟨h2, h3⟩, e⟩ := give_ran σ o hr <;> have g := gives_sums h2 h3
  · unfold inv; rw [e]; exact g.2 hi
  · unfold tally; rw [e]; exact g.1 hi
/-- `vote` keeps both. -/
theorem vote_keeps : Keeps inv sumCall[DocsBallot]{ vote } ∧ Keeps tally sumCall[DocsBallot]{ vote } := by
  constructor <;> intro σ o hi hr <;> obtain ⟨_, h2, h3, _, e⟩ := vote_ran σ o hr <;> have g := votes_sums h2 h3
  · unfold inv; rw [e]; exact g.2.2 hi
  · unfold tally Tally at *; rw [e, g.1, g.2.1, hi]
/-- A vote that returns raises the count it names by the caller's weight and no other, and marks the caller alone. -/
theorem vote_exact (σ : State DocsBallot [.old, .val .uint]) (o) (hr : Prog.run σ sumCall[DocsBallot]{ vote } = .ok o) :
    let s := view σ.storage; let t := view o.st.storage; let c := σ.tx.msgSender; let p := σ.env.2.1
    0 < s.W c ∧ p.val.toNat < s.n ∧ t.K p = s.K p + s.W c ∧ (∀ i, i ≠ p → t.K i = s.K i) ∧ s.V c = false ∧
      t.V c = true ∧ (∀ a, a ≠ c → t.V a = s.V a) ∧ t.W = s.W := by
  obtain ⟨h1, h2, h3, _, e⟩ := vote_ran σ o hr; intro s t c p; have h0 : 0 ≤ s.W c := weight_nonneg σ.storage c
  have e : t = s.votes c p := e
  rw [e]; exact ⟨by change s.W c ≠ 0 at h1; omega, h3, upd_same, fun _ h => upd_ne h, h2, upd_same, fun _ h => upd_ne h, rfl⟩
/-- `delegate` keeps the invariant. -/
theorem delegate_keeps : Keeps inv sumCall[DocsBallot]{ delegate } := by
  intro σ o hi hr; obtain ⟨d, h1, _, h3, h4, _, h⟩ := delegate_ran σ o hr; unfold inv; split at h
  · obtain ⟨p, _, hp, e⟩ := h; rw [e]; exact (votes_sums h3 hp).2.2 hi
  · rw [h]; exact (hands_sums h3 (Bool.eq_false_iff.2 ‹_›) h1 h4 (weight_nonneg ..)).2 hi
/-- After a `delegate` the naive equation is off by the caller's weight if the final delegate `d` had not voted. -/
theorem delegate_tally (σ : State DocsBallot [.old, .val .uint]) (o) (hi : tally σ.storage)
    (hr : Prog.run σ sumCall[DocsBallot]{ delegate } = .ok o) : ∃ d, Handed σ.storage σ.tx.msgSender d o.st.storage ∧
      cast (view o.st.storage) = total (view o.st.storage) +
        if (view σ.storage).V d then 0 else (view σ.storage).W σ.tx.msgSender := by
  obtain ⟨d, hd⟩ := delegate_ran σ o hr; refine ⟨d, hd, ?_⟩; obtain ⟨h1, _, h3, h4, _, h⟩ := hd
  unfold tally Tally at hi; split at h
  · obtain ⟨p, _, hp, e⟩ := h; obtain ⟨h5, h6, _⟩ := votes_sums h3 hp; rw [e, h5, h6, hi, if_pos ‹_›, Int.add_zero]
  · rw [h, (hands_sums h3 (Bool.eq_false_iff.2 ‹_›) h1 h4 (weight_nonneg σ.storage _)).1, if_neg ‹_›, ← hi]; rfl
/-- After a voter has voted, no `vote` or `delegate` of that voter returns. -/
theorem voted_blocks (σ : State DocsBallot [.old, .val .uint]) (hv : (view σ.storage).V σ.tx.msgSender = true) :
    (∀ o, Prog.run σ sumCall[DocsBallot]{ vote } ≠ .ok o) ∧ ∀ o, Prog.run σ sumCall[DocsBallot]{ delegate } ≠ .ok o := by
  constructor <;> intro o hr
  · have := (vote_ran σ o hr).2.1; rw [hv] at this; cases this
  · obtain ⟨_, _, _, h, _⟩ := delegate_ran σ o hr; rw [hv] at h; cases h
/-- No call unmarks a voter, so `voted_blocks` applies after any later calls. -/
theorem voted_stays (a : Word) : let I := fun s : Storage DocsBallot => (view s).V a = true
    Keeps I sumCall[DocsBallot]{ giveRightToVote } ∧ Keeps I sumCall[DocsBallot]{ vote } ∧
    Keeps I sumCall[DocsBallot]{ delegate } ∧ Keeps I sumCall[DocsBallot]{ winningProposal } ∧
    Keeps I sumCall[DocsBallot]{ winnerName } := by
  have m {x : View} {c : Word} (h : x.V a = true) : upd x.V c true a = true := by unfold upd; split; rfl; exact h
  refine ⟨fun σ o hi hr => ?_, fun σ o hi hr => ?_, fun σ o hi hr => ?_, views_keep.1, views_keep.2⟩
  · exact (congrFun (give_exact σ o hr).2.2 a).trans hi
  · dsimp only; rw [(vote_ran σ o hr).2.2.2.2]; exact m hi
  · obtain ⟨d, _, _, _, _, _, h⟩ := delegate_ran σ o hr; split at h
    · obtain ⟨p, _, _, e⟩ := h; exact (congrArg (View.V · a) e).trans (m hi)
    · exact (congrArg (View.V · a) h).trans (m hi)
/-- The overflow condition: a vote whose sum leaves the word does not return. -/
theorem vote_overflow (σ : State DocsBallot [.old, .val .uint]) (h : Semantics.uintBound ≤
    (view σ.storage).K σ.env.2.1 + (view σ.storage).W σ.tx.msgSender) (o) :
    Prog.run σ sumCall[DocsBallot]{ vote } ≠ .ok o := fun hr => Int.not_lt.2 h (vote_ran σ o hr).2.2.2.1
/-- With the invariant and one word key without a weight, the sum of a vote fits, for every live proposal. -/
theorem room {s : Storage DocsBallot} (hi : inv s) {a c p : Word} (h0 : (view s).W a = 0) (hc : (view s).V c = false)
    (hp : p.val.toNat < (view s).n) : (view s).K p + (view s).W c < Semantics.uintBound := by
  have hK (i) : 0 ≤ ((view s).votes c p).K i := by
    have := weight_nonneg s c; have := count_nonneg s; unfold View.votes upd; dsimp only; split; have := this p; omega; exact this i
  simpa only [View.votes, upd_same] using ((votes_sums hc hp).2.2 hi).small (weight_nonneg s) hK h0 hp
/-- `s` with `voters[a].weight = 1`. -/
def grant (s : Storage DocsBallot) (a : Word) : Storage DocsBallot := (s.save (weight a) (.prim one)).getD s
theorem view_grant (s a) : view (grant s a) = (view s).gives a := by
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 (s.save_ne_none_total (weight a) rfl (.prim one))
  unfold grant; rw [ht]; exact view_weight ht
def two : Word := uintOfNat 2
/-- One proposal; voters 1 and 2 have the weight 1; nobody has voted. -/
def start : Storage DocsBallot :=
  grant (grant (((Storage.init DocsBallot).push polls some).getD (Storage.init DocsBallot)) one) two
theorem start_view : (∃ n, view start = ((View.zero n).gives one).gives two) ∧ total (view start) = 0 ∧ tally start ∧ inv start := by
  obtain ⟨b, hb⟩ : ∃ b, (Storage.init DocsBallot).push polls some = some b := Option.isSome_iff_exists.1 (by decide +kernel)
  obtain ⟨n, hn⟩ := view_push hb; rw [init_view] at hn
  have e : view start = ((View.zero n).gives one).gives two := by
    unfold start; rw [view_grant, view_grant, hb]; exact congrArg (fun x : View => (x.gives one).gives two) hn
  have g := gives_sums (x := .zero n) (v := one) rfl rfl; obtain ⟨z0, z1, z2⟩ := zero_sums n
  have g' := gives_sums (x := (View.zero n).gives one) (v := two) rfl (upd_ne (f := fun _ => 0) (k := one) (a := two) (v := 1) (by decide))
  unfold tally inv; rw [e]; exact ⟨⟨n, rfl⟩, z0, g'.1 (g.1 z1), g'.2 (g.2 z2)⟩
/-- The naive equation is false of `delegate`: from `start`, voter 1 calls `delegate(2)`; the call returns and breaks it. -/
theorem delegate_breaks : ∃ σ o, σ.storage = start ∧ Prog.run σ sumCall[DocsBallot]{ delegate } = .ok o ∧
    inv o.st.storage ∧ ¬ tally o.st.storage := by
  obtain ⟨⟨n, e⟩, _, ht, hi⟩ := start_view
  let σ : State DocsBallot [.old, .val .uint] :=
    { State.init DocsBallot with storage := start, env := (start, two, ()), tx := { msgSender := one } }
  have k : (match Prog.runF 2 sumCall[DocsBallot]{ delegate } σ with | .ok _ => true | _ => false) = true := by decide +kernel
  have ⟨o, hr⟩ : ∃ o, Prog.run σ sumCall[DocsBallot]{ delegate } = .ok o := by
    cases h : Prog.runF 2 sumCall[DocsBallot]{ delegate } σ with | error => rw [h] at k; cases k | ok o =>
    exact ⟨o, ((h ▸ Prog.runF_approx 2 _ σ).eq (by simp)).symm⟩
  refine ⟨σ, o, rfl, hr, delegate_keeps _ _ hi hr, fun h => ?_⟩; obtain ⟨d, hd, h'⟩ := delegate_tally σ o ht hr
  have hV : (view σ.storage).V d = false := by change (view start).V d = _; rw [e]; rfl
  rw [hV, ← show total _ = cast _ from h] at h'; exact hd.2.1 (by simp at h'; omega)
/-- The body of `vote`, for `proposal = 0`, without `sender.voted = true`. -/
def unmarked := (sol[DocsBallot]{ uint proposal = 0; Voter storage sender = voters[msg.sender];
  require(sender.weight != 0); require(!sender.voted); sender.vote = proposal; uint w = sender.weight;
  proposals[proposal].voteCount += w; } : Prog DocsBallot [] _)
/-- It raises the total by the caller's weight and marks nobody. -/
theorem unmarked_ran (σ : State DocsBallot []) (o) (hr : Prog.run σ unmarked = .ok o) :
    let x := view σ.storage; let y := view o.st.storage
    y.W = x.W ∧ total y = total x + x.W σ.tx.msgSender ∧ cast y = cast x := by
  let c := σ.tx.msgSender; let x := view σ.storage
  refine Runs.runs (Q := fun t => (view t.storage).W = x.W ∧ total (view t.storage) = total x + x.W c ∧ cast (view t.storage) = cast x) ?_ hr
  simp only [unmarked, Prog.runC, Stmt.runC]
  apply seq; refine declared (v := PrimTy.dflt .uint) rfl ?_; apply seq; refine aliased (r := voter c) rfl ?_
  apply seq; refine guarded fun _ => ?_; apply seq; refine guarded fun _ => ?_
  apply seq; refine assignValue (r := choice c) rfl fun _ a _ ha => ?_
  apply seq; refine declared (v := wordAt a (weight c)) (read_ok rfl (find_word rfl)) ?_
  have e : view a = x := view_member (by decide) (by decide) ha
  apply seq; refine raised e (congrFun (congrArg View.W e) c) (p := PrimTy.dflt .uint) rfl rfl fun t h _ h' => MappingSum.done ?_
  have := total_count (x := x) (w := x.K (PrimTy.dflt .uint) + x.W c) h
  rw [show view (State.storage _) = _ from h']; exact ⟨rfl, by omega, rfl⟩
/-- Control: from `start`, where both hold, two such calls by voter 1 return, and count 2 votes with no weight cast. -/
theorem unmarked_breaks : let σ s := { State.init DocsBallot with storage := s, tx := { msgSender := one } }
    ∃ o₁ o₂, Prog.run (σ start) unmarked = .ok o₁ ∧ Prog.run (σ o₁.st.storage) unmarked = .ok o₂ ∧
      total (view o₂.st.storage) = 2 ∧ cast (view o₂.st.storage) = 0 ∧ ¬ tally o₂.st.storage ∧ ¬ inv o₂.st.storage := by
  intro σ; obtain ⟨⟨n, e⟩, h0, ht, _⟩ := start_view
  have run : (match Prog.run (σ start) unmarked with
    | .ok o => (match Prog.run (σ o.st.storage) unmarked with | .ok _ => true | _ => false) | _ => false) = true := by decide +kernel
  cases r1 : Prog.run (σ start) unmarked with | error => rw [r1] at run; cases run | ok o₁ =>
  rw [r1] at run; cases r2 : Prog.run (σ o₁.st.storage) unmarked with | error => simp only [r2] at run; cases run | ok o₂ =>
  obtain ⟨a1, a2, a3⟩ := unmarked_ran _ _ r1; obtain ⟨_, b2, b3⟩ := unmarked_ran _ _ r2
  have w : (view start).W one = 1 := by rw [e]; exact (upd_ne (f := upd (fun _ => 0) one 1) (a := one) (k := two) (v := 1) (by decide)).trans upd_same
  have t : total (view o₂.st.storage) = 2 := by
    refine b2.trans ?_; change total (view o₁.st.storage) + (view o₁.st.storage).W one = 2; rw [a1, a2]
    change total (view start) + (view start).W one + (view start).W one = 2; rw [w, h0]; rfl
  have c : cast (view o₂.st.storage) = 0 := (b3.trans a3).trans (ht.symm.trans h0)
  refine ⟨o₁, o₂, rfl, r2, t, c, fun h => ?_, fun h => ?_⟩
  · have h : total _ = cast _ := h; rw [t, c] at h; cases h
  · have h := h.2; rw [t, c] at h; exact absurd h (by decide)
/-- The results named in the header, for one axiom check. -/
def results := And.intro @constructor_establishes <| And.intro @give_exact <| And.intro @give_keeps <| And.intro @vote_keeps <| And.intro @vote_exact <| And.intro @delegate_keeps <| And.intro @views_keep <| And.intro @delegate_tally <| And.intro @delegate_breaks <| And.intro @voted_blocks <| And.intro @voted_stays <| And.intro @vote_overflow <| And.intro @room <| @unmarked_breaks
/-- info: 'Solidity.Examples.SumInvariants.DocsBallot.results' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms results
end Solidity.Examples.SumInvariants.DocsBallot
