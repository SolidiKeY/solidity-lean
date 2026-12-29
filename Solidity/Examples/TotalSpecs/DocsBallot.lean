import Solidity.Examples.Benchmark.SolkeyMisc.DocsBallot
import Solidity.Examples.TotalSpecs.Support
import Solidity.Taclets.Loops.LoopRun

/-!
# Total specifications of the ballot's `giveRightToVote` and `vote`

Source: solkey's `DocsBallot.sol` (`Examples/Benchmark/SolkeyMisc/DocsBallot.lean`).
Each function has one `requires` under which every call returns with `ensures` and the
frame, and without which every call reverts (`TotalSpec`; a diamond accepts exhausted memory, but
`give_run` and `vote_run` show that these bodies do return). `delegate`, `winningProposal`
and `winnerName` contain or call loops and are not specified here.

`TotalSpec.ofValid'` does not apply: the bodies assign plainly and declare locals, which
`Prog.revOnly` does not cover. Both specifications come from the runs instead
(`give_run`, `vote_run`): either `requires` fails and the run reverts, or it holds and the
run returns with the saves named. The uses go through `total_contract`.
-/

namespace Solidity.Examples.TotalSpecs.DocsBallot

open scoped Scoped
open Taclets.LoopRun (run_cons_error)
open Solidity.Examples.Benchmark.SolkeyMisc.DocsBallot
local instance : InContract := ⟨DocsBallot⟩

def giveCall : Fml DocsBallot [] := dl!{ [ giveRightToVote(a); ] true }

/-- `giveRightToVote(voter)` returns iff its three `require`s hold: the caller is the
chairperson, and the voter has not voted and has weight 0. -/
abbrev giveReq : Fml DocsBallot [.val .uint] := cdlIn![uint se1]{
  msg.sender == chairperson ∧ voters[se1].voted == false ∧ voters[se1].weight == 0 }

/-- `voters[voter].weight == 1`. -/
abbrev giveEns : Fml DocsBallot (Olds ++ [.val .uint]) := cdlIn![uint se1, old, oldNet]{
  find(storage, voters[se1].weight) = 1 }

/-- What `giveRightToVote` keeps: the voter's other fields, every other voter, every
proposal and their number, and the chairperson. -/
abbrev giveFrame : Fml DocsBallot (Olds ++ [.val .uint]) := cdlIn![uint se1, old, oldNet]{
  find(storage, voters[se1].voted) = find(old, voters[se1].voted) ∧
  find(storage, voters[se1].delegate) = find(old, voters[se1].delegate) ∧
  find(storage, voters[se1].vote) = find(old, voters[se1].vote) ∧
  (∀ uint k; (k != se1 →
    find(storage, voters[k].weight) = find(old, voters[k].weight) ∧
    find(storage, voters[k].voted) = find(old, voters[k].voted) ∧
    find(storage, voters[k].delegate) = find(old, voters[k].delegate) ∧
    find(storage, voters[k].vote) = find(old, voters[k].vote))) ∧
  (∀ uint k; (find(storage, proposals[k].name) = find(old, proposals[k].name) ∧
    find(storage, proposals[k].voteCount) = find(old, proposals[k].voteCount))) ∧
  find(storage, proposals.length) = find(old, proposals.length) ∧
  find(storage, chairperson) = find(old, chairperson) }

/-! ## Reads and saves of the ballot's storage -/

section Semantic

abbrev Word := PrimTy.uint.Denote
abbrev chairR : SRef DocsBallot (.prim .uint) := SRef.ofRoot "chairperson" rfl
abbrev voterR (k : Word) :
    SRef DocsBallot (.ref (.struct "Voter{weight:uint;voted:bool;delegate:address;vote:uint}")) :=
  (SRef.ofRoot "voters" rfl).index .map k
abbrev propsR :
    SRef DocsBallot (.ref (.array (.ref (.struct "Proposal{name:uint;voteCount:uint}")))) :=
  SRef.ofRoot "proposals" rfl
abbrev weightR (k : Word) : SRef DocsBallot (.prim .uint) := (voterR k).field (f := "weight") rfl
abbrev votedR (k : Word) : SRef DocsBallot (.prim .bool) := (voterR k).field (f := "voted") rfl
abbrev voteR (k : Word) : SRef DocsBallot (.prim .uint) := (voterR k).field (f := "vote") rfl
abbrev delegateR (k : Word) : SRef DocsBallot (.prim .uint) :=
  (voterR k).field (f := "delegate") rfl
abbrev nameR (i : Word) : SRef DocsBallot (.prim .uint) :=
  (propsR.index (.arr .dyn) i).field (f := "name") rfl
abbrev countR (i : Word) : SRef DocsBallot (.prim .uint) :=
  (propsR.index (.arr .dyn) i).field (f := "voteCount") rfl

/-- The body as the call runs it. -/
abbrev giveBody := call_part% 2 giveCall

abbrev Sto := Storage DocsBallot
/-- The value a primitive location reads. -/
abbrev rd {q : PrimTy} (st : Sto) (r : SRef DocsBallot (.prim q)) : q.Denote :=
  st.obs.word (.ref r)

theorem rd_same {q : PrimTy} {st st' : Sto} {r : SRef DocsBallot (.prim q)} {v : q.Denote}
    (h : st.save r (.prim v) = some st') : rd st' r = v :=
  Storage.obs_word_ref_some (Storage.find_save_same h)

theorem rd_frame {q q' : PrimTy} {st st' : Sto} {r : SRef DocsBallot (.prim q)}
    {v : SVal (.prim q)} (h : st.save r v = some st') (r' : SRef DocsBallot (.prim q'))
    (hd : Theory.diverges r.labels r'.labels = true) : rd st' r' = rd st r' := by
  rw [rd, rd, Decide.obs_word_ref_find, Decide.obs_word_ref_find, Storage.find_save_frame hd h]

theorem find_rd {q : PrimTy} {st : Sto} {r : SRef DocsBallot (.prim q)}
    (h : st.find r ≠ none) : st.find r = some (.prim (rd st r)) := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h
  rw [rd, Decide.obs_word_ref_find, hv]
  cases v; rfl

theorem save_total {q : PrimTy} (st : Sto) (r : SRef DocsBallot (.prim q)) (v : q.Denote)
    (h : r.path.total = true) : ∃ st', st.save r (.prim v) = some st' :=
  Option.ne_none_iff_exists'.1 (Storage.save_ne_none_total st r h _)

theorem voter_total (k : Word) {f : Name} {q : PrimTy}
    (h : DocsBallot.fieldType
      "Voter{weight:uint;voted:bool;delegate:address;vote:uint}" f = some (.prim q)) :
    ((voterR k).field h).path.total = true := by
  simp only [SRef.field, SRef.index, SRef.append, SRef.ofRoot, Path.index_map, Path.append_nil,
    Path.append_key, Path.total]

/-! ## Runs of the statements the bodies use -/

section Steps
variable {Γ Γ₁ Γ₂ : Ctx} {σ : State DocsBallot Γ}

/-- The run of `s; P` where `s` returned is that of `P` from there. -/
theorem step {P : Prog DocsBallot Γ₁ Γ₂} {s : Stmt DocsBallot Γ Γ₁} {o : Out DocsBallot σ.H Γ₁}
    {x : TRes (Out DocsBallot o.st.H Γ₂)} (h : s.run σ = .ok o) (hx : Prog.run o.st P = x) :
    Prog.run σ (.cons s P) = x.map fun o' => ⟨o'.st, o.ext.trans o'.ext⟩ :=
  (Prog.run_cons_ok h).trans (congrArg _ hx)

theorem read_ok {q : PrimTy} {l : Loc DocsBallot Γ (.prim q)} {r : SRef DocsBallot (.prim q)}
    (hl : l.resolveT σ = .ok r) (hf : σ.storage.find r ≠ none) :
    (Val.read l).evalT σ = .ok (rd σ.storage r) := by
  show (Loc.resolveT σ l >>= fun r => TRes.ofOpt (σ.storage.find r) >>= fun v => pure v.view) = _
  rw [hl]
  show (TRes.ofOpt (σ.storage.find r) >>= fun v => pure v.view) = _
  rw [find_rd hf]; rfl

theorem require_run {c : Val DocsBallot Γ .bool} {b : Bool} (h : c.evalT σ = .ok b) :
    (Stmt.require c).run σ =
      if b then .ok ⟨σ, List.prefix_refl _⟩ else .error .revert := by
  show TRun.require c σ = _
  simp only [TRun.require, h]; rfl

theorem not_ok {c : Val DocsBallot Γ .bool} {h1 h2} {b : Bool} (h : c.evalT σ = .ok b) :
    (Val.unop .not h1 h2 c).evalT σ = .ok (show PrimTy.bool.Denote from !b) := by
  simp only [Val.evalT, h]; rfl

theorem eq_ok {c d : Val DocsBallot Γ .uint} {h1 h2} {x y : Word}
    (hc : c.evalT σ = .ok x) (hd : d.evalT σ = .ok y) :
    (Val.binop .eqB h1 h2 c d).evalT σ =
      .ok (show PrimTy.bool.Denote from decide (x.1 = y.1)) := by
  simp only [Val.evalT, hc, hd]; rfl

theorem assign_run {q : PrimTy} {l : Loc DocsBallot Γ (.prim q)} {r : SRef DocsBallot (.prim q)}
    {e : Val DocsBallot Γ q} {v : q.Denote} {st : Sto} (he : e.evalT σ = .ok v)
    (hl : l.resolveT σ = .ok r) (hs : σ.storage.save r (.prim v) = some st) :
    (Stmt.assign l (.val e)).run σ = .ok ⟨σ.withStorage st, List.prefix_refl _⟩ := by
  have hw : σ.storage.write r (.prim v) = some st := hs
  show TRun.assign l (.val e) σ = _
  simp only [TRun.assign, Src.valueT, he, hl]
  show (TRes.ofOpt (σ.storage.write r (.prim v)) >>= _ : TRes _) = _
  rw [hw]; rfl
end Steps

/-- `proposals.length`. -/
abbrev len (st : Sto) : Nat := st.obs.len (.ref propsR)

section Array
variable {st : Sto} {i : Word}

theorem props_find (st : Sto) :
    ∃ w, st.find propsR = some w ∧ len st = (SVal.view w : ArrView _).n := by
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (Storage.find_ne_none_total st propsR rfl)
  exact ⟨w, hw, Storage.obs_len_ref_some hw⟩

theorem len_frame {q : PrimTy} {st' : Sto} {r : SRef DocsBallot (.prim q)}
    {v : SVal (.prim q)} (h : st.save r v = some st')
    (hd : Theory.diverges r.labels (propsR.labels ++ [Theory.lengthSeg]) = true) :
    len st' = len st := by
  obtain ⟨w, hw, hn⟩ := props_find st
  obtain ⟨w', hw', hn'⟩ := props_find st'
  have e := Storage.len_save_frame hd h
  simp only [Storage.len, hw, hw', Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at e
  have e' := congrArg Subtype.val e
  simp only [lenU] at e'
  omega

end Array

section Labels
variable {f : Name} {q : PrimTy} (k : Word)

theorem voter_labels (h : DocsBallot.fieldType
    "Voter{weight:uint;voted:bool;delegate:address;vote:uint}" f = some (.prim q)) :
    ((voterR k).field h).labels = [.root "voters", .key ⟨.uint, k⟩, .field f] := by
  simp only [SRef.labels, SRef.field, SRef.index, SRef.append, SRef.ofRoot, Path.index_map,
    Path.append_nil, Path.append_key, Path.labels_key, Path.labels_field, Path.labels_nil]

theorem prop_labels
    (h : DocsBallot.fieldType "Proposal{name:uint;voteCount:uint}" f = some (.prim q)) :
    ((propsR.index (.arr .dyn) k).field h).labels = [.root "proposals", .idx k, .field f] := by
  simp only [SRef.labels, SRef.field, SRef.index, SRef.append, SRef.ofRoot, Path.index_dyn,
    Path.append_nil, Path.append_at, Path.labels_at, Path.labels_field, Path.labels_nil]
end Labels

/-- `Theory.diverges` of two references of the ballot, by their labels. -/
macro "apart" : tactic => `(tactic| (
  simp only [voter_labels, prop_labels, CloseS.labels_ofRoot]
  simp [Theory.diverges, Theory.lengthSeg, *]))

/-- A total specification from one dichotomy on the run: `requires` fails and it reverts,
or `requires` holds and it returns with `ensures` and the frame. -/
theorem total_of_run {ps Γf : Ctx} {body : Prog DocsBallot ([] ++ ps) Γf} {req : Fml DocsBallot ps}
    {ens frame : Fml DocsBallot (Olds ++ ps)} {Γ Γ' : Ctx} {ret : CallRet Γ [] Γ'}
    (h : ∀ σ : State DocsBallot ps,
      (¬ holds σ req ∧ Prog.run (ret.enterT σ).st body = .error .revert) ∨
      (holds σ req ∧ ∃ st o, Prog.run (ret.enterT σ).st body = .ok o ∧
        o.st.drop body.ext = σ.withStorage st ∧
        holds ((σ.withStorage st).withOlds [] σ.net σ.storage) ens ∧
        holds ((σ.withStorage st).withOlds [] σ.net σ.storage) frame)) :
    TotalSpec ret body req ens frame := by
  refine ⟨fun σ hq => ?_, fun σ hq => ?_⟩
  · obtain ⟨hn, -⟩ | ⟨-, st, o, hr, hd, he, hf⟩ := h σ
    · exact absurd hq hn
    · rw [hr]
      refine ⟨?_, nofun⟩
      show holds (State.withOlds [] σ.net σ.storage (o.st.drop body.ext)) (.and ens frame)
      rw [hd]
      exact ⟨he, hf⟩
  · obtain ⟨-, hr⟩ | ⟨hq', -⟩ := h σ
    · exact ⟨_, hr, .inl rfl⟩
    · exact absurd hq' hq

/-! ## `giveRightToVote` -/

/-- `voters[i].f`. -/
abbrev voterL {Γ : Ctx} {f : Name} {q : PrimTy} (i : Idx Γ (.val .uint))
    (h : DocsBallot.fieldType
      "Voter{weight:uint;voted:bool;delegate:address;vote:uint}" f = some (.prim q)) :
    Loc DocsBallot Γ (.prim q) :=
  .field (.loc (.index .map (.loc (.root "voters" rfl)) (.simple (.local i)))) f h

/-- `giveRightToVote` reverts where `giveReq` fails; where it holds it returns, having
saved 1 as the voter's weight and nothing else. -/
theorem give_run (σ : State DocsBallot [.val .uint]) :
    (¬ holds σ giveReq ∧ Prog.run (Γ := [.val .uint]) σ giveBody = .error .revert) ∨
    (holds σ giveReq ∧ ∃ st o,
      σ.storage.save (weightR σ.env.1) (.prim ⟨1, by decide⟩) = some st ∧
      Prog.run (Γ := [.val .uint]) σ giveBody = .ok o ∧ o.st = σ.withStorage st) := by
  obtain ⟨st, hs⟩ := save_total σ.storage (weightR σ.env.1) ⟨1, by decide⟩ (voter_total ..)
  have hreq : holds σ giveReq ↔ some σ.tx.msgSender = some (rd σ.storage chairR) ∧
      some (rd σ.storage (votedR σ.env.1)) = some false ∧
      some (rd σ.storage (weightR σ.env.1)) = some ⟨0, by decide⟩ := Iff.rfl
  have r1 := require_run (eq_ok (h1 := rfl) (h2 := rfl) (c := .simple (.env .msgSender rfl))
    (σ := σ) rfl (read_ok (l := .root "chairperson" rfl) rfl
      (Storage.find_ne_none_total σ.storage _ rfl)))
  have r2 := require_run (not_ok (h1 := rfl) (h2 := rfl) (read_ok (σ := σ)
    (l := voterL .here (f := "voted") rfl) (r := votedR σ.env.1) rfl
    (Storage.find_ne_none_total _ _ (voter_total ..))))
  have r3 := require_run (eq_ok (h1 := rfl) (h2 := rfl) (d := .simple (.lit 0 rfl))
    (read_ok (σ := σ) (l := voterL .here (f := "weight") rfl) (r := weightR σ.env.1) rfl
      (Storage.find_ne_none_total _ _ (voter_total ..))) rfl)
  have r4 := assign_run (σ := σ) (e := .simple (.lit 1 rfl)) (v := ⟨1, by decide⟩) rfl
    (l := voterL .here (f := "weight") rfl) rfl hs
  rw [hreq]
  by_cases e1 : σ.tx.msgSender = rd σ.storage chairR
  · rw [if_pos (by exact decide_eq_true (congrArg Subtype.val e1))] at r1
    cases e2 : rd σ.storage (votedR σ.env.1) with
    | true =>
      rw [e2] at r2
      exact .inl ⟨fun h => (nomatch h.2.1), step r1 (run_cons_error r2)⟩
    | false =>
      rw [e2] at r2
      by_cases e3 : rd σ.storage (weightR σ.env.1) = ⟨0, by decide⟩
      · rw [if_pos (by exact decide_eq_true (congrArg Subtype.val e3))] at r3
        exact .inr ⟨⟨congrArg _ e1, rfl, congrArg _ e3⟩, st,
          ⟨σ.withStorage st, List.prefix_refl _⟩, hs,
          step r1 (step r2 (step r3 (Prog.run_cons_ok r4))), rfl⟩
      · rw [if_neg (by simpa using fun h => e3 (Subtype.ext h))] at r3
        exact .inl ⟨fun h => e3 (Option.some.inj h.2.2),
          step r1 (step r2 (run_cons_error r3))⟩
  · rw [if_neg (by simpa using fun h => e1 (Subtype.ext h))] at r1
    exact .inl ⟨fun h => e1 (Option.some.inj h.1), run_cons_error r1⟩

/-- **`giveRightToVote(voter)`** returns where `giveReq` holds, with the voter's weight 1
and everything else kept, and reverts otherwise:
`require(msg.sender == chairperson); require(!voters[voter].voted);
require(voters[voter].weight == 0); voters[voter].weight = 1;`. -/
theorem give_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) giveBody giveReq giveEns giveFrame := by
  refine total_of_run fun σ => (give_run σ).imp id
    fun ⟨hq, st, o, hs, hr, hd⟩ => ⟨hq, st, o, hr, hd, congrArg some (rd_same hs), ?_⟩
  have f {q} (r : SRef DocsBallot (.prim q))
      (h : Theory.diverges (weightR σ.env.1).labels r.labels = true) :=
    congrArg some (rd_frame hs r h)
  refine ⟨f (votedR _) (by apart), f (delegateR _) (by apart), f (voteR _) (by apart),
    fun k hk => ?_, fun k => ⟨f (nameR k) (by apart), f (countR k) (by apart)⟩,
    congrArg lenW (len_frame hs (by apart)), f chairR (by apart)⟩
  have hk' : σ.env.1 ≠ k := fun e => hk (congrArg some e.symm)
  exact ⟨f (weightR k) (by apart), f (votedR k) (by apart), f (delegateR k) (by apart),
    f (voteR k) (by apart)⟩

/-- `type(uint256).max` as the formulas write it. -/
abbrev maxW : Word :=
  ⟨115792089237316195423570985008687907853269984665640564039457584007913129639935, by decide⟩

/-- What holds of the snapshots holds past `snapOld`. -/
theorem snap_upd {Δ : Ctx} {X : Fml DocsBallot (Olds ++ Δ)} {σ : State DocsBallot Δ}
    (h : holds σ.snap X) : holds σ (.upd .box snapOld X) :=
  (Upd.afterT_lands_iff (U := snapOld) (g := σ.globG) (τ := σ.snap)
    ⟨rfl, rfl, fun i => match i with
    | .here => rfl
    | .there .here => rfl
    | .there (.there _) => rfl⟩ .box _).2 h

/-- `giveRightToVote(a)` by the chairperson, for a voter who has not voted and has weight
0, returns and leaves the preconditions of a vote by `a` for `p`: the bounds of `voteReq`
for weight 1 are carried across the call by the frame. -/
theorem right_given : ⊨ᶠ dl!{
    msg.sender == chairperson && voters[a].voted == false && voters[a].weight == 0 &&
      p < proposals.length &&
      1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 -
        proposals[p].voteCount →
    ⟨ giveRightToVote(a); ⟩ (voters[a].weight != 0 && voters[a].voted == false &&
      p < proposals.length && voters[a].weight <=
        115792089237316195423570985008687907853269984665640564039457584007913129639935 -
          proposals[p].voteCount) } := by
  total_contract .nonpayable give_total
  case pre => exact fun _ _ _ h => (holds_modal_iff ..).2 ⟨⟨h.1, h.2.1, h.2.2.1⟩, nofun⟩
  case post =>
    intro σ p a h
    refine (holds_modal_iff ..).2 ⟨snap_upd fun st nt sb he =>
      (holds_modal_iff ..).2 ⟨?_, nofun⟩, nofun⟩
    obtain ⟨-, h2, -, h4, h5⟩ := h
    have hw : some (rd st (weightR a)) = some ⟨1, by decide⟩ := he.1
    have hv : some (rd st (votedR a)) = some (rd σ.storage (votedR a)) := he.2.1
    have hc : rd st (countR p) = rd σ.storage (countR p) := Option.some.inj (he.2.2.2.2.2.1 p).2
    have hl : lenW (len st) = lenW (len σ.storage) := he.2.2.2.2.2.2.1
    have h4 : binopT .lt (p := .uint) rfl p (lenW (len σ.storage)) = some true := h4
    have h5 : binopT .le (p := .uint) rfl ⟨1, by decide⟩
      (binopT .sub (p := .uint) rfl maxW (some (rd σ.storage (countR p)))) =
        some true := h5
    rw [← hl] at h4
    rw [← hc] at h5
    have hw := Option.some.inj hw
    rw [← hw] at h5
    exact ⟨fun e => absurd (congrArg Subtype.val (hw.symm.trans (Option.some.inj e)))
      (by decide), hv.trans h2, h4, h5⟩

end Semantic

/-- The results, for one pin. -/
def results := And.intro @give_total @right_given
/--
info: 'Solidity.Examples.TotalSpecs.DocsBallot.results' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms results

section Semantic

/-! ## `vote` -/

def voteCall : Fml DocsBallot [] := dl!{ [ vote(p); ] true }

/-- `vote(proposal)` returns iff the caller has a nonzero weight and has not voted, the
proposal is within the array, and tally + weight is within `uint`. The last is written
`weight <= type(uint256).max - tally`, which cannot itself overflow. -/
abbrev voteReq : Fml DocsBallot [.val .uint] := cdlIn![uint se1]{
  voters[msg.sender].weight != 0 ∧ voters[msg.sender].voted == false ∧
    se1 < proposals.length ∧
    voters[msg.sender].weight <=
      115792089237316195423570985008687907853269984665640564039457584007913129639935 -
        proposals[se1].voteCount }

/-- The caller is marked as having voted for `proposal`, whose tally grew by its weight. -/
abbrev voteEns : Fml DocsBallot (Olds ++ [.val .uint]) := cdlIn![uint se1, old, oldNet]{
  find(storage, voters[msg.sender].voted) = true ∧
  find(storage, voters[msg.sender].vote) = se1 ∧
  find(storage, proposals[se1].voteCount) =
    find(old, proposals[se1].voteCount) + find(old, voters[msg.sender].weight) }

/-- What `vote` keeps: the caller's weight and delegate, every other voter, every other
tally, every name, the number of proposals, and the chairperson. -/
abbrev voteFrame : Fml DocsBallot (Olds ++ [.val .uint]) := cdlIn![uint se1, old, oldNet]{
  find(storage, voters[msg.sender].weight) = find(old, voters[msg.sender].weight) ∧
  find(storage, voters[msg.sender].delegate) = find(old, voters[msg.sender].delegate) ∧
  (∀ uint k; (k != msg.sender →
    find(storage, voters[k].weight) = find(old, voters[k].weight) ∧
    find(storage, voters[k].voted) = find(old, voters[k].voted) ∧
    find(storage, voters[k].delegate) = find(old, voters[k].delegate) ∧
    find(storage, voters[k].vote) = find(old, voters[k].vote))) ∧
  (∀ uint k; (k != se1 →
    find(storage, proposals[k].voteCount) = find(old, proposals[k].voteCount))) ∧
  (∀ uint k; find(storage, proposals[k].name) = find(old, proposals[k].name)) ∧
  find(storage, proposals.length) = find(old, proposals.length) ∧
  find(storage, chairperson) = find(old, chairperson) }

/-- The body as the call runs it. -/
abbrev voteBody := call_part% 2 voteCall

section Array
variable {st : Sto} {i : Word}

theorem check_in (h : i.1 < len st) : st.checkIndex propsR (.arr .dyn) i = some () := by
  obtain ⟨w, hw, hn⟩ := props_find st
  simp only [Storage.checkIndex, hw, Option.bind_eq_bind, Option.bind_some]
  have := PrimTy.uint_nonneg i
  exact if_pos (by omega)

theorem check_out (h : ¬ i.1 < len st) : st.checkIndex propsR (.arr .dyn) i = none := by
  obtain ⟨w, hw, hn⟩ := props_find st
  simp only [Storage.checkIndex, hw, Option.bind_eq_bind, Option.bind_some]
  have := PrimTy.uint_nonneg i
  exact if_neg (by omega)

/-- A tally within the array can be read. -/
theorem count_find (h : i.1 < len st) : st.find (countR i) = some (.prim (rd st (countR i))) := by
  refine find_rd ?_
  have hh := Decide.has_below st propsR (PrimTy.uint_nonneg i) h
  rw [Storage.obs_has_ref, SVal.obs_has, ← SVal.find_eq_findM] at hh
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hh
  have hw' : st.find (propsR.append (.at i .nil)) = some w := hw
  simp only [SRef.field, SRef.index, Path.index_dyn]
  rw [Storage.find_append, hw', Option.bind_some, SVal.find_eq_findM]
  exact SVal.findM_total _ _ rfl

end Array

/-- `voteReq` over the reads, its two bounds on integers. -/
theorem voteReq_iff (σ : State DocsBallot [.val .uint]) : holds σ voteReq ↔
    (rd σ.storage (weightR σ.tx.msgSender)).1 ≠ 0 ∧
      rd σ.storage (votedR σ.tx.msgSender) = false ∧ σ.env.1.1 < len σ.storage ∧
      (rd σ.storage (countR σ.env.1)).1 + (rd σ.storage (weightR σ.tx.msgSender)).1 <
        2 ^ 256 := by
  have h : holds σ voteReq ↔
      ¬ some (rd σ.storage (weightR σ.tx.msgSender)) = some ⟨0, by decide⟩ ∧
      some (rd σ.storage (votedR σ.tx.msgSender)) = some false ∧
      binopT .lt (p := .uint) rfl σ.env.1 (lenW (len σ.storage)) = some true ∧
      binopT .le (p := .uint) rfl (rd σ.storage (weightR σ.tx.msgSender))
        (binopT .sub (p := .uint) rfl maxW (some (rd σ.storage (countR σ.env.1)))) =
          some true := Iff.rfl
  have hl : len σ.storage < 2 ^ 256 := Decide.obs_len_lt ..
  rw [h]
  generalize rd σ.storage (weightR σ.tx.msgSender) = w
  generalize rd σ.storage (countR σ.env.1) = c
  have c0 := PrimTy.uint_nonneg c
  have c1 := Decide.uint_lt c
  refine and_congr (not_congr ⟨fun h => congrArg Subtype.val (Option.some.inj h),
    fun h => congrArg some (Subtype.ext h)⟩)
    (and_congr ⟨Option.some.inj, congrArg some⟩ (and_congr ?_ ?_))
  · simp only [lenW, dif_pos hl]
    show some (decide (σ.env.1.1 < (len σ.storage : Int))) = some true ↔ _
    simp only [Option.some.injEq, decide_eq_true_eq]
  · have hr : PrimTy.uint.inRange (maxW.1 - c.1) = true := by
      simp only [PrimTy.inRange, decide_eq_true_eq]; omega
    have hs : binopT .sub (p := .uint) rfl maxW (some c) = some ⟨_, hr⟩ := dif_pos hr
    rw [hs]
    show some (decide (w.1 ≤ _)) = some true ↔ _
    simp only [Option.some.injEq, decide_eq_true_eq]
    omega

theorem ne_ok {Γ : Ctx} {σ : State DocsBallot Γ} {c d : Val DocsBallot Γ .uint} {h1 h2}
    {x y : Word} (hc : c.evalT σ = .ok x) (hd : d.evalT σ = .ok y) :
    (Val.binop .neB h1 h2 c d).evalT σ =
      .ok (show PrimTy.bool.Denote from !decide (x.1 = y.1)) := by
  simp only [Val.evalT, hc, hd]; rfl

section Add
variable {Γ : Ctx} {τ : State DocsBallot Γ} {i j : Idx Γ (.val .uint)}

/-- `proposals[i].voteCount`. -/
abbrev tallyL (i : Idx Γ (.val .uint)) : Loc DocsBallot Γ (.prim .uint) :=
  .field (.loc (.index (.arr .dyn) (.loc (.root "proposals" rfl)) (.simple (.local i))))
    "voteCount" rfl

/-- `proposals[i].voteCount += j;`. -/
abbrev addStmt (i j : Idx Γ (.val .uint)) : Stmt DocsBallot Γ Γ :=
  .opAssign .add rfl rfl (.field (.loc (.index (.arr .dyn) (.loc (.root "proposals" rfl))
    (.simple (.local i)))) "voteCount" rfl) (.simple (.local j))

abbrev tally (τ : State DocsBallot Γ) (i : Idx Γ (.val .uint)) : Word :=
  rd τ.storage (countR (TEnv.get i τ.env))

theorem add_run : (addStmt i j).run τ =
    ((TRes.ofOpt (τ.storage.checkIndex propsR (.arr .dyn) (TEnv.get i τ.env)) >>= fun _ =>
      .ok (countR (TEnv.get i τ.env))) >>= fun r => opStoreT τ .add r (TEnv.get j τ.env)) := by
  show ((tallyL i).resolveT τ >>= fun r => opStoreT τ .add r (TEnv.get j τ.env)) = _
  refine congrArg (· >>= _) ?_
  cases h : τ.storage.checkIndex propsR (.arr .dyn) (TEnv.get i τ.env)
  all_goals
    show ((TRes.ofOpt (τ.storage.checkIndex propsR (.arr .dyn) (TEnv.get i τ.env)) >>= _ :
      TRes _) >>= _ : TRes _) = _
    rw [h]; rfl

/-- Outside the array the tally's update reverts. -/
theorem add_out (h : ¬ (TEnv.get i τ.env : Word).1 < len τ.storage) :
    (addStmt i j).run τ = .error .revert := by
  rw [add_run, check_out h]; rfl

/-- Where the sum overflows the tally's update reverts. -/
theorem add_over (h : (TEnv.get i τ.env : Word).1 < len τ.storage)
    (ho : ¬ (tally τ i).1 + (TEnv.get j τ.env : Word).1 < 2 ^ 256) :
    (addStmt i j).run τ = .error .revert := by
  rw [add_run, check_in h]
  show opStoreT τ .add _ _ = _
  unfold opStoreT
  rw [count_find h]
  have hc : compoundT .add .uint (tally τ i).1 (TEnv.get j τ.env : Word).1 = none :=
    dif_neg (by simp only [PrimTy.inRange, decide_eq_true_eq]; omega)
  show (TRes.ofOpt (compoundT .add .uint (tally τ i).1 (TEnv.get j τ.env : Word).1) >>= _ :
    TRes _) = _
  rw [hc]; rfl

/-- Otherwise it saves the sum. -/
theorem add_in (h : (TEnv.get i τ.env : Word).1 < len τ.storage)
    (ho : (tally τ i).1 + (TEnv.get j τ.env : Word).1 < 2 ^ 256) :
    ∃ n st, n.1 = (tally τ i).1 + (TEnv.get j τ.env : Word).1 ∧
      τ.storage.save (countR (TEnv.get i τ.env)) (.prim n) = some st ∧
      (addStmt i j).run τ = .ok ⟨τ.withStorage st, List.prefix_refl _⟩ := by
  have hr : PrimTy.uint.inRange ((tally τ i).1 + (TEnv.get j τ.env : Word).1) = true := by
    have := PrimTy.uint_nonneg (tally τ i)
    have := PrimTy.uint_nonneg (TEnv.get j τ.env)
    simp only [PrimTy.inRange, decide_eq_true_eq]; omega
  have hf := count_find h
  obtain ⟨st, hs⟩ := Option.isSome_iff_exists.1 ((Decide.Storage.save_isSome τ.storage
    (countR (TEnv.get i τ.env)) (.prim ⟨_, hr⟩)).trans (by rw [hf]; rfl))
  refine ⟨⟨_, hr⟩, st, rfl, hs, ?_⟩
  rw [add_run, check_in h]
  show opStoreT τ .add _ _ = _
  unfold opStoreT
  rw [hf]
  have hc : compoundT .add .uint (tally τ i).1 (TEnv.get j τ.env : Word).1 = some ⟨_, hr⟩ :=
    dif_pos hr
  show (TRes.ofOpt (compoundT .add .uint (tally τ i).1 (TEnv.get j τ.env : Word).1) >>= _ :
    TRes _) = _
  rw [hc]
  show (TRes.ofOpt (τ.storage.save _ _) >>= _ : TRes _) = _
  rw [hs]; rfl
end Add

/-- What a returning `vote(p)` by `a` leaves: three saves, the last the new tally `n`. -/
def Voted (a p : Word) (st st' : Sto) : Prop :=
  ∃ s1 s2 n, st.save (votedR a) (.prim true) = some s1 ∧
    s1.save (voteR a) (.prim p) = some s2 ∧
    s2.save (countR p) (.prim n) = some st' ∧
    n.1 = (rd st (countR p)).1 + (rd st (weightR a)).1

namespace Voted
variable {a p : Word} {st st' : Sto} {f : Name} {q : PrimTy}

/-- Every voter field but the caller's `voted` and `vote` is kept. -/
theorem voter (h : Voted a p st st') (k : Word)
    (hf : DocsBallot.fieldType
      "Voter{weight:uint;voted:bool;delegate:address;vote:uint}" f = some (.prim q))
    (hk : k ≠ a ∨ f ≠ "voted" ∧ f ≠ "vote") :
    rd st' ((voterR k).field hf) = rd st ((voterR k).field hf) := by
  obtain ⟨s1, s2, n, h1, h2, h3, -⟩ := h
  have hk' : ¬ a = k ∨ ¬ "voted" = f ∧ ¬ "vote" = f :=
    hk.imp Ne.symm (And.imp Ne.symm Ne.symm)
  refine (rd_frame h3 _ ?_).trans ((rd_frame h2 _ ?_).trans (rd_frame h1 _ ?_)) <;>
    simp only [voter_labels, prop_labels]
  · rfl
  all_goals rcases hk' with hk | ⟨hv, hw⟩ <;> simp [Theory.diverges, *]

/-- Every proposal field but the tally of `p` is kept. -/
theorem proposal (h : Voted a p st st') (k : Word)
    (hf : DocsBallot.fieldType "Proposal{name:uint;voteCount:uint}" f = some (.prim q))
    (hk : k ≠ p ∨ f ≠ "voteCount") : rd st' ((propsR.index (.arr .dyn) k).field hf) =
      rd st ((propsR.index (.arr .dyn) k).field hf) := by
  obtain ⟨s1, s2, n, h1, h2, h3, -⟩ := h
  have hk' : ¬ p = k ∨ ¬ "voteCount" = f := hk.imp Ne.symm Ne.symm
  refine (rd_frame h3 _ ?_).trans ((rd_frame h2 _ ?_).trans (rd_frame h1 _ ?_)) <;>
    simp only [voter_labels, prop_labels]
  · rcases hk' with hk | hk <;> simp [Theory.diverges, *]
  all_goals rfl
end Voted

/-- `vote` reverts where `voteReq` fails; where it holds it returns with `Voted`. The two
bounds are checked after the caller's `voted` and `vote` were written; in this model a
reverting run leaves no state. -/
theorem vote_run (σ : State DocsBallot [.val .uint]) :
    (¬ holds σ voteReq ∧ Prog.run (Γ := [.val .uint]) σ voteBody = .error .revert) ∨
    (holds σ voteReq ∧ ∃ st' o, Voted σ.tx.msgSender σ.env.1 σ.storage st' ∧
      Prog.run (Γ := [.val .uint]) σ voteBody = .ok o ∧
      o.st.drop voteBody.ext = σ.withStorage st') := by
  let a := σ.tx.msgSender
  let p := σ.env.1
  let τ : State DocsBallot [.alias (.struct
      "Voter{weight:uint;voted:bool;delegate:address;vote:uint}"), .val .uint] :=
    σ.push (t := .alias _) (some (voterR a))
  obtain ⟨s1, h1⟩ := save_total σ.storage (votedR a) true (voter_total ..)
  obtain ⟨s2, h2⟩ := save_total s1 (voteR a) p (voter_total ..)
  have r0 : Stmt.run σ (.declStorage _ (.fresh "sp" 2) (some (.path (.loc (.index .map
      (.loc (.root "voters" rfl)) (.simple (.env .msgSender rfl))))))) =
      .ok ⟨τ, List.prefix_refl _⟩ := rfl
  have r1 := require_run (ne_ok (h1 := rfl) (h2 := rfl) (d := .simple (.lit 0 rfl))
    (read_ok (σ := τ) (l := .field (.alias .here) "weight" rfl) (r := weightR a) rfl
    (Storage.find_ne_none_total _ _ (voter_total ..))) rfl)
  have r2 := require_run (not_ok (h1 := rfl) (h2 := rfl) (read_ok (σ := τ)
    (l := .field (.alias .here) "voted" rfl) (r := votedR a) rfl
    (Storage.find_ne_none_total _ _ (voter_total ..))))
  have r3 := assign_run (σ := τ) (e := .simple (.bool true)) (v := true) rfl
    (l := .field (.alias .here) "voted" rfl) rfl h1
  have r4 := assign_run (σ := τ.withStorage s1) (e := .simple (.local (.there .here))) (v := p) rfl
    (l := .field (.alias .here) "vote" rfl) rfl h2
  have r5 : Stmt.run (τ.withStorage s2) (.declLocal .uint (.fresh "se" 3)
      (some (.read (.field (.alias .here) "weight" rfl)))) =
      .ok ⟨(τ.withStorage s2).push (t := .val .uint) (rd s2 (weightR a)),
        List.prefix_refl _⟩ := by
    have h := read_ok (σ := τ.withStorage s2) (l := .field (.alias .here) "weight" rfl)
      (r := weightR a) rfl (Storage.find_ne_none_total _ _ (voter_total ..))
    show TRun.declLocal .uint (some _) _ = _
    simp only [TRun.declLocal, h]; rfl
  have fw : rd s2 (weightR a) = rd σ.storage (weightR a) :=
    (rd_frame h2 _ (by apart)).trans (rd_frame h1 _ (by apart))
  have fc : rd s2 (countR p) = rd σ.storage (countR p) :=
    (rd_frame h2 _ (by apart)).trans (rd_frame h1 _ (by apart))
  have fl : len s2 = len σ.storage := (len_frame h2 (by apart)).trans (len_frame h1 (by apart))
  rw [fw] at r5
  let ρ := (τ.withStorage s2).push (t := .val .uint) (rd σ.storage (weightR a))
  rw [voteReq_iff]
  by_cases e1 : (rd σ.storage (weightR a)).1 = 0
  · rw [if_neg (by simpa using e1)] at r1
    exact .inl ⟨fun h => h.1 e1, step r0 (run_cons_error r1)⟩
  rw [if_pos (by simpa using e1)] at r1
  cases e2 : rd σ.storage (votedR a) with
  | true =>
    rw [show rd τ.storage (votedR a) = true from e2] at r2
    exact .inl ⟨fun h => (nomatch h.2.1), step r0 (step r1 (run_cons_error r2))⟩
  | false =>
    rw [show rd τ.storage (votedR a) = false from e2] at r2
    have go {r} (h : Prog.run ρ (.cons (addStmt (.there (.there .here)) .here) .nil) = r) :=
      step r0 (step r1 (step r2 (step r3 (step r4 (step r5 h)))))
    rw [← fl, ← fc]
    by_cases e3 : p.1 < len s2
    · by_cases e4 : (rd s2 (countR p)).1 + (rd σ.storage (weightR a)).1 < 2 ^ 256
      · obtain ⟨n, st, hn, hs, hr⟩ :=
          add_in (τ := ρ) (i := .there (.there .here)) (j := .here) e3 e4
        exact .inr ⟨⟨e1, rfl, e3, e4⟩, st, _, ⟨s1, s2, n, h1, h2, hs, hn.trans
          (congrArg (fun x : Word => x.1 + (rd σ.storage (weightR a)).1) fc)⟩,
          go (Prog.run_cons_ok hr), rfl⟩
      · exact .inl ⟨fun h => e4 h.2.2.2, go (run_cons_error (add_over e3 e4))⟩
    · exact .inl ⟨fun h => e3 h.2.2.1, go (run_cons_error (add_out e3))⟩

/-- **`vote(proposal)`** returns where `voteReq` holds, with the caller marked, its choice
recorded and its weight added to the tally, and everything else kept, and reverts
otherwise: `Voter storage sender = voters[msg.sender]; require(sender.weight != 0);
require(!sender.voted); sender.voted = true; sender.vote = proposal;
uint w = sender.weight; proposals[proposal].voteCount += w;`. -/
theorem vote_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) voteBody voteReq voteEns voteFrame := by
  refine total_of_run fun σ => (vote_run σ).imp id
    fun ⟨hq, st, o, hv, hr, hd⟩ => ⟨hq, st, o, hr, hd, ?_, ?_⟩
  · obtain ⟨s1, s2, n, h1, h2, h3, hn⟩ := hv
    have hr := hn ▸ n.2
    have ha : binopT .add (p := .uint) rfl (rd σ.storage (countR σ.env.1))
        (some (rd σ.storage (weightR σ.tx.msgSender))) = some ⟨_, hr⟩ := dif_pos hr
    exact ⟨congrArg some ((rd_frame h3 (votedR _) (by apart)).trans
        ((rd_frame h2 _ (by apart)).trans (rd_same h1))),
      congrArg some ((rd_frame h3 (voteR _) (by apart)).trans (rd_same h2)),
      (congrArg some ((rd_same h3).trans (Subtype.ext hn))).trans ha.symm⟩
  · have hl : len st = len σ.storage := by
      obtain ⟨s1, s2, n, h1, h2, h3, -⟩ := hv
      exact (len_frame h3 (by apart)).trans
        ((len_frame h2 (by apart)).trans (len_frame h1 (by apart)))
    have hc : rd st chairR = rd σ.storage chairR := by
      obtain ⟨s1, s2, n, h1, h2, h3, -⟩ := hv
      exact (rd_frame h3 _ (by apart)).trans
        ((rd_frame h2 _ (by apart)).trans (rd_frame h1 _ (by apart)))
    refine ⟨congrArg some (hv.voter _ rfl (.inr (by decide))),
      congrArg some (hv.voter _ rfl (.inr (by decide))), fun k hk => ?_,
      fun k hk => congrArg some (hv.proposal k rfl (.inl fun e => hk (congrArg some e))),
      fun k => congrArg some (hv.proposal k rfl (.inr (by decide))), congrArg lenW hl,
      congrArg some hc⟩
    have hk' : k ≠ σ.tx.msgSender := fun e => hk (congrArg some e)
    exact ⟨congrArg some (hv.voter k rfl (.inl hk')), congrArg some (hv.voter k rfl (.inl hk')),
      congrArg some (hv.voter k rfl (.inl hk')), congrArg some (hv.voter k rfl (.inl hk'))⟩

/-- The part of `vote_total` the box needs for a second vote: a returning `vote` found the
caller unmarked. `useTotalBoxC` hands on `ensures` and the frame, not `requires`. -/
theorem vote_unmarked {Γ : Ctx} : TotalSpec (CallRet.none (Γ := Γ)) voteBody voteReq
    cdlIn![uint se1, old, oldNet]{ find(old, voters[msg.sender].voted) = false } .tt :=
  total_of_run fun σ => (vote_run σ).imp id
    fun ⟨hq, st, o, _, hr, hd⟩ => ⟨hq, st, o, hr, hd, hq.2.1, trivial⟩

end Semantic

/-! ## Uses of both, through `total_contract` -/

/-- Under `voteReq`, `vote(p)` returns and records the caller's vote. The local `a` is
unused here; `new_voter_votes` runs both functions over `p` and `a`. -/
theorem can_vote : ⊨ᶠ dl!{ ∀ uint p; ∀ uint a; (
    voters[msg.sender].weight != 0 && voters[msg.sender].voted == false &&
      p < proposals.length && voters[msg.sender].weight <=
        115792089237316195423570985008687907853269984665640564039457584007913129639935 -
          proposals[p].voteCount →
    ⟨ vote(p); ⟩ (voters[msg.sender].voted == true && voters[msg.sender].vote == p)) } := by
  total_contract .nonpayable vote_total
  case pre => exact fun _ _ _ h => (holds_modal_iff ..).2 ⟨h, nofun⟩
  case post => sol_symex; sol_close

/-- `giveRightToVote(a);` over the locals `a` and `p`. -/
def giveStmt : Stmt DocsBallot [.val .uint, .val .uint] [.val .uint, .val .uint] :=
  .call "giveRightToVote" (call_part% 0 (cdlIn![uint p, uint a]{
    [ giveRightToVote(a); ] true } : Fml DocsBallot [.val .uint, .val .uint])) .none giveBody

/-- `vote(p);` over the locals `a` and `p`. -/
def voteStmt : Stmt DocsBallot [.val .uint, .val .uint] [.val .uint, .val .uint] :=
  .call "vote" (call_part% 0 (cdlIn![uint p, uint a]{
    [ vote(p); ] true } : Fml DocsBallot [.val .uint, .val .uint])) .none voteBody

/-- A call returns where its body does. -/
theorem call_returns {Γ Γf : Ctx} {f : Name} {args : Args DocsBallot Γ [.val .uint]}
    {body : Prog DocsBallot ([] ++ [.val .uint]) Γf} {σ : State DocsBallot Γ}
    {a : TEnv DocsBallot σ.H [.val .uint]} (ha : args.evalT σ = .ok a)
    {o} (hr : Prog.run (σ.withEnv a) body = .ok o) :
    ∃ τ, Prog.runSt σ (.cons (.call f args .none body) .nil) = .ok τ := by
  have hs : ∃ o, Stmt.run σ (.call f args .none body) = .ok o := by
    unfold Stmt.run
    show ∃ o, TRun.call args .none (rs := []) body.ext body.runR σ = .ok o
    unfold TRun.call
    rw [ha]
    show ∃ o', (Prog.run (σ.withEnv a) body).bind _ = .ok o'
    rw [hr]
    exact ⟨_, rfl⟩
  obtain ⟨o, hs⟩ := hs
  exact ⟨_, congrArg (Except.map _) (Prog.run_cons_ok hs)⟩

/-- `msg.sender` may give `a` the right to vote, and `a` may then vote for `p`: the bounds
are those of `voteReq` for weight 1. -/
abbrev newVoterReq : Fml DocsBallot [.val .uint, .val .uint] := cdlIn![uint p, uint a]{
  msg.sender == chairperson ∧ voters[a].voted == false ∧ voters[a].weight == 0 ∧
    p < proposals.length ∧
    1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 -
      proposals[p].voteCount }

/-- **A voter who was just given the right can vote**: the chairperson's
`giveRightToVote(a);` returns in `τ`, and from `τ` with `a` as the sender `vote(p);` returns
with the vote recorded. A formula has no change of `msg.sender`, so the second
transaction's sender is set in the state. -/
theorem new_voter_votes (σ : State DocsBallot [.val .uint, .val .uint])
    (h : holds σ newVoterReq) :
    ∃ τ, Prog.runSt σ (.cons giveStmt .nil) = .ok τ ∧
      ∃ τ', Prog.runSt { τ with tx := { τ.tx with msgSender := τ.env.1 } }
          (.cons voteStmt .nil) = .ok τ' ∧
        holds τ' cdlIn![uint p, uint a]{
          voters[msg.sender].voted == true ∧ voters[msg.sender].vote == p } := by
  have hg := (holds_modal_iff ..).1 (right_given σ.glob σ.env.2.1 σ.env.1 h)
  have hg : Modality.diamond.afterRunTR _
      (Except.bind (Prog.runSt σ (.cons giveStmt .nil)) _) := hg
  obtain ⟨hn, -⟩ | ⟨-, _, o, -, hr, -⟩ :=
    give_run (σ.withEnv (Δ := [.val .uint]) (σ.env.1, ()))
  · exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ hn
  obtain ⟨τ, hr⟩ : ∃ τ, Prog.runSt σ (.cons giveStmt .nil) = .ok τ := call_returns rfl hr
  rw [hr] at hg
  refine ⟨τ, hr, ?_⟩
  let ρ : State DocsBallot [.val .uint, .val .uint] :=
    { τ with tx := { τ.tx with msgSender := τ.env.1 } }
  have hv := (holds_modal_iff ..).1 (can_vote ρ.glob ρ.env.2.1 ρ.env.1 hg.1)
  have hv : Modality.diamond.afterRunTR _
      (Except.bind (Prog.runSt ρ (.cons voteStmt .nil)) _) := hv
  obtain ⟨hn, -⟩ | ⟨-, _, o, -, hr, -⟩ :=
    vote_run (ρ.withEnv (Δ := [.val .uint]) (ρ.env.2.1, ()))
  · exact absurd hg.1 hn
  obtain ⟨τ', hr⟩ : ∃ τ', Prog.runSt ρ (.cons voteStmt .nil) = .ok τ' := call_returns rfl hr
  rw [hr] at hv
  exact ⟨τ', hr, hv.1⟩

/-- `new_voter_votes` is not vacuous: its hypothesis holds of a ballot with one proposal and
no votes, the chairperson as the sender. -/
theorem new_voter_exists : ∃ σ, holds σ newVoterReq := by
  let st := match Stmt.runSt (State.init DocsBallot)
      (.push (.loc (.root "proposals" rfl)) none rfl) with
    | .ok τ => τ.storage
    | .error _ => (State.init DocsBallot).storage
  refine ⟨((State.init DocsBallot).withStorage st |>.push (t := .val .uint) ⟨0, by decide⟩).push
    (t := .val .uint) ⟨1, by decide⟩, ?_, ?_, ?_, ?_, ?_⟩
  all_goals with_unfolding_all rfl

/-- A caller already marked has no successful `vote`, for any proposal. -/
theorem marked_cannot_vote : ⊨ᶠ dl!{ ∀ uint q; ∀ uint p;
    (voters[msg.sender].voted == true → [ vote(q); ] false) } := by
  total_contract .nonpayable vote_unmarked
  all_goals (sol_symex; sol_close)

/-- `[s; P] ψ` from `[s;] φ` and `φ → [P] ψ` in every state, and the same at the diamond. -/
theorem modal_seq {Γ Γ₁ Γ₂ Γ₀ : Ctx} {H : Hyps DocsBallot [] Γ} {s : Stmt DocsBallot Γ Γ₁}
    {P : Prog DocsBallot Γ₁ Γ₂}
    {κ : Frames DocsBallot Γ₂ Γ₀} {m : Modality} (φ : Fml DocsBallot Γ₁) {ψ : Fml DocsBallot Γ₀}
    (h1 : Fml.Valid (H.wrap (.modal m (.cons s .nil) .nil φ)))
    (h2 : ∀ τ : State DocsBallot Γ₁, holds τ (.imp φ (.modal m P κ ψ))) :
    Fml.Valid (H.wrap (.modal m (.cons s P) κ ψ)) := fun σ =>
  Hyps.wrap_mono H (φ := .modal m (.cons s .nil) .nil φ) (fun τ a => by
    rw [holds_modal_cons_iff] at a ⊢
    revert a
    cases Stmt.runSt τ s with
    | ok o => exact fun a => ⟨h2 o a.1.1, nofun⟩
    | error e => exact fun a => ⟨a.1, a.2⟩) σ (h1 σ)

/-- **A second vote by the same caller has no successful run**, for any two proposals. -/
theorem no_second_vote : ⊨ᶠ dl!{ [ vote(p); vote(q); ] false } := by
  refine modal_seq (H := (Hyps.nil.all (Var.user "q") PrimTy.uint).all (Var.user "p") PrimTy.uint)
    cdlIn![uint q, uint p]{ voters[msg.sender].voted == true } ?_
    (fun τ => marked_cannot_vote τ.glob τ.env.2.1 τ.env.1)
  dsimp only [Hyps.wrap]
  total_contract .nonpayable vote_total
  all_goals (sol_symex; sol_close)

/-- `voteReq` without the array bound. -/
abbrev looseReq : Fml DocsBallot [.val .uint] := cdlIn![uint se1]{
  voters[msg.sender].weight != 0 ∧ voters[msg.sender].voted == false ∧
    voters[msg.sender].weight <=
        115792089237316195423570985008687907853269984665640564039457584007913129639935 -
          proposals[se1].voteCount }

/-- **Control**: without `proposal < proposals.length` the specification of `vote` is not
total, whatever it ensures. An entitled caller of a ballot with no proposals reverts. In
the source the bound is checked only in the last statement,
`proposals[proposal].voteCount += w`, after
`sender.voted` and `sender.vote` were written; the whole call then reverts, writes included. -/
theorem vote_needs_bound {Γ : Ctx} {ens frame : Fml DocsBallot (Olds ++ [.val .uint])} :
    ¬ TotalSpec (CallRet.none (Γ := Γ)) voteBody looseReq ens frame := by
  let σ₀ := State.init DocsBallot
  obtain ⟨st, hs⟩ := save_total σ₀.storage (weightR σ₀.tx.msgSender) ⟨1, by decide⟩ (voter_total ..)
  let σ : State DocsBallot [.val .uint] := (σ₀.withStorage st).push (t := .val .uint) ⟨0, by decide⟩
  have hl : len st = 0 := (len_frame hs (by apart)).trans (by rfl)
  have hv : rd st (votedR σ₀.tx.msgSender) = false :=
    (rd_frame hs _ (by apart)).trans (by with_unfolding_all rfl)
  have hc : rd st (countR ⟨0, by decide⟩) = ⟨0, by decide⟩ :=
    (rd_frame hs _ (by apart)).trans (by with_unfolding_all rfl)
  have hw := rd_same hs
  refine TotalSpec.not_of_reverts σ ⟨?_, congrArg some hv, ?_⟩ ?_
  · exact fun e => absurd (congrArg Subtype.val (hw.symm.trans (Option.some.inj e))) (by decide)
  · have : binopT .le (p := .uint) rfl (rd st (weightR σ₀.tx.msgSender))
        (binopT .sub (p := .uint) rfl maxW
          (some (rd st (countR ⟨0, by decide⟩)))) = some true := by rw [hw, hc]; rfl
    exact this
  · rcases vote_run σ with ⟨-, hr⟩ | ⟨hq, -⟩
    · exact ⟨_, hr, .inl rfl⟩
    · have := ((voteReq_iff σ).1 hq).2.2.1
      rw [show len σ.storage = 0 from hl] at this
      exact absurd this (Int.lt_irrefl 0)

/-- The results on `vote`, for one pin. -/
def vote_results := And.intro @vote_total <| And.intro @can_vote <|
  And.intro @new_voter_votes <| And.intro new_voter_exists <|
  And.intro @marked_cannot_vote <| And.intro @no_second_vote @vote_needs_bound
/--
info: 'Solidity.Examples.TotalSpecs.DocsBallot.vote_results' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms vote_results

end Solidity.Examples.TotalSpecs.DocsBallot
