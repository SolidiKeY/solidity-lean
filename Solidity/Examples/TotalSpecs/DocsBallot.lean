import Solidity.Examples.Benchmark.SolkeyMisc.DocsBallot
import Solidity.Examples.TotalSpecs.Support
import Solidity.Taclets.Loops.LoopRun

/-!
# Total specification of the ballot's `giveRightToVote`

Source: solkey's `DocsBallot.sol` (`Examples/Benchmark/SolkeyMisc/DocsBallot.lean`).
Under its `requires` every call returns with `ensures` and the frame, and without it every
call reverts (`TotalSpec`).

`TotalSpec.ofValid'` does not apply: the body assigns plainly, which `Prog.revOnly`
does not cover. The specification comes from the run instead (`give_run`): either
`requires` fails and the run reverts, or it holds and the run returns with the save named.
The use goes through `total_contract`.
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
    (h : st.save r (.prim v) = some st') : rd st' r = v := by
  rw [rd, Decide.obs_word_ref_find, Storage.find_save_same h]; rfl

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

theorem root_labels {T : Ty} (r : Name) (h : DocsBallot.rootType r = some T) :
    (SRef.ofRoot r h).labels = [.root r] := CloseS.labels_ofRoot r h
end Labels

/-- `Theory.diverges` of two references of the ballot, by their labels. -/
macro "apart" : tactic => `(tactic| (
  simp only [voter_labels, prop_labels, root_labels]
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
    (h : holds σ.snap X) : holds σ (.upd .box snapOld X) := fun _ hl =>
  hl.eq (σ'' := σ.snap) (g' := σ.globG) ⟨rfl, rfl, fun i => match i with
    | .here => rfl
    | .there .here => rfl
    | .there (.there _) => rfl⟩ ▸ h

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

end Solidity.Examples.TotalSpecs.DocsBallot
