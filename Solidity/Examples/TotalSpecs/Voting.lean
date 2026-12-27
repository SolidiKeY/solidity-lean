import Solidity.Examples.Benchmark.Governance.Voting
import Solidity.Examples.TotalSpecs.Support
import Solidity.Tools.Counterexample

/-! Total specifications of the direct-vote port `Benchmark/Governance/Voting.lean`:
`giveRightToVote` (`give_total`) and `vote` (`vote_total`), used together at the diamond
(`giveThenVote`); a second vote has no successful run (`secondVote`); without its tally
bound the specification of `vote` is false (`vote_unbounded_not_total`). -/

namespace Solidity.Examples.TotalSpecs.Voting

open scoped Scoped
open Solidity.Examples.Benchmark.Governance.Voting
local instance : InContract := ⟨Voting⟩

section Parts

variable {C : Contract} {Γ rs Γ' ps Γf Γ₁ Γ₂ : Ctx}

/-- An assignment to a storage location halts only by a revert. -/
theorem assign_revertOnly {T : Ty} (l : Loc C Γ T) (r : Src C Γ T) (σ : State C Γ) :
    ((Stmt.assign l r).runR σ).RevertOnly :=
  (Src.valueT_revertOnly σ r).bind fun _ => (Loc.resolveT_revertOnly σ l).bind fun _ =>
    (TRes.RevertOnly.ofOpt _).bind fun _ => TRes.RevertOnly.ok _

/-- A statement, then a program, that halt only by a revert. -/
theorem cons_revertOnly {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂}
    (hs : ∀ σ, (s.runR σ).RevertOnly) (hP : ∀ σ, (P.runR σ).RevertOnly) (σ : State C Γ) :
    ((Prog.cons s P).runR σ).RevertOnly := by
  show (TRun.seq s.runR P.runR σ).RevertOnly
  have h := hs σ
  unfold TRun.seq
  revert h
  cases s.runR σ with
  | ok o => exact fun _ => TRes.RevertOnly.map' (hP o.st) _
  | error e' => intro h e he; cases he; exact h _ rfl

/-- A total specification of a body that halts only by a revert (`hb`), from boxes and one
diamond: the body returns where `req` holds;
what a run that returns does; and `oldReq`, `req` read at the entry storage, holds after
every run that returns and fails where `req` fails. -/
theorem totalSpec_of_parts {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {req : Fml C ps} {ens frame oldReq : Fml C (rs ++ (Olds ++ ps))}
    (returns : FunContract ret body req .tt .diamond)
    (effects : FunContract ret body .tt (.and ens frame) .box)
    (guarded : FunContract ret body .tt oldReq .box)
    (kept : FunContract ret body (.not req) (.not oldReq) .box)
    (hb : ∀ σ, (Prog.run σ body).RevertOnly) : TotalSpec ret body req ens frame := by
  refine ⟨fun σ hq => ?_, fun σ hq => ?_⟩
  · have h1 := returns σ hq
    have h2 := effects σ trivial
    revert h1 h2
    cases Prog.run (ret.enterT σ).st body with
    | ok o => exact fun _ h2 => h2
    | error e => exact fun h1 _ => h1
  · have h1 := guarded σ trivial
    have h2 := kept σ hq
    have h3 := hb (ret.enterT σ).st
    revert h1 h2 h3
    cases Prog.run (ret.enterT σ).st body with
    | ok o => exact fun h1 h2 _ => absurd h1.1 h2.1
    | error e => exact fun _ _ h3 => ⟨e, rfl, .inl (h3 e rfl)⟩

/-- `kept` of a conjunction, clause by clause. -/
theorem kept_and {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf} {a b : Fml C ps}
    {a' b' : Fml C (rs ++ (Olds ++ ps))} (ha : FunContract ret body (.not a) (.not a') .box)
    (hb : FunContract ret body (.not b) (.not b') .box) :
    FunContract ret body (.not (.and a b)) (.not (.and a' b')) .box := by
  intro σ hq
  by_cases h : holds σ a
  · exact Modality.afterRunTR_imp (hb σ fun h' => hq ⟨h, h'⟩) fun _ hn h' => hn h'.2
  · exact Modality.afterRunTR_imp (ha σ h) fun _ hn h' => hn h'.1

/-- A total specification with a weaker `ensures` and frame. -/
theorem totalSpec_weaken {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {req : Fml C ps} {ens frame ens' frame' : Fml C (rs ++ (Olds ++ ps))}
    (h : TotalSpec ret body req ens frame)
    (hw : ∀ τ, holds τ (.and ens frame) → holds τ (.and ens' frame')) :
    TotalSpec ret body req ens' frame' :=
  ⟨fun σ hq => Modality.afterRunTR_imp (h.normal σ hq) fun _ => hw _, h.revert⟩

end Parts

def giveCall : Fml Voting [] := dl!{ [ giveRightToVote(v); ] true }

def voteCall : Fml Voting [] := dl!{ [ vote(p); ] true }

/-! ## `giveRightToVote` -/

/-- `requires msg.sender == chairperson && !voted[voter] && weight[voter] == 0;
ensures weight[voter] == 1; assignable weight[voter];`, a revert otherwise. -/
theorem give_total :
    TotalSpec (call_part% 1 giveCall) (call_part% 2 giveCall)
      cdlIn![uint se1]{ msg.sender == chairperson ∧ voted[se1] = false ∧ weight[se1] == 0 }
      cdlIn![uint se1, old, oldNet]{ find(storage, weight[se1]) = 1 }
      cdlIn![uint se1, old, oldNet]{
        (∀ uint k; (k != se1 → find(storage, weight[k]) = find(old, weight[k]))) ∧
          find(storage, chairperson) = find(old, chairperson) ∧
          find(storage, proposalCount) = find(old, proposalCount) ∧
          (∀ uint k; find(storage, voted[k]) = find(old, voted[k])) ∧
          (∀ uint k; find(storage, choice[k]) = find(old, choice[k])) ∧
          (∀ uint k; find(storage, tally[k]) = find(old, tally[k])) } := by
  refine totalSpec_of_parts (oldReq := cdlIn![uint se1, old, oldNet]{
      msg.sender = find(old, chairperson) ∧ find(old, voted[se1]) = false ∧
        find(old, weight[se1]) = 0 })
    ?_ ?_ ?_ (kept_and ?_ (kept_and ?_ ?_))
    (cons_revertOnly (Stmt.run_revertOnly _ rfl) <| cons_revertOnly (Stmt.run_revertOnly _ rfl) <|
      cons_revertOnly (Stmt.run_revertOnly _ rfl) <| cons_revertOnly (assign_revertOnly _ _) <|
      Prog.run_revertOnly _ rfl)
  all_goals
    refine FunContract.ofValid' (args := call_part% 0 giveCall) ?_
    sol_symex; sol_decide

/-! ## `vote` -/

/-- `tally[proposal] + weight[msg.sender]` is a `uint` exactly where
`tally[proposal] <= type(uint).max - weight[msg.sender]`, which cannot overflow. -/
theorem bound_iff (σ : State Voting [.val .uint]) :
    holds σ cdlIn![uint se1]{ tally[se1] + weight[msg.sender] <=
        115792089237316195423570985008687907853269984665640564039457584007913129639935 } ↔
      holds σ cdlIn![uint se1]{ tally[se1] <=
        115792089237316195423570985008687907853269984665640564039457584007913129639935 -
          weight[msg.sender] } := by
  constructor
  · refine (holds_allArgs (φ := .imp cdlIn![uint se1]{ tally[se1] + weight[msg.sender] <=
        115792089237316195423570985008687907853269984665640564039457584007913129639935 }
      cdlIn![uint se1]{ tally[se1] <=
        115792089237316195423570985008687907853269984665640564039457584007913129639935 -
          weight[msg.sender] }) (call_part% 0 voteCall) ?_ σ : holds σ (.imp _ _))
    sol_symex; sol_close
  · refine (holds_allArgs (φ := .imp cdlIn![uint se1]{ tally[se1] <=
        115792089237316195423570985008687907853269984665640564039457584007913129639935 -
          weight[msg.sender] }
      cdlIn![uint se1]{ tally[se1] + weight[msg.sender] <=
        115792089237316195423570985008687907853269984665640564039457584007913129639935 })
      (call_part% 0 voteCall) ?_ σ : holds σ (.imp _ _))
    sol_symex; sol_close

/-- `vote`'s `ensures`: the caller's flag and choice, and the proposal's tally. -/
abbrev voteEns : Fml Voting [.oldNet, .old, .val .uint] := cdlIn![uint se1, old, oldNet]{
  find(storage, voted[msg.sender]) = true ∧ find(storage, choice[msg.sender]) = se1 ∧
    find(storage, tally[se1]) = find(old, tally[se1]) + find(old, weight[msg.sender]) }

/-- `vote`'s frame: every other voter and proposal, all weights, and both scalars. -/
abbrev voteFrame : Fml Voting [.oldNet, .old, .val .uint] := cdlIn![uint se1, old, oldNet]{
  (∀ uint k; (k != msg.sender → find(storage, voted[k]) = find(old, voted[k]))) ∧
    (∀ uint k; (k != msg.sender → find(storage, choice[k]) = find(old, choice[k]))) ∧
    (∀ uint k; (k != se1 → find(storage, tally[k]) = find(old, tally[k]))) ∧
    (∀ uint k; find(storage, weight[k]) = find(old, weight[k])) ∧
    find(storage, chairperson) = find(old, chairperson) ∧
    find(storage, proposalCount) = find(old, proposalCount) }

/-- `vote` returns where its `requires` holds, the bound as a sum. -/
theorem vote_returns :
    FunContract (call_part% 1 voteCall) (call_part% 2 voteCall)
      cdlIn![uint se1]{ weight[msg.sender] != 0 ∧ voted[msg.sender] = false ∧
        se1 < proposalCount ∧ tally[se1] + weight[msg.sender] <=
          115792089237316195423570985008687907853269984665640564039457584007913129639935 }
      .tt .diamond := by
  refine FunContract.ofValid' (args := call_part% 0 voteCall) ?_
  sol_symex; sol_decide

/-- A run of `vote` that returns passed its guards and its checked addition. -/
theorem vote_guarded :
    FunContract (call_part% 1 voteCall) (call_part% 2 voteCall) .tt
      cdlIn![uint se1, old, oldNet]{
        ¬(find(old, weight[msg.sender]) = 0) ∧ find(old, voted[msg.sender]) = false ∧
          se1 < find(old, proposalCount) ∧ find(old, tally[se1]) + find(old, weight[msg.sender]) <=
            115792089237316195423570985008687907853269984665640564039457584007913129639935 }
      .box := by
  refine FunContract.ofValid' (args := call_part% 0 voteCall) ?_
  sol_symex; sol_decide

/-- `requires weight[msg.sender] != 0 && !voted[msg.sender] && proposal < proposalCount &&
tally[proposal] <= type(uint).max - weight[msg.sender]; ensures voted[msg.sender] &&
choice[msg.sender] == proposal && tally[proposal] == \old(tally[proposal]) +
\old(weight[msg.sender]); assignable voted[msg.sender], choice[msg.sender],
tally[proposal];`, a revert otherwise. -/
theorem vote_total :
    TotalSpec (call_part% 1 voteCall) (call_part% 2 voteCall)
      cdlIn![uint se1]{ weight[msg.sender] != 0 ∧ voted[msg.sender] = false ∧
        se1 < proposalCount ∧ tally[se1] <=
          115792089237316195423570985008687907853269984665640564039457584007913129639935 -
            weight[msg.sender] }
      voteEns voteFrame := by
  refine totalSpec_of_parts (oldReq := cdlIn![uint se1, old, oldNet]{
      ¬(find(old, weight[msg.sender]) = 0) ∧ find(old, voted[msg.sender]) = false ∧
        se1 < find(old, proposalCount) ∧ find(old, tally[se1]) <=
          115792089237316195423570985008687907853269984665640564039457584007913129639935 -
            find(old, weight[msg.sender]) })
    (fun σ h => vote_returns σ ⟨h.1, h.2.1, h.2.2.1, (bound_iff σ).2 h.2.2.2⟩) ?_
    (fun σ h => Modality.afterRunTR_imp (vote_guarded σ h) fun τ h => ⟨h.1, h.2.1, h.2.2.1,
      (bound_iff ((τ.drop _).withStorage σ.storage)).1 h.2.2.2⟩)
    (kept_and ?_ (kept_and ?_ (kept_and ?_ ?_)))
    (cons_revertOnly (Stmt.run_revertOnly _ rfl) <| cons_revertOnly (Stmt.run_revertOnly _ rfl) <|
      cons_revertOnly (Stmt.run_revertOnly _ rfl) <| cons_revertOnly (assign_revertOnly _ _) <|
      cons_revertOnly (assign_revertOnly _ _) <| Prog.run_revertOnly _ rfl)
  all_goals
    refine FunContract.ofValid' (args := call_part% 0 voteCall) ?_
    sol_symex; sol_decide

/-! ## Both functions at the diamond -/

/-- `give_total` with the part of its frame a later `vote` reads: `giveRightToVote(voter)`
keeps `voted[voter]`, `proposalCount` and every `tally[k]`. -/
theorem give_total_votes :
    TotalSpec (call_part% 1 giveCall) (call_part% 2 giveCall)
      cdlIn![uint se1]{ msg.sender == chairperson ∧ voted[se1] = false ∧ weight[se1] == 0 }
      cdlIn![uint se1, old, oldNet]{ find(storage, weight[se1]) = 1 }
      cdlIn![uint se1, old, oldNet]{
        find(storage, voted[se1]) = find(old, voted[se1]) ∧
          find(storage, proposalCount) = find(old, proposalCount) ∧
          (∀ uint k; find(storage, tally[k]) = find(old, tally[k])) } :=
  totalSpec_weaken give_total fun τ h =>
    ⟨h.1, h.2.2.2.2.1 τ.env.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩

/-- `vote_total` with only `weight[msg.sender]` of its frame: `vote(proposal)` keeps the
caller's weight. -/
theorem vote_total_weight :
    TotalSpec (call_part% 1 voteCall) (call_part% 2 voteCall)
      cdlIn![uint se1]{ weight[msg.sender] != 0 ∧ voted[msg.sender] = false ∧
        se1 < proposalCount ∧ tally[se1] <=
          115792089237316195423570985008687907853269984665640564039457584007913129639935 -
            weight[msg.sender] }
      voteEns
      cdlIn![uint se1, old, oldNet]{
        find(storage, weight[msg.sender]) = find(old, weight[msg.sender]) } :=
  totalSpec_weaken vote_total fun τ h => ⟨h.1, h.2.2.2.2.1 τ.tx.msgSender⟩

/-- `⟨ giveRightToVote(msg.sender); vote(p); ⟩`: a chairperson of weight `0` that has not
voted gives itself the right to vote and votes for `p`, where `p` is a proposal whose
tally has room for the weight `1` it is given. -/
theorem giveThenVote :
    ⊨ᶠ dl!{ msg.sender == chairperson ∧ weight[msg.sender] == 0 ∧ voted[msg.sender] = false ∧
        p < proposalCount ∧ tally[p] <=
          115792089237316195423570985008687907853269984665640564039457584007913129639934 →
      ⟨ giveRightToVote(msg.sender); vote(p); ⟩
        (weight[msg.sender] == 1 ∧ voted[msg.sender] = true ∧ choice[msg.sender] == p) } := by
  total_contract .nonpayable give_total_votes
  case pre => sol_symex; sol_decide
  iterate 3 sol_step
  total_contract .nonpayable vote_total_weight
  all_goals (sol_symex; sol_close)

/-! ## A second vote -/

/-- `[ vote(p); vote(q); ] false`: no run of two votes by one caller returns. -/
theorem secondVote : ⊨ᶠ dl!{ [ vote(p); vote(q); ] false } := by
  sol_symex; sol_decide

/-- Where `voted[msg.sender]` holds, `vote` reverts, by `vote_total`. -/
theorem vote_reverts_of_voted (σ : State Voting [.val .uint])
    (hv : holds σ cdlIn![uint se1]{ voted[msg.sender] = true }) :
    ∃ e, Prog.run ((call_part% 1 voteCall).enterT σ).st (call_part% 2 voteCall) = .error e ∧
      (e = .revert ∨ ∃ d, e = .revertWith d) :=
  vote_total.revert σ fun h => nomatch hv.symm.trans h.2.1

/-! ## Control: the tally bound is needed -/

/-- Caller `1` of weight `1` votes for proposal `0` of `1`, whose tally is `2 ^ 256 - 1`. -/
def fullTally : State Voting [.val .uint] where
  storage := .cons (.prim (uintOfNat 1)) (.cons (.prim (uintOfNat 1))
    (.cons (.map (.cons (uintOfNat 1) (.prim (uintOfNat 1)) .nil) (.prim (uintOfNat 0)))
    (.cons (.map .nil (.prim false)) (.cons (.map .nil (.prim (uintOfNat 0)))
    (.cons (.map (.cons (uintOfNat 0) (.prim (uintOfNat (2 ^ 256 - 1))) .nil)
      (.prim (uintOfNat 0))) .nil)))))
  H := []
  heap := Heap.empty
  env := (uintOfNat 0, ())
  tx := { msgSender := uintOfNat 1 }

/-- From `fullTally`, `vote(0)` reverts at `tally[proposal] += weight[msg.sender]`. -/
theorem fullTally_reverts : Prog.run fullTally (call_part% 2 voteCall) = .error .revert := by
  have h : (match Prog.run fullTally (call_part% 2 voteCall) with
    | .error .revert => true | _ => false) = true := by decide +kernel
  revert h
  split
  · next h => exact fun _ => h
  · exact fun h => nomatch h

/-- `vote_total` without the tally bound is false: at `fullTally` its `requires` holds and
`vote` reverts. -/
theorem vote_unbounded_not_total :
    ¬ TotalSpec (call_part% 1 voteCall) (call_part% 2 voteCall)
      cdlIn![uint se1]{ weight[msg.sender] != 0 ∧ voted[msg.sender] = false ∧
        se1 < proposalCount }
      voteEns voteFrame :=
  TotalSpec.not_of_reverts fullTally
    (Fml.eval3_tt (dom := Tools.poolDom []) (by decide +kernel))
    ⟨.revert, fullTally_reverts, .inl rfl⟩

/-- info: 'Solidity.Examples.TotalSpecs.Voting.give_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms give_total

/-- info: 'Solidity.Examples.TotalSpecs.Voting.vote_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vote_total

/-- info: 'Solidity.Examples.TotalSpecs.Voting.giveThenVote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms giveThenVote

/-- info: 'Solidity.Examples.TotalSpecs.Voting.secondVote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms secondVote

/-- info: 'Solidity.Examples.TotalSpecs.Voting.vote_reverts_of_voted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vote_reverts_of_voted

/-- info: 'Solidity.Examples.TotalSpecs.Voting.vote_unbounded_not_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms vote_unbounded_not_total

end Solidity.Examples.TotalSpecs.Voting
