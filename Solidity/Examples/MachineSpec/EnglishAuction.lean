import Solidity.MachineSpec.Exact
import Solidity.MachineSpec.Lifetime
import Solidity.Tools.Counterexample
import Solidity.Examples.Benchmark.Governance.EnglishAuction

/-!
# The phases of the English auction

`Port` (`Examples/Benchmark/Governance/EnglishAuction.lean`) has no phase variable. Its
constructor starts the auction, so it has no phase "not started"; its running phase is
`!ended && block.timestamp <= auctionEndTime`. A machine needs one state variable of an enum
type, so the front end refuses every machine over `Port` (`port_refused`).

`Auction` is a small contract with the variable `phase`. It differs from the port:
* `start` is new: it sets `auctionEndTime`, which the port's constructor does;
* `phase` replaces `ended`, and `bid` requires `Running`. The port's `bid` reads the time
  only and may return with `ended` set (`port_bid_after_end`);
* `Running` lasts until `auctionEnd` is called. In the port the time between the deadline
  and that call is neither running nor ended;
* all hand-written clauses are gone, and so are the getters (`public` variables).

The bodies of `bid`, `withdraw` and `auctionEnd` are otherwise the port's. All five
obligations of `auction` hold. A machine whose bids come after the end only is refuted, and
so is `auction` over a `bid` that does not check the phase. But a machine with a late-bid
line added to the running one is not: the line only weakens the clause (`bid_permissive`).
The obligations are proved for `spec[…]{f}`; `MachineSpec.Proved` and the lifetime theorem
(`Goals.machineLifetime`) are not claimed.
-/

namespace Solidity.Examples.MachineSpec.EnglishAuction

open Solidity.MachineSpec
open scoped Scoped

/-! ## The port has no machine -/

/-- The port. -/
abbrev Port : Contract := Benchmark.Governance.EnglishAuction.EnglishAuction

/-- The port's phases over its flag `ended`. -/
def overFlag : Machine where
  var := "ended"
  enum := "Phase"
  external := ["bid", "withdraw", "auctionEnd"]
  initial := ["Running"]
  lines := [("bid", ⟨["Running"], "Running"⟩), ("auctionEnd", ⟨["Running"], "Ended"⟩)]

/-- info: Except.error "machine ended: ended is not a state variable of the enum Phase" -/
#guard_msgs in #eval (overFlag.translate Port).map fun _ => ()

/-- No machine over the port is accepted: the port declares no enum. -/
theorem port_refused (m : Machine) : ¬ m.Accepted Port := fun h =>
  absurd h.enumVar.2.2.1
    (by simp [Benchmark.Governance.EnglishAuction.EnglishAuction, Semantics.lookupBy])

/-- The port with one clause: `bid` returns only if the auction had not ended. -/
def PortNoLateBid : Contract := { Port with
  funs := Port.funs.map fun (f, d) =>
    (f, if f == "bid" then { d with spec := { ensures := [spec!(!\old(ended))] } } else d) }

/-- `ended` set, a payment of 1, and the time exactly `auctionEndTime`, the one time that
the checks of both `auctionEnd` and `bid` allow. -/
def lateInPort : Tools.Cand PortNoLateBid where
  st := .cons (.prim ⟨0, rfl⟩) (.cons (.prim ⟨0, rfl⟩) (.cons (.prim ⟨0, rfl⟩)
    (.cons (.prim ⟨0, rfl⟩) (.cons (.map .nil (.prim ⟨0, rfl⟩)) (.cons (.prim true) .nil)))))
  args := []
  tx := { msgValue := ⟨1, rfl⟩ }

/-- The port's `bid` may return after the end. -/
theorem port_bid_after_end : ¬ (⊨ᶠ spec[PortNoLateBid]{bid}) :=
  Fml.not_valid_of_eval3Peel (dom := Tools.poolDom []) [] lateInPort.tstate (by decide +kernel)

/-! ## The local contract and its machine -/

/-- The auction with one phase variable. -/
def Auction : Contract := contract!{
  enum Phase { NotStarted, Running, Ended }
  Phase phase;
  address beneficiary;
  uint auctionEndTime;
  address highestBidder;
  uint highestBid;
  mapping(address => uint) pendingReturns;
  constructor(address recipient) { beneficiary = recipient; phase = Phase.NotStarted; }
  function start(uint biddingTime) public {
    require(phase == Phase.NotStarted);
    auctionEndTime = block.timestamp + biddingTime;
    phase = Phase.Running;
  }
  function bid() public payable {
    require(phase == Phase.Running);
    require(block.timestamp <= auctionEndTime);
    require(msg.value > highestBid);
    if (highestBid != 0) { pendingReturns[highestBidder] += highestBid; }
    highestBidder = msg.sender;
    highestBid = msg.value;
  }
  function withdraw() public returns (bool) {
    uint amount = pendingReturns[msg.sender];
    if (amount > 0) {
      pendingReturns[msg.sender] = 0;
      bool sent = msg.sender.send(amount);
      if (!sent) { pendingReturns[msg.sender] = amount; return false; }
    }
    return true;
  }
  function auctionEnd() public {
    require(block.timestamp >= auctionEndTime);
    require(phase == Phase.Running);
    phase = Phase.Ended;
    beneficiary.transfer(highestBid);
  }
}

/-- Its machine; before the start there is no bid. -/
def auction : Machine where
  var := "phase"
  enum := "Phase"
  external := ["start", "bid", "withdraw", "auctionEnd"]
  initial := ["NotStarted"]
  facts := [⟨["NotStarted"], spec!(highestBid == 0)⟩]
  lines := [("start", ⟨["NotStarted"], "Running"⟩), ("bid", ⟨["Running"], "Running"⟩),
    ("auctionEnd", ⟨["Running"], "Ended"⟩)]

/-- The front end accepts it. -/
theorem auction_accepted : auction.Accepted Auction := Machine.translate_isOk_iff.1 ⟨_, rfl⟩

/-- The translated contract. -/
def Specified : Contract := auction.annotate Auction

/-- `external` lists every function. -/
example : Auction.funs.map (·.1) = auction.external := rfl

/-- `Ended` is the only final state. -/
example : (auction.states Auction).filter auction.final = ["Ended"] := by decide

/-! ## The clauses it adds -/

private abbrev E (S : Name) : SpecExpr := .field (.name "Phase") S

/-- `\old(phase) \in(S) && phase == T`. -/
private abbrev step (S T : Name) : SpecExpr :=
  .binop .and (.member .uint (.old (.name "phase")) [E S]) (.binop .eqB (.name "phase") (E T))

example : Specified.inv =
    [.member .uint (.name "phase") [E "NotStarted", E "Running", E "Ended"],
      .imp (.member .uint (.name "phase") [E "NotStarted"]) spec!(highestBid == 0)] := rfl

/-- One clause per function; `withdraw` has no line and keeps the phase. -/
example : Specified.funs.map (fun p => (p.1, p.2.spec.ensures)) =
    [("start", [step "NotStarted" "Running"]), ("bid", [step "Running" "Running"]),
      ("withdraw", [spec!(phase == \old(phase))]),
      ("auctionEnd", [step "Running" "Ended"])] := rfl

example : Specified.ctor.map (·.spec.ensures) =
    some [.member .uint (.name "phase") [E "NotStarted"]] := rfl

/-! ## The obligations -/

private theorem hide_upd {C : Contract} {Γ Δ : Ctx} {m : Modality} {U : Upd C Γ Δ}
    {σ : State C Γ} {φ : Fml C Δ} (h : ∀ ψ, φ = ψ → holds σ (.upd m U ψ)) :
    holds σ (.upd m U φ) := h _ rfl

/-- `sol_prove`, then each leaf merged and evaluated one update at a time, the formula below it
hidden: `sol_close` evaluates `bid`'s leaves whole, past the heartbeat budget. -/
local macro "prove_by_updates" : tactic => `(tactic|
  (sol_prove
   all_goals
    (sol_leaf
     sol_merge
     sol_close_unwrap
     intro σ
     repeat (first
       | (refine hide_upd fun ψ hψ => ?_
          simp only [close_rw_s]
          intros
          subst hψ)
       | intro _)
     sol_close_eval
     simp only [close_rw_s] at *
     sol_close_reads_all)))

/-- The constructor ends in `NotStarted`, without a bid. -/
theorem spec_constructor : ⊨ᶠ spec[Specified]{constructor} := by sol_prove

/-- `start(biddingTime)`: `NotStarted -> Running`. -/
theorem spec_start : ⊨ᶠ spec[Specified]{start} := by sol_prove

/-- `bid()`: `Running -> Running`. -/
theorem spec_bid : ⊨ᶠ spec[Specified]{bid} := by prove_by_updates

/-- `withdraw()` keeps the phase, whether or not the payment succeeds. -/
theorem spec_withdraw : ⊨ᶠ spec[Specified]{withdraw} := by prove_by_updates

/-- `auctionEnd()`: `Running -> Ended`. -/
theorem spec_auctionEnd : ⊨ᶠ spec[Specified]{auctionEnd} := by sol_prove

/-! ## No function leaves `Ended`

First of the program: a call that returns from `Ended` returns in `Ended`. -/

/-- `Auction` where each function ensures just that, without the machine's clauses. -/
def Closed : Contract := { Auction with
  funs := Auction.funs.map fun (f, d) => (f, { d with
    spec := { ensures := [spec!(\old(phase) == Phase.Ended -> phase == Phase.Ended)] } }) }

theorem start_keeps_ended : ⊨ᶠ spec[Closed]{start} := by sol_prove
theorem bid_keeps_ended : ⊨ᶠ spec[Closed]{bid} := by prove_by_updates
theorem withdraw_keeps_ended : ⊨ᶠ spec[Closed]{withdraw} := by prove_by_updates
theorem auctionEnd_keeps_ended : ⊨ᶠ spec[Closed]{auctionEnd} := by sol_prove

/-! Then of the machine, in the terms of `Goals.machineLifetime`. -/

/-- A world is in no state but the enum's three. -/
theorem phase_known {s : Lifetime.World Specified} {S : Name} (h : auction.At s S) :
    S = "NotStarted" ∨ S = "Running" ∨ S = "Ended" := by
  refine Classical.byContradiction fun n => ?_
  simp only [not_or] at n
  obtain ⟨φ, hφ, -⟩ := h
  have member : List.findIdx? (· == S) ["NotStarted", "Running", "Ended"] = none := by
    simp [List.findIdx?_cons, Ne.symm n.1, Ne.symm n.2.1, Ne.symm n.2.2]
  have env : EnvKey.ofParts "Phase" S = none := by simp [EnvKey.ofParts]
  have noRoot : Specified.rootType "Phase" = none := rfl
  have enum : Semantics.lookupBy "Phase" Specified.enums =
      some ["NotStarted", "Running", "Ended"] := rfl
  have root : Specified.rootType "phase" = some (.prim .uint) := rfl
  simp [stateFml, Machine.here, Machine.state, auction, SpecExpr.fml, SpecExpr.termPair,
    SpecExpr.term, SpecExpr.read, SpecExpr.path, SpecExpr.memPath, env, noRoot, enum, member,
    root, Semantics.lookupBy] at hφ
  cases hφ

/-- A world is in one state. -/
theorem phase_unique {s : Lifetime.World Specified} {S T : Name} (h : auction.At s S)
    (h' : auction.At s T) : S = T := by
  rcases phase_known h with rfl | rfl | rfl <;> rcases phase_known h' with rfl | rfl | rfl <;>
    first
      | rfl
      | (exfalso
         obtain ⟨φ, hφ, a⟩ := h
         obtain ⟨ψ, hψ, b⟩ := h'
         simp only [stateFml, Machine.here, Machine.state, auction, SpecExpr.fml,
           SpecExpr.termPair, SpecExpr.term, SpecExpr.read, SpecExpr.path,
           SpecExpr.memPath] at hφ hψ
         have hφ := hφ.symm
         have hψ := hψ.symm
         change Except.ok φ = Except.ok _ at hφ
         change Except.ok ψ = Except.ok _ at hψ
         cases hφ
         cases hψ
         exact absurd (Option.some.inj (a.symm.trans b)) (by decide))

/-- No move of the machine, along any function's lines or without one, leaves `Ended`. -/
theorem moves_keep_ended {f : Name} {s t : Lifetime.World Specified}
    (h : auction.Moves f s t) (ended : auction.At s "Ended") : auction.At t "Ended" := by
  rcases h with ⟨l, hl, S, hS, hs, -⟩ | ⟨-, S, hs, ht⟩
  · cases phase_unique hs ended
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
    exact absurd hS ((by decide : ∀ p ∈ auction.lines, "Ended" ∉ p.2.sources) p
      (List.mem_filter.1 hp).1)
  · cases phase_unique hs ended
    exact ht

/-! ## Control: a bid after the end -/

/-- `auction` with other lines for `bid`. -/
def withBid (ls : List Line) : Machine := { auction with
  lines := auction.lines.filter (·.1 != "bid") ++ ls.map ("bid", ·) }

/-- `bid` after the end and at no other time: `Ended -> Ended`. -/
def Late : Contract := (withBid [⟨["Ended"], "Ended"⟩]).annotate Auction

/-- The front end accepts the machine: only the obligation can object. -/
example : (withBid [⟨["Ended"], "Ended"⟩]).translate Auction = .ok Late := rfl

/-- A bid of 1 in the phase `n`, every other variable and the time 0. -/
def bidIn (m : Machine) (funs : List (Name × FunDecl)) (n : PrimTy.uint.Denote) :
    Tools.Cand (m.annotate { Auction with funs }) where
  st := .cons (.prim n) (.cons (.prim ⟨0, rfl⟩) (.cons (.prim ⟨0, rfl⟩) (.cons (.prim ⟨0, rfl⟩)
    (.cons (.prim ⟨0, rfl⟩) (.cons (.map .nil (.prim ⟨0, rfl⟩)) .nil)))))
  args := []
  tx := { msgValue := ⟨1, rfl⟩ }

/-- The obligation fails: a bid while the auction runs did not begin in `Ended`. -/
theorem bid_late_refuted : ¬ (⊨ᶠ spec[Late]{bid}) :=
  Fml.not_valid_of_eval3Peel (dom := Tools.poolDom []) []
    (bidIn _ Auction.funs ⟨1, rfl⟩).tstate (by decide +kernel)

/-- `Running -> Running` and also `Ended -> Running`. -/
def permissive : Machine := withBid [⟨["Running"], "Running"⟩, ⟨["Ended"], "Running"⟩]

def Permissive : Contract := permissive.annotate Auction

/-- A line more only weakens the clause: this obligation still holds. What the line costs is
that `Ended` is no longer final. -/
theorem bid_permissive : ⊨ᶠ spec[Permissive]{bid} := by prove_by_updates

example : (permissive.states Auction).filter permissive.final = [] := by decide

/-- `Auction` whose `bid` checks the time but not the phase, as the port's does. -/
def Unchecked : Contract := auction.annotate { Auction with
  funs := Auction.funs.map fun (f, d) =>
    (f, if f == "bid" then { d with body := d.body.drop 1 } else d) }

/-- `auction`'s own obligation for `bid` finds it: a bid after the end returns. -/
theorem bid_unchecked_refuted : ¬ (⊨ᶠ spec[Unchecked]{bid}) :=
  Fml.not_valid_of_eval3Peel (dom := Tools.poolDom []) []
    (bidIn auction _ ⟨2, rfl⟩).tstate (by decide +kernel)

/-! ## Axioms -/

/-- info: 'Solidity.Examples.MachineSpec.EnglishAuction.port_refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms port_refused
/-- info: 'Solidity.Examples.MachineSpec.EnglishAuction.port_bid_after_end' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms port_bid_after_end
/-- info: 'Solidity.Examples.MachineSpec.EnglishAuction.auction_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms auction_accepted
/-- info: 'Solidity.Examples.MachineSpec.EnglishAuction.spec_constructor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms spec_constructor
/-- info: 'Solidity.Examples.MachineSpec.EnglishAuction.spec_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_start
/-- info: 'Solidity.Examples.MachineSpec.EnglishAuction.spec_bid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_bid
/-- info: 'Solidity.Examples.MachineSpec.EnglishAuction.spec_withdraw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_withdraw
/-- info: 'Solidity.Examples.MachineSpec.EnglishAuction.spec_auctionEnd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms spec_auctionEnd
/-- info: 'Solidity.Examples.MachineSpec.EnglishAuction.start_keeps_ended' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms start_keeps_ended
/-- info: 'Solidity.Examples.MachineSpec.EnglishAuction.bid_keeps_ended' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms bid_keeps_ended
/-- info: 'Solidity.Examples.MachineSpec.EnglishAuction.withdraw_keeps_ended' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms withdraw_keeps_ended
/-- info: 'Solidity.Examples.MachineSpec.EnglishAuction.auctionEnd_keeps_ended' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms auctionEnd_keeps_ended
/-- info: 'Solidity.Examples.MachineSpec.EnglishAuction.phase_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms phase_known
/-- info: 'Solidity.Examples.MachineSpec.EnglishAuction.phase_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms phase_unique
/-- info: 'Solidity.Examples.MachineSpec.EnglishAuction.moves_keep_ended' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms moves_keep_ended
/-- info: 'Solidity.Examples.MachineSpec.EnglishAuction.bid_late_refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms bid_late_refuted
/-- info: 'Solidity.Examples.MachineSpec.EnglishAuction.bid_permissive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bid_permissive
/-- info: 'Solidity.Examples.MachineSpec.EnglishAuction.bid_unchecked_refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms bid_unchecked_refuted

end Solidity.Examples.MachineSpec.EnglishAuction
