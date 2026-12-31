import Solidity.Frontend.SolcJson.Havoc
import Solidity.Frontend.SolcJson.HavocPlan
import Solidity.Semantics.AllocBytes
import Solidity.Semantics.Lifetime
import Solidity.Theory.Typed.Mem
import Solidity.Syntax.Splice

/-!
# Partial verification hunt: effects outside a hole's footprint

The target is `Solidity.Goals.partialVerificationSound` with `HavocPlan`, which plans the footprint
of an `assembly` block. The theorem stands: it assumes that each construct conforms. Two blocks
the planner accepts have effects that no `State` expresses, so a row proved on the abstraction is
false of the contract. No import mode uses the planner yet, so no user-facing verdict is wrong.

## Finding A. A rebound memory pointer is accepted (`Rebind`)

**Claim.** `Solidity/Frontend/SolcJson/HavocPlan.lean:10`: a block that "rebinds a pointer stays
refused" (also `docs/semantic-gaps.md:54`). **Culprit.** `HavocPlan.lean:77` tests `.slot`,
`.offset` and `.length` only, so `p := add(p, 0x20)` on `uint[] memory p` is planned as "the local
`p`"; a havocked memory local is unset or names an object of the heap, never an address inside one.

**Witness.** From empty memory, after `uint[] memory p = new uint[](1);`, `Rebind.row` proves that
`uint n = p.length;` gives 1 on every run that returns. **Outside source.** solc 0.8.38's code
(legacy and via-IR, optimizer off and on), run on `@ethereumjs/evm` (Osaka), returns `n = 0`.
**Suggested fix.** Refuse an assigned reference whose declaration is of a memory type.

## Finding B. A rewound free-memory pointer is accepted (`FreePtr`)

**Claim.** `HavocPlan.lean:9`: the footprint is "memory when it writes memory". **Culprit.**
`HavocPlan.lean:64` takes `mstore` for a write to objects; the allocator is no part of `State`, and
a later `new` is always a fresh object.

**Witness.** After `new uint[](1)` for `p`, `assembly { mstore(0x40, p) }` and `new uint[](1)` for
`q`, `FreePtr.row` proves that `p[0] = 7; uint n = q[0];` gives 0. **Outside source.** The same
runs return `n = 7`: `q` is `p`. The block breaks solc's memory layout, but solc accepts it.
**Suggested fix.** Plan a memory-writing block only when it is marked `memory-safe`, or state that
assumption with the footprint.

Both rows are kernel-checked; that the planner accepts the blocks is evaluated (`#guard`: its
traversal is `partial`), and the EVM's answers are runs outside Lean.

## The six points

1. *Outside the footprint.* `world_iff` and `local_iff` say when a write is an outcome, `escapes`
   that a reading with another outcome does not conform, `premise_needed` that this matters.
   **Limits of the model, not proved refusals:** `State` has no return data, allocator (B), pointer
   inside an object (A), out-of-range word, logs or other contracts' code; no hole changes the
   transaction (`world_iff`), so two equal external calls around one read one entry of `tx.ext`.
2. *Halts.* Every halt, `diverge` included, is a run (`halts_run`). A successful end of the call at
   the hole is no outcome, shown on `{hole} n = 5;` (`no_early_return`): a limit of the model; the
   planner refuses the three builtins that do it. A construct given no outcome conforms, so the
   existence of a run does not transfer (`existence_not_transferred`); the goal claims none.
3. *Callback that pays.* `callback_covered` for one typed callback with any payment, no returned
   data; `payment`: a footprint without balances refuses it.
4. *Memory and references.* `reference_kept`: a memory local outside the footprint keeps its
   object; `contents_change`: not what the object holds. Finding A is the case inside the footprint.
5. *Kinds and holes.* `kinds_nil_iff`, `kinds_nil_runs`; a hole that never runs is still listed
   (`dead_kinds`), which refuses more, not less.
6. *Policy.* `allows_iff`: one denied kind refuses the list, whatever else it holds. A kind is a
   label (`kind_is_label`): an `assembly` block that makes an external call is planned as
   `assembly`, so denying `external` alone admits it. The goal does not claim otherwise.
-/

namespace Solidity.HuntPartialVerification

open Solidity Solidity.Frontend.Havoc
open Lean (Json)

def C : Contract := contract!{ uint c; }

variable {Γ Γ' Δ : Ctx}

def one : PrimTy.uint.Denote := PrimTy.ofLit .uint 1 rfl

/-- The row "`n`, the last local declared, is `v`" on every run that returns. -/
def Ends {H : HTy} (v : Int) (r : TRes (Out C H (.val .uint :: Γ))) : Prop :=
  ∀ o, r = .ok o → (TEnv.get .here o.st.env).1 = v

/-- `uint[] memory p = new uint[](1);` -/
def alloc : Prog C Γ (.mem bytesR :: Γ) :=
  .cons (.declMem bytesR (.user "p") (some (.newArr (.lit 1 rfl) rfl)) rfl rfl) .nil

theorem alloc_run (σ : State C Γ) : (alloc (Γ := Γ)).runR σ =
    .ok ⟨σ.allocPush (zerosObj σ.H 1 (by decide)), List.prefix_append _ _⟩ := by
  show TRun.seq (TRun.declMem bytesR (some (.newArr (.lit 1 rfl) rfl)) rfl)
    (Prog.runR (C := C) .nil) σ = _
  unfold TRun.seq
  rw [show TRun.declMem bytesR (some (.newArr (.lit 1 rfl) rfl)) rfl σ = _ from
    TRun.declMem_newArr_bytes σ 1 (by decide)]
  rfl

/-- A sequence that returns went through a state its first part returns. -/
theorem seq_inv {I : Interp C} {p : HProg C Γ Γ'} {q : HProg C Γ' Δ} {σ : State C Γ}
    {o : Out C σ.H Δ} (h : HProg.Runs I (.seq p q) σ (.ok o)) :
    ∃ (m : Out C σ.H Γ') (o' : Out C m.st.H Δ), HProg.Runs I p σ (.ok m) ∧
      HProg.Runs I q m.st (.ok o') ∧ o = ⟨o'.st, m.ext.trans o'.ext⟩ := by
  generalize hr : (Except.ok o : TRes (Out C σ.H Δ)) = r at h
  cases h with
  | seqErr => cases hr
  | @seqOk _ _ _ _ _ _ m r h₁ h₂ =>
    cases r <;> cases hr
    exact ⟨m, _, h₁, h₂, rfl⟩

theorem hole_inv {I : Interp C} {k : HavocKind} {fp : Footprint Γ} {σ : State C Γ}
    {r : TRes (Out C σ.H Γ)} (h : (HProg.hole k fp).Runs I σ r) : I k fp σ r := by
  cases h; assumption

/-- The filler that does nothing. -/
def idle : Filler C := fun _ _ σ => .ok ⟨σ, List.prefix_refl _⟩

theorem runs_idle (p : HProg C Γ Γ') (σ : State C Γ) (h : (p.fill idle σ).toOption.isSome) :
    ∃ o, p.Runs havoc σ (.ok o) := by
  have hr := (p.fill_runs idle σ).overapprox
    (Filler.conforms_graph (f := idle) fun _ fp σ => fp.leaves_self σ)
  cases hp : p.fill idle σ <;> rw [hp] at h hr <;> cases h
  exact ⟨_, hr⟩

/-- What `HavocPlan` answers for a block: its Yul statements, the references solc lists. -/
def planned (statements refs : String) : Option Frontend.HavocPlan.Plan := do
  let j ← (Json.parse ("{\"nodeType\":\"InlineAssembly\",\"AST\":{\"nodeType\":\"YulBlock\"," ++
    "\"statements\":[" ++ statements ++ "]},\"externalReferences\":[" ++ refs ++ "]}")).toOption
  (Frontend.HavocPlan.assembly j).toOption

/-- `f(args)` as a Yul statement. -/
def yulCall (f args : String) : String :=
  "{\"nodeType\":\"YulExpressionStatement\",\"expression\":{\"nodeType\":\"YulFunctionCall\"," ++
    "\"functionName\":{\"nodeType\":\"YulIdentifier\",\"name\":\"" ++ f ++
    "\"},\"arguments\":[" ++ args ++ "]}}"

namespace Rebind

-- solc 0.8.38's `p := add(p, 0x20)`, `p` declaration 9: accepted, only the local `p` planned
-- (solc's JSON, without the fields the planner does not read).
#guard planned r#"{"nodeType":"YulAssignment","value":{"nodeType":"YulFunctionCall","functionName":
  {"name":"add","nodeType":"YulIdentifier"},"arguments":[{"name":"p","nodeType":"YulIdentifier",
  "src":"107:1:0"},{"nodeType":"YulLiteral","value":"0x20"}]},"variableNames":[{"name":"p",
  "nodeType":"YulIdentifier","src":"98:1:0"}]}"#
  r#"{"declaration":9,"isOffset":false,"isSlot":false,"src":"107:1:0"},
  {"declaration":9,"isOffset":false,"isSlot":false,"src":"98:1:0"}"# == some { locals := [9] }

/-- What `HavocPlan` reads off `assembly { p := add(p, 0x20) }` (`planned`). -/
def fp : Footprint [.mem bytesR] := { locals := [⟨_, .here⟩] }

/-- `uint n = p.length;` -/
def rest : Prog C [.mem bytesR] [.val .uint, .mem bytesR] :=
  .cons (.declLocal .uint (.user "n") (some (.mlen (.var .here rfl) rfl))) .nil

def body : HProg C [] [.val .uint, .mem bytesR] :=
  .seq (.prog alloc) (.seq (.hole .assembly fp) (.prog rest))

theorem rest_run (hp : Heap [bytesR]) (hl : ∀ r, hp.len (R := bytesR) r .dyn = 1)
    (σ : State C [.mem bytesR]) (hH : σ.H = [bytesR]) (hh : HEq σ.heap hp) :
    Ends 1 (rest.runR σ) := by
  obtain ⟨st, H, heap, env, net, bal, tx⟩ := σ
  subst hH
  cases hh
  obtain ⟨p, u⟩ := env
  cases p <;> rintro o ⟨⟩
  exact congrArg Nat.cast (hl _)

theorem row (σ : State C []) (hσ : σ.H = []) (r : TRes (Out C σ.H _))
    (h : body.Runs havoc σ r) : Ends 1 r := by
  rintro o rfl
  obtain ⟨m, o', h₁, h₂, rfl⟩ := seq_inv h
  obtain ⟨m', o'', h₃, h₄, rfl⟩ := seq_inv h₂
  rw [runs_prog_iff, alloc_run] at h₁
  cases h₁
  have hm := (hole_inv h₃).2.2.2.1 rfl
  obtain ⟨st, H, heap, env, net, bal, tx⟩ := σ
  subst hσ
  refine rest_run _ (fun r => ?_) _ hm.1 hm.2 _ ((runs_prog_iff _ _ _ _).mp h₄).symm
  obtain ⟨i, hi⟩ := r
  match i, hi with
  | 0, _ => with_unfolding_all rfl

/-- The row is not vacuous: with a hole that does nothing the body returns. -/
theorem returns : ∃ o, body.Runs havoc (State.init C) (.ok o) :=
  runs_idle body _ (by decide +kernel)

end Rebind

namespace FreePtr

-- solc 0.8.38's `mstore(0x40, p)`, `p` declaration 9: accepted, only memory planned.
#guard planned (yulCall "mstore" r#"{"nodeType":"YulLiteral","value":"0x40"},
  {"name":"p","nodeType":"YulIdentifier","src":"111:1:0"}"#)
  r#"{"declaration":9,"isOffset":false,"isSlot":false,"src":"111:1:0"}"# == some { memory := true }

/-- What `HavocPlan` reads off `assembly { mstore(0x40, p) }` (`planned`). -/
def fp : Footprint [.mem bytesR] := { memory := true }

/-- `p[0] = 7; uint n = q[0];` -/
def use : Prog C [.mem bytesR, .mem bytesR] [.val .uint, .mem bytesR, .mem bytesR] :=
  .cons (.assignMem (.index .dyn (.var (.there .here) rfl) (.simple (.lit 0 rfl)))
    (.val (.simple (.lit 7 rfl)))) <|
  .cons (.declLocal .uint (.user "n")
    (some (.readMem (.index .dyn (.var .here rfl) (.simple (.lit 0 rfl)))))) .nil

def body : HProg C [] [.val .uint, .mem bytesR, .mem bytesR] :=
  .seq (.prog alloc) (.seq (.hole .assembly fp) (.seq (.prog alloc) (.prog use)))

/-- The element `q[0]` of the fresh `q` is 0 whatever is written to an older object. -/
theorem fresh_zero (σ : State C [.mem bytesR]) (p : HRef σ.H bytesR)
    (o : MObj (σ.H ++ [bytesR]) bytesR) :
    ((σ.allocPush (zerosObj σ.H 1 (by decide))).heap.set (p.wk (List.prefix_append _ _)) o).index
      (σ.alloc (zerosObj σ.H 1 (by decide))).2 .dyn (PrimTy.ofLit .uint 0 rfl) =
        some (PrimTy.ofLit .uint 0 rfl) := by
  have hp : p.id < σ.H.length := (List.getElem?_eq_some_iff.mp p.get?).1
  unfold Heap.index
  rw [Heap.get_set_ne _ _ _ (show p.id ≠ σ.H.length by omega), State.allocPush_get,
    MObj.elems_dyn]
  rfl

theorem use_run (σ : State C [.mem bytesR]) :
    Ends 0 (use.runR (σ.allocPush (zerosObj σ.H 1 (by decide)))) := by
  intro o ho
  have hw := fresh_zero σ
  obtain ⟨st, H, heap, ⟨p, u⟩, net, bal, tx⟩ := σ
  cases p with
  | none => cases ho
  | some p =>
    rw [Prog.runR_eq] at ho
    simp only [use, Prog.runC, Stmt.runC, TRun.seq] at ho
    split at ho
    · obtain ⟨_, hv, hm⟩ := tbind_ok_inv ‹TRun.assignMem _ _ _ = _›
      obtain ⟨a, ha, hm⟩ := tbind_ok_inv hm
      cases hv; cases ha
      obtain ⟨hp, hs, ⟨⟩⟩ := tbind_ok_inv hm
      replace hs := TRes.ofOpt_ok hs
      simp only [Heap.writeAddr, Heap.setIndex] at hs
      split at hs <;> cases hs
      obtain ⟨m', hm', rfl⟩ := tmap_ok_inv ho
      split at hm' <;> cases hm'
      obtain ⟨y, hy, ⟨⟩⟩ := tbind_ok_inv ‹TRun.declLocal _ _ _ = _›
      obtain ⟨b, ⟨⟩, hy⟩ := tbind_ok_inv hy
      cases (TRes.ofOpt_ok hy).symm.trans (hw p _)
      rfl
    · cases ho

theorem row (σ : State C []) (r : TRes (Out C σ.H _)) (h : body.Runs havoc σ r) :
    Ends 0 r := by
  rintro o rfl
  obtain ⟨m, o', _, h₂, rfl⟩ := seq_inv h
  obtain ⟨m', o'', _, h₄, rfl⟩ := seq_inv h₂
  obtain ⟨w, o₃, h₅, h₆, rfl⟩ := seq_inv h₄
  rw [runs_prog_iff, alloc_run] at h₅
  cases h₅
  exact use_run _ _ ((runs_prog_iff _ _ _ _).mp h₆).symm

theorem returns : ∃ o, body.Runs havoc (State.init C) (.ok o) :=
  runs_idle body _ (by decide +kernel)

end FreePtr

/-! ## 1. Effects outside the footprint -/

/-- An outcome outside the footprint is no conforming reading's. -/
theorem escapes {I : Interp C} {k : HavocKind} {fp : Footprint Γ} {σ : State C Γ}
    {r : TRes (Out C σ.H Γ)} (h : I k fp σ r) (hr : ¬ fp.Outcome σ r) : ¬ I.Conforms :=
  fun hI => hr (hI _ _ _ _ h)

/-- The outcome that returns `σ'` over the heap typing of `σ`. -/
abbrev Same (fp : Footprint Γ) (σ σ' : State C Γ) (h : σ.H = σ'.H) : Prop :=
  fp.Outcome σ (.ok ⟨σ', h ▸ List.prefix_refl _⟩)

/-- A change of the transaction, storage, balances or memory contents is an outcome exactly when
the footprint has that part or the part is unchanged, over the same heap typing; none covers the
transaction. -/
theorem world_iff (fp : Footprint Γ) (σ : State C Γ) (tx : TTx) (st : Storage C) (nt : Ledger)
    (b : PrimTy.uint.Denote) (hp : Heap σ.H) :
    Same fp σ { σ with tx, storage := st, net := nt, selfBalance := b, heap := hp } rfl ↔
      tx = σ.tx ∧ (fp.storage = false → st = σ.storage) ∧
      (fp.balances = false → nt = σ.net ∧ b = σ.selfBalance) ∧
      (fp.memory = false → hp = σ.heap) :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, fun hm => eq_of_heq (h.2.2.2.1 hm).2⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, fun hm => ⟨rfl, heq_of_eq (h.2.2.2 hm)⟩,
      fun t _ _ => (LTy.TDenote.wk_self _ t _).symm⟩⟩

/-- The same for a local: a word, or the reference a memory or storage pointer holds. -/
theorem local_iff (fp : Footprint Γ) (σ : State C Γ) {t : LTy} (i : Idx Γ t)
    (v : t.TDenote C σ.H) :
    Same fp σ (σ.setLocal i v) rfl ↔ (⟨t, i⟩ ∉ fp.locals → v = TEnv.get i σ.env) := by
  constructor
  · intro h hi
    have := h.2.2.2.2 t i hi
    rwa [show TEnv.get i (σ.setLocal i v).env = v from TEnv.get_set i v σ.env,
      LTy.TDenote.wk_self] at this
  · intro h
    refine ⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, HEq.rfl⟩, fun u j hj => ?_⟩
    rw [LTy.TDenote.wk_self]
    by_cases hij : i.toNat = j.toNat
    · have h1 := Idx.getElem?_toNat i
      have h2 := Idx.getElem?_toNat j
      cases h1.symm.trans (hij ▸ h2)
      cases Idx.toNat_inj i j hij
      exact (TEnv.get_set i v σ.env).trans (h hj)
    · exact TEnv.get_set_ne i j v σ.env hij

/-- A construct that receives one wei, whatever its footprint says. -/
def receive : Filler C := fun _ _ σ => .ok ⟨{ σ with selfBalance := one }, List.prefix_refl _⟩

/-- The premise `Conforms` is needed: "the balance is 0" holds of an abstraction without
balances and fails for `receive`, which does not conform. -/
theorem premise_needed :
    let σ := State.init C
    let Q : TRes (Out C σ.H []) → Prop := fun r => ∀ o, r = .ok o → o.st.selfBalance.1 = 0
    (∀ r, (HProg.hole .assembly {}).Runs havoc σ r → Q r) ∧
      ¬ Q ((HProg.hole .assembly {}).fill receive σ) ∧ ¬ Filler.Conforms receive := by
  refine ⟨?_, fun h => absurd (h _ rfl) (by decide), fun h => ?_⟩
  · rintro _ h o rfl
    rw [((hole_inv h).2.2.1 rfl).2]; rfl
  · exact absurd (congrArg Subtype.val ((h .assembly {} (State.init C)).2.2.1 rfl).2) (by decide)

/-! ## 2. Holes that halt, end the call, or never end -/

/-- Every halt of a hole, divergence and revert data included, is a run of what it starts. -/
theorem halts_run (k : HavocKind) (fp : Footprint Γ) (q : HProg C Γ Δ) (σ : State C Γ)
    (e : THalt) : HProg.Runs havoc (.seq (.hole k fp) q) σ (.error e) :=
  .seqErr (.hole trivial)

def setN : Prog C [.val .uint] [.val .uint] :=
  .cons (.assignLocal .here (.simple (.lit 5 rfl))) .nil

/-- No outcome ends the call successfully at the hole: whatever `{hole} n = 5;` abstracts, a run
that returns has `n = 5`, where solc's `assembly { return(0, 0x20) } n = 5;` returns 0 in the
runs of the header. -/
theorem no_early_return (k : HavocKind) (fp : Footprint [.val .uint])
    (σ : State C [.val .uint]) (r : TRes (Out C σ.H _))
    (h : HProg.Runs havoc (.seq (.hole k fp) (.prog setN)) σ r) : Ends 5 r := by
  rintro o rfl
  obtain ⟨m, o', _, h₂, rfl⟩ := seq_inv h
  cases (runs_prog_iff _ _ _ _).mp h₂
  rfl

#guard ["return", "stop", "selfdestruct"].all fun f => planned (yulCall f "") "" == none

/-- The reading of a construct that never ends and is given no outcome. -/
def silent : Interp C := fun _ _ _ _ => False

/-- It conforms and has no run, so only claims about each run transfer: that some run exists does
not, though the abstraction always has one. -/
theorem existence_not_transferred (k : HavocKind) (fp : Footprint Γ) (σ : State C Γ) :
    Interp.Conforms silent ∧ (∃ r, (HProg.hole k fp).Runs havoc σ r) ∧
      ¬ ∃ r, (HProg.hole k fp).Runs silent σ r :=
  ⟨fun _ _ _ _ h => h.elim, ⟨.error .diverge, .hole trivial⟩, fun ⟨_, h⟩ => hole_inv h⟩

/-! ## 3. A callback that pays -/

/-- The world a callback from `payer` with `v` wei enters: storage kept (the transaction is the
same), the payment credited as by `World.enter` but without its overflow failure, fresh memory. -/
def entered (σ : State C Γ) (payer v : PrimTy.uint.Denote) : State C [] :=
  { storage := σ.storage, H := [], heap := Heap.empty, env := ()
    net := Semantics.setBy payer ((Semantics.lookupBy payer σ.net).getD 0 + v.1) σ.net
    selfBalance := uintOfNat (σ.selfBalance.1 + v.1).toNat
    tx := { σ.tx with msgSender := payer, msgValue := v } }

/-- A callee that calls back into `P` with `v` wei, then returns, or propagates its halt. -/
def callback (payer v : PrimTy.uint.Denote) (P : Prog C [] Δ) : TStep C Γ Γ := fun σ =>
  (P.runR (entered σ payer v)).map fun o =>
    ⟨σ.havoc o.st.storage o.st.net o.st.selfBalance, List.prefix_refl _⟩

/-- Whatever the callback runs and pays, its result is an outcome of the call's footprint. -/
theorem callback_covered (memory : Bool) (xs : List ((t : LTy) × Idx Γ t))
    (payer v : PrimTy.uint.Denote) (P : Prog C [] Δ) (σ : State C Γ) :
    (Footprint.call memory xs).Outcome σ (callback payer v P σ) := by
  unfold callback
  cases P.runR (entered σ payer v) with
  | error => trivial
  | ok o => exact Footprint.leaves_havoc _ rfl rfl σ _ _ _

/-- The payment is seen: from no funds, an empty callback paying 1 wei leaves the balance 1, and
the footprint without balances refuses it. -/
theorem payment (fp : Footprint []) (hb : fp.balances = false) :
    (∃ o, callback one one (.nil : Prog C [] []) (State.init C) = .ok o ∧
      o.st.selfBalance.1 = 1) ∧
    ¬ fp.Outcome (State.init C) (callback one one (.nil : Prog C [] []) (State.init C)) :=
  ⟨⟨_, rfl, by decide⟩,
    fun h => absurd (congrArg Subtype.val (h.2.2.1 hb).2) (by decide)⟩

/-! ## 4. Memory writes and references held in locals -/

/-- A local reference outside the footprint keeps its object's identity, whatever is written to
memory; what the object holds is not kept (`contents_change`). -/
theorem reference_kept (fp : Footprint Γ) (σ : State C Γ) (o : Out C σ.H Γ) (h : fp.Leaves σ o)
    {R : RefTy} (i : Idx Γ (.mem R)) (hi : ⟨_, i⟩ ∉ fp.locals) :
    (TEnv.get i o.st.env : Option (HRef o.st.H R)).map HRef.id =
      (TEnv.get i σ.env : Option (HRef σ.H R)).map HRef.id := by
  rw [h.2.2.2.2 _ i hi]
  show Option.map _ (Option.map _ _) = _
  rw [Option.map_map]; rfl

def first : Val C [.mem bytesR] .uint :=
  .readMem (.index .dyn (.var .here rfl) (.simple (.lit 0 rfl)))

/-- With memory in the footprint and `p` outside it, `p[0]` may go from 0 to 7: a claim on what a
kept reference reads is not provable. -/
theorem contents_change (σ : State C []) :
    let σ₀ := σ.allocPush (zerosObj σ.H 1 (by decide))
    ∃ hp : Heap σ₀.H, Same { memory := true } σ₀ (σ₀.withHeap hp) rfl ∧
      first.evalT σ₀ = .ok (PrimTy.ofLit .uint 0 rfl) ∧
      first.evalT (σ₀.withHeap hp) = .ok (PrimTy.ofLit .uint 7 rfl) := by
  let o : MObj σ.H bytesR := ⟨[PrimTy.ofLit .uint 7 rfl], (by decide : 1 < 2 ^ 256)⟩
  have read (o : MObj σ.H bytesR) (w : PrimTy.uint.Denote)
      (h : (MObj.elems .dyn (MObj.wk (List.prefix_append σ.H [bytesR]) bytesR o))[0]? = some w) :
      first.evalT (σ.allocPush o) = .ok w := by
    show (TRes.ofOpt ((σ.allocPush o).heap.index (σ.alloc o).2 .dyn (PrimTy.ofLit .uint 0 rfl)) :
      TRes _) = _
    unfold Heap.index
    rw [State.allocPush_get]
    exact congrArg TRes.ofOpt h
  refine ⟨(σ.heap.alloc o).1, (world_iff _ _ _ _ _ _ _).mpr
    ⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, nofun⟩, read _ _ ?_, read o _ ?_⟩ <;>
    rw [MObj.elems_dyn] <;> rfl

/-! ## 5. Kinds and holes -/

/-- A body without holes, defined apart from `HProg.kinds`. -/
inductive HoleFree : {Γ Γ' : Ctx} → HProg C Γ Γ' → Prop where
  | prog {Γ Γ' : Ctx} (P : Prog C Γ Γ') : HoleFree (.prog P)
  | seq {Γ Γ₁ Γ₂ : Ctx} {p : HProg C Γ Γ₁} {q : HProg C Γ₁ Γ₂} :
      HoleFree p → HoleFree q → HoleFree (.seq p q)
  | ite {Γ Γ₁ Γ₂ : Ctx} {c : Val C Γ .bool} {h₁ : Ext Γ Γ₁} {t : HProg C Γ Γ₁} {h₂ : Ext Γ Γ₂}
      {e : HProg C Γ Γ₂} : HoleFree t → HoleFree e → HoleFree (.ite c h₁ t h₂ e)
  | block {Γ Γ₁ : Ctx} {h : Ext Γ Γ₁} {b : HProg C Γ Γ₁} : HoleFree b → HoleFree (.block h b)

/-- The list of kinds is empty exactly when the body has no hole. -/
theorem kinds_nil_iff (p : HProg C Γ Γ') : p.kinds = [] ↔ HoleFree p := by
  constructor
  · intro h
    induction p <;> simp only [HProg.kinds, List.append_eq_nil_iff, reduceCtorEq] at h <;>
      constructor <;> simp_all only [true_implies]
  · intro h
    induction h <;> simp_all only [HProg.kinds, List.append_nil]

/-- A body whose list is empty reads no hole: any two readings give it the same runs. -/
theorem kinds_nil_runs {p : HProg C Γ Γ'} (hp : p.kinds = []) (I J : Interp C) {σ : State C Γ}
    {r : TRes (Out C σ.H Γ')} (h : p.Runs I σ r) : p.Runs J σ r := by
  replace hp := (kinds_nil_iff p).mp hp
  induction h with
  | prog P σ => exact .prog P σ
  | hole => cases hp
  | seqOk _ _ ih₁ ih₂ => cases hp with | seq a b => exact .seqOk (ih₁ a) (ih₂ b)
  | seqErr _ ih => cases hp with | seq a b => exact .seqErr (ih a)
  | iteErr hc => exact .iteErr hc
  | iteThen hc hv _ ih => cases hp with | ite a b => exact .iteThen hc hv (ih a)
  | iteElse hc hv _ ih => cases hp with | ite a b => exact .iteElse hc hv (ih b)
  | block _ ih => cases hp with | block a => exact .block (ih a)

/-- `if (false) { hole }` -/
def dead (k : HavocKind) (fp : Footprint Γ) : HProg C Γ Γ :=
  .ite (.simple (.bool false)) .refl (.hole k fp) .refl (.prog .nil)

/-- The converse on runs fails, on the safe side: `dead` lists its kind, yet it only returns the
state it started from. -/
theorem dead_kinds (k : HavocKind) (fp : Footprint Γ) (σ : State C Γ)
    (r : TRes (Out C σ.H Γ)) (h : (dead k fp).Runs havoc σ r) :
    (dead (Γ := Γ) k fp).kinds = [k] ∧ r = .ok ⟨σ, List.prefix_refl _⟩ := by
  refine ⟨rfl, ?_⟩
  cases h with
  | iteErr hc => cases hc
  | iteThen hc hv => cases hc; cases hv
  | iteElse _ _ h => rw [runs_prog_iff] at h; subst h; rfl

/-! ## 6. The policy -/

/-- The policy admits a list exactly when no used kind is denied. -/
theorem allows_iff (deny used : List HavocKind) :
    HavocKind.allows deny used = true ↔ ∀ k ∈ used, k ∉ deny := by
  simp [HavocKind.allows]

/-- A kind is a label: it changes no run, so the policy is as good as the labels it is given. -/
theorem kind_is_label (k k' : HavocKind) (fp : Footprint Γ) (σ : State C Γ)
    (r : TRes (Out C σ.H Γ)) :
    (HProg.hole k fp).Runs havoc σ r ↔ (HProg.hole k' fp).Runs havoc σ r :=
  ⟨fun h => .hole (I := havoc) (k := k') (show fp.Outcome σ r from hole_inv h),
    fun h => .hole (I := havoc) (k := k) (show fp.Outcome σ r from hole_inv h)⟩

-- A block that calls out is planned as `assembly`, balances and all: `external` is never listed.
#guard (planned (yulCall "call" "") "").map (·.describe) ==
  some "havoc=assembly of {storage, balances, memory}"

open Lean Elab Command in
run_elab do
  for target in [``Rebind.row, ``Rebind.returns, ``FreePtr.row, ``FreePtr.returns, ``escapes,
      ``world_iff, ``local_iff, ``premise_needed, ``halts_run, ``no_early_return,
      ``existence_not_transferred, ``callback_covered, ``payment, ``reference_kept,
      ``contents_change, ``kinds_nil_iff, ``kinds_nil_runs, ``dead_kinds, ``allows_iff,
      ``kind_is_label] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntPartialVerification
