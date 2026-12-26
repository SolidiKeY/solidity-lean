import Solidity.Frontend.SolcJson.HavocSound
import Solidity.Semantics.AllocBytes
import Solidity.Syntax.Contract
import Solidity.Syntax.Splice

/-!
# An assembly block that may write memory

A client of `Solidity.Goals.partialVerificationSound`. Variants A and B run

```solidity
uint[] memory xs = new uint[](1); xs[0] = 7; uint y = xs[0];
assembly { … }        // abstracted: a hole that may write memory only
saved = xs[0];        // variant A        saved = y;   // variant B
```

* A: the claim `saved == 7` fails for the abstraction (`variantA_fails`), at
  the outcome `variantA_outcome`: the block overwrites `xs[0]` with `8`.
* B: every returning outcome has `saved == 7` (`variantB_saved`), so the body
  run with any conforming filler has it if it returns (`variantB_transfers`).
* In both, the hole keeps storage, balances and scalar locals
  (`variantA_hole_keeps`, `variantB_hole_keeps`).
* C: A with a hole that may not write memory: the claim holds
  (`variantC_saved`; it returns, `variantC_returns`), so the footprint is what
  decides.

**A memory reference held in a local** is carried along the heap's growth: a
hole that may not assign the local `xs` leaves it the same identity, weakened
to the grown heap typing (`hole_carries_ref`, `HRef.wk`); it says nothing of
the object there, which a hole with memory in its footprint may change.
`hole_grows` is a run in which the heap grows under `xs`.
-/

namespace Solidity.Examples.PartialVerification.MemoryHole

open Solidity Solidity.Frontend.Havoc

def Hole : Contract := contract!{ uint saved; }

local instance : InContract := ⟨Hole⟩

/-! ## The bodies -/

/-- The locals at the hole: `uint y`, `uint[] memory xs`. -/
abbrev Locals : Ctx := [.val .uint, .mem (.array (.prim .uint))]

/-- Allocate, write the literal, read the element into a local. -/
abbrev setup : Prog Hole [] Locals :=
  sol{ uint[] memory xs = new uint[](1); xs[0] = 7; uint y = xs[0]; }

/-- `xs[0]` -/
abbrev element : Val Hole Locals .uint :=
  .readMem (.index .dyn (.var (.there .here) rfl) (.simple (.lit 0 rfl)))

/-- `y` -/
abbrev copied : Val Hole Locals .uint := .simple (.local .here)

/-- `saved = v;` -/
abbrev store {Γ : Ctx} (v : Val Hole Γ .uint) : Prog Hole Γ Γ :=
  .cons (.assign (.root "saved" rfl) (.val v)) .nil

example : setup.toStr [] =
    "uint[] memory xs = new uint[](1); xs[0] = 7; uint y = xs[0];" := rfl
example : (store element).toStr [.user "y", .user "xs"] = "saved = xs[0];" := rfl
example : (store copied).toStr [.user "y", .user "xs"] = "saved = y;" := rfl

/-- The abstracted body: an assembly hole of footprint `fp`, then `saved = v;`. -/
def body (fp : Footprint Locals) (v : Val Hole Locals .uint) : HProg Hole [] Locals :=
  .seq (.prog setup) (.seq (.hole .assembly fp) (.prog (store v)))

/-- The block may write memory, and nothing else. -/
abbrev memoryOnly {Γ : Ctx} : Footprint Γ := { memory := true }

/-- The element is read after the hole. -/
abbrev variantA := body memoryOnly element
/-- The element is read before the hole. -/
abbrev variantB := body memoryOnly copied
/-- Variant A, the block without memory in its footprint. -/
abbrev variantC := body {} element

/-! ## The claim -/

/-- The word `n`. -/
abbrev word (n : Nat) (h : PrimTy.uint.inRange n = true := by decide) : PrimTy.uint.Denote := ⟨n, h⟩

/-- `saved == w` in a state. -/
def SavedIs {Γ : Ctx} (w : PrimTy.uint.Denote) (σ : State Hole Γ) : Prop :=
  (Val.read (.root "saved" rfl) : Val Hole Γ .uint).evalT σ = .ok w

/-- `saved == w` in every outcome that returns; a halt is allowed. -/
def Claim {H : HTy} {Γ : Ctx} (w : PrimTy.uint.Denote) : TRes (Out Hole H Γ) → Prop
  | .error _ => True
  | .ok o => SavedIs w o.st

/-! ## The supported pieces, run -/

/-- The storage in which `saved` holds `w`. -/
def savedStorage (w : PrimTy.uint.Denote) : Storage Hole := .cons (.prim w) .nil

/-- The one-element array `[w]`. -/
abbrev single (H : HTy) (w : PrimTy.uint.Denote) : MObj H bytesR :=
  wordsObj H [w] (show 1 < 2 ^ 256 by decide)

/-- The state at the hole, from `σ`: `xs` a fresh object `[w]`, `y` is `7`. -/
def atHole (σ : State Hole []) (w : PrimTy.uint.Denote) : State Hole Locals :=
  (σ.allocPush (single σ.H w)).push (t := .val .uint) (word 7)

/-- `xs[0]`, `xs` the innermost local, right after the allocation. -/
theorem element_alloc (σ : State Hole []) (w : PrimTy.uint.Denote) :
    (Val.readMem (.index .dyn (.var .here rfl) (.simple (.lit 0 rfl))) :
      Val Hole [.mem bytesR] .uint).evalT (σ.allocPush (single σ.H w)) = .ok w := by
  show TRes.ofOpt ((MObj.elems .dyn ((σ.allocPush (single σ.H w)).heap.get
    (σ.alloc (single σ.H w)).2))[0]?) = _
  rw [State.allocPush_get, MObj.elems_dyn]
  rfl

theorem element_atHole (σ : State Hole []) (w : PrimTy.uint.Denote) :
    element.evalT (atHole σ w) = .ok w := element_alloc σ w

/-- `xs[0] = w;` at the hole overwrites the element. -/
theorem overwrite_atHole (σ : State Hole []) (v w : PrimTy.uint.Denote) :
    TRun.assignMem (.index .dyn (.var (.there .here) rfl) (.simple (.lit 0 rfl)))
      (.val (.simple (.lit w.1 w.2))) (atHole σ v) =
      .ok ⟨atHole σ w, List.prefix_refl _⟩ := by
  have hg : TEnv.get (.there .here : Idx Locals (.mem bytesR)) (atHole σ v).env =
      (some (σ.alloc (single σ.H v)).2 : Option (HRef _ bytesR)) := rfl
  have hr : (atHole σ v).heap.get (σ.alloc (single σ.H v)).2 =
      MObj.wk (List.prefix_append σ.H [bytesR]) bytesR (single σ.H v) := State.allocPush_get σ _
  have hs : (atHole σ v).heap.set (σ.alloc (single σ.H v)).2
      (MObj.wk (List.prefix_append σ.H [bytesR]) bytesR (MObj.setElem .dyn (single σ.H v) 0 w)) =
      (σ.heap.alloc (single σ.H w)).1 := by
    rw [MObj.setElem_dyn]
    exact State.allocPush_set σ (single σ.H v) (single σ.H w)
  have h0 : (Simple.lit 0 rfl : Simple Hole Locals .uint).evalT (atHole σ v) = word 0 := rfl
  have hl : (word 0).1.toNat < (single σ.H v).1.length := Nat.one_pos
  simp only [TRun.assignMem, MSrc.mvalT, Val.evalT, MLoc.addrT, MPath.mvalT, hg, h0, bind,
    Except.bind, pure, Except.pure, Heap.writeAddr, Heap.setIndex, hr, MObj.wk_bytes_len, if_pos hl,
    MObj.setElem_wk_bytes, TRes.ofOpt]
  exact congrArg (fun hp => (Except.ok ⟨(atHole σ v).withHeap hp, List.prefix_refl _⟩ :
    TRes (Out Hole (atHole σ v).H Locals))) hs

theorem setup_run (σ : State Hole []) :
    setup.runR σ = .ok ⟨atHole σ (word 7), List.prefix_append _ _⟩ := by
  have h₁ : TRun.declMem bytesR (some (.newArr (.lit 1 rfl) rfl)) rfl σ =
      .ok ⟨σ.allocPush (zerosObj σ.H 1 (by decide)), List.prefix_append _ _⟩ :=
    TRun.declMem_newArr_bytes σ 1 (by decide)
  have h₂ : TRun.assignMem (.index .dyn (.var .here rfl) (.simple (.lit 0 rfl)))
      (.val (.simple (.lit 7 rfl))) (σ.allocPush (zerosObj σ.H 1 (by decide))) =
      .ok ⟨σ.allocPush (single σ.H (word 7)), List.prefix_refl _⟩ := by
    have h := TRun.assignMem_litWrite σ (zerosObj σ.H 1 (by decide)) 0 (by decide) 7
      (show 0 < 1 by decide)
    rw [MObj.setElem_dyn] at h
    exact h
  have h₃ : TRun.declLocal .uint (some (.readMem (.index .dyn (.var .here rfl)
      (.simple (.lit 0 rfl))))) (σ.allocPush (single σ.H (word 7))) =
      .ok ⟨atHole σ (word 7), List.prefix_refl _⟩ := by
    simp only [TRun.declLocal, element_alloc]
    rfl
  simp only [setup, Prog.runR_eq, Prog.runC, Stmt.runC, TRun.seq, h₁, h₂, h₃, TRun.nil, Except.map]

theorem store_run {Γ : Ctx} {σ : State Hole Γ} {v : Val Hole Γ .uint} {w : PrimTy.uint.Denote}
    (h : v.evalT σ = .ok w) :
    (store v).runR σ = .ok ⟨σ.withStorage (savedStorage w), List.prefix_refl _⟩ := by
  rcases σ with ⟨st, _, _, _, _, _, _⟩
  rcases st with _ | ⟨x, y⟩
  cases x
  cases y
  simp only [Prog.runR_eq, Prog.runC, Stmt.runC, TRun.seq, TRun.nil, TRun.assign, Src.valueT, h,
    bind, Except.bind]
  rfl

theorem savedIs_store {Γ : Ctx} (σ : State Hole Γ) (w : PrimTy.uint.Denote) :
    SavedIs w (σ.withStorage (savedStorage w)) := rfl

/-! ## The hole -/

/-- A returning run of a sequence is a returning run of each part. -/
theorem seq_ok_inv {C : Contract} {I : Interp C} {Γ Γ₁ Γ₂ : Ctx} {p : HProg C Γ Γ₁}
    {q : HProg C Γ₁ Γ₂} {σ : State C Γ} {o : Out C σ.H Γ₂} (h : (HProg.seq p q).Runs I σ (.ok o)) :
    ∃ (o₁ : Out C σ.H Γ₁) (o₂ : Out C o₁.st.H Γ₂),
      p.Runs I σ (.ok o₁) ∧ q.Runs I o₁.st (.ok o₂) ∧ o.st = o₂.st := by
  generalize hr : (Except.ok o : TRes _) = r at h
  cases h with
  | seqErr _ => cases hr
  | @seqOk _ _ _ _ _ _ o₁ r hp hq =>
    cases r with
    | error _ => cases hr
    | ok o₂ => cases hr; exact ⟨o₁, o₂, hp, hq, rfl⟩

/-- What a step that keeps storage, balances and the scalar locals leaves. -/
def Keeps {C : Contract} {Γ : Ctx} (σ τ : State C Γ) : Prop :=
  τ.storage = σ.storage ∧ τ.net = σ.net ∧ τ.selfBalance = σ.selfBalance ∧
    ∀ (p : PrimTy) (i : Idx Γ (.val p)), TEnv.get i τ.env = TEnv.get i σ.env

/-- A returning hole that may write memory only keeps the rest. -/
theorem hole_keeps {C : Contract} {Γ : Ctx} {k : HavocKind} {σ : State C Γ} {o : Out C σ.H Γ}
    (h : (HProg.hole k memoryOnly).Runs havoc σ (.ok o)) : Keeps σ o.st := by
  cases h with
  | hole h =>
    obtain ⟨_, hs, hb, _, hl⟩ := h
    exact ⟨hs rfl, (hb rfl).1, (hb rfl).2, fun p i => hl _ i (List.not_mem_nil)⟩

/-- **How a memory reference in a local is carried**: a returning hole that
may not assign the local leaves it the same reference, weakened along the
growth of the heap typing, so the same identity. -/
theorem hole_carries_ref {C : Contract} {Γ : Ctx} {R : RefTy} {k : HavocKind} {fp : Footprint Γ}
    {σ : State C Γ} {o : Out C σ.H Γ} (h : (HProg.hole k fp).Runs havoc σ (.ok o))
    (xs : Idx Γ (.mem R)) (hx : (⟨_, xs⟩ : (t : LTy) × Idx Γ t) ∉ fp.locals) {r : HRef σ.H R}
    (hr : TEnv.get xs σ.env = some r) :
    TEnv.get xs o.st.env = some (r.wk o.ext) ∧ (r.wk o.ext).id = r.id := by
  cases h with
  | hole h => exact ⟨(h.2.2.2.2 _ xs hx).trans (by rw [hr]; rfl), rfl⟩

/-- A returning run of a body: the state at the hole is `atHole σ 7`, the
hole leaves `o`, and the store runs from there. -/
theorem body_ok_inv {fp : Footprint Locals} {v : Val Hole Locals .uint} {σ : State Hole []}
    {o : Out Hole σ.H Locals} (h : (body fp v).Runs havoc σ (.ok o)) :
    ∃ (o₁ : Out Hole (atHole σ (word 7)).H Locals) (o₂ : Out Hole o₁.st.H Locals),
      (HProg.hole .assembly fp).Runs havoc (atHole σ (word 7)) (.ok o₁) ∧
      (store v).runR o₁.st = .ok o₂ ∧ o.st = o₂.st := by
  obtain ⟨a, b, ha, hb, e⟩ := seq_ok_inv h
  rw [runs_prog_iff, setup_run] at ha
  cases ha
  obtain ⟨o₁, o₂, h₁, h₂, e'⟩ := seq_ok_inv hb
  exact ⟨o₁, o₂, h₁, ((runs_prog_iff ..).1 h₂).symm, e.trans e'⟩

/-- In a returning run, `saved` is what the stored value reads after the hole. -/
theorem body_saved {fp : Footprint Locals} {v : Val Hole Locals .uint} {σ : State Hole []}
    {w : PrimTy.uint.Denote}
    (hv : ∀ o₁ : Out Hole (atHole σ (word 7)).H Locals,
      fp.Leaves (atHole σ (word 7)) o₁ → v.evalT o₁.st = .ok w)
    (r : TRes (Out Hole σ.H Locals)) (h : (body fp v).Runs havoc σ r) : Claim w r := by
  cases r with
  | error _ => trivial
  | ok o =>
    obtain ⟨o₁, o₂, h₁, h₂, e⟩ := body_ok_inv h
    cases h₁ with
    | hole h₁ =>
      rw [store_run (hv o₁ h₁)] at h₂
      cases h₂
      show SavedIs w o.st
      rw [e]
      exact savedIs_store _ _

/-- The hole of a returning run of a body with a memory-only hole keeps
storage, balances and the scalar locals. -/
def HoleKeeps (v : Val Hole Locals .uint) : Prop :=
  ∀ (σ : State Hole []) (o : Out Hole σ.H Locals), (body memoryOnly v).Runs havoc σ (.ok o) →
    ∃ (before : Out Hole σ.H Locals) (after : Out Hole before.st.H Locals)
      (last : Out Hole after.st.H Locals), setup.runR σ = .ok before ∧
      (HProg.hole .assembly memoryOnly).Runs havoc before.st (.ok after) ∧
      (store v).runR after.st = .ok last ∧ o.st = last.st ∧ Keeps before.st after.st

theorem holeKeeps (v : Val Hole Locals .uint) : HoleKeeps v := fun σ _ h => by
  obtain ⟨o₁, o₂, h₁, h₂, e⟩ := body_ok_inv h
  exact ⟨_, o₁, o₂, setup_run σ, h₁, h₂, e, hole_keeps h₁⟩

theorem variantA_hole_keeps : HoleKeeps element := holeKeeps _
theorem variantB_hole_keeps : HoleKeeps copied := holeKeeps _

/-- Allocating is within a memory-only footprint. -/
theorem alloc_leaves {C : Contract} {Γ : Ctx} {R : RefTy} (σ : State C Γ) (x : MObj σ.H R) :
    Footprint.Leaves memoryOnly σ ⟨(σ.alloc x).1, List.prefix_append _ _⟩ :=
  ⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun h => (nomatch h), fun _ i _ => TEnv.get_wk _ i _⟩

/-- The heap may grow in the hole: here by a second array. `xs` keeps the
identity it had, over the longer typing. -/
theorem hole_grows (σ : State Hole []) :
    ∃ o : Out Hole (atHole σ (word 7)).H Locals,
      (HProg.hole .assembly memoryOnly).Runs havoc (atHole σ (word 7)) (.ok o) ∧
      o.st.H = σ.H ++ [bytesR] ++ [bytesR] ∧
      ∃ r : HRef o.st.H bytesR,
        TEnv.get (.there .here : Idx Locals (.mem bytesR)) o.st.env = some r ∧
        r.id = σ.H.length := by
  have h := alloc_leaves (atHole σ (word 7)) (single _ (word 0))
  exact ⟨_, .hole h, rfl, _, h.2.2.2.2 _ (.there .here) List.not_mem_nil, rfl⟩

/-! ## Variant A: the claim fails -/

/-- A write to memory is within a footprint that allows memory. -/
theorem assignMem_outcome {C : Contract} {Γ : Ctx} {T : Ty} (l : MLoc C Γ T) (r : MSrc C Γ T)
    {fp : Footprint Γ} (hm : fp.memory = true) (σ : State C Γ) :
    fp.Outcome σ (TRun.assignMem l r σ) := by
  cases hr : TRun.assignMem l r σ with
  | error _ => trivial
  | ok o =>
    obtain ⟨_, _, hr⟩ := tbind_ok_inv hr
    obtain ⟨_, _, hr⟩ := tbind_ok_inv hr
    obtain ⟨_, _, hr⟩ := tbind_ok_inv hr
    cases hr
    exact ⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun h => by simp [hm] at h,
      fun t _ _ => (LTy.TDenote.wk_self _ t _).symm⟩

/-- `xs[0] = 8;` (what `mstore(add(xs, 32), 8)` is meant to do; no Yul is run
here) at a hole with these locals that may write memory; nothing at others. -/
def overwrite : Filler Hole := fun {Γ} _ fp σ =>
  if h : Γ = Locals ∧ fp.memory = true then
    (h.1 ▸ (TRun.assignMem (.index .dyn (.var (.there .here) rfl) (.simple (.lit 0 rfl)))
      (.val (.simple (.lit 8 rfl))) : TStep Hole Locals Locals) : TStep Hole Γ Γ) σ
  else .ok ⟨σ, List.prefix_refl _⟩

theorem overwrite_conforms : overwrite.Conforms := by
  intro Γ k fp σ
  unfold overwrite
  split
  · rename_i h
    obtain ⟨rfl, hm⟩ := h
    exact assignMem_outcome _ _ hm σ
  · exact fp.leaves_self σ

/-- A body filled by `overwrite`: `xs[0]` is `8` after the block. -/
theorem fill_overwrite {σ : State Hole []} {v : Val Hole Locals .uint} {w : PrimTy.uint.Denote}
    (hv : v.evalT (atHole σ (word 8)) = .ok w) :
    (body memoryOnly v).fill overwrite σ =
      .ok ⟨(atHole σ (word 8)).withStorage (savedStorage w), List.prefix_append _ _⟩ := by
  have ho : overwrite .assembly memoryOnly (atHole σ (word 7)) =
      .ok ⟨atHole σ (word 8), List.prefix_refl (σ.H ++ [bytesR])⟩ := by
    unfold overwrite
    rw [dif_pos ⟨rfl, rfl⟩]
    exact overwrite_atHole σ (word 7) (word 8)
  simp only [body, HProg.fill, TRun.seq, setup_run, ho, store_run hv, Except.map]

/-- **The outcome that breaks the claim**: from any state, `xs` is a fresh
`[8]`, `y` is `7` and `saved` is `8`. -/
theorem variantA_outcome (σ : State Hole []) :
    variantA.Runs havoc σ
      (.ok ⟨(atHole σ (word 8)).withStorage (savedStorage (word 8)), List.prefix_append _ _⟩) := by
  have h := (variantA.fill_runs overwrite σ).overapprox (Filler.conforms_graph overwrite_conforms)
  rwa [fill_overwrite (element_atHole σ (word 8))] at h

/-- `saved == 7` is not a property of the outcomes of variant A, from any state. -/
theorem variantA_fails (σ : State Hole []) :
    ¬ ∀ r, variantA.Runs havoc σ r → Claim (word 7) r := fun h => by
  have h := h _ (variantA_outcome σ)
  have h : (Except.ok (word 8) : TRes PrimTy.uint.Denote) = .ok (word 7) := h
  exact absurd (Except.ok.inj h) (by decide)

/-! ## Variant B: the claim holds, and transfers -/

/-- Every returning outcome of variant B has `saved == 7`. -/
theorem variantB_saved (σ : State Hole []) :
    ∀ r, variantB.Runs havoc σ r → Claim (word 7) r :=
  body_saved fun _ h => congrArg Except.ok (h.2.2.2.2 _ .here List.not_mem_nil)

/-- Variant B run with any conforming filler has `saved == 7` if it returns:
the second clause of the goal, at `variantB_saved`. -/
theorem variantB_transfers (f : Filler Hole) (hf : f.Conforms) (σ : State Hole []) :
    Claim (word 7) (variantB.fill f σ) :=
  have goal : Solidity.Goals.partialVerificationSound := partialVerificationSound_proof
  goal.2.1 Hole f hf [] Locals variantB σ (Claim (word 7)) (variantB_saved σ)

/-- It is not vacuous: with the block that breaks variant A, B returns. -/
theorem variantB_returns (σ : State Hole []) :
    ∃ o, variantB.fill overwrite σ = .ok o ∧ SavedIs (word 7) o.st :=
  ⟨_, fill_overwrite rfl, savedIs_store _ _⟩

/-! ## Variant C: no memory in the footprint -/

/-- States with one heap whose locals agree on `xs` read one element. -/
theorem element_frame {σ : State Hole Locals} {o : Out Hole σ.H Locals}
    (hm : o.st.H = σ.H ∧ HEq o.st.heap σ.heap)
    (hx : TEnv.get (.there .here : Idx Locals (.mem bytesR)) o.st.env =
      LTy.TDenote.wk o.ext _ (TEnv.get (.there .here : Idx Locals (.mem bytesR)) σ.env)) :
    element.evalT o.st = element.evalT σ := by
  obtain ⟨⟨_, H', heap', _, _, _, _⟩, e⟩ := o
  obtain ⟨_, H, heap, _, _, _, _⟩ := σ
  obtain ⟨hH, hh⟩ := hm
  dsimp only at hH hh hx e
  subst hH
  cases hh
  rw [LTy.TDenote.wk_self] at hx
  simp only [Val.evalT, Simple.evalT, MLoc.addrT, MPath.mvalT, hx]
  generalize TEnv.get _ _ = r
  cases r <;> rfl

/-- Any footprint without memory that does not list `xs` proves the claim
that fails for A. -/
theorem noMemory_saved (fp : Footprint Locals) (hm : fp.memory = false)
    (hx : (⟨_, .there .here⟩ : (t : LTy) × Idx Locals t) ∉ fp.locals) (σ : State Hole []) :
    ∀ r, (body fp element).Runs havoc σ r → Claim (word 7) r :=
  body_saved fun _ h => (element_frame (h.2.2.2.1 hm) (h.2.2.2.2 _ _ hx)).trans
    (element_atHole σ (word 7))

/-- Variant A's claim holds once the hole may not write memory. -/
theorem variantC_saved (σ : State Hole []) :
    ∀ r, variantC.Runs havoc σ r → Claim (word 7) r :=
  noMemory_saved {} rfl List.not_mem_nil σ

/-- It is not vacuous: with a block that does nothing, C returns. -/
theorem variantC_returns (σ : State Hole []) :
    ∃ o, variantC.Runs havoc σ (.ok o) ∧ SavedIs (word 7) o.st := by
  have h₁ := (runs_prog_iff havoc setup σ _).2 (setup_run σ).symm
  have h₂ : (HProg.hole .assembly {}).Runs havoc (atHole σ (word 7))
      (.ok ⟨_, List.prefix_refl _⟩) :=
    .hole (Footprint.leaves_self {} (atHole σ (word 7)))
  have h₃ := (runs_prog_iff havoc (store element) _ _).2
    (store_run (element_atHole σ (word 7))).symm
  exact ⟨_, .seqOk h₁ (.seqOk h₂ h₃), savedIs_store _ _⟩

/-- Every fact above, for one axiom check. -/
def facts :=
  And.intro variantA_outcome <| And.intro variantA_fails <| And.intro variantB_saved <|
  And.intro variantB_transfers <| And.intro variantB_returns <| And.intro variantA_hole_keeps <|
  And.intro variantB_hole_keeps <| And.intro @hole_carries_ref <| And.intro hole_grows <|
  And.intro noMemory_saved <| And.intro variantC_saved variantC_returns

open Lean Elab Command in
run_elab do
  let dependencies ← collectAxioms ``facts
  unless dependencies.all (fun name =>
      [``propext, ``Classical.choice, ``Quot.sound].contains name) do
    throwError "unexpected logical dependencies: {dependencies}"

end Solidity.Examples.PartialVerification.MemoryHole
