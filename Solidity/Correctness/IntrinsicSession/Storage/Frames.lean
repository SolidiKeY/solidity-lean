import Solidity.Correctness.IntrinsicSession.Laws.Frames.Steps

/-! Frame occurrence at reachable session boundaries. -/
namespace Solidity.Semantics.IntrinsicSession

open Solidity.Roadmap
open Solidity.Goals.IntrinsicSession (Good)
open Solidity.ContractWorld (World)

variable {F : Fixed} {x : Start} {e : SessionEnv} {r : Bound}
  {h : List Event} {n : Nat} {w : World (catalog x.code.contracts)}

/-- Frames executed after the origin remain in the full session run. -/
theorem origin_frames (good : Good (spec F) r) {h0 w0}
    (origin : x.origin F e = some (h0, w0)) :
    List.Sublist (go x.code.entry F wire (Bound.upto 0) e h0 0 w0 r.horizon).frames
      (runOf F x e r).frames := by
  obtain ⟨k, rfl⟩ : ∃ k, r = Bound.upto k := ⟨_, good_eq good⟩
  obtain ⟨code, _ | w0⟩ := x
  · cases stop : (deployed F code e).stops
    · simp only [Start.origin, stop, Bool.false_eq_true, if_false,
        Option.some.injEq, Prod.mk.injEq] at origin
      obtain ⟨rfl, rfl⟩ := origin
      dsimp only [runOf]
      rw [run_fresh (r := Bound.upto k) stop]
      dsimp only
      rw [deploy_bound (r := Bound.upto k) (r' := Bound.upto 0) rfl,
        go_bound (r := Bound.upto k) (r' := Bound.upto 0) rfl]
      exact List.sublist_append_right _ _
    · simp only [Start.origin, stop, if_true, reduceCtorEq] at origin
  · simp only [Start.origin, Option.some.injEq, Prod.mk.injEq] at origin
    obtain ⟨rfl, rfl⟩ := origin
    change List.Sublist _ (go code.entry F wire (Bound.upto k) e [] 0 w0 k).frames
    rw [go_bound (r := Bound.upto k) (r' := Bound.upto 0) rfl]
    exact List.Sublist.refl _

/-- The continuation at a reached boundary retains all its frames in the run. -/
theorem boundary_frames (b : (view F).Boundary x e h n ⟨x.code, w⟩)
    (good : Good (spec F) r) (le : n ≤ r.horizon) :
    List.Sublist (go x.code.entry F wire (Bound.upto 0) e h n w (r.horizon - n)).frames
      (runOf F x e r).frames := by
  obtain ⟨h0, w0, origin, wk⟩ := boundary_mk.1 b
  obtain ⟨ws, fs, _, _, eq⟩ := walk_go n wk
  have run := eq (r.horizon - n)
  rw [Nat.add_sub_cancel' le] at run
  simp only [Nat.zero_add] at run
  apply List.Sublist.trans _ (origin_frames good origin)
  rw [run]
  exact List.sublist_append_right _ _

/-- Even a stopping action retains the frames it attempted. -/
theorem action_frames (b : (view F).Boundary x e h n ⟨x.code, w⟩)
    {a : Action} (next : e.requests h n = some a)
    (good : Good (spec F) r) (lt : n < r.horizon) :
    List.Sublist (act F x e h n w a).frames (runOf F x e r).frames := by
  apply List.Sublist.trans _ (boundary_frames b good (Nat.le_of_lt lt))
  rw [show r.horizon - n = (r.horizon - n - 1) + 1 by omega]
  cases stops : (act F x e h n w a).stops
  · rw [go_step next stops]
    exact List.sublist_append_left _ _
  · rw [go_stops next stops]
    exact List.Sublist.refl _

/-- An event strictly beyond a boundary forces the run past its action index. -/
theorem boundary_event_lt (b : (view F).Boundary x e h n ⟨x.code, w⟩)
    (good : Good (spec F) r) {ev : Event}
    (pre : h ++ [ev] <+: ((spec F).lang.sem x e r).events) : n < r.horizon := by
  by_cases lt : n < r.horizon
  · exact lt
  exfalso
  have below := Boundary.below b good (by omega)
  have len := pre.length_le
  have len' := below.length_le
  simp only [List.length_append, List.length_cons, List.length_nil] at len
  omega

open Solidity.Lowering.V08.EnvironmentProjection (liftWord liftAddress requestContext)

/-- A resolved transaction's canonical callee frame occurs in every good run
showing its completed transaction event. -/
theorem call_frame_mem (b : (view F).Boundary x e h n ⟨x.code, w⟩)
    {q : Request} {k : Fin x.code.contracts.length}
    {st : Storage (x.code.catalog k)}
    {entry : ContractWorld.Entry (x.code.catalog k) Bytes}
    (next : e.requests h n = some (.request q))
    (funded : Solidity.Goals.IntrinsicSession.Funded F e h q)
    (installed : w.accounts (liftAddress q.target) = some ⟨k, st⟩)
    (resolved : x.code.entry k q.input = some entry)
    (good : Good (spec F) r) {out : Outcome}
    (pre : h ++ [Event.tx q.sender q.target q.value q.timestamp q.input out] <+:
      ((spec F).lang.sem x e r).events) :
    (⟨(w.atTime (liftWord q.timestamp)).resetTransient,
      .call ⟨liftAddress q.target⟩ entry, requestContext q []⟩ :
        Frame (catalog x.code.contracts)) ∈ (runOf F x e r).frames := by
  apply (action_frames b next good (boundary_event_lt b good pre)).subset
  dsimp only [act]
  rw [request_eq funded installed resolved]
  simp only [Bound.upto, Bool.false_eq_true, if_false]
  split <;> exact List.mem_cons_self

/-- A selected constructor's frame is retained even when deployment stops. -/
theorem create_frame_mem (code : Solidity.Goals.IntrinsicSession.Code)
    (e : SessionEnv) (r : Bound) (k : Fin code.contracts.length)
    (body : Prog (code.catalog k) [] []) (main : k.val = code.main)
    (resolved : code.ctor k e.deployArgs = some body) :
    (⟨(initial code.roles e).resetTransient,
      .create k (liftAddress (F.createAddress e.deployer e.deployNonce)) body,
      deployContext wire e⟩ : Frame (catalog code.contracts)) ∈
        (runOf F (Start.initial code) e r).frames := by
  have hk : code.main < code.contracts.length := main ▸ k.isLt
  have keq : (⟨code.main, hk⟩ : Fin code.contracts.length) = k :=
    Fin.ext main.symm
  cases keq
  have mem : (⟨(initial code.roles e).resetTransient,
      .create ⟨code.main, hk⟩ (liftAddress (F.createAddress e.deployer e.deployNonce)) body,
      deployContext wire e⟩ : Frame (catalog code.contracts)) ∈
      (deploy code.main code.roles code.ctor F wire r e).frames := by
    simp only [deploy, dif_pos hk, resolved]
    split
    · exact List.mem_cons_self
    · split
      · exact List.mem_cons_self
      · split <;> exact List.mem_cons_self
  change _ ∈ (run code.main code.roles code.ctor code.entry F wire .fresh e r).frames
  cases stop : (deploy code.main code.roles code.ctor F wire r e).stops
  · rw [run_fresh stop]
    exact List.mem_append_left _ mem
  · rw [run_fresh_stops stop]
    exact mem

end Solidity.Semantics.IntrinsicSession
