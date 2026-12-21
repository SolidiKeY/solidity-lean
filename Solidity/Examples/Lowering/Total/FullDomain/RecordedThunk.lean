import Solidity.Correctness.Lowering.Sim.Match.AssociationV2
import Solidity.Goals.ElabTotal
import Solidity.Correctness.Lowering.Total.Decode.Callee.Units

/-! Controls for recorded frames on hand-built `RecursiveFrameInput.scope` values:
a frame read as its declaration, an unreadable frame kept as `none`, a nested
frame. No call is claimed to succeed and no reading is tied to a thunk; `#guard`
lines are evaluated, `example`s kernel-checked. -/
namespace Solidity.Examples.Lowering.Total.FullDomain.RecordedThunk

open Solidity.Correctness.Lowering Solidity.Correctness.Lowering.Total
open Decode Decode.FullDomain Solidity.ElabCallTrace

def names : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"

/-- `function f(uint n) internal returns (uint r) { r = f(n); }` -/
def recursive : FunDecl :=
  { sourceDecl := some { name := "f", callable := .local .internalFn }
    params := [("n", .prim .uint)], rets := [("r", .prim .uint)]
    body := [.assign (.name "r") (.call "f" [.name "n"])] }

/-- The same shape under its own name `g`. -/
def other : FunDecl :=
  { recursive with sourceDecl := some { name := "g", callable := .local .internalFn }
                   body := [.assign (.name "r") (.call "g" [.name "n"])] }

def contract : Contract := { vars := [], funs := [("f", recursive), ("g", other)] }

def tables : Tables :=
  { tables1 with unit := fun C => Callee.withFunctions tables1 [] contractName .nil C.funs }

abbrev frameCtx : Ctx := [.val .uint, .val .uint]

/-- A hand-built frame input of the producer's type, for a call of `alias`. -/
def input (alias : String) (outer : ElabScope) (funs : List (Name × FunDecl)) (depth : Nat)
    (below : Unit → Prog contract frameCtx frameCtx) : RecursiveFrameInput contract frameCtx :=
  { alias, params := [.user "n1"], rets := [.user "r1"], raw := recursive.body, outer, funs,
    selfFrame := false, locals := [("r1", .val .uint), ("n1", .val .uint)], start := 0,
    afterLowerCounter := 0, placementNames := [.user "r1", .user "n1"], depth, below }

/-- A caller request whose scope is the frame's. -/
def inside (sc : ElabScope) : Request := ⟨contract, ⟨names, none, [], sc, ⟨([], 0), {}⟩⟩, none⟩

def outer : ElabScope := { funs := contract.funs }

/-- One recursive call: the pushed frame of `f` over the root scope. -/
def one : RecursiveFrameInput contract frameCtx :=
  input "f" outer contract.funs 3 fun _ => Prog.recBase

/-- The pushed frame carries the call's name, bindings, depth and thunk. -/
example : one.scope.recs =
    [⟨"f", [.user "n1"], [.user "r1"], 3, ⟨contract, frameCtx, fun _ => Prog.recBase⟩⟩] := rfl

/-- Here the frame's scope and `outer` agree on `f` (by construction). -/
example : Semantics.lookupBy "f" (inside one.scope).input.scope.funs =
    Semantics.lookupBy "f" outer.funs := rfl

-- Its recorded reading is the ordinary reading of that declaration's body (evaluated).
#guard (Recursive.recordedFrames tables [] (inside one.scope) one.scope.recs).map
    (fun e => (e.1.name, e.1.depth, e.2.isSome)) = [("f", 3, true)]
/-- Kernel-checked for a call-free body (the kernel does not unfold call spelling). -/
example : (Recursive.recordedFrames tables []
    { inside one.scope with input.scope.funs :=
        [("f", { recursive with body := [.assign (.name "r") (.name "n")] })] }
    one.scope.recs).map (fun e => (e.1.name, e.1.depth, e.2.isSome)) = [("f", 3, true)] := rfl
/-- The reading depends on the frame's name only, not its bindings or thunk. -/
example (rf : RecFrame) (h : rf.name = "f") :
    Recursive.recordedFrame tables [] (inside one.scope) rf =
      Recursive.callee tables [] { inside one.scope with input.raw := recursive.body }
        ⟨recursive, [], false, false, [], [], 0⟩ :=
  Recursive.RecordedThunk.recordedFrame_lookup_some _ _ _ _ (by rw [h]; rfl)

/-- An unreadable frame: the frame's function scope drops `f`. Kept, as `none`. -/
def unreadable : RecursiveFrameInput contract frameCtx := { one with funs := [] }

example : Recursive.recordedFrames tables [] (inside unreadable.scope) unreadable.scope.recs =
    [(⟨"f", [.user "n1"], [.user "r1"], 3, ⟨contract, frameCtx, fun _ => Prog.recBase⟩⟩,
      none)] := by
  rw [Recursive.RecordedThunk.scope_recs, Recursive.recordedFrames_cons,
    Recursive.RecordedThunk.recordedFrame_lookup_none _ _ _ _ rfl]
  rfl
example : (⟨"f", [.user "n1"], [.user "r1"], 3, ⟨contract, frameCtx, fun _ => Prog.recBase⟩⟩,
    none) ∈ Recursive.recordedFrames tables [] (inside unreadable.scope) unreadable.scope.recs :=
  Recursive.RecordedThunk.recordedFrames_kept _ _ _ _ List.mem_cons_self
    (Recursive.RecordedThunk.recordedFrame_lookup_none _ _ _ _ rfl)
example : (Recursive.recordedFrames tables [] (inside unreadable.scope)
    unreadable.scope.recs).map Prod.fst = unreadable.scope.recs :=
  Recursive.recordedFrames_original _ _ _ _

/-- A nested frame: `g` pushed inside the frame of `f`, whose thunk it keeps. -/
def nested : RecursiveFrameInput contract frameCtx :=
  input "g" one.scope contract.funs 7 fun _ => Prog.recBase

example : nested.scope.recs.map (fun rf => (rf.name, rf.depth)) = [("g", 7), ("f", 3)] := rfl
example : nested.scope.recs.tail = one.scope.recs := rfl
-- Evaluated, not kernel-checked.
#guard (Recursive.recordedFrames tables [] (inside nested.scope) nested.scope.recs).map
    (fun e => (e.1.name, e.2.isSome)) = [("g", true), ("f", true)]
/-- The outer frame is still read as `f`'s declaration inside the nested frame. -/
example (rf : RecFrame) (h : rf ∈ nested.scope.recs.tail) :
    Recursive.recordedFrame tables [] (inside nested.scope) rf =
      Recursive.callee tables [] { inside nested.scope with input.raw := recursive.body }
        ⟨recursive, [], false, false, [], [], 0⟩ := by
  refine Recursive.RecordedThunk.recordedFrame_lookup_some _ _ _ _ ?_
  rw [List.mem_singleton.mp h]; rfl

/-- The frame run for level 6 of `one`'s lazy thunk pushes depth 5 with `one`'s body. -/
example (stmt : List RawStmt → ElabM (SProg contract)) :=
  letI : FreshNames := names
  ((Recursive.RecordedThunk.unrolled_frame stmt one).2 5).2

/-- The empty request succeeds with a hand-built frame; a modified declaration
is refused by the reader's guard. -/
example : (⟨contract, ⟨names, none, [], { funs := contract.funs, recs := one.scope.recs },
    ⟨([], 0), {}⟩⟩, none⟩ : Request).Succeeds :=
  Recursive.RecordedThunk.succeeds_with_any_frames _ _ _ _
example (r : Request) (rf : RecFrame) (d : FunDecl) (m : ModApp)
    (h : Semantics.lookupBy rf.name (r.callee.map (·.scope) |>.getD r.input.scope.funs) =
      some { d with mods := [m] }) : Recursive.recordedFrame tables [] r rf = none :=
  Recursive.RecordedThunk.recordedFrame_refused _ _ _ _ h (.inl rfl)

/-- The remaining laws: instances at the controls' values, then name checks. -/
example : unreadable.scope.funs = [] := Recursive.RecordedThunk.frame_scope_funs unreadable
example (o : ProductionOutput) := Recursive.RecordedThunk.recorded_success_iff
  (inside one.scope) recursive o
example := (Recursive.RecordedThunk.recordedFrame_none_iff tables [] (inside unreadable.scope)
  ⟨"f", [], [], 0, ⟨contract, [], fun _ => Prog.recBase⟩⟩).mpr (fun _ h => nomatch h)
example := @Recursive.RecordedThunk.constructor_frame_never_pushed contract names
example := @Recursive.RecordedThunk.self_frame_lowering contract names
example := @Recursive.RecordedThunk.pushed_frame_correspondence
example := @Recursive.RecordedThunk.pushed_frame_recorded
example := @Recursive.RecordedThunk.recorded_thunk_levels contract
/-- `f`'s lookup survives keeping a prefix and filtering the rest by a set holding `f`. -/
example : Semantics.lookupBy "f" (contract.funs.take 1 ++
    (contract.funs.drop 1).filter fun e => ["f"].contains e.1) =
    Semantics.lookupBy "f" contract.funs :=
  Recursive.RecordedThunk.lookup_take_filter "f" (fun g => ["f"].contains g) rfl _ 1

/-- The entry scope shape satisfies the invariant; so does the control `one`,
whose frames are then read as the contract's declarations or left unread. -/
example : Recursive.RecordedThunk.ScopeInvariant contract { funs := contract.funs } :=
  Recursive.RecordedThunk.ScopeInvariant.initial _ _ rfl rfl
/-- The control `one` (one `f` frame over the contract scope) satisfies the invariant. -/
theorem one_invariant : Recursive.RecordedThunk.ScopeInvariant contract one.scope :=
  ⟨fun _ _ h => h, fun rf hm => by
    rw [List.mem_singleton.mp hm]; exact ⟨⟨recursive, rfl⟩, rfl⟩⟩
example (rf : RecFrame) := Recursive.RecordedThunk.recordedFrame_of_invariant tables []
  (inside one.scope) rf rfl one_invariant
example := @Recursive.RecordedThunk.pushed_frame_invariant
example := @Recursive.RecordedThunk.view_take_filter

/-- The v2 domain: v1 gives it, the empty entry request is a v2 input, and a v2
input over the control scope has each frame declared and read or unread. -/
example (b : SemanticBoundary) (h : FullDomain b) : Recursive.RecordedThunk.FullDomainV2 b :=
  Recursive.RecordedThunk.FullDomain.v2 h
example : Recursive.RecordedThunk.RecordedRequest
    ⟨contract, ⟨names, none, [], { funs := contract.funs }, ⟨([], 0), {}⟩⟩, none⟩ :=
  .entry (Recursive.RecordedThunk.succeeds_with_any_frames _ _ _ _) rfl rfl
/-- A v2 input whose frame list is `one`'s (an empty request; no call is run). -/
theorem framed : Recursive.RecordedThunk.RecordedRequest
    ⟨contract, ⟨names, none, [], { funs := contract.funs, recs := one.scope.recs },
      ⟨([], 0), {}⟩⟩, none⟩ :=
  ⟨Recursive.RecordedThunk.succeeds_with_any_frames _ _ _ _, one_invariant⟩
example (rf : RecFrame) (hm : rf ∈ one.scope.recs) :=
  Recursive.RecordedThunk.RecordedRequest.frame tables [] framed rfl hm

end Solidity.Examples.Lowering.Total.FullDomain.RecordedThunk
