import Solidity.Correctness.Lowering.Total.Decode.FullDomain.RecordedThunk
import Solidity.Correctness.Lowering.Total.Decode.Callee.Units

/-! Controls for the recorded-frame/thunk correspondence: a pushed frame whose
recorded reading is its declaration's body, an unreadable frame kept as `none`,
a nested frame, and the obstructions. The frame scopes are the actual
`RecursiveFrameInput.scope`; no call is claimed to succeed here. -/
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

/-- The frame input the producer builds for a call of `alias`, over `outer`. -/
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

/-- The recorded lookup selects the declaration the push selected in `outer`. -/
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
#guard (Recursive.recordedFrames tables [] (inside nested.scope) nested.scope.recs).map
    (fun e => (e.1.name, e.2.isSome)) = [("g", true), ("f", true)]
/-- The outer frame is still read as `f`'s declaration inside the nested frame. -/
example (rf : RecFrame) (h : rf ∈ nested.scope.recs.tail) :
    Recursive.recordedFrame tables [] (inside nested.scope) rf =
      Recursive.callee tables [] { inside nested.scope with input.raw := recursive.body }
        ⟨recursive, [], false, false, [], [], 0⟩ := by
  refine Recursive.RecordedThunk.recordedFrame_lookup_some _ _ _ _ ?_
  rw [List.mem_singleton.mp h]; rfl

/-- Every level of the lazy thunk pushes the unrolling below it. -/
example (stmt : List RawStmt → ElabM (SProg contract)) :=
  letI : FreshNames := names
  (Recursive.RecordedThunk.unrolled_frame stmt one).2 5

/-- Obstruction controls: the empty request succeeds with a frame no call pushed,
yet the decoder reads a declaration for it; and a modified declaration is refused. -/
example : (⟨contract, ⟨names, none, [], { funs := contract.funs, recs := one.scope.recs },
    ⟨([], 0), {}⟩⟩, none⟩ : Request).Succeeds :=
  Recursive.RecordedThunk.succeeds_with_any_frames _ _ _ _
example (r : Request) (rf : RecFrame) (d : FunDecl) (m : ModApp)
    (h : Semantics.lookupBy rf.name (r.callee.map (·.scope) |>.getD r.input.scope.funs) =
      some { d with mods := [m] }) : Recursive.recordedFrame tables [] r rf = none :=
  Recursive.RecordedThunk.recordedFrame_refused _ _ _ _ h (.inl rfl)

/-- info: 'Solidity.Correctness.Lowering.Total.Decode.FullDomain.Recursive.RecordedThunk.pushed_frame_correspondence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Recursive.RecordedThunk.pushed_frame_correspondence

end Solidity.Examples.Lowering.Total.FullDomain.RecordedThunk
