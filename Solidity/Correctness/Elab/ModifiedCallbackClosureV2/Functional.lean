import Solidity.Correctness.Elab.ModifiedCallbackClosureV2.Call
import Solidity.Correctness.Elab.ModifiedCallbackClosureV2.Entry
import Solidity.Correctness.Elab.ModifiedCallbackClosureV2.Stmt
import Solidity.Correctness.Elab.ModifiedCallbackClosureV2.Helpers
import Solidity.Correctness.Elab.CallBodyCut

/-!
# The recursive functional refines with its knot

`KnotUp`: two knots refine at every scope `Near` the current one, and agree
exactly where an arm observes a refusal, the inlined self-calls.  The call arm
needs the callee's body exactly, at the callee's lower scope.
-/

namespace Solidity.ElabRefine

open Solidity Semantics ElabAgree ElabV2

variable {C : Contract} [FreshNames] {b : String} {sc : ElabScope}

/-- A scope an arm invokes its callbacks at: the frames and the names of the
callable functions kept, and no new permission to deploy. -/
structure Near (sc sc' : ElabScope) : Prop where
  recs : sc'.recs = sc.recs
  funs : sc'.funs.map (·.1) = sc.funs.map (·.1)
  top : sc'.top = true → sc.top = true

omit [FreshNames] in
theorem Near.refl (sc : ElabScope) : Near sc sc := ⟨rfl, rfl, id⟩

omit [FreshNames] in
theorem Near.trans {sc sc' sc'' : ElabScope} (h : Near sc sc') (h' : Near sc' sc'') : Near sc sc'' :=
  ⟨h'.recs.trans h.recs, h'.funs.trans h.funs, h.top ∘ h'.top⟩

variable (C) in
/-- Refinement of two knots at the scopes near `sc`. -/
structure KnotUp (b : String) (sc : ElabScope) (K K' : Knot Call (Call.Res C)) : Prop where
  hoist : ∀ e sc', Near sc sc' → Up b sc' (K (.hoist e)) (K' (.hoist e))
  stmt : ∀ s sc', Near sc sc' → Up b sc' (K (.stmt s)) (K' (.stmt s))
  call : ∀ f as res w t c n sf sc', Near sc sc' → (c = true → sc'.top = true) →
    Up b sc' (K (.callRet f as res w t c n sf)) (K' (.callRet f as res w t c n sf))
  self : ∀ g as t sc', Near sc sc' → (sc'.funs.find? (·.1 == g)).isSome →
    Agree sc' (K (.callRet g as none 256 t false false true))
      (K' (.callRet g as none 256 t false false true))

variable {K K' : Knot Call (Call.Res C)}

omit [FreshNames] in
theorem KnotUp.near (h : KnotUp C b sc K K') {sc' : ElabScope} (hn : Near sc sc') :
    KnotUp C b sc' K K' where
  hoist e _ h' := h.hoist e _ (hn.trans h')
  stmt s _ h' := h.stmt s _ (hn.trans h')
  call _ _ _ _ _ _ _ _ _ h' := h.call _ _ _ _ _ _ _ _ _ (hn.trans h')
  self _ _ _ _ h' := h.self _ _ _ _ (hn.trans h')

omit [FreshNames] in
theorem near_branch (sc : ElabScope) : Near sc { sc with top := false } := ⟨rfl, rfl, nofun⟩

omit [FreshNames] in
theorem KnotUp.branch (h : KnotUp C b sc K K') (ss : List RawStmt) :
    Up b sc (elabBranchWith C (fun s => K (.stmt s)) ss)
      (elabBranchWith C (fun s => K' (.stmt s)) ss) :=
  elabBranchWith_up (fun s => h.stmt s _ (near_branch sc)) ss

/-- The producer record of a knot. -/
abbrev prodOf (K : Knot Call (Call.Res C)) : PanicProducerRec C :=
  panicProducerWithCallbacks C (fun s => K (.stmt s))
    (fun f args res w targets ctor resNew selfFrame =>
      K (.callRet f args res w targets ctor resNew selfFrame))

/-- The producers of refining knots refine. -/
theorem KnotUp.prod (h : KnotUp C b sc K K') : ProdUp C b sc (prodOf K) (prodOf K') where
  extDispatch := extDispatchWith_up h.branch
  elabStmtsP := elabStmtsPWith_up fun s => h.stmt s _ (.refl _)
  elabScope := elabScopeWith_up h.branch
  branchStmtsP := elabStmtsPWith_up fun s => h.stmt s _ (near_branch sc)
  branchScope := elabScopeWith_up (h.near (near_branch sc)).branch
  elabCallRet _ _ _ _ _ _ _ _ hc := h.call _ _ _ _ _ _ _ _ _ (.refl _) hc
  self g as t hg := h.self g as t _ (.refl _) hg
  receive as funs v hr hf := by
    refine h.self "receive" as true { sc with funs := funs, selfValue := v } ⟨rfl, hf, id⟩ ?_
    have key : ∀ l l' : List (Name × FunDecl), l.map (·.1) = l'.map (·.1) →
        (l'.find? (·.1 == "receive")).isSome → (l.find? (·.1 == "receive")).isSome := by
      intro l l' he hs
      have e (m : List (Name × FunDecl)) : (m.find? (·.1 == "receive")).isSome =
          (m.map (·.1)).any (· == "receive") := by
        induction m with
        | nil => rfl
        | cons x m ih =>
          simp only [List.find?_cons, List.map_cons, List.any_cons]
          cases x.1 == "receive"
          · exact ih
          · rfl
      rw [e] at hs ⊢; rw [he]; exact hs
    exact key _ _ hf hr

/-- The record assembled from a hoister and a knot. -/
abbrev recOf (H : RawExpr → ElabM (SProg C × RawExpr)) (K : Knot Call (Call.Res C)) : ElabRec C :=
  elabRecWithProducers C (elabRecWithCallbacks C H (fun s => K (.stmt s))
    (fun f args res w targets ctor resNew selfFrame =>
      K (.callRet f args res w targets ctor resNew selfFrame))) (prodOf K)

section Updates

variable {rc rd : ElabRec C} (h : RecUp C b sc rc rd)
include h

omit [FreshNames] in
theorem RecUp.setStmt1 {F G : RawStmt → ElabM (SProg C)} (hf : ∀ s, Up b sc (F s) (G s)) :
    RecUp C b sc { rc with elabStmt1 := F } { rd with elabStmt1 := G } :=
  { h with elabStmt1 := hf }

omit [FreshNames] in
theorem RecUp.setStmtP {F G : RawStmt → ElabM (SProg C)} (hf : ∀ s, Up b sc (F s) (G s)) :
    RecUp C b sc { rc with elabStmtP := F } { rd with elabStmtP := G } :=
  { h with elabStmtP := hf }

end Updates

/-- The record `elabRecWithCallbacks` starts from, copied over the four
placeholder fields `d` it replaces below. -/
def baseOf (d : ElabRec C) (hoist : RawExpr → ElabM (SProg C × RawExpr)) (K : Knot Call (Call.Res C)) : ElabRec C :=
  let elabStmtP := fun s => K (.stmt s)
  let pr := prodOf K
  {
    hoist := hoist
    hoistBinop := hoistBinopWith C hoist
    hoistTop := hoistTopWith C hoist
    hoistAssign := hoistAssignWith C hoist
    hoistArgs := hoistArgsWith C hoist
    abiMemBytes := abiMemBytesWith C elabStmtP
    abiDecodeBytes := abiDecodeBytesWith C elabStmtP
    abiEncode := @ElabRec.abiEncode C d
    hoistCallArgs := hoistCallArgsWith C hoist elabStmtP
    fnDispatch := fun h ty args res resW resNew =>
      fnDispatchWith C pr h ty args res resW resNew
    fnMemoryDispatch := fun h ty args => fnMemoryDispatchWith C pr h ty args
    callValue := (callValueWith C (elabBranchWith C elabStmtP) pr)
    elabCall := fun f args res resW resNew => elabCallWith C pr f args res resW resNew
    elabMemCall := (elabMemCallWith C pr)
    elabStorageCall := (elabStorageCallWith C pr)
    elabCallReceiver := (elabCallReceiverWith C pr)
    elabCallReceiverPush := (elabCallReceiverPushWith C pr hoist)
    trySelfBody := fun g {_} args ρ => trySelfBodyWith C pr g args ρ
    elabValueCall := (elabValueCallWith C pr)
    elabCtor := (elabCtorWith C pr)
    hoistStmt := d.hoistStmt
    elabStmtP := elabStmtP
    elabStmt1 := d.elabStmt1
    loopExpr := loopExprWith C hoist
    loopQ := loopQWith C (loopExprWith C hoist)
    elabStmtsP := elabStmtsPWith C elabStmtP
    elabBranch := elabBranchWith C elabStmtP
    elabScope := elabScopeWith C (elabBranchWith C elabStmtP)
    elabTuple := @ElabRec.elabTuple C d }

/-- The base record with the encoder, the preprocessing and the tuples. -/
def bodyOf (d : ElabRec C) (H : RawExpr → ElabM (SProg C × RawExpr)) (K : Knot Call (Call.Res C)) : ElabRec C :=
  { baseOf d H K with
    abiEncode := fun std strs args marks sel => abiEncodeWith C (baseOf d H K) std strs args marks sel
    hoistStmt := hoistStmtWith C (baseOf d H K)
    elabTuple := fun ts rhs direct => elabTupleWith C (baseOf d H K) (prodOf K) ts rhs direct }

theorem elabStmt1ClosedWith_up {rc rd : ElabRec C} (h : RecUp C b sc rc rd) (s : RawStmt) :
    Up b sc (elabStmt1ClosedWith C rc s) (elabStmt1ClosedWith C rd s) :=
  elabStmt1With_up (h.setStmt1 (elabStmt1With_up h)) s

theorem elabStmtPClosedWith_up {rc rd : ElabRec C} (h : RecUp C b sc rc rd) (s : RawStmt) :
    Up b sc (elabStmtPClosedWith C rc s) (elabStmtPClosedWith C rd s) :=
  elabStmtPWith_up (h.setStmtP (elabStmtPWith_up h)) s

attribute [local irreducible] elabStmt1With elabStmtPWith hoistStmtWith hoistWith abiEncodeWith
  elabTupleWith elabStmt1ClosedWith hoistBinopWith hoistTopWith hoistAssignWith hoistArgsWith
  abiMemBytesWith abiDecodeBytesWith hoistCallArgsWith fnDispatchWith fnMemoryDispatchWith
  callValueWith elabCallWith elabMemCallWith elabStorageCallWith elabCallReceiverWith
  elabCallReceiverPushWith trySelfBodyWith elabValueCallWith elabCtorWith loopExprWith loopQWith
  elabStmtsPWith elabBranchWith elabScopeWith extDispatchWith

/-- The placeholders, whichever they are, are the same over every knot. -/
theorem recOf_eq : ∃ d : ElabRec C, ∀ H K,
    recOf H K = { bodyOf d H K with elabStmt1 := elabStmt1ClosedWith C (bodyOf d H K) } := by
  refine ⟨{ recOf (fun _ => throw "") (fun _ => throw "") with
    abiEncode := ?_, hoistStmt := ?_, elabStmt1 := ?_, elabTuple := ?_ }, fun H K => ?_⟩
  rotate_left 4
  · delta recOf elabRecWithProducers elabRecWithCallbacks bodyOf baseOf prodOf
    dsimp only
    rfl

/-- The records of refining knots and hoisters refine. -/
theorem KnotUp.recOf (h : KnotUp C b sc K K') {H H' : RawExpr → ElabM (SProg C × RawExpr)}
    (hh : ∀ e, Up b sc (H e) (H' e)) : RecUp C b sc (recOf H K) (recOf H' K') := by
  have hs (s) := h.stmt s _ (.refl sc)
  have hp := h.prod
  obtain ⟨d, hd⟩ := recOf_eq (C := C)
  have base : RecUp C b sc (baseOf d H K) (baseOf d H' K') := {
    hoist := hh
    hoistBinop := hoistBinopWith_up hh
    hoistTop := hoistTopWith_up hh
    hoistAssign := hoistAssignWith_up hh
    hoistArgs := hoistArgsWith_up hh
    abiMemBytes := abiMemBytesWith_up hs
    abiDecodeBytes := abiDecodeBytesWith_up hs
    abiEncode := fun _ _ _ _ _ => up_refl _ _ _
    hoistCallArgs := hoistCallArgsWith_up hh hs
    fnDispatch := fnDispatchWith_up hp
    fnMemoryDispatch := fnMemoryDispatchWith_up hp
    callValue := callValueWith_up hp h.branch
    elabCall := elabCallWith_up hp
    elabMemCall := elabMemCallWith_up hp
    elabStorageCall := elabStorageCallWith_up hp
    elabCallReceiver := elabCallReceiverWith_up hp
    elabCallReceiverPush := elabCallReceiverPushWith_up hp hh
    trySelfBody := fun g _ as ρ => trySelfBodyWith_up hp g as ρ
    elabValueCall := elabValueCallWith_up hp
    elabCtor := elabCtorWith_up hp
    hoistStmt := fun _ => up_refl _ _ _
    elabStmtP := hs
    elabStmt1 := fun _ => up_refl _ _ _
    loopExpr := loopExprWith_up hh
    loopQ := loopQWith_up (loopExprWith_up hh)
    elabStmtsP := elabStmtsPWith_up hs
    elabBranch := h.branch
    uncheckedBranch := (h.near (sc' := { sc with unchecked := true }) ⟨rfl, rfl, id⟩).branch
    checkedBranch := fun o => (h.near (sc' := { sc with overflow := some o }) ⟨rfl, rfl, id⟩).branch
    elabScope := elabScopeWith_up h.branch
    elabTuple := fun _ _ _ => up_refl _ _ _ }
  have body : RecUp C b sc (bodyOf d H K) (bodyOf d H' K') := { base with
    abiEncode := abiEncodeWith_up base
    hoistStmt := hoistStmtWith_up base
    elabTuple := elabTupleWith_up base hp }
  rw [hd, hd]
  exact body.setStmt1 (elabStmt1ClosedWith_up body)

/-- The structural hoister over a knot, by its bounded structural recursion. -/
theorem KnotUp.structural (h : KnotUp C b sc K K') (e : RawExpr) :
    Up b sc
      (hoistWithCallbacks C (fun e => K (.hoist e)) (fun s => K (.stmt s))
        (fun f args res w t c n sf => K (.callRet f args res w t c n sf)) e)
      (hoistWithCallbacks C (fun e => K' (.hoist e)) (fun s => K' (.stmt s))
        (fun f args res w t c n sf => K' (.callRet f args res w t c n sf)) e) := by
  have h0 (e) := h.hoist e _ (.refl sc)
  have hn (e : RawExpr) : Up b sc
      (ElabHoist.namedClosure C (ElabRefine.recOf (fun e => K (.hoist e)) K) (fun e => K (.hoist e)) e)
      (ElabHoist.namedClosure C (ElabRefine.recOf (fun e => K' (.hoist e)) K')
        (fun e => K' (.hoist e)) e) := by
    unfold ElabHoist.namedClosure
    split
    · exact hoistWith_up (h.recOf h0) _
    · exact h0 _
  unfold hoistWithCallbacks ElabHoist.namedStructural ElabHoist.hoistStructural
  generalize e.nodes = n
  induction n generalizing e with
  | zero => exact hn e
  | succ n ih =>
    unfold ElabHoist.hoistFuel
    split
    · exact hoistWith_up { h.recOf ih with
        hoist := ih
        elabStmtsP := elabStmtsPWith_up fun s => h.stmt s _ (.refl sc)
        hoistArgs := hoistArgsWith_up ih
        hoistBinop := hoistBinopWith_up ih } e
    · exact hn e

/-- The record `knotF` runs its arms over. -/
theorem KnotUp.body (h : KnotUp C b sc K K') : RecUp C b sc (callBodyRec C K) (callBodyRec C K') :=
  h.recOf h.structural

/-- The knots agree at every statement of a body the call arm at `sc` enters. -/
structure BodyAgree (sc : ElabScope) (f : String) (ctor : Bool)
    (K K' : Knot Call (Call.Res C)) : Prop where
  stmt : ∀ s sc', sc'.top = false →
    ((sc'.recs = sc.recs ∧ (ctor = true ∨
        ∃ i, sc.funs.findIdx? (·.1 == f) = some i ∧ sc'.funs = sc.funs.take i)) ∨
      (isRecursiveC C f = true ∧ sc.recs.find? (·.name == f) = none ∧
        ∃ rf : RecFrame, rf.name = f ∧ sc'.recs = rf :: sc.recs)) →
    Agree sc' (K (.stmt s)) (K' (.stmt s))

/-- A call through a value: it reaches the dispatch helpers, not a callee. -/
def Dynamic (sc : ElabScope) (f : String) (ctor : Bool) : Prop :=
  (!ctor && f == callValueName) = true ∨ (!ctor && sc.funs.all (·.1 != f)) = true

/-- **The call arm** refines; only a dynamic call reads the knot near its scope. -/
theorem knotF_call_up {f : String} {args : List RawExpr} {res : Option (Var × PrimTy)}
    {w : Nat} {t c n sf : Bool} (hb : BodyAgree sc f c K K')
    (h : Dynamic sc f c → KnotUp C b sc K K') :
    Up b sc (knotF C K (.callRet f args res w t c n sf))
      (knotF C K' (.callRet f args res w t c n sf)) :=
  elabCallRetCore_up (fun hd => (h hd).body.fnMemoryDispatch)
    (fun hd h' as => (h (.inl hd)).body.callValue h' as res w n)
    (fun hd ty => (h (.inr hd)).body.fnDispatch f ty args res w n)
    (fun sc' body ht hr hs => elabStmtsPWith_agree C _ _ sc' body fun s _ =>
      hb.stmt s sc' ht (.inl ⟨hr, hs⟩))
    (fun hrec hnone rf sc' body hn ht hr => elabStmtsPWith_agree C _ _ sc' body fun s _ =>
      hb.stmt s sc' ht (.inr ⟨hrec, hnone, rf, hn, hr⟩))

/-- **The expression arm** refines with the knot. -/
theorem knotF_hoist_up (h : KnotUp C b sc K K') (e : RawExpr) :
    Up b sc (knotF C K (.hoist e)) (knotF C K' (.hoist e)) := hoistWith_up h.body e

/-- **The statement arm** refines with the knot. -/
theorem knotF_stmt_up (h : KnotUp C b sc K K') (s : RawStmt) :
    Up b sc (knotF C K (.stmt s)) (knotF C K' (.stmt s)) := elabStmtPClosedWith_up h.body s

end Solidity.ElabRefine
