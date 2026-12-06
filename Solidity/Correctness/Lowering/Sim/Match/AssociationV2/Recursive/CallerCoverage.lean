import Solidity.Correctness.Lowering.Sim.Match.AssociationV2.Recursive

/-! Concrete assembly for the same-declaration recursive candidate.
The recursive call remains in an unreachable modifier tail. The declarations
here describe the checked frame and assembly; public caller reachability and
recursive coverage require the subsequent caller proof.
-/
namespace Solidity.Correctness.Lowering.Sim.AssociationV2.Recursive.CallerCoverage

open Solidity.ElabCallTrace Candidate

/-- The actual contract-side recursive selection keeps exactly this declaration. -/
theorem selected_functions :
    modifiedC.funs.take ((modifiedC.funs.findIdx? (·.1 == "f")).getD 0) ++
      (modifiedC.funs.drop ((modifiedC.funs.findIdx? (·.1 == "f")).getD 0)).filter
        (fun entry => (recPartnersC modifiedC "f").contains entry.1) = modifiedC.funs := by
  have hr : (reachableC modifiedC "f").contains "f" = true := classified
  have hp : (recPartnersC modifiedC "f").contains "f" = true :=
    List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨List.contains_iff_mem.mp hr, hr⟩)
  simp only [show modifiedC.funs.findIdx? (·.1 == "f") = some 0 from rfl,
    Option.getD_some, List.take_zero, List.drop_zero, List.nil_append]
  change List.filter (fun entry => (recPartnersC modifiedC "f").contains entry.1)
    [("f", modifiedDeclaration)] = [("f", modifiedDeclaration)]
  simp only [List.filter_cons, hp, List.filter_nil, ↓reduceIte]

variable [FreshNames]

/-- The candidate maker's input, retaining its dependent frame and placement names. -/
def input (F : Ctx) (names : List Var) (sc : ElabScope) (counter depth : Nat)
    (below : Unit → Prog modifiedC F F) : RecursiveFrameInput modifiedC F :=
  { alias := "f", params := [], rets := [], raw := [], outer := sc,
    funs := modifiedC.funs, selfFrame := false, locals := [], start := counter,
    afterLowerCounter := counter, placementNames := names, depth, below }

/-- The concrete fresh maker after empty lowering, with supplied lowering snapshots. -/
def maker (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    Occurrence.Maker modifiedC := fun F names => do
  let outer ← read
  (fun checked => (checked.1, some checked.2)) <$>
    checkFirstFrameEvent (elabRec modifiedC ()).elabStmtsP
      (input F names outer st.2) modifiedDeclaration 0 0 [] sc (st, memo) (st, memo)

/-- The event contains the actual empty child output, including its cleared memo. -/
def event (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    FirstFrameEvent modifiedC :=
  FirstFrameEvent.ofFrame modifiedDeclaration 0 0 [] sc (st, memo) (st, memo)
    (input [] [] sc st.2 (recDepth - 1) (fun _ => Prog.recBase))
    ⟨[], ([], st.2), {}, ⟨[], Prog.nil⟩⟩

/-- The assembled statement keeps precisely the checked maker's recursive thunk. -/
def call (Γ : NCtx) (sc : ElabScope) (st : ECtx × Nat) : SStmt modifiedC :=
  .of Γ (.callRec "f" recDepth Args.nil CallRet.none
    (recursiveFrameThunk (elabRec modifiedC ()).elabStmtsP (input [] [] sc st.2)))

/-- Preparation and eager checking derive assembly success with a present event;
no preparation, callback-success or event-presence premise is assumed. The outer
locals, counter and memo survive, while the child's memo is empty. This local
assembly theorem does not assert that the public caller reaches the maker. -/
theorem assembled (hk : Solidity.Goals.elabKernelTotal) (Γ : NCtx)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    assembleCallTrace "f" [] Γ Args.nil .none none [] [] []
      (some (recDepth, maker sc st memo)) sc st memo =
        .ok (((call Γ sc st, some (event sc st memo)), st), memo) := by
  rw [Occurrence.assemble_run]
  rw [show Occurrence.prepare (C := modifiedC) "f" Γ .none none [] [] [] sc st memo =
    .ok ((⟨[], Γ.ctx, .none, []⟩, st), memo) from rfl]
  unfold Occurrence.dispatch maker checkFirstFrameEvent
  simp only [Functor.map_map, map_bind]
  dsimp only [Bind.bind, ReaderT.bind, StateT.bind, ReaderT.read, MonadReader.read,
    readThe, MonadReaderOf.read, Pure.pure, ReaderT.pure, StateT.pure, Functor.map,
    StateT.map, Except.bind, Except.pure, CallRet.names, Args.names, List.nil_append]
  rw [show input [] [] sc st.2 =
    emptyChildInput modifiedC "f" sc modifiedC.funs false st.2 st.2 from rfl,
    empty_child_checked hk]
  rfl

/-- Apply the existing occurrence theorem to the derived assembly run. This
retains the actual callback output, placement, returned counter, event and thunk;
none of those successes is an additional premise. -/
theorem checked_assembly (hk : Solidity.Goals.elabKernelTotal) (Γ : NCtx)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ output : RecursiveFrameOutput modifiedC [],
      runRecursiveFrame (elabRec modifiedC ()).elabStmtsP
        (input [] [] sc st.2 (recDepth - 1) (fun _ => Prog.recBase)) = .ok output ∧
      (elabRec modifiedC ()).elabStmtsP []
        (input [] [] sc st.2 (recDepth - 1) (fun _ => Prog.recBase)).scope
        ([], st.2) {} = .ok ((output.elaborated, output.afterLocals), output.afterMemo) ∧
      SProg.chain [] [] output.elaborated = .ok output.placed ∧
      st = (st.1, output.afterLocals.2) ∧ memo = memo ∧
      some (event sc st memo) = some (FirstFrameEvent.ofFrame modifiedDeclaration 0 0 []
        sc (st, memo) (st, memo)
        (input [] [] sc st.2 (recDepth - 1) (fun _ => Prog.recBase)) output) ∧
      SStmt.of Γ (.callRec "f" recDepth Args.nil CallRet.none
        (recursiveFrameThunk (elabRec modifiedC ()).elabStmtsP (input [] [] sc st.2))) =
          call Γ sc st := by
  let mk : Occurrence.Maker modifiedC := fun F names =>
    (fun checked => (checked.1, some checked.2)) <$>
      checkFirstFrameEvent (elabRec modifiedC ()).elabStmtsP
        (input F names sc st.2) modifiedDeclaration 0 0 [] sc (st, memo) (st, memo)
  have ha := assembled hk Γ sc st memo
  change assembleCallTrace "f" [] Γ Args.nil .none none [] [] []
    (some (recDepth, mk)) sc st memo = _ at ha
  exact Occurrence.checked_occurrence "f" [] Γ Args.nil .none none [] [] []
    ⟨[], Γ.ctx, .none, []⟩ recDepth mk (elabRec modifiedC ()).elabStmtsP
    (input [] [] sc st.2) modifiedDeclaration 0 0 [] sc (st, memo) (st, memo)
    sc st st st memo memo memo (call Γ sc st) (some (event sc st memo))
    rfl rfl rfl ha

end Solidity.Correctness.Lowering.Sim.AssociationV2.Recursive.CallerCoverage
