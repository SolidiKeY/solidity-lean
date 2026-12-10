import Solidity.Correctness.Lowering.Total.OperationOverflowNativeArithmetic

/-! Record the reached synthetic local for a captured arithmetic result. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env} {Γ : Source.RCtx} {τ : Source.STy} {t : Source.IntTy}

private def captureVisit (s : StageState E Γ) (visit : Visit E)
    (prepared : PreparedValue E Γ τ) : Visit E :=
  { visit with
    origin := prepared.origin
    original := .expr prepared.original
    invocation := s.core.active.invocation
    frame := prepared.frame }

def StageState.beforePreparedCapture (s : StageState E Γ) (visit : Visit E)
    (prepared : PreparedValue E Γ τ) : StageState E Γ :=
  s.record (captureVisit s visit prepared) (.prepared prepared) []

/-- Extend only the active synthetic context and point the new record at the
actual state immediately before capture. The prepared expression is retained
as provenance. Its stored value has already been evaluated. -/
def StageState.capturePrepared (s : StageState E Γ) (visit : Visit E)
    (prepared : PreparedValue E Γ τ) : StageState E Γ :=
  let before := s.beforePreparedCapture visit prepared
  let stored := { before with core :=
    { before.core with active := before.core.active.capture prepared.value } }
  stored.record (captureVisit s visit prepared) (.cut .afterCapture) [Fin.last s.length]

theorem StageState.capturePrepared_core (s : StageState E Γ) (visit : Visit E)
    (prepared : PreparedValue E Γ τ) :
    (s.capturePrepared visit prepared).core =
      { s.core with active := s.core.active.capture prepared.value } := rfl

theorem StageState.capturePrepared_value (s : StageState E Γ) (visit : Visit E)
    (prepared : PreparedValue E Γ τ) :
    (s.capturePrepared visit prepared).core.active.captures.values.get .here =
      prepared.value := rfl

theorem StageState.capturePrepared_before (s : StageState E Γ) (visit : Visit E)
    (prepared : PreparedValue E Γ τ) :
    (s.capturePrepared visit prepared).history.snapshotAt (Fin.last s.length).castSucc =
      ⟨Γ, s.beforePreparedCapture visit prepared⟩ := by
  simp only [StageState.capturePrepared, StageState.beforePreparedCapture,
    StageState.record, snapshot_old, snapshot_last]

theorem StageState.capturePrepared_after (s : StageState E Γ) (visit : Visit E)
    (prepared : PreparedValue E Γ τ) :
    (s.capturePrepared visit prepared).history.snapshotAt (Fin.last (s.length + 1)) =
      ⟨Γ, s.capturePrepared visit prepared⟩ := by
  unfold StageState.capturePrepared
  apply record_snapshot

theorem StageState.capturePrepared_prefix (s : StageState E Γ) (visit : Visit E)
    (prepared : PreparedValue E Γ τ) (i : Fin s.length) :
    (s.capturePrepared visit prepared).history.snapshotAt i.castSucc.castSucc =
      s.history.snapshotAt i := by
  simp only [StageState.capturePrepared, StageState.beforePreparedCapture,
    StageState.record, snapshot_old]

/-- At the selected integer capture, take the narrow observation from the new
slot. The ambient mode and failure-data selection carry no value or snapshot. -/
def SM.stageCheckedCapture (visit : Visit E) (prepared : PreparedValue E Γ (.int t))
    (ambient : Option OFMode) (panicData : Bool) :
    SM E Γ (Option (ReachedStage E Γ (.int t))) :=
  ExceptT.mk fun s =>
    let reached := s.capturePrepared visit prepared
    let site : PendingSite E Γ (.int t) :=
      .capture ((.int t) :: s.core.active.captures.types) (.int t) .here
    let captured : SVal E.layout (.int t) := reached.core.active.captures.values.get .here
    let receipt := (nativeOperand captured).map fun observed =>
      { prepared, site, checkType := t, narrow := ⟨observed, ambient, panicData⟩ }
    (.ok receipt, reached)

theorem SM.stageCheckedCapture_run (visit : Visit E) (prepared : PreparedValue E Γ (.int t))
    (ambient : Option OFMode) (panicData : Bool) (s : StageState E Γ) :
    (SM.stageCheckedCapture visit prepared ambient panicData).run s =
      (.ok ((nativeOperand prepared.value).map fun observed =>
          { prepared
            site := .capture ((.int t) :: s.core.active.captures.types) (.int t) .here
            checkType := t
            narrow := ⟨observed, ambient, panicData⟩ }),
        s.capturePrepared visit prepared) := rfl

theorem SM.stageCheckedCapture_after_error (visit : Visit E)
    (prepare : SM E Γ (PreparedValue E Γ (.int t)))
    (ambient : Option OFMode) (panicData : Bool) (start reached : StageState E Γ)
    (halt : StageHalt E) (failed : prepare.run start = (.error halt, reached)) :
    (prepare >>= fun prepared => SM.stageCheckedCapture visit prepared ambient panicData).run
      start = (.error halt, reached) :=
  sm_bind_error prepare _ start reached halt failed

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
