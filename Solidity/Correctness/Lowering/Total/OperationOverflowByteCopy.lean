import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives
import Solidity.Source.Hoare

/-!
# Storage-byte copying for the operation overflow reference

This is the read-only, fuel-bounded byte traversal used by storage byte and string
copies. The traversal takes the already evaluated length and uses the effective
staged storage cells. It advances `Solidity.Goals.lowerLoopsCorrect` through the
recursive-copy obligation of its Source reference.
-/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env} {Γ : Source.RCtx}

private abbrev byteType : Source.STy := .fixedBytes 1 (by decide)

private def storageByte : Source.Val E.layout byteType → UInt8
  | .fixedBytes bytes _ => bytes.headD 0

def SM.loadStorageBytes (F : Source.Fr) : Nat → Source.SPath → Nat → Nat → SM E Γ (List UInt8)
  | 0, _, _, _ => SM.halt (.source .timeout)
  | _ + 1, _, _, 0 => pure []
  | fuel + 1, p, i, count + 1 => do
    match ← SM.readAt F (p.go (.index i)) byteType with
    | .original value =>
      pure (storageByte value :: (← SM.loadStorageBytes F fuel p (i + 1) count))

private theorem sourceReadAt_run (F : Source.Fr) (p : Source.SPath) (τ : Source.STy)
    (s : Source.EMState E Γ) :
    (Source.readAt F p τ : Source.EM E Γ _).run s =
      (match (if E.transientRoot p then (s.2.ex.transient.cells F.this).read p
        else (s.2.ex.world.accounts F.this).storage.read p) with
      | none => .error (.stuck "storage cell without a value")
      | some v => if h : E.cellTy p = τ then .ok (h ▸ v) else .error (.stuck "storage cell type"), s) := by
  rcases s with ⟨l, s⟩
  let cell : Option (Source.Val E.layout (E.cellTy p)) :=
    if E.transientRoot p then (s.ex.transient.cells F.this).read p
    else (s.ex.world.accounts F.this).storage.read p
  have readCell :
      (Source.readCell F p : Source.EM E Γ _).run (l, s) =
        (match cell with
        | none => .error (.stuck "storage cell without a value")
        | some v => .ok v, (l, s)) := by
    rw [Source.readCell, Source.Hoare.run_bind]
    have state : (Source.EM.st : Source.EM E Γ (Source.St E)).run (l, s) =
        (.ok s, (l, s)) := rfl
    rw [state]
    dsimp only [cell]
    generalize (if E.transientRoot p then (s.ex.transient.cells F.this).read p
      else (s.ex.world.accounts F.this).storage.read p) = value
    cases value <;> rfl
  rw [Source.readAt, Source.Hoare.run_bind, readCell]
  dsimp only [cell]
  generalize (if E.transientRoot p then (s.ex.transient.cells F.this).read p
    else (s.ex.world.accounts F.this).storage.read p) = value
  cases value with
  | none => rfl
  | some value =>
    dsimp only
    split <;> rfl

/-- Scalar storage reads preserve the complete original and staged input states. -/
theorem readAt_original_run (F : Source.Fr) (p : Source.SPath) (τ : Source.STy)
    (l : Source.Locals E.layout Γ) (s : Source.St E) (history : History E n) :
    let before : StageState E Γ := ⟨.ofSource l s, n, history⟩
    (SM.readAt F p τ).run before =
      ((((Source.readAt F p τ : Source.EM E Γ _).run (l, s)).1.map embed)
        |>.mapError StageHalt.source, before) := by
  dsimp only
  rw [sourceReadAt_run]
  let before : StageState E Γ := ⟨.ofSource l s, n, history⟩
  let value := if E.transientRoot p then (s.ex.transient.cells F.this).read p
    else (s.ex.world.accounts F.this).storage.read p
  have lookup : (before.core.journal.storageAt F p).read p = value.map embed :=
    storageAt_original s.ex F p
  change (SM.readAt F p τ).run before = _
  cases found : value with
  | none =>
    have missing : (before.core.journal.storageAt F p).read p = none :=
      lookup.trans (congrArg (fun x => x.map embed) found)
    rw [sm_readAt_empty _ _ _ _ missing]
    simp only [value] at found
    rw [found]
    rfl
  | some v =>
    have present : (before.core.journal.storageAt F p).read p = some (embed v) :=
      lookup.trans (congrArg (fun x => x.map embed) found)
    rw [sm_readAt_value F p τ before (embed v) present]
    simp only [value] at found
    rw [found]
    split <;> rename_i eq
    · cases eq
      rfl
    · rfl

private theorem stagedReadAt_state (F : Source.Fr) (p : Source.SPath) (τ : Source.STy)
    (s : StageState E Γ) : ((SM.readAt F p τ).run s).2 = s := by
  cases present : (s.core.journal.storageAt F p).read p with
  | none => rw [sm_readAt_empty F p τ s present]
  | some value =>
    rw [sm_readAt_value F p τ s value present]
    split <;> rfl

/-- Byte traversal leaves the entire staged state unchanged, even for inputs with pending data. -/
theorem loadStorageBytes_state (F : Source.Fr) (fuel : Nat) (p : Source.SPath)
    (i count : Nat) (s : StageState E Γ) :
    ((SM.loadStorageBytes F fuel p i count).run s).2 = s := by
  induction fuel generalizing i count with
  | zero => rfl
  | succ fuel ih =>
    cases count with
    | zero => rfl
    | succ count =>
      rw [SM.loadStorageBytes, sm_bind_run]
      have h := stagedReadAt_state F (p.go (.index i)) byteType s
      cases hr : (SM.readAt F (p.go (.index i)) byteType).run s with
      | mk result reached =>
        rw [hr] at h
        change reached = s at h
        subst reached
        cases result with
        | error error => rfl
        | ok value =>
          cases value with
          | original value =>
            change (((SM.loadStorageBytes F fuel p (i + 1) count >>= fun bytes =>
              pure (storageByte value :: bytes)) : SM E Γ (List UInt8)).run s).2 = s
            rw [sm_bind_run]
            have next := ih (i + 1) count
            cases nextRun : (SM.loadStorageBytes F fuel p (i + 1) count).run s with
            | mk result reachedState =>
              rw [nextRun] at next
              cases result <;> exact next

/-- Exact execution comparison with Source's original traversal, at the same fuel,
    offset and count, preserving the distinction between timeout and Source errors. -/
theorem loadStorageBytes_original (F : Source.Fr) (fuel : Nat) (p : Source.SPath) (i count : Nat)
    (l : Source.Locals E.layout Γ) (s : Source.St E) (history : History E n) :
    let before : StageState E Γ := ⟨.ofSource l s, n, history⟩
    let original := (Source.loadBytes F fuel p i count : Source.EM E Γ _).run (l, s)
    (SM.loadStorageBytes F fuel p i count).run before =
      (original.1.mapError StageHalt.source, before) ∧ original.2 = (l, s) := by
  dsimp only
  induction fuel generalizing i count with
  | zero => cases count <;> exact ⟨rfl, rfl⟩
  | succ fuel ih =>
    cases count with
    | zero => exact ⟨rfl, rfl⟩
    | succ count =>
      let path := p.go (.index i)
      let readByte : Source.EM E Γ (Source.Val E.layout byteType) := Source.readAt F path byteType
      let tail : Source.Val E.layout byteType → Source.EM E Γ (List UInt8) :=
        fun value => match value with
        | .fixedBytes bytes _ => do
          let rest ← Source.loadBytes F fuel p (i + 1) count
          pure (bytes.headD 0 :: rest)
      have sourceStep : (Source.loadBytes F (fuel + 1) p i (count + 1) :
          Source.EM E Γ _).run (l, s) = (readByte >>= tail).run (l, s) := by
        conv => lhs; delta Source.loadBytes
        dsimp only [readByte, path, tail, Nat.brecOn]
        rw [Source.Hoare.run_bind, Source.Hoare.run_bind]
        cases (Source.readAt F (p.go (.index i)) byteType :
            Source.EM E Γ _).run (l, s) with
        | mk result reached =>
          cases result with
          | error err => rfl
          | ok value =>
            cases value with
            | fixedBytes bytes valid =>
              conv => rhs; delta Source.loadBytes
            | memRef impossible _ => cases impossible
            | storRef impossible _ => cases impossible
            | cdRef impossible _ _ => cases impossible
      rw [sourceStep, Source.Hoare.run_bind, SM.loadStorageBytes, sm_bind_run, readAt_original_run]
      have readState : (readByte.run (l, s)).2 = (l, s) := by
        dsimp only [readByte]
        rw [sourceReadAt_run]
      dsimp only [readByte, path] at readState ⊢
      cases first : (Source.readAt F (p.go (.index i)) byteType :
          Source.EM E Γ _).run (l, s) with
      | mk result reached =>
        rw [first] at readState
        cases readState
        cases result with
        | error err => exact ⟨rfl, rfl⟩
        | ok value =>
          cases value with
          | memRef impossible _ => cases impossible
          | storRef impossible _ => cases impossible
          | cdRef impossible _ _ => cases impossible
          | fixedBytes bytes valid =>
            dsimp only [Except.map, Except.mapError, embed, tail, storageByte]
            rw [sm_bind_run, Source.Hoare.run_bind]
            obtain ⟨stage, original⟩ := ih (i + 1) count
            rw [stage]
            cases reached : (Source.loadBytes F fuel p (i + 1) count :
                Source.EM E Γ _).run (l, s) with
            | mk result final =>
              rw [reached] at original
              cases result <;> exact ⟨rfl, original⟩

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
