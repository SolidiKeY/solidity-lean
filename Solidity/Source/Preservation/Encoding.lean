import Solidity.Source.Preservation.AllocationSites


namespace Solidity.Source.Preservation
open EM
variable {E : Env} {Γ : RCtx}

theorem heapBytes_keep {P : EMState E Γ → Prop} (a : Nat) :
    Hoare P (heapBytes a) (fun _ y => P y) (fun _ y => P y) := by
  unfold heapBytes
  refine Hoare.bind (heapObj_get (a := a) fun y h _ => h) fun ⟨t, d⟩ => ?_
  cases d <;> first
    | exact Hoare.pure' fun _ h => h.1
    | exact Hoare.halt' fun _ h => h.1

theorem bytesOfRV_mem {H : HeapTy} (F : Fr) (n : Nat) {t : STy} (v : RVal E.layout t) :
    Hoare (MemOK E H) (bytesOfRV F n v : EM E Γ _)
      (fun _ y => MemOK E H y) (fun _ y => MemOK E H y) := by
  unfold bytesOfRV
  split
  · exact Hoare.pure' fun _ h => h
  · exact heapBytes_keep _
  · refine Hoare.bind ((loadOK F n).mem H _ _) fun d => ?_
    cases d <;> first
      | exact Hoare.pure' fun _ h => h.1
      | exact Hoare.halt' fun _ h => h.1
  · exact Hoare.pure' fun _ h => h
  · exact Hoare.halt' fun _ h => h

theorem encodeOne_mem {H : HeapTy} (F : Fr) (n : Nat) (packed : Bool)
    {t : STy} (v : RVal E.layout t) :
    Hoare (MemOK E H) (encodeOne F n packed v : EM E Γ _)
      (fun _ y => MemOK E H y) (fun _ y => MemOK E H y) := by
  unfold encodeOne
  split
  · split <;> exact Hoare.pure' fun _ h => h
  · split <;> exact Hoare.pure' fun _ h => h
  · exact Hoare.bind (bytesOfRV_mem F n _) fun _ => Hoare.pure' fun _ h => h
  · exact Hoare.bind (bytesOfRV_mem F n _) fun _ => Hoare.pure' fun _ h => h
  · exact Hoare.bind (bytesOfRV_mem F n _) fun _ => Hoare.pure' fun _ h => h
  · split
    · split
      · split <;> exact Hoare.pure' fun _ h => h
      · exact Hoare.pure' fun _ h => h
    · exact Hoare.halt' fun _ h => h
  · exact Hoare.halt' fun _ h => h

theorem encodeParts_mem {H : HeapTy} (F : Fr) (n : Nat) (packed : Bool) :
    ∀ {ts : List STy} (vs : RVals E.layout ts),
    Hoare (MemOK E H) (encodeParts F n packed vs : EM E Γ _)
      (fun _ y => MemOK E H y) (fun _ y => MemOK E H y)
  | _, .nil => Hoare.pure' fun _ h => h
  | _, .cons v vs => Hoare.bind (encodeOne_mem F n packed v) fun _ =>
      Hoare.bind (encodeParts_mem F n packed vs) fun _ => Hoare.pure' fun _ h => h

theorem encodeVals_mem {H : HeapTy} (F : Fr) (n : Nat) (packed : Bool)
    {ts : List STy} (vs : RVals E.layout ts) :
    Hoare (MemOK E H) (encodeVals F n packed vs : EM E Γ _)
      (fun _ y => MemOK E H y) (fun _ y => MemOK E H y) := by
  unfold encodeVals
  exact Hoare.bind (encodeParts_mem F n packed vs) fun _ =>
    Hoare.ite' (fun _ => Hoare.pure' fun _ h => h) (fun _ => Hoare.pure' fun _ h => h)

example {E : Env} {Γ : RCtx} {ts : List STy} (G : Glob E) (F : Fr) (n : Nat)
    (k : AbiKind) (args : RArgs E Γ ts) (plan : FailureExecution.RuntimePlan) (known : Bool) :
    evalE (plan := plan) (calldataKnown := known) G F (n+1) (.abiEncode k args) = (do
      let vs ← evalArgs (plan := plan) (calldataKnown := known) G F n args
      let data ← match k, vs with
        | .encode, vs => encodeVals F n false vs
        | .encodePacked, vs => encodeVals F n true vs
        | .encodeWithSelector, .cons s vs => do
          let sel := (← getV (← convRV F n (.fixedBytes 4 (by decide)) s)).bytesOf
          pure (sel ++ (← encodeVals F n false vs))
        | .encodeWithSignature, .cons s vs => do
          let sig ← bytesOfRV F n s
          pure ((wordBytes (G.fixed.hash sig)).take 4 ++ (← encodeVals F n false vs))
        | _, _ => halt (.stuck "abi arguments")
      return .val (← allocRef (Data.bytes (l := .memory) data))) := by
  cases known <;> rfl

theorem evalE_abiEncode_mem (G : Glob E) (F : Fr) (n : Nat) {H : HeapTy}
    {ts : List STy} (args : RArgs E Γ ts)
    (ha : Hoare (MemOK E H) (evalArgs G F n args)
      (fun _ y => MemOK E H y) (fun _ y => MemOK E H y)) :
    Hoare (MemOK E H) (evalE G F (n + 1) (.abiEncode .encode args))
      (fun v y => MemOK E H y ∧ RValOK E y.2.heap.ty v) (fun _ y => MemOK E H y) := by
  simp only [evalE]
  exact Hoare.bind ha fun vs => Hoare.bind (encodeVals_mem F n false vs) fun bs =>
    Hoare.bind (allocBytes_mem bs) fun v => Hoare.pure' fun _ h => h

#print axioms bytesOfRV_mem
#print axioms encodeVals_mem
#print axioms evalE_abiEncode_mem


theorem encode_storage_bytes_timeout_two (frame : Fr) (path : SPath)
    (packed : Bool) (before : EMState E Γ) (byte : UInt8)
    (lengthRead : (readLen frame path : EM E Γ Nat).run before = (.ok 2,before))
    (firstRead : (readAt frame (path.go (.index 0)) (.fixedBytes 1 (by decide)) : EM E Γ _).run before =
      (.ok (.fixedBytes [byte] rfl),before)) :
    (encodeVals frame 2 packed
      (.cons (.val (.storRef rfl path) : RVal E.layout (.bytes .storage)) .nil) : EM E Γ Roadmap.Bytes).run before =
      (.error .timeout,before) := by
  have copied : (loadBytes frame 1 path 0 2 : EM E Γ _).run before =
      (.error .timeout,before) := by
    change ((do
      let value ← readAt (E := E) frame (path.go (.index 0)) (.fixedBytes 1 (by decide))
      match value with
      | .fixedBytes bs _ => pure ((bs.headD 0) :: (← loadBytes frame 0 path 1 1))) :
        EM E Γ (List UInt8)).run before = _
    rw [Hoare.run_bind,firstRead]
    rfl
  have loaded : (loadMem frame 2 (.bytes .memory) path : EM E Γ _).run before =
      (.error .timeout,before) := by
    change ((do pure (Data.bytes (← loadBytes frame 1 path 0 (← readLen frame path)))) :
      EM E Γ (Data E.layout (.bytes .memory))).run before = _
    rw [Hoare.run_bind,lengthRead]
    change ((do pure (Data.bytes (← loadBytes frame 1 path 0 2))) :
      EM E Γ (Data E.layout (.bytes .memory))).run before = _
    rw [Hoare.run_bind,copied]
  simp only [encodeVals,encodeParts,encodeOne,bytesOfRV,Hoare.run_bind,loaded]
/-- info: 'Solidity.Source.Preservation.encode_storage_bytes_timeout_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms encode_storage_bytes_timeout_two

end Solidity.Source.Preservation
