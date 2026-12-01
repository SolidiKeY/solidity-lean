import Solidity.Correctness.Lowering.Sim.Match.AssociationV2.Occurrence

namespace Solidity.Examples.Lowering.Sim.AssociationV2.Occurrence

open Solidity.ElabCallTrace
open Solidity.Correctness.Lowering.Sim.AssociationV2.Occurrence

variable [FreshNames] {C : Contract}

/-- Void nonrecursive calls preserve both caller states and have no event. -/
example (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo) :
    assembleCallTrace (C := C) "f" [] [] .nil .none none [] [] [] none sc locals memo =
      .ok (((.of [] (.call "f" .nil .none .nil), none), locals), memo) := by rfl

/-- Scalar result lookup retains the actual target index in a nonempty caller. -/
example :
    assembleCallTrace (C := C) "f" [] [(.user "x", .val .bool)] .nil
      (.val .bool (.user "r")) (some (.user "x", .bool)) [] [] [] none =
      pure (.of [(.user "x", .val .bool)]
        (.call "f" .nil (.val .bool (.user "r") (some .here)) .nil), none) := by rfl

/-- Multiple return binders retain their dependent order and output slots. -/
example (r s : Var) :
    assembleCallTrace (C := C) "f" [] [] .nil (.rets [(.val .bool, r), (.val .uint, s)])
      none [] [] [] none =
      pure (.of [] (.call "f" .nil (.rets ((RetBinders.nil.snoc .bool r).snoc .uint s)) .nil),
        none) := by rfl

/-- Memory return validation retains its default and map-free certificates. -/
example (r : Var) :
    assembleCallTrace (C := C) "f" [] [] .nil (.mem bytesR r) none [] [] [] none =
      pure (.of [] (.call "f" .nil (.mem bytesR r (by decide) (by decide)) .nil), none) := by rfl

/-- Storage return assembly introduces an alias slot, with no checked event. -/
example (R : RefTy) (r : Var) :
    assembleCallTrace (C := C) "f" [] [] .nil (.storage R r) none [] [] [] none =
      pure (.of [] (.call "f" .nil (.storage R r) .nil), none) := by rfl

/-- A reused thunk can emit callRec while retaining an absent event and the
maker's actual state update; recursion is not itself a first-frame occurrence. -/
example (sc : ElabScope) (locals : ECtx × Nat) (memo nextMemo : CallMemo) (n : Nat)
    (below : Unit → Prog C [] []) :
    assembleCallTrace "f" [] [] .nil .none none [] [] []
      (some (n, fun F _ => do
        modify fun (Γ, k) => (Γ, k + 1)
        modifyThe CallMemo fun _ => nextMemo
        pure ((if h : F = [] then h ▸ below else fun _ => Prog.recBase), none))) sc locals memo =
      .ok (((.of [] (.callRec "f" n .nil .none below), none),
        (locals.1, locals.2 + 1)), nextMemo) := by simp [assembleCallTrace]; rfl

/-- Validation fails before a maker which would return a different error. -/
example (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo) :
    assembleCallTrace (C := C) "f" [] [] .nil (.val .bool (.user "r"))
      (some (.user "missing", .bool)) [] [] []
      (some (recDepth, fun _ _ => throw "maker reached")) sc locals memo =
        .error "missing is not declared" := by rfl

/-- Invalid multiple-return binders fail even on the recursive branch. -/
example (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo) :
    assembleCallTrace (C := C) "f" [] [] .nil (.rets [(.old, .user "r")]) none [] [] []
      (some (recDepth, fun _ _ => throw "maker reached")) sc locals memo =
        .error "internal: a return binder that is neither a value nor in memory" := by rfl

/-- The none-kind declaration fold is checked before invoking recursion. -/
example (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo) :
    assembleCallTrace (C := C) "f" [] [] .nil .none none [] [(.user "r", .store)] []
      (some (recDepth, fun _ _ => throw "maker reached")) sc locals memo =
        .error "internal: f's return r is neither a value nor in memory" := by rfl

/-- A nonrecursive body with an unavailable local fails placement. -/
example (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo) :
    (assembleCallTrace (C := C) "f" [] [] .nil .none none [] []
      [.of [(.user "missing", .val .bool)] (.assert (.simple (.local .here)))]
      none sc locals memo).toOption = none := by
  let body : SProg C := [.of [(.user "missing", .val .bool)] (.assert (.simple (.local .here)))]
  let p : Prepared C [] := ⟨[], [], .none, body⟩
  obtain ⟨err, hplace⟩ : ∃ err, SProg.chain [] [] body = .error err := ⟨_, rfl⟩
  have hd := (nonrecursive_error "f" [] [] .nil p sc locals memo err).mpr hplace
  have ha := (assemble_error "f" [] [] .nil .none none [] [] body none sc locals memo err).mpr
    (Or.inr ⟨p, locals, memo, rfl, hd⟩)
  rw [ha]
  rfl

/-- Mapping returns fail memory validation before a recursive maker runs. -/
example (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo) :
    (assembleCallTrace (C := C) "f" [] [] .nil
      (.mem (.mapping .uint (.prim .bool)) (.user "r")) none [] [] []
      (some (recDepth, fun _ _ => pure ((fun _ => Prog.recBase), none)))
      sc locals memo).toOption = none := by rfl

/-- A failing recursive maker reaches assembly unchanged through the exported
error laws, with no placement or frame event manufactured. -/
example (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo) (err : String) (r : Var) :
    assembleCallTrace (C := C) "f" [] [] .nil (.storage bytesR r) none [] [] []
      (some (recDepth, fun _ _ => throw err)) sc locals memo = .error err := by
  let p : Prepared C [] := ⟨[.alias bytesR], [.alias bytesR], .storage bytesR r, []⟩
  apply (assemble_error "f" [] [] .nil (.storage bytesR r) none [] [] []
    (some (recDepth, fun _ _ => throw err)) sc locals memo err).mpr
  refine Or.inr ⟨p, locals, memo, rfl, ?_⟩
  exact (recursive_error "f" [] [] .nil p recDepth (fun _ _ => throw err)
    sc locals memo err).mpr rfl

/-- A site consumer extracts absence from an actual nonrecursive success;
call output and final states need not be reconstructed by the consumer. -/
example (sc : ElabScope) (locals afterLocals : ECtx × Nat) (memo afterMemo : CallMemo)
    (call : SStmt C) (event : Option (FirstFrameEvent C)) (r : Var)
    (h : assembleCallTrace "f" [] [] .nil (.storage bytesR r) none [] [] [] none
      sc locals memo = .ok (((call, event), afterLocals), afterMemo)) : event = none := by
  exact nonrecursive_no_event "f" [] [] .nil (.storage bytesR r) none [] [] []
    sc locals afterLocals memo afterMemo call event h

private def frame (sc : ElabScope) (F : Ctx) (ns : List Var) (n : Nat)
    (below : Unit → Prog C F F) : RecursiveFrameInput C F :=
  { alias := "f", params := [], rets := ns, raw := [], outer := sc, funs := [],
    selfFrame := false, locals := [], start := 3, afterLowerCounter := 7,
    placementNames := ns, depth := n, below }

private def callback : List RawStmt → ElabM (SProg C) := fun _ => do
  modify fun (Γ, k) => (Γ, k + 1)
  pure []

/-- A genuine checked frame supplies both the installed lazy thunk and event;
its counter update reaches the caller, while its memo stays in the event. -/
example (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo) (r : Var) :
    assembleCallTrace (C := C) "f" [] [] .nil (.storage bytesR r) none [] [] []
      (some (recDepth, fun F ns =>
        (fun q => (q.1, some q.2)) <$> checkFirstFrameEvent callback (frame sc F ns)
          default 0 0 [] sc (locals, memo) (locals, memo))) sc locals memo =
      .ok (((.of [] (.callRec "f" recDepth .nil (.storage bytesR r)
        (recursiveFrameThunk callback (frame sc [.alias bytesR] [r]))),
        some (FirstFrameEvent.ofFrame default 0 0 [] sc (locals, memo) (locals, memo)
          (frame sc [.alias bytesR] [r] (recDepth - 1) (fun _ => Prog.recBase))
          ⟨[], ([], 8), {}, ⟨[.alias bytesR], .nil⟩⟩)), (locals.1, 8)), memo) := by rfl

/-- The exported occurrence theorem is usable on a successful concrete maker;
no checked-frame success is supplied as a premise. -/
example (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo) :
    ∃ output, runRecursiveFrame (callback (C := C))
      (frame sc [] [] (recDepth - 1) (fun _ => Prog.recBase)) = .ok output := by
  have h := checked_occurrence (C := C) "f" [] [] .nil .none none [] [] []
    ⟨[], [], .none, []⟩ recDepth
    (fun F ns => (fun q => (q.1, some q.2)) <$>
      checkFirstFrameEvent callback (frame sc F ns) default 0 0 [] sc (locals, memo) (locals, memo))
    callback (frame sc [] []) default 0 0 [] sc (locals, memo) (locals, memo)
    sc locals locals (locals.1, 8) memo memo memo _ _ rfl rfl rfl (by rfl)
  exact ⟨h.choose, h.choose_spec.1⟩

#print axioms assemble_eq
#print axioms checked_occurrence

end Solidity.Examples.Lowering.Sim.AssociationV2.Occurrence
