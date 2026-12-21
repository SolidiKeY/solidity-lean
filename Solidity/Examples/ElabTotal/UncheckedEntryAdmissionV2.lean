import Solidity.Correctness.Elab.KnotStable.HoistArgumentTrace
import Solidity.Syntax.Checked
import Solidity.Semantics.Run
import Solidity.Syntax.Elab.Stmt
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Syntax.Elab.UncheckedEntryV2
import Solidity.Goals.LoweringDiagramV3
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings
/-!
Kernel controls for existing guard and loop-probe outcomes in unchecked-entry reconciliation.
These laws describe panic-guard continuations, complete loop-probe results, and private
result-selection controls. The controls select prepared success first, retry the original
action on prepared failure, and retain the prepared error on joint failure. The list-entry
instance pairs the original entry with the unapproved quotient/remainder producer candidate.
These private controls do not establish semantic repair or adopt a public entry interface.
-/
namespace Solidity.Examples.ElabTotal.UncheckedEntryAdmissionV2
open Semantics

/-- A Solidity signed256 raw local retains its declared type without recursive equation rewriting. -/
private theorem raw_name_int_type (C : Contract) [FreshNames] (Γ : ECtx) (x : String)
    (h : lookupBy x Γ = some (.val .int)) :
    intTyOf C Γ (.name x) = some (.int, 256) := by
  change (match lookupBy x Γ with
    | some (.val p n _) => some (p, n)
    | some _ => some (.uint, 256)
    | none => match C.rootType x with
      | some (.prim p) => some (p, (lookupBy x C.widths).getD 256)
      | _ => some (.uint, 256)) = _
  rw [h]

/-- Generated `if (!g) revert Panic(code)`: exact success and halt outcomes. -/
private theorem guard_complete_run {C : Contract} {Γ : Ctx}
    (σ : State C Γ) (code : Nat) (g : Val C Γ .bool) :
    (panicStmt code g).runR σ =
      match g.evalT σ with
      | .error h => .error h
      | .ok true => .ok ⟨σ, List.prefix_refl _⟩
      | .ok false => .error (THalt.ofData (encodePanic code)) := by
  change TRun.ite g .refl TRun.nil .refl
    (TRun.seq (TRun.revertData [.bytes (encodePanic code)]) TRun.nil) σ = _
  cases h : g.evalT σ with
  | error halt => simp only [TRun.ite, h, bind, Except.bind]
  | ok b =>
    cases b
    · simp [TRun.ite, h, boolT, TRun.seq, TRun.revertData,
        RevPart.evalT, bind, Except.bind, Except.map, pure, Except.pure]
    · simp only [TRun.ite, h, bind, Except.bind]
      rfl

/-- The guarded Solidity continuation runs in the identical full state on success. -/
private theorem guard_then_complete_run {C : Contract} {Γ Δ : Ctx}
    (σ : State C Γ) (code : Nat) (g : Val C Γ .bool) (tail : Prog C Γ Δ) :
    (Prog.cons (panicStmt code g) tail).runR σ =
      match g.evalT σ with
      | .error h => .error h
      | .ok true => tail.runR σ
      | .ok false => .error (THalt.ofData (encodePanic code)) := by
  change TRun.seq (panicStmt code g).runR tail.runR σ = _
  unfold TRun.seq
  rw [guard_complete_run]
  cases h : g.evalT σ with
  | error halt => rfl
  | ok b =>
    cases b
    · rfl
    · dsimp only
      cases tail.runR σ <;> rfl


/-- An ordered Solidity panic-check prefix retains the first halt and full continuation. -/
private theorem guards_then_complete_run {C : Contract} {Γ Δ : Ctx}
    (σ : State C Γ) (gs : Checked.PGuards C Γ) (tail : Prog C Γ Δ) :
    (gs.foldr (fun (code, g) rest => Prog.cons (panicStmt code g) rest) tail).runR σ =
      gs.foldr (fun (code, g) rest =>
        match g.evalT σ with
        | .error h => .error h
        | .ok true => rest
        | .ok false => .error (THalt.ofData (encodePanic code))) (tail.runR σ) := by
  induction gs with
  | nil => rfl
  | cons guard gs ih =>
    rcases guard with ⟨code, g⟩
    simp only [List.foldr_cons, guard_then_complete_run, ih]


/-- A Solidity loop probe restores locals/counter, retains its full memo, and checks the original expression. -/
private theorem loop_probe_complete_run (C : Contract) [FreshNames]
    (hoist : RawExpr → ElabM (SProg C × RawExpr))
    (Γ : NCtx) (p : PrimTy) (e : RawExpr) (what : String)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    loopExprWith C hoist Γ p e what sc st memo =
      match hoist e sc st memo with
      | .error err => .error err
      | .ok (((P, _), _), afterMemo) =>
        if P.isEmpty then
          (check C Γ p e).map (fun v => ((v, st), afterMemo))
        else
          .error s!"{e.toStr}: a loop's {what} needs a statement before it (an effect, a call, \
            a cast, a narrow operation or a constructor), and is evaluated again each iteration" := by
  dsimp only [loopExprWith, Bind.bind, ReaderT.bind, StateT.bind, Except.bind,
    get, MonadState.get, getThe, MonadStateOf.get, StateT.get,
    set, MonadStateOf.set, StateT.set, liftM, monadLift, MonadLift.monadLift,
    pure, Pure.pure, StateT.pure, Except.pure, ReaderT.pure]
  cases h : hoist e sc st memo with
  | error err => rfl
  | ok output =>
    rcases output with ⟨⟨⟨P, rewritten⟩, after⟩, afterMemo⟩
    cases empty : P.isEmpty <;>
      simp [empty, checkIn, ElabM.lift, StateT.lift, Except.map]
    · rfl
    · cases check C Γ p e <;> rfl


/-- A quantified Solidity invariant restores its binder state but retains the body's complete memo. -/
private theorem invariant_binder_complete_run (C : Contract) [FreshNames]
    (loop : (Γ : NCtx) → (p : PrimTy) → RawExpr → String → ElabM (Val C Γ.ctx p))
    (Γ : NCtx) (p : PrimTy) (x : String) (body : RawInv)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    loopQWith C loop Γ (.all p x body) sc st memo =
      match loopQWith C loop ((Var.ofName x, .val p) :: Γ) body
          sc ((x, .val p) :: st.1, st.2) memo with
      | .error err => .error err
      | .ok ((q, _), afterMemo) =>
        .ok ((.all (Var.ofName x) p q, st), afterMemo) := by
  dsimp only [loopQWith, Bind.bind, ReaderT.bind, StateT.bind, Except.bind,
    get, MonadState.get, getThe, MonadStateOf.get, StateT.get,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    set, MonadStateOf.set, StateT.set, liftM, monadLift, MonadLift.monadLift,
    pure, Pure.pure, StateT.pure, Except.pure, ReaderT.pure]
  cases loopQWith C loop ((Var.ofName x, .val p) :: Γ) body
      sc ((x, .val p) :: st.1, st.2) memo <;> rfl

/-- Solidity quantified specifications consult only the Boolean invariant callback, even beneath binders. -/
private theorem invariant_callback_congr (C : Contract) [FreshNames]
    (left right : (Γ : NCtx) → (p : PrimTy) → RawExpr → String → ElabM (Val C Γ.ctx p))
    (h : ∀ Γ e, left Γ .bool e "invariant" = right Γ .bool e "invariant")
    (Γ : NCtx) (body : RawInv) :
    loopQWith C left Γ body = loopQWith C right Γ body := by
  induction body generalizing Γ with
  | expr e => simp only [loopQWith, h]
  | imp a b => simp only [loopQWith, h]
  | all p x body ih => simp only [loopQWith, ih]

/-- The actual Solidity loop arm routes only its condition to a replacement callback.
Specifications retain their callbacks, but consume the replacement's returned state. -/
private theorem local_loop_condition_route (C : Contract) [FreshNames]
    (rc : ElabRec C)
    (replacement : (Γ : NCtx) → (p : PrimTy) → RawExpr → String → ElabM (Val C Γ.ctx p))
    (annotation : RawLoopSpec) (condition : RawExpr) (body : List RawStmt) :
    elabStmt1With C
      { rc with loopExpr := fun Γ p e label =>
          if label = "condition" then replacement Γ p e label else rc.loopExpr Γ p e label }
      (.loop annotation condition body) = (do
        let Γ ← nctx
        let c ← replacement Γ .bool condition "condition"
        let a := if annotation.inv.isEmpty && !annotation.qinv.isEmpty then
            { annotation with inv := [.bool true] } else annotation
        let a : LoopAnn C Γ.ctx ← match a.inv, a.unwind with
          | [], u => do
            if a.dec.isSome then throw "a loop's `decreases` clause without an `invariant`"
            pure (u.map LoopAnn.unwind |>.getD LoopAnn.auto)
          | i :: is, none => do
            let I ← rc.loopExpr Γ .bool
              (RawExpr.andAll (i :: is).dropLast ((i :: is).getLast?.getD i)) "invariant"
            let qs ← a.qinv.mapM (rc.loopQ Γ)
            match a.dec with
            | some (.tuple (first :: second :: rest)) =>
              let first ← rc.loopExpr Γ .uint first "variant component"
              let second ← rc.loopExpr Γ .uint second "variant component"
              let rest ← rest.mapM fun d => rc.loopExpr Γ .uint d "variant component"
              pure (.invLex I (.cons first (.cons second (.ofList rest))) a.brk qs)
            | some (.tuple _) => throw "a loop's lexicographic variant needs at least two components"
            | dec => pure (.inv I
                (← dec.mapM fun d => rc.loopExpr Γ .uint d "variant") a.brk qs)
          | _ :: _, some _ => throw "a loop has an `invariant` or an `unwind` clause, not both"
        pure [.of Γ (.loop a c (← rc.elabScope Γ body).2)]) := by
  rfl

open Goals.Shrink.Lowering in
/-- Replacing Solidity output fields preserves exact input linkage at every caller site.
This does not supply an elaboration receipt, placement, acceptance or association. -/
private theorem output_linkage_update (b : Body) (u : Emitted)
    (after : Correctness.Lowering.Checker.Snapshot) (code : SProg u.C)
    (placed : Blk u.C u.Γ) :
    let changed : Emitted := { u with output :=
      { u.output with afterElab := after, elaborated := code, program := placed } }
    (Lowered b changed ↔ Lowered b u) ∧
    (Threaded b changed ↔ Threaded b u) ∧
    (ThreadedV2 b changed ↔ ThreadedV2 b u) := by
  cases b.site <;> exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Intrinsic condition at the full-width signed-loop boundary; no producer receipt is asserted. -/
private def signed_loop_boundary {C : Contract} {Γ : Ctx} (wrapping : Bool) : Val C Γ .bool :=
  let a : Val C Γ .int := .simple (.lit (2^255 - 1) (by decide +kernel))
  let b : Val C Γ .int := .simple (.lit 1 (by decide))
  let sum := if wrapping then
      UncheckedEntryV2.signedWord 256 (.binop .addW rfl rfl
        (.unop .toUint rfl rfl a) (.unop .toUint rfl rfl b))
    else .binop .add rfl rfl a b
  .binop .lt rfl rfl sum (.simple (.lit 0 (by decide)))

private instance {α : Type} [DecidableEq α] : DecidableEq (TRes α) := fun a b =>
  match a, b with
  | .error x, .error y => decidable_of_iff (x = y)
      (by constructor <;> intro h <;> cases h <;> rfl)
  | .ok x, .ok y => decidable_of_iff (x = y)
      (by constructor <;> intro h <;> cases h <;> rfl)
  | .error _, .ok _ => isFalse (by intro h; cases h)
  | .ok _, .error _ => isFalse (by intro h; cases h)

/-- `(maxInt256 + 1) < 0`: wrapping returns true; ordinary intrinsic addition halts exactly. -/
private theorem signed_loop_boundary_run {C : Contract} {Γ : Ctx} (σ : State C Γ) :
    (signed_loop_boundary true).evalT σ = .ok true ∧
    (signed_loop_boundary false).evalT σ = .error .revert := by
  have state_free (wrapping : Bool) :
      (signed_loop_boundary wrapping).evalT σ =
        (signed_loop_boundary (C := { vars := [] }) (Γ := []) wrapping).evalT
          (State.init { vars := [] }) := by
    cases wrapping <;> rfl
  rw [state_free true, state_free false]
  decide +kernel

/-- Rewrite a local loop's specification expressions before its condition. -/
private def map_loop_pair (f : RawExpr → Except String RawExpr)
    (a : RawLoopSpec) (c : RawExpr) : Except String (RawLoopSpec × RawExpr) := do
  let a' ← a.mapM f
  let c' ← f c
  pure (a', c')

/-- Exact loop mapping, including either refusal; the body is not traversed. -/
private theorem map_loop_complete (f : RawExpr → Except String RawExpr)
    (a : RawLoopSpec) (c : RawExpr) (body : List RawStmt) :
    (RawStmt.loop a c body).mapExprsM f =
      (do let (a', c') ← map_loop_pair f a c; pure (.loop a' c' body)) := by
  simp only [RawStmt.mapExprsM, map_loop_pair, bind_assoc, pure_bind]

/-- Byte preprocessing has no extra local-loop wrapper or new refusal. -/
private theorem bytes_loop_complete (C : Contract) [FreshNames] (Γ : ECtx)
    (a : RawLoopSpec) (c : RawExpr) (body : List RawStmt) :
    bytesStmt C Γ (.loop a c body) =
      (do let (a', c') ← map_loop_pair (bytesPure C Γ) a c; pure (.loop a' c' body)) := by
  simp only [bytesStmt, bind_pure]
  exact map_loop_complete _ _ _ _

/-- The concrete structural hoister leaves every local-loop input and state intact. -/
private theorem hoist_loop_complete (C : Contract) [FreshNames] (rc : ElabRec C)
    (a : RawLoopSpec) (c : RawExpr) (body : List RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hoistStmtWith C rc (.loop a c body) sc st memo =
      .ok ((([], .loop a c body), st), memo) := rfl

/-- The existing ordered whole-use refusal traversal, in either elaboration monad. -/
private def local_loop_whole {m : Type → Type} [Monad m] [MonadExceptOf String m]
    (C : Contract) [FreshNames] (Γ : ECtx) (es : List RawExpr) : m Unit := do
  for e in es do
    if let some w := narrowWholeUse? C Γ e then
      throw s!"{w.toStr} has a narrow element, key or value: it is used through an index, \
        `.length`, `.push`, `.pop` or `delete`, or whole where the same narrow positions are \
        expected, not whole"

/-- Whole-use validation returns the original complete state or its first exact error. -/
private theorem local_loop_whole_run (C : Contract) [FreshNames] (Γ : ECtx)
    (es : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    local_loop_whole (m := ElabM) C Γ es sc st memo =
      (local_loop_whole (m := Except String) C Γ es).map (fun _ => (((), st), memo)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases h : narrowWholeUse? C Γ e <;>
      simp only [local_loop_whole, List.forIn_cons, h]
    all_goals first | exact ih | rfl

/-- Existing local-loop prefix, retaining syntax on both sides of narrowing. -/
private def local_loop_prefix (C : Contract) [FreshNames] (sc : ElabScope) (Γ : ECtx)
    (a : RawLoopSpec) (c : RawExpr) :
    Except String ((RawLoopSpec × RawExpr) × (RawLoopSpec × RawExpr)) := do
  let (a, c) ← map_loop_pair (RawExpr.orderNamed sc.funs) a c
  let (a, c) ← map_loop_pair (fnPure C Γ) a c
  let (a, c) ← map_loop_pair (bytesPure C Γ) a c
  local_loop_whole C Γ (a.exprs ++ [c])
  let post ← map_loop_pair (narrowPure C sc.unchecked Γ) a c
  pure ((a, c), post)

/-- The actual local-loop prefix and continuation, without a successful-prefix premise. -/
private theorem local_loop_prefix_complete (C : Contract) [FreshNames] (rc : ElabRec C)
    (a : RawLoopSpec) (c : RawExpr) (body : List RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    elabStmtPWith C {rc with hoistStmt := hoistStmtWith C rc} (.loop a c body) sc st memo =
      (do let (_, (a', c')) ← local_loop_prefix C sc st.1 a c
          rc.elabStmt1 (.loop a' c' body) sc st memo) := by
  unfold elabStmtPWith
  conv => lhs; whnf
  rw [map_loop_complete]
  unfold local_loop_prefix
  cases ho : map_loop_pair (RawExpr.orderNamed sc.funs) a c with
  | error err => rfl
  | ok pair =>
    rcases pair with ⟨a1, c1⟩
    conv => lhs; whnf
    conv => rhs; dsimp only [bind, Except.bind, pure, Except.pure]
    rw [map_loop_complete]
    cases hf : map_loop_pair (fnPure C st.1) a1 c1 with
    | error err => rfl
    | ok pair =>
      rcases pair with ⟨a2, c2⟩
      conv => lhs; whnf
      conv => rhs; dsimp only [bind, Except.bind, pure, Except.pure]
      rw [bytes_loop_complete C st.1 a2 c2 body]
      cases hb : map_loop_pair (bytesPure C st.1) a2 c2 with
      | error err => rfl
      | ok pair =>
        rcases pair with ⟨a3, c3⟩
        conv => lhs; whnf
        conv => rhs; dsimp only [bind, Except.bind, pure, Except.pure]
        cases hunc : sc.unchecked <;> simp only [Bool.false_eq_true, if_false]
        all_goals conv => lhs; whnf
        all_goals simp only [List.forIn_map, RawStmt.exprs, Bool.false_eq_true, if_false]
        all_goals
          have hw := local_loop_whole_run C st.1 (a3.exprs ++ [c3]) sc st memo
          conv at hw => lhs; unfold local_loop_whole
          have hu : (fun _ : Unit => (pure () : ElabM Unit)) = pure := by
            funext u; cases u; rfl
          simp only [hu, bind_pure] at hw
          erw [hw]
          cases hv : local_loop_whole (m := Except String) C st.1 (a3.exprs ++ [c3]) with
          | error err => rfl
          | ok value =>
            cases value
            conv => lhs; whnf
            conv => rhs; dsimp only [bind, Except.bind, pure, Except.pure]
            rw [map_loop_complete]
            simp only [hunc]
            cases hn : map_loop_pair (narrowPure C sc.unchecked st.1) a3 c3 with
            | error err => simp only [hunc] at hn; rw [hn]; rfl
            | ok pair =>
              rcases pair with ⟨a4, c4⟩
              simp only [hunc] at hn
              rw [hn]
              conv => lhs; whnf
              conv => rhs; whnf
              cases he : rc.elabStmt1 (.loop a4 c4 body) sc st memo <;> simp only [he]
              all_goals rfl


/-- The existing comparison checker, retaining literal-directed operand selection. -/
private def comparison_value (C : Contract) [FreshNames] (Γ : NCtx) (a b : RawExpr) :
    Except String (Val C Γ.ctx .bool) := do
  let t ← if a.isLit then synth C Γ b else synth C Γ a
  let some ⟨p, _⟩ := t.toVal? |
    throw s!"{(if a.isLit then b else a).toStr}: an operand of reference type {t.ty}"
  match h : BinOp.lt.accepts p with
  | true => pure (.binop .lt h rfl (← check C Γ p a) (← check C Γ p b))
  | false => throw s!"operator {BinOp.sym .lt} does not take {p.toStr}"

/-- Less-than is never rational constant arithmetic, even with literal operands. -/
private theorem comparison_not_constant (a b : RawExpr) :
    (RawExpr.binop .lt a b).constRat? = none := by
  simp only [RawExpr.constRat?]
  cases a.constRat? <;> cases b.constRat? <;> rfl

/-- Synthesis retains the comparison result and every operand refusal. -/
private theorem comparison_synth_complete (C : Contract) [FreshNames]
    (Γ : NCtx) (a b : RawExpr) :
    synth C Γ (.binop .lt a b) =
      (comparison_value C Γ a b).map (TExpr.val .bool) := by
  have hp : (BinOp.lt == BinOp.pow) = false := rfl
  have hr : (BinOp.lt == BinOp.shr) = false := rfl
  have hl : (BinOp.lt == BinOp.shl) = false := rfl
  rw [synth]
  simp only [comparison_not_constant, Bool.not_false, Bool.and_true,
    hp, hr, hl, Bool.and_false, Bool.false_eq_true, if_false, pure_bind]
  unfold comparison_value
  cases a.isLit <;> simp only [Bool.false_eq_true, if_false, if_true]
  case false =>
    cases hs : synth C Γ a with
    | error err => rfl
    | ok t =>
      cases ht : t.toVal? with
      | none => simp only [bind, Except.bind, ht, Except.map]; rfl
      | some pv =>
        rcases pv with ⟨p, v⟩
        simp only [bind, Except.bind, ht, Except.map]
        cases p with
        | bool => rfl
        | uint => cases check C Γ .uint a <;> cases check C Γ .uint b <;> rfl
        | int => cases check C Γ .int a <;> cases check C Γ .int b <;> rfl
  case true =>
    cases hs : synth C Γ b with
    | error err => rfl
    | ok t =>
      cases ht : t.toVal? with
      | none => simp only [bind, Except.bind, ht, Except.map]; rfl
      | some pv =>
        rcases pv with ⟨p, v⟩
        simp only [bind, Except.bind, ht, Except.map]
        cases p with
        | bool => rfl
        | uint => cases check C Γ .uint a <;> cases check C Γ .uint b <;> rfl
        | int => cases check C Γ .int a <;> cases check C Γ .int b <;> rfl

  all_goals intro h; cases h

/-- Exact comparison checking, including operand selection and every refusal. -/
private theorem comparison_value_complete (C : Contract) [FreshNames]
    (Γ : NCtx) (a b : RawExpr) :
    check C Γ .bool (.binop .lt a b) = comparison_value C Γ a b := by
  rw [check]
  simp only [comparison_not_constant, BinOp.isArith, Bool.and_false,
    Bool.false_eq_true, if_false, pure_bind]
  rw [checkVia, comparison_synth_complete]
  cases comparison_value C Γ a b <;> rfl

/-- The comparison lift retains complete elaboration state on success and exact errors. -/
private theorem comparison_lift_complete (C : Contract) [FreshNames]
    (Γ : NCtx) (a b : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    checkIn (C := C) Γ .bool (.binop .lt a b) sc st memo =
      (comparison_value C Γ a b).map (fun v => ((v, st), memo)) := by
  rw [checkIn, comparison_value_complete]
  cases comparison_value C Γ a b <;> rfl

/-- The actual comparison probe threads its returned memo through the entire continuation. -/
private theorem comparison_probe_then_complete (C : Contract) [FreshNames] {α : Type}
    (hoist : RawExpr → ElabM (SProg C × RawExpr))
    (Γ : NCtx) (a b : RawExpr) (next : Val C Γ.ctx .bool → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (loopExprWith C hoist Γ .bool (.binop .lt a b) "condition" >>= next) sc st memo =
      match hoist (.binop .lt a b) sc st memo with
      | .error err => .error err
      | .ok (((P, _), _), afterMemo) =>
        if P.isEmpty then
          match comparison_value C Γ a b with
          | .error err => .error err
          | .ok value => next value sc st afterMemo
        else
          .error s!"{(RawExpr.binop .lt a b).toStr}: a loop's {"condition"} needs a statement before it (an effect, a call, \
            a cast, a narrow operation or a constructor), and is evaluated again each iteration" := by
  dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind]
  rw [loop_probe_complete_run, comparison_value_complete]
  cases h : hoist (.binop .lt a b) sc st memo with
  | error err => rfl
  | ok output =>
    rcases output with ⟨⟨⟨P, rewritten⟩, after⟩, afterMemo⟩
    cases empty : P.isEmpty <;> simp only [empty, Bool.false_eq_true, if_false, if_true]
    cases comparison_value C Γ a b <;> rfl

/-- Source primitive composition for `(maxInt256 + 1) < 0`, retaining checked panic data. -/
private def source_signed_boundary (D : Source.Layout) (checked : Bool) : Source.R Bool := do
  let t : Source.IntTy := ⟨true, 256, by decide⟩
  let sum ← Source.intBin (D := D) t checked .add (2^255 - 1) 1
  Source.cmpVal .lt sum (.int 0 (by decide +kernel))

/-- The signed boundary wraps in Source and target; checked Source retains its arithmetic
panic payload while ordinary intrinsic addition has an empty revert. No entry receipt follows. -/
private theorem source_target_signed_boundary (D : Source.Layout)
    {C : Contract} {Γ : Ctx} (σ : State C Γ) :
    source_signed_boundary D false = .ok true ∧
    source_signed_boundary D true = .error (.revert (Source.panicData .arithmetic)) ∧
    (signed_loop_boundary true).evalT σ = .ok true ∧
    (signed_loop_boundary false).evalT σ = .error .revert := by
  have overflow : ¬ ((Source.IntTy.lo ⟨true, 256, by decide⟩ ≤ (2^255 - 1 : Int) + 1) ∧
      (2^255 - 1 : Int) + 1 ≤ Source.IntTy.hi ⟨true, 256, by decide⟩) := by decide +kernel
  refine ⟨?_, ?_, signed_loop_boundary_run σ⟩
  · simp only [source_signed_boundary, Source.intBin, Source.intRes, overflow, dif_neg,
      Bool.false_eq_true, if_false]
    change (Except.ok (decide (Source.IntTy.wrap ⟨true, 256, by decide⟩
      ((2^255 - 1 : Int) + 1) < 0)) : Source.R Bool) = .ok true
    apply congrArg Except.ok
    decide +kernel
  · simp only [source_signed_boundary, Source.intBin, Source.intRes, overflow, dif_neg,
      if_true]
    rfl

/-- Empty Solidity contract used by the original signed-condition probe. -/
private def probeContract : Contract := { vars := [] }

/-- The existing finite structural hoister leaves this call-free signed condition intact. -/
private theorem structural_condition_hoist [FreshNames]
    (record : (RawExpr → ElabM (SProg probeContract × RawExpr)) → ElabRec probeContract)
    (stmts : List RawStmt → ElabM (SProg probeContract))
    (fb : RawExpr → ElabM (SProg probeContract × RawExpr))
    (counter : Nat) (memo : CallMemo) :
    ElabHoist.hoistFuel probeContract record stmts fb 5
      (.binop .lt (.binop .add (.name "a") (.name "b")) (.num 0))
      { funs := [], unchecked := true }
      ([("a", .val .int), ("b", .val .int)], counter) memo =
      .ok ((([], .binop .lt (.binop .add (.name "a") (.name "b")) (.num 0)),
        ([("a", .val .int), ("b", .val .int)], counter)), memo) := by
  have leaf (rc : ElabRec probeContract) :
      hoistWith probeContract rc (.num 0) = pure ([], .num 0) := by
    have fold : (RawExpr.num 0).foldConst = .ok (.num 0) := by
      simp [RawExpr.foldConst, RawExpr.constRat?, pure, Except.pure]
    unfold hoistWith
    rw [fold]
    rfl
  rw [ElabHoist.hoistFuel]
  change (do
    let (P, e) ← hoistBinopWith probeContract (ElabHoist.hoistFuel probeContract record stmts fb 4)
      .lt (.binop .add (.name "a") (.name "b")) (.num 0)
    let (Q, e) ← narrowCapture probeContract e
    pure (P ++ Q, e)) _ _ _ = _
  have hn : ElabHoist.hoistFuel probeContract record stmts fb 4 (.num 0) = pure ([], .num 0) := by
    rw [ElabHoist.hoistFuel]
    exact leaf _
  have order : probeContract.evalOrder.binaryLeftToRight = false := rfl
  simp only [hoistBinopWith, order, Bool.false_eq_true, if_false, hoistPairWith, hn,
    pure_bind]
  dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind,
    read, readThe, MonadReader.read, MonadReaderOf.read, ReaderT.read,
    ctx, get, MonadState.get, getThe, MonadStateOf.get, StateT.get,
    Pure.pure, StateT.pure, ReaderT.pure, Except.pure,
    liftM, monadLift, MonadLift.monadLift, StateT.lift]
  simp only [powerDataNeeded, Bool.not_true, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, if_false]
  simp only [captureBefore, RawExpr.hasIncDec, RawExpr.hasIdxLen, RawExpr.hasCast,
    RawExpr.any, List.any_cons, List.any_nil, Bool.or_false, Bool.false_or,
    Bind.bind, ReaderT.bind, StateT.bind, Except.bind,
    read, readThe, MonadReader.read, MonadReaderOf.read, ReaderT.read,
    ctx, get, MonadState.get, getThe, MonadStateOf.get, StateT.get,
    Pure.pure, StateT.pure, ReaderT.pure, Except.pure,
    liftM, monadLift, MonadLift.monadLift]
  simp only [Option.isSome, Bool.false_and, Bool.false_eq_true, if_false,
    ReaderT.pure]
  have nh : hasNarrow probeContract [("a", .val .int), ("b", .val .int)]
      (.binop .add (.name "a") (.name "b")) = false := by
    let Γ : ECtx := [("a", .val .int), ("b", .val .int)]
    have ta : intTyOf probeContract Γ (.name "a") = some (.int, 256) :=
      raw_name_int_type probeContract Γ "a" (by rfl)
    have tb : intTyOf probeContract Γ (.name "b") = some (.int, 256) :=
      raw_name_int_type probeContract Γ "b" (by rfl)
    have ts : intTyOf probeContract Γ (.binop .add (.name "a") (.name "b")) = some (.int, 256) := by
      change joinIT (intTyOf probeContract Γ (.name "a")) (intTyOf probeContract Γ (.name "b")) = _
      rw [ta, tb]; rfl
    have ns : checkedNarrow? probeContract Γ (.binop .add (.name "a") (.name "b")) = none := by
      simp only [checkedNarrow?, ts]; rfl
    have na : checkedNarrow? probeContract Γ (.name "a") = none := by
      simp only [checkedNarrow?]
    have nb : checkedNarrow? probeContract Γ (.name "b") = none := by
      simp only [checkedNarrow?]
    change hasNarrow probeContract Γ _ = false
    simp only [hasNarrow, RawExpr.any, ns, na, nb, Option.isSome, Bool.or_false]
  dsimp only [pure, Pure.pure, ReaderT.pure, StateT.pure, Except.pure]
  rw [nh]
  simp only [Bool.false_eq_true, if_false, ReaderT.pure]
  rfl

/-- Actual Solidity callback assembly for the original signed condition; no fallback is used. -/
private theorem original_signed_condition_hoist [FreshNames]
    (fallback : RawExpr → ElabM (SProg probeContract × RawExpr))
    (stmt : RawStmt → ElabM (SProg probeContract)) (calls : PanicProducerRec probeContract)
    (counter : Nat) (memo : CallMemo) :
    hoistWithCallbacks probeContract fallback stmt @calls.elabCallRet
      (.binop .lt (.binop .add (.name "a") (.name "b")) (.num 0))
      { funs := [], unchecked := true }
      ([("a", .val .int), ("b", .val .int)], counter) memo =
      .ok ((([], .binop .lt (.binop .add (.name "a") (.name "b")) (.num 0)),
        ([("a", .val .int), ("b", .val .int)], counter)), memo) := by
  unfold hoistWithCallbacks ElabHoist.namedStructural ElabHoist.hoistStructural
  exact structural_condition_hoist _ _ _ counter memo

/-- The original Solidity condition probe reaches checking with the identical full snapshot.
This closed-arm equation does not establish a public entry or prepared-family receipt. -/
private theorem original_signed_condition_probe [FreshNames] {α : Type}
    (fallback : RawExpr → ElabM (SProg probeContract × RawExpr))
    (stmt : RawStmt → ElabM (SProg probeContract)) (calls : PanicProducerRec probeContract)
    (Γ : NCtx) (next : Val probeContract Γ.ctx .bool → ElabM α)
    (counter : Nat) (memo : CallMemo) :
    (loopExprWith probeContract (hoistWithCallbacks probeContract fallback stmt @calls.elabCallRet)
      Γ .bool (.binop .lt (.binop .add (.name "a") (.name "b")) (.num 0)) "condition" >>= next)
      { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo =
      match comparison_value probeContract Γ (.binop .add (.name "a") (.name "b")) (.num 0) with
      | .error err => .error err
      | .ok value => next value { funs := [], unchecked := true }
          ([("a", .val .int), ("b", .val .int)], counter) memo := by
  rw [comparison_probe_then_complete, original_signed_condition_hoist]
  simp only [List.isEmpty_nil, if_true]
  cases comparison_value probeContract Γ (.binop .add (.name "a") (.name "b")) (.num 0) <;> rfl

/-- Checking succeeds in the intrinsic context computed from the fixture's raw locals. -/
private theorem original_signed_condition_checks [FreshNames] :
    ∃ value, comparison_value probeContract
      (ECtx.toNCtx [("a", .val .int), ("b", .val .int)])
      (.binop .add (.name "a") (.name "b")) (.num 0) = .ok value := by
  by_cases h : Var.ofName "a" = Var.ofName "b"
  all_goals
    simp [comparison_value, synth, check, checkVia, ECtx.toNCtx,
      List.map_cons, List.map_nil, LocalTy.toLTy, NCtx.lookupTy, NCtx.idx, NCtx.find,
      h, if_pos, if_neg, dite_true, dite_false, RawExpr.isLit, RawExpr.constRat?,
      Bool.false_eq_true, Bool.false_and, if_false, pure_bind, bind, Except.bind,
      Except.map, pure, Except.pure, TExpr.toVal?]
    all_goals
      generalize ha : Var.ofName "a" = va at *
      generalize hb : Var.ofName "b" = vb at *
      first | (cases h; exact ⟨_, rfl⟩) | exact ⟨_, rfl⟩

/-- The actual-context original probe reaches every continuation with its checked value.
This fixture supplies no prepared/public receipt or distinct-name semantic claim. -/
private theorem original_signed_condition_probe_success [FreshNames]
    (fallback : RawExpr → ElabM (SProg probeContract × RawExpr))
    (stmt : RawStmt → ElabM (SProg probeContract)) (calls : PanicProducerRec probeContract)
    (counter : Nat) (memo : CallMemo) :
    ∃ value : Val probeContract
        (ECtx.toNCtx [("a", .val .int), ("b", .val .int)]).ctx .bool,
      comparison_value probeContract (ECtx.toNCtx [("a", .val .int), ("b", .val .int)])
        (.binop .add (.name "a") (.name "b")) (.num 0) = .ok value ∧
      ∀ {α : Type} (next : Val probeContract
          (ECtx.toNCtx [("a", .val .int), ("b", .val .int)]).ctx .bool → ElabM α),
        (loopExprWith probeContract
          (hoistWithCallbacks probeContract fallback stmt @calls.elabCallRet)
          (ECtx.toNCtx [("a", .val .int), ("b", .val .int)]) .bool
          (.binop .lt (.binop .add (.name "a") (.name "b")) (.num 0)) "condition" >>= next)
          { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo =
        next value { funs := [], unchecked := true }
          ([("a", .val .int), ("b", .val .int)], counter) memo := by
  obtain ⟨value, checked⟩ := original_signed_condition_checks
  refine ⟨value, checked, ?_⟩
  intro α next
  rw [original_signed_condition_probe, checked]

/-- The prepared fixture's wrapping spelling and subsequent signed conversion syntax.
These are preprocessing equations, not a prepared entry outcome. -/
private theorem prepared_signed_condition_syntax [FreshNames] :
    UncheckedEntryV2.prepareExpr
        (.binop .lt (.binop .add (.name "a") (.name "b")) (.num 0)) =
      .binop .lt (.binop .addW (.name "a") (.name "b")) (.num 0) ∧
    narrowPure probeContract true [("a", .val .int), ("b", .val .int)]
        (.binop .lt (.binop .addW (.name "a") (.name "b")) (.num 0)) =
      .ok (.binop .lt
        (.call "int" [.binop .addW (.call "uint" [.name "a"]) (.call "uint" [.name "b"])])
        (.num 0)) := by
  constructor
  · rfl
  · let Γ : ECtx := [("a", .val .int), ("b", .val .int)]
    have ta : intTyOf probeContract Γ (.name "a") = some (.int, 256) :=
      raw_name_int_type probeContract Γ "a" (by rfl)
    have tb : intTyOf probeContract Γ (.name "b") = some (.int, 256) :=
      raw_name_int_type probeContract Γ "b" (by rfl)
    have ts : intTyOf probeContract Γ (.binop .addW (.name "a") (.name "b")) =
        some (.int, 256) := by
      change joinIT (intTyOf probeContract Γ (.name "a")) (intTyOf probeContract Γ (.name "b")) = _
      rw [ta, tb]; rfl
    have hn : narrowWrapNode probeContract true Γ (.binop .addW (.name "a") (.name "b")) =
        .ok (.call "int" [.binop .addW (.call "uint" [.name "a"]) (.call "uint" [.name "b"])]) := by
      simp only [narrowWrapNode, ts]
      rfl
    have outer (l : RawExpr) : narrowWrapNode probeContract true Γ (.binop .lt l (.num 0)) =
        .ok (.binop .lt l (.num 0)) := by
      have ty : intTyOf probeContract Γ (.binop .lt l (.num 0)) = some (.bool, 256) := by
        change (if !BinOp.lt.isArith then some (PrimTy.bool, 256) else _) = _
        rfl
      simp only [narrowWrapNode, ty]
      rfl
    change narrowPure probeContract true Γ _ = _
    simp only [narrowPure, pure_bind, hn, outer]
    rfl

/-- Entry preparation preserves this loop's specification and recursively prepares its body. -/
private theorem prepared_signed_loop_entry (annotation : RawLoopSpec) (body : List RawStmt) :
    UncheckedEntryV2.prepareEntry true
      [.loop annotation (.binop .lt (.binop .add (.name "a") (.name "b")) (.num 0)) body] =
    [.loop annotation (.binop .lt (.binop .addW (.name "a") (.name "b")) (.num 0))
      (UncheckedEntryV2.prepareList body)] := by
  simp only [UncheckedEntryV2.prepareEntry, if_true, UncheckedEntryV2.prepareList,
    UncheckedEntryV2.prepareStmt]
  rfl

/-- The generated signed conversion reaches the supplied fallback unchanged.
This equation retains its complete action; it does not assert refusal or success. -/
private theorem prepared_signed_conversion_fallback [FreshNames]
    (fallback : RawExpr → ElabM (SProg probeContract × RawExpr))
    (stmt : RawStmt → ElabM (SProg probeContract)) (calls : PanicProducerRec probeContract) :
    hoistWithCallbacks probeContract fallback stmt @calls.elabCallRet
      (.call "int" [.binop .addW (.call "uint" [.name "a"]) (.call "uint" [.name "b"])]) =
    fallback (.call "int"
      [.binop .addW (.call "uint" [.name "a"]) (.call "uint" [.name "b"])]) := by
  rfl

/-- The complete prepared local-loop prefix reaches the proved conversion syntax. -/
private theorem prepared_signed_prefix [FreshNames] :
    local_loop_prefix probeContract { funs := [], unchecked := true }
      [("a", .val .int), ("b", .val .int)] {}
      (.binop .lt (.binop .addW (.name "a") (.name "b")) (.num 0)) =
    .ok (({}, .binop .lt (.binop .addW (.name "a") (.name "b")) (.num 0)),
      ({}, .binop .lt
        (.call "int" [.binop .addW (.call "uint" [.name "a"]) (.call "uint" [.name "b"])])
        (.num 0))) := by
  let Γ : ECtx := [("a", .val .int), ("b", .val .int)]
  let c : RawExpr := .binop .lt (.binop .addW (.name "a") (.name "b")) (.num 0)
  have ho : map_loop_pair (RawExpr.orderNamed []) {} c = .ok ({}, c) := by rfl
  have hf : map_loop_pair (fnPure probeContract Γ) {} c = .ok ({}, c) := by
    simp [map_loop_pair, RawLoopSpec.mapM, c, fnPure]
    rfl
  have hb : map_loop_pair (bytesPure probeContract Γ) {} c = .ok ({}, c) := by
    simp [map_loop_pair, RawLoopSpec.mapM, c, bytesPure, bytesOf?_binop, bytesOf?_other, toBytesAt?, joinBytes]
    rfl
  have hw : local_loop_whole (m := Except String) probeContract Γ [c] = .ok () := by
    simp [local_loop_whole, c, narrowWholeUse?, narrowWhole, placeShape, widthPath?, Γ, probeContract]
    rfl
  change local_loop_prefix probeContract _ Γ {} c = _
  simp only [local_loop_prefix, ho, bind, Except.bind, hf, hb, RawLoopSpec.exprs,
    List.flatMap, List.map_nil, List.flatten, Option.toList, List.nil_append, hw]
  simp only [map_loop_pair, RawLoopSpec.mapM, List.mapM_nil, Option.mapM_none, pure_bind]
  rw [prepared_signed_condition_syntax.2]
  rfl

/-- Actual prepared local-loop preprocessing reaches its final callback in the same full snapshot.
No success, refusal, placement or public-entry result is assumed for that callback. -/
private theorem prepared_signed_loop_callback [FreshNames] (rc : ElabRec probeContract)
    (body : List RawStmt) (counter : Nat) (memo : CallMemo) :
    elabStmtPWith probeContract { rc with hoistStmt := hoistStmtWith probeContract rc }
      (.loop {} (.binop .lt (.binop .addW (.name "a") (.name "b")) (.num 0)) body)
      { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo =
    rc.elabStmt1 (.loop {} (.binop .lt
      (.call "int" [.binop .addW (.call "uint" [.name "a"]) (.call "uint" [.name "b"])])
      (.num 0)) body)
      { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo := by
  rw [local_loop_prefix_complete, prepared_signed_prefix]
  rfl

/-- The signed conversion introduced by this fixture's actual narrowing. -/
private def preparedConversion : RawExpr :=
  .call "int" [.binop .addW (.call "uint" [.name "a"]) (.call "uint" [.name "b"])]

/-- The comparison wrapper adds no capture, for every expression returned by its fallback. -/
private theorem comparison_capture_none [FreshNames] (e : RawExpr) :
    narrowCapture probeContract (.binop .lt e (.num 0)) =
      pure ([], .binop .lt e (.num 0)) := by
  have h (Γ : ECtx) : checkedNarrow? probeContract Γ (.binop .lt e (.num 0)) = none := by
    have ht : intTyOf probeContract Γ (.binop .lt e (.num 0)) = some (.bool, 256) := by
      change (if !BinOp.lt.isArith then some (PrimTy.bool, 256) else _) = _
      rfl
    simp only [checkedNarrow?, ht]
    rfl
  simp only [narrowCapture, h, pure_bind]
  rfl

/-- The whole prepared comparison preserves every effect and outcome of its conversion fallback. -/
private theorem structural_prepared_hoist [FreshNames]
    (record : (RawExpr → ElabM (SProg probeContract × RawExpr)) → ElabRec probeContract)
    (stmts : List RawStmt → ElabM (SProg probeContract))
    (fb : RawExpr → ElabM (SProg probeContract × RawExpr))
    (counter : Nat) (memo : CallMemo) :
    ElabHoist.hoistFuel probeContract record stmts fb 8
      (.binop .lt preparedConversion (.num 0))
      { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo =
    (do let (P,e) ← fb preparedConversion; pure (P, RawExpr.binop .lt e (.num 0)))
      { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo := by
  have leaf (rc : ElabRec probeContract) :
      hoistWith probeContract rc (.num 0) = pure ([], .num 0) := by
    have fold : (RawExpr.num 0).foldConst = .ok (.num 0) := by
      simp [RawExpr.foldConst, RawExpr.constRat?, pure, Except.pure]
    unfold hoistWith
    rw [fold]
    rfl
  rw [ElabHoist.hoistFuel]
  change (do
    let (P,e) ← hoistBinopWith probeContract (ElabHoist.hoistFuel probeContract record stmts fb 7)
      .lt preparedConversion (.num 0)
    let (Q,e) ← narrowCapture probeContract e
    pure (P ++ Q,e)) _ _ _ = _
  have hn : ElabHoist.hoistFuel probeContract record stmts fb 7 (.num 0) = pure ([], .num 0) := by
    rw [ElabHoist.hoistFuel]
    exact leaf _
  have hc : ElabHoist.hoistFuel probeContract record stmts fb 7 preparedConversion =
      fb preparedConversion := by rfl
  have order : probeContract.evalOrder.binaryLeftToRight = false := rfl
  simp only [hoistBinopWith, order, Bool.false_eq_true, if_false, hoistPairWith, hn, pure_bind]
  dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind,
    read, readThe, MonadReader.read, MonadReaderOf.read, ReaderT.read,
    ctx, get, MonadState.get, getThe, MonadStateOf.get, StateT.get,
    Pure.pure, StateT.pure, ReaderT.pure, Except.pure,
    liftM, monadLift, MonadLift.monadLift, StateT.lift]
  simp only [powerDataNeeded, Bool.not_true, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, if_false]
  have ci : castTy? "int" = some (.int, 256) := by
    unfold castTy? narrowTy?
    rw [Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk "int".data "uint".data]
    simp only [show decide ("int".data.take "uint".data.length = "uint".data) = false from rfl,
      ↓reduceIte]
    rw [Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk "int".data "int".data]
    simp only [show decide ("int".data.take "int".data.length = "int".data) = true from rfl,
      ↓reduceIte]
    rw [Correctness.Lowering.Total.FunctionTypeParserLaws.Str.drop_mk "int".data 3]
    rfl
  have cu : castTy? "uint" = some (.uint, 256) := by
    unfold castTy? narrowTy?
    rw [Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk "uint".data "uint".data]
    simp only [show decide ("uint".data.take "uint".data.length = "uint".data) = true from rfl,
      ↓reduceIte]
    rw [Correctness.Lowering.Total.FunctionTypeParserLaws.Str.drop_mk "uint".data 4]
    rfl
  have noInc : preparedConversion.hasIncDec = false := by
    simp [preparedConversion, RawExpr.hasIncDec, RawExpr.any, ci, cu]
  have noIdx : preparedConversion.hasIdxLen = false := by
    simp [preparedConversion, RawExpr.hasIdxLen, RawExpr.any]
  have cast : preparedConversion.hasCast = true := by
    simp [preparedConversion, RawExpr.hasCast, RawExpr.any, ci, cu]
  simp only [captureBefore, noInc, noIdx, cast,
    List.any_cons, List.any_nil, Bool.or_false, Bool.false_or,
    Bind.bind, ReaderT.bind, StateT.bind, Except.bind,
    read, readThe, MonadReader.read, MonadReaderOf.read, ReaderT.read,
    ctx, get, MonadState.get, getThe, MonadStateOf.get, StateT.get,
    Pure.pure, StateT.pure, ReaderT.pure, Except.pure,
    liftM, monadLift, MonadLift.monadLift]
  simp only [Option.isSome, Bool.false_and, Bool.false_eq_true, if_false,
    Bool.true_or, if_true, ReaderT.pure]
  simp only [hc]
  dsimp only [Bind.bind, pure, Pure.pure, StateT.pure, ReaderT.pure, Except.pure,
    ReaderT.bind, StateT.bind, Except.bind]
  cases h : fb preparedConversion { funs := [], unchecked := true }
      ([("a", .val .int), ("b", .val .int)], counter) memo with
  | error err => rfl
  | ok output =>
    rcases output with ⟨⟨⟨P,e⟩,st⟩,m⟩
    simp only [comparison_capture_none, pure, Pure.pure, ReaderT.pure, StateT.pure,
      Except.pure, List.nil_append, List.append_nil]

/-- Actual callback assembly for the prepared comparison, preserving fallback state and memo. -/
private theorem prepared_condition_hoist [FreshNames]
    (fallback : RawExpr → ElabM (SProg probeContract × RawExpr))
    (stmt : RawStmt → ElabM (SProg probeContract)) (calls : PanicProducerRec probeContract)
    (counter : Nat) (memo : CallMemo) :
    hoistWithCallbacks probeContract fallback stmt @calls.elabCallRet
      (.binop .lt preparedConversion (.num 0))
      { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo =
    (do let (P,e) ← fallback preparedConversion; pure (P, RawExpr.binop .lt e (.num 0)))
      { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo := by
  unfold hoistWithCallbacks ElabHoist.namedStructural ElabHoist.hoistStructural
  exact structural_prepared_hoist _ _ _ counter memo

/-- The actual prepared probe preserves fallback errors, exact prefix refusal and post-fallback memo.
An empty prefix checks the original converted condition after restoring locals/counter. -/
private theorem prepared_condition_probe [FreshNames] {α : Type}
    (fallback : RawExpr → ElabM (SProg probeContract × RawExpr))
    (stmt : RawStmt → ElabM (SProg probeContract)) (calls : PanicProducerRec probeContract)
    (Γ : NCtx) (next : Val probeContract Γ.ctx .bool → ElabM α)
    (counter : Nat) (memo : CallMemo) :
    (loopExprWith probeContract (hoistWithCallbacks probeContract fallback stmt @calls.elabCallRet)
      Γ .bool (.binop .lt preparedConversion (.num 0)) "condition" >>= next)
      { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo =
    match fallback preparedConversion { funs := [], unchecked := true }
        ([("a", .val .int), ("b", .val .int)], counter) memo with
    | .error err => .error err
    | .ok (((P,_),_),afterMemo) =>
      if P.isEmpty then
        match comparison_value probeContract Γ preparedConversion (.num 0) with
        | .error err => .error err
        | .ok value => next value { funs := [], unchecked := true }
            ([("a", .val .int), ("b", .val .int)], counter) afterMemo
      else
        .error s!"{(RawExpr.binop .lt preparedConversion (.num 0)).toStr}: a loop's {"condition"} needs a statement before it (an effect, a call, \
          a cast, a narrow operation or a constructor), and is evaluated again each iteration" := by
  rw [comparison_probe_then_complete, prepared_condition_hoist]
  dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind,
    Pure.pure, ReaderT.pure, StateT.pure, Except.pure]
  cases fallback preparedConversion { funs := [], unchecked := true }
      ([("a", .val .int), ("b", .val .int)], counter) memo with
  | error err => rfl
  | ok output =>
    rcases output with ⟨⟨⟨P,e⟩,st⟩,m⟩
    rcases st with ⟨l,n⟩
    simp only
    cases empty : P.isEmpty <;> simp only [empty, Bool.false_eq_true, if_false, if_true]
    cases comparison_value probeContract Γ preparedConversion (.num 0) <;> rfl

/-- The generated Solidity signed conversion selects the primitive cast arm in this fixture. -/
private theorem prepared_conversion_select :
    ElabAgree.Conversion.select probeContract { funs := [], unchecked := true } "int"
      [.binop .addW (.call "uint" [.name "a"]) (.call "uint" [.name "b"])] =
        some .cast := by
  have ci : castTy? "int" = some (.int, 256) := by
    unfold castTy? narrowTy?
    rw [Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk "int".data "uint".data]
    simp only [show decide ("int".data.take "uint".data.length = "uint".data) = false from rfl,
      ↓reduceIte]
    rw [Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk "int".data "int".data]
    simp only [show decide ("int".data.take "int".data.length = "int".data) = true from rfl,
      ↓reduceIte]
    rw [Correctness.Lowering.Total.FunctionTypeParserLaws.Str.drop_mk "int".data 3]
    rfl
  have hp : "int".startsWith "#bytesPrefix" = false := by
    rw [Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk "int".data "#bytesPrefix".data]
    rfl
  simp [ElabAgree.Conversion.select, ElabAgree.Conversion.dedicated,
    ElabAgree.Conversion.earlierBuiltin, probeContract, RawExpr.bytesLit?, hp, ci,
    isHashName, abiDecodeName, Semantics.lookupBy]
  rfl


/-- The actual outer Solidity cast preserves the child hoist and subsequent capture outcomes. -/
private theorem prepared_conversion_arm [FreshNames] (rc : ElabRec probeContract)
    (st : ECtx × Nat) (memo : CallMemo) :
    hoistWith probeContract rc preparedConversion { funs := [], unchecked := true } st memo =
      (do
        let (P, e) ← rc.hoist (.binop .addW (.call "uint" [.name "a"]) (.call "uint" [.name "b"]))
        let (Q, result) ← castCapture probeContract "int" e
        pure (P ++ Q, result)) { funs := [], unchecked := true } st memo := by
  exact ElabAgree.Conversion.hoistWith_conversion_single probeContract rc _ st memo
    "int" _ .cast prepared_conversion_select

/-- A successful Solidity numeric cast emits exactly one declaration, without assuming success. -/
private theorem cast_capture_singleton (C : Contract) [FreshNames] (f : String) (e : RawExpr) :
    ElabControlProof.Obs (castCapture C f e) (fun out => out.1.length = 1) := by
  unfold castCapture
  repeat' first
    | (with_reducible apply ElabControlProof.obs_pure; simp only [List.length_cons, List.length_nil])
    | (with_reducible exact ElabControlProof.obs_throw)
    | (with_reducible apply ElabControlProof.obs_any; intro value)
    | split

/-- The selected Solidity conversion arm cannot return an empty prefix on success. -/
private theorem prepared_conversion_nonempty [FreshNames] (rc : ElabRec probeContract)
    (st after : ECtx × Nat) (memo afterMemo : CallMemo) (P : SProg probeContract) (e : RawExpr)
    (h : hoistWith probeContract rc preparedConversion { funs := [], unchecked := true } st memo =
      .ok (((P,e),after),afterMemo)) : P ≠ [] := by
  rw [prepared_conversion_arm] at h
  have observed : ElabControlProof.Obs (do
      let (P,e) ← rc.hoist (.binop .addW (.call "uint" [.name "a"]) (.call "uint" [.name "b"]))
      let (Q,result) ← castCapture probeContract "int" e
      pure (P ++ Q,result)) (fun out => out.1 ≠ []) := by
    with_reducible apply ElabControlProof.obs_any
    rintro ⟨prior, value⟩
    with_reducible apply ElabControlProof.obs_bind (cast_capture_singleton probeContract "int" value)
    rintro ⟨suffix, result⟩ singleton
    with_reducible apply ElabControlProof.obs_pure
    change prior ++ suffix ≠ []
    intro empty
    have length := congrArg List.length empty
    simp only [List.length_append, List.length_nil, singleton] at length
    omega
  exact observed _ st memo (P,e) after afterMemo h

/-- A Solidity loop probe through this actual cast arm preserves conversion errors, else refuses.
No claim identifies the public partial fallback with this supplied arm. -/
private theorem prepared_arm_probe [FreshNames] {α : Type}
    (rc : ElabRec probeContract) (stmt : RawStmt → ElabM (SProg probeContract))
    (calls : PanicProducerRec probeContract) (Γ : NCtx)
    (next : Val probeContract Γ.ctx .bool → ElabM α) (counter : Nat) (memo : CallMemo) :
    (loopExprWith probeContract
      (hoistWithCallbacks probeContract (hoistWith probeContract rc) stmt @calls.elabCallRet)
      Γ .bool (.binop .lt preparedConversion (.num 0)) "condition" >>= next)
      { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo =
    match hoistWith probeContract rc preparedConversion { funs := [], unchecked := true }
        ([("a", .val .int), ("b", .val .int)], counter) memo with
    | .error err => .error err
    | .ok _ => .error s!"{(RawExpr.binop .lt preparedConversion (.num 0)).toStr}: a loop's {"condition"} needs a statement before it (an effect, a call, \
          a cast, a narrow operation or a constructor), and is evaluated again each iteration" := by
  rw [prepared_condition_probe]
  cases h : hoistWith probeContract rc preparedConversion { funs := [], unchecked := true }
      ([("a", .val .int), ("b", .val .int)], counter) memo with
  | error err => rfl
  | ok output =>
    rcases output with ⟨⟨⟨P,e⟩,after⟩,afterMemo⟩
    have nonempty := prepared_conversion_nonempty rc _ after memo afterMemo P e h
    have empty : P.isEmpty = false := by cases P <;> simp_all
    simp only [empty, Bool.false_eq_true, if_false]

/-- Every successor-depth Solidity candidate probe preserves conversion errors, else refuses.
Depth-zero fallback independence and public entry linkage are not asserted. -/
private theorem prepared_depth_probe [FreshNames] {α : Type}
    (stmt : RawStmt → ElabM (SProg probeContract)) (n : Nat) (Γ : NCtx)
    (next : Val probeContract Γ.ctx .bool → ElabM α) (counter : Nat) (memo : CallMemo) :
    (loopExprWith probeContract (UncheckedQuotRemProducerV2.hoistDepth probeContract stmt (n + 1))
      Γ .bool (.binop .lt preparedConversion (.num 0)) "condition" >>= next)
      { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo =
    match UncheckedQuotRemProducerV2.hoistDepth probeContract stmt (n + 1) preparedConversion
        { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo with
    | .error err => .error err
    | .ok _ => .error s!"{(RawExpr.binop .lt preparedConversion (.num 0)).toStr}: a loop's {"condition"} needs a statement before it (an effect, a call, \
          a cast, a narrow operation or a constructor), and is evaluated again each iteration" := by
  have call := UncheckedQuotRemProducerV2.hoistDepth_succ_call probeContract stmt n "int"
    [.binop .addW (.call "uint" [.name "a"]) (.call "uint" [.name "b"])]
  change UncheckedQuotRemProducerV2.hoistDepth probeContract stmt (n + 1) preparedConversion =
    hoistWith probeContract (UncheckedQuotRemProducerV2.callbackRecord probeContract
      (UncheckedQuotRemProducerV2.hoistDepth probeContract stmt n) stmt) preparedConversion at call
  rw [call, UncheckedQuotRemProducerV2.hoistDepth_succ]
  exact prepared_arm_probe _ stmt
    (panicProducerWithCallbacks probeContract stmt (@Solidity.elabCallRet probeContract _))
    Γ next counter memo

/-- The actual closed Solidity callback for an unannotated loop reads context, then its condition. -/
private theorem callback_empty_loop (C : Contract) [FreshNames]
    (hoist : RawExpr → ElabM (SProg C × RawExpr)) (stmt : RawStmt → ElabM (SProg C))
    (condition : RawExpr) (body : List RawStmt) :
    (UncheckedQuotRemProducerV2.callbackRecord C hoist stmt).elabStmt1 (.loop {} condition body) = (do
      let Γ ← nctx
      let c ← loopExprWith C hoist Γ .bool condition "condition"
      pure [.of Γ (.loop .auto c
        (← elabScopeWith C (elabBranchWith C stmt) Γ body).2)]) := by
  rfl

/-- The actual successor-depth closed loop callback preserves conversion errors, else refuses.
The loop-body continuation is not reached; this is not yet a public prepared-entry equation. -/
private theorem prepared_depth_loop_callback [FreshNames]
    (stmt : RawStmt → ElabM (SProg probeContract)) (n : Nat) (body : List RawStmt)
    (counter : Nat) (memo : CallMemo) :
    (UncheckedQuotRemProducerV2.callbackRecord probeContract
      (UncheckedQuotRemProducerV2.hoistDepth probeContract stmt (n + 1)) stmt).elabStmt1
      (.loop {} (.binop .lt preparedConversion (.num 0)) body)
      { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo =
    match UncheckedQuotRemProducerV2.hoistDepth probeContract stmt (n + 1) preparedConversion
        { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo with
    | .error err => .error err
    | .ok _ => .error s!"{(RawExpr.binop .lt preparedConversion (.num 0)).toStr}: a loop's {"condition"} needs a statement before it (an effect, a call, \
          a cast, a narrow operation or a constructor), and is evaluated again each iteration" := by
  rw [callback_empty_loop]
  let Γ := ECtx.toNCtx [("a", LocalTy.val .int), ("b", LocalTy.val .int)]
  exact prepared_depth_probe (α := SProg probeContract) stmt n Γ (fun c => do
    pure [.of Γ (.loop .auto c
      (← elabScopeWith probeContract (elabBranchWith probeContract stmt) Γ body).2)]) counter memo

/-- The actual Solidity callback assembly preserves every field read by its captured statement hoister. -/
private theorem callback_statement_hoister (C : Contract) [FreshNames]
    (hoist : RawExpr → ElabM (SProg C × RawExpr)) (stmt : RawStmt → ElabM (SProg C)) :
    (UncheckedQuotRemProducerV2.callbackRecord C hoist stmt).hoistStmt =
      hoistStmtWith C (UncheckedQuotRemProducerV2.callbackRecord C hoist stmt) := by
  rfl

/-- Actual local-loop preprocessing and closed callbacks preserve conversion errors, else refuse.
The input is the prepared condition; source-entry preparation and public linkage remain separate. -/
private theorem prepared_depth_preprocessing [FreshNames]
    (stmt : RawStmt → ElabM (SProg probeContract)) (n : Nat) (body : List RawStmt)
    (counter : Nat) (memo : CallMemo) :
    elabStmtPWith probeContract (UncheckedQuotRemProducerV2.callbackRecord probeContract
      (UncheckedQuotRemProducerV2.hoistDepth probeContract stmt (n + 1)) stmt)
      (.loop {} (.binop .lt (.binop .addW (.name "a") (.name "b")) (.num 0)) body)
      { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo =
    match UncheckedQuotRemProducerV2.hoistDepth probeContract stmt (n + 1) preparedConversion
        { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo with
    | .error err => .error err
    | .ok _ => .error s!"{(RawExpr.binop .lt preparedConversion (.num 0)).toStr}: a loop's {"condition"} needs a statement before it (an effect, a call, \
          a cast, a narrow operation or a constructor), and is evaluated again each iteration" := by
  let rc := UncheckedQuotRemProducerV2.callbackRecord probeContract
    (UncheckedQuotRemProducerV2.hoistDepth probeContract stmt (n + 1)) stmt
  have assembled : rc.hoistStmt = hoistStmtWith probeContract rc :=
    callback_statement_hoister _ _ _
  have updated : { rc with hoistStmt := hoistStmtWith probeContract rc } = rc := by
    rw [← assembled]
  have preprocessing := prepared_signed_loop_callback rc body counter memo
  rw [updated] at preprocessing
  rw [preprocessing]
  exact prepared_depth_loop_callback stmt n body counter memo

/-- Actual candidate dispatch of a prepared Solidity loop retains the public hoister.
The final callback outcome is not identified with the successor-depth refusal. -/
private theorem prepared_actual_step [FreshNames]
    (stmt : RawStmt → ElabM (SProg probeContract)) (body : List RawStmt)
    (counter : Nat) (memo : CallMemo) :
    UncheckedQuotRemProducerV2.step probeContract stmt
      (.loop {} (.binop .lt (.binop .addW (.name "a") (.name "b")) (.num 0)) body)
      { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo =
    (UncheckedQuotRemProducerV2.callbackRecord probeContract (Solidity.hoist probeContract) stmt).elabStmt1
      (.loop {} (.binop .lt preparedConversion (.num 0)) body)
      { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo := by
  rw [UncheckedQuotRemProducerV2.step_run]
  simp only [UncheckedQuotRemProducerV2.selected, Bool.false_eq_true, if_false]
  unfold elabStmtPClosedWith
  let rc := UncheckedQuotRemProducerV2.callbackRecord probeContract (Solidity.hoist probeContract) stmt
  let closed := { rc with elabStmtP := elabStmtPWith probeContract rc }
  have assembled : closed.hoistStmt = hoistStmtWith probeContract closed := by rfl
  have updated : { closed with hoistStmt := hoistStmtWith probeContract closed } = closed := by
    rw [← assembled]
  have preprocessing := prepared_signed_loop_callback closed body counter memo
  rw [updated] at preprocessing
  exact preprocessing

/-- Actual prepared Solidity loop dispatch exposes public hoisting, checking and body outcomes.
Empty hoist prefixes restore locals/counter but retain the complete returned memo. -/
private theorem prepared_actual_step_outcome [FreshNames]
    (stmt : RawStmt → ElabM (SProg probeContract)) (body : List RawStmt)
    (counter : Nat) (memo : CallMemo) :
    let Γ := ECtx.toNCtx [("a", LocalTy.val .int), ("b", LocalTy.val .int)]
    let sc : ElabScope := { funs := [], unchecked := true }
    let st : ECtx × Nat := ([("a", .val .int), ("b", .val .int)], counter)
    let finish : Val probeContract Γ.ctx .bool → ElabM (SProg probeContract) := fun c => do
      pure [.of Γ (.loop .auto c
        (← elabScopeWith probeContract (elabBranchWith probeContract stmt) Γ body).2)]
    UncheckedQuotRemProducerV2.step probeContract stmt
      (.loop {} (.binop .lt (.binop .addW (.name "a") (.name "b")) (.num 0)) body) sc st memo =
      match Solidity.hoist probeContract (.binop .lt preparedConversion (.num 0)) sc st memo with
      | .error err => .error err
      | .ok (((P, _), _), afterMemo) =>
        if P.isEmpty then
          match comparison_value probeContract Γ preparedConversion (.num 0) with
          | .error err => .error err
          | .ok value => finish value sc st afterMemo
        else
          .error s!"{(RawExpr.binop .lt preparedConversion (.num 0)).toStr}: a loop's {"condition"} needs a statement before it (an effect, a call, \
            a cast, a narrow operation or a constructor), and is evaluated again each iteration" := by
  dsimp only
  rw [prepared_actual_step, callback_empty_loop]
  let Γ := ECtx.toNCtx [("a", LocalTy.val .int), ("b", LocalTy.val .int)]
  have h := comparison_probe_then_complete probeContract (α := SProg probeContract)
    (Solidity.hoist probeContract) Γ preparedConversion (.num 0) (fun c => do
      pure [.of Γ (.loop .auto c
        (← elabScopeWith probeContract (elabBranchWith probeContract stmt) Γ body).2)])
    { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo
  simp only [Γ, nctx, Bind.bind, ReaderT.bind, StateT.bind, Except.bind,
    get, MonadState.get, getThe, MonadStateOf.get, StateT.get,
    pure, Pure.pure, StateT.pure, Except.pure, ReaderT.pure,
    liftM, monadLift, MonadLift.monadLift, StateT.lift] at h ⊢
  rw [h]
  cases Solidity.hoist probeContract (.binop .lt preparedConversion (.num 0))
    { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo with
  | error err => rfl
  | ok output =>
    rcases output with ⟨⟨⟨P, e⟩, after⟩, afterMemo⟩
    cases empty : P.isEmpty <;> simp only [empty, Bool.false_eq_true, if_false, if_true]
    cases comparison_value probeContract Γ preparedConversion (.num 0) <;> rfl

/-- Actual candidate list entry prepares the Solidity loop body and reaches its public-hoister callback.
The recursive callback is selected for the prepared statement, not the original syntax. -/
private theorem prepared_actual_entry [FreshNames] (body : List RawStmt)
    (counter : Nat) (memo : CallMemo) :
    let prepared : RawStmt := .loop {}
      (.binop .lt (.binop .addW (.name "a") (.name "b")) (.num 0))
      (UncheckedEntryV2.prepareList body)
    UncheckedQuotRemProducerV2.elabStmtsP probeContract
      [.loop {} (.binop .lt (.binop .add (.name "a") (.name "b")) (.num 0)) body]
      { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo =
    (UncheckedQuotRemProducerV2.callbackRecord probeContract (Solidity.hoist probeContract)
      (UncheckedQuotRemProducerV2.next probeContract prepared)).elabStmt1
      (.loop {} (.binop .lt preparedConversion (.num 0)) (UncheckedEntryV2.prepareList body))
      { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo := by
  dsimp only
  change elabStmtsPWith probeContract (UncheckedQuotRemProducerV2.elabStmtP probeContract)
    (UncheckedEntryV2.prepareEntry true
      [.loop {} (.binop .lt (.binop .add (.name "a") (.name "b")) (.num 0)) body])
    { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo = _
  rw [prepared_signed_loop_entry]
  simp only [elabStmtsPWith, pure_bind, List.append_nil, bind_pure]
  rw [UncheckedQuotRemProducerV2.elabStmtP_eq]
  exact prepared_actual_step _ _ counter memo

/-- Actual public Solidity comparison hoisting retains the complete public conversion action.
This does not unfold the private partial call core or determine its outcome. -/
private theorem prepared_public_hoist [FreshNames] (counter : Nat) (memo : CallMemo) :
    Solidity.hoist probeContract (.binop .lt preparedConversion (.num 0))
      { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo =
    (do let (P, e) ← Solidity.hoist probeContract preparedConversion
        pure (P, RawExpr.binop .lt e (.num 0)))
      { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo := by
  unfold Solidity.hoist
  exact prepared_condition_hoist _ _
    (panicProducerWithCallbacks probeContract (Solidity.elabStmtP probeContract)
      (@Solidity.elabCallRet probeContract _)) counter memo

/-- A private elaboration control retries the original action from the identical input snapshot. -/
private def prepared_first {α : Type} (original prepared : ElabM α) : ElabM α :=
  fun sc st memo => match prepared sc st memo with
    | .ok out => .ok out
    | .error ep => match original sc st memo with
      | .ok out => .ok out
      | .error _ => .error ep

/-- The control has exact success union over full output tuples and prepared-error priority. -/
private theorem prepared_first_policy {α : Type} (original prepared : ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ((∃ out, prepared_first original prepared sc st memo = .ok out) ↔
      (∃ out, original sc st memo = .ok out) ∨ (∃ out, prepared sc st memo = .ok out)) ∧
    (∀ eo ep, original sc st memo = .error eo → prepared sc st memo = .error ep →
      prepared_first original prepared sc st memo = .error ep) := by
  unfold prepared_first
  cases original sc st memo <;> cases prepared sc st memo <;> simp_all

/-- A selected action's complete output feeds the continuation; continuation failure does not retry. -/
private theorem prepared_first_then {α β : Type} (original prepared : ElabM α)
    (next : α → ElabM β) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (prepared_first original prepared >>= next) sc st memo =
      match prepared sc st memo with
      | .ok ((value, after), afterMemo) => next value sc after afterMemo
      | .error ep => match original sc st memo with
        | .ok ((value, after), afterMemo) => next value sc after afterMemo
        | .error _ => .error ep := by
  cases hp : prepared sc st memo with
  | error ep =>
    cases ho : original sc st memo with
    | error eo => simp [prepared_first, hp, ho, Bind.bind, ReaderT.bind, StateT.bind, Except.bind]
    | ok out =>
      rcases out with ⟨⟨value, after⟩, afterMemo⟩
      simp [prepared_first, hp, ho, Bind.bind, ReaderT.bind, StateT.bind, Except.bind]
  | ok out =>
    rcases out with ⟨⟨value, after⟩, afterMemo⟩
    simp [prepared_first, hp, Bind.bind, ReaderT.bind, StateT.bind, Except.bind]

/-- A selected complete success comes from prepared, or from original after prepared failed. -/
private theorem prepared_first_success_iff {α : Type} (original prepared : ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (out : (α × (ECtx × Nat)) × CallMemo) :
    prepared_first original prepared sc st memo = .ok out ↔
      prepared sc st memo = .ok out ∨
        ((∃ ep, prepared sc st memo = .error ep) ∧ original sc st memo = .ok out) := by
  unfold prepared_first
  cases original sc st memo <;> cases prepared sc st memo <;> simp_all

/-- An exact selected error requires joint failure and equals the prepared error. -/
private theorem prepared_first_error_iff {α : Type} (original prepared : ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (err : String) :
    prepared_first original prepared sc st memo = .error err ↔
      prepared sc st memo = .error err ∧ ∃ eo, original sc st memo = .error eo := by
  unfold prepared_first
  cases original sc st memo <;> cases prepared sc st memo <;> simp_all

/-- Private selection between `Solidity.elabStmtsP` and the unapproved
`UncheckedQuotRemProducerV2.elabStmtsP` candidate, which performs its own preparation
and quotient/remainder production. The candidate is not the plain `UncheckedEntryV2.elabStmtsP`
entry. This control does not establish semantic repair or public interface adoption. -/
private def entry_choice (C : Contract) [FreshNames] (ss : List RawStmt) : ElabM (SProg C) :=
  prepared_first (Solidity.elabStmtsP C ss) (UncheckedQuotRemProducerV2.elabStmtsP C ss)

/-- Original/candidate result union and candidate-error priority, without a termination claim. -/
private theorem entry_choice_policy (C : Contract) [FreshNames] (ss : List RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ((∃ out, entry_choice C ss sc st memo = .ok out) ↔
      (∃ out, Solidity.elabStmtsP C ss sc st memo = .ok out) ∨
        (∃ out, UncheckedQuotRemProducerV2.elabStmtsP C ss sc st memo = .ok out)) ∧
    (∀ eo ep, Solidity.elabStmtsP C ss sc st memo = .error eo →
      UncheckedQuotRemProducerV2.elabStmtsP C ss sc st memo = .error ep →
      entry_choice C ss sc st memo = .error ep) := by
  exact prepared_first_policy _ _ _ _ _

/-- The selected original or quotient/remainder candidate supplies the exact program and snapshot. -/
private theorem entry_choice_success (C : Contract) [FreshNames] (ss : List RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (out : (SProg C × (ECtx × Nat)) × CallMemo) :
    entry_choice C ss sc st memo = .ok out ↔
      UncheckedQuotRemProducerV2.elabStmtsP C ss sc st memo = .ok out ∨
        ((∃ ep, UncheckedQuotRemProducerV2.elabStmtsP C ss sc st memo = .error ep) ∧
          Solidity.elabStmtsP C ss sc st memo = .ok out) := by
  exact prepared_first_success_iff _ _ _ _ _ _

/-- Selected original/candidate output feeds the continuation; its failure never retries the other entry. -/
private theorem entry_choice_then (C : Contract) [FreshNames] (ss : List RawStmt)
    {α : Type} (next : SProg C → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (entry_choice C ss >>= next) sc st memo =
      match UncheckedQuotRemProducerV2.elabStmtsP C ss sc st memo with
      | .ok ((P, after), afterMemo) => next P sc after afterMemo
      | .error ep => match Solidity.elabStmtsP C ss sc st memo with
        | .ok ((P, after), afterMemo) => next P sc after afterMemo
        | .error _ => .error ep := by
  have h := prepared_first_then (Solidity.elabStmtsP C ss)
    (UncheckedQuotRemProducerV2.elabStmtsP C ss) next sc st memo
  cases hp : UncheckedQuotRemProducerV2.elabStmtsP C ss sc st memo <;>
    cases ho : Solidity.elabStmtsP C ss sc st memo <;>
      simpa only [entry_choice, hp, ho] using h

/-- Empty input preserves the complete snapshot for original, plain v2, candidate and private choice. -/
private theorem empty_entries_complete (C : Contract) [FreshNames]
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    Solidity.elabStmtsP C [] sc st memo = .ok (([], st), memo) ∧
    UncheckedEntryV2.elabStmtsP C [] sc st memo = .ok (([], st), memo) ∧
    UncheckedQuotRemProducerV2.elabStmtsP C [] sc st memo = .ok (([], st), memo) ∧
    entry_choice C [] sc st memo = .ok (([], st), memo) := by
  have hp : UncheckedEntryV2.prepareEntry sc.unchecked [] = [] := by
    cases sc.unchecked <;> simp [UncheckedEntryV2.prepareEntry, UncheckedEntryV2.prepareList]
  have ho : Solidity.elabStmtsP C [] sc st memo = .ok (([], st), memo) := rfl
  have hv : UncheckedEntryV2.elabStmtsP C [] sc st memo = .ok (([], st), memo) := by
    change Solidity.elabStmtsP C (UncheckedEntryV2.prepareEntry sc.unchecked []) sc st memo = _
    rw [hp]; rfl
  have hc : UncheckedQuotRemProducerV2.elabStmtsP C [] sc st memo = .ok (([], st), memo) := by
    change elabStmtsPWith C (UncheckedQuotRemProducerV2.elabStmtP C)
      (UncheckedEntryV2.prepareEntry sc.unchecked []) sc st memo = _
    rw [hp]; rfl
  refine ⟨ho, hv, hc, ?_⟩
  simp only [entry_choice, prepared_first, hc]

/-- Checking the prepared Solidity conversion retains the existing unsupported-call diagnostic. -/
private theorem prepared_comparison_refusal (C : Contract) [FreshNames] (Γ : NCtx) :
    comparison_value C Γ preparedConversion (.num 0) =
      .error "the call int(…) under a short-circuit operator or in a conditional's branch" := by
  simp [comparison_value, preparedConversion, RawExpr.isLit, synth]
  rfl

/-- The actual candidate entry for `while ((a + b) < 0)` retains each refusal branch.
The unchecked fullwidth fixture and recursively prepared body are explicit. This is a result
identity, not operational termination of public hoisting or a repaired-entry theorem. -/
private theorem prepared_entry_refusal [FreshNames] (body : List RawStmt)
    (counter : Nat) (memo : CallMemo) :
    let sc : ElabScope := { funs := [], unchecked := true }
    let st : ECtx × Nat := ([("a", .val .int), ("b", .val .int)], counter)
    UncheckedQuotRemProducerV2.elabStmtsP probeContract
      [.loop {} (.binop .lt (.binop .add (.name "a") (.name "b")) (.num 0)) body] sc st memo =
      match Solidity.hoist probeContract (.binop .lt preparedConversion (.num 0)) sc st memo with
      | .error err => .error err
      | .ok (((P, _), _), _) =>
        if P.isEmpty then
          .error "the call int(…) under a short-circuit operator or in a conditional's branch"
        else
          .error s!"{(RawExpr.binop .lt preparedConversion (.num 0)).toStr}: a loop's {"condition"} needs a statement before it (an effect, a call, \
            a cast, a narrow operation or a constructor), and is evaluated again each iteration" := by
  dsimp only
  rw [prepared_actual_entry, ← prepared_actual_step, prepared_actual_step_outcome]
  simp only [prepared_comparison_refusal]

/-- The candidate cannot return a successful tuple for this unchecked Solidity loop fixture.
This extensional result does not assert termination of its opaque public callbacks. -/
private theorem prepared_entry_no_success [FreshNames] (body : List RawStmt)
    (counter : Nat) (memo : CallMemo) :
    ∃ err, UncheckedQuotRemProducerV2.elabStmtsP probeContract
      [.loop {} (.binop .lt (.binop .add (.name "a") (.name "b")) (.num 0)) body]
      { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo =
        .error err := by
  rw [prepared_entry_refusal]
  cases Solidity.hoist probeContract (.binop .lt preparedConversion (.num 0))
    { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo with
  | error err => exact ⟨err, rfl⟩
  | ok output =>
    rcases output with ⟨⟨⟨P, e⟩, after⟩, afterMemo⟩
    cases h : P.isEmpty <;> simp only [h, Bool.false_eq_true, if_false, if_true] <;> exact ⟨_, rfl⟩

/-- For this unchecked Solidity loop, candidate refusal forces private choice to the original entry.
The original receives the initial snapshot; its success feeds the complete output to `next`,
while its failure retains the candidate error. No original success or termination is asserted. -/
private theorem signed_loop_choice_then [FreshNames] (body : List RawStmt)
    {α : Type} (next : SProg probeContract → ElabM α) (counter : Nat) (memo : CallMemo) :
    let ss : List RawStmt :=
      [.loop {} (.binop .lt (.binop .add (.name "a") (.name "b")) (.num 0)) body]
    let sc : ElabScope := { funs := [], unchecked := true }
    let st : ECtx × Nat := ([("a", .val .int), ("b", .val .int)], counter)
    ∃ err, UncheckedQuotRemProducerV2.elabStmtsP probeContract ss sc st memo = .error err ∧
      (entry_choice probeContract ss >>= next) sc st memo =
        match Solidity.elabStmtsP probeContract ss sc st memo with
        | .ok ((P, after), afterMemo) => next P sc after afterMemo
        | .error _ => .error err := by
  dsimp only
  obtain ⟨err, refused⟩ := prepared_entry_no_success body counter memo
  refine ⟨err, refused, ?_⟩
  rw [entry_choice_then, refused]
  cases Solidity.elabStmtsP probeContract
    [.loop {} (.binop .lt (.binop .add (.name "a") (.name "b")) (.num 0)) body]
    { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo <;> rfl

/-- Public hoisting of the original Solidity condition reaches the actual loop-body continuation.
The continuation's complete result is retained; this is not original public-entry admission. -/
private theorem original_public_loop_callback [FreshNames]
    (stmt : RawStmt → ElabM (SProg probeContract)) (body : List RawStmt)
    (counter : Nat) (memo : CallMemo) :
    let Γ := ECtx.toNCtx [("a", LocalTy.val .int), ("b", LocalTy.val .int)]
    ∃ value : Val probeContract Γ.ctx .bool,
      comparison_value probeContract Γ (.binop .add (.name "a") (.name "b")) (.num 0) = .ok value ∧
      (UncheckedQuotRemProducerV2.callbackRecord probeContract (Solidity.hoist probeContract) stmt).elabStmt1
        (.loop {} (.binop .lt (.binop .add (.name "a") (.name "b")) (.num 0)) body)
        { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo =
      (do pure [SStmt.of Γ (.loop .auto value
        (← elabScopeWith probeContract (elabBranchWith probeContract stmt) Γ body).2)])
        { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo := by
  dsimp only
  obtain ⟨value, checked⟩ := original_signed_condition_checks
  refine ⟨value, checked, ?_⟩
  rw [callback_empty_loop]
  let Γ := ECtx.toNCtx [("a", LocalTy.val .int), ("b", LocalTy.val .int)]
  change (loopExprWith probeContract (Solidity.hoist probeContract) Γ .bool
    (.binop .lt (.binop .add (.name "a") (.name "b")) (.num 0)) "condition" >>= fun c => do
      pure [SStmt.of Γ (.loop .auto c
        (← elabScopeWith probeContract (elabBranchWith probeContract stmt) Γ body).2)])
    { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo = _
  unfold Solidity.hoist
  erw [original_signed_condition_probe (calls := Solidity.panicProducerRec probeContract ()), checked]

/-- The actual original-condition callback for `while ((a+b)<0) {}` succeeds and places locally.
This computes the empty body and its own-context chain, not original public-entry admission. -/
private theorem original_empty_loop_callback_success [FreshNames]
    (stmt : RawStmt → ElabM (SProg probeContract)) (counter : Nat) (memo : CallMemo) :
    let Γ := ECtx.toNCtx [("a", LocalTy.val .int), ("b", LocalTy.val .int)]
    ∃ value : Val probeContract Γ.ctx .bool,
      comparison_value probeContract Γ (.binop .add (.name "a") (.name "b")) (.num 0) = .ok value ∧
      (UncheckedQuotRemProducerV2.callbackRecord probeContract (Solidity.hoist probeContract) stmt).elabStmt1
        (.loop {} (.binop .lt (.binop .add (.name "a") (.name "b")) (.num 0)) [])
        { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo =
        .ok (([SStmt.of Γ (.loop .auto value .nil)],
          ([("a", .val .int), ("b", .val .int)], counter)), memo) ∧
      SProg.chain Γ.names Γ.ctx [SStmt.of Γ (.loop .auto value .nil)] =
        .ok ⟨Γ.ctx, .cons (.loop .auto value .nil) .nil⟩ := by
  dsimp only
  obtain ⟨value, checked, callback⟩ := original_public_loop_callback stmt [] counter memo
  refine ⟨value, checked, ?_, ?_⟩
  · rw [callback]
    rfl
  · simp [SProg.chain, SStmt.place, SStmt.of]
    rfl

/-- The actual local prefix preserves the original Solidity condition `(a+b)<0` at signed256. -/
private theorem original_signed_prefix [FreshNames] :
    let c : RawExpr := .binop .lt (.binop .add (.name "a") (.name "b")) (.num 0)
    local_loop_prefix probeContract { funs := [], unchecked := true }
      [("a", .val .int), ("b", .val .int)] {} c = .ok (({}, c), ({}, c)) := by
  let Γ : ECtx := [("a", .val .int), ("b", .val .int)]
  let c : RawExpr := .binop .lt (.binop .add (.name "a") (.name "b")) (.num 0)
  have ho : map_loop_pair (RawExpr.orderNamed []) {} c = .ok ({}, c) := by rfl
  have hf : map_loop_pair (fnPure probeContract Γ) {} c = .ok ({}, c) := by
    simp [map_loop_pair, RawLoopSpec.mapM, c, fnPure]
    rfl
  have hb : map_loop_pair (bytesPure probeContract Γ) {} c = .ok ({}, c) := by
    simp [map_loop_pair, RawLoopSpec.mapM, c, bytesPure, bytesOf?_binop, bytesOf?_other, toBytesAt?, joinBytes]
    rfl
  have hw : local_loop_whole (m := Except String) probeContract Γ [c] = .ok () := by
    simp [local_loop_whole, c, narrowWholeUse?, narrowWhole, placeShape, widthPath?, Γ, probeContract]
    rfl
  have hn : narrowPure probeContract true Γ c = .ok c := by
    have ta : intTyOf probeContract Γ (.name "a") = some (.int, 256) :=
      raw_name_int_type probeContract Γ "a" (by rfl)
    have tb : intTyOf probeContract Γ (.name "b") = some (.int, 256) :=
      raw_name_int_type probeContract Γ "b" (by rfl)
    have ts : intTyOf probeContract Γ (.binop .add (.name "a") (.name "b")) =
        some (.int, 256) := by
      change joinIT (intTyOf probeContract Γ (.name "a")) (intTyOf probeContract Γ (.name "b")) = _
      rw [ta, tb]; rfl
    have node : narrowWrapNode probeContract true Γ (.binop .add (.name "a") (.name "b")) =
        .ok (.binop .add (.name "a") (.name "b")) := by
      simp only [narrowWrapNode, ts]
      rfl
    have outer (l : RawExpr) : narrowWrapNode probeContract true Γ (.binop .lt l (.num 0)) =
        .ok (.binop .lt l (.num 0)) := by
      have ty : intTyOf probeContract Γ (.binop .lt l (.num 0)) = some (.bool, 256) := by
        change (if !BinOp.lt.isArith then some (PrimTy.bool, 256) else _) = _
        rfl
      simp only [narrowWrapNode, ty]
      rfl
    simp only [c, narrowPure, pure_bind, node, outer]
    rfl
  change local_loop_prefix probeContract _ Γ {} c = _
  simp only [local_loop_prefix, ho, bind, Except.bind, hf, hb, RawLoopSpec.exprs,
    List.flatMap, List.map_nil, List.flatten, Option.toList, List.nil_append, hw]
  simp only [map_loop_pair, RawLoopSpec.mapM, List.mapM_nil, Option.mapM_none, pure_bind, hn, bind, Except.bind, pure, Except.pure]
  rfl

/-- Actual preprocessing of `while ((a+b)<0) {}` reaches a successful locally placed loop.
This uses the displayed callback assembly, not an equation for opaque original public entry. -/
private theorem original_empty_loop_preprocessing_success [FreshNames]
    (stmt : RawStmt → ElabM (SProg probeContract)) (counter : Nat) (memo : CallMemo) :
    let Γ := ECtx.toNCtx [("a", LocalTy.val .int), ("b", LocalTy.val .int)]
    ∃ value : Val probeContract Γ.ctx .bool,
      comparison_value probeContract Γ (.binop .add (.name "a") (.name "b")) (.num 0) = .ok value ∧
      elabStmtPWith probeContract
        (UncheckedQuotRemProducerV2.callbackRecord probeContract (Solidity.hoist probeContract) stmt)
        (.loop {} (.binop .lt (.binop .add (.name "a") (.name "b")) (.num 0)) [])
        { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo =
        .ok (([SStmt.of Γ (.loop .auto value .nil)],
          ([("a", .val .int), ("b", .val .int)], counter)), memo) ∧
      SProg.chain Γ.names Γ.ctx [SStmt.of Γ (.loop .auto value .nil)] =
        .ok ⟨Γ.ctx, .cons (.loop .auto value .nil) .nil⟩ := by
  dsimp only
  obtain ⟨value, checked, callback, placed⟩ := original_empty_loop_callback_success stmt counter memo
  refine ⟨value, checked, ?_, placed⟩
  let rc := UncheckedQuotRemProducerV2.callbackRecord probeContract (Solidity.hoist probeContract) stmt
  have assembled : rc.hoistStmt = hoistStmtWith probeContract rc := callback_statement_hoister _ _ _
  have updated : { rc with hoistStmt := hoistStmtWith probeContract rc } = rc := by
    rw [← assembled]
  have preprocessed := local_loop_prefix_complete probeContract rc {}
    (.binop .lt (.binop .add (.name "a") (.name "b")) (.num 0)) []
    { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo
  rw [updated, original_signed_prefix] at preprocessed
  exact preprocessed.trans callback

/-- The closed statement wrapper for `while ((a+b)<0) {body}` reaches its actual callback.
This preserves the whole callback outcome without identifying opaque original public entry. -/
private theorem original_closed_loop_callback [FreshNames]
    (stmt : RawStmt → ElabM (SProg probeContract)) (body : List RawStmt)
    (counter : Nat) (memo : CallMemo) :
    let rc := UncheckedQuotRemProducerV2.callbackRecord probeContract (Solidity.hoist probeContract) stmt
    let loop : RawStmt := .loop {} (.binop .lt (.binop .add (.name "a") (.name "b")) (.num 0)) body
    elabStmtPClosedWith probeContract rc loop
      { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo =
    rc.elabStmt1 loop
      { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo := by
  dsimp only
  unfold elabStmtPClosedWith
  let rc := UncheckedQuotRemProducerV2.callbackRecord probeContract (Solidity.hoist probeContract) stmt
  let closed := { rc with elabStmtP := elabStmtPWith probeContract rc }
  have assembled : closed.hoistStmt = hoistStmtWith probeContract closed := by rfl
  have updated : { closed with hoistStmt := hoistStmtWith probeContract closed } = closed := by
    rw [← assembled]
  have preprocessed := local_loop_prefix_complete probeContract closed {}
    (.binop .lt (.binop .add (.name "a") (.name "b")) (.num 0)) body
    { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo
  rw [updated, original_signed_prefix] at preprocessed
  exact preprocessed

/-- Closed-wrapper elaboration of `while ((a+b)<0) {}` succeeds and chains in its own context.
This is not admission at the opaque original public entry or runtime termination. -/
private theorem original_empty_closed_loop_success [FreshNames]
    (stmt : RawStmt → ElabM (SProg probeContract)) (counter : Nat) (memo : CallMemo) :
    let Γ := ECtx.toNCtx [("a", LocalTy.val .int), ("b", LocalTy.val .int)]
    ∃ P : SProg probeContract,
      elabStmtPClosedWith probeContract
        (UncheckedQuotRemProducerV2.callbackRecord probeContract (Solidity.hoist probeContract) stmt)
        (.loop {} (.binop .lt (.binop .add (.name "a") (.name "b")) (.num 0)) [])
        { funs := [], unchecked := true } ([("a", .val .int), ("b", .val .int)], counter) memo =
        .ok ((P, ([("a", .val .int), ("b", .val .int)], counter)), memo) ∧
      ∃ program : Prog probeContract Γ.ctx Γ.ctx, SProg.chain Γ.names Γ.ctx P = .ok ⟨Γ.ctx, program⟩ := by
  dsimp only
  obtain ⟨value, checked, callback, placed⟩ := original_empty_loop_callback_success stmt counter memo
  refine ⟨_, ?_, _, placed⟩
  rw [original_closed_loop_callback]
  exact callback

end Solidity.Examples.ElabTotal.UncheckedEntryAdmissionV2
