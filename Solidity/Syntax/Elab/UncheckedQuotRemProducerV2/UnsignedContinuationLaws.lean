import Solidity.Semantics.Run
import Solidity.Syntax.Elab.UncheckedQuotRemProducerV2.FullwidthCaptureLaws
import Solidity.Syntax.Elab.UncheckedQuotRemProducerV2.CaptureLaws

/-! Complete numerical execution of actual named unsigned candidate captures and
arbitrary typed continuations. Public statement/Receipt and Source linkage are separate. -/
namespace Solidity.UncheckedQuotRemProducerV2.UnsignedContinuationLaws
private theorem generated_se [FreshNames] (k : Nat) : Var.ofName (FreshNames.name "se" k) = .fresh "se" k := by
  simp only [Var.ofName, FreshNames.roundTrip "se" (by simp) k]

private theorem local_capture_run (C : Contract) (Γ : Ctx) (p : PrimTy) (name : Var)
    (i : Idx Γ (.val p)) (σ : State C Γ) :
    (Stmt.declLocal p name (some (.simple (.local i)))).runC σ =
      .ok (⟨σ.push (t := .val p) (TEnv.get i σ.env),List.prefix_refl _⟩ : Out C σ.H (.val p::Γ)) := rfl
private theorem chain_single_self (C : Contract) [FreshNames] (Γ : NCtx) (Δ : Ctx)
    (instruction : Stmt C Γ.ctx Δ) :
    SProg.chain Γ.names Γ.ctx [SStmt.of Γ instruction] =
      .ok ⟨Δ,.cons instruction .nil⟩ := by
  simp only [SProg.chain, SStmt.place, SStmt.of]
  rfl
private theorem run_single_complete (C : Contract) (Γ Δ : Ctx) (instruction : Stmt C Γ Δ)
    (σ : State C Γ) : (Prog.cons instruction .nil).runC σ = instruction.runC σ := by
  simp only [Prog.runC, TRun.seq, TRun.nil]
  cases instruction.runC σ with
  | error err => rfl
  | ok out => cases out; rfl
private theorem seq_push_complete (C : Contract) (Γ Δ : Ctx) (p : PrimTy)
    (step : TStep C Γ (.val p::Γ)) (next : TStep C (.val p::Γ) Δ)
    (σ : State C Γ) (v : p.Denote)
    (run : step σ = .ok (⟨σ.push (t := .val p) v,List.prefix_refl _⟩ : Out C σ.H (.val p::Γ))) :
    TRun.seq step next σ = next (σ.push (t := .val p) v) := by
  simp only [TRun.seq, run]
  cases next (σ.push (t := .val p) v) with
  | error err => rfl
  | ok out => cases out; rfl
private theorem chain_single_tail (C : Contract) [FreshNames] (Γ : NCtx) (Δ : Ctx)
    (instruction : Stmt C Γ.ctx Δ) (tail : SProg C) :
    SProg.chain Γ.names Γ.ctx ([SStmt.of Γ instruction] ++ tail) =
      (SProg.chain (instruction.outNames Γ.names) Δ tail).map
        (fun out => (⟨out.1,.cons instruction out.2⟩ : Blk C Γ.ctx)) := by
  simp only [List.singleton_append, SProg.chain, SStmt.place, SStmt.of]
  change (do
    let out ← SProg.chain (instruction.outNames Γ.names) Δ tail
    pure (⟨out.1,.cons instruction out.2⟩ : Blk C Γ.ctx)) = _
  cases SProg.chain (instruction.outNames Γ.names) Δ tail <;> rfl
private theorem chain_single_returned (C : Contract) [FreshNames] (Γ outCtx : NCtx) (Δ : Ctx)
    (instruction : Stmt C Γ.ctx Δ) (hc : outCtx.ctx = Δ)
    (hn : instruction.outNames Γ.names = outCtx.names) (tail : SProg C) :
    SProg.chain Γ.names Γ.ctx ([SStmt.of Γ instruction] ++ tail) =
      (SProg.chain outCtx.names outCtx.ctx tail).map
        (fun out => (⟨out.1,.cons instruction (Prog.castIn hc out.2)⟩ : Blk C Γ.ctx)) := by
  cases hc
  rw [chain_single_tail, hn]
  rfl
private theorem castCapture_uint_name (C : Contract) [FreshNames] (Γ : ECtx) (a : String) (n k : Nat)
    (rows : List (String × Nat)) (hn : n ≤ 256)
    (ha : Semantics.lookupBy a Γ = some (.val .uint n rows))
    (ia : Idx Γ.toNCtx.ctx (.val .uint))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .uint) = .ok ia)
    (sc : ElabScope) (memo : CallMemo) :
    castCapture C "uint" (.name a) sc (Γ, k) memo = (do
      checkFresh C Γ (toString (Var.fresh "se" k))
      pure ((([SStmt.of Γ.toNCtx (.declLocal .uint (.fresh "se" k)
        (some (.simple (.local ia))))], .name (toString (Var.fresh "se" k))),
        ((toString (Var.fresh "se" k), .val .uint 256) :: Γ, k + 1)), memo)) := by
  rw [castCapture_run]
  have hc : castTy? "uint" = some (.uint, 256) := by
    change castTy? ⟨['u','i','n','t']⟩ = _
    unfold castTy? narrowTy?
    simp only [Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit]
    simp only [show ("uint" : String).length = 4 from rfl]
    simp only [show ['u','i','n','t'].take 4 = "uint".data from rfl,
      decide_true, if_true, Correctness.Lowering.Total.FunctionTypeParserLaws.Str.drop_mk]
    rw [Correctness.Lowering.Total.FunctionTypeRoundTrip.toNat?_mk]
    decide +kernel
  have ht := raw_name_type C Γ a .uint n rows ha
  have hi := name_check C Γ.toNCtx a .uint ia hta hia
  simp only [hc, ht, RawExpr.litVal?, Bool.and_true, beq_self_eq_true, hn, decide_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, hi]
/-- At every positive argument depth the name is transparent; actual enum priority remains. -/
private theorem hoistDepth_uint_name (C : Contract) [FreshNames] (stmt : RawStmt → ElabM (SProg C)) (depth : Nat)
    (a : String) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hoistDepth C stmt (depth + 2) (.call "uint" [.name a]) sc st memo =
      (match Semantics.lookupBy "uint" C.enums with
      | some members => enumCapture C members.length (.name a)
      | none => castCapture C "uint" (.name a)) sc st memo := by
  have finish (act : ElabM (SProg C × RawExpr)) :
      (act >>= fun x => pure (x.1, x.2)) sc st memo = act sc st memo := by
    cases h : act sc st memo with
    | error e =>
      simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure,
        StateT.pure, Except.bind, Except.pure, h]
    | ok out =>
      rcases out with ⟨⟨⟨P, e⟩, st'⟩, m⟩
      simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure,
        StateT.pure, Except.bind, Except.pure, h]
  have leaf : hoistDepth C stmt (depth + 1) (.name a) = pure ([], .name a) := rfl
  have sel := select_uint C sc (.name a)
  cases he : Semantics.lookupBy "uint" C.enums with
  | none =>
    rw [he] at sel
    rw [hoistDepth_conversion C stmt (depth + 1) sc st memo "uint" (.name a) .cast sel]
    simp only [leaf, pure_bind, ElabAgree.Conversion.Arm.capture, he, List.nil_append]
    exact finish _
  | some members =>
    rw [he] at sel
    rw [hoistDepth_conversion C stmt (depth + 1) sc st memo "uint" (.name a)
      (.enum members.length) sel]
    simp only [leaf, pure_bind, ElabAgree.Conversion.Arm.capture, he, List.nil_append]
    exact finish _
private theorem hoist_uint_name (C : Contract) [FreshNames]
    (stmt : RawStmt → ElabM (SProg C)) (a : String)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hoist C stmt (.call "uint" [.name a]) sc st memo =
      (match Semantics.lookupBy "uint" C.enums with
      | some members => enumCapture C members.length (.name a)
      | none => castCapture C "uint" (.name a)) sc st memo := by
  simpa only [hoist, RawExpr.nodes, RawExpr.nodesList] using
    hoistDepth_uint_name C stmt 1 a sc st memo
private def uintEnumAfterCheck (C : Contract) [FreshNames] (Γ : ECtx)
    (members k : Nat) (sc : ElabScope) (memo : CallMemo)
    (v : Val C Γ.toNCtx.ctx .uint) :
    Except String (((SProg C × RawExpr) × (ECtx × Nat)) × CallMemo) := do
  let x := Var.fresh "se" k
  checkFresh C Γ (toString x)
  let after : ECtx := (toString x, LocalTy.val .uint 256)::Γ
  let c ← check C after.toNCtx .bool (.binop .lt (.name (toString x)) (.num members))
  let guard : Stmt C after.toNCtx.ctx after.toNCtx.ctx :=
    if sc.selfFrame || sc.retainFailureData then panicStmt 0x21 c else .assert c
  pure ((([SStmt.of Γ.toNCtx (.declLocal .uint x (some v)),
    SStmt.of after.toNCtx guard], .name (toString x)), (after,k+1)),memo)
private theorem enumCapture_uint_name_typed (C : Contract) [FreshNames]
    (Γ : ECtx) (a : String) (members k : Nat)
    (ia : Idx Γ.toNCtx.ctx (.val .uint))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .uint) = .ok ia)
    (sc : ElabScope) (memo : CallMemo) :
    enumCapture C members (.name a) sc (Γ,k) memo =
      uintEnumAfterCheck C Γ members k sc memo (.simple (.local ia)) := by
  have run := enumCapture_run C members (.name a) sc Γ k memo
  change enumCapture C members (.name a) sc (Γ,k) memo =
    (check C Γ.toNCtx .uint (.name a) >>= uintEnumAfterCheck C Γ members k sc memo) at run
  rw [name_check C Γ.toNCtx a .uint ia hta hia] at run
  exact run
private theorem enumCapture_uint_name_emission_run (C : Contract) [FreshNames]
    (Γ : ECtx) (a : String) (members k : Nat)
    (ia : Idx Γ.toNCtx.ctx (.val .uint))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .uint) = .ok ia)
    (sc : ElabScope) (memo : CallMemo) (P : SProg C) (e : RawExpr)
    (after : ECtx × Nat) (memoAfter : CallMemo)
    (produced : enumCapture C members (.name a) sc (Γ,k) memo = .ok (((P,e),after),memoAfter)) :
    let next : ECtx := (toString (Var.fresh "se" k),LocalTy.val .uint 256)::Γ
    ∃ c : Val C next.toNCtx.ctx .bool,
      check C next.toNCtx .bool
        (.binop .lt (.name (toString (Var.fresh "se" k))) (.num members)) = .ok c ∧
      P = [SStmt.of Γ.toNCtx (.declLocal .uint (.fresh "se" k) (some (.simple (.local ia)))),
        SStmt.of next.toNCtx (if sc.selfFrame || sc.retainFailureData then panicStmt 0x21 c else .assert c)] ∧
      e = .name (toString (Var.fresh "se" k)) ∧
      after = (next,k+1) ∧ memoAfter = memo ∧
      checkFresh C Γ (toString (Var.fresh "se" k)) = .ok () ∧
      ∀ σ : State C Γ.toNCtx.ctx,
        (Stmt.declLocal .uint (.fresh "se" k) (some (.simple (.local ia)))).runC σ =
          .ok (⟨σ.push (t := .val .uint) (TEnv.get ia σ.env),List.prefix_refl _⟩ :
            Out C σ.H (.val .uint::Γ.toNCtx.ctx)) := by
  rw [enumCapture_uint_name_typed C Γ a members k ia hta hia sc memo] at produced
  unfold uintEnumAfterCheck at produced
  dsimp only
  cases fresh : checkFresh C Γ (toString (Var.fresh "se" k)) with
  | error err =>
    simp only [fresh, bind, Except.bind] at produced
    cases produced
  | ok token =>
    cases token
    cases checked : check C (ECtx.toNCtx ((toString (Var.fresh "se" k),LocalTy.val .uint 256)::Γ))
      .bool (.binop .lt (.name (toString (Var.fresh "se" k))) (.num members)) with
    | error err =>
      simp only [fresh, checked, bind, Except.bind] at produced
      cases produced
    | ok c =>
      simp only [fresh, checked, bind, pure, Except.bind, Except.pure] at produced
      cases produced
      refine ⟨c,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
      intro σ
      exact local_capture_run C Γ.toNCtx.ctx .uint (.fresh "se" k) ia σ
private theorem chain_uint_capture_guard (C : Contract) [FreshNames] (Γ : ECtx) (k : Nat)
    (v : Val C Γ.toNCtx.ctx .uint)
    (guard : Stmt C (.val .uint::Γ.toNCtx.ctx) (.val .uint::Γ.toNCtx.ctx)) :
    let next : ECtx := (toString (Var.fresh "se" k),LocalTy.val .uint 256)::Γ
    SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx
      [SStmt.of Γ.toNCtx (.declLocal .uint (.fresh "se" k) (some v)), SStmt.of next.toNCtx guard] =
      .ok ⟨.val .uint::Γ.toNCtx.ctx,.cons (.declLocal .uint (.fresh "se" k) (some v)) (.cons guard .nil)⟩ := by
  dsimp only
  have hn : (Stmt.declLocal .uint (.fresh "se" k) (some v)).outNames Γ.toNCtx.names =
      (ECtx.toNCtx ((toString (Var.fresh "se" k),LocalTy.val .uint 256)::Γ)).names := by
    change (.fresh "se" k :: Γ.toNCtx.names) =
      Var.ofName (toString (Var.fresh "se" k)) :: Γ.toNCtx.names
    exact congrArg (fun name => name :: Γ.toNCtx.names) (generated_se k).symm
  have eqn := chain_single_returned C Γ.toNCtx
    (ECtx.toNCtx ((toString (Var.fresh "se" k),LocalTy.val .uint 256)::Γ)) _
    (.declLocal .uint (.fresh "se" k) (some v)) rfl hn
    [SStmt.of (ECtx.toNCtx ((toString (Var.fresh "se" k),LocalTy.val .uint 256)::Γ)) guard]
  rw [chain_single_self] at eqn
  exact eqn
private theorem enum_guard_run_complete (C : Contract) (Γ : Ctx) (c : Val C Γ .bool)
    (sc : ElabScope) (σ : State C Γ) :
    (if sc.selfFrame || sc.retainFailureData then panicStmt 0x21 c else Stmt.assert c).runC σ =
      (do
        let b ← c.evalT σ
        if boolT b then pure (⟨σ,List.prefix_refl _⟩ : Out C σ.H Γ)
        else .error (if sc.selfFrame || sc.retainFailureData then
          THalt.ofData (Semantics.encodePanic 0x21) else THalt.panic)) := by
  cases hs : (sc.selfFrame || sc.retainFailureData) <;>
    simp only [hs, Bool.false_eq_true, if_false, if_true]
  · rfl
  · simp only [panicStmt, Stmt.runC, Prog.runC, TRun.ite]
    cases hc : c.evalT σ with
    | error err => rfl
    | ok b => cases b <;> rfl
private theorem castCapture_uint_name_chain_run (C : Contract) [FreshNames]
    (Γ : ECtx) (a : String) (n k : Nat) (rows : List (String × Nat)) (hn : n ≤ 256)
    (ha : Semantics.lookupBy a Γ = some (.val .uint n rows))
    (ia : Idx Γ.toNCtx.ctx (.val .uint))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .uint) = .ok ia)
    (sc : ElabScope) (memo : CallMemo) (P : SProg C) (e : RawExpr)
    (after : ECtx × Nat) (memoAfter : CallMemo)
    (produced : castCapture C "uint" (.name a) sc (Γ,k) memo = .ok (((P,e),after),memoAfter)) :
    ∃ program : Prog C Γ.toNCtx.ctx (.val .uint::Γ.toNCtx.ctx),
      SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx P = .ok ⟨.val .uint::Γ.toNCtx.ctx,program⟩ ∧
      e = .name (toString (Var.fresh "se" k)) ∧
      after = ((toString (Var.fresh "se" k),LocalTy.val .uint 256)::Γ,k+1) ∧
      memoAfter = memo ∧
      checkFresh C Γ (toString (Var.fresh "se" k)) = .ok () ∧
      ∀ σ : State C Γ.toNCtx.ctx,
        program.runC σ =
          .ok (⟨σ.push (t := .val .uint) (TEnv.get ia σ.env),List.prefix_refl _⟩ :
            Out C σ.H (.val .uint::Γ.toNCtx.ctx)) := by
  rw [castCapture_uint_name C Γ a n k rows hn ha ia hta hia sc memo] at produced
  cases fresh : checkFresh C Γ (toString (Var.fresh "se" k)) with
  | error err =>
    simp only [fresh, bind, Except.bind] at produced
    cases produced
  | ok token =>
    cases token
    simp only [fresh, bind, pure, Except.bind, Except.pure] at produced
    cases produced
    refine ⟨.cons (.declLocal .uint (.fresh "se" k) (some (.simple (.local ia)))) .nil,
      ?_,rfl,rfl,rfl,rfl,?_⟩
    · exact chain_single_self C Γ.toNCtx _ _
    · intro σ
      rw [run_single_complete]
      exact local_capture_run C Γ.toNCtx.ctx .uint (.fresh "se" k) ia σ
private theorem uint_name_lt_synth (C : Contract) [FreshNames] (Γ : NCtx) (x : String) (rhs : RawExpr)
    (i : Idx Γ.ctx (.val .uint))
    (ht : Γ.lookupTy (Var.ofName x) = some (.val .uint))
    (hi : Γ.idx (Var.ofName x) (.val .uint) = .ok i) :
    synth C Γ (.binop .lt (.name x) rhs) =
      (do let v ← check C Γ .uint rhs
          pure (.val .bool (.binop .lt rfl rfl (.simple (.local i)) v))) := by
  have sx := name_synth C Γ x .uint i ht hi
  have cx := name_check C Γ x .uint i ht hi
  rw [synth]
  simp only [RawExpr.constRat?, RawExpr.isLit, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, bind, Option.bind, Except.bind, sx, TExpr.toVal?]
  simp only [cx]
  cases check C Γ .uint rhs <;> rfl
  all_goals intros; simp_all
private theorem uint_name_membership_synth (C : Contract) [FreshNames] (Γ : NCtx) (x : String) (members : Nat)
    (i : Idx Γ.ctx (.val .uint))
    (ht : Γ.lookupTy (Var.ofName x) = some (.val .uint))
    (hi : Γ.idx (Var.ofName x) (.val .uint) = .ok i) :
    synth C Γ (.binop .lt (.name x) (.num members)) =
      (do let bound ← litAt C Γ .uint (members : Int)
          pure (.val .bool (.binop .lt rfl rfl (.simple (.local i)) (.simple bound)))) := by
  rw [uint_name_lt_synth C Γ x (.num members) i ht hi, check]
  cases litAt C Γ .uint (members : Int) <;> rfl
private theorem uint_name_membership_check (C : Contract) [FreshNames] (Γ : NCtx) (x : String) (members : Nat)
    (i : Idx Γ.ctx (.val .uint))
    (ht : Γ.lookupTy (Var.ofName x) = some (.val .uint))
    (hi : Γ.idx (Var.ofName x) (.val .uint) = .ok i) :
    check C Γ .bool (.binop .lt (.name x) (.num members)) =
      (do let bound ← litAt C Γ .uint (members : Int)
          pure (.binop .lt rfl rfl (.simple (.local i)) (.simple bound))) := by
  rw [check]
  change checkVia C Γ .bool (.binop .lt (.name x) (.num members)) = _
  rw [checkVia, uint_name_membership_synth C Γ x members i ht hi]
  cases litAt C Γ .uint (members : Int) <;> rfl
private theorem uint_local_literal_eval (C : Contract) (Γ : Ctx) (i : Idx Γ (.val .uint))
    (members : Nat) (range : PrimTy.uint.inRange (members : Int) = true) (σ : State C Γ) :
    (Val.binop .lt rfl rfl (.simple (.local i)) (.simple (.lit (members : Int) range))).evalT σ =
      .ok (decide ((TEnv.get i σ.env).1 < (members : Int))) := rfl
private theorem literal_success_shape (C : Contract) (Γ : NCtx) (p : PrimTy) (n : Int)
    (value : Simple C Γ.ctx p) (checked : litAt C Γ p n = .ok value) :
    ∃ range : p.inRange n = true, value = .lit n range := by
  unfold litAt at checked
  split at checked
  · exact ⟨_, (Except.ok.inj checked).symm⟩
  · split at checked <;> cases checked
private theorem bind_pure_success_shape {α β : Type} (r : Except String α) (f : α → β) (b : β)
    (h : (do let a ← r; pure (f a)) = .ok b) : ∃ a, r = .ok a ∧ b = f a := by
  cases r with
  | error err => cases h
  | ok a => exact ⟨a,rfl,(Except.ok.inj h).symm⟩
private theorem uint_literal_shape (C : Contract) (Γ : NCtx) (members : Nat)
    (value : Simple C Γ.ctx .uint)
    (checked : litAt C Γ .uint (members : Int) = .ok value) :
    ∃ range : PrimTy.uint.inRange (members : Int) = true, value = .lit (members : Int) range := by
  exact literal_success_shape C Γ .uint (members : Int) value checked
private theorem uint_comparison_result_shape (C : Contract) (Γ : NCtx) (members : Nat)
    (i : Idx Γ.ctx (.val .uint)) (c : Val C Γ.ctx .bool)
    (checked : (do let value ← litAt C Γ .uint (members : Int)
                   pure (Val.binop .lt rfl rfl (.simple (.local i)) (.simple value))) = .ok c) :
    ∃ range : PrimTy.uint.inRange (members : Int) = true,
      c = .binop .lt rfl rfl (.simple (.local i)) (.simple (.lit (members : Int) range)) := by
  obtain ⟨value, bound, shape⟩ := bind_pure_success_shape
    (litAt C Γ .uint (members : Int))
    (fun value => Val.binop .lt rfl rfl (.simple (.local i)) (.simple value)) c checked
  obtain ⟨range, eq⟩ := uint_literal_shape C Γ members value bound
  exact ⟨range, shape.trans (congrArg (fun value => Val.binop .lt rfl rfl
    (.simple (.local i)) (.simple value)) eq)⟩
private theorem uint_name_membership_shape (C : Contract) [FreshNames] (Γ : NCtx) (x : String) (members : Nat)
    (i : Idx Γ.ctx (.val .uint))
    (ht : Γ.lookupTy (Var.ofName x) = some (.val .uint))
    (hi : Γ.idx (Var.ofName x) (.val .uint) = .ok i)
    (c : Val C Γ.ctx .bool)
    (checked : check C Γ .bool (.binop .lt (.name x) (.num members)) = .ok c) :
    ∃ range : PrimTy.uint.inRange (members : Int) = true,
      c = .binop .lt rfl rfl (.simple (.local i)) (.simple (.lit (members : Int) range)) := by
  exact uint_comparison_result_shape C Γ members i c
    ((uint_name_membership_check C Γ x members i ht hi).symm.trans checked)
private theorem uint_name_membership_eval (C : Contract) [FreshNames] (Γ : NCtx) (x : String) (members : Nat)
    (i : Idx Γ.ctx (.val .uint))
    (ht : Γ.lookupTy (Var.ofName x) = some (.val .uint))
    (hi : Γ.idx (Var.ofName x) (.val .uint) = .ok i)
    (c : Val C Γ.ctx .bool)
    (checked : check C Γ .bool (.binop .lt (.name x) (.num members)) = .ok c)
    (σ : State C Γ.ctx) :
    c.evalT σ = .ok (decide ((TEnv.get i σ.env).1 < (members : Int))) := by
  obtain ⟨range, rfl⟩ := uint_name_membership_shape C Γ x members i ht hi c checked
  exact uint_local_literal_eval C Γ.ctx i members range σ
private theorem captured_uint_membership_eval (C : Contract) [FreshNames] (Γ : ECtx) (k members : Nat)
    (c : Val C (.val .uint :: Γ.toNCtx.ctx) .bool)
    (checked : check C (ECtx.toNCtx ((toString (Var.fresh "se" k),LocalTy.val .uint 256)::Γ))
      .bool (.binop .lt (.name (toString (Var.fresh "se" k))) (.num members)) = .ok c)
    (σ : State C Γ.toNCtx.ctx) (v : PrimTy.uint.Denote) :
    c.evalT (σ.push (t := .val .uint) v) = .ok (decide (v.1 < (members : Int))) := by
  exact uint_name_membership_eval C
    (ECtx.toNCtx ((toString (Var.fresh "se" k),LocalTy.val .uint 256)::Γ))
    (toString (Var.fresh "se" k)) members .here
    (by simp [scalar_capture_lookup])
    (scalar_capture_idx_same Γ _ _ .uint 256 rfl) c checked (σ.push (t := .val .uint) v)
private theorem hoist_uint_selected_enum_numerical_complete (C : Contract) [FreshNames]
    (stmt : RawStmt → ElabM (SProg C))
    (Γ : ECtx) (a : String) (k : Nat)
    (ia : Idx Γ.toNCtx.ctx (.val .uint))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .uint) = .ok ia)
    (sc : ElabScope) (memo : CallMemo) (P : SProg C) (e : RawExpr)
    (after : ECtx × Nat) (memoAfter : CallMemo)
    (produced : hoist C stmt (.call "uint" [.name a]) sc (Γ,k) memo = .ok (((P,e),after),memoAfter)) :
    ∀ members : List String, Semantics.lookupBy "uint" C.enums = some members →
    let next : ECtx := (toString (Var.fresh "se" k),LocalTy.val .uint 256)::Γ
    ∃ c : Val C next.toNCtx.ctx .bool,
      check C next.toNCtx .bool
        (.binop .lt (.name (toString (Var.fresh "se" k))) (.num members.length)) = .ok c ∧
      e = .name (toString (Var.fresh "se" k)) ∧
      after = (next,k+1) ∧ memoAfter = memo ∧
      checkFresh C Γ (toString (Var.fresh "se" k)) = .ok () ∧
      ∃ program : Prog C Γ.toNCtx.ctx next.toNCtx.ctx,
        SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx P = .ok ⟨next.toNCtx.ctx,program⟩ ∧
        ∀ σ : State C Γ.toNCtx.ctx,
          program.runC σ =
            (if (TEnv.get ia σ.env).1 < (members.length : Int) then
              .ok (⟨σ.push (t := .val .uint) (TEnv.get ia σ.env),List.prefix_refl _⟩ :
                Out C σ.H next.toNCtx.ctx)
            else .error (if sc.selfFrame || sc.retainFailureData then
              THalt.ofData (Semantics.encodePanic 0x21) else THalt.panic)) := by
  intro members selected
  rw [hoist_uint_name C stmt a sc (Γ,k) memo, selected] at produced
  obtain ⟨c,hc,hP,he,hs,hm,hf,run⟩ :=
    enumCapture_uint_name_emission_run C Γ a members.length k ia hta hia sc memo P e after memoAfter produced
  dsimp only
  let guard : Stmt C (.val .uint::Γ.toNCtx.ctx) (.val .uint::Γ.toNCtx.ctx) :=
    if sc.selfFrame || sc.retainFailureData then panicStmt 0x21 c else .assert c
  refine ⟨c,hc,he,hs,hm,hf,.cons (.declLocal .uint (.fresh "se" k) (some (.simple (.local ia)))) (.cons guard .nil),?_,?_⟩
  · rw [hP]
    exact chain_uint_capture_guard C Γ k (.simple (.local ia)) guard
  · intro σ
    change TRun.seq (Stmt.declLocal .uint (.fresh "se" k) (some (.simple (.local ia)))).runC
      (Prog.cons guard .nil).runC σ = _
    rw [seq_push_complete C _ _ .uint _ _ σ _ (run σ), run_single_complete]
    dsimp only [guard]
    rw [enum_guard_run_complete, captured_uint_membership_eval C Γ k members.length c hc σ (TEnv.get ia σ.env)]
    simp only [bind, Except.bind, boolT, decide_eq_true_eq, pure, Except.pure]
theorem hoist_uint_name_numerical_complete (C : Contract) [FreshNames]
    (stmt : RawStmt → ElabM (SProg C))
    (Γ : ECtx) (a : String) (n k : Nat) (rows : List (String × Nat)) (hn : n ≤ 256)
    (ha : Semantics.lookupBy a Γ = some (.val .uint n rows))
    (ia : Idx Γ.toNCtx.ctx (.val .uint))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .uint) = .ok ia)
    (sc : ElabScope) (memo : CallMemo) (P : SProg C) (e : RawExpr)
    (after : ECtx × Nat) (memoAfter : CallMemo)
    (produced : hoist C stmt (.call "uint" [.name a]) sc (Γ,k) memo = .ok (((P,e),after),memoAfter)) :
    ∃ program : Prog C Γ.toNCtx.ctx (.val .uint::Γ.toNCtx.ctx),
      SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx P = .ok ⟨.val .uint::Γ.toNCtx.ctx,program⟩ ∧
      e = .name (toString (Var.fresh "se" k)) ∧
      after = ((toString (Var.fresh "se" k),LocalTy.val .uint 256)::Γ,k+1) ∧
      memoAfter = memo ∧
      checkFresh C Γ (toString (Var.fresh "se" k)) = .ok () ∧
      ∀ σ : State C Γ.toNCtx.ctx,
        program.runC σ =
          (match Semantics.lookupBy "uint" C.enums with
          | none => .ok (⟨σ.push (t := .val .uint) (TEnv.get ia σ.env),List.prefix_refl _⟩ :
              Out C σ.H (.val .uint::Γ.toNCtx.ctx))
          | some members =>
            if (TEnv.get ia σ.env).1 < (members.length : Int) then
              .ok ⟨σ.push (t := .val .uint) (TEnv.get ia σ.env),List.prefix_refl _⟩
            else .error (if sc.selfFrame || sc.retainFailureData then
              THalt.ofData (Semantics.encodePanic 0x21) else THalt.panic)) := by
  cases selected : Semantics.lookupBy "uint" C.enums with
  | none =>
    rw [hoist_uint_name C stmt a sc (Γ,k) memo, selected] at produced
    obtain ⟨program,chain,expr,context,memoEq,fresh,run⟩ :=
      castCapture_uint_name_chain_run C Γ a n k rows hn ha ia hta hia
        sc memo P e after memoAfter produced
    refine ⟨program,chain,expr,context,memoEq,fresh,?_⟩
    intro σ
    exact run σ
  | some members =>
    obtain ⟨c,checked,expr,context,memoEq,fresh,program,chain,run⟩ :=
      hoist_uint_selected_enum_numerical_complete C stmt Γ a k ia hta hia
        sc memo P e after memoAfter produced members selected
    refine ⟨program,chain,expr,context,memoEq,fresh,?_⟩
    intro σ
    exact run σ
theorem hoist_uint_name_numerical_then (C : Contract) [FreshNames]
    (stmt : RawStmt → ElabM (SProg C))
    (Γ : ECtx) (a : String) (n k : Nat) (rows : List (String × Nat)) (hn : n ≤ 256)
    (ha : Semantics.lookupBy a Γ = some (.val .uint n rows))
    (ia : Idx Γ.toNCtx.ctx (.val .uint))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .uint) = .ok ia)
    (sc : ElabScope) (memo : CallMemo) (P : SProg C) (e : RawExpr)
    (after : ECtx × Nat) (memoAfter : CallMemo)
    (produced : hoist C stmt (.call "uint" [.name a]) sc (Γ,k) memo = .ok (((P,e),after),memoAfter)) :
    ∃ program : Prog C Γ.toNCtx.ctx (.val .uint::Γ.toNCtx.ctx),
      SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx P = .ok ⟨.val .uint::Γ.toNCtx.ctx,program⟩ ∧
      e = .name (toString (Var.fresh "se" k)) ∧
      after = ((toString (Var.fresh "se" k),LocalTy.val .uint 256)::Γ,k+1) ∧
      memoAfter = memo ∧
      checkFresh C Γ (toString (Var.fresh "se" k)) = .ok () ∧
      ∀ (Δ : Ctx) (next : TStep C (.val .uint::Γ.toNCtx.ctx) Δ) (σ : State C Γ.toNCtx.ctx),
        TRun.seq program.runC next σ =
          (match Semantics.lookupBy "uint" C.enums with
          | none => next (σ.push (t := .val .uint) (TEnv.get ia σ.env))
          | some members =>
            if (TEnv.get ia σ.env).1 < (members.length : Int) then
              next (σ.push (t := .val .uint) (TEnv.get ia σ.env))
            else .error (if sc.selfFrame || sc.retainFailureData then
              THalt.ofData (Semantics.encodePanic 0x21) else THalt.panic)) := by
  obtain ⟨program,chain,expr,context,memoEq,fresh,run⟩ :=
    hoist_uint_name_numerical_complete C stmt Γ a n k rows hn ha ia hta hia
      sc memo P e after memoAfter produced
  refine ⟨program,chain,expr,context,memoEq,fresh,?_⟩
  intro Δ next σ
  have actual := run σ
  cases selected : Semantics.lookupBy "uint" C.enums with
  | none =>
    simp only [selected] at actual
    exact seq_push_complete C Γ.toNCtx.ctx Δ .uint program.runC next σ (TEnv.get ia σ.env) actual
  | some members =>
    by_cases inside : (TEnv.get ia σ.env).1 < (members.length : Int)
    · simp only [selected, inside, if_true] at actual
      simp only [inside, if_true]
      exact seq_push_complete C Γ.toNCtx.ctx Δ .uint program.runC next σ (TEnv.get ia σ.env) actual
    · simp only [selected, inside, if_false] at actual
      simp only [inside, if_false, TRun.seq, actual]
end Solidity.UncheckedQuotRemProducerV2.UnsignedContinuationLaws

/-- info: 'Solidity.UncheckedQuotRemProducerV2.UnsignedContinuationLaws.hoist_uint_name_numerical_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.UnsignedContinuationLaws.hoist_uint_name_numerical_complete

/-- info: 'Solidity.UncheckedQuotRemProducerV2.UnsignedContinuationLaws.hoist_uint_name_numerical_then' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.UnsignedContinuationLaws.hoist_uint_name_numerical_then
