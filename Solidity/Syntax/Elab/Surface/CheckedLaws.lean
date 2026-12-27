import Solidity.Syntax.Elab.Surface.Elab

/-!
# Laws of `XProg.join` and of `withOF` on the surface

* `join_run`: a joined sequence runs as its first part, then its second; a jump
  of the first skips the second (`join_run_jump`).
* `surface_withOF`: `XProg.withOF` of an embedded sequence is the embedding of
  `Prog.withOF`; so the two run alike (`surface_withOF_run`,
  `surface_withOF_runTop`).
* `withOF_shape`: `withOF` keeps a sequence's jumps, loops and the types of the
  locals its statements push, in order and nesting (`Ctl`).  A shape records
  nothing else: no name, condition, loop annotation or binder of a call's or
  clause's frame, no other statement, and no intrinsic `if` whose branches have
  no item.  `withOF_ext` holds by typing alone.

No law here compares the run of `X.withOF` with the run of `X`, and none speaks
of the lowering.
-/

namespace Solidity.CheckedLaws

variable {C : Contract}

/-! ## The join -/

theorem join_ext : {Γ Δ Ε : Ctx} → (P : XProg C Γ Δ) → (Q : XProg C Δ Ε) →
    (P.join Q).ext = P.ext.trans Q.ext
  | _, _, _, _, _ => Subsingleton.elim _ _

/-- **A join runs as its two parts in sequence** (`XRun.seq`): a halt or a jump
of `P` skips `Q`, a jump of `Q` pops the locals of `P`. -/
theorem join_run : {Γ Δ Ε : Ctx} → (P : XProg C Γ Δ) → (Q : XProg C Δ Ε) → (σ : State C Γ) →
    (P.join Q).run σ = XRun.seq P.ext P.run Q.run σ
  | _, _, _, .nil, Q, σ => by
    show Q.run σ = XRun.seq .refl (fun σ => .ok (.normal ⟨σ, List.prefix_refl _⟩)) Q.run σ
    simp only [XRun.seq]
    rcases Q.run σ with _ | _ | _ <;> rfl
  | _, _, _, .cons s P, Q, σ => by
    show XRun.seq s.ext s.run (P.join Q).run σ
      = XRun.seq (s.ext.trans P.ext) (XRun.seq s.ext s.run P.run) Q.run σ
    simp only [XRun.seq, join_run P Q]
    rcases s.run σ with _ | a | _ <;> try rfl
    dsimp only
    rcases P.run a.st with _ | b | _ <;> try rfl
    dsimp only [Out.cat]
    rcases Q.run b.st with _ | _ | _ <;> try rfl
    simp only [Out.drop, State.drop, TEnv.drop_trans]

/-- A jump of the first part skips the second. -/
theorem join_run_jump {Γ Δ Ε : Ctx} {P : XProg C Γ Δ} {σ : State C Γ} {j : Jump} {o : Out C σ.H Γ}
    (h : P.run σ = .ok (.jump j o)) (Q : XProg C Δ Ε) : (P.join Q).run σ = .ok (.jump j o) := by
  rw [join_run, XRun.seq, h]

/-! ## The embedding -/

/-- **`withOF` commutes with the embedding.** -/
theorem surface_withOF (o : OFMode) (sf : Bool) : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') →
    P.surface.withOF o sf = (P.withOF o sf).surface
  | _, _, .nil => by simp only [Prog.surface, XProg.withOF, Prog.withOF]
  | _, _, .cons s P => by
    simp only [Prog.surface, XProg.withOF, Prog.withOF, XStmt.guard, XStmt.withOF,
      surface_withOF o sf P]
    cases s.guard <;> rfl

/-- **An embedded sequence, guarded on the surface, runs as `Prog.withOF`'s.** -/
theorem surface_withOF_run (o : OFMode) (sf : Bool) {Γ Γ' : Ctx} (P : Prog C Γ Γ') (σ : State C Γ) :
    (P.surface.withOF o sf).run σ = ((P.withOF o sf).run σ).map .normal := by
  rw [surface_withOF, Prog.surface_run]

/-- As a whole body, it runs as the block of `Prog.withOF`'s. -/
theorem surface_withOF_runTop (o : OFMode) (sf : Bool) {Γ Δ : Ctx} (P : Prog C Γ Δ)
    (σ : State C Γ) :
    (P.surface.withOF o sf).runTop σ = (Stmt.block (P.withOF o sf)).run σ := by
  rw [surface_withOF, Prog.surface_runTop]

/-! ## The shape -/

/-- What holds the parts of a `Ctl.node`; `call` is a call's body, `tryCall` and
`catchData` those of their clauses and callee. -/
inductive Kind where
  | ite | block | loop | doWhile | call | tryCall | catchData
  deriving DecidableEq, Repr

/-- One item of a sequence's shape: a jump, the types of the locals a statement pushes, or a
statement that holds sequences. -/
inductive Ctl where
  | jump (j : Jump)
  | push (Δ : Ctx)
  | node (k : Kind) (parts : List (List Ctl))

/-- The locals a statement from `Γ` to `Γ'` pushes, if any. -/
def pushed (Γ Γ' : Ctx) : List Ctl :=
  match Γ'.take (Γ'.length - Γ.length) with
  | [] => []
  | Δ => [.push Δ]

/-- An intrinsic `if`, dropped where neither branch has an item: a guard's
statement may be such an `if` (`OFMode.guardStmt`). -/
def branches : List Ctl → List Ctl → List Ctl
  | [], [] => []
  | t, e => [.node .ite [t, e]]

mutual

/-- The loops and pushed locals of an intrinsic statement, at any depth. -/
def stmtShape {Γ Γ' : Ctx} : Stmt C Γ Γ' → List Ctl
  | .ite _ thn els => branches (progShape thn) (progShape els)
  | .call _ _ _ body => .node .call [progShape body] :: pushed Γ Γ'
  | .tryCall _ _ ok err _ pnc other _ sbody _ =>
    [.node .tryCall [progShape ok, progShape err, progShape pnc, progShape other, progShape sbody]]
  | .loop _ _ body => [.node .loop [progShape body]]
  | .block body => [.node .block [progShape body]]
  | .callReceiver _ _ _ body _ => [.node .call [progShape body]]
  | .callReceiverPush _ _ _ body code _ => [.node .call [progShape body, progShape code]]
  | .callRec _ _ _ _ body => .node .call [progShape (body ())] :: pushed Γ Γ'
  | .catchData _ _ _ sbody _ _ _ body => [.node .catchData [progShape sbody, progShape body]]
  | .declLocal .. | .declStorage .. | .declMem .. => pushed Γ Γ'
  | .assign .. | .rebind .. | .assignLocal .. | .opAssign .. | .incDec .. | .assignIncDec ..
  | .assignLocalPush .. | .push .. | .pop .. | .transfer .. | .send .. | .rebindMem ..
  | .assignFromMem .. | .assignMem .. | .delete .. | .deleteMem .. | .assignNew .. | .require ..
  | .assert .. | .revert | .assumeFalse | .pushOpAssign .. | .pushIncDec .. | .revertData .. => []

/-- The loops and pushed locals of an intrinsic sequence. -/
def progShape {Γ Γ' : Ctx} : Prog C Γ Γ' → List Ctl
  | .nil => []
  | .cons s P => stmtShape s ++ progShape P

end

mutual

/-- The jumps, loops and pushed locals of a surface statement, at any depth. -/
def xstmtShape {Γ Γ' : Ctx} : XStmt C Γ Γ' → List Ctl
  | .stmt s => stmtShape s
  | .ite _ thn els => [.node .ite [xprogShape thn, xprogShape els]]
  | .block body => [.node .block [xprogShape body]]
  | .loop _ pre _ body upd => [.node .loop [progShape pre, xprogShape body, progShape upd]]
  | .doWhile _ body pre _ => [.node .doWhile [xprogShape body, progShape pre]]
  | .brk => [.jump .brk]
  | .cont => [.jump .cont]
  | .ret => [.jump .ret]

/-- The jumps, loops and pushed locals of a surface sequence. -/
def xprogShape {Γ Γ' : Ctx} : XProg C Γ Γ' → List Ctl
  | .nil => []
  | .cons s P => xstmtShape s ++ xprogShape P

end

/-- A guard's statement has no item. -/
theorem guardStmt_shape {Γ : Ctx} (o : OFMode) (g : Val C Γ .bool) (sf : Bool) :
    stmtShape (o.guardStmt g sf) = [] := by
  cases o <;> cases sf <;>
    simp only [OFMode.guardStmt, stmtShape, progShape, List.append_nil, branches]

theorem snocS_shape : {Γ Γ₁ : Ctx} → (P : Prog C Γ Γ₁) → (s : Stmt C Γ₁ Γ₁) →
    progShape (P.snocS s) = progShape P ++ stmtShape s
  | _, _, .nil, s => by simp only [Prog.snocS, progShape, List.append_nil, List.nil_append]
  | _, _, .cons t P, s => by
    simp only [Prog.snocS, progShape, snocS_shape P s, List.append_assoc]

theorem snocGuard_shape {Γ Γ₁ : Ctx} (o : OFMode) (sf : Bool) (P : Prog C Γ Γ₁)
    (g : Option (Val C Γ₁ .bool)) : progShape (P.snocGuard o sf g) = progShape P := by
  cases g <;> simp only [Prog.snocGuard, snocS_shape, guardStmt_shape, List.append_nil]

mutual

/-- `Stmt.withOF` keeps the loops and the pushed locals. -/
theorem stmt_withOF_shape (o : OFMode) : (sf : Bool) → {Γ Γ' : Ctx} → (s : Stmt C Γ Γ') →
    stmtShape (s.withOF o sf) = stmtShape s
  | sf, _, _, .ite _ thn els => by
    show branches (progShape (thn.withOF o sf)) (progShape (els.withOF o sf)) = _
    rw [prog_withOF_shape o sf thn, prog_withOF_shape o sf els]
    rfl
  | sf, _, _, .call _ _ _ body => by
    show Ctl.node .call [progShape (body.withOF o sf)] :: pushed _ _ = _
    rw [prog_withOF_shape o sf body]
    rfl
  | sf, _, _, .tryCall _ _ ok err _ pnc other _ sbody self => by
    show [Ctl.node .tryCall [progShape (ok.withOF o sf), progShape (err.withOF o sf),
      progShape (pnc.withOF o sf), progShape (other.withOF o sf),
      progShape (sbody.withOF o (sf || self))]] = _
    rw [prog_withOF_shape o sf ok, prog_withOF_shape o sf err, prog_withOF_shape o sf pnc,
      prog_withOF_shape o sf other, prog_withOF_shape o (sf || self) sbody]
    rfl
  | sf, _, _, .loop _ _ body => by
    show [Ctl.node .loop [progShape ((body.withOF o sf).snocGuard o sf _)]] = _
    rw [snocGuard_shape, prog_withOF_shape o sf body]
    rfl
  | sf, _, _, .block body => by
    show [Ctl.node .block [progShape (body.withOF o sf)]] = _
    rw [prog_withOF_shape o sf body]
    rfl
  | sf, _, _, .callReceiver _ _ _ body _ => by
    show [Ctl.node .call [progShape (body.withOF o sf)]] = _
    rw [prog_withOF_shape o sf body]
    rfl
  | sf, _, _, .callReceiverPush _ _ _ body code _ => by
    show [Ctl.node .call [progShape (body.withOF o sf),
      progShape ((code.withOF o sf).snocGuard o sf _)]] = _
    rw [snocGuard_shape, prog_withOF_shape o sf body, prog_withOF_shape o sf code]
    rfl
  | sf, _, _, .callRec _ _ _ _ body => by
    show Ctl.node .call [progShape ((body ()).withOF o sf)] :: pushed _ _ = _
    rw [prog_withOF_shape o sf (body ())]
    rfl
  | sf, _, _, .catchData _ _ _ sbody self _ _ body => by
    show [Ctl.node .catchData [progShape (sbody.withOF o (sf || self)),
      progShape (body.withOF o sf)]] = _
    rw [prog_withOF_shape o (sf || self) sbody, prog_withOF_shape o sf body]
    rfl
  | _, _, _, .assign .. | _, _, _, .rebind .. | _, _, _, .assignLocal .. | _, _, _, .declLocal ..
  | _, _, _, .declStorage .. | _, _, _, .opAssign .. | _, _, _, .incDec ..
  | _, _, _, .assignIncDec .. | _, _, _, .assignLocalPush .. | _, _, _, .push ..
  | _, _, _, .pop .. | _, _, _, .transfer .. | _, _, _, .send .. | _, _, _, .declMem ..
  | _, _, _, .rebindMem .. | _, _, _, .assignFromMem .. | _, _, _, .assignMem ..
  | _, _, _, .delete .. | _, _, _, .deleteMem .. | _, _, _, .assignNew .. | _, _, _, .require ..
  | _, _, _, .assert .. | _, _, _, .revert | _, _, _, .assumeFalse | _, _, _, .pushOpAssign ..
  | _, _, _, .pushIncDec .. | _, _, _, .revertData .. => rfl

/-- `Prog.withOF` keeps the loops and the pushed locals. -/
theorem prog_withOF_shape (o : OFMode) : (sf : Bool) → {Γ Γ' : Ctx} → (P : Prog C Γ Γ') →
    progShape (P.withOF o sf) = progShape P
  | _, _, _, .nil => by simp only [Prog.withOF]
  | sf, _, _, .cons s P => by
    rw [Prog.withOF]
    cases s.guard <;> simp only [progShape, guardStmt_shape, List.nil_append,
      stmt_withOF_shape o sf s, prog_withOF_shape o sf P]

end

/-- A loop's prefix, its condition guarded, keeps its shape. -/
theorem guardCond_shape {Γ Γc : Ctx} (o : OFMode) (sf : Bool) (pre : Prog C Γ Γc)
    (c : Val C Γc .bool) : progShape (pre.guardCond o sf c) = progShape pre := by
  rw [Prog.guardCond, snocGuard_shape, prog_withOF_shape]

mutual

/-- `XStmt.withOF` keeps the jumps, the loops and the pushed locals. -/
theorem xstmt_withOF_shape (o : OFMode) (sf : Bool) : {Γ Γ' : Ctx} → (s : XStmt C Γ Γ') →
    xstmtShape (s.withOF o sf) = xstmtShape s
  | _, _, .stmt s => by simp only [XStmt.withOF, xstmtShape, stmt_withOF_shape]
  | _, _, .ite _ thn els => by
    simp only [XStmt.withOF, xstmtShape, withOF_shape o sf thn, withOF_shape o sf els]
  | _, _, .block body => by simp only [XStmt.withOF, xstmtShape, withOF_shape o sf body]
  | _, _, .loop _ _ _ body _ => by
    simp only [XStmt.withOF, xstmtShape, guardCond_shape, withOF_shape o sf body,
      prog_withOF_shape]
  | _, _, .doWhile _ body _ _ => by
    simp only [XStmt.withOF, xstmtShape, guardCond_shape, withOF_shape o sf body]
  | _, _, .brk | _, _, .cont | _, _, .ret => by simp only [XStmt.withOF]

/-- **`withOF` keeps the shape of a surface sequence**: its jumps, its loops and
the locals it pushes, in order, at any depth. -/
theorem withOF_shape (o : OFMode) (sf : Bool) : {Γ Γ' : Ctx} → (P : XProg C Γ Γ') →
    xprogShape (P.withOF o sf) = xprogShape P
  | _, _, .nil => by simp only [XProg.withOF]
  | _, _, .cons s P => by
    rw [XProg.withOF]
    cases s.guard <;> simp only [xprogShape, xstmtShape, guardStmt_shape, List.nil_append,
      xstmt_withOF_shape o sf s, withOF_shape o sf P]

end

/-- `withOF` keeps the locals a surface sequence leaves, as its type says. -/
theorem withOF_ext (o : OFMode) (sf : Bool) {Γ Γ' : Ctx} (P : XProg C Γ Γ') :
    (P.withOF o sf).ext = P.ext :=
  Subsingleton.elim _ _

/-- The shape tells `break` from `continue`. -/
example : xprogShape (.cons (.brk (C := C) (Γ := [])) .nil) ≠
    xprogShape (.cons (.cont (C := C) (Γ := [])) .nil) := by
  simp [xprogShape, xstmtShape]

/-- The shape sees a local declared in a block. -/
example : xprogShape (.cons (.block (C := C) (Γ := [])
      (.cons (.stmt (.declLocal .bool (.user "x") none)) .nil)) .nil) =
    [.node .block [[.push [.val .bool]]]] := by
  simp [xprogShape, xstmtShape, stmtShape, pushed]

/-- info: 'Solidity.CheckedLaws.join_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms join_run

/-- info: 'Solidity.CheckedLaws.join_run_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms join_run_jump

/-- info: 'Solidity.CheckedLaws.surface_withOF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms surface_withOF

/-- info: 'Solidity.CheckedLaws.surface_withOF_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms surface_withOF_run

/-- info: 'Solidity.CheckedLaws.surface_withOF_runTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms surface_withOF_runTop

/-- info: 'Solidity.CheckedLaws.withOF_shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms withOF_shape

/-- info: 'Solidity.CheckedLaws.withOF_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms withOF_ext

end Solidity.CheckedLaws
