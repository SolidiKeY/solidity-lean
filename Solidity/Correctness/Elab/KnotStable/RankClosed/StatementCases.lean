import Solidity.Correctness.Elab.KnotStable.ReceiverPushDecreases
import Solidity.Correctness.Elab.KnotStable.TryDecreases

/-! **The Stmt arm by its statement forms**, for any contract and any potential in `Nat`.

`selected` concludes `StmtArmConditional.StmtSelectedDecreases C p`, the one assumption of
the Stmt arm. It is **conditional**: on the inequalities that the landed family theorems ask for
(`StmtBounds`, `TransferBounds`, `TryBounds` at every `try`, `ReceiverPushBounds`), on
`OutputsWithin R` at the measured knot, and on `OpenFamilies C p`, whose fields are the statement
families without a landed theorem. No family is proved here, no potential is fixed, and
`Solidity.Goals.elabKernelTotal` is not proved. The step `et3r-stmt-decrease-bounds-rest` is
to prove the open families; `et3r-rank-closed-stmt` is to discharge every hypothesis at the
concrete potential.

That potential cannot be the landed `RankPotential.potential C`: `StmtBounds.own` fails for every
potential with `MemberBounds` at `Within` (`RankPotential.own_conflict`), and it has them. The
last step needs another output relation and potential, or family theorems from a narrower `own`.

A landed theorem that asks its own expressions to be `quiet` after the passes leaves the entries
where one is not (`LoudAt`) to a field named `…Loud`. The theorems of `revertReason` and
`requireReason` also ask for a literal reason, so their fields hold the computed ones.
Theorems are in `StmtDecreases` unless qualified; the other names are fields of `OpenFamilies`.

| `RawStmt` form | landed theorem | open field |
|---|---|---|
| `assign` | | `assign` |
| `decl`, `declStorage`, `declMemory` without a value | the same names | |
| `decl`, `declStorage` with a value | | `declInit`, `declStorageInit` |
| `declMemory` with a value | | `declMemoryInit`; at type `#sliceBase` `sliceBase` |
| `delete`, `incDec`, `assignIncDec`, `assignPush` | the same names | `deleteLoud`, `incDecLoud`, `assignIncDecLoud`, `assignPushLoud` |
| `declPush`, `declStoragePush` | the same names | `declPushLoud`, `declStoragePushLoud` |
| `opAssign` | `opAssign`, if `hasCompoundAssign` | `opAssignLoud`; other operators `opAssignOther` |
| `pushIncDec`, `pushOpAssign` | the same names, outside `unchecked` | `pushIncDecLoud`, `pushOpAssignLoud`; inside `unchecked` `pushIncDecWrapping`, `pushOpAssignWrapping` |
| `call`: `f(args).push(a)` | `ReceiverPushDecreases.receiverPush` | |
| `call`: other `b.push(a)`, `b.push()`, `push` of more arguments | | `pushValue`, `pushEmpty`, `pushMany` |
| `call`: `b.pop(…)` | | `pop` |
| `call`: `r.transfer(…)` | `transfer`, for one argument | `transferLoud`; other argument counts `transferOther` |
| `call`: a name, another member, any other callee | | `callName`, `callMember`, `callValue` |
| `ite`, `require`, `assert` | `conditional`, `require`, `assert` | `iteLoud`, `requireLoud`, `assertLoud` |
| `revert`, `revertMsg`, `assumeFalse`, `brk`, `cont`, `hole`, `ret` without a value | `inertStmt` | |
| `ret` with a value | `returned` | |
| `eval`, `requireMsg` | `discarded`, `requireMsg` | `evalLoud`, `requireMsgLoud` |
| `revertReason` | `revertReason`, for a literal | `revertReasonComputed` |
| `requireReason` | `requireReason`, for a literal | `requireReasonOther`: a computed reason, or a condition that is not `quiet` |
| `revertRaw`, `revertErr`, `requireErr` | | the same names |
| `block`, `unchecked`, `checked` | the same names | |
| `tryCall` | `TryDecreases.tryCall` | |
| `send` | `send`, not forwarding all the gas | `sendLoud`; forwarding all the gas `sendAllGas` |
| `tupleDecl`, `tupleAssign` | | the same names; from a `#sliceDecode` `tupleDeclSlice`, `tupleAssignSlice` |
| `whileLoop`, `forLoop`, `doWhile` | `loop` | |
| `loop` | `loweredLoop` | `loopLoud` | -/
namespace Solidity.ElabKnotLaws.RankClosed.StatementCases
open Semantics ElabV2 ElabAgree
open ElabAgree.StmtArmConditional (StmtSelectedDecreasesAt StmtSelectedDecreases)
open ElabAgree.StmtDecreases (StmtBounds Prepared quiet loopHoists requests)
open ElabAgree.TryDecreases (TryBounds)
open ElabAgree.ReceiverPushDecreases (ReceiverPushBounds)
open ElabAgree.HoistBuiltinDecreases (OutputsWithin)

/-- The expressions that the landed theorems ask to be `quiet`: a statement's own ones, but
only the place of `x = e++;`, the receiver and amount of a `send` or a `transfer`, and a
lowered loop's condition and clauses. Of any other call none: `StmtDecreases.transfer` covers
the entries where the passes pack the callee. -/
def quietOwn : RawStmt → List RawExpr
  | .assignIncDec _ _ e => [e]
  | .send _ _ r a _ => [r, a]
  | .call (.field r "transfer") [a] => [r, a]
  | .call .. => []
  | .loop a c _ => loopHoists a c
  | s => s.exprs

variable [FreshNames] (C : Contract) (p : Call → ElabScope → Nat)

/-- Some outcome of the pure passes on `s` has an own expression that is not `quiet`, so that
the landed theorem of its form does not apply. -/
def LoudAt (sc : ElabScope) (Γ : ECtx) (s : RawStmt) : Prop :=
  ∃ s', Prepared C sc Γ s s' ∧ ∃ e ∈ quietOwn s', quiet e = false

/-- The selected decrease of `s` at every scope, state and memo. -/
abbrev Always (s : RawStmt) : Prop := ∀ sc st memo, StmtSelectedDecreasesAt C p s sc st memo

/-- The selected decrease of `s` at the entries whose own expressions are not all `quiet`. -/
abbrev Loud (s : RawStmt) : Prop :=
  ∀ sc st memo, LoudAt C sc st.1 s → StmtSelectedDecreasesAt C p s sc st memo

/-- The inequality that `StmtDecreases.transfer` asks for, at every entry: the prepared receiver
and amount of `r.transfer(a);`, when `quiet`, hand only smaller calls to the knot. -/
def TransferBounds : Prop :=
  ∀ r a r' a' Γ sc, Prepared C sc Γ (.call (.field r "transfer") [a]) (.call (.field r' "transfer") [a']) →
    ∀ e, e = r' ∨ e = a' → quiet e = true → ∀ q ∈ requests C e,
      p (.hoist q) sc < p (.stmt (.call (.field r "transfer") [a])) sc

/-- **The statement families without a landed theorem**, one hypothesis each. -/
structure OpenFamilies : Prop where
  /-- `l = r;` -/
  assign : ∀ l r, Always C p (.assign l r)
  /-- `T x = e;` -/
  declInit : ∀ T x e, Always C p (.decl T x (some e))
  /-- `T storage x = e;` -/
  declStorageInit : ∀ T x e, Always C p (.declStorage T x (some e))
  /-- `T memory x = e;` -/
  declMemoryInit : ∀ T x e, T ≠ .named "#sliceBase" → Always C p (.declMemory T x (some e))
  /-- The captured base of a calldata slice, which production treats before every pass. -/
  sliceBase : ∀ x e, Always C p (.declMemory (.named "#sliceBase") x (some e))
  /-- `delete e;` -/
  deleteLoud : ∀ e, Loud C p (.delete e)
  /-- `e++;`, `e--;` -/
  incDecLoud : ∀ op e, Loud C p (.incDec op e)
  /-- `x = e++;`, `x = e--;` -/
  assignIncDecLoud : ∀ x op e, Loud C p (.assignIncDec x op e)
  /-- `l = b.push();` -/
  assignPushLoud : ∀ l b, Loud C p (.assignPush l b)
  /-- `T x = b.push();` -/
  declPushLoud : ∀ T x b, Loud C p (.declPush T x b)
  /-- `T storage x = b.push();` -/
  declStoragePushLoud : ∀ T x b, Loud C p (.declStoragePush T x b)
  /-- `l op= r;` for `+= -= *= /= %=`. -/
  opAssignLoud : ∀ op l r, op.hasCompoundAssign = true → Loud C p (.opAssign op l r)
  /-- `l op= r;` for the other operators: a generated assignment, or a refusal. -/
  opAssignOther : ∀ op l r, op.hasCompoundAssign = false → Always C p (.opAssign op l r)
  /-- `b.push()++;`, `b.push()--;` outside `unchecked`. -/
  pushIncDecLoud : ∀ op b sc st memo, sc.unchecked = false → LoudAt C sc st.1 (.pushIncDec op b) →
    StmtSelectedDecreasesAt C p (.pushIncDec op b) sc st memo
  /-- `b.push()++;`, `b.push()--;` inside `unchecked`: a generated push. -/
  pushIncDecWrapping : ∀ op b sc st memo, sc.unchecked = true →
    StmtSelectedDecreasesAt C p (.pushIncDec op b) sc st memo
  /-- `b.push() op= r;` outside `unchecked`. -/
  pushOpAssignLoud : ∀ op b r sc st memo, sc.unchecked = false →
    LoudAt C sc st.1 (.pushOpAssign op b r) →
    StmtSelectedDecreasesAt C p (.pushOpAssign op b r) sc st memo
  /-- `b.push() op= r;` inside `unchecked`: a generated push. -/
  pushOpAssignWrapping : ∀ op b r sc st memo, sc.unchecked = true →
    StmtSelectedDecreasesAt C p (.pushOpAssign op b r) sc st memo
  /-- `b.push(a);` where `b` is no call. -/
  pushValue : ∀ b a, (∀ f args, b ≠ .call f args) → Always C p (.call (.field b "push") [a])
  /-- `b.push();`, `b` a call or not. -/
  pushEmpty : ∀ b, Always C p (.call (.field b "push") [])
  /-- `push` of two arguments or more. -/
  pushMany : ∀ b a a' args, Always C p (.call (.field b "push") (a :: a' :: args))
  /-- `b.pop(…);`, `b` a call or not. -/
  pop : ∀ b args, Always C p (.call (.field b "pop") args)
  /-- `r.transfer(a);` -/
  transferLoud : ∀ r a, Loud C p (.call (.field r "transfer") [a])
  /-- `r.transfer(…);` of no argument or of several. -/
  transferOther : ∀ r args, (∀ a, args ≠ [a]) → Always C p (.call (.field r "transfer") args)
  /-- `f(args);`, any call by name: a function, the constructor, a builtin or a function value. -/
  callName : ∀ f args, Always C p (.call (.name f) args)
  /-- `b.m(args);` for any other member: a builtin such as `abi.encode`, or a function value. -/
  callMember : ∀ b m args, m ≠ "push" → m ≠ "pop" → m ≠ "transfer" →
    Always C p (.call (.field b m) args)
  /-- A call through a value that is neither a name nor a member. -/
  callValue : ∀ f args, (∀ g, f ≠ .name g) → (∀ b m, f ≠ .field b m) → Always C p (.call f args)
  /-- `if (c) t else e` -/
  iteLoud : ∀ c t e, Loud C p (.ite c t e)
  /-- `require(c);` -/
  requireLoud : ∀ c, Loud C p (.require c)
  /-- `assert(c);` -/
  assertLoud : ∀ c, Loud C p (.assert c)
  /-- Operands evaluated and dropped. -/
  evalLoud : ∀ args, Loud C p (.eval args)
  /-- `require(c, "m");` -/
  requireMsgLoud : ∀ c m, Loud C p (.requireMsg c m)
  /-- `revert(s);` whose prepared reason may be computed. -/
  revertReasonComputed : ∀ m sc st memo,
    (∃ m', Prepared C sc st.1 (.revertReason m) (.revertReason m') ∧ m'.bytesLit?.isSome = false) →
    StmtSelectedDecreasesAt C p (.revertReason m) sc st memo
  /-- `require(c, s);` whose prepared reason may be computed or condition not `quiet`. -/
  requireReasonOther : ∀ c m sc st memo,
    (∃ c' m', Prepared C sc st.1 (.requireReason c m) (.requireReason c' m') ∧
      (m'.bytesLit?.isSome = false ∨ quiet c' = false)) →
    StmtSelectedDecreasesAt C p (.requireReason c m) sc st memo
  /-- The rethrow of raw revert data. -/
  revertRaw : ∀ d, Always C p (.revertRaw d)
  /-- `revert E(args);` -/
  revertErr : ∀ e args, Always C p (.revertErr e args)
  /-- `require(c, E(args));` -/
  requireErr : ∀ c e args, Always C p (.requireErr c e args)
  /-- `x = r.send(a);` and its declaration. -/
  sendLoud : ∀ T x r a, Loud C p (.send T x r a false)
  /-- `(x, ) = r.call{value: a}("");` and its declaration, which forward all the gas. -/
  sendAllGas : ∀ T x r a, Always C p (.send T x r a true)
  /-- `(T x, …) = e;` -/
  tupleDecl : ∀ vs e, (∀ view rest, e ≠ .call "#sliceDecode" (view :: rest)) →
    Always C p (.tupleDecl vs e)
  /-- `(T x, …)` decoded from a calldata slice, which production treats before every pass. -/
  tupleDeclSlice : ∀ vs view rest, Always C p (.tupleDecl vs (.call "#sliceDecode" (view :: rest)))
  /-- `(l, …) = e;` -/
  tupleAssign : ∀ ls e, (∀ view rest, e ≠ .call "#sliceDecode" (view :: rest)) →
    Always C p (.tupleAssign ls e)
  /-- `(l, …)` decoded from a calldata slice, which production treats before every pass. -/
  tupleAssignSlice : ∀ ls view rest,
    Always C p (.tupleAssign ls (.call "#sliceDecode" (view :: rest)))
  /-- A lowered loop whose condition or a clause is not `quiet`. -/
  loopLoud : ∀ a c ss, Loud C p (.loop a c ss)

variable {C p}

/-- No field asks for more than the conclusion of `selected`: each is an instance of it. -/
theorem OpenFamilies.of_selected (h : StmtSelectedDecreases C p) : OpenFamilies C p := by
  have all (s) : Always C p s := h s
  constructor <;> intros <;>
    with_reducible first | exact all _ | exact all _ _ _ _ | exact fun _ _ _ _ => all _ _ _ _

/-- Split an entry at `LoudAt`: the open field, or the landed theorem at `quiet` expressions. -/
private theorem quiet_or_loud {s : RawStmt} {sc st memo}
    (loud : LoudAt C sc st.1 s → StmtSelectedDecreasesAt C p s sc st memo)
    (landed : (∀ s', Prepared C sc st.1 s s' → ∀ e ∈ quietOwn s', quiet e = true) →
      StmtSelectedDecreasesAt C p s sc st memo) : StmtSelectedDecreasesAt C p s sc st memo :=
  (Classical.em (LoudAt C sc st.1 s)).elim loud fun calm =>
    landed fun s' prep e he => (Bool.eq_false_or_eq_true _).resolve_right fun h =>
      calm ⟨s', prep, e, he, h⟩

/-- Call statements, split by callee and, at `push` and `transfer`, by argument count. -/
theorem call {R : RawExpr → RawExpr → Prop} (rest : OpenFamilies C p)
    (value : TransferBounds C p) (push : ReceiverPushBounds C R p)
    (outputs : OutputsWithin R (knotWith (ElabV3.weightedRank C p) C))
    (f : RawExpr) (args : List RawExpr) : Always C p (.call f args) := by
  by_cases named : ∃ g, f = .name g
  · obtain ⟨g, rfl⟩ := named; exact rest.callName g args
  by_cases member : ∃ b m, f = .field b m
  · obtain ⟨b, m, rfl⟩ := member
    by_cases isPush : m = "push"
    · subst isPush
      match args with
      | [] => exact rest.pushEmpty b
      | a :: a' :: args => exact rest.pushMany b a a' args
      | [a] =>
        by_cases receiver : ∃ g as, b = .call g as
        · obtain ⟨g, as, rfl⟩ := receiver
          exact ReceiverPushDecreases.receiverPush push outputs g as a
        · exact rest.pushValue b a fun g as same => receiver ⟨g, as, same⟩
    by_cases isPop : m = "pop"
    · subst isPop; exact rest.pop b args
    by_cases isTransfer : m = "transfer"
    · subst isTransfer
      by_cases one : ∃ a, args = [a]
      · obtain ⟨a, rfl⟩ := one
        exact fun sc st memo => quiet_or_loud (rest.transferLoud b a sc st memo) fun calm =>
          StmtDecreases.transfer b a sc st memo fun b' a' prep e he =>
            have still := calm _ prep e (by simpa [quietOwn] using he)
            ⟨still, value b a b' a' _ sc prep e he still⟩
      · exact rest.transferOther b args fun a same => one ⟨a, same⟩
    exact rest.callMember b m args isPush isPop isTransfer
  exact rest.callValue f args (fun g same => named ⟨g, same⟩) fun b m same => member ⟨b, m, same⟩

/-- **The Stmt arm's assumption, by cases on the statement**: from the bounds of the landed
families and one hypothesis per open family. `R` relates an expression to what hoisting may
return for it, as in `TryBounds` and `ReceiverPushBounds`. -/
theorem selected {R : RawExpr → RawExpr → Prop} (bounds : StmtBounds C p)
    (value : TransferBounds C p)
    (attempt : ∀ e g args rets ok err code pnc other sc,
      TryBounds C R p e g args rets ok err code pnc other sc
        (p (.stmt (.tryCall e g args rets ok err code pnc other)) sc))
    (push : ReceiverPushBounds C R p)
    (outputs : OutputsWithin R (knotWith (ElabV3.weightedRank C p) C))
    (rest : OpenFamilies C p) : StmtSelectedDecreases C p := by
  intro s
  show Always C p s
  cases s with
  | assign l r => exact rest.assign l r
  | decl T x e => cases e with
    | none => exact StmtDecreases.decl T x
    | some e => exact rest.declInit T x e
  | declStorage T x e => cases e with
    | none => exact StmtDecreases.declStorage T x
    | some e => exact rest.declStorageInit T x e
  | declMemory T x e => cases e with
    | none => exact StmtDecreases.declMemory T x
    | some e =>
      by_cases slice : T = .named "#sliceBase"
      · subst slice; exact rest.sliceBase x e
      · exact rest.declMemoryInit T x e slice
  | delete e =>
    exact fun sc st memo => quiet_or_loud (rest.deleteLoud e sc st memo) fun calm =>
      StmtDecreases.delete bounds e sc st memo fun e' prep =>
        calm _ prep e' (by simp [quietOwn, RawStmt.exprs])
  | opAssign op l r =>
    cases compound : op.hasCompoundAssign with
    | false => exact rest.opAssignOther op l r compound
    | true =>
      exact fun sc st memo => quiet_or_loud (rest.opAssignLoud op l r compound sc st memo) fun calm =>
        StmtDecreases.opAssign bounds op l r sc st memo compound fun l' r' prep =>
          ⟨calm _ prep l' (by simp [quietOwn, RawStmt.exprs]),
            calm _ prep r' (by simp [quietOwn, RawStmt.exprs])⟩
  | incDec op e =>
    exact fun sc st memo => quiet_or_loud (rest.incDecLoud op e sc st memo) fun calm =>
      StmtDecreases.incDec bounds op e sc st memo fun e' prep =>
        calm _ prep e' (by simp [quietOwn, RawStmt.exprs])
  | pushOpAssign op b r =>
    intro sc st memo
    cases mode : sc.unchecked with
    | true => exact rest.pushOpAssignWrapping op b r sc st memo mode
    | false =>
      exact quiet_or_loud (rest.pushOpAssignLoud op b r sc st memo mode) fun calm =>
        StmtDecreases.pushOpAssign bounds op b r sc st memo mode fun b' r' prep e he =>
          calm _ prep e (by simpa [quietOwn, RawStmt.exprs] using he)
  | pushIncDec op b =>
    intro sc st memo
    cases mode : sc.unchecked with
    | true => exact rest.pushIncDecWrapping op b sc st memo mode
    | false =>
      exact quiet_or_loud (rest.pushIncDecLoud op b sc st memo mode) fun calm =>
        StmtDecreases.pushIncDec bounds op b sc st memo mode fun b' prep =>
          calm _ prep b' (by simp [quietOwn, RawStmt.exprs])
  | call f args => exact call rest value push outputs f args
  | assignIncDec x op e =>
    exact fun sc st memo => quiet_or_loud (rest.assignIncDecLoud x op e sc st memo) fun calm =>
      StmtDecreases.assignIncDec bounds x op e sc st memo fun x' e' prep =>
        calm _ prep e' (by simp [quietOwn])
  | assignPush l b =>
    exact fun sc st memo => quiet_or_loud (rest.assignPushLoud l b sc st memo) fun calm =>
      StmtDecreases.assignPush bounds l b sc st memo fun l' b' prep e he =>
        calm _ prep e (by simpa [quietOwn, RawStmt.exprs] using he)
  | declStoragePush T x b =>
    exact fun sc st memo => quiet_or_loud (rest.declStoragePushLoud T x b sc st memo) fun calm =>
      StmtDecreases.declStoragePush bounds T x b sc st memo fun b' prep =>
        calm _ prep b' (by simp [quietOwn, RawStmt.exprs])
  | declPush T x b =>
    exact fun sc st memo => quiet_or_loud (rest.declPushLoud T x b sc st memo) fun calm =>
      StmtDecreases.declPush bounds T x b sc st memo fun b' prep =>
        calm _ prep b' (by simp [quietOwn, RawStmt.exprs])
  | ite c t e =>
    exact fun sc st memo => quiet_or_loud (rest.iteLoud c t e sc st memo) fun calm =>
      StmtDecreases.conditional bounds c t e sc st memo fun c' prep =>
        calm _ prep c' (by simp [quietOwn, RawStmt.exprs])
  | require c =>
    exact fun sc st memo => quiet_or_loud (rest.requireLoud c sc st memo) fun calm =>
      StmtDecreases.require bounds c sc st memo fun c' prep =>
        calm _ prep c' (by simp [quietOwn, RawStmt.exprs])
  | assert c =>
    exact fun sc st memo => quiet_or_loud (rest.assertLoud c sc st memo) fun calm =>
      StmtDecreases.assert bounds c sc st memo fun c' prep =>
        calm _ prep c' (by simp [quietOwn, RawStmt.exprs])
  | revert => exact StmtDecreases.inertStmt _ rfl
  | revertMsg m => exact StmtDecreases.inertStmt _ rfl
  | requireMsg c m =>
    exact fun sc st memo => quiet_or_loud (rest.requireMsgLoud c m sc st memo) fun calm =>
      StmtDecreases.requireMsg bounds c m sc st memo fun c' prep =>
        calm _ prep c' (by simp [quietOwn, RawStmt.exprs])
  | revertReason m =>
    exact fun sc st memo => (Classical.em _).elim (rest.revertReasonComputed m sc st memo) fun known =>
      StmtDecreases.revertReason m sc st memo fun m' prep =>
        (Bool.eq_false_or_eq_true _).resolve_right fun h => known ⟨m', prep, h⟩
  | requireReason c m =>
    exact fun sc st memo => (Classical.em _).elim (rest.requireReasonOther c m sc st memo) fun known =>
      StmtDecreases.requireReason bounds c m sc st memo fun c' m' prep =>
        ⟨(Bool.eq_false_or_eq_true _).resolve_right fun h => known ⟨c', m', prep, .inl h⟩,
          (Bool.eq_false_or_eq_true _).resolve_right fun h => known ⟨c', m', prep, .inr h⟩⟩
  | revertRaw d => exact rest.revertRaw d
  | revertErr e args => exact rest.revertErr e args
  | requireErr c e args => exact rest.requireErr c e args
  | assumeFalse => exact StmtDecreases.inertStmt _ rfl
  | ret e => cases e with
    | none => exact StmtDecreases.inertStmt _ rfl
    | some e => exact StmtDecreases.returned e
  | eval args =>
    exact fun sc st memo => quiet_or_loud (rest.evalLoud args sc st memo) fun calm =>
      StmtDecreases.discarded bounds args sc st memo fun args' prep a ha =>
        calm _ prep a (by simpa [quietOwn, RawStmt.exprs] using ha)
  | unchecked ss => exact StmtDecreases.unchecked bounds ss
  | checked o ss => exact StmtDecreases.checked bounds o ss
  | tryCall e g args rets ok err code pnc other =>
    exact fun sc st memo => TryDecreases.tryCall
      (attempt e g args rets ok err code pnc other sc) outputs st memo
  | send T x r a full => cases full with
    | false =>
      exact fun sc st memo => quiet_or_loud (rest.sendLoud T x r a sc st memo) fun calm =>
        StmtDecreases.send bounds T x r a sc st memo fun x' r' a' prep =>
          ⟨calm _ prep r' (by simp [quietOwn]), calm _ prep a' (by simp [quietOwn])⟩
    | true => exact rest.sendAllGas T x r a
  | tupleDecl vs e =>
    by_cases slice : ∃ view more, e = .call "#sliceDecode" (view :: more)
    · obtain ⟨view, more, rfl⟩ := slice; exact rest.tupleDeclSlice vs view more
    · exact rest.tupleDecl vs e fun view more same => slice ⟨view, more, same⟩
  | tupleAssign ls e =>
    by_cases slice : ∃ view more, e = .call "#sliceDecode" (view :: more)
    · obtain ⟨view, more, rfl⟩ := slice; exact rest.tupleAssignSlice ls view more
    · exact rest.tupleAssign ls e fun view more same => slice ⟨view, more, same⟩
  | block ss => exact StmtDecreases.block bounds ss
  | whileLoop a c ss => exact fun sc st memo => StmtDecreases.loop bounds _ sc st memo rfl
  | forLoop a i c u ss => exact fun sc st memo => StmtDecreases.loop bounds _ sc st memo rfl
  | doWhile a ss c => exact fun sc st memo => StmtDecreases.loop bounds _ sc st memo rfl
  | brk => exact StmtDecreases.inertStmt _ rfl
  | cont => exact StmtDecreases.inertStmt _ rfl
  | loop a c ss =>
    exact fun sc st memo => quiet_or_loud (rest.loopLoud a c ss sc st memo) fun calm =>
      StmtDecreases.loweredLoop bounds a c ss sc st memo fun _ _ prep => calm _ prep
  | hole => exact StmtDecreases.inertStmt _ rfl

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementCases.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms selected

end Solidity.ElabKnotLaws.RankClosed.StatementCases
