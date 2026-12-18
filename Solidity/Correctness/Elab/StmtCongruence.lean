import Solidity.Correctness.Elab.Congruence

/-! Run-level callback agreement for statement arms. -/
namespace Solidity.ElabAgree
open Solidity Semantics
variable (C : Contract) [FreshNames]

omit [FreshNames] in
/-- Traversal accumulates captures in order, threading the output state of
one hoist into the next, including failures of either computation. -/
theorem hoistTraversal_agree (H K : RawExpr → ElabM (SProg C × RawExpr))
    (sc : ElabScope) (s : RawStmt)
    (h : ∀ e ∈ s.exprs, Agree sc (H e) (K e))
    (hs : ∀ T x r a b, s = .send (some T) x r a b → Agree sc (H x) (K x))
    (P : SProg C) :
    Agree sc
      ((s.mapExprsM fun e => do
        let (Q, e) ← H e
        modify (· ++ Q)
        pure e : StateT (SProg C) ElabM RawStmt).run P)
      ((s.mapExprsM fun e => do
        let (Q, e) ← K e
        modify (· ++ Q)
        pure e : StateT (SProg C) ElabM RawStmt).run P) := by
  apply mapExprsM_agree
  · intro e he acc
    simp only [StateT.run_bind, liftM, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
    apply agree_bind (h e he)
    intro out _
    cases out
    exact agree_refl _ _
  · intro T x r a b he acc
    simp only [StateT.run_bind, liftM, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
    apply agree_bind (hs T x r a b he)
    intro out _
    cases out
    exact agree_refl _ _

/-! ## The recursive invocations, argument by argument

The well-founded cut of the knot changes the five recursive fields only at
arguments that are not below its level, so it needs each arm's recursive
invocations by argument: a `Site`, described from the arm's input and, through
`Out`, from the successful outputs of the stages run before it. -/

/-- An invocation of one of the knot's five recursive fields. -/
inductive Site where
  | hoist (e : RawExpr) | hoistStmt (s : RawStmt) | stmtP (s : RawStmt) | stmt1 (s : RawStmt)
  | stmts (ss : List RawStmt)

/-- Two records run alike at the invocation, in the scope `sc`. -/
def Site.Agree (rc rc' : ElabRec C) (sc : ElabScope) : Site → Prop
  | .hoist e => ElabAgree.Agree sc (rc.hoist e) (rc'.hoist e)
  | .hoistStmt s => ElabAgree.Agree sc (rc.hoistStmt s) (rc'.hoistStmt s)
  | .stmtP s => ElabAgree.Agree sc (rc.elabStmtP s) (rc'.elabStmtP s)
  | .stmt1 s => ElabAgree.Agree sc (rc.elabStmt1 s) (rc'.elabStmt1 s)
  | .stmts ss => ElabAgree.Agree sc (rc.elabStmtsP ss) (rc'.elabStmtsP ss)

/-- The measure of an invocation. -/
def Site.level {α : Type} (μ : ElabMeasure α) (sc : ElabScope) : Site → α
  | .hoist e => μ.hoist e sc
  | .hoistStmt s => μ.hoistStmt s sc
  | .stmtP s => μ.elabStmtP s sc
  | .stmt1 s => μ.elabStmt1 s sc
  | .stmts ss => μ.elabStmtsP ss sc

omit [FreshNames] in
/-- **The cut is its record below its level**: at an invocation whose measure
is below `a`, `r` and `ElabMeasure.cut μ a r` run alike. -/
theorem Site.agree_cut {α : Type} [WellFoundedRelation α] (μ : ElabMeasure α) (a : α)
    (r : ElabRec C) (sc : ElabScope) (x : Site)
    (h : WellFoundedRelation.rel (x.level μ sc) a) : x.Agree C r (μ.cut a r) sc := by
  cases x <;> exact fun st m =>
    (congrFun (congrFun ((ElabMeasure.cutF_run ..).trans (if_pos h)) st) m).symm

/-- The expressions `hoistStmtWith` hoists at a statement besides its `exprs`:
the operand of an assigned `++`/`--`, a `new` array's length, a member call's
receiver, and the call or modular operation a call statement stands for. -/
def hoistInner : RawStmt → List RawExpr
  | .assign _ (.incDec _ e) | .assign _ (.newArr _ e) | .declMemory _ _ (some (.newArr _ e))
  | .call (.field e _) _ => [e]
  | .call (.name f) as => .call f as :: match as with
    | [a, b, k] => (ModOp.ofName? f).toList.map (.modular · a b k)
    | _ => []
  | _ => []

/-- **`hoistStmtWith`'s recursive invocations** at `s`: the hoister only at
members of the statement's expressions and `hoistInner` (not every arm hoists
each), and the block callback at the copy of a `require`'s hoisted reason,
under any name `x` and at any output of the hoister (also for a literal
reason, which the arm does not hoist). -/
inductive HoistStmtSite (rc : ElabRec C) (sc : ElabScope) (s : RawStmt) : Site → Prop
  | expr {e} : e ∈ s.exprs ++ hoistInner s → HoistStmtSite rc sc s (.hoist e)
  | reason {c m out} (x : String) : s = .requireReason c m → Out sc (rc.hoist m) out →
      HoistStmtSite rc sc s (.stmts [.declMemory (.named "string") x (some out.2)])

/-- The height component of a recursive statement-arm request. -/
def Site.height : Site → Nat
  | .hoist e => ElabCallHeight.height e
  | .hoistStmt s | .stmtP s | .stmt1 s => ElabV2.stmtHeight s
  | .stmts ss => ElabV2.listHeight ss

omit [FreshNames] in
private theorem hoistInner_height_le {s : RawStmt} {e : RawExpr} (he : e ∈ hoistInner s) :
    ElabCallHeight.height e ≤ ElabV2.stmtHeight s := by
  cases s
  case' assign _ r => cases r
  case' declMemory _ _ init => cases init <;> try cases ‹RawExpr›
  case' call f _ => cases f
  all_goals simp only [hoistInner, List.not_mem_nil, List.mem_singleton] at he
  all_goals try (subst e; simp only [ElabV2.stmtHeight, RawStmt.exprs, Option.toList,
    ElabCallHeight.height, ElabCallHeight.heights]; omega)
  case call.name =>
    rename_i args f
    rcases List.mem_cons.mp he with rfl | hm
    · exact Nat.le_max_right _ _
    · split at hm
      next a b k =>
        cases tag : ModOp.ofName? f <;> simp only [tag, Option.toList, List.map_nil,
          List.map_singleton, List.not_mem_nil, List.mem_singleton] at hm
        subst e
        have positive := ElabCallHeight.height_pos (.call f [])
        simp only [ElabV2.stmtHeight, ElabCallHeight.height, ElabCallHeight.heights] at positive ⊢
        omega
      next => cases hm

omit [FreshNames] in
/-- The hoist requests, including synthetic modular expressions, fit the
statement's height. For the generated reason declaration, use the height
bound of the already successful reason hoist in the same scope. -/
theorem HoistStmtSite.height_le (C : Contract) {rc : ElabRec C} {sc : ElabScope}
    {s : RawStmt} {site : Site} (h : HoistStmtSite C rc sc s site)
    (reasonHeight : ∀ m out, Out sc (rc.hoist m) out →
      ElabCallHeight.height out.2 ≤ ElabCallHeight.height m) :
    site.height ≤ ElabV2.stmtHeight s := by
  cases h with
  | expr he =>
    rcases List.mem_append.mp he with he | he
    · exact Nat.le_trans (ElabCallHeight.mem_height_le he) (ElabV2.exprs_le_stmtHeight s)
    · exact hoistInner_height_le he
  | reason x hs ho =>
    subst s
    have bound := reasonHeight _ _ ho
    simp only [Site.height, ElabV2.listHeight, ElabV2.stmtHeight, RawStmt.exprs, Option.toList,
      ElabCallHeight.heights]
    omega

local macro "site_mem" : tactic => `(tactic| first
  | exact List.mem_append_left _ (.head _) | exact List.mem_append_left _ (.tail _ (.head _))
  | exact List.mem_append_left _ (.tail _ (.tail _ (.head _)))
  | exact List.mem_append_right _ (.head _) | exact List.mem_append_right _ (.tail _ (.head _)))

/-- `hoistStmtWith_agree`, the recursive callbacks compared at
`HoistStmtSite` only. -/
theorem hoistStmtWith_agree_at (rc rc' : ElabRec C) (sc : ElabScope) (s : RawStmt)
    (h : ∀ x, HoistStmtSite C rc sc s x → x.Agree C rc rc' sc)
    (ht : ∀ e, Agree sc (rc.hoistTop e) (rc'.hoistTop e))
    (ha : ∀ l r, Agree sc (rc.hoistAssign l r) (rc'.hoistAssign l r))
    (has : ∀ as, Agree sc (rc.hoistArgs as) (rc'.hoistArgs as))
    (hc : ∀ f as, Agree sc (rc.hoistCallArgs f as) (rc'.hoistCallArgs f as)) :
    Agree sc (hoistStmtWith C rc s) (hoistStmtWith C rc' s) := by
  have hh : ∀ e, e ∈ s.exprs ++ hoistInner s → Agree sc (rc.hoist e) (rc'.hoist e) :=
    fun e he => h _ (.expr he)
  have hs : ∀ c m out x, s = .requireReason c m → Out sc (rc.hoist m) out →
      Agree sc (rc.elabStmtsP [.declMemory (.named "string") x (some out.2)])
        (rc'.elabStmtsP [.declMemory (.named "string") x (some out.2)]) :=
    fun _ _ _ x e ho => h _ (.reason x e ho)
  clear h
  cases s
  case' decl _ _ i | declStorage _ _ i | declMemory _ _ i => cases i <;> try cases ‹RawExpr›
  case' call f _ => cases f
  all_goals (unfold hoistStmtWith; show Agree sc _ _; agree_run)
  all_goals first
    | exact ht _
    | exact ha _ _
    | exact has _
    | exact hc _ _
    | (apply hh; site_mem)
    | exact hoistTraversal_agree C _ _ sc _ (fun e he => hh e (List.mem_append_left _ he))
        (fun _ _ _ _ _ he => by cases he) _
    | (apply eagerArgsWith_agree; intro a ha; exact hh a (List.mem_append_left _ ha))
    | exact hs _ _ _ _ rfl ‹_›
    | (cases ‹(_ : RawExpr) = _› <;> apply hh <;> site_mem)
    | (cases ‹Option RawTy› <;> apply hh <;> site_mem)
    | (cases ‹(_ : List RawExpr) = _›; apply hh; simp [hoistInner, *]; done)

/-- The statement a `#sliceDecode` tuple resumes as, with the view it opens. -/
def slicedDecode? : RawStmt → Option (RawExpr × (RawExpr → RawStmt))
  | .tupleAssign ts (.call "#sliceDecode" (view :: rest)) =>
    some (view, fun data => .tupleAssign ts (.call "abi.decode" (data :: rest)))
  | .tupleDecl ts (.call "#sliceDecode" (view :: rest)) =>
    some (view, fun data => .tupleDecl ts (.call "abi.decode" (data :: rest)))
  | _ => none

/-- **`elabStmtPWith`'s recursive invocations** at `s`.  The slice arms take
their expressions from `s` (the type `T` and the name `t` are not described),
and `elabStmt1` runs at what `hoistStmt` returned.  The statement `t` handed
to `hoistStmt` or lowered as a loop, and the blocks of `push` and `decode`,
are results of the arm's rewriting passes over `s` (`orderNamed`, `fnPure`,
`bytesStmt`, `narrowPure`), which this relation does not describe: they are
unconstrained, so `hoistStmt` and `elabStmtsP` are not argument-local here. -/
inductive StmtPSite (rc : ElabRec C) (sc : ElabScope) (s : RawStmt) : Site → Prop
  | sliceBase {x e} : s = .declMemory (.named "#sliceBase") x (some e) →
      StmtPSite rc sc s (.hoist e)
  | sliceDecl {x e out} (T : RawTy) : s = .declMemory (.named "#sliceBase") x (some e) →
      Out sc (rc.hoist e) out → StmtPSite rc sc s (.stmtP (.declMemory T x (some out.2)))
  | slicePre {val t out} : some val = slicedDecode? s →
      Out sc (ElabM.lift (inlineSliceOpen t val.1)) out → StmtPSite rc sc s (.stmts out.2)
  | sliceResume {val t out} : some val = slicedDecode? s →
      Out sc (ElabM.lift (inlineSliceOpen t val.1)) out → StmtPSite rc sc s
        (.stmtP (val.2 (.call sliceViewName [.name out.1.base, out.1.off, out.1.len])))
  | decode (d : RawExpr) (x : String) (rest : List RawStmt) :
      (sc.funs.all (·.1 != "abi.decode")) = true → StmtPSite rc sc s (.stmts
      ((if d.isSliceView then [] else [.declMemory (.named "bytes") x (some d)]) ++ rest))
  | push (pre : List RawStmt) (b v : RawExpr) : sc.unchecked = true →
      StmtPSite rc sc s (.stmts (pre ++ [.call (.field b "push") [v]]))
  | loops {t ss} : (t matches .whileLoop .. | .forLoop .. | .doWhile ..) = true →
      Out sc (lowerLoops none [t]) ss → StmtPSite rc sc s (.stmts ss)
  | hoistStmt (t : RawStmt) : StmtPSite rc sc s (.hoistStmt t)
  | stmt1 {t out} : Out sc (rc.hoistStmt t) out → StmtPSite rc sc s (.stmt1 out.2)

/-- `elabStmtPWith_agree`, the callbacks compared at `StmtPSite` only: the
rewritten statement goes to `hoistStmt`, and what that returns to `elabStmt1`. -/
theorem elabStmtPWith_agree_at (rc rc' : ElabRec C) (sc : ElabScope) (s : RawStmt)
    (h : ∀ x, StmtPSite C rc sc s x → x.Agree C rc rc' sc) :
    Agree sc (elabStmtPWith C rc s) (elabStmtPWith C rc' s) := by
  unfold elabStmtPWith
  agree_run
  all_goals first
    | exact h _ (.hoistStmt _)
    | exact h _ (.stmt1 ‹_›)
    | exact h _ (.loops ‹_› ‹_›)
    | exact h _ (.push _ _ _ ‹_›)
    | exact h _ (.decode _ _ _ ‹_›)
    | exact h _ (.slicePre ‹_› ‹_›)
    | exact h _ (.sliceResume ‹_› ‹_›)
    | exact h _ (.sliceBase ‹_›)
    | exact h _ (.sliceDecl _ ‹_› ‹_›)

/-- Hoisting preserves captures, rewritten syntax, errors and both states
when the callbacks agree at the scope of the statement. -/
theorem hoistStmtWith_agree (rc rc' : ElabRec C) (sc : ElabScope) (s : RawStmt)
    (hh : ∀ e, Agree sc (rc.hoist e) (rc'.hoist e))
    (ht : ∀ e, Agree sc (rc.hoistTop e) (rc'.hoistTop e))
    (ha : ∀ l r, Agree sc (rc.hoistAssign l r) (rc'.hoistAssign l r))
    (has : ∀ as, Agree sc (rc.hoistArgs as) (rc'.hoistArgs as))
    (hc : ∀ f as, Agree sc (rc.hoistCallArgs f as) (rc'.hoistCallArgs f as))
    (hs : ∀ ss, Agree sc (rc.elabStmtsP ss) (rc'.elabStmtsP ss)) :
    Agree sc (hoistStmtWith C rc s) (hoistStmtWith C rc' s) :=
  hoistStmtWith_agree_at C rc rc' sc s
    (fun x hx => by cases hx <;> first | exact hh _ | exact hs _) ht ha has hc

/-- Statement preprocessing agrees through rewriting and capture before
passing the resulting statement to its elaboration callback. -/
theorem elabStmtPWith_agree (rc rc' : ElabRec C) (sc : ElabScope) (s : RawStmt)
    (hh : ∀ e, Agree sc (rc.hoist e) (rc'.hoist e))
    (hp : ∀ s, Agree sc (rc.elabStmtP s) (rc'.elabStmtP s))
    (hhs : ∀ s, Agree sc (rc.hoistStmt s) (rc'.hoistStmt s))
    (hs : ∀ ss, Agree sc (rc.elabStmtsP ss) (rc'.elabStmtsP ss))
    (h1 : ∀ s, Agree sc (rc.elabStmt1 s) (rc'.elabStmt1 s)) :
    Agree sc (elabStmtPWith C rc s) (elabStmtPWith C rc' s) :=
  elabStmtPWith_agree_at C rc rc' sc s fun x hx => by
    cases hx <;> first | exact hh _ | exact hp _ | exact hhs _ | exact hs _ | exact h1 _

omit [FreshNames] in
/-- Loop annotations traverse their list in order at the current reader. -/
theorem agree_listMapM {α β : Type} (sc : ElabScope) (f g : α → ElabM β)
    (xs : List α) (h : ∀ a ∈ xs, Agree sc (f a) (g a)) :
    Agree sc (xs.mapM f) (xs.mapM g) := by
  induction xs with
  | nil => exact agree_refl _ _
  | cons a as ih =>
    simp only [List.mapM_cons]
    exact agree_bind (h a (by simp)) fun _ _ =>
      agree_bind (ih fun e he => h e (by simp [he])) fun _ _ => agree_refl _ _

omit [FreshNames] in
/-- An absent loop variant invokes no callback. -/
theorem agree_optionMapM {α β : Type} (sc : ElabScope) (f g : α → ElabM β)
    (x : Option α) (h : ∀ a ∈ x, Agree sc (f a) (g a)) :
    Agree sc (x.mapM f) (x.mapM g) := by
  cases x with
  | none => exact agree_refl _ _
  | some a =>
    simp only [Option.mapM, ← bind_pure_comp]
    exact agree_bind (h a rfl) fun _ _ => agree_refl _ _

/-- **`elabStmt1With`'s recursive invocations** at `s`: the statement an
operator assignment, a `require` or a loop is rewritten to, a custom error's
arguments, a tuple's declarations and a `try`'s success and panic clauses.
The statements `pre` put before the success clause are not described, and
`opAssign` also holds where the wrapped right-hand side is a call. -/
inductive Stmt1Site (sc : ElabScope) (s : RawStmt) : Site → Prop
  | opAssign {op l r Γ₀ Γ e} : s = .opAssign op l r →
      wrapsOpAssign C sc.unchecked Γ₀ op l = true → Out sc ctx Γ₀ → Out sc ctx Γ →
      Out sc (ElabM.lift (narrowWrapNode C sc.unchecked Γ (.binop op l r))) e →
      Stmt1Site sc s (.stmt1 (.assign l e))
  | opAssignP {op l r Γ₀ Γ e} : s = .opAssign op l r →
      wrapsOpAssign C sc.unchecked Γ₀ op l = true → Out sc ctx Γ₀ → Out sc ctx Γ →
      Out sc (ElabM.lift (narrowWrapNode C sc.unchecked Γ (.binop op l r))) e →
      (e matches .call ..) = true →
      Stmt1Site sc s (.stmtP (.assign l e))
  | requireReason {c m} : s = .requireReason c m →
      Stmt1Site sc s (.stmt1 (.ite c [] [.revertReason m]))
  | requireData {c m} : s = .requireMsg c m → (sc.selfFrame || sc.retainFailureData) = true →
      Stmt1Site sc s (.stmt1 (.ite c [] [.revertMsg m]))
  | require {c m} : s = .requireMsg c m → ¬(sc.selfFrame || sc.retainFailureData) = true →
      Stmt1Site sc s (.stmt1 (.require c))
  | requireErr {c e as} : s = .requireErr c e as → Stmt1Site sc s (.stmt1 (.requireWith c as))
  | revertErr {e as a} : s = .revertErr e as → a ∈ as → Stmt1Site sc s (.hoist a)
  | loop {ss} : (s matches .whileLoop .. | .forLoop .. | .doWhile ..) = true →
      Out sc (lowerLoops none [s]) ss → Stmt1Site sc s (.stmts ss)
  | tupleDecl {vs rhs} : s = .tupleDecl vs rhs →
      Stmt1Site sc s (.stmts (vs.filterMap fun v => v.map fun (T, x) => .decl T x none))
  | tryOk {e g as rets ok err code pnc other} (pre : List RawStmt) :
      s = .tryCall e g as rets ok err code pnc other → Stmt1Site sc s (.stmts (pre ++ ok))
  | tryPanic {e g as rets ok err code pnc other} :
      s = .tryCall e g as rets ok err code pnc other → (RawStmt.catchBinder? pnc).1 = none →
      Stmt1Site sc s (.stmts (RawStmt.catchBinder? pnc).2)

/-- `elabStmt1With_agree`, the recursive callbacks compared at `Stmt1Site`
only; the other callbacks as there, at the original reader and at the two
reader updates of checked and unchecked blocks. -/
theorem elabStmt1With_agree_at (rc rc' : ElabRec C) (sc : ElabScope) (s : RawStmt)
    (h : ∀ x, Stmt1Site C sc s x → x.Agree C rc rc' sc)
    (h_abiMemBytes : ∀ e, Agree sc (rc.abiMemBytes e) (rc'.abiMemBytes e))
    (h_abiEncode : ∀ std strs as marks sel, Agree sc (rc.abiEncode std strs as marks sel) (rc'.abiEncode std strs as marks sel))
    (h_elabCall : ∀ f as res w b, Agree sc (rc.elabCall f as res w b) (rc'.elabCall f as res w b))
    (h_elabMemCall : ∀ f as R bind, Agree sc (rc.elabMemCall f as R bind) (rc'.elabMemCall f as R bind))
    (h_elabStorageCall : ∀ f as R bind, Agree sc (rc.elabStorageCall f as R bind) (rc'.elabStorageCall f as R bind))
    (h_elabCallReceiver : ∀ f as op, Agree sc (rc.elabCallReceiver f as op) (rc'.elabCallReceiver f as op))
    (h_elabCallReceiverPush : ∀ f as a, Agree sc (rc.elabCallReceiverPush f as a) (rc'.elabCallReceiverPush f as a))
    (h_elabValueCall : ∀ Γ ix n e a, Agree sc (rc.elabValueCall Γ ix n e a) (rc'.elabValueCall Γ ix n e a))
    (h_elabCtor : ∀ as, Agree sc (rc.elabCtor as) (rc'.elabCtor as))
    (h_loopExpr : ∀ Γ p e what, Agree sc (rc.loopExpr Γ p e what) (rc'.loopExpr Γ p e what))
    (h_loopQ : ∀ Γ inv, Agree sc (rc.loopQ Γ inv) (rc'.loopQ Γ inv))
    (h_elabScope : ∀ Γ ss, Agree sc (rc.elabScope Γ ss) (rc'.elabScope Γ ss))
    (h_elabTuple : ∀ ts rhs direct, Agree sc (rc.elabTuple ts rhs direct) (rc'.elabTuple ts rhs direct))
    (h_self : ∀ g (Γ : NCtx) as ρ,
      Agree sc (rc.trySelfBody g (Γ := Γ) as ρ) (rc'.trySelfBody g (Γ := Γ) as ρ))
    (h_branch : ∀ ss, Agree sc (rc.elabBranch ss) (rc'.elabBranch ss))
    (h_unchecked : ∀ ss, Agree {sc with unchecked := true}
      (rc.elabBranch ss) (rc'.elabBranch ss))
    (h_checked : ∀ o ss, Agree {sc with overflow := some o}
      (rc.elabBranch ss) (rc'.elabBranch ss)) :
    Agree sc (elabStmt1With C rc s) (elabStmt1With C rc' s) := by
  cases s <;> unfold elabStmt1With <;> agree_run
  all_goals first
    | exact agree_refl _ _
    | (apply agree_listMapM; intro a ha; first | exact h_loopQ _ _ | exact h_loopExpr _ _ _ _)
    | (apply agree_optionMapM; intro a ha; exact h_loopExpr _ _ _ _)
    | exact h_abiMemBytes _
    | exact h_abiEncode _ _ _ _ _
    | exact h_elabCall _ _ _ _ _
    | exact h_elabMemCall _ _ _ _
    | exact h_elabStorageCall _ _ _ _
    | exact h_elabCallReceiver _ _ _
    | exact h_elabCallReceiverPush _ _ _
    | exact h_elabValueCall _ _ _ _ _
    | exact h_elabCtor _
    | exact h_loopExpr _ _ _ _
    | exact h_loopQ _ _
    | exact h_elabScope _ _
    | exact h_elabTuple _ _ _
    | exact h_self _ _ _ _
    | exact h_branch _
    | exact h_unchecked _
    | exact h_checked _ _
    | contradiction
    | exact h _ (.requireReason rfl)
    | exact h _ (.requireErr rfl)
    | exact h _ (.tupleDecl rfl)
    | exact h _ (.tryOk _ rfl)
    | exact h _ (.tryPanic rfl ‹_›)
    | exact h _ (.loop rfl ‹_›)
    | exact h _ (.requireData rfl ‹_›)
    | exact h _ (.require rfl ‹_›)
    | exact h _ (.opAssign rfl ‹_› ‹_› ‹_› ‹_›)
    | exact h _ (.opAssignP rfl ‹_› ‹_› ‹_› ‹_› ‹_›)
    | (apply eagerArgsWith_agree; intro a ha; exact h _ (.revertErr rfl ha))

/-- Elaboration agrees at the original reader and at the two reader updates
used for checked and unchecked blocks. State restoration, abrupt control,
loop annotations, and errors are included in the run equality. -/
theorem elabStmt1With_agree (rc rc' : ElabRec C) (sc : ElabScope) (s : RawStmt)
    (h_hoist : ∀ e, Agree sc (rc.hoist e) (rc'.hoist e))
    (h_abiMemBytes : ∀ e, Agree sc (rc.abiMemBytes e) (rc'.abiMemBytes e))
    (h_abiEncode : ∀ std strs as marks sel, Agree sc (rc.abiEncode std strs as marks sel) (rc'.abiEncode std strs as marks sel))
    (h_elabCall : ∀ f as res w b, Agree sc (rc.elabCall f as res w b) (rc'.elabCall f as res w b))
    (h_elabMemCall : ∀ f as R bind, Agree sc (rc.elabMemCall f as R bind) (rc'.elabMemCall f as R bind))
    (h_elabStorageCall : ∀ f as R bind, Agree sc (rc.elabStorageCall f as R bind) (rc'.elabStorageCall f as R bind))
    (h_elabCallReceiver : ∀ f as op, Agree sc (rc.elabCallReceiver f as op) (rc'.elabCallReceiver f as op))
    (h_elabCallReceiverPush : ∀ f as a, Agree sc (rc.elabCallReceiverPush f as a) (rc'.elabCallReceiverPush f as a))
    (h_elabValueCall : ∀ Γ ix n e a, Agree sc (rc.elabValueCall Γ ix n e a) (rc'.elabValueCall Γ ix n e a))
    (h_elabCtor : ∀ as, Agree sc (rc.elabCtor as) (rc'.elabCtor as))
    (h_elabStmtP : ∀ s, Agree sc (rc.elabStmtP s) (rc'.elabStmtP s))
    (h_elabStmt1 : ∀ s, Agree sc (rc.elabStmt1 s) (rc'.elabStmt1 s))
    (h_loopExpr : ∀ Γ p e what, Agree sc (rc.loopExpr Γ p e what) (rc'.loopExpr Γ p e what))
    (h_loopQ : ∀ Γ inv, Agree sc (rc.loopQ Γ inv) (rc'.loopQ Γ inv))
    (h_elabStmtsP : ∀ ss, Agree sc (rc.elabStmtsP ss) (rc'.elabStmtsP ss))
    (h_elabScope : ∀ Γ ss, Agree sc (rc.elabScope Γ ss) (rc'.elabScope Γ ss))
    (h_elabTuple : ∀ ts rhs direct, Agree sc (rc.elabTuple ts rhs direct) (rc'.elabTuple ts rhs direct))
    (h_self : ∀ g (Γ : NCtx) as ρ,
      Agree sc (rc.trySelfBody g (Γ := Γ) as ρ) (rc'.trySelfBody g (Γ := Γ) as ρ))
    (h_branch : ∀ ss, Agree sc (rc.elabBranch ss) (rc'.elabBranch ss))
    (h_unchecked : ∀ ss, Agree {sc with unchecked := true}
      (rc.elabBranch ss) (rc'.elabBranch ss))
    (h_checked : ∀ o ss, Agree {sc with overflow := some o}
      (rc.elabBranch ss) (rc'.elabBranch ss)) :
    Agree sc (elabStmt1With C rc s) (elabStmt1With C rc' s) :=
  elabStmt1With_agree_at C rc rc' sc s
    (fun x hx => by
      cases hx <;>
        first | exact h_hoist _ | exact h_elabStmtP _ | exact h_elabStmt1 _ | exact h_elabStmtsP _)
    h_abiMemBytes h_abiEncode h_elabCall h_elabMemCall h_elabStorageCall h_elabCallReceiver
    h_elabCallReceiverPush h_elabValueCall h_elabCtor h_loopExpr h_loopQ h_elabScope h_elabTuple
    h_self h_branch h_unchecked h_checked

end Solidity.ElabAgree
