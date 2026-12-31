import Solidity.Automation.Certificate.TrackedSound
import Solidity.Calculus.ProveChunked

/-!
# Certifying a long walk, segment by segment

`#certify_walk name (steps := n) (segments := s) : goal` runs the strategy in
compiled code, which writes the certificate down (`Propose.walk`), and has the
kernel check it `n` entries at a time (`Certificate.segment`).  Each sequent a
segment leaves is a definition `name.s‹i›` whose context is the one the segment
started from and what it added (`name.H‹i›`), so a segment's statement holds
the segment alone.  The goal is `⊢ φ`, or what an
earlier command left.  Where the walk ends within `s` segments the theorem is
`name : goal`; else it is `name : nameGoal → goal`, `nameGoal` the one sequent
left, which a later module goes on from.

Nothing here is trusted: compiled code, run by Lean's `run_cmd`, only
suggests.  A certificate the kernel does not accept, a walk no rule or closer
goes on with, and one left open in more than one sequent are errors.  Each definition and each segment's
check run under the ordinary heartbeat limit, counted anew; the compiled search
heeds none, and `n` and `s` bound it.
-/

namespace Solidity.Automation.Certificate

open Solidity Decide Seq Lean Meta Elab

variable {C : Contract}

deriving instance Lean.ToExpr for RuleName
deriving instance Lean.ToExpr for Witness
deriving instance Lean.ToExpr for TEntry
deriving instance Lean.ToExpr for IntOp

namespace Propose

/-- The strategy's walk of the sequent as certificate entries, within the
budget the state holds; `stop` where it is spent or no rule applies. -/
partial def walk (R : RuleSet) {Γ : Ctx} (H : Hyps C [] Γ) (ρ : Track C Γ) (k : Nat)
    (φ : Fml C Γ) : StateM Nat (List TEntry) := do
  let b ← get
  if b == 0 then return [.stop]
  set (b - 1)
  let one (r : RuleName) (x : StateM Nat (List TEntry)) : StateM Nat (List TEntry) :=
    return .rule r :: (← x)
  let leaf (_ : Unit) : List TEntry :=
    if ρ.lands && ρ.closedAt φ then [.here]
    else if Witness.scoped.decide H φ then [.leaf .scoped] else [.stop]
  match φ with
  | .tt => return if H.boxOnly then [.rule .closeTrue] else leaf ()
  | .and ψ χ =>
    if φ.modalFree then return leaf ()
    return .rule .andIntro :: (← walk R H ρ k ψ) ++ (← walk R H ρ k χ)
  | .imp a ψ => one .intro <| walk R (H.pre a) (ρ.pre a) (max k a.maxIdx) ψ
  | .upd m U ψ => one .updIntro <| walk R (H.upd m U) (ρ.upd m U) (max k U.maxIdx) ψ
  | .all x p ψ => one .allIntro <| walk R (H.all x p) (ρ.all p) (max k x.idx) ψ
  | .bind m x t ψ => one .bindIntro <| walk R (H.bind m x t) (ρ.bind t) (max k x.idx) ψ
  | .modal m .nil κ ψ => one .empty <| walk R H ρ k (κ.exit m ψ)
  | .modal m (.cons s ω) κ ψ =>
    match s.stepIn R (freshK k (.modal m (.cons s ω) κ ψ)) m with
    | some (.update U) =>
      one .update <| walk R (H.upd m U) (ρ.upd m U) (max k U.maxIdx) (.modalK m ω κ ψ)
    | some (.updates U V) =>
      one .updates <| walk R ((H.upd m U).upd m V) ((ρ.upd m U).upd m V)
        (max (max k U.maxIdx) V.maxIdx) (.modalK m ω κ ψ)
    | some (.unfold P e) =>
      one .unfold <| walk R H ρ k (.modal m P (.pop .capture e (.seq ω κ)) ψ)
    | some (.bind x t P) =>
      one .bind <| walk R (H.bind m x t) (ρ.bind t) (max k x.idx) (.modal m P (.seq ω κ) ψ)
    | some (.inline P e) => one .inline <| walk R H ρ k (.modal m P (.drop e (.seq ω κ)) ψ)
    | some (.done bo) => one .done <| walk R H ρ k (if bo then .tt else .ff)
    | some (.split bk c c' P Q) =>
      let thn := walk R (H.pre c) (ρ.pre c) (max k c.maxIdx)
        (.modalK m P (.pop bk P.ext (.seq ω κ)) ψ)
      let els := walk R (H.pre c') (ρ.pre c') (max k c'.maxIdx)
        (.modalK m Q (.pop bk Q.ext (.seq ω κ)) ψ)
      if ρ.closedAt (.imp c .ff) then return .live false :: (← els)
      if ρ.closedAt (.imp c' .ff) then return .live true :: (← thn)
      return .rule .split :: (← thn) ++ (← els)
    | some (.check c) =>
      let rest := walk R (H.pre c) (ρ.pre c) (max k c.maxIdx) (.modalK m ω κ ψ)
      if ρ.closedAt c then return .holds :: (← rest)
      return .rule .check :: (← rest) ++ (← walk R H ρ k c)
    | _ => return [.stop]
  | _ => return leaf ()

end Propose

/-! ## Quoting a sequent -/

namespace TSeq

/-- What each position is bound to, quoted. -/
def qLoc : (Γ : Ctx) → BEnv C Γ → QM Expr
  | [], _ => return Lean.mkConst ``Unit.unit
  | t :: Γ, e => do
    let ty := Lean.mkApp2 (Lean.mkConst ``LTm) (← Quote.contract) (toExpr t.bs)
    let b ← match e.1 with
      | some b => pure (Lean.mkApp2 (Lean.mkConst ``Option.some [0]) ty (← b.quote))
      | none => pure (Lean.mkApp (Lean.mkConst ``Option.none [0]) ty)
    return mkAppN (Lean.mkConst ``Prod.mk [0, 0])
      #[Lean.mkApp (Lean.mkConst ``Option [0]) ty,
        Lean.mkApp2 (Lean.mkConst ``BEnv) (← Quote.contract) (← Quote.qCtx Γ), b, ← qLoc Γ e.2]

/-- A ledger write, quoted. -/
def qNetW : NetW C → QM Expr
  | .op r o a => do
    return mkAppN (Lean.mkConst ``NetW.op) #[← Quote.contract, ← r.quote, toExpr o, ← a.quote]
  | .pay r a => do return mkAppN (Lean.mkConst ``NetW.pay) #[← Quote.contract, ← r.quote, ← a.quote]
  | .mt r a => do return mkAppN (Lean.mkConst ``NetW.mt) #[← Quote.contract, ← r.quote, ← a.quote]

/-- The tracked state, quoted. -/
def qTrack (Γ : Ctx) (ρ : Track C Γ) : QM Expr := do
  let c ← Quote.contract
  let ty := Lean.mkApp2 (Lean.mkConst ``Tracked) c (← Quote.qCtx Γ)
  match ρ with
  | none => return Lean.mkApp (Lean.mkConst ``Option.none [0]) ty
  | some ⟨ρ, l⟩ =>
    let nty := Lean.mkApp (Lean.mkConst ``NetW) c
    let mut net := Lean.mkApp (Lean.mkConst ``List.nil [0]) nty
    for w in ρ.netW.reverse do
      net := Lean.mkApp3 (Lean.mkConst ``List.cons [0]) nty (← qNetW w) net
    return Lean.mkApp2 (Lean.mkConst ``Option.some [0]) ty <|
      Lean.mkApp4 (Lean.mkConst ``Tracked.mk) c (← Quote.qCtx Γ) (mkAppN (Lean.mkConst ``SymS.mk)
        #[c, ← Quote.qCtx Γ, ← qLoc Γ ρ.loc, ← ρ.stor.quote, ← ρ.mem.quote, ← ρ.bal.quote,
          toExpr ρ.next, net]) (toExpr l)

end TSeq

/-- How many entries a context has. -/
def len {Γ₀ : Ctx} : {Γ : Ctx} → Hyps C Γ₀ Γ → Nat
  | _, .nil => 0
  | _, .pre H _ | _, .upd H _ _ | _, .havoc H | _, .all H _ _ | _, .bind H _ _ _ | _, .anon H _
  | _, .allocAll H _ _ | _, .grow H => len H + 1

/-- The quoted context `H` with all but its last `n` entries replaced by
`base`. -/
partial def onto (base : Expr) (n : Nat) (H : Expr) : Expr :=
  if n == 0 then base else
    let i := if H.isAppOf ``Hyps.upd then 4 else 3
    mkAppN H.getAppFn (H.getAppArgs.modify i (onto base (n - 1)))

/-- The constant of the context of sequent `i` of the walk `pre`. -/
def contextName (pre : Lean.Name) (i : Nat) : Lean.Name :=
  pre ++ Lean.Name.mkSimple s!"H{i}"

/-- One sequent between two segments, quoted: its scope, its context onto
the one its segment starts from, and the rest of it for the context `h`. -/
structure Node where
  scope : Expr
  hyps : Expr
  seq : Expr → Expr
  deriving Inhabited

/-- One segment: the sequent it starts from, its certificate and how many
entries that has, and the sequents it leaves. -/
structure Seg where
  src : Nat
  cert : Expr
  size : Nat
  leaves : List (Nat × Node)
  deriving Inhabited

/-- `max` segments of `steps` entries from the sequents `todo`, each with its
number, the first one first; and the numbers of those still open. `name i` is
the constant of the context of sequent `i`. -/
partial def segments (R : RuleSet) (c : Expr) (name : Nat → Lean.Name) (steps : Nat)
    (max next : Nat) (todo : List (Nat × TSeq C)) (acc : List Seg := []) :
    Except String (List Seg × List Nat) := do
  match max, todo with
  | 0, _ | _, [] =>
    for (i, s) in todo do
      if ((Propose.walk R s.H s.ρ s.k s.φ).run' 1).run == [.stop] then
        throw s!"no rule or closer applies to sequent {i} of the walk"
    return (acc.reverse, todo.map (·.1))
  | max + 1, (i, s) :: todo =>
    let cs := ((Propose.walk R s.H s.ρ s.k s.φ).run' steps).run
    if cs == [.stop] then throw s!"no rule or closer applies to sequent {i} of the walk"
    let some ls := segment R s cs | throw s!"the proposed certificate of sequent {i} is refused"
    let node (l : TSeq C) : Node := QM.go (c := c) do
      let Γ ← Quote.qCtx l.Γ
      let H := onto (Lean.mkConst (name i)) (len l.H - len s.H) (l.H.quote c)
      let ρ ← TSeq.qTrack l.Γ l.ρ
      let φ ← Quote.qFml l.Γ l.φ
      let share (e : Expr) : Expr := ShareCommon.shareCommon e
      return ⟨Γ, share H, fun h =>
        share (mkAppN (Lean.mkConst ``TSeq.mk) #[c, Γ, h, ρ, toExpr l.k, φ])⟩
    let ls := ls.zipIdx next |>.map fun (l, j) => (j, l)
    let seg := ⟨i, toExpr cs, cs.length, ls.map fun (j, l) => (j, node l)⟩
    segments R c name steps max (next + seg.leaves.length) (ls ++ todo) (seg :: acc)

/-- What `segments` answers: the segments and the numbers of the sequents
still open, or why it stopped. -/
abbrev Found := Except String (List Seg × List Nat)

/-- Where the command `found` leaves what the search answered. -/
initialize foundExt : EnvExtension (Option Found) ← registerEnvExtension (pure none)

/-- Run the search `x` and keep its answer.  `#certify_walk` has Lean's own
`run_cmd` run this: Lean checks the search's type before it evaluates the
compiled code, and this module casts nothing itself. -/
def found (x : Found) : Command.CommandElabM Unit :=
  modifyEnv (foundExt.setState · (some x))

/-- The constant of sequent `i` of the walk `pre`. -/
def sequentName (pre : Lean.Name) (i : Nat) : Lean.Name :=
  pre ++ Lean.Name.mkSimple s!"s{i}"

/-- Add and compile one definition, under its own heartbeat limit. -/
def define (n : Lean.Name) (type value : Expr) : MetaM Unit :=
  withOptions (Elab.async.set · false) <|
  withCurrHeartbeats <| addAndCompile <| .defnDecl
    { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe }

/-- The type of a closed context of scope `Γ`. -/
def contextType (C Γ : Expr) : Expr :=
  mkApp3 (mkConst ``Hyps) C (mkApp (mkConst ``List.nil [0]) (mkConst ``LTy)) Γ

/-- Define the first sequent, `start`, and give the search for `max` segments
of `steps` entries of its walk under the rules `R`. -/
def prepare (pre : Lean.Name) (C R start : Expr) (steps max : Nat) : MetaM Expr := do
  let some cn := C.constName? | throwError "certify: the contract is not a named constant"
  let hName := contextName pre
  let sName := sequentName pre
  let seqTy := mkApp (mkConst ``TSeq) C
  define (sName 0) seqTy start
  define (hName 0) (contextType C (mkApp2 (mkConst ``TSeq.Γ) C (mkConst (sName 0))))
    (mkApp2 (mkConst ``TSeq.H) C (mkConst (sName 0)))
  let pairTy ← mkAppM ``Prod #[mkConst ``Nat, seqTy]
  let todo ← mkListLit pairTy [← mkAppM ``Prod.mk #[toExpr 0, mkConst (sName 0)]]
  let nameFn := mkApp (mkConst ``contextName) (toExpr pre)
  return mkAppN (mkConst ``segments) #[C, R, quoteConstName cn, nameFn, toExpr steps,
    toExpr max, toExpr 1, todo, mkApp (mkConst ``List.nil [0]) (mkConst ``Seg)]

/-- Have the kernel check what the search found, the constants under `pre`:
each open sequent's constant, and the first one's goal from their goals. -/
def certify (pre : Lean.Name) (C R : Expr) :
    Found → MetaM (List Expr × (List Expr → Expr))
  | .error e => throwError "certify: {e}"
  | .ok (segs, left) => do
    let hName := contextName pre
    let sName := sequentName pre
    let seqTy := mkApp (mkConst ``TSeq) C
    let listTy := mkApp (mkConst ``List [0]) seqTy
    let optTy := mkApp (mkConst ``Option [0]) listTy
    let mut checks : List (Seg × Expr × Expr) := []
    for seg in segs do
      for (j, node) in seg.leaves do
        define (hName j) (contextType C node.scope) node.hyps
        define (sName j) seqTy (node.seq (mkConst (hName j)))
      let ls ← mkListLit seqTy (seg.leaves.map fun (j, _) => mkConst (sName j))
      let some' := mkApp2 (mkConst ``Option.some [0]) listTy ls
      let claim := mkApp3 (mkConst ``Eq [1]) optTy
        (mkAppN (mkConst ``segment) #[C, R, mkConst (sName seg.src), seg.cert]) some'
      let h ←
        try
          withCurrHeartbeats <|
            Derive.kernelLemma claim (mkApp2 (mkConst ``Eq.refl [1]) optTy some')
        catch e => throwError "certify: the kernel rejects a segment:{indentD e.toMessageData}"
      checks := (seg, h, ls) :: checks
    let checks' := checks
    return (left.map fun i => mkConst (sName i), fun hs => Id.run do
      let mut proofs : Std.HashMap Nat Expr := Std.HashMap.ofList (left.zip hs)
      for (seg, h, ls) in checks' do
        let mut rest := mkApp (mkConst ``List.nil [0]) seqTy
        let mut hl := mkApp2 (mkConst ``TSeq.nil) C R
        for (j, _) in seg.leaves.reverse do
          hl := mkAppN (mkConst ``TSeq.cons) #[C, R, mkConst (sName j), rest, proofs[j]!, hl]
          rest := mkApp3 (mkConst ``List.cons [0]) seqTy (mkConst (sName j)) rest
        proofs := proofs.insert seg.src
          (mkAppN (mkConst ``TSeq.Goal.of_segment) #[C, R, mkConst (sName seg.src),
            seg.cert, ls, h, hl])
      return proofs[0]!)

/-- The tracked sequent the goal `ty` asks for, and the proof of `ty` from its
goal: the sequent of `⊢ φ`, or the one of a `TSeq.Goal`. -/
def startOf (ty : Expr) : MetaM (Expr × Expr × Expr × (Expr → MetaM Expr)) := do
  let ty ← whnfR ty
  if let some (C, R, s) := ty.app3? ``TSeq.Goal then return (C, R, s, pure)
  let_expr Proves C R Γ₀ Γ H φ := ty | throwError "#certify_walk: expected `⊢ φ` or a goal an \
    earlier walk left, found{indentExpr ty}"
  let nil := mkApp (mkConst ``List.nil [0]) (mkConst ``LTy)
  unless (← whnfR Γ₀).isAppOf ``List.nil && (← whnfR Γ).isAppOf ``List.nil &&
      (← whnfR H).isAppOf ``Hyps.nil do
    throwError "#certify_walk: expected a goal with no context"
  let φ ← Symex.evaluable φ
  let start := mkAppN (mkConst ``TSeq.mk) #[C, nil, mkApp2 (mkConst ``Hyps.nil) C nil,
    mkApp (mkConst ``Track.init) C, toExpr 0, φ]
  return (C, R, start, fun h => return mkAppN (mkConst ``TSeq.Goal.start) #[C, R, φ, h])

/-- Certify at most `segments` segments of `steps` rule applications of a
walk; see the module's header. -/
elab "#certify_walk " name:ident " (" &"steps" " := " steps:num ")" " (" &"segments" " := " max:num
    ")" " : " goal:term : command => do
  if max.getNat == 0 then
    throwError "#certify_walk: segments must be positive"
  let deep {α : Type} (x : TermElabM α) : Command.CommandElabM α :=
    Command.liftTermElabM <| withTheReader Core.Context (fun c => { c with
      maxRecDepth := Seq.chunkRecDepth
      options := maxRecDepth.set c.options Seq.chunkRecDepth }) x
  let pre := (← getCurrNamespace) ++ name.getId
  let (ty, C, R, close, run) ← deep do
    let ty ← Term.withoutErrToSorry <| Term.elabType goal
    Term.synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    let (C, R, start, close) ← startOf ty
    return (ty, C, R, close, ← prepare pre C R start steps.getNat max.getNat)
  -- The search's own constant and its answer do not outlive the run.
  let env ← getEnv
  deep <| define (pre ++ `search) (mkConst ``Found) run
  modifyEnv (foundExt.setState · none)
  let search ← `(term| $(mkCIdent ``found) $(mkCIdent (pre ++ `search)))
  Command.elabCommand (← `(run_cmd $search:term))
  let some answer := foundExt.getState (← getEnv)
    | throwError "#certify_walk: the search did not run"
  setEnv env
  deep do
    let (left, build) ← certify pre C R answer
    let (type, value) ← match left with
      | [] => pure (ty, ← close (build []))
      | [s] =>
        let goalName := pre.appendAfter "Goal"
        withCurrHeartbeats <| addDecl <| .defnDecl
          { name := goalName, levelParams := [], type := mkSort .zero
            value := mkApp3 (mkConst ``TSeq.Goal) C R s, hints := .abbrev, safety := .safe }
        setReducibleAttribute goalName
        let hyp := mkConst goalName
        pure (mkForall `rest .default hyp ty,
          mkLambda `rest .default hyp (← close (build [mkBVar 0])))
      | _ => throwError "#certify_walk: {left.length} sequents are left open, expected one"
    if value.hasSorry || value.hasMVar || type.hasMVar then throwError "#certify_walk: incomplete"
    withCurrHeartbeats <| addDecl <| .thmDecl { name := pre, levelParams := [], type, value }
    addDeclarationRangesFromSyntax pre (← getRef) name

end Solidity.Automation.Certificate
