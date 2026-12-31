import Solidity.Correctness.Elab.KnotStable.RankClosed.AnyHoistV2

/-! Ordinary tuple-statement entries through the production passes to the
builtin ABI payload or the final tuple. The final tuple certificates cover
the reached right-hand side, including a literal produced by preprocessing. -/
namespace Solidity.ElabKnotLaws.RankClosed.StatementTupleEntry
open Semantics ElabV2 ElabAgree
open ElabAgree.StmtArmConditional (StmtSelectedDecreasesAt)
open ElabAgree.StmtDecreases
open AnyHoistV2 (WithinV2)

variable [FreshNames] {C : Contract}

inductive Targets where
  | decl (vs : List (Option (RawTy × String)))
  | assign (ls : List (Option RawExpr))

def Targets.stmt : Targets → RawExpr → RawStmt
  | .decl vs => .tupleDecl vs
  | .assign ls => .tupleAssign ls

def Targets.places : Targets → List (Option RawExpr)
  | .decl vs => vs.map fun v => v.map fun (_, x) => .name x
  | .assign ls => ls

def Targets.declarations : Targets → List RawStmt
  | .decl vs => vs.filterMap fun v => v.map fun (T, x) => .decl T x none
  | .assign _ => []

private inductive SameFamily : Targets → Targets → Prop
  | decl (vs) : SameFamily (.decl vs) (.decl vs)
  | assign (ls ls') : SameFamily (.assign ls) (.assign ls')

/-- The selector after named arguments and function-value rewriting. -/
def abiSelector : RawStmt → Option (RawExpr × List RawExpr)
  | .tupleDecl _ (.call "abi.decode" [d, .tuple ts])
  | .tupleAssign _ (.call "abi.decode" [d, .tuple ts]) => some (d, ts)
  | _ => none

private def abiDeclaration (C : Contract) (init : RawExpr) : RawTy × String → RawStmt
  | (T, x) =>
    match T with
    | .named t =>
      if dynBytesTy t || (C.structName? t).isSome then .declMemory T x (some init)
      else .decl T x (some init)
    | _ => .declMemory T x (some init)

/-- The ABI targets checked and generated after the fresh capture. -/
def Targets.abiRest (C : Contract) (targets : Targets) (d : RawExpr) (ts : List RawExpr)
    (x : String) : ElabM (List RawStmt) := do
  let one := (abiDecodeHeads C x ts (if d.isSliceView then d else .name x)).2
  match targets with
  | .decl vs =>
    unless vs.length == ts.length do
      throw s!"abi.decode gives {ts.length} values, not {vs.length}"
    pure (vs.zipIdx.filterMap fun (v, i) => v.map (abiDeclaration C (one i)))
  | .assign ls =>
    let n := ts.length
    unless ls.length == n do throw s!"abi.decode gives {n} values, not {ls.length}"
    pure (ls.zipIdx.filterMap fun (l, i) => l.map fun l => .assign l (one i))

def abiPayload (d : RawExpr) (x : String) (rest : List RawStmt) : List RawStmt :=
  (if d.isSliceView then [] else [.declMemory (.named "bytes") x (some d)]) ++ rest

omit [FreshNames] in
private theorem map_decl {f : RawExpr → Except String RawExpr} {vs r s}
    (h : (RawStmt.tupleDecl vs r).mapExprsM f = .ok s) :
    ∃ r', s = .tupleDecl vs r' := by
  obtain ⟨r', _, h⟩ := bind_ok h
  cases h
  exact ⟨_, rfl⟩

omit [FreshNames] in
private theorem map_assign {f : RawExpr → Except String RawExpr} {ls r s}
    (h : (RawStmt.tupleAssign ls r).mapExprsM f = .ok s) :
    ∃ ls' r', s = .tupleAssign ls' r' := by
  obtain ⟨ls', _, h⟩ := bind_ok h
  obtain ⟨r', _, h⟩ := bind_ok h
  cases h
  exact ⟨_, _, rfl⟩

private theorem bytes_map {Γ : ECtx} {targets : Targets} {r : RawExpr} {t : RawStmt}
    (h : bytesStmt C Γ (targets.stmt r) = .ok t) :
    (targets.stmt r).mapExprsM (bytesPure C Γ) = .ok t := by
  cases targets <;> unfold bytesStmt at h <;> obtain ⟨s', hmap, heq⟩ := bind_ok h <;>
    cases heq <;> exact hmap

variable {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- Reject reads of would-be declarations before the uninitialized declarations run. -/
def noSelfRead (vs : List (Option (RawTy × String))) (rhs : RawExpr) : ElabM PUnit :=
  forIn (vs.filterMap id) PUnit.unit fun (_, x) _ =>
    if rhs.mentions x then do
      throw s!"{rhs.toStr} reads {x}, which the tuple declares"
      pure (.yield PUnit.unit)
    else do
      pure PUnit.unit
      pure (.yield PUnit.unit)

private theorem final_decl (vs : List (Option (RawTy × String))) (r : RawExpr) (sc st memo)
    (low : ∀ t ∈ (Targets.decl vs).declarations, ∀ st memo, B ⟨.stmt t, sc, st, memo⟩)
    (tail : ∀ checked cm, noSelfRead vs r sc st memo = .ok ((⟨⟩, checked), cm) →
      ∀ P reached rm, (callBodyRec C k).elabStmtsP (Targets.decl vs).declarations sc
        checked cm = .ok ((P, reached), rm) →
      Below C k B (fun K => (callBodyRec C K).elabTuple (Targets.decl vs).places r true)
        sc reached rm) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (.tupleDecl vs r)) sc st memo := by
  refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
  unfold elabStmt1With
  dsimp only
  refine .bind (.const (noSelfRead vs r) _ _ _) fun ⟨⟩ checked cm check => ?_
  refine .bind (stmts_below _ sc checked cm low) fun P reached rm run => ?_
  exact .bind (tail checked cm check P reached rm run) fun _ _ _ _ => .const _ _ _ _

private theorem final_assign (ls : List (Option RawExpr)) (r : RawExpr) (sc st memo)
    (tail : Below C k B (fun K => (callBodyRec C K).elabTuple ls r false) sc st memo) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (.tupleAssign ls r)) sc st memo :=
  .transfer (fun K => by rw [StmtConditional.statementFinal_eq]; rfl) tail


/-- The state-free rewrites that determine the ABI selector. -/
def BeforeAbi (C : Contract) (sc : ElabScope) (Γ : ECtx)
    (source : RawStmt) (targets : Targets) (rhs : RawExpr) : Prop :=
  ∃ ordered, source.mapExprsM (RawExpr.orderNamed sc.funs) = .ok ordered ∧
    ordered.mapExprsM (fnPure C Γ) = .ok (targets.stmt rhs)

/-- The selected tuple has passed the ABI branch and completed the later rewrites. -/
def AfterAbi (C : Contract) (sc : ElabScope) (Γ : ECtx)
    (source result : RawStmt) : Prop :=
  ∃ targets rhs bytes, BeforeAbi C sc Γ source targets rhs ∧
    (∀ d ts, abiSelector (targets.stmt rhs) = some (d, ts) → sc.funs.all (·.1 != "abi.decode") ≠ true) ∧
    bytesStmt C Γ (targets.stmt rhs) = .ok bytes ∧
    bytes.mapExprsM (narrowPure C sc.unchecked Γ) = .ok result

variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  {p : Call → ElabScope → α} {R : RawExpr → RawExpr → Prop}

local notation "knotFor" => fun C p => knotWith (ElabV3.weightedRank C p) C

/-- Certificate for the list actually issued by the builtin ABI arm. -/
abbrev AbiCertificate (C : Contract) (p : Call → ElabScope → α)
    (source : RawStmt) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  ∀ targets rhs d ts, BeforeAbi C sc st.1 source targets rhs →
    abiSelector (targets.stmt rhs) = some (d, ts) → sc.funs.all (·.1 != "abi.decode") = true →
    ∀ x mid mm, freshCapture "mv" sc st memo = .ok ((x, mid), mm) →
    ∀ rest reached rm, targets.abiRest C d ts (toString x) sc mid mm = .ok ((rest, reached), rm) →
      Below C (knotFor C p) (Under C p source sc)
        (fun K => (callBodyRec C K).elabStmtsP (abiPayload d (toString x) rest)) sc reached rm

omit [FreshNames] in
private theorem lifted {β γ : Type} {x : Except String β} {G : DecodeKnot C → β → ElabM γ}
    {sc st memo} (next : ∀ v, x = .ok v → Below C k B (fun K => G K v) sc st memo) :
    Below C k B (fun K => ElabM.lift x >>= G K) sc st memo := by
  refine .bind (.const _ _ _ _) fun v st' memo' run => ?_
  cases hx : x with
  | error err => rw [hx] at run; cases run
  | ok w => rw [hx] at run; cases run; exact next _ (by first | exact hx | rfl)

scoped macro "tuple_pass " fact:ident rhs:ident : tactic => `(tactic|
  (refine lifted (fun _ $fact => ?_)
   (first
   | obtain ⟨$rhs, same⟩ := map_decl $fact
   | obtain ⟨_, $rhs, same⟩ := map_assign $fact)
   cases same))

-- Tuple validation runs before any callback and preserves both pieces of the input.
private def KeepsInput {β : Type} (F : ElabM β) : Prop :=
  ∀ sc st memo v st' memo', F sc st memo = .ok ((v, st'), memo') → st' = st ∧ memo' = memo

omit [FreshNames] in
private theorem input_bind {β γ : Type} {F : ElabM β} {G : β → ElabM γ}
    (first : KeepsInput F) (next : ∀ v, KeepsInput (G v)) : KeepsInput (F >>= G) := by
  intro sc st memo v st' memo' run
  obtain ⟨⟨⟨w, mid⟩, mm⟩, part, rest⟩ := bind_ok (x := F sc st memo) run
  obtain ⟨rfl, rfl⟩ := first _ _ _ _ _ _ part
  exact next w _ _ _ _ _ _ rest

omit [FreshNames] in
private theorem input_pure {β : Type} (v : β) : KeepsInput (pure v) :=
  fun _ _ _ _ _ _ run => by cases run; exact ⟨rfl, rfl⟩

omit [FreshNames] in
private theorem input_throw {β : Type} (err : String) : KeepsInput (throw err : ElabM β) :=
  fun _ _ _ _ _ _ run => by cases run

omit [FreshNames] in
private theorem input_lift {β : Type} (x : Except String β) : KeepsInput (ElabM.lift x) := by
  cases x
  · exact input_throw _
  · exact input_pure _

omit [FreshNames] in
private theorem input_ite {β : Type} {q : Prop} [Decidable q] {F G : ElabM β}
    (yes : KeepsInput F) (no : KeepsInput G) : KeepsInput (if q then F else G) := by
  split <;> assumption

omit [FreshNames] in
private theorem input_loop {δ β : Type} (step : δ → β → ElabM (ForInStep β))
    (keep : ∀ x acc, KeepsInput (step x acc)) (xs : List δ) (init : β) :
    KeepsInput (forIn xs init step) := by
  induction xs generalizing init with
  | nil => exact input_pure _
  | cons x xs ih =>
    rw [List.forIn_cons]
    exact input_bind (keep x init) fun | .done v => input_pure v | .yield v => ih v

omit [FreshNames] in
private theorem input_eqs {β : Type} {F : ElabM β} {sc st memo v st' memo'}
    (run : F sc st memo = .ok ((v, st'), memo')) (keep : KeepsInput F) :
    st' = st ∧ memo' = memo := keep _ _ _ _ _ _ run

-- A byte-rewritten assignment can reach both the literal target check and the narrow check.
scoped macro "tuple_check" : tactic => `(tactic|
  first
  | refine Below.known rfl ?_
  | (refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
     first
     | cases run
     | (refine have same := input_eqs run ?_; ?_
        focus
          repeat' first
            | exact input_pure _
            | exact input_throw _
            | exact input_lift _
            | refine input_bind ?_ fun _ => ?_
            | refine input_ite ?_ ?_
            | (refine input_loop _ ?_ _ _
               rintro ⟨target, _⟩ _
               first
               | (guard_hyp target : Option RawExpr
                  cases target
                  · exact input_pure _
                  · exact input_ite (input_bind (input_lift _) fun _ => input_pure _) (input_pure _))
               | (try dsimp only
                  split <;> first
                    | exact input_pure _
                    | exact input_bind (input_throw _) fun _ => input_pure _
                    | exact input_bind (input_pure _) fun _ => input_pure _))
          done
        obtain ⟨sameState, sameMemo⟩ := same
        cases sameState; cases sameMemo; clear run)))

omit [FreshNames] in
private theorem slice_none (targets : Targets) (r : RawExpr)
    (ordinary : ∀ view rest, r ≠ .call "#sliceDecode" (view :: rest)) :
    slicedDecode? (targets.stmt r) = none := by
  cases targets <;> cases r <;> try rfl
  all_goals
    rename_i f args
    cases args with
    | nil => by_cases h : f = "#sliceDecode" <;> simp [Targets.stmt, slicedDecode?, h]
    | cons view rest =>
      have different : f ≠ "#sliceDecode" := fun h => ordinary view rest (by rw [h])
      simp [Targets.stmt, slicedDecode?, different]

omit [FreshNames] in
private theorem abi_none {s : RawStmt}
    (noDecl : ∀ vs d ts, s ≠ .tupleDecl vs (.call "abi.decode" [d, .tuple ts]))
    (noAssign : ∀ ls d ts, s ≠ .tupleAssign ls (.call "abi.decode" [d, .tuple ts])) :
    abiSelector s = none := by
  unfold abiSelector
  split
  · exact (noDecl _ _ _ rfl).elim
  · exact (noAssign _ _ _ rfl).elim
  · rfl

private theorem decl_prepare (K : DecodeKnot C) (vs : List (Option (RawTy × String))) (r : RawExpr) :
    (callBodyRec C K).hoistStmt (.tupleDecl vs r) = pure ([], .tupleDecl vs r) := by
  rw [StmtConditional.statementPrepare_eq]; rfl

private theorem assign_prepare (K : DecodeKnot C) (ls : List (Option RawExpr)) (r : RawExpr) :
    (callBodyRec C K).hoistStmt (.tupleAssign ls r) = pure ([], .tupleAssign ls r) := by
  rw [StmtConditional.statementPrepare_eq]; rfl

private abbrev EntryRoute (targets : Targets) (r : RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) : Prop :=
    (∀ view rest, r ≠ .call "#sliceDecode" (view :: rest)) →
    (∀ ts rhs d tys, BeforeAbi C sc st.1 (targets.stmt r) ts rhs →
      abiSelector (ts.stmt rhs) = some (d, tys) → sc.funs.all (·.1 != "abi.decode") = true →
      ∀ x mid mm, freshCapture "mv" sc st memo = .ok ((x, mid), mm) →
      ∀ rest reached rm, ts.abiRest C d tys (toString x) sc mid mm = .ok ((rest, reached), rm) →
      Below C k B (fun K => (callBodyRec C K).elabStmtsP (abiPayload d (toString x) rest)) sc reached rm) →
    (∀ ts rhs, SameFamily targets ts → AfterAbi C sc st.1 (targets.stmt r) (ts.stmt rhs) →
      Below C k B (fun K => (callBodyRec C K).elabStmt1 (ts.stmt rhs)) sc st memo) →
    Below C k B (fun K => knotF C K (.stmt (targets.stmt r))) sc st memo

-- Follow ordering and function rewriting, then either ABI dispatch or byte and narrow
-- preparation with its validations, followed by the callback-free tuple hoist and final arm.
scoped macro "tuple_entry " targets:term:max " by " ordinary:ident abi:ident final:ident : tactic => `(tactic|
  (have slice := slice_none $targets _ $ordinary
   refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp [Targets.stmt]) slice _ _) ?_
   simp only [Targets.stmt] at *
   unfold elabStmtPWith
   split <;> try solve
     | (rename_i hit; cases hit <;> exact ($ordinary _ _ rfl).elim)
   repeat' refine Below.known rfl ?_
   tuple_pass order_ok ordered
   repeat' refine Below.known rfl ?_
   tuple_pass function_ok selected
   repeat' refine Below.known rfl ?_
   dsimp -zeta only
   split <;> try solve | (rename_i hit; cases hit <;> fail "same tuple constructor")
   all_goals
     first
     | (rename_i noDecl noAssign; have noSelection := abi_none noDecl noAssign)
     | (rename_i d tys hit
        repeat' refine Below.known rfl ?_
        refine .ite (fun builtin => ?_) (fun shadowed => ?_)
        focus
          simp only [bind_pure]
          refine .bind (.const (freshCapture "mv") _ _ _) fun x mid mm fresh => ?_
          refine .ite (fun arity => ?_) (fun _ => ?_)
          · repeat' refine Below.known rfl ?_
            first
            | refine $abi (.decl _) selected d tys ⟨_, order_ok, function_ok⟩
                (by change abiSelector (RawStmt.tupleDecl _ selected) = _; rw [hit]; rfl)
                builtin x mid mm fresh _ _ _ ?_
            | refine $abi (.assign _) selected d tys ⟨_, order_ok, function_ok⟩
                (by change abiSelector (RawStmt.tupleAssign _ selected) = _; rw [hit]; rfl)
                builtin x mid mm fresh _ _ _ ?_
            simp only [Targets.abiRest, arity, if_true]
            rfl
          · exact Below.refused _ _ _ _ _)

   all_goals
     repeat' refine Below.known rfl ?_
     refine lifted (fun _ bytes_ok => ?_)
     first
     | have mapped := bytes_map (targets := Targets.decl _) bytes_ok
     | have mapped := bytes_map (targets := Targets.assign _) bytes_ok
     first
     | obtain ⟨bytesRhs, same⟩ := map_decl mapped
     | obtain ⟨_, bytesRhs, same⟩ := map_assign mapped
     cases same
     try simp only [pure_bind, ite_self]
     repeat' (
       fail_if_success have _ := narrow_ok
       first
       | tuple_pass narrow_ok narrowed
       | tuple_check
       | refine Below.ite (fun _ => ?_) (fun _ => ?_)
       | (split <;> try contradiction))
   all_goals
     try simp only [decl_prepare, assign_prepare, pure_bind]
     try dsimp -zeta only
     repeat' refine Below.known rfl ?_
     first
     | refine .bind ($final (.decl _) narrowed (by constructor) ?_) ?_
     | refine .bind ($final (.assign _) narrowed (by constructor) ?_) ?_
     · first
       | refine ⟨.decl _, selected, _, ⟨_, order_ok, function_ok⟩, ?_, bytes_ok, narrow_ok⟩
       | refine ⟨.assign _, selected, _, ⟨_, order_ok, function_ok⟩, ?_, bytes_ok, narrow_ok⟩
       intro _ _ hit
       first
       | exact shadowed
       | simp only [Targets.stmt] at hit; rw [noSelection] at hit; cases hit
     · exact fun _ _ _ _ => .const _ _ _ _))

private theorem entry_decl (vs : List (Option (RawTy × String))) (r : RawExpr) (sc st memo) :
    EntryRoute (k := k) (B := B) (.decl vs) r sc st memo := by
  intro ordinary abi final
  tuple_entry (Targets.decl vs) by ordinary abi final

private theorem entry_assign (ls : List (Option RawExpr)) (r : RawExpr) (sc st memo) :
    EntryRoute (k := k) (B := B) (.assign ls) r sc st memo := by
  intro ordinary abi final
  tuple_entry (Targets.assign ls) by ordinary abi final

/-- The nonliteral declaration entry. The final certificate receives the
output of the declaration list after the no-self-read check at `st` and
`memo`, with the direct-write targets. -/
theorem tupleDecl (vs : List (Option (RawTy × String))) (r : RawExpr) (sc st memo)
    (_nonliteral : ∀ values, r ≠ .tuple values)
    (ordinary : ∀ view rest, r ≠ .call "#sliceDecode" (view :: rest))
    (out : WithinV2 C R p)
    (low : ∀ r', AfterAbi C sc st.1 (.tupleDecl vs r) (.tupleDecl vs r') →
      ∀ t ∈ (Targets.decl vs).declarations,
        WellFoundedRelation.rel (p (.stmt t) sc) (p (.stmt (.tupleDecl vs r)) sc))
    (abi : WithinV2 C R p → AbiCertificate C p (.tupleDecl vs r) sc st memo)
    (final : WithinV2 C R p →
      ∀ r', AfterAbi C sc st.1 (.tupleDecl vs r) (.tupleDecl vs r') →
      ∀ checked cm, noSelfRead vs r' sc st memo = .ok ((⟨⟩, checked), cm) →
      ∀ P reached rm, (callBodyRec C (knotFor C p)).elabStmtsP (Targets.decl vs).declarations sc
          checked cm = .ok ((P, reached), rm) →
      Below C (knotFor C p) (Under C p (.tupleDecl vs r) sc)
        (fun K => (callBodyRec C K).elabTuple (Targets.decl vs).places r' true) sc reached rm) :
    StmtSelectedDecreasesAt C p (.tupleDecl vs r) sc st memo := by
  refine entry_decl vs r sc st memo ordinary (abi out) fun ts rhs family prep => ?_
  cases family
  exact final_decl vs rhs sc st memo
    (fun t ht _ _ => Prod.Lex.right _ (low rhs prep t ht))
    (final out rhs prep)

/-- The nonliteral assignment entry. Its final tuple uses the rewritten
targets at `st` and `memo`, which the final-tuple route preserves through
preprocessing. -/
theorem tupleAssign (ls : List (Option RawExpr)) (r : RawExpr) (sc st memo)
    (_nonliteral : ∀ values, r ≠ .tuple values)
    (ordinary : ∀ view rest, r ≠ .call "#sliceDecode" (view :: rest))
    (out : WithinV2 C R p)
    (abi : WithinV2 C R p → AbiCertificate C p (.tupleAssign ls r) sc st memo)
    (final : WithinV2 C R p →
      ∀ ls' r', AfterAbi C sc st.1 (.tupleAssign ls r) (.tupleAssign ls' r') →
      Below C (knotFor C p) (Under C p (.tupleAssign ls r) sc)
        (fun K => (callBodyRec C K).elabTuple ls' r' false) sc st memo) :
    StmtSelectedDecreasesAt C p (.tupleAssign ls r) sc st memo := by
  refine entry_assign ls r sc st memo ordinary (abi out) fun ts rhs family prep => ?_
  cases family
  exact final_assign _ rhs sc st memo (final out _ rhs prep)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleEntry.tupleDecl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms tupleDecl
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleEntry.tupleAssign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms tupleAssign

end Solidity.ElabKnotLaws.RankClosed.StatementTupleEntry
