import Solidity.Calculus.SpecPredicates.TotalUpdates

/-!
# Mutation kills: named specification predicates

Laws of definitions of `Calculus/SpecPredicates/{Syntax,Rewrites,TotalUpdates}.lean`.  Each
fails under one small change of the definition that every module using it still accepted; the
docstring names the change.
-/

namespace Solidity.Examples.MutationKills.SpecPredicates

open Solidity Solidity.SpecPred

variable {C : Contract} {Γ ps : Ctx}

/-! ## The state a call reads -/

/-- A call at the state `a` is the body run over `a`'s storage and ledger, the arguments read
in the caller's state.  Mutant: `Pred.callAt` keeps the caller's ledger. -/
theorem callAt_reads (P : Pred C ps) (a : At C Γ) (args : ArgList C Γ ps) {σ : State C Γ}
    {st : Storage C} {n : Ledger} {e : TEnv C σ.H ps} (hs : a.st.eval σ = some st)
    (hn : a.net.Is σ n) (he : args.Are σ e) :
    holds σ (P.callAt a args).toFml ↔ holds (frame σ st n e) P.body.toFml :=
  P.holds_call ⟨hs, hn, he⟩

/-- `\old(P(args))` is `P` called at the old state, on the old arguments.
Mutant: `At.old` keeps the current ledger. -/
theorem old_call (P : Pred C ps) (args : ArgList C Γ ps) (s : Idx Γ .old) (n : Idx Γ .oldNet) :
    (P.call { args }).inst (.old s n) =
      P.callAt (.old s n) (args.map (Arg.inst (.old s n))) := rfl

/-- A two-state call is a call at the current state with the old ledger and storage put in
front of the arguments.  Mutant: `ArgList.append` replaces a ledger argument by the current
ledger. -/
theorem call₂_eq_callAt (P : Pred₂ C ps) (pre cur : At C Γ) (args : ArgList C Γ ps) :
    P.call₂ pre cur args =
      P.callAt cur ((ArgList.cons pre.net (.cons (.store pre.st) .nil)).append args) := rfl

/-! ## Names and modalities kept -/

/-- The core formula of `forall x; φ` binds the name `x` its author wrote.
Mutant: `Form.expand` renames every bound variable. -/
theorem all_keeps_name (x : Var) (p : PrimTy) (φ : Form C (.val p :: Γ)) :
    ∃ ψ, (Form.all x p φ).toFml = .all x p ψ := ⟨_, rfl⟩

/-- Rewriting behind an update leaves the update and its modality: `⟨U⟩ φ` stays under the
diamond.  Mutant: `FCtxt.fill` puts the box. -/
theorem fill_upd {Δ : Ctx} (m : Modality) (U : Upd C Γ Δ) (φ : Fml C Δ) :
    (FCtxt.upd m U .here).fill φ = .upd m U φ := rfl

/-! ## Updates the check accepts

`updReturnsB` accepts each update below where `tmReturnsB` accepts the terms on the right
(`snapOld` has none), so a refused operator would leave "the update returns" to be proved by
hand. -/

/-- `storage := s`. -/
abbrev write (s : Tm C Γ .st) : Upd C Γ Γ := .snoc .nil (.storage s)

/-- `p.f = v;`.  Mutant: `op1ReturnsB` refuses a member. -/
theorem member_write {s f : Name} {T : Ty} (h : C.fieldType s f = some T)
    (p : Tm C Γ (.path (.ref (.struct s)))) (v : Tm C Γ (.sv T)) :
    updReturnsB (write (.app3 .save (.app0 .storage) (.app1 (.field h) p) v)) =
      (tmReturnsB p && tmReturnsB v) := rfl

/-- `delete p;`.  Mutant: `op2ReturnsB` refuses a delete. -/
theorem delete_place {T : Ty} (p : Tm C Γ (.path T)) :
    updReturnsB (write (.app2 .delAt (.app0 .storage) p)) = tmReturnsB p := rfl

/-- `p = q;` for two places of storage, a whole struct too.
Mutant: `op2ReturnsB` refuses the read of `q`. -/
theorem storage_copy {T : Ty} (p q : Tm C Γ (.path T)) :
    updReturnsB (write (.app3 .save (.app0 .storage) p (.app2 .sfind (.app0 .storage) q))) =
      (tmReturnsB p && tmReturnsB q) := rfl

/-- `m[k] = v;` in the storage `s` an earlier write left, for a mapping `m`.
Mutant: `op3ReturnsB` refuses a mapping's entry. -/
theorem entry_write {k : PrimTy} {V : Ty} (s : Tm C Γ .st)
    (m : Tm C Γ (.path (.ref (.mapping k V)))) (i : Tm C Γ (.val k)) (v : Tm C Γ (.sv V)) :
    updReturnsB (write (.app3 .save s (.app3 (.atIn .map) s m i) v)) =
      (tmReturnsB s && ((tmReturnsB s && (tmReturnsB m && tmReturnsB i)) && tmReturnsB v)) := rfl

/-- `z := z + t` on a KeY `int` local.  Mutants: `op2ReturnsB` refuses `int` arithmetic, and
`tmReturnsB` refuses an `int` local. -/
theorem int_add (z : Idx Γ .kint) (t : Tm C Γ .kint) :
    updReturnsB (.snoc .nil (.local z (.zint (.app2 (.zbin .add rfl) (.pvZ z) t)))) =
      tmReturnsB t := rfl

/-- `b := t < u` on KeY's `int`.  Mutant: `op2ReturnsB` refuses an `int` comparison. -/
theorem int_lt (b : Idx Γ (.val .bool)) (t u : Tm C Γ .kint) :
    updReturnsB (.snoc .nil (.local b (.val (.app2 (.zcmp .lt rfl) t u)))) =
      (tmReturnsB t && tmReturnsB u) := rfl

/-- `z := net(a)`.  Mutant: `op1ReturnsB` refuses a ledger entry. -/
theorem net_read (z : Idx Γ .kint) (a : Tm C Γ (.val .uint)) :
    updReturnsB (.snoc .nil (.local z (.zint (.app1 .net a)))) = tmReturnsB a := rfl

/-- `old := storage ‖ oldNet := net`, the snapshots `\old` reads, is accepted.
Mutant: `rhsReturnsB` refuses the ledger's snapshot. -/
theorem snapOld_returns : updReturnsB (snapOld : Upd C Γ (Olds ++ Γ)) = true := rfl

/-- info: 'Solidity.Examples.MutationKills.SpecPredicates.callAt_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms callAt_reads
/-- info: 'Solidity.Examples.MutationKills.SpecPredicates.old_call' depends on axioms: [propext] -/
#guard_msgs in #print axioms old_call
/-- info: 'Solidity.Examples.MutationKills.SpecPredicates.call₂_eq_callAt' depends on axioms: [propext] -/
#guard_msgs in #print axioms call₂_eq_callAt
/-- info: 'Solidity.Examples.MutationKills.SpecPredicates.all_keeps_name' depends on axioms: [propext] -/
#guard_msgs in #print axioms all_keeps_name
/-- info: 'Solidity.Examples.MutationKills.SpecPredicates.fill_upd' depends on axioms: [propext] -/
#guard_msgs in #print axioms fill_upd
/-- info: 'Solidity.Examples.MutationKills.SpecPredicates.member_write' depends on axioms: [propext] -/
#guard_msgs in #print axioms member_write
/-- info: 'Solidity.Examples.MutationKills.SpecPredicates.delete_place' depends on axioms: [propext] -/
#guard_msgs in #print axioms delete_place
/-- info: 'Solidity.Examples.MutationKills.SpecPredicates.storage_copy' depends on axioms: [propext] -/
#guard_msgs in #print axioms storage_copy
/-- info: 'Solidity.Examples.MutationKills.SpecPredicates.entry_write' depends on axioms: [propext] -/
#guard_msgs in #print axioms entry_write
/-- info: 'Solidity.Examples.MutationKills.SpecPredicates.int_add' depends on axioms: [propext] -/
#guard_msgs in #print axioms int_add
/-- info: 'Solidity.Examples.MutationKills.SpecPredicates.int_lt' depends on axioms: [propext] -/
#guard_msgs in #print axioms int_lt
/-- info: 'Solidity.Examples.MutationKills.SpecPredicates.net_read' depends on axioms: [propext] -/
#guard_msgs in #print axioms net_read
/-- info: 'Solidity.Examples.MutationKills.SpecPredicates.snapOld_returns' depends on axioms: [propext] -/
#guard_msgs in #print axioms snapOld_returns

end Solidity.Examples.MutationKills.SpecPredicates
