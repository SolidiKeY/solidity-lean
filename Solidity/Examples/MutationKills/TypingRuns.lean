import Solidity.Typing.Reachability
import Solidity.Typing.CleanTailRun

/-!
# Mutation kills: typed runs

Each theorem states a property of a definition of `Typing/CleanTail.lean`,
`Typing/CleanTailRun.lean` or `Typing/Reachability.lean` that fails under a one-change
mutant of that definition, although the modules naming the definition still checked
under it (mutation run of the protocol in `docs/audits/direction-tools/mutation-run/`).
-/

namespace Solidity.Examples.MutationKills.TypingRuns

variable {C : Contract}

/-- A list of mapping entries is always an ordinary default, whatever its keys and
values: the mapping clause of `ordinaryDefaultFold` asks nothing. -/
theorem entries_ordinaryDefault {K : PrimTy} {V : Ty} (m : SMap K V) :
    m.fold ordinaryDefaultFold := by
  rw [SMap.fold_eq_foldM]
  exact match m with
    | .nil => trivial
    | .cons .. => trivial

/-- `liveInv st` constrains only the locals: a state holds it iff its aliases are live
in `st`, whatever the state's own storage. -/
theorem liveInv_holdsT_iff {st : Storage C} {Γ : Ctx} {σ : State C Γ} :
    (liveInv st).HoldsT σ ↔ TEnv.All (aliasLive st) σ.env :=
  ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

/-- Assigning a new array to a memory location exposes nothing, whatever aliases the
frame or a caller holds. -/
theorem assignNew_mem_ctSafe {Γ : Ctx} {R : RefTy} (l : MLoc C Γ (.ref R))
    (n : Simple C Γ .uint) (h : R.newArrOk = true) (outer : Bool) :
    (Stmt.assignNew (.mem l) n h).ctSafe outer = true := rfl

/-- A `push` on a call's storage result is as safe as the call's body: the push itself
is never refused, whatever the element type and the aliases held. -/
theorem callReceiver_push_ctSafe {Γ ps Γf : Ctx} {E : Ty} (f : Name) (args : Args C Γ ps)
    (r : Var) (body : Prog C ([.alias (.array E)] ++ ps) Γf) (v : Option (Src C Γ E))
    (hd : (v.isSome || E.defaultOkS) = true) (outer : Bool) :
    (Stmt.callReceiver f args r body (.push v hd)).ctSafe outer =
      body.ctSafe (outer || Γ.hasAlias) :=
  Bool.and_true _

/-- Sending ether exposes nothing, whatever aliases the frame or a caller holds. -/
theorem send_ctSafe {Γ : Ctx} (pv : Idx Γ (.val .bool)) (r a : Val C Γ .uint) (full outer : Bool) :
    (Stmt.send pv r a full).ctSafe outer = true := rfl

/-- `revert();` exposes nothing: no state is left. -/
theorem revert_ctSafe {Γ : Ctx} (outer : Bool) :
    (Stmt.revert : Stmt C Γ Γ).ctSafe outer = true := rfl

/-- Writing a memory location exposes nothing in storage. -/
theorem assignMem_ctSafe {Γ : Ctx} {T : Ty} (l : MLoc C Γ T) (r : MSrc C Γ T) (outer : Bool) :
    (Stmt.assignMem l r).ctSafe outer = true := rfl

/-- Deleting a memory location exposes nothing in storage. -/
theorem deleteMem_ctSafe {Γ : Ctx} {T : Ty} (p : MPath C Γ T) (hd : T.defaultOkS = true)
    (outer : Bool) : (Stmt.deleteMem p hd).ctSafe outer = true := rfl

/-- The storage place `balances[k]`. -/
def balanceAt (k : PrimTy.uint.Denote) : SRef Balances (.prim .uint) :=
  ⟨"balances", rfl, .key k .nil⟩

/-- `Balances.five` answers `5` for every key, by its default alone: it has no entry. -/
theorem five_reads_five (k : PrimTy.uint.Denote) :
    Balances.five.find (balanceAt k) = some (.prim (PrimTy.ofLit .uint 5 rfl)) := by
  simp [Storage.find, SVal.find_eq_findM, balanceAt, Balances.five, SFields.get_cons, SVal.findM,
    SMap.toList, Semantics.lookupBy]

/-- `Balances.dup` answers every key as the initial storage does, although its
repeated key makes it unreachable (`map_dup_key_not_reachable`). -/
theorem dup_reads_init (k : PrimTy.uint.Denote) :
    Balances.dup.find (balanceAt k) = (Storage.init Balances).find (balanceAt k) := by
  by_cases h : k = PrimTy.ofLit .uint 1 rfl
  · subst h; decide +kernel
  · simp [Storage.find, SVal.find_eq_findM, balanceAt, Balances.dup, Storage.init,
      SFields.dflt_get, SVal.dflt_map, SVal.dflt_prim, SFields.get_cons, SVal.findM, SMap.toList, Semantics.lookupBy, h]

/-- info: 'Solidity.Examples.MutationKills.TypingRuns.entries_ordinaryDefault' depends on axioms: [propext] -/
#guard_msgs in #print axioms entries_ordinaryDefault
/-- info: 'Solidity.Examples.MutationKills.TypingRuns.liveInv_holdsT_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms liveInv_holdsT_iff
/-- info: 'Solidity.Examples.MutationKills.TypingRuns.assignNew_mem_ctSafe' depends on axioms: [propext] -/
#guard_msgs in #print axioms assignNew_mem_ctSafe
/-- info: 'Solidity.Examples.MutationKills.TypingRuns.callReceiver_push_ctSafe' depends on axioms: [propext] -/
#guard_msgs in #print axioms callReceiver_push_ctSafe
/-- info: 'Solidity.Examples.MutationKills.TypingRuns.send_ctSafe' depends on axioms: [propext] -/
#guard_msgs in #print axioms send_ctSafe
/-- info: 'Solidity.Examples.MutationKills.TypingRuns.revert_ctSafe' depends on axioms: [propext] -/
#guard_msgs in #print axioms revert_ctSafe
/-- info: 'Solidity.Examples.MutationKills.TypingRuns.assignMem_ctSafe' depends on axioms: [propext] -/
#guard_msgs in #print axioms assignMem_ctSafe
/-- info: 'Solidity.Examples.MutationKills.TypingRuns.deleteMem_ctSafe' depends on axioms: [propext] -/
#guard_msgs in #print axioms deleteMem_ctSafe
/-- info: 'Solidity.Examples.MutationKills.TypingRuns.five_reads_five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms five_reads_five
/-- info: 'Solidity.Examples.MutationKills.TypingRuns.dup_reads_init' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dup_reads_init

end Solidity.Examples.MutationKills.TypingRuns
