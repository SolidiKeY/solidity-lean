import Solidity.Semantics.Nondeterminism.ForkAgreement
import Solidity.Semantics.Nondeterminism.ForkStipend
import Solidity.Semantics.Nondeterminism.SourceWitness

/-!
# Mutation kills: nondeterminism and the fork parameter

Each theorem states a property of a definition of `Semantics/Nondeterminism/`
(`Fork`, `ForkAgreement`, `ForkStipend`, `SourceWitness` or `Split`) that fails under a
one-change mutant of that definition, although the modules importing the definition still
checked under it (protocol of `docs/audits/direction-tools/mutation-run/`).  The docstrings
name the change.
-/

namespace Solidity.Examples.MutationKills.SemNondeterminism

open Solidity.Roadmap
open Solidity.Semantics.Nondeterminism

/-! ## Forks and their constants -/

/-- Only Osaka has an EVM pin: no other named fork, and no draft, passes for it.
Mutant: `Fork.toEvm?` also sends `amsterdam` to Osaka. -/
theorem toEvm?_eq_some {f : Fork} {g : Evm.Fork} (h : f.toEvm? = some g) : f = .osaka := by
  cases f <;> first | rfl | cases h

/-- Osaka's access costs are EIP-2929's: `COLD_SLOAD_COST` 2100,
`COLD_ACCOUNT_ACCESS_COST` 2600 and `WARM_STORAGE_READ_COST` 100.
Mutants: each constant plus one. -/
theorem osaka_access_costs : ForkSpec.osaka.gas.coldSload = 2100 ∧
    ForkSpec.osaka.gas.coldAccount = 2600 ∧ ForkSpec.osaka.gas.warmAccess = 100 :=
  ⟨rfl, rfl, rfl⟩

/-- Osaka's constant for the `SSTORE` sentry is EIP-2200's 2300. This pins the constant, not the
failure of the instruction.  Mutant: 2301. -/
theorem osaka_sstoreSentry : ForkSpec.osaka.gas.sstoreSentry = 2300 := rfl

/-- The Prague instance is tagged Prague and lacks one Osaka precompile only, P-256
verification (EIP-7951).  Mutants: the tag `cancun`; `modexp` missing too. -/
theorem prague_precompile (p : Evm.Precompile) : ForkSpec.prague.fork = .prague ∧
    (ForkSpec.prague.precompile p = true ↔ p ≠ .p256Verify) :=
  ⟨rfl, bne_iff_ne⟩

/-- Osaka with `SLOTNUM` does not claim to be a named fork.  Mutant: the tag `amsterdam`. -/
theorem osakaWithSlotnum_custom : ForkSpec.osakaWithSlotnum.fork = .custom := rfl

/-- The pre-Paris control has every block field but `prevrandao` and `slotnum`.
Mutants: it has `slotnum`; it lacks `basefee`. -/
theorem difficultyControl_has (f : EnvField) :
    ForkSpec.difficultyControl.has f = true ↔ f ≠ .prevrandao ∧ f ≠ .slotnum := by
  cases f <;> decide

/-- The pin of a fork carries that fork's call depth, stack limit and call stipend.
Mutants: depth and stack limit swapped; the `SSTORE` sentry as the stipend. -/
theorem pin?_limits {F : ForkSpec} {P : Evm.Pin} (h : F.pin? = some P) :
    P.callDepth = F.callDepth ∧ P.stackLimit = F.stackLimit ∧ P.stipend = F.gas.callStipend := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨rfl, rfl, rfl⟩

/-- Of a gas amount that is a multiple of the fork's own `forwardDivisor`, the cap
`ForkSpec.forward` is all but one part in `forwardDivisor` (EIP-150's rule). This computes the cap,
not what a call then forwards.
Mutant: Osaka's divisor 64 at every fork. -/
theorem forward_mul (F : ForkSpec) (h : 0 < F.gas.forwardDivisor) (k : Nat) :
    F.forward (F.gas.forwardDivisor * k) = F.gas.forwardDivisor * k - k := by
  rw [ForkSpec.forward, Nat.mul_div_cancel_left k h]

/-! ## Block environments -/

/-- `block.timestamp` of a Yul environment is its timestamp.
Mutant: `BlockEnv.timestamp` reads the block number. -/
theorem ofViews_timestamp (v : Yul.Views.Environment) :
    (BlockEnv.ofViews v).timestamp = v.timestamp := rfl

/-- `blockhash` is zero for a block older than the fork's own window.
Mutant: Osaka's window at every fork. -/
theorem blockhash_old {F : ForkSpec} (e : BlockEnv F) (q : Word)
    (h : F.blockhashWindow < e.number.val - q.val) : (e.blockhash q).val = 0 := by
  rw [BlockEnv.blockhash, if_neg fun hq => Nat.not_le_of_lt h hq.2]

/-- `blobhash` has no reading at a fork without blobs (EIP-4844; the model gates on
`blobbasefee`, EIP-7516).
Mutants: gated on `basefee`; zero instead of no reading. -/
theorem blobhash?_none {F : ForkSpec} (e : BlockEnv F) (i : Word)
    (h : F.has .blobbasefee = false) : e.blobhash? i = none := by
  rw [BlockEnv.blobhash?, h]
  rfl

/-- In the constant environment every past block hash is the constant.
Mutant: they are zero. -/
theorem const_historicalHash (F : ForkSpec) (w q : Word) :
    (BlockEnv.const F w).historicalHash q = w := rfl

/-- In the constant environment the transaction carries no blob, so at a fork with blobs
`blobhash` answers zero.
Mutant: it carries the blob hash `w`. -/
theorem const_blobhash? (F : ForkSpec) (w i : Word) (h : F.has .blobbasefee = true) :
    (BlockEnv.const F w).blobhash? i = some ⟨0, by decide⟩ := by
  rw [BlockEnv.blobhash?, if_pos h]
  rfl

/-- Under Osaka each `BlockField` except `difficulty` and `slotnum` reads the Yul
environment's field of the same name (`block.timestamp` is not a `BlockField`).
Mutants: `block.coinbase` reads `origin`, `block.number` the timestamp, `block.prevrandao`
the old difficulty; `block.basefee` and `block.blobbasefee` swapped. -/
theorem blockField?_ofViews (v : Yul.Views.Environment) :
    (BlockEnv.ofViews v).blockField? .coinbase = some (v.read .coinbase) ∧
    (BlockEnv.ofViews v).blockField? .number = some (v.read .number) ∧
    (BlockEnv.ofViews v).blockField? .prevrandao = some (v.read .prevrandao) ∧
    (BlockEnv.ofViews v).blockField? .gaslimit = some (v.read .gaslimit) ∧
    (BlockEnv.ofViews v).blockField? .chainid = some (v.read .chainid) ∧
    (BlockEnv.ofViews v).blockField? .basefee = some (v.read .basefee) ∧
    (BlockEnv.ofViews v).blockField? .blobbasefee = some (v.read .blobbasefee) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- At `osakaWithSlotnum`, the instance with a slot number, `block.slotnum` reads it.
Mutant: it reads the difficulty. -/
theorem blockField?_slotnum (e : BlockEnv ForkSpec.osakaWithSlotnum) :
    e.blockField? .slotnum = some (e.read .slotnum rfl) :=
  e.field?_slotnum_withSlotnum

/-! ## Allowed environments and forked languages -/

/-- In an allowed environment time does not run backwards from action to action.
Mutant: `EnvChoice.Allowed` without the chain premise. -/
theorem allowed_timestamp_le {F : ForkSpec} {e : EnvChoice F} (h : e.Allowed) {i j : Nat}
    (hij : i ≤ j) : (e.block i).timestamp.val ≤ (e.block j).timestamp.val :=
  (h.2 i j hij).2.1

/-- In an allowed environment no precompile has code.
Mutant: `EnvChoice.Allowed` without the session's premises. -/
theorem allowed_precompile_noCode {F : ForkSpec} {e : EnvChoice F} (h : e.Allowed)
    (s : List Event) {a : Address} (ha : Address.Precompile a) : e.session.hasCode s a = false :=
  h.1.2.1 s a ha

/-- A session-only language at a fork asks for the chain premise.
Mutant: `SplitSpec.forked` allows every block sequence. -/
theorem forked_allowed_chain (L : SplitSpec) (toEnv : SessionEnv → L.Env) {F : ForkSpec}
    {e : EnvChoice F} (h : ((L.forked toEnv).at F).Allowed e) : e.Chain :=
  h.1

/-- Adding the fork parameter admits no resource bound the language refuses.
Mutant: `SplitSpec.forked` admits every bound. -/
theorem forked_admissible (L : SplitSpec) (toEnv : SessionEnv → L.Env) (F : ForkSpec) {r : L.Res}
    (h : ((L.forked toEnv).at F).Admissible r) : L.Admissible r :=
  h

/-- Adding the fork parameter keeps the declaration of the programs that read a
compiler-dependent value.  Mutants: `SplitSpec.forked` or `ForkedSplit.at` declares none. -/
theorem forked_readsD1 (L : SplitSpec) (toEnv : SessionEnv → L.Env) (F : ForkSpec) (p : L.Prog) :
    ((L.forked toEnv).at F).readsD1 p = L.readsD1 p := rfl

/-! ## The stipend rule -/

/-- A fork whose stipend is below its own reserve accepts no `receive` body at all.
Mutants: `costModel` or `stipendRule` uses Osaka's cost model at every fork. -/
theorem stipendRule_reserve (F : ForkSpec) {C : Contract} (b : Stipend.Body C)
    (h : F.gas.callStipend < F.stipendReserve) : ¬ (F.stipendRule C).fits b := by
  show ¬ Stipend.fitsWith ⟨F.stipendUnit, F.stipendReserve⟩ F.gas.callStipend b = true
  unfold Stipend.fitsWith
  split
  · simp only [decide_eq_true_eq]
    omega
  · exact Bool.false_ne_true

/-- The control fork without a stipend has the stipend constant `0`.  Mutant: one unit. -/
theorem noStipend_callStipend : ForkSpec.noStipend.gas.callStipend = 0 := rfl

/-! ## The compiler's choice and the source witnesses -/

/-- The constant oracle gives one answer at every read, first or later.
Mutant: only the first read answers `w`, later ones answer zero. -/
theorem gasOracle_const_read (w : Word) (h : List Event) (n : Nat) (k : OracleRead) :
    (GasOracle.const w).read h n k = w := rfl

/-- A language given without a compiler's choice declares no program that reads a
compiler-dependent value.  Mutant: `SplitSpec.const` declares every program. -/
theorem const_readsD1 (L : Lang Event Outcome) (p : L.Prog) :
    (SplitSpec.const L).readsD1 p = false := rfl

/-- The empty artifact table has no contract, and its main position is the first.
Mutant: the main position is 1. -/
theorem artifact_empty : Artifact.empty.contracts = [] ∧ Artifact.empty.main = 0 := ⟨rfl, rfl⟩

open SourceWitness Solidity.Source Solidity.Source.SemanticsExamples in
/-- `x = 1; return ++x + x;` returns `3` at the program's own pipeline, which is legacy.
Mutant: `orderProg` asks for via-IR, where it returns `4`. -/
theorem orderProg_own : ((sourceLang EB).sem orderProg (envA callG) (30 : Nat)).final =
    some (.success (wordBytes (toWord 3))) :=
  order_legacy

/-- The constant witness program asks for legacy.  Mutant: via-IR. -/
theorem constProg_pipeline : SourceWitness.constProg.pipeline = .legacy := rfl

/-- The witness session issues no request after the first.  Mutant: it repeats the request once. -/
theorem envA_oneRequest (input : Bytes) : (SourceWitness.envA input).OneRequest :=
  fun _ _ hi => if_neg (Nat.ne_of_gt hi)

end Solidity.Examples.MutationKills.SemNondeterminism

/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.toEvm?_eq_some' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.toEvm?_eq_some
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.osaka_access_costs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.osaka_access_costs
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.osaka_sstoreSentry' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.osaka_sstoreSentry
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.prague_precompile' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.prague_precompile
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.osakaWithSlotnum_custom' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.osakaWithSlotnum_custom
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.difficultyControl_has' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.difficultyControl_has
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.pin?_limits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.pin?_limits
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.forward_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.forward_mul
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.ofViews_timestamp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.ofViews_timestamp
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.blockhash_old' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.blockhash_old
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.blobhash?_none' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.blobhash?_none
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.const_historicalHash' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.const_historicalHash
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.const_blobhash?' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.const_blobhash?
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.blockField?_ofViews' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.blockField?_ofViews
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.blockField?_slotnum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.blockField?_slotnum
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.allowed_timestamp_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.allowed_timestamp_le
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.allowed_precompile_noCode' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.allowed_precompile_noCode
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.forked_allowed_chain' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.forked_allowed_chain
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.forked_admissible' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.forked_admissible
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.forked_readsD1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.forked_readsD1
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.stipendRule_reserve' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.stipendRule_reserve
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.noStipend_callStipend' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.noStipend_callStipend
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.gasOracle_const_read' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.gasOracle_const_read
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.const_readsD1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.const_readsD1
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.artifact_empty' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.artifact_empty
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.orderProg_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.orderProg_own
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.constProg_pipeline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.constProg_pipeline
/-- info: 'Solidity.Examples.MutationKills.SemNondeterminism.envA_oneRequest' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.SemNondeterminism.envA_oneRequest
