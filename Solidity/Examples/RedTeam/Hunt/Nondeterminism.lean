import Solidity.Precompiles.Osaka
import Solidity.Semantics.Nondeterminism.ForkAgreement
import Solidity.Semantics.Nondeterminism.ForkStipend
import Solidity.Semantics.Nondeterminism.SourceWitness

/-!
# Hunt: the split and forked semantics of `Solidity/Semantics/Nondeterminism/`

"Expected" is solc 0.8.38 (legacy and via-IR, optimizer off and on) run on `@ethereumjs/evm`, at
Osaka unless said otherwise. These runs are not repeated in Lean. I found no false theorem in
the area: the defects are in the definitions the theorems speak of, and in what the headers say of them.

## Defects

1. **A payment to a precompile (`Precompile`).** `payable(address(0x100)).transfer(0)` reverts on
   Osaka, where P256VERIFY costs more than the stipend, and succeeds on Prague, which has no such
   precompile. The source succeeds at both, and `sourceForked_blind` says that the fork does not
   matter. `SessionEnv.CodelessSucceeds` forces the answer, since a precompile has no code. At
   `address(1)` both forks revert. The run also breaks the recorded decision that precompiles are never
   environment code (`docs/solidity-scope.md`) and `Lang.PrecompilesFixed` (`not_fixed`). *Fix:*
   answer a precompile call from the fork's table and gas.
2. **A `receive` that the stipend rule rejects runs (`Receive`).** `Roadmap/Evm.lean` says of
   `StipendRule` that "the source semantics fails the payment for every other body". `pay` in
   `Source/Eval.lean` reads no rule: a `receive` that writes storage succeeds under `transfer`.
   Expected: the `transfer` reverts. The gap is recorded (`docs/coverage-plan.md`, S03); the
   witness is new. *Fix:* a rule on source bodies (`SourceSpec.stipendFits`), read by `pay`.
3. **A constructor reads `block.timestamp == 0` (`Time`).** `SrcProg.glob` sets the time to `0` and only
   the transaction runners replace it. Expected: the time of the deployment's block. No environment
   field holds it. The constant is recorded in `docs/feature-work/semantics-extensions.md`; what a
   constructor sees is new. *Fix:* give the deployment a block.
4. **The source reads a time, but not the block's (`Time`).** The header of `Source.lean` says that it
   "reads no block field yet". It reads `Request.timestamp`, which `EnvChoice.Chain` does not bound,
   so time can run backwards in an allowed session. That the two times are unrelated is recorded in
   `docs/feature-work/semantics-extensions.md`; the consequence is new. *Fix:* read the block's.
5. **The original rule admitted a body above the stipend (`Gas`).** It counted a checked `-x`
   as one unit. For 34 signs, the solc runs measured 4248 gas (legacy), 2368 (legacy, optimized),
   3451 (via-IR) and 1921 (via-IR, optimized). The first three exceed 2300. `Gas.rejected` pins
   the revised three-unit charge's rejection at 108 units. The repository compiler still owes
   `StipendRule.Fitted` for the bodies the rule admits.
6. **Block environments that no chain gives (`Blocks`).** `coinbase` and `origin` may exceed 160 bits,
   and two actions in one block may disagree on `coinbase`, `prevrandao` and a past `blockhash`. A
   universal statement stays sound and is stronger than needed. The same gap for timestamps is
   recorded. *Fix:* type the two fields as addresses, and make the block-level fields and the
   historical hashes constant within a block number.
7. **`block.prevrandao` before Paris (`Blocks`).** It has no reading in the pre-Paris control. solc
   for `london` accepts it, warns, and emits `DIFFICULTY`. *Fix:* map it to `difficultyField`.
8. **`SoundAtOracle` accepts a target that is no execution (`Oracle`).** `OracleTarget` has no
   consistency field, so its runs may contradict each other, each with an oracle to match. The free
   oracle is recorded; the inconsistent target is new. *Fix:* an order on the bounds,
   `Prefixes.Consistent`, and oracles that agree along it.

`Gas.ignores_schedule` and `Vacuity.holdsOn_nil` record two limits: the stipend rule does not read the
cold costs of the fork (`Fork.lean` says so), and `HoldsOn` at the empty list says nothing.

## Attacks refuted

- The Yul agreement misses no Osaka block but those of defect 6 (`Blocks.ofViews_onto`).
- A larger stipend never rejects a body that a smaller one admits (`Gas.monotone`).
- For the source, completed runs of a target sound at its oracle agree if their resources are
  admissible (`Oracle.source_agree`).
- `HoldsOn` is not empty for the source at any fork (`Vacuity.holdsOn_not_empty`), the premises of
  `holdsOn_of_forkBlind` hold for it (`Vacuity.osaka_decides`), and the non-vacuity witnesses run
  with the real Keccak-256 too (`Vacuity.real_hash`).
-/

namespace Solidity.HuntNondeterminism

open Solidity.Roadmap Solidity.Source Solidity.Source.Examples Solidity.Source.SemanticsExamples
open Solidity.Semantics.Nondeterminism Solidity.Semantics.Nondeterminism.SourceWitness

/-- A forked environment: a session and the block of each action. -/
def forked (F : ForkSpec) (s : SessionEnv) (b : Nat → BlockEnv F) : EnvChoice F := ⟨s, b⟩

theorem forked_allowed {E : Source.Env} (F : ForkSpec) {s : SessionEnv} (h : s.Allowed) (b : BlockEnv F) :
    (sourceForked E).Allowed F (forked F s fun _ => b) := ⟨EnvChoice.chain_const _ _, h⟩

/-- The final outcome of `sourceForked`, at any fork, pipeline, artifact, oracle and block. -/
def outcomeAt {E : Source.Env} (P : SrcProg E) (F : ForkSpec) (c : CompilerChoice) (e : EnvChoice F) :
    Option Outcome := ((sourceForked E).sem F c P e (30 : Nat)).final

/-- It is computed from the pipeline and the session alone. -/
theorem outcomeAt_eq {E : Source.Env} (P : SrcProg E) (F : ForkSpec) (c : CompilerChoice)
    (s : SessionEnv) (b : Nat → BlockEnv F) :
    outcomeAt P F c (forked F s b) = (sessionAt { P with pipeline := c.pipeline } s 30).final := rfl

/-- What a `HoldsOn` statement says of one run. -/
theorem holdsOn_run {L : ForkedSplit} {forks : List ForkSpec} {art : ForkSpec → Pipeline → Artifact}
    {p : L.Prog} {Φ : Prefix Event Outcome → Prop} (h : L.HoldsOn forks art p Φ) {F : ForkSpec}
    (hF : F ∈ forks) (q : Pipeline) (g : GasOracle) {e : EnvChoice F} (he : L.Allowed F e) {r : L.Res}
    (hr : L.Admissible F r) : Φ (L.sem F ⟨q, art F q, g⟩ p e r) := h F hF q g e he r hr

def returned (n : Nat) : Option Outcome := some (.success (wordBytes (toWord n)))

namespace Precompile

def target : Address := addr 0x100

/-- `payable(address(0x100)).transfer(0); return 7;` -/
def gPay : RBody EB := ⟨[], [uint], false, [uint], [uint],
  .stmt (.expr (.transfer (.payable (.addressLit [1, 0, 0])) (lit 0)))
    (.stmt (.retVal rfl (lit 7) rfl) .nil), []⟩

def prog : SrcProg EB := ⟨progWith gPay, .legacy, zeroFixed, "C"⟩

/-- Actual: at every fork, choice and block the payment succeeds. -/
theorem succeeds (F : ForkSpec) (c : CompilerChoice) (b : Nat → BlockEnv F) :
    outcomeAt prog F c (forked F (envA callG) b) = returned 7 := by
  rw [outcomeAt_eq]
  cases c.pipeline <;> decide +kernel

/-- Actual: no allowed environment refuses a call to a precompile. -/
theorem forced {e : SessionEnv} (h : e.Allowed) {a : Address} (ha : Address.Precompile a)
    (l : List Event) (v : Word) (i : Bytes) (s : Bool) :
    e.callee (l ++ [.call a v i s]) = .answer (.success []) :=
  h.2.2 l a v i s (h.2.1 l a ha)

/-- Actual: the call is an event, against the obligation `Lang.PrecompilesFixed`. -/
theorem not_fixed : ¬ (sourceLang EB).PrecompilesFixed := fun h =>
  h prog (envA callG) (30 : Nat) target (word 0) [] false
    (show _ ∈ (sessionAt prog (envA callG) 30).events by decide +kernel) rfl

/-- Expected: Osaka has a precompile there and Prague does not. -/
theorem forks_differ : Evm.Precompile.ofAddress? target.val = some .p256Verify ∧
    ForkSpec.osaka.precompile .p256Verify = true ∧ ForkSpec.prague.precompile .p256Verify = false :=
  ⟨by decide, rfl, rfl⟩

/-- Expected: its gas on Osaka is above the stipend, as `ecrecover_exceeds_stipend` says of `address(1)`. -/
theorem runs_out (i : Bytes) :
    ForkSpec.osaka.gas.callStipend < Precompiles.Osaka.fixed.precompileGas .p256Verify i :=
  show 2300 < 6900 by decide

end Precompile

namespace Receive

def tX : Syn (.part false) := .stateVar u256 none none none false "x" .none
def tCtor : Syn (.part false) := .constructor .nil .nil false none (.block .nil)
def tReceive : Syn (.part false) := .receive true true .nil false none (.some (.block .nil))

def E : Source.Env := (Syn.unit (.cons (.contract false "C" .none .nil
  (.cons tX (.cons tCtor (.cons tReceive (.cons (fn "g" .nil pUint) .nil))))) .nil)).env

def dX : Decl := ⟨.stateVar, "x", some "C", false, tX⟩
theorem dX_ty : dX.varTy E = some uint := by decide

def num {Γ : RCtx} (k : Nat) (h : (Q.ofInt k).FitsInt IntTy.u256 := by decide) : RExpr E Γ uint :=
  .conv (.const (Q.ofInt k)) (.inl (lit_ok _ _ k h))

def set {R : List STy} {Γ : RCtx} (e : RExpr E Γ uint) : RStmt E R false .body Γ Γ :=
  .expr (.assign (.state dX dX_ty rfl) e)

/-- `C` with the given constructor, `receive` and `g` bodies. -/
def prog (ctor : Option (RBody E)) (g : RBody E) : SrcProg E where
  prog := {
    body := fun d => match d.kind, d.name with
      | .receive, _ => some ⟨[], [], false, [], [], .stmt (set (num 1)) .nil, []⟩
      | .function, "g" => some g
      | _, _ => none
    consts := fun _ => none
    inits := fun _ => []
    ctor := fun _ => ctor
    ctorLocals := fun _ => []
    baseArgs := fun _ => []
    contracts := ["C"] }
  pipeline := .legacy
  fixed := zeroFixed
  main := "C"

/-- `payable(address(this)).transfer(0); return x;` -/
def gSelf : RBody E := ⟨[], [uint], false, [uint], [uint],
  .stmt (.expr (.transfer (.payable (.this "C")) (num 0)))
    (.stmt (.retVal rfl (.state dX dX_ty) rfl) .nil), []⟩

/-- Actual: `receive` writes storage and `transfer` succeeds, at every fork and choice. -/
theorem succeeds (F : ForkSpec) (c : CompilerChoice) (b : Nat → BlockEnv F) :
    outcomeAt (prog none gSelf) F c (forked F (envA callG) b) = returned 1 := by
  rw [outcomeAt_eq]
  cases c.pipeline <;> decide +kernel

/-- Expected: the stipend is not above the `SSTORE` sentry. -/
theorem sentry : ForkSpec.osaka.gas.callStipend ≤ ForkSpec.osaka.gas.sstoreSentry := by decide

/-- Expected: the stipend rule of every fork rejects a body that starts with a storage write. -/
theorem rejected (F : ForkSpec) {C : Contract} {T : Ty} {out : Ctx} (l : Loc C [] T) (r : Src C [] T)
    (P : Solidity.Prog C [] out) : ¬ (F.stipendRule C).fits ⟨.cons (.assign l r) P⟩ := by
  show ¬ Stipend.fitsWith _ _ _ = true
  simp only [Stipend.fitsWith, Stipend.progCost, Stipend.stmtCost, Stipend.addC,
    Option.bind_eq_bind, Option.bind_none, Bool.false_eq_true, not_false_eq_true]

end Receive

namespace Time

def now {E : Source.Env} {Γ : RCtx} : RExpr E Γ uint := .magic .block "timestamp" rfl

/-- `constructor() { x = block.timestamp; }` with `g() { return x; }` -/
def atDeploy : SrcProg Receive.E := Receive.prog
  (some ⟨[], [], false, [], [], .stmt (Receive.set now) .nil, []⟩)
  ⟨[], [uint], false, [uint], [uint],
    .stmt (.retVal rfl (.state Receive.dX Receive.dX_ty) rfl) .nil, []⟩

/-- `g() { return block.timestamp; }` -/
def atCall : SrcProg EB :=
  ⟨progWith ⟨[], [uint], false, [uint], [uint], .stmt (.retVal rfl now rfl) .nil, []⟩,
    .legacy, zeroFixed, "C"⟩

/-- `envA callG`, with one request at each of the given times. -/
def calls (ts : List Word) : SessionEnv :=
  { envA callG with requests := fun _ i => ts[i]?.map fun t => .request ⟨user, addr 0, word 0, t, callG⟩ }

theorem calls_allowed (ts : List Word) : (calls ts).Allowed := envA_allowed callG

/-- Actual: the environment `deploy` runs in has time `0`, for every program and session. -/
theorem deploy_time {E : Source.Env} (P : SrcProg E) (s : SessionEnv) : (P.glob s).timestamp = word 0 := rfl

/-- Actual: a contract called at time 9 has stored deployment time 0, whatever the blocks. -/
theorem deployed_at_zero (F : ForkSpec) (c : CompilerChoice) (b : Nat → BlockEnv F) :
    outcomeAt atDeploy F c (forked F (calls [word 9]) b) = returned 0 := by
  rw [outcomeAt_eq]
  cases c.pipeline <;> decide +kernel

/-- Actual: a call reads the request's time, not the block's. -/
theorem reads_request (F : ForkSpec) (c : CompilerChoice) (b : Nat → BlockEnv F) :
    outcomeAt atCall F c (forked F (calls [word 9]) b) = returned 9 := by
  rw [outcomeAt_eq]
  cases c.pipeline <;> decide +kernel

/-- The times of the transactions of a history. -/
def times (l : List Event) : List Nat := l.filterMap fun
  | .tx _ _ _ t _ _ => some t.val
  | _ => none

/-- Actual: the chain premise holds and time runs backwards. -/
theorem backwards (F : ForkSpec) (c : CompilerChoice) (b : BlockEnv F) :
    (sourceForked EB).Allowed F (forked F (calls [word 9, word 5]) fun _ => b) ∧
      times ((sourceForked EB).sem F c atCall (forked F (calls [word 9, word 5]) fun _ => b)
        (30 : Nat)).events =
        [9, 5] ∧
      outcomeAt atCall F c (forked F (calls [word 9, word 5]) fun _ => b) = returned 5 := by
  refine ⟨forked_allowed F (calls_allowed _) b, ?_, ?_⟩
  · show times (sessionAt { atCall with pipeline := c.pipeline } (calls [word 9, word 5]) 30).events = _
    cases c.pipeline <;> decide +kernel
  · rw [outcomeAt_eq]
    cases c.pipeline <;> decide +kernel

/-- The times of the transactions do not decrease. -/
def Steady (x : Prefix Event Outcome) : Prop := (times x.events).Pairwise (· ≤ ·)

/-- So "time does not decrease" is no `HoldsOn` statement, at any list of forks but the empty one. -/
theorem not_monotone {F : ForkSpec} {forks : List ForkSpec} (hF : F ∈ forks)
    (art : ForkSpec → Pipeline → Artifact) :
    ¬ (sourceForked EB).HoldsOn forks art atCall Steady := by
  intro h
  obtain ⟨ha, ht, _⟩ := backwards F ⟨.legacy, art F .legacy, GasOracle.const (word 0)⟩
    (.const F (word 0))
  have hp := holdsOn_run h hF .legacy (GasOracle.const (word 0)) ha (r := (30 : Nat)) trivial
  rw [Steady, ht] at hp
  revert hp
  decide

end Time

namespace Blocks

/-- Actual: an allowed environment has a coinbase and an origin of more than 160 bits, which no
Yul environment has. -/
theorem wide_address (s : SessionEnv) (hs : s.Allowed) : ∃ e : EnvChoice ForkSpec.osaka, e.Allowed ∧
    ∀ i (v : Yul.Views.Environment),
      (e.block i).field? .coinbase ≠ (BlockEnv.ofViews v).field? .coinbase ∧
      (e.block i).field? .origin ≠ (BlockEnv.ofViews v).field? .origin := by
  refine ⟨forked _ s fun _ => .const _ (word (2 ^ 160)), ⟨hs, EnvChoice.chain_const _ _⟩,
    fun _ v => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact absurd (congrArg Fin.val (Option.some.inj h)) (Nat.ne_of_gt v.coinbase.isLt)
  · exact absurd (congrArg Fin.val (Option.some.inj h)) (Nat.ne_of_gt v.origin.isLt)

/-- Refuted: the width is the only difference. Every
other Osaka block is that of a Yul environment. -/
theorem ofViews_onto (b : BlockEnv ForkSpec.osaka) (hc : (b.read .coinbase rfl).val < 2 ^ 160)
    (ho : (b.read .origin rfl).val < 2 ^ 160) : ∃ v, BlockEnv.ofViews v = b := by
  refine ⟨⟨⟨_, hc⟩, ⟨_, ho⟩, b.number, b.timestamp, b.read .prevrandao rfl, b.read .gaslimit rfl,
    b.read .chainid rfl, b.read .basefee rfl, b.read .blobbasefee rfl, b.read .gasprice rfl,
    b.historicalHash, b.blobHashes⟩, ?_⟩
  rcases b with ⟨read, hist, blobs⟩
  simp only [BlockEnv.ofViews, BlockEnv.mk.injEq, and_true]
  funext f h
  cases f <;> first | rfl | cases h

/-- Block 1 at time 1, whose beneficiary, randomness and hash of block 0 are `w`. -/
def one (w : Word) : BlockEnv ForkSpec.osaka where
  read f _ := match f with
    | .coinbase | .prevrandao => w
    | _ => word 1
  historicalHash _ := w
  blobHashes := []

/-- Actual: two actions in block 1 with one timestamp disagree on the beneficiary, the randomness
and the hash of block 0, and the chain premise holds. -/
theorem torn_block (s : SessionEnv) (hs : s.Allowed) : ∃ e : EnvChoice ForkSpec.osaka, e.Allowed ∧
    (e.block 0).number = (e.block 1).number ∧ (e.block 0).timestamp = (e.block 1).timestamp ∧
    (e.block 0).field? .coinbase ≠ (e.block 1).field? .coinbase ∧
    (e.block 0).field? .prevrandao ≠ (e.block 1).field? .prevrandao ∧
    (e.block 0).blockhash (word 0) ≠ (e.block 1).blockhash (word 0) :=
  ⟨⟨s, fun i => one (if i = 0 then word 0 else word 1)⟩,
    ⟨hs, fun _ _ _ => ⟨Nat.le_refl _, Nat.le_refl _, rfl⟩⟩, rfl, rfl,
    show (one (word 0)).field? .coinbase ≠ (one (word 1)).field? .coinbase by decide,
    show (one (word 0)).field? .prevrandao ≠ (one (word 1)).field? .prevrandao by decide,
    show (one (word 0)).blockhash (word 0) ≠ (one (word 1)).blockhash (word 0) by decide⟩

/-- Actual (`difficulty_control` at the source member): before Paris `block.prevrandao`
has no reading, where `block.difficulty` has one. -/
theorem prevrandao_missing (b : BlockEnv ForkSpec.difficultyControl) :
    b.blockField? .prevrandao = none ∧ b.blockField? .difficulty = some b.difficulty :=
  ⟨b.field?_of_not_has rfl, blockField_difficulty b⟩

end Blocks

namespace Gas

/-- `-(-(… x))`, `n` times. -/
def neg {C : Contract} {Γ : Ctx} (x : Val C Γ .int) : Nat → Val C Γ .int
  | 0 => x
  | n + 1 => .unop .neg rfl rfl (neg x n)

/-- `int x = 1; require(-(-(… x)) == x);` with 34 signs. -/
def body (C : Contract) : Stipend.Body C :=
  ⟨.cons (.declLocal .int (.user "x") (some (.simple (.lit 1 rfl))))
    (.cons (.require (.binop .eqB rfl rfl (neg (.simple (.local .here)) 34)
      (.simple (.local .here)))) .nil)⟩

/-- The Osaka rule rejects the checked negation receiver at 108 units. -/
theorem rejected (C : Contract) :
    Stipend.progCost (body C).prog = some 108 ∧ ¬(ForkSpec.osaka.stipendRule C).fits (body C) := by
  rw [ForkSpec.osaka_stipendRule]
  exact ⟨rfl, of_decide_eq_true rfl⟩

/-- Actual: the rule reads none of the fork's gas constants but the stipend. -/
theorem ignores_schedule (F : ForkSpec) (g : GasConstants) (h : g.callStipend = F.gas.callStipend)
    (C : Contract) : ({ F with gas := g } : ForkSpec).stipendRule C = F.stipendRule C := by
  simp only [ForkSpec.stipendRule, ForkSpec.costModel, h]

/-- Refuted: a larger stipend never rejects a body that a smaller one admits. -/
theorem monotone (F : ForkSpec) (g : GasConstants) (h : F.gas.callStipend ≤ g.callStipend)
    {C : Contract} {b : Stipend.Body C} (hb : (F.stipendRule C).fits b) :
    (({ F with gas := g } : ForkSpec).stipendRule C).fits b := by
  simp only [ForkSpec.stipendRule, Stipend.fitsWith, ForkSpec.costModel] at hb ⊢
  split at hb
  · simp only [decide_eq_true_eq] at hb ⊢
    exact Nat.le_trans hb h
  · cases hb

end Gas

namespace Oracle

open Controls

/-- A target that succeeds at bound 0 and reverts at every other, each time with an oracle to match. -/
def torn : OracleTarget :=
  ⟨Nat, fun _ => True, fun r => done (if r = 0 then ok else bad), fun r => pick (r == 0)⟩

/-- Actual: it is sound for the oracle-reading language, though its runs are no single execution. -/
theorem torn_sound : circularHonest.SoundAtOracle torn .legacy Artifact.empty () () ∧
    ¬ Prefixes.Consistent (R := Nat) torn.sem := by
  constructor
  · intro r _
    refine ⟨(0 : Nat), trivial, ?_⟩
    cases r <;> exact Prefix.Le.refl _
  · intro h
    have := (h 0 1 (by decide)).final_eq (o := ok) rfl
    revert this
    simp only [torn, done, ok, bad]
    intro h
    cases h

/-- Refuted where no oracle is read and any two source resources are comparable (`total`):
completed runs of a sound target agree if both target resources are admissible. -/
theorem blind_agree {L : SplitSpec} {p : L.Prog} (hb : L.OracleBlind p)
    (total : ∀ r r' : L.Res, L.resLE.le r r' ∨ L.resLE.le r' r) {T : OracleTarget} {q : Pipeline}
    {art : Artifact} {e : L.Env} (h : L.SoundAtOracle T q art p e) {r r' : T.Res}
    (hr : T.Admissible r) (hr' : T.Admissible r') {o o' : Outcome}
    (ho : (T.sem r).final = some o) (ho' : (T.sem r').final = some o') : T.sem r = T.sem r' := by
  have g := GasOracle.const (word 0)
  rw [SplitSpec.soundAtOracle_iff_fixed hb T q art e g] at h
  obtain ⟨s, _, hs⟩ := h r hr
  obtain ⟨s', _, hs'⟩ := h r' hr'
  have e₁ := hs.final_eq ho
  have e₂ := hs'.final_eq ho'
  rw [← e₁, ← e₂]
  rcases total s s' with hle | hle
  · exact ((L.consistent _ p e _ _ hle).final_eq (by rw [e₁]; exact ho)).symm
  · exact (L.consistent _ p e _ _ hle).final_eq (by rw [e₂]; exact ho')

/-- It applies to the source at every program: its resources are numbers, so `total` is
`Nat.le_total`. -/
theorem source_agree {E : Source.Env} (P : SrcProg E) {T : OracleTarget} {q : Pipeline} {art : Artifact}
    {e : SessionEnv} (h : (sourceSplit E).SoundAtOracle T q art P e) {r r' : T.Res}
    (hr : T.Admissible r) (hr' : T.Admissible r') {o o' : Outcome}
    (ho : (T.sem r).final = some o) (ho' : (T.sem r').final = some o') : T.sem r = T.sem r' :=
  blind_agree (L := sourceSplit E) (fun _ _ => rfl) Nat.le_total h hr hr' ho ho'

end Oracle

namespace Vacuity

/-- Refuted: `HoldsOn` for the source is not empty at any fork. It proves no false property. -/
theorem holdsOn_not_empty {E : Source.Env} (P : SrcProg E) {F : ForkSpec} {forks : List ForkSpec}
    (hF : F ∈ forks) (art : ForkSpec → Pipeline → Artifact) :
    ¬ (sourceForked E).HoldsOn forks art P fun _ => False := fun h =>
  h F hF .legacy (GasOracle.const (word 0)) _ (forked_allowed F (envA_allowed []) (.const F (word 0)))
    (0 : Nat) trivial

/-- Actual: at the empty list it proves every property. -/
theorem holdsOn_nil (L : ForkedSplit) (p : L.Prog) (art : ForkSpec → Pipeline → Artifact)
    (Φ : Prefix Event Outcome → Prop) : L.HoldsOn [] art p Φ := fun _ h => nomatch h

/-- Refuted: the source meets the premises of `holdsOn_of_forkBlind`, so Osaka decides every fork.
The runs of defect 1 show that the EVM does not agree. -/
theorem osaka_decides {E : Source.Env} (P : SrcProg E) (forks : List ForkSpec) (art : Pipeline → Artifact)
    {Φ : Prefix Event Outcome → Prop} (h : ((sourceForked E).at ForkSpec.osaka).HoldsBoth art P Φ) :
    (sourceForked E).HoldsOn forks (fun _ => art) P Φ :=
  ForkedSplit.holdsOn_of_forkBlind (sourceForked_blind E P)
    (fun _ _ he => ⟨EnvChoice.chain_const _ _, he.2⟩) (fun _ _ _ => trivial) h

/-- `zeroFixed` with the repository's Keccak-256. -/
def realFixed : Roadmap.Fixed := { zeroFixed with evm := Evm.withKeccak }

def constReal : SrcProg EB := { constProg with fixed := realFixed }

/-- The creation address of `user` at nonce 0. -/
def created : Address := addr 147329809070005425492752393403930177840879737320

theorem created_eq : realFixed.createAddress user ⟨0, by decide⟩ = created := by
  have h : Evm.beBytes 0 = [] := by rw [Evm.beBytes, if_pos rfl]
  apply Fin.ext
  simp only [Fixed.createAddress, Evm.Fixed.createAddress, h]
  decide +kernel

/-- `envA`, calling `C` at its real creation address. -/
def envReal (input : Bytes) : SessionEnv :=
  { envA [] with requests := fun _ i =>
    if i = 0 then some (.request ⟨user, created, word 0, word 0, input⟩) else none }

theorem envReal_allowed (input : Bytes) : (envReal input).Allowed := envA_allowed []

/-- Refuted: the witnesses of `sourceSplit_nonVacuous` do not depend on the constant hash. The call
data is the real selector of `g()`. -/
theorem real_hash (c : CompilerChoice) :
    ((sourceSplit EB).sem c constReal (envReal [0xe2, 0x17, 0x9b, 0x8e]) (30 : Nat)).final = returned 7 ∧
      ((sourceSplit EB).sem c constReal (envReal []) (30 : Nat)).final = some (.revert []) := by
  show (sessionFrom { constReal with pipeline := c.pipeline } _
      (realFixed.createAddress user ⟨0, by decide⟩) 30).final = _ ∧
    (sessionFrom { constReal with pipeline := c.pipeline } _
      (realFixed.createAddress user ⟨0, by decide⟩) 30).final = _
  rw [created_eq]
  cases c.pipeline <;> decide +kernel

end Vacuity

/-! Every theorem of this file uses at most the three standard axioms. -/

open Lean Elab Command in
run_elab do
  let mine := (← getEnv).constants.map₂.foldl (init := #[]) fun names name info =>
    match info with
    | .thmInfo _ => if (`Solidity.HuntNondeterminism).isPrefixOf name then names.push name else names
    | _ => names
  unless 30 ≤ mine.size do throwError "found {mine.size} theorems only"
  for target in mine do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntNondeterminism
