import Solidity.Correctness.Lowering.Sim.SessionLiftV4.SilentV2
import Solidity.Tools.RefuteFirst.Session

/-! # A panicking entry refutes `LiftV3`, and `Compilation.Names` hides it

**Claim.** `SessionLiftV3 D` and `SessionLiftV4 D` (in `loweringBySimulationV5` and
`loweringBySimulationV6`): a program elaborated from a unit is refined by its compilation.

**Two findings.**
* *The mismatch is real.* For `contract C { function f() public { assert(false); } }` the Source
  request reverts with the 36 bytes of `Panic(0x01)` (`source_events`), the lowered one with no data
  (`lowered_events`). So `LiftV3 D` fails for every `D` (`liftV3_refused`), given `Elaborates`.
* *The session lifts do not see it.* `Compilation.Names` asks a raw function for every
  `d : Decl` with `P.prog.body d = some rb`, and `Source.progOf` gives a body to every declaration
  that elaborates, whether the program declares it or not (`undeclared_body`). No compilation meets
  `Names` for an elaborated program (`names_refused`), so both lifts hold for every `D` with no
  content (`sessionLiftV3_vacuous`, `sessionLiftV4_vacuous`) and cannot be refuted.

**Culprit.** `SrcFun` (`Solidity/Goals/LoweringSession.lean`) does not ask that the program declares
`d`. With that asked (`DeclaredNames`) the contract above meets every premise, and the lift fails
for every `D` and every binding of bodies (`sessionLift_declared_refused`), given `Elaborates`.

**The hypothesis.** `Elaborates`, the one evaluation of the opaque raw elaborator needed: `f();`
elaborates to the call of `assert(false);`. A `#guard` runs it; no theorem proves it.

**Suggested fix.** Quantify `Names` over the program's declarations, together with a session that
carries panic data: the first alone makes the lifts false. No statement is changed here. -/

namespace Solidity.Examples.RedTeam.Statements.SessionLiftPanic

open Solidity.Goals.Shrink.Lowering
open Solidity.Roadmap (Event Outcome SessionEnv Fixed Address Request)
open Solidity.Roadmap.G49Final (Behaviour)
open Solidity.Semantics.IntrinsicSession (spec runOf Bound Frame Wire catalog)
open Solidity.ContractWorld (World Entry Role Handle)

/-! ## The refusal, for every diagram and compilation -/

section Refusal
variable (D : Diagram) {E : Source.Env} (P : Source.SrcProg E) (c : Compilation) (e : SessionEnv)
  (n : Nat) (allowed : e.Allowed) (deployed : SessionEnv.ToDeployed P.fixed e)
  (ready : (Behaviour.ofLang (spec P.fixed).lang ((spec P.fixed).ofWorld (loweredWorld c))).Ready e
    (transport D n))
include allowed deployed ready

/-- **The refusal**: at a ready horizon, a Source event the lowered history does not have at its
place refutes `LiftV3`, for every diagram and compilation. At `i = 1` it is the event after the
deployment: a request Source reverts with panic data and the lowered session shows otherwise. -/
theorem liftV3_refused_at {i : Nat} {ev : Event}
    (source : ((Source.sourceLangEvents E).sem P e n).events[i]? = some ev)
    (other : ((spec P.fixed).lang.sem (loweredWorld c) e (transport D n)).events[i]? ≠ some ev) :
    ¬ LiftV3 D P c := by
  rintro ⟨⟨pc, abs, need⟩, -⟩
  have sourceReady : (sourceBehaviourV2 D P.fixed P (loweredWorld c)).Ready (pc.envAbs e) n := by
    rw [abs]
    exact ⟨trivial, ready, trivial⟩
  have le := (pc.need_ok e n ⟨allowed, deployed⟩ sourceReady).2
  rw [abs, need] at le
  obtain ⟨tail, eq⟩ : ((Source.sourceLangEvents E).sem P e n).events <+:
    ((spec P.fixed).lang.sem (loweredWorld c) e (transport D n)).events := le.1
  obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.1 source
  exact other (by rw [← eq, List.getElem?_append_left lt, source])

end Refusal

/-! ## The outcomes of a lowered panic -/

open Lowering.V08.EnvironmentProjection (liftWord liftAddress requestContext)

/-- The outcome relation of the law admits every revert for a panic, whatever its data. -/
theorem matches_panic {out : Outcome} :
    Goals.IntrinsicSession.Matches (.error .panic) out ↔ ∃ d, out = .revert d :=
  ⟨fun ⟨_, d, h, _⟩ => ⟨d, h⟩, fun ⟨d, h⟩ => ⟨rfl, d, h, fun no => absurd rfl no⟩⟩

/-- **The law on a panic**: under the premises of `Laws.transacts`, a request whose frame panics
shows a revert; its data is not determined. -/
theorem law_panic {F : Fixed} {I : Roadmap.IntrinsicSpec} {V : Goals.IntrinsicSession.View I}
    (laws : Goals.IntrinsicSession.Laws F I V) {x : I.World} {en : I.lang.Env} {h : List Event}
    {n : Nat} {code : Goals.IntrinsicSession.Code} {cw : World code.catalog} {q : Request}
    {k : Fin code.contracts.length} {st : Storage (code.catalog k)}
    {entry : Entry (code.catalog k) Roadmap.Bytes}
    (allowed : I.lang.Allowed en) (boundary : V.Boundary x en h n ⟨code, cw⟩)
    (next : (I.session en).requests h n = some (.request q))
    (funded : Goals.IntrinsicSession.Funded F (I.session en) h q)
    (account : cw.accounts (liftAddress q.target) = some ⟨k, st⟩)
    (resolves : code.entry k q.input = some entry) (stays : Prog.callsBack true entry.body = false)
    (covered : (liftWord q.value).1 ≤
      (cw.funds (liftAddress q.sender)).1) :
    let frame := fun ext => (cw.atTime (liftWord q.timestamp)).transact
      fun w => w.call (⟨liftAddress q.target⟩ : Handle k) entry
        (requestContext q ext)
    (∀ ext, frame ext = frame []) → (frame []).2 = .error .panic →
    ∀ r, Goals.IntrinsicSession.Good I r → h <+: (I.lang.sem (I.ofWorld x) en r).events →
      (I.lang.sem (I.ofWorld x) en r).events = h ∨
        ∃ d, h ++ [.tx q.sender q.target q.value q.timestamp q.input (.revert d)] <+:
          (I.lang.sem (I.ofWorld x) en r).events := by
  intro frame same panics r good pre
  rcases (laws.transacts x en h n code cw q k st entry allowed boundary next funded account resolves
    stays covered same).2.1 r good pre with stop | ⟨out, shown, out_, -⟩
  · exact .inl stop
  · change Goals.IntrinsicSession.Matches (frame []).2 out at out_
    rw [panics] at out_
    obtain ⟨d, rfl⟩ := matches_panic.1 out_
    exact .inr ⟨d, shown⟩

section Frames
variable {contracts : List Contract} {main : Nat} {roles : Fin contracts.length → Role}
  {ctor : (k : Fin contracts.length) → Roadmap.Bytes → Option (Prog contracts[k] [] [])}
  {entry : (k : Fin contracts.length) → Roadmap.Bytes → Option (Entry contracts[k] Roadmap.Bytes)}
  {F : Fixed} {wire : Wire} {r : Bound} {e : SessionEnv}

open Solidity.Semantics.IntrinsicSession (request go run step deploy)

theorem go_frames {p : Frame (catalog contracts) → Prop}
    (calls : ∀ k b en, entry k b = some en → ∀ w (t : Handle k) ctx, p ⟨w, .call t en, ctx⟩) :
    ∀ (k : Nat) (h : List Event) (n : Nat) (w : World (catalog contracts)),
      ∀ f ∈ (go entry F wire r e h n w k).frames, p f
  | 0, _, _, _ => fun f hf => by cases hf
  | k + 1, h, n, w => by
    have one : ∀ a, ∀ f ∈ (step entry F wire r e h n w a).frames, p f := by
      intro a
      cases a with
      | credit => intro f hf; cases hf
      | request q =>
        simp only [step, request]
        repeat' split
        all_goals first
          | (intro f hf; cases hf; done)
          | (intro f hf; cases List.mem_singleton.1 hf; exact calls _ _ _ (by assumption) ..)
    simp only [go]
    repeat' split
    · intro f hf; cases hf
    · exact one _
    · exact fun f hf => (List.mem_append.1 hf).elim (one _ f) (go_frames calls k _ _ _ f)

/-- A property of every creation and call the code resolves holds of every executed frame. -/
theorem run_frames {p : Frame (catalog contracts) → Prop}
    (creates : ∀ k b body, ctor k b = some body → ∀ w self ctx, p ⟨w, .create k self body, ctx⟩)
    (calls : ∀ k b en, entry k b = some en → ∀ w (t : Handle k) ctx, p ⟨w, .call t en, ctx⟩) :
    ∀ f ∈ (run main roles ctor entry F wire .fresh e r).frames, p f := by
  have first_ : ∀ f ∈ (deploy main roles ctor F wire r e).frames, p f := by
    unfold deploy
    dsimp only
    repeat' split
    all_goals first
      | (intro f hf; cases hf; done)
      | (intro f hf; cases List.mem_singleton.1 hf; exact creates _ _ _ (by assumption) ..)
  simp only [run]
  split
  · exact first_
  · exact fun f hf => (List.mem_append.1 hf).elim (first_ f) (go_frames calls _ _ _ _ f)

end Frames

/-! ## `Names` holds for no elaborated program -/

/-- `Syn.invList` by structural recursion: the kernel evaluates it. -/
def invs : {c : Source.Cat} → Source.Syn c → List (Source.IdPath × Source.Syn (.opt .callArgs))
  | _, .cons (.modInv p a) rest => (p, a) :: invs rest
  | _, _ => []

theorem invs_eq : (s : Source.Syn (.list .modInv)) → s.invList = invs s
  | .nil => by simp only [Source.Syn.invList, invs]
  | .cons (.modInv p a) rest => by simp only [Source.Syn.invList, invs, invs_eq rest]

/-- The bodies of `Source.progOf`, over `invs` and without the typing proofs. -/
def bodyK (E : Source.Env) (d : Source.Decl) : Option (Source.RBody E) :=
  match d.frame? E with
  | none => none
  | some f => match Source.ItemsD.infer (f.ctx E d.scope) f.locals f.body with
    | none => none
    | some ⟨_, D⟩ => (Source.elabMods E d f (invs d.modInvs)).map fun ms =>
        Source.RBody.ofDerivation f D ms.1

theorem bodyK_eq (E : Source.Env) (d : Source.Decl) : (Source.progOf E).body d = bodyK E d := by
  have mods : ∀ f (g : List (Source.RModInv E (Source.tysOf f.locals)) → Source.RBody E),
      (Source.elabMods E d f (invs d.modInvs)).map (fun ms => g ms.1) =
        (Source.elabMods E d f d.modInvs.invList).map fun ms => g ms.1 := by
    rw [invs_eq]; exact fun _ _ => rfl
  simp only [Source.progOf, Source.elabBody, bodyK, mods]
  split
  · rename_i hf; simp only [hf, Option.map_none]
  · rename_i f hf
    simp only [hf]
    split
    · rename_i hi; simp only [hi, Option.map_none]
    · rename_i hi
      simp only [hi]
      split
      · rename_i hm; simp only [hm, Option.map_none]
      · rename_i hm; simp only [hm, Option.map_some]

/-- `function g() {}` in the contract `main`, a declaration of no program in particular. -/
def undeclared (main g : String) : Source.Decl where
  kind := .function
  name := g
  scope := some main
  top := false
  node := .function (.ident g) .nil none none .nil false none .nil (.some (.block .nil))

/-- It has a body in every elaborated program. -/
theorem undeclared_body (E : Source.Env) (main g : String) :
    ((Source.progOf E).body (undeclared main g)).isSome = true := by rw [bodyK_eq]; rfl

theorem fresh_name {α : Type} (l : List (String × α)) : ∃ g : String, ∀ a, (g, a) ∉ l := by
  have ⟨n, long⟩ : ∃ n, ∀ p ∈ l, p.1.length < n := by
    induction l with
    | nil => exact ⟨0, fun _ h => nomatch h⟩
    | cons q l ih =>
      obtain ⟨n, h⟩ := ih
      refine ⟨n + q.1.length + 1, fun p mem => ?_⟩
      rcases List.mem_cons.1 mem with rfl | mem
      · omega
      · have := h p mem; omega
  refine ⟨⟨List.replicate n 'a'⟩, fun a mem => ?_⟩
  have := long _ mem
  simp only [String.length, List.length_replicate, Nat.lt_irrefl] at this

/-- **`Names` is refused**: no compilation meets it for an elaborated program. -/
theorem names_refused {r : Source.Resolution} {el : Source.Elaborated}
    (h : Source.elaborate r = some el) (fixed : Fixed) (main : String) (c : Compilation) :
    ¬ c.Names (srcProgOf el fixed main) := by
  unfold Source.elaborate at h
  split at h
  · cases h
    rintro ⟨all, -⟩
    obtain ⟨g, fresh⟩ := fresh_name c.C.funs
    obtain ⟨rb, hb⟩ := Option.isSome_iff_exists.1 (undeclared_body r.env main g)
    obtain ⟨fd, mem⟩ := all (undeclared main g) rb ⟨hb, rfl, rfl⟩
    exact fresh fd mem
  · cases h

/-- **The v3 session lift holds for every diagram**, by its premise `Names`. -/
theorem sessionLiftV3_vacuous [FreshNames] (D : Diagram) : SessionLiftV3 D :=
  fun _ _ _ _ _ _ h _ names _ => absurd names (names_refused h _ _ _)

/-- **So does the v4 session lift.** -/
theorem sessionLiftV4_vacuous [FreshNames] (D : Diagram) : SessionLiftV4 D :=
  sessionLiftV4_of D (sessionLiftV3_vacuous D)

/-- `loweringBySimulationV5` is its other conjuncts. -/
theorem loweringBySimulationV5_iff : Goals.loweringBySimulationV5 ↔
    letI : FreshNames := productionNames
    CallerBound ∧ ∃ D : Diagram, D.SimulatesV2 ∧ D.FrameTotal ∧ D.TotalV2 :=
  letI : FreshNames := productionNames
  ⟨fun ⟨a, D, s, f, t, _⟩ => ⟨a, D, s, f, t⟩,
    fun ⟨a, D, s, f, t⟩ => ⟨a, D, s, f, t, sessionLiftV3_vacuous D⟩⟩

/-! ## The contract and its Source session -/

/-- `contract C { function f() public { assert(false); } }`. -/
def C : Contract := { vars := [], funs := [("f", { params := [], body := [.assert (.bool false)] })] }

/-- `assert(false);` -/
def bodyUnit : Source.Syn (.list (.item .body)) :=
  .cons (.stmtItem (.simpleStmt (.exprStmt
    (.call (.ident "assert") (.positional (.cons (.lit (.bool false)) .nil)))))) .nil
/-- `function f() public { assert(false); }` -/
def part : Source.Syn (.part false) :=
  .function (.ident "f") .nil (some .pub) none .nil false none .nil (.some (.block bodyUnit))
/-- The unit that spells `C`. -/
def unit : Source.Syn .unit := .unit (.cons (.contract false "C" .none .nil (.cons part .nil)) .nil)

/-- Parameters whose hash is a table, as the kernel does not evaluate Keccak: the word of `f()`
starts with its actual selector, every other word is 7. -/
def fixed : Fixed where
  evm := { keccak := fun b => if b = [0x66, 0x28, 0x29] then 0x26121ff0 * 2 ^ 224 else 7,
           keccak_lt := fun b => by split <;> decide
           precompile := fun _ _ => none, precompileGas := fun _ _ => 0 }
  ledger := fun balance _ a => balance a
  regionLen := 1
  rootSlots := 1
#guard Source.selector "f()" = [0x26, 0x12, 0x1f, 0xf0]

/-- The resolved environment of the unit. -/
abbrev E : Source.Env := (Source.resolveUnit { pipeline := .legacy } unit).env

/-- The declaration of `f`. -/
def decl : Source.Decl := ⟨.function, "f", some "C", false, part⟩

theorem decls_eq : E.decls =
    [⟨.contract, "C", none, true, .contract false "C" .none .nil (.cons part .nil)⟩, decl] := rfl

theorem baseArgs_nil (c : String) : (Source.elabBaseArgs E c).map Subtype.val = some [] := by
  have none_ : E.ctorDecl c = none := by
    simp only [Source.Env.ctorDecl, decls_eq, decl, List.find?_cons, List.find?_nil]; rfl
  have nil : E.inheritOf c = .nil := by
    simp only [Source.Env.inheritOf, decls_eq, decl, List.find?_cons, List.find?_nil]
    cases h : "C" == c <;> rfl
  have h : ∀ xs, xs = [] → (Source.elabInherit E c xs).map Subtype.val = some [] := by
    rintro _ rfl; rfl
  replace h := h (E.inheritOf c).inheritList (by rw [nil]; simp only [Source.Syn.inheritList])
  unfold Source.elabBaseArgs
  cases hi : Source.elabInherit E c (E.inheritOf c).inheritList with
  | none => rw [hi] at h; cases h
  | some x =>
    rw [hi] at h
    simp only [Option.bind_eq_bind, Option.bind_some]
    split
    · exact h
    · rename_i hd; rw [none_] at hd; cases hd

/-- `Source.progOf E` in a form the kernel evaluates. -/
def prog : Source.Program E := { Source.progOf E with body := bodyK E, baseArgs := fun _ => [] }

theorem prog_eq : Source.progOf E = prog := by
  have b : (Source.progOf E).body = bodyK E := funext (bodyK_eq E)
  have a : (Source.progOf E).baseArgs = fun _ => [] := funext fun c => by
    simp only [Source.progOf, baseArgs_nil, Option.getD_some]
  unfold prog
  rw [← b]
  exact congrArg (fun a => ({ Source.progOf E with baseArgs := a } : Source.Program E)) a

/-- The Source program of the unit, at `fixed`. -/
def P : Source.SrcProg E := ⟨prog, .legacy, fixed, "C"⟩

/-- The unit elaborates. -/
theorem elaborates : Source.elaborates E = true := by
  have bodies : (E.decls.all fun d => !d.hasBody || (bodyK E d).isSome) = true := by decide +kernel
  have inits : (E.decls.all fun d => d.init?.isNone || (Source.elabInit E d).isSome) = true := by
    decide +kernel
  have same : ∀ d, (bodyK E d).isSome = (Source.elabBody E d).isSome := fun d => by
    rw [← bodyK_eq]; exact Option.isSome_map ..
  have base : ∀ c, (Source.elabBaseArgs E c).isSome = true := fun c => by
    rw [← Option.isSome_map (f := Subtype.val), baseArgs_nil]; rfl
  simp only [same] at bodies
  simp only [Source.elaborates, bodies, inits, base, Bool.and_true, Bool.true_and, List.all_eq_true,
    implies_true]

/-- What holds of every elaboration of the unit holds of `P`; the unit elaborates. -/
theorem elaborated {Q : (E : Source.Env) → Source.SrcProg E → Prop}
    (h : ∀ el, Source.elaborate (Source.resolveUnit { pipeline := .legacy } unit) = some el →
      Q _ (srcProgOf el fixed "C")) : Q E P := by
  have := h _ (if_pos elaborates)
  unfold P
  rw [← prog_eq]
  exact this

/-- The selector of `f()`. -/
def sel : Roadmap.Bytes := [0x26, 0x12, 0x1f, 0xf0]
/-- The address `fixed` gives the deployment. -/
def target : Address := ⟨7, by decide⟩
def user : Address := ⟨5, by decide⟩
def zero : Roadmap.Word := ⟨0, by decide⟩

theorem created : fixed.createAddress user ⟨0, by decide⟩ = target := by
  apply Fin.ext
  show fixed.evm.createAddress 5 0 = 7
  unfold Roadmap.Evm.Fixed.createAddress
  rw [show Roadmap.Evm.beBytes 0 = [] by unfold Roadmap.Evm.beBytes; rfl]
  decide +kernel

/-- The event of the successful deployment. -/
def deployment : Event := .deploy user zero [] (.success []) (some target)
/-- The one request, `f()`. -/
def request : Request := ⟨user, target, zero, zero, sel⟩
/-- The request with its outcome. -/
def shown (o : Outcome) : Event := .tx user target zero zero sel o

/-- Deploy, then call `f()` once. -/
def env : SessionEnv where
  deployer := user
  deployNonce := ⟨0, by decide⟩
  deployValue := zero
  deployArgs := []
  balance _ := zero
  hasCode _ _ := false
  requests h i := if i = 0 ∧ deployment ∈ h then some (.request request) else none
  callee _ := .answer (.success [])

theorem allowed : env.Allowed := ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

theorem toDeployed : SessionEnv.ToDeployed fixed env := by
  intro h i q next
  simp only [env] at next
  split at next
  · rename_i cond
    cases next
    exact ⟨created.symm, [], by rw [show fixed.createAddress env.deployer env.deployNonce = target from created]; exact cond.2⟩
  · cases next

/-- `Panic(0x01)`: the selector, 31 zero bytes and the code. -/
def panicBytes : Roadmap.Bytes := [0x4e, 0x48, 0x7b, 0x71] ++ List.replicate 31 0 ++ [1]
theorem panicBytes_eq : Source.panicData .assert = panicBytes := by decide +kernel

/-- **The Source session**: the request reverts with the exact bytes of `Panic(0x01)`. -/
theorem source_events : ((Source.sourceLangEvents E).sem P env (9 : Nat)).events =
    [deployment, shown (.revert panicBytes)] := by
  show (Source.sessionFromEvents P env (fixed.createAddress user ⟨0, by decide⟩) 9).events = _
  rw [created]
  decide +kernel

/-! ## Its lowered session -/

section Lowered

open Solidity.Tools.RefuteFirst.Session (sessionF sessionF_sound goF deployF)

/-- Its raw compilation. -/
def comp : Compilation where
  C := C
  ctorArgs _ := some []
  entries input := if input.take 4 = sel then some ⟨"f", [], fun _ _ => .ok [], false⟩ else none

/-- The program of `f();`. -/
def entryBody : Prog C [] [] :=
  .cons (.call "f" .nil .none (.cons (.assert (.simple (.bool false))) .nil)) .nil

/-- **The named hypothesis**, at the production fresh names: the raw elaborator, opaque to the kernel, gives `f();` the
program `entryBody`. -/
def Elaborates : Prop := topBlock C [.call (.name "f") []] = .ok ⟨[], entryBody⟩

/-- The entry each input selects. -/
def resolved (input : Roadmap.Bytes) : Option (ContractWorld.Entry C Roadmap.Bytes) :=
  if input.take 4 = sel then some ⟨[], entryBody, fun _ => .ok [], false⟩ else none

theorem entry_eq (h : Elaborates) : comp.entry = resolved := by
  funext bytes
  unfold Compilation.entry resolved
  simp only [comp]
  split
  · simp only [Option.bind_some]
    rw [show topBlock C [.call (.name "f") []] = .ok ⟨[], entryBody⟩ from h]
  · rfl

/-- The code of `comp`, without the elaborator. -/
def code : Goals.IntrinsicSession.Code where
  contracts := [C]
  main := 0
  roles _ := .contractCode
  ctor := fun ⟨0, _⟩ _ => some .nil
  entry := fun ⟨0, _⟩ bytes => resolved bytes

theorem world_eq (h : Elaborates) : loweredWorld comp = ⟨code, .fresh⟩ := by
  unfold loweredWorld loweredCode code
  rw [entry_eq h]
  congr 2 <;> (funext k bytes; match k with | ⟨0, _⟩ => rfl)

theorem sessionF_eq (k : Nat) : sessionF code.main code.roles code.ctor code.entry fixed env 3 k =
    some (if k = 0 then [deployment] else [deployment, shown (.revert [])]) := by
  have idle : ∀ h i w k, goF code.entry fixed env 3 h (i + 1) w k = some h := by
    intro h i w k
    cases k <;> simp only [goF, env, Nat.succ_ne_zero, false_and, if_false]
  have one : ∀ h w k, goF code.entry fixed env 3 h 0 w (k + 1) = goF code.entry fixed env 3 h 0 w 1 :=
    fun h w k => by simp only [goF, idle]
  have at_ : fixed.createAddress env.deployer env.deployNonce = target := created
  cases k with
  | zero => unfold sessionF deployF; rw [at_]; decide +kernel
  | succ k =>
    simp only [sessionF, one, Nat.succ_ne_zero, if_false]
    unfold deployF; rw [at_]; decide +kernel

/-- **The lowered session**: the request, if the horizon reaches it, reverts without data. -/
theorem lowered_events (h : Elaborates) (r : Bound) (ok : r.NoFail) :
    ((spec fixed).lang.sem (loweredWorld comp) env r).events =
      if r.horizon = 0 then [deployment] else [deployment, shown (.revert [])] := by
  rw [world_eq h]
  exact sessionF_sound (n := 3) 0 ok (sessionF_eq _)

open Semantics.IntrinsicStorage in
theorem bind_inputs {α β : Type} {x : Audit α} {f : α → Audit β} (hx : x.inputs = {})
    (hf : ∀ a, (f a).inputs = {}) : (x >>= f).inputs = {} := by
  obtain ⟨r, i⟩ := x
  cases hx
  cases r with
  | error => rfl
  | ok a =>
    show Inputs.append {} (f a).inputs = {}
    rw [hf]; rfl

open Semantics.IntrinsicStorage in
theorem entryBody_inputs (n : Nat) (σ : State C []) : (Observe.program n entryBody σ).inputs = {} := by
  simp only [entryBody, Observe.program, Observe.statement]
  rfl

/-- The lowered session hashes nothing. -/
theorem hashed_nil (h : Elaborates) (r : Bound) :
    Semantics.IntrinsicSession.hashed fixed (loweredWorld comp) env r = [] := by
  rw [world_eq h]
  have closed : ∀ f : Frame (catalog code.contracts),
      (∀ n, f.inputsAt n = {}) → f.inputs.hashed = [] := by
    intro f all
    unfold Frame.inputs
    split
    · rw [all]; rfl
    · rfl
  have frames : ∀ f ∈ (runOf fixed ⟨code, .fresh⟩ env r).frames, f.inputs.hashed = [] := by
    refine run_frames (p := fun f => f.inputs.hashed = []) ?_ ?_
    · rintro ⟨_ | k, lt⟩ b body resolves w self ctx
      · cases resolves
        refine closed _ fun n => ?_
        simp only [Frame.inputsAt, Semantics.IntrinsicStorage.Frame.create]
        split
        · rfl
        · show Semantics.IntrinsicStorage.Audit.inputs (ite _ _ _) = {}
          split
          · rfl
          · exact bind_inputs rfl fun _ => bind_inputs rfl fun _ => bind_inputs rfl fun _ => rfl
      · exact absurd (Nat.lt_of_succ_lt_succ lt) (Nat.not_lt_zero k)
    · rintro ⟨_ | k, lt⟩ b en resolves w t ctx
      · have eq : en = ⟨[], entryBody, fun _ => .ok [], false⟩ := by
          change resolved b = some en at resolves
          unfold resolved at resolves
          split at resolves <;> cases resolves
          rfl
        subst eq
        refine closed _ fun n => ?_
        refine bind_inputs ?_ fun _ => rfl
        unfold Semantics.IntrinsicStorage.Frame.callFrame
        split
        · rfl
        · exact bind_inputs rfl fun _ => bind_inputs rfl fun σ =>
            bind_inputs (entryBody_inputs n σ) fun _ => bind_inputs rfl fun _ => rfl
      · exact absurd (Nat.lt_of_succ_lt_succ lt) (Nat.not_lt_zero k)
  exact List.flatMap_eq_nil_iff.2 frames

/-- **`LiftV3` fails at the panicking entry**, for every diagram. -/
theorem liftV3_refused (h : Elaborates) (D : Diagram) : ¬ LiftV3 D P comp := by
  have ok := Correctness.Lowering.Sim.SessionLiftV4.transport_noFail D 9
  have source : ((Source.sourceLangEvents E).sem P env (9 : Nat)).events[1]? =
      some (shown (.revert panicBytes)) := by rw [source_events]; rfl
  have lowered : ((spec fixed).lang.sem (loweredWorld comp) env (transport D 9)).events[1]? ≠
      some (shown (.revert panicBytes)) := by
    rw [lowered_events h _ ok]
    split <;> decide +kernel
  have ready := Correctness.Lowering.Sim.SessionLiftV4.ready_of_hashed_nil fixed _ env _ ok
    (hashed_nil h _)
  exact liftV3_refused_at D P comp env 9 allowed toDeployed ready source lowered

/-! ## The premises of the session lift -/

/-- `Names` over the program's declarations. -/
def DeclaredNames {E : Source.Env} (P : Source.SrcProg E) (c : Compilation) : Prop :=
  (∀ d ∈ E.decls, ∀ rb, SrcFun P d rb → ∃ fd, (d.name, fd) ∈ c.C.funs) ∧
    ∀ f fd, (f, fd) ∈ c.C.funs → ∃ d ∈ E.decls, ∃ rb, SrcFun P d rb ∧ d.name = f

theorem declaredNames : DeclaredNames P comp := by
  obtain ⟨rb, hb⟩ := Option.isSome_iff_exists.1
    (by decide +kernel : (P.prog.body decl).isSome = true)
  constructor
  · intro d mem _ src
    rw [decls_eq] at mem
    rcases List.mem_cons.1 mem with rfl | mem
    · cases src.2.1
    · cases List.mem_singleton.1 mem
      exact ⟨_, .head _⟩
  · intro f fd mem
    cases List.mem_singleton.1 mem
    exact ⟨decl, .tail _ (.head _), rb, ⟨hb, rfl, rfl⟩, rfl⟩

theorem entries (e : SessionEnv) (F : Source.Fr) (input : Roadmap.Bytes) (main : F.contract = "C") :
    comp.entries input = entryOf P C e F input := by
  have exposed : E.exposed "C" = [decl] := rfl
  have body : ((P.glob e).prog.body ((P.glob e).dispatchFn "C" decl)).isSome = true :=
    (by decide +kernel : ((P.glob env).prog.body ((P.glob env).dispatchFn "C" decl)).isSome = true)
  have sig : decl.fnSig E = some ([], []) := rfl
  have selects : (P.glob e).selector (Source.sigOf E.layout decl.name []) = sel :=
    (by decide +kernel : (P.glob env).selector (Source.sigOf E.layout decl.name []) = sel)
  have picks : (P.glob e).pickFn F input = if input.take 4 = sel then some decl else none := by
    simp only [Source.Glob.pickFn, main, exposed, List.find?_cons, List.find?_nil, body, sig, selects,
      Bool.true_and]
    by_cases hs : input.take 4 = sel
    · simp only [hs, beq_self_eq_true, if_true]
    · simp only [hs, beq_eq_false_iff_ne.2 (Ne.symm hs), if_false]
  unfold entryOf
  rw [picks]
  by_cases hs : input.take 4 = sel
  · have nonempty : input.isEmpty = false := by
      cases input with
      | nil => cases hs
      | cons => rfl
    simp only [comp, hs, if_true, nonempty]
    rfl
  · simp only [comp, hs, if_false]

/-- **`Origin` holds**, given the elaboration of the entry. -/
theorem origin (h : Elaborates) : Origin P unit comp where
  plain := ⟨rfl, rfl, rfl, rfl, by decide⟩
  spelled := ⟨_, _, _, _, [], [], [part], rfl, .cons .nil, .contract (fun _ h => nomatch h), rfl, .nil,
    .cons .nil, .inl ⟨rfl, rfl⟩, fun p mem => by
      cases List.mem_singleton.1 mem
      exact .mk (List.mem_singleton.2 rfl)
        ⟨rfl, rfl, rfl, rfl, Correctness.Lowering.Total.Spells.items_spellsT _ _ _ rfl⟩⟩
  ctorArgs _ := rfl
  entries e F input main := entries e F input main
  deploys _ := rfl
  enters bytes selected := by
    rw [entry_eq h]
    simp only [comp] at selected
    unfold resolved
    split at selected
    · rename_i yes; rw [if_pos yes]; rfl
    · cases selected

/-- **`Accepted` holds**, given the elaboration of the entry. -/
theorem accepted (h : Elaborates) : comp.Accepted := by
  refine ⟨fun bytes Q hQ => ?_, fun bytes en hen => ?_⟩
  · cases hQ
    exact .nil
  · rw [entry_eq h] at hen
    unfold resolved at hen
    split at hen
    · cases hen
      exact .cons (.callNone "f" .nil (.cons (.assert (.bool false)) .nil)) .nil
    · cases hen

/-- The session lifts with their premise on names (`N`) and their binding of bodies (`B`) as
parameters. -/
def SessionLiftOver [FreshNames] (N B : ∀ {E : Source.Env}, Source.SrcProg E → Compilation → Prop)
    (D : Diagram) : Prop :=
  ∀ (u : Source.Syn .unit) (pipeline : Roadmap.Pipeline) (el : Source.Elaborated)
    (fixed : Fixed) (main : String) (c : Compilation),
    Source.elaborate (Source.resolveUnit { pipeline } u) = some el →
    Origin (srcProgOf el fixed main) u c → N (srcProgOf el fixed main) c → c.Accepted →
      B (srcProgOf el fixed main) c ∧ LiftV3 D (srcProgOf el fixed main) c

example [FreshNames] (D : Diagram) : SessionLiftV3 D =
    SessionLiftOver (fun P c => c.Names P) (fun P c => BodiesBound D P c) D := rfl
example [FreshNames] (D : Diagram) : SessionLiftV4 D =
    SessionLiftOver (fun P c => c.Names P) (fun P c => BodiesBoundV3 D P c) D := rfl

/-- **With `Names` over the declarations, both session lifts fail for every diagram**, whatever
the binding of bodies. -/
theorem sessionLift_declared_refused (h : Elaborates)
    (B : ∀ {E : Source.Env}, Source.SrcProg E → Compilation → Prop) (D : Diagram) :
    letI : FreshNames := productionNames
    ¬ SessionLiftOver DeclaredNames B D := fun lift =>
  liftV3_refused h D (elaborated
    (Q := fun _ P => Origin P unit comp → DeclaredNames P comp → comp.Accepted → LiftV3 D P comp)
    (fun el he o n a => (lift unit .legacy el fixed "C" comp he o n a).2)
    (origin h) declaredNames (accepted h))

end Lowered

/-! ## Compiled checks and axiom pins -/

-- `Elaborates`, run
#guard match topBlock C [.call (.name "f") []] with
  | .ok ⟨[], .cons (.call "f" .nil .none (.cons (.assert (.simple (.bool false))) .nil)) .nil⟩ => true
  | _ => false

-- the same mismatch at the real Keccak
#guard (Tools.RefuteFirst.Session.sessions C ["f"]).map (fun (source, lowered) =>
  let outcomes := Semantics.IntrinsicSession.outcomeIn
  (source.events.filterMap outcomes, lowered.filterMap outcomes)) =
    some ([.success [], .revert panicBytes], [.success [], .revert []])

open Lean Elab Command in
run_elab do
  for target in [
      ``liftV3_refused_at, ``law_panic, ``source_events, ``lowered_events,
      ``liftV3_refused, ``origin, ``accepted, ``declaredNames, ``sessionLift_declared_refused,
      ``sessionLiftV3_vacuous, ``sessionLiftV4_vacuous, ``loweringBySimulationV5_iff] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.Examples.RedTeam.Statements.SessionLiftPanic
