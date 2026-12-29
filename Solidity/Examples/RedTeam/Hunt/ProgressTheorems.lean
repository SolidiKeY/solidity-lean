import Solidity.Source.Progress.Controls
import Solidity.Source.Progress.EffectCatalogueControls
import Solidity.Syntax.Splice
import Solidity.Theory.Progress.Controls

/-!
# Progress hunt: `Solidity/Theory/Progress/`

No progress theorem of the directory is refuted here. The findings are about what they say and cover.

## 1. The core outcome type says nothing (`Outcome`)

**Defect.** `CoreEnds` has one constructor per result, so `Prog.run_ends`, `Prog.runF_ends` and
`Stmt.runF_ends` hold of any function into `TRes` (`coreEnds_empty`). `CoreEnds.diverges` also covers
a loop that merely lacks fuel (`idle_called_divergent`). `Ends` counts lack of fuel too, so an
instance at one fuel can hide a stuck run (`one_fuel_hides_stuck`); the theorems on `Ends` quantify
over the fuel, and `Ends` does refuse `stuck` (`Progress.not_ends_stuck`).
**Suggested fix.** Drop the three theorems, or state `TRes.Ends` under a termination premise (without
one it fails: `idle_not_ends`).

## 2. The fragment accepts a stuck statement without `OpsOK` (`Stuck`)

**Refuted as a defect.** `fragment_needs_opsOK` shows that the premise `OpsOK` is needed.
`Typed.toR_opsOK` and `StmtD.toR_opsOK` supply it for typed source.

## 3. Common programs are outside (`Excluded`)

**Defect of documentation.** No file of the directory says that the following are outside, even with
`leafExt`; `docs/feature-work/semantics-extensions.md` ("Limitations") records them, but not the `for`
header. Outside are a tuple declaration with a slot of reference type (`reference_slot`,
`stringSlot_outside`), `string memory s = "a";` (`stringLocal_outside`), a tuple declaration in a
`for` header (`tuple_header`, `header_outside`), and `require(msg.sender == o)`
(`ownerCheck_outside`). The expression fragment `RExpr.ValFragC` leaves out reads of `msg.sender`, of
an array entry and of an array length (`reads_outside`). A function with a modifier in the call set
breaks `CallsOKX` (`modifier_refused`, `twice_refused`). `elaborated_call_progress` also refuses a
program that uses `emit`, `require` and `assert` in its functions (`effects_refused`);
`Source/Progress/EffectCatalogue.lean` covers that program.
**Suggested fix.** List the exclusions at `SFrag` and at the premise `CallsOKX`.

## 4. A premise that asks for the conclusion (`Premise`)

**Defect, a recorded limitation that is not needed.** `builtinExt_sound` and `leafExt_sound` assume
progress of the calls to `A` at every fuel (`hAll`). For a function of `A` that itself holds a
`require`, that is part of what `call_progress` with `leafExt` is to prove.
**Suggested fix.** Drop `hAll`: `builtinExt_sound_open` and `leafExt_sound_open` prove the same
without it, and `recursive_require_ends` then covers a function whose `require` calls itself.

**Refuted.** The premises of `elaborated_call_progress` and `elaborated_stmt_progress` are met by an
elaborated program (`elaborated_call_met`, `elaborated_stmt_met`).
-/

namespace Solidity.HuntProgressTheorems

open Solidity.Source Solidity.Source.Progress Solidity.Source.SemanticsExamples Solidity.Theory.Progress EM

namespace Outcome

/-- `Ends` at one amount of fuel says little: this statement ends at `0` and is stuck at `5`. -/
theorem one_fuel_hides_stuck :
    Ends ((execS (G0 .viaIR) F0 0 0 none (SoundnessExamples.retPair (Γ := [])) .nil).run (.nil, s0)).1 ∧
      ¬ Ends ((execS (G0 .viaIR) F0 5 0 none (SoundnessExamples.retPair (Γ := [])) .nil).run (.nil, s0)).1 :=
  ⟨.outOfFuel, Controls.retPair_unframed_not_ends⟩

/-- `CoreEnds` carries no information: what it implies holds of every result. -/
theorem coreEnds_empty {α : Type} (p : TRes α → Prop) : (∀ t, CoreEnds t → p t) ↔ ∀ t, p t :=
  ⟨fun h t => h t (coreEnds t), fun h t _ => h t⟩

def C : Contract := contract!{ uint x; }

/-- `while (false) {}` -/
def idle := (sol[C]{ while (false) { } } : Prog C [] _)

/-- A loop that stops at once is `CoreEnds.diverges` without fuel, and returns with one unit. -/
theorem idle_called_divergent (σ : State C []) :
    Prog.runF 0 idle σ = .error .diverge ∧ ∃ o, Prog.runF 1 idle σ = .ok o :=
  ⟨rfl, _, rfl⟩

theorem idle_not_ends (σ : State C []) : ¬ (Prog.runF 0 idle σ).Ends := fun h => h.1 rfl

end Outcome

namespace Stuck

/-- `true + false`, which no typing derivation yields. -/
def badAdd : RStmt E0 [] false .body [] [] := .expr (.binary .add (.bool true) (.bool false))

/-- The fragment alone accepts a stuck statement; `OpsOK` is what refuses it. -/
theorem fragment_needs_opsOK :
    SFrag (StmtExt.none E0) (fun _ => False) badAdd ∧ BodyFrame 0 [] [] ∧ ¬ badAdd.OpsOK ∧
      ¬ Ends ((execS (G0 .viaIR) F0 4 0 none badAdd .nil).run (.nil, s0)).1 := by
  refine ⟨.base _ ⟨trivial, trivial, rfl⟩, ⟨[], [], rfl, rfl⟩, ?_, not_ends_stuck "not a boolean operation"⟩
  intro h
  simp only [badAdd, RStmt.OpsOK, RExpr.OpsOK] at h
  rcases h.1 with h | h | h
  · cases h.2
  · cases h.1
  · cases h.1

end Stuck

namespace Excluded

variable {E : Env} {A B : Decl → Prop} {R : List STy} {M : Bool} {k : SCtx} {Γ : RCtx}

/-- What membership says of a tuple declaration, a `for` header, a local and a builtin. -/
def Shape (B : Decl → Prop) : {k : SCtx} → {Γ Γ' : RCtx} → RStmt E R M k Γ Γ' → Prop
  | _, _, _, .declTuple (σs := σs) slots _ _ => SlotsOK slots σs
  | _, _, _, .forLoop i _ _ _ => i.Simple
  | _, _, _, .declInit (τ := τ) _ _ => τ.isValue = true
  | _, _, _, .expr (.builtin _ args _) => ArgsFragment B args
  | _, _, _, _ => True

theorem shape {Γ' : RCtx} {s : RStmt E R M k Γ Γ'} (hf : SFrag (leafExt B) A s) : Shape B s := by
  cases hf with
  | base _ h =>
    cases s <;> first
      | trivial
      | exact h.1
      | exact h.2.1
      | exact h.elim
      | (rename_i e; cases e <;> first | trivial | exact h.elim)
  | ext _ _ h _ =>
    rcases h with h | h | h <;> cases h
    · trivial
    · trivial
    · rename_i h
      cases h <;> assumption
  | declTuple _ _ _ _ hs => exact hs
  | forLoop _ _ _ _ hs => exact hs
  | _ => trivial

theorem slot_value {τ : STy} : (ss : List (Option STy)) → (σs : List STy) → SlotsOK ss σs →
    some τ ∈ ss → τ.isValue = true
  | some _ :: ss, _ :: σs, h, hm => by
    rcases List.mem_cons.1 hm with hm | hm
    · cases hm
      exact h.1
    · exact slot_value ss σs h.2.2 hm
  | none :: ss, _ :: σs, h, hm => by
    rcases List.mem_cons.1 hm with hm | hm
    · cases hm
    · exact slot_value ss σs h hm
  | [], _, _, hm => nomatch hm
  | none :: _, [], h, _ => h.elim
  | some _ :: _, [], h, _ => h.elim

/-- A tuple declaration with a slot of reference type is outside. -/
theorem reference_slot {τ : STy} {slots : List (Option STy)} {σs : List STy} (hm : some τ ∈ slots)
    (hτ : τ.isValue = false) (e : RExpr E Γ (.tuple σs)) (h : slotsFit E.isBase E.mapFree slots σs = true) :
    ¬ SFrag (leafExt B) A (RStmt.declTuple (R := R) (M := M) (k := k) slots e h) := by
  intro hf
  rw [slot_value slots σs (shape hf) hm] at hτ
  cases hτ

/-- `string memory s = "a";` -/
def stringLocal : RStmt E0 [] false .body [] [.string .memory] := .declInit (.str [97]) (by decide)

theorem stringLocal_outside : ¬ SFrag (leafExt B) A stringLocal := by
  intro hf
  have h : (STy.string .memory).isValue = true := shape hf
  cases h

/-- `(string memory s, ) = ("a", true);` -/
def stringSlot : RStmt E0 [] false .body [] [.string .memory] :=
  .declTuple [some (.string .memory), none] (.tuple (.cons (.str [97]) (.cons (.bool true) .nil))) (by decide)

def normal {D : Layout} {Γ Δ : RCtx} : Except Halt (Source.Out D Γ Δ) → Bool
  | .ok (.normal _) => true
  | _ => false

theorem stringSlot_outside : ¬ SFrag (leafExt B) A stringSlot :=
  reference_slot (.head _) rfl _ _

theorem stringSlot_runs :
    normal ((execS (G0 .legacy) F0 10 0 none stringSlot .nil).run (.nil, s0)).1 = true := by rfl

/-- A `for` loop with a tuple declaration in its header is outside, whatever its slots are. -/
theorem tuple_header {u : Bool} {l : Bool} {Γ₂ : RCtx} (slots : List (Option STy)) {σs : List STy}
    (e : RExpr E Γ (.tuple σs)) (h : slotsFit E.isBase E.mapFree slots σs = true)
    (c : ROptBool E (pushTys slots Γ)) (p : ROptExpr E (pushTys slots Γ))
    (s : RStmt E R M ⟨true, u⟩ (pushTys slots Γ) Γ₂) :
    ¬ SFrag (leafExt B) A (RStmt.forLoop (l := l) (.declTuple slots e h) c p s) :=
  fun hf => shape hf

/-- `for ((bool a, , bool b) = (true, false, true); false; ) {}` -/
def header : RStmt E0 [] false .body [] [] :=
  .forLoop (u := false) (Controls.pairDeclAt _) (.some (.bool false)) .none .skip

theorem header_outside : ¬ SFrag (leafExt B) A header := tuple_header _ _ _ _ _ _

theorem header_runs :
    normal ((execS (G0 .legacy) F0 12 0 none header .nil).run (.nil, s0)).1 = true := by rfl

/-- What `require(e);` needs to be inside: an argument in the fragment. -/
theorem require_arg {e : RExpr E Γ .bool} {h}
    (hf : SFrag (leafExt B) A (RStmt.expr (R := R) (M := M) (k := k) (τ := .tuple [])
      (.builtin .require (.cons e .nil) h))) :
    RExpr.ValFragC B e := by
  have ha : ArgsFragment B (.cons e .nil) := shape hf
  cases ha with
  | cons h _ => cases h with
    | checked _ h _ => exact h

open TypingExamples in
/-- `require(msg.sender == o);`, typed from its source. -/
def ownerCheck : StmtD (k := .body) TypingExamples.Γ TypingExamples.Γ.locals
    (.simpleStmt (.exprStmt (.call (.ident "require") (.positional (.cons
      (.equality .eq (.member (.ident "msg") "sender") (.ident "o")) .nil))))) TypingExamples.Γ.locals :=
  .expr (.builtinCall rfl rfl (.cons (.eq rfl w_msgSender ty_o rfl rfl) .nil) rfl) rfl

theorem ownerCheck_outside : ¬ SFrag (leafExt B) A ownerCheck.toR := fun h => (require_arg h).1.1

open TypingExamples in
/-- `msg.sender`, `arr[1]` and `arr.length` are outside the expression fragment. -/
theorem reads_outside : ¬ RExpr.ValFragC A w_msgSender.toR ∧ ¬ RExpr.ValFragC A w_index.toR ∧
    ¬ RExpr.ValFragC A w_member.toR := ⟨id, id, id⟩

/-- A function with a modifier in the call set breaks the program premise, whatever the extension. -/
theorem modifier_refused {X : StmtExt E} {G : Glob E} {c : String} {d : Decl} {ps rs : List STy} {b : RBody E}
    (hA : A d) (hs : d.fnSig E = some (ps, rs)) (hb : G.prog.body (G.dispatchFn c d) = some b)
    (hm : b.mods ≠ []) : ¬ CallsOKX X A G c := by
  intro h
  obtain ⟨b', hb', hm', _⟩ := h d hs hA
  rw [hb] at hb'
  cases hb'
  exact hm hm'

/-- Such a function that runs: its modifier executes the body twice. -/
theorem twice_refused (X : StmtExt E0) :
    ¬ CallsOKX X (fun d => d = SemanticsExamples.fDecl) (G1 .legacy) "C" ∧
      intOf (SemanticsExamples.callF .legacy true) = some 2 :=
  ⟨modifier_refused (ps := [.bool]) (rs := [uint]) (b := fBody) rfl (by decide) rfl (fun h => nomatch h),
    modifier_twice_legacy⟩

open EffectCatalogueControls in
/-- The premise of `elaborated_call_progress` refuses a program with `require`, `assert` and `emit`,
though its `entry()` runs to `true`. -/
theorem effects_refused (p : Roadmap.Pipeline) (fixed : Roadmap.Fixed) :
    (Source.elaborate resolution).isSome = true ∧
      Solidity.Lowering.P9.WholeProgram.checkFunctions resolution (glob p fixed) "Effects" = false ∧
      ((callInternal (glob p fixed) frame 16 entryDecl .nil [.bool]).run (.nil, initial)).1 =
        .ok (.val (.bool true)) :=
  ⟨actual_elaboration, old_checker_refuses p fixed, by rw [source_success]⟩

end Excluded

namespace Premise

variable {E : Env} {A : Decl → Prop} {G : Glob E}

theorem argsRev_le (F : Fr) {Γ : RCtx} : ∀ (n : Nat), (∀ m, m ≤ n → ExprNSAt A G F m) →
    {ts : List STy} → (es : RArgs E Γ ts) → ArgsFragment A es → NS (evalArgsRev G F n es)
  | 0, _, _, _, _ => by rw [evalArgsRev.eq_1]; exact NS.halt' fun _ h => by cases h
  | n + 1, hE, _, _, hf => by
    cases hf with
    | nil => simp only [evalArgsRev]; exact NS.pure' _
    | @cons t ts e es h hs =>
      simp only [evalArgsRev]
      refine NS.bind (argsRev_le F n (fun m hm => hE m (Nat.le_succ_of_le hm)) _ hs) fun _ =>
        NS.bind ?_ fun _ => NS.pure' _
      cases h with
      | checked e hf ho => exact (hE n (Nat.le_succ n)).val e hf ho
      | literal bs =>
        cases n
        · exact NS.halt' fun _ h => by cases h
        · exact NS.pure' _

/-- A builtin call needs progress of its arguments at smaller fuel only. -/
theorem builtin_le (F : Fr) (n : Nat) (hE : ∀ m, m ≤ n → ExprNSAt A G F m) {Γ : RCtx} {ts : List STy}
    {b : Builtin} {args : RArgs E Γ ts} {t : STy} (hf : BuiltinFragment A b args t) :
    NS (evalBuiltin G F (n + 1) b args t) := by
  have ha : ∀ {ts} {as : RArgs E Γ ts}, ArgsFragment A as → NS (evalArgs G F n as) :=
    fun h => argsFragment_le G F n hE _ h
  cases hf with
  | require args h => exact evalBuiltin_require_ns G F n args (ha h)
  | assert args h => exact evalBuiltin_assert_ns G F n args (ha h)
  | revert args h => exact evalBuiltin_revert_ns G F n args (ha h)
  | requireLiteral bs args h => exact evalBuiltin_requireLiteral_ns G F n bs args (ha h)
  | revertLiteral bs args h => exact evalBuiltin_revertLiteral_ns G F n bs args (ha h)
  | hashLiteral bs b args k hk hb h => exact evalBuiltin_hashLiteral_ns G F n bs b hb args k hk (ha h)
  | mod b args hb hx hy hk cx cy ck h =>
    exact evalBuiltin_mod_ns G F n b hb args hx hy hk cx cy ck (ha h) (argsRev_le F n hE _ h)
  | recovery args hh hv hr hs ch cv cr cs h =>
    exact evalBuiltin_ecrecover_ns G F n args hh hv hr hs ch cv cr cs (ha h)

/-- `builtinExt_sound` without its premise `hAll`. -/
theorem builtinExt_sound_open (G : Glob E) (A : Decl → Prop) (Q : String → Prop) :
    (builtinExt A).Sound G A Q := by
  intro _ _ n _ hX F hP nps ph R M k Γ Γ' s _ l hs _ _ _
  cases hs with
  | mk b args ht hf =>
    have hb : NS (evalE G F n (.builtin b args ht)) := by
      match n with
      | 0 => exact NS.halt' fun _ h => by cases h
      | 1 => exact NS.halt' fun _ h => by cases h
      | m + 2 => exact builtin_le F m (fun j hj => hX j (by omega) F hP) hf
    simp only [execS]
    exact NSP.bind (NSP.sub' (Q := fun _ => True) (NSP.weaken (NSP.of_ns hb) fun _ _ _ => trivial)) fun _ _ =>
      NSP.pure' ⟨fun _ => ⟨_, rfl⟩, fun _ => rfl⟩

/-- `leafExt_sound` without its premise `hAll`. -/
theorem leafExt_sound_open (G : Glob E) (A : Decl → Prop) (Q : String → Prop) : (leafExt A).Sound G A Q :=
  (emitExt_sound G A Q).or ((revertErrorExt_sound G A Q).or (builtinExt_sound_open G A Q))

/-- The signature `function g(bool b) internal returns (bool)`, with an empty block: a run takes the
body from `gBody`. -/
def gDecl : Decl := ⟨.function, "g", none, false,
  .function (.ident "g") (.cons (.param (.elem .bool) none (some "b")) .nil) (some .internal) none .nil false none
    (.cons (.param (.elem .bool) none none) .nil) (.some (.block .nil))⟩

theorem gDecl_sig : gDecl.fnSig E0 = some ([.bool], [.bool]) := rfl

/-- The body of `g`: `{ if (b) require(g(false)); return true; }`. -/
def gBody : RBody E0 where
  ps := [.bool]
  rs := [.bool]
  inModifier := false
  locals := [.bool, .bool]
  out := [.bool, .bool]
  items := .stmt (.ifThen (.local (.there .here))
      (.expr (.builtin .require (.cons (.call gDecl gDecl_sig (.cons (.bool false) rfl .nil)) .nil) rfl)))
    (.stmt (.retVal rfl (.bool true) rfl) .nil)
  mods := []

theorem gBody_callsOKX : CallsOKX (leafExt (fun d => d = gDecl)) (fun d => d = gDecl)
    (SoundnessExamples.progOf gBody) "C" := by
  intro d ps rs hs hA
  subst hA
  rw [gDecl_sig] at hs
  simp only [Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  refine ⟨gBody, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro τ h
    rw [List.mem_singleton.1 h]
    rfl
  · exact .stmt _ _ (.ifThen _ _ rfl (.ext _ [] (.inr (.inr (.mk _ _ _ (.require _ (.cons
      (.checked _ ⟨rfl, trivial, rfl, .inl rfl, trivial⟩ ⟨trivial, trivial⟩) .nil))))) (fun _ h => nomatch h)))
      (.base _ ⟨⟨trivial, rfl, .inl rfl⟩, trivial⟩)
  · simp only [gBody, RItems.OpsOK, RStmt.OpsOK, RExpr.OpsOK, RArgs.OpsOK, RConvArgs.OpsOK, and_self]

/-- `call_progress` covers a function whose `require` calls the function itself. -/
theorem recursive_require_ends (n : Nat) (b : Bool) (x : Locals E0.layout [] × St E0) :
    Ends ((callInternal (SoundnessExamples.progOf gBody) F0 n gDecl
      (.cons (.bool b) .nil : Vals E0.layout [.bool]) [.bool]).run x).1 :=
  call_progress gBody_callsOKX (leafExt_sound_open _ _ _) F0 rfl n gDecl gDecl_sig rfl _ x

theorem recursive_require_runs :
    ((callInternal (SoundnessExamples.progOf gBody) F0 20 gDecl
      (.cons (.bool true) .nil : Vals E0.layout [.bool]) [.bool]).run (.nil, s0)).1 = .ok (.val (.bool true)) := by
  rfl

open Solidity.Lowering.P9 in
/-- The premises of `elaborated_call_progress` are met by an elaborated program. -/
theorem elaborated_call_met (fixed : Roadmap.Fixed) (n : Nat)
    (x : Locals resolution.env.layout [] × St resolution.env) :
    Ends ((callInternal (glob fixed) caller n declaration .nil [.bool]).run x).1 :=
  elaborated_call_progress AdmissionControls.truth_accepted rfl (Source.Progress.Controls.admitted fixed) caller rfl n
    declaration signature (by rw [Source.Progress.Controls.catalogue]; exact List.mem_singleton.mpr rfl) .nil x

open Solidity.Lowering.P9 in
/-- `require(truth());` -/
def requireTruth : RStmt resolution.env [] false .body [] [] :=
  .expr (τ := .tuple []) (.builtin (σs := [.bool]) .require
    (.cons (.call (rs := [.bool]) declaration signature .nil) .nil) rfl)

open Solidity.Lowering.P9 in
theorem requireTruth_frag : SFrag (leafExt (fun d => d ∈ WholeProgram.functions resolution))
    (fun d => d ∈ WholeProgram.functions resolution) requireTruth := by
  have hd : declaration ∈ WholeProgram.functions resolution := by
    rw [Source.Progress.Controls.catalogue]
    exact List.mem_singleton.mpr rfl
  have ha : ArgsFragment (E := resolution.env) (Γ := []) (fun d => d ∈ WholeProgram.functions resolution)
      (.cons (.call (rs := [.bool]) declaration signature .nil) .nil) :=
    .cons (.checked _ ⟨hd, trivial⟩ trivial) .nil
  exact .ext _ [] (.inr (.inr (.mk _ _ _ (.require _ ha)))) fun _ h => nomatch h

open Solidity.Lowering.P9 in
/-- `requireTruth` meets the premises of `elaborated_stmt_progress` and `elaborated_leafExt_sound`. -/
theorem elaborated_stmt_met (fixed : Roadmap.Fixed) (n : Nat)
    (x : Locals resolution.env.layout [] × St resolution.env) :
    Ends ((execS (glob fixed) caller n 0 none requireTruth .nil).run x).1 :=
  elaborated_stmt_progress AdmissionControls.truth_accepted rfl (Source.Progress.Controls.admitted fixed)
    (elaborated_leafExt_sound AdmissionControls.truth_accepted rfl (Source.Progress.Controls.admitted fixed))
    caller rfl n 0 none requireTruth .nil requireTruth_frag
    (by simp only [requireTruth, RStmt.OpsOK, RExpr.OpsOK, RArgs.OpsOK, RConvArgs.OpsOK, and_self])
    ⟨[], [], rfl, rfl⟩ x

end Premise

open Lean Elab Command in
run_elab do
  for target in [``Outcome.one_fuel_hides_stuck, ``Outcome.coreEnds_empty, ``Outcome.idle_called_divergent,
      ``Outcome.idle_not_ends, ``Excluded.stringLocal_outside,
      ``Excluded.twice_refused,
      ``Stuck.fragment_needs_opsOK, ``Excluded.reference_slot, ``Excluded.stringSlot_outside,
      ``Excluded.stringSlot_runs,
      ``Excluded.tuple_header, ``Excluded.header_outside, ``Excluded.header_runs, ``Excluded.ownerCheck_outside,
      ``Excluded.reads_outside, ``Excluded.modifier_refused, ``Excluded.effects_refused,
      ``Premise.builtinExt_sound_open, ``Premise.leafExt_sound_open, ``Premise.recursive_require_ends,
      ``Premise.recursive_require_runs,
      ``Premise.elaborated_call_met, ``Premise.elaborated_stmt_met] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntProgressTheorems
