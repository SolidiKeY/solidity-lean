import Solidity.MachineSpec.LifetimeCompose
import Solidity.MachineSpec.ObligationRun.Place
import Solidity.Calculus.Closers
import Solidity.Tools.Counterexample

/-!
# The premises of the machine-specification goals can be met

**Conditional part first.** `Proved` and `Interface` run the compiler of obligations, which calls the
`partial` functions `elabStmtP` and `layoutAt`. The kernel cannot unfold these, so neither premise is
proved outright: `door_deployed` assumes three equations (`Elaborated`), which say what the two return
here. `#guard` evaluates them (the third in the empty context); evaluation is not a proof.

- `Goals.machineTranslation`: `door_translated` meets the premise. `refused_translation` has an
  input for each field of `Machine.Accepted`: it is not accepted and has no translation.
- `Goals.machineLifetime`: `door_deployed` meets every premise, given `Elaborated`. `door_history` has
  two transactions; the first changes the phase, the second is rolled back. `door_left` leaves `Open`.
- `wrong_target_refuted`: with a wrong target phase, the formula `spec[Wrong]{close}` is false.
  That `specObligation` returns this formula is shown only given `Elaborated`.
- `*_fails`: for each premise an instance where it fails and the conclusion is false. That the other
  premises hold there is not claimed. `¬ Proved` and two of the `¬ Interface` assume `Elaborated`.
  For `Interface.lists` only an unlisted call is shown; for listing a function that no action calls,
  no failing instance was found.

`machineLifetime` itself is neither proved nor assumed here.
-/

namespace Solidity.Examples.NonVacuity.MachineSpecs

open Solidity.MachineSpec Solidity.Lifetime Semantics
open scoped Scoped

/-- Two phases and one guarded transition. -/
def Bare : Contract := contract!{
  enum Phase { Open, Closed }  Phase phase;
  constructor() { phase = Phase.Open; }
  function close() public { require(phase == Phase.Open); phase = Phase.Closed; }
}
/-- Its machine, with one state fact. -/
def door : Machine :=
  { var := "phase", enum := "Phase", external := ["close"], initial := ["Open"],
    facts := [⟨["Closed"], spec!(phase == 1)⟩], lines := [("close", ⟨["Open"], "Closed"⟩)] }
/-- The translated contract. -/
def Door : Contract := door.annotate Bare

/-! ## The translation: `machineTranslation` -/
/-- **The premise holds**: the clauses are accepted and translated. -/
theorem door_translated : door.Accepted Bare ∧ door.translate Bare = .ok Door :=
  ⟨Machine.translate_isOk_iff.1 ⟨_, rfl⟩, rfl⟩
/-- One input for each field of `Machine.Accepted`, in order, written to break that field. Which
field it breaks is by inspection; the theorem below proves that there is exactly one error. -/
def refused : List (Machine × Contract) := [
  ({ door with var := "other" }, Bare),
  ({ door with initial := ["Open", "Ajar"] }, Bare),
  ({ door with lines := door.lines ++ [("knock", ⟨["Open"], "Closed"⟩)] }, Bare),
  ({ door with lines := [] }, Bare),
  ({ door with external := ["close", "knock"] }, Bare),
  (door, { Bare with funs := [("close", { params := [("phase", .prim .uint)], body := [] })] }),
  ({ door with enum := "msg" }, { Bare with enums := [("msg", ["Open", "Closed"])] })]

/-- **Where the premise fails**: one error and no translation. The last part, that the input is not
its own annotated contract, is true of any input, because `annotate` adds a clause. -/
theorem refused_translation : ∀ r ∈ refused, (r.1.errors r.2).length = 1 ∧ ¬ r.1.Accepted r.2 ∧
    (∀ C', r.1.translate r.2 ≠ .ok C') ∧ r.2 ≠ r.1.annotate r.2 := by
  have errs : ∀ r ∈ refused, (r.1.errors r.2).length = 1 := by decide +kernel
  have ctor : ∀ r ∈ refused, (r.2.ctor.map (·.spec.ensures.length)) ≠
    ((r.1.annotate r.2).ctor.map (·.spec.ensures.length)) := by decide +kernel
  intro r hr
  have no : ¬ r.1.Accepted r.2 := fun h => by
    have := errs r hr; rw [Machine.errors_eq_nil_iff.2 h] at this; cases this
  exact ⟨errs r hr, no, fun _ h => no (Machine.translate_isOk_iff.1 ⟨_, h⟩),
    fun h => ctor r hr (congrArg (fun C : Contract => C.ctor.map (·.spec.ensures.length)) h)⟩

/-! ## Compiling the clauses -/
/-- `C` reads `phase` and its enum as `Bare` does. -/
structure Phased (C : Contract) : Prop where
  var : C.rootType "phase" = some (.prim .uint)
  free : C.rootType "Phase" = none
  enum : lookupBy "Phase" C.enums = some ["Open", "Closed"]

variable {C : Contract}
/-- No local is in scope. -/
structure Outer (ctx : SpecCtx C) : Prop where
  locals : ctx.locals = [] := by rfl
  refs : ctx.refs = [] := by rfl
  rets : ctx.rets = [] := by rfl
abbrev phaseAt (ctx : SpecCtx C) : NTerm C := .find ctx.storage (.root "phase")
/-- `t \\in(…)`, for the members numbered `is`. -/
def isInAt (t : NTerm C) (is : List Nat) : NRead C := fun Γ => do
  let v ← t.check (.val .uint) Γ
  let ws ← (is.map fun i : Nat => NTerm.num (C := C) i).mapM fun u => u.check (.val .uint) Γ
  pure (Fml.finiteMember v ws)

section Clauses
variable (P : Phased C) {ctx : SpecCtx C} (O : Outer ctx) {S : Name} {i : Nat}
  (num : ["Open", "Closed"].findIdx? (· == S) = some i)
include P O
theorem term_phase (k : Bool) :
    (SpecExpr.name "phase").term C ctx k = .ok (.prim .uint, phaseAt ctx) := by
  cases h : ctx.ensures <;>
    simp only [SpecExpr.term, SpecExpr.read, SpecExpr.memPath, SpecExpr.path, P.var, lookupBy,
      O.locals, O.refs, O.rets, h] <;> rfl
theorem fml_num (n : Nat) :
    (SpecExpr.binop .eqB (.name "phase") (.num n)).fml C ctx = .ok (.eq (phaseAt ctx) (.num n)) := by
  simp only [SpecExpr.fml, SpecExpr.termPair, term_phase P O, SpecExpr.term]; rfl
include num
theorem term_state (k : Bool) :
    (SpecExpr.field (.name "Phase") S).term C ctx k = .ok (.prim .uint, .num i) := by
  simp only [SpecExpr.term, P.free, P.enum, num, lookupBy, O.locals, O.refs]; rfl
theorem fml_state : (SpecExpr.binop .eqB (.name "phase") (.field (.name "Phase") S)).fml C ctx =
    .ok (.eq (phaseAt ctx) (.num i)) := by
  simp only [SpecExpr.fml, SpecExpr.termPair, term_phase P O, term_state P O num]; rfl
theorem fml_isIn : (SpecExpr.member .uint (.name "phase") [.field (.name "Phase") S]).fml C ctx =
    .ok (isInAt (phaseAt ctx) [i]) := by
  simp only [SpecExpr.fml, term_phase P O, term_state P O num, List.mapM_cons, List.mapM_nil]; rfl
theorem fml_wasIn (h : ctx.ensures = true) :
    (SpecExpr.member .uint (.old (.name "phase")) [.field (.name "Phase") S]).fml C ctx =
      .ok (isInAt (phaseAt ctx.old) [i]) := by
  have old : (SpecExpr.old (.name "phase")).term C ctx = .ok (.prim .uint, phaseAt ctx.old) := by
    rw [SpecExpr.term, if_pos h]
    exact term_phase P (ctx := ctx.old) ⟨O.locals, O.refs, O.rets⟩ _
  simp only [SpecExpr.fml, old, term_state P O num, List.mapM_cons, List.mapM_nil]; rfl
omit num in
/-- The clause every translated contract gets: `phase` is one of the two states. -/
theorem fml_range : (SpecExpr.member .uint (.name "phase")
    [.field (.name "Phase") "Open", .field (.name "Phase") "Closed"]).fml C ctx =
      .ok (isInAt (phaseAt ctx) [0, 1]) := by
  simp only [SpecExpr.fml, term_phase P O, term_state P O (S := "Open") rfl,
    term_state P O (S := "Closed") rfl, List.mapM_cons, List.mapM_nil]; rfl
end Clauses
theorem fml_time {ctx : SpecCtx C} (O : Outer ctx) (h : C.rootType "block" = none) :
    (spec!(block.timestamp <= 5)).fml C ctx = .ok (NRead.bool (.binop .le (.env .timestamp) (.num 5))) := by
  simp only [SpecExpr.fml, SpecExpr.fml.cond, SpecExpr.term, SpecExpr.termPair, O.locals, O.refs, h, lookupBy]
  rfl

section Lists
variable {ctx : SpecCtx C} {a b : SpecExpr} {φ ψ : NRead C} (ha : a.fml C ctx = .ok φ)
include ha
theorem fml_cons {es : List SpecExpr} {ψs : List (NRead C)} (hs : es.mapM (·.fml C ctx) = .ok ψs) :
    (a :: es).mapM (·.fml C ctx) = .ok (φ :: ψs) := by simp only [List.mapM_cons, ha, hs]; rfl
theorem fml_one : [a].mapM (·.fml C ctx) = .ok [φ] := fml_cons ha rfl
theorem fml_imp (hb : b.fml C ctx = .ok ψ) : [SpecExpr.imp a b].mapM (·.fml C ctx) = .ok [.imp φ ψ] :=
  fml_one (by simp only [SpecExpr.fml, ha, hb]; rfl)
theorem fml_and (hb : b.fml C ctx = .ok ψ) : [SpecExpr.binop .and a b].mapM (·.fml C ctx) = .ok [.and φ ψ] :=
  fml_one (by simp only [SpecExpr.fml, ha, hb]; rfl)
end Lists
abbrev inState (S : Name) : SpecExpr := .member .uint (.name "phase") [.field (.name "Phase") S]
abbrev line (S T : Name) : SpecExpr :=
  .binop .and (.member .uint (.old (.name "phase")) [.field (.name "Phase") S])
    (.binop .eqB (.name "phase") (.field (.name "Phase") T))
/-- Whether the clauses `es` read `old` and `oldNet`. -/
abbrev Snaps (es : List SpecExpr) (old : Bool) : Prop :=
  es.any SpecExpr.usesOld = old ∧ es.any SpecExpr.usesOldNet = false
theorem snaps (S T : Name) : Snaps [line S T] true ∧ Snaps [inState S] false := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [List.any, SpecExpr.usesOld, SpecExpr.usesOldNet, SpecExpr.usesNet, SpecExpr.any,
      SpecExpr.foldMap, List.foldl] <;> rfl

/-! ## The elaborator's part -/
/-- The one statement of a program, as the elaborator returns it. -/
def sprog : {Γ : Ctx} → Prog C [] Γ → SProg C
  | _, .cons s .nil => [⟨[], _, s⟩]
  | _, _ => []
/-- What the elaborator returns for the statement `s`. -/
abbrev elaborate (C : Contract) (s : RawStmt) : Except String (SProg C) :=
  (elabStmtsP C [s]).runFrom' { funs := C.funs } ([], 1)
/-- `constructor();` and `close();`, as an obligation writes them. -/
abbrev ctorStmt : RawStmt := .call (.name "constructor") []
abbrev closeStmt : RawStmt := .tupleAssign [] (.call "close" [])

open Lean Elab Term in
/-- `run% C, s`: the program the elaborator returns when it is run on `s`. -/
local elab "run% " C:ident ", " s:term : term => do
  elabAgainst C fun q => `(do
    let ⟨_, P⟩ ← SProg.chain [] [] (← elaborate $C $s)
    pure (Prog.quoteShared $q P).1)
/-- `phase` holds a word. -/
abbrev word : NRead C := rangeFml (.find .storage (.root "phase")) .uint
/-- **What stays a hypothesis.** `elabStmtP` and `layoutAt` are `partial`, so opaque to the
kernel: what they return for the two calls of `C` and for `phase`. -/
structure Elaborated (C : Contract) (ctor close : Prog C [] []) : Prop where
  ctor : elaborate C ctorStmt = .ok (sprog ctor)
  close : elaborate C closeStmt = .ok (sprog close)
  layout : layoutAt (C := C) (.prim .uint) (.root "phase") [] 1 = [word]
/-- The same three equations, evaluated instead of proved. -/
def agrees (C : Contract) (q : Lean.Expr) (ctor close : Prog C [] []) : Bool :=
  let same (s : RawStmt) (P : Prog C [] []) := match elaborate C s with
    | .ok [⟨[], _, t⟩] => (Prog.quoteShared q (.cons t .nil)).1 == (Prog.quoteShared q P).1
    | _ => false
  same ctorStmt ctor && same closeStmt close &&
    match (layoutAt (C := C) (.prim .uint) (.root "phase") [] 1).map (· []), (word (C := C)) [] with
    | [x], y => (x.map (Fml.quote q)).toOption == (y.map (Fml.quote q)).toOption && y.isOk
    | _, _ => false
/-- A clause list that ends with a line reads `phase`. -/
theorem layout_word (h : C.vars = [("phase", .prim .uint)])
    (l : layoutAt (C := C) (.prim .uint) (.root "phase") [] 1 = [word]) (es : List SpecExpr)
    (S T : Name) :
    layoutFmls C ((es ++ [] ++ [line S T]).flatMap SpecExpr.names ++ []) = [word] := by
  have mem : ((es ++ [] ++ [line S T]).flatMap SpecExpr.names ++ []).contains "phase" = true :=
    List.contains_iff_mem.2 (List.mem_append_left _ (List.mem_flatMap.2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by
        simp only [SpecExpr.names, List.mem_append, List.mem_cons, true_or]⟩))
  simp only [layoutFmls, h, List.filter, mem]
  exact congrArg (· ++ []) l
theorem step {α β : Type} {x : Except String α} {f : α → Except String β} {Q : β → Prop} {a : α}
    (h : x = .ok a) (h' : ∃ w, f a = .ok w ∧ Q w) : ∃ w, (x >>= f) = .ok w ∧ Q w := by
  rw [h]; exact h'
theorem remember {α : Type} {x : Except String α} {a : α} (h : x = .ok a) :
    rememberSpecResultV1 x = .ok ⟨a, h⟩ := by subst h; rfl

section Pieces
variable {body : List RawStmt} {ens : List SpecExpr} {P : SProg C} {I E R : List (NRead C)} {o : Bool}
  (hI : C.inv.mapM (·.fml C { storage := .storage, ensures := false, locals := [], result := none }) = .ok I)
  (hE : ens.mapM (·.fml C { storage := .storage, ensures := true, locals := [], result := none }) = .ok E)
include hI hE
/-- The pieces of the obligation of a `close()` without `requires`. -/
theorem close_pieces (hd : lookupBy "close" C.funs = some { params := [], body, spec := { ensures := ens } })
    (hP : elaborate C closeStmt = .ok P)
    (hR : layoutFmls C ((C.inv ++ [] ++ ens).flatMap SpecExpr.names ++ []) = R) (ho : Snaps ens o) :
    ∃ w, specPiecesWithContextV1 C "close" = .ok w ∧ w.legacy =
      (R ++ [.eq (.env .msgValue) (.num 0)], I ++ [],
        (if o || false then [.store oldVar .storage] else []) ++ [] ++ [], P, I ++ E ++ []) := by
  obtain ⟨rfl, hn⟩ := ho; subst hR
  unfold specPiecesWithContextV1; dsimp only; split
  · rename_i h; cases h.symm.trans hd
  rename_i d h; cases h.symm.trans hd
  iterate 6 refine step rfl ?_
  refine step hI (step rfl (step (remember hE) (step rfl (step hP ⟨_, rfl, ?_⟩))))
  dsimp only; rw [hn]; rfl

/-- The pieces of the obligation of a constructor without `requires`. -/
theorem ctor_pieces (hd : C.ctor = some { params := [], body, spec := { ensures := ens } })
    (hP : elaborate C ctorStmt = .ok P) (ho : Snaps ens false) :
    ∃ w, specPiecesWithContextV1 C "constructor" = .ok w ∧ w.legacy =
      ([.eq (.env .msgValue) (.num 0)], [], [.storage .mtSt] ++ ([] ++ []) ++
        [.netMt (.env .msgSender) (.env .msgValue), .setBalance (.env .msgValue)], P, I ++ E ++ []) := by
  obtain ⟨ho, hn⟩ := ho
  unfold specPiecesWithContextV1; dsimp only; split
  · rename_i h; cases h.symm.trans hd
  rename_i d h; cases h.symm.trans hd
  iterate 7 refine step rfl ?_
  refine step hI (step rfl (step (remember hE) (step rfl (step hP ⟨_, rfl, ?_⟩))))
  dsimp only; rw [ho, hn]; rfl

end Pieces
/-- An equation of `specObligation` or `entry`, from the pieces. -/
local macro "by_pieces " h:term : tactic => `(tactic| (
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, hw, h⟩ := $h; cases h
  first
    | unfold specObligation specObligationWithContextV1; rw [hw]
    | unfold entry; rw [← specPiecesWithContextV1_forget, hw]
  rfl))

/-! ## The lifetime: `machineLifetime` -/
/-- One constructor call and one external call, neither payable. -/
abbrev model (C : Contract) (deploy call : Prog C [] []) : System C Unit Unit where
  deploy := fun _ => deploy
  call := fun _ => call
/-- The conclusion of `Goals.machineLifetime`, where every action calls `close`. -/
def Follows (m : Machine) (C : Contract) (M : System C Unit Unit) : Prop :=
  (∀ s a tx t, Lifetime.Reachable M s → s.accepts tx → M.allowCall s a tx →
      M.run s a tx = .ok t → m.Moves "close" s t) ∧
    ∀ s, Lifetime.Reachable M s → ∃ S ∈ m.states C, m.At s S ∧
      ∀ a ∈ m.facts, S ∈ a.states → Sat s a.holds
/-- `Deployed` is the goal's premises and `Follows` its conclusion. -/
example (goal : Goals.machineLifetime) (m : Machine) (C₀ C : Contract) (M : System C Unit Unit)
    (h : Deployed m C₀ C M fun _ => "close") : Follows m C M :=
  goal m C₀ C Unit Unit M _ h.translated h.persistent h.ctor h.funs h.interface
/-- `tx` from the account `1` to the contract, the account `9`. -/
def tx : TTx := { selfAddress := ⟨9, rfl⟩, msgSender := ⟨1, rfl⟩ }
/-- The world of `C` whose `phase` is `n`, at the time `ts`. -/
local macro "at% " C:ident n:num ts:num : term =>
  `((⟨.cons (.prim ⟨$n, rfl⟩) .nil, [(⟨1, rfl⟩, 0)], ⟨0, rfl⟩, ⟨9, rfl⟩, ⟨$ts, rfl⟩⟩ : World $C))
theorem accepts {s : World C} (ha : s.address = ⟨9, rfl⟩) (ht : s.timestamp = ⟨0, rfl⟩) :
    s.accepts tx := ⟨ha.symm, by rw [ht]; exact Int.le_refl _, by rw [ha]; decide⟩
/-- A clause holds in a world exactly if its formula does. -/
theorem sat_iff {e : SpecExpr} {r : NRead C} {φ : Fml C []} {s : World C}
    (h : e.fml C { storage := .storage, ensures := false, locals := [], result := none } = .ok r)
    (h' : r [] = .ok φ) : Sat s e ↔ holds s.observe φ := by
  have : stateFml C e = .ok φ := by unfold stateFml; rw [h]; exact h'
  exact ⟨fun ⟨_, e, h⟩ => Except.ok.inj (this.symm.trans e) ▸ h, fun h => ⟨φ, this, h⟩⟩
theorem at_iff (S : Name) {i : Nat} (P : Phased C) {s : World C} {φ : Fml C []}
    (n : ["Open", "Closed"].findIdx? (· == S) = some i)
    (h : NRead.eq (.find .storage (.root "phase")) (.num i) [] = .ok φ) :
    door.At s S ↔ holds s.observe φ := sat_iff (fml_state P {} n) h
theorem num {n m : PrimTy.uint.Denote} (h : some n = some m) : n.1 = m.1 :=
  congrArg Subtype.val (Option.some.inj h)
/-- No world is in both phases. -/
theorem not_both {m : Machine} {C₀ : Contract} (tr : m.translate C₀ = .ok C) {s : World C}
    (ho : m.At s "Open") (hc : m.At s "Closed") : False := absurd (ho.unique tr hc) (by decide)
/-- With one line and one source, a call moves along it. -/
theorem moved {m : Machine} {S T : Name} (one : m.linesOf "close" = [⟨[S], T⟩]) {s t : World C}
    (h : m.Moves "close" s t) : m.At s S ∧ m.At t T := by
  rcases h with ⟨l, hl, _, hS, hs, ht⟩ | ⟨h, _⟩
  · rw [one] at hl; cases List.mem_singleton.1 hl; cases List.mem_singleton.1 hS; exact ⟨hs, ht⟩
  · cases one.symm.trans h

/-! ### Every premise holds of `door` -/
theorem door_phased : Phased Door := ⟨rfl, rfl, rfl⟩
abbrev doorModel : System Door Unit Unit := model Door sol[Door]{ constructor(); } sol[Door]{ close(); }
/-- The elaborator's three equations for `Door`. -/
abbrev DoorElab : Prop := Elaborated Door (run% Door, ctorStmt) (run% Door, closeStmt)
#guard agrees Door (Lean.mkConst ``Door) (run% Door, ctorStmt) (run% Door, closeStmt)
theorem door_persistent : ∀ e ∈ Door.inv, Persistent Door e := by
  intro e he
  rcases List.mem_cons.1 he with rfl | he <;> (try cases List.mem_singleton.1 he) <;>
    refine ⟨fun _ _ h => (nomatch h), ?_⟩ <;>
    simp [door, Machine.factClause, Machine.rangeClause, Machine.states, Bare, lookupBy, Machine.isIn,
      Machine.here, Machine.state, SpecExpr.any, SpecExpr.foldMap, EnvKey.ofParts]
/-- The obligations, and the range of `phase` that the entry of `close` assumes. -/
theorem door_specs : (⊨ᶠ spec[Door]{constructor}) ∧ (⊨ᶠ spec[Door]{close}) ∧
    (⊨ᶠ dl[Door]{ 0 <= find(storage, phase) ∧ find(storage, phase) <=
      115792089237316195423570985008687907853269984665640564039457584007913129639935 }) := by
  refine ⟨?_, ?_, ?_⟩ <;> sol_prove
theorem door_ctor (E : DoorElab) : specObligation Door "constructor" = .ok spec[Door]{constructor} ∧
    entry Door "constructor" = .ok ⟨[], dl[Door]{ msg.value = 0 }, _, run% Door, ctorStmt⟩ := by
  have := ctor_pieces (fml_cons (fml_range door_phased {})
    (fml_imp (fml_isIn (S := "Closed") door_phased {} rfl) (fml_num door_phased {} 1)))
    (fml_one (fml_isIn (S := "Open") door_phased {} rfl)) rfl E.ctor (snaps "Open" "Open").2
  constructor <;> by_pieces this
theorem door_close (E : DoorElab) : specObligation Door "close" = .ok spec[Door]{close} ∧
    entry Door "close" = .ok ⟨[], dl[Door]{ (0 <= find(storage, phase) ∧ find(storage, phase) <=
      115792089237316195423570985008687907853269984665640564039457584007913129639935) ∧
      msg.value = 0 }, _, run% Door, closeStmt⟩ := by
  have := close_pieces (fml_cons (fml_range door_phased {})
    (fml_imp (fml_isIn (S := "Closed") door_phased {} rfl) (fml_num door_phased {} 1)))
    (fml_and (fml_wasIn (S := "Open") door_phased {} rfl rfl) (fml_state (S := "Closed") door_phased {} rfl))
    rfl E.close (layout_word rfl E.layout _ _ _) (snaps _ _).1
  constructor <;> by_pieces this

theorem door_interface (E : DoorElab) : Interface doorModel door.external fun _ => "close" where
  lists f := ⟨fun h => ⟨(), (List.mem_singleton.1 h).symm⟩, fun ⟨_, h⟩ => h ▸ List.mem_singleton_self _⟩
  calls s a tx σ t _ _ _ enter run := by
    by_cases zero : tx.msgValue.1 = 0
    · obtain ⟨σ', o, e, r, w⟩ := System.run_ok run
      rw [World.enter_zero s tx zero] at enter e; cases enter; cases e
      exact ⟨[], _, _, _, (door_close E).2, [], Heap.empty, (),
        ⟨door_specs.2.2 _, congrArg some (Subtype.ext zero)⟩, o, r, w⟩
    · simp [System.run, zero] at run
  deploys d tx σ _ run := by
    by_cases zero : tx.msgValue.1 = 0
    · unfold Contract.deployT at run; rw [zero] at run
      obtain ⟨o, r, w⟩ := bind_ok run
      cases w; exact ⟨[], _, _, _, (door_ctor E).2, [], Heap.empty, (), congrArg some (Subtype.ext zero), o, r, rfl⟩
    · simp [Contract.deployT, zero, show (Door.ctor.map (·.payable)).getD false = false from rfl] at run

/-- **Every premise of `machineLifetime`**, given the elaborator's three equations. -/
theorem door_deployed (E : DoorElab) : Deployed door Bare Door doorModel fun _ => "close" where
  translated := rfl
  persistent := door_persistent
  ctor := ⟨_, (door_ctor E).1, door_specs.1⟩
  funs _ h := by cases List.mem_singleton.1 h; exact ⟨_, (door_close E).1, door_specs.2.1⟩
  interface := door_interface E

/-! ### A history -/
theorem door_at0 : door.At (at% Door 0 0) "Open" := (at_iff "Open" door_phased rfl rfl).2 rfl
theorem door_at1 : door.At (at% Door 1 0) "Closed" := (at_iff "Closed" door_phased rfl rfl).2 rfl
theorem door_init : doorModel.Init (at% Door 0 0) := ⟨(), tx, _, trivial, rfl, rfl⟩
theorem door_step : Step doorModel (at% Door 0 0) (.call () tx) (at% Door 1 0) :=
  .commit (accepts rfl rfl) trivial rfl
/-- **A history of two transactions**, of a deployed `Door`: `close()` commits and changes the
phase; a second `close()` is refused by the guard and rolled back. -/
theorem door_history : doorModel.Init (at% Door 0 0) ∧
    Trace doorModel (at% Door 0 0) [.call () tx, .call () tx] (at% Door 1 0) ∧
    door.At (at% Door 0 0) "Open" ∧ door.At (at% Door 1 0) "Closed" :=
  ⟨door_init, .cons door_step (.cons (.rollback (accepts rfl rfl) trivial rfl (.inl rfl)) (.nil _)),
    door_at0, door_at1⟩
/-- **The first phase is really left**: a reached world that is not in `Open`. -/
theorem door_left : ∃ s, Lifetime.Reachable doorModel s ∧ door.At s "Closed" ∧ ¬ door.At s "Open" :=
  ⟨_, .step (.init door_init) door_step, door_at1, fun h => not_both door_translated.2 h door_at1⟩

/-! ## Each premise fails somewhere, and the conclusion with it -/
/-- `door` with the target `Open`; `Closed` is then declared initial, or the clauses are refused. -/
def wrong : Machine :=
  { door with initial := ["Open", "Closed"], facts := [], lines := [("close", ⟨["Open"], "Open"⟩)] }
def Wrong : Contract := wrong.annotate Bare
theorem wrong_phased : Phased Wrong := ⟨rfl, rfl, rfl⟩
#guard agrees Wrong (Lean.mkConst ``Wrong) (run% Wrong, ctorStmt) (run% Wrong, closeStmt)
theorem wrong_ctor : wrong.translate Bare = .ok Wrong ∧ (⊨ᶠ spec[Wrong]{constructor}) := ⟨rfl, by sol_prove⟩
/-- **The obligation is not trivial**: with the wrong target phase it is false. -/
theorem wrong_target_refuted : ¬ (⊨ᶠ spec[Wrong]{close}) := by sol_refute
/-- `translated` fails for `wrong`, `Bare` and `Door`: the call ends in `Closed`, no target of `wrong`. -/
theorem translated_fails : wrong.translate Bare ≠ .ok Door ∧ ¬ Follows wrong Door doorModel := by
  refine ⟨fun h => absurd (congrArg (·.inv.length) (Except.ok.inj h)) (by decide), fun h => ?_⟩
  exact not_both (m := door) door_translated.2
    (moved rfl (h.1 _ () tx _ (.init door_init) (accepts rfl rfl) trivial rfl)).2 door_at1
/-- `funs` fails for `Wrong`, given the elaborator's equations. -/
theorem funs_fails : (Elaborated Wrong (run% Wrong, ctorStmt) (run% Wrong, closeStmt) → ¬ Proved Wrong "close") ∧
    ¬ Follows wrong Wrong (model Wrong sol[Wrong]{ constructor(); } sol[Wrong]{ close(); }) := by
  refine ⟨fun E ⟨_, e, v⟩ => ?_, fun h => ?_⟩
  · have := close_pieces (fml_one (fml_range wrong_phased {})) (fml_and (fml_wasIn (S := "Open") wrong_phased {} rfl rfl)
      (fml_state (S := "Open") wrong_phased {} rfl)) rfl E.close (layout_word rfl E.layout _ _ _) (snaps _ _).1
    have eq : specObligation Wrong "close" = .ok spec[Wrong]{close} := by by_pieces this
    exact wrong_target_refuted (Except.ok.inj (eq.symm.trans e) ▸ v)
  · exact not_both wrong_ctor.1 (moved rfl (h.1 (at% Wrong 0 0) () tx (at% Wrong 1 0)
      (.init ⟨(), tx, _, trivial, rfl, rfl⟩) (accepts rfl rfl) trivial rfl)).2 ((at_iff "Closed" wrong_phased rfl rfl).2 rfl)

/-- `door` with a fact of `Open` that is false. -/
def lying : Machine := { door with facts := [⟨["Open"], spec!(phase == 1)⟩] }
def Lying : Contract := lying.annotate Bare
theorem lying_phased : Phased Lying := ⟨rfl, rfl, rfl⟩
#guard agrees Lying (Lean.mkConst ``Lying) (run% Lying, ctorStmt) (run% Lying, closeStmt)
theorem lying_specs : ¬ (⊨ᶠ spec[Lying]{constructor}) ∧ (⊨ᶠ spec[Lying]{close}) :=
  ⟨by sol_refute, by sol_prove⟩
/-- `ctor` fails for `Lying`, given the elaborator's equations: the fact fails once deployed. -/
theorem ctor_fails : (Elaborated Lying (run% Lying, ctorStmt) (run% Lying, closeStmt) →
      ¬ Proved Lying "constructor") ∧
    ¬ Follows lying Lying (model Lying sol[Lying]{ constructor(); } sol[Lying]{ close(); }) := by
  refine ⟨fun E ⟨_, e, v⟩ => ?_, fun h => ?_⟩
  · have := ctor_pieces (fml_cons (fml_range lying_phased {})
      (fml_imp (fml_isIn (S := "Open") lying_phased {} rfl) (fml_num lying_phased {} 1)))
      (fml_one (fml_isIn (S := "Open") lying_phased {} rfl)) rfl E.ctor (snaps "Open" "Open").2
    have eq : specObligation Lying "constructor" = .ok spec[Lying]{constructor} := by by_pieces this
    exact lying_specs.1 (Except.ok.inj (eq.symm.trans e) ▸ v)
  · obtain ⟨S, _, hS, facts⟩ := h.2 (at% Lying 0 0) (.init ⟨(), tx, _, trivial, rfl, rfl⟩)
    cases hS.unique (C₀ := Bare) rfl ((at_iff "Open" lying_phased rfl rfl).2 rfl)
    exact absurd (num ((sat_iff (fml_num lying_phased {} 1) rfl).1
      (facts _ (List.mem_singleton_self _) (List.mem_singleton_self _)))) (by decide)

/-- `Bare`, deployed by the time `5`, which is the fact of `Open`. -/
def Early : Contract := contract!{
  enum Phase { Open, Closed }  Phase phase;
  constructor() { require(block.timestamp <= 5); phase = Phase.Open; }
  function close() public { require(phase == Phase.Open); phase = Phase.Closed; }
}
def timed : Machine := { door with facts := [⟨["Open"], spec!(block.timestamp <= 5)⟩] }
def Timed : Contract := timed.annotate Early
theorem timed_phased : Phased Timed := ⟨rfl, rfl, rfl⟩
theorem timed_specs : (⊨ᶠ spec[Timed]{constructor}) ∧ (⊨ᶠ spec[Timed]{close}) := ⟨by sol_prove, by sol_prove⟩
/-- `persistent` fails for `Timed`: waiting until `6` stays in `Open`, whose fact then fails. -/
theorem persistent_fails : ¬ (∀ e ∈ Timed.inv, Persistent Timed e) ∧
    ¬ Follows timed Timed (model Timed sol[Timed]{ constructor(); } sol[Timed]{ close(); }) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (h _ (.tail _ (.head _))).2
    simp [timed, door, Machine.factClause, Machine.isIn, Machine.here, Machine.state, SpecExpr.any,
      SpecExpr.foldMap, EnvKey.ofParts] at this
  · obtain ⟨S, _, hS, facts⟩ := h.2 (at% Timed 0 6) (.step (s := at% Timed 0 0)
      (.init ⟨(), tx, _, trivial, rfl, rfl⟩) (.wait (by decide)))
    cases hS.unique (C₀ := Early) rfl ((at_iff "Open" timed_phased rfl rfl).2 rfl)
    have := (sat_iff (fml_time {} rfl) rfl).1 (facts _ (List.mem_singleton_self _) (List.mem_singleton_self _))
    exact absurd (of_decide_eq_true (Option.some.inj this)) (by decide)
/-- `close` is not declared external, so the machine has no clause for it. -/
def hidden : Machine := { wrong with external := [], lines := [] }
def Hidden : Contract := hidden.annotate Bare
theorem hidden_phased : Phased Hidden := ⟨rfl, rfl, rfl⟩
/-- `Interface.lists` fails for `Hidden`: the unlisted call changes the phase. -/
theorem lists_fails : ¬ (∀ f, f ∈ hidden.external ↔ ∃ _ : Unit, "close" = f) ∧
    ¬ Follows hidden Hidden (model Hidden sol[Hidden]{ constructor(); } sol[Hidden]{ close(); }) := by
  refine ⟨fun h => (nomatch (h "close").2 ⟨(), rfl⟩), fun h => ?_⟩
  rcases h.1 (at% Hidden 0 0) () tx (at% Hidden 1 0) (.init ⟨(), tx, _, trivial, rfl, rfl⟩)
    (accepts rfl rfl) trivial rfl with ⟨_, hl, _⟩ | ⟨_, S, h0, h1⟩
  · cases hl
  · cases h0.unique (C₀ := Bare) rfl ((at_iff "Open" hidden_phased rfl rfl).2 rfl)
    exact not_both (C₀ := Bare) rfl h1 ((at_iff "Closed" hidden_phased rfl rfl).2 rfl)

/-- The call has no guard. -/
abbrev unguarded : System Door Unit Unit := model Door sol[Door]{ constructor(); } sol[Door]{ phase = Phase.Closed; }
/-- `Interface.calls` fails for `unguarded`: it also runs from `Closed`, where no transition starts. -/
theorem calls_fails : (DoorElab → ¬ Interface unguarded door.external fun _ => "close") ∧
    ¬ Follows door Door unguarded := by
  have closed : Lifetime.Reachable unguarded (at% Door 1 0) := .step (s := at% Door 0 0) (a := .call () tx)
    (.init ⟨(), tx, _, trivial, rfl, rfl⟩) (.commit (accepts rfl rfl) trivial rfl)
  refine ⟨fun E h => ?_, fun h => ?_⟩
  · obtain ⟨_, _, _, _, e, _, _, _, _, _, run, _⟩ :=
      h.calls _ () tx _ (at% Door 1 0) closed (accepts rfl rfl) trivial rfl rfl
    cases (door_close E).2.symm.trans e; cases run
  · exact not_both door_translated.2
      (moved rfl (h.1 _ () tx (at% Door 1 0) closed (accepts rfl rfl) trivial rfl)).1 door_at1

/-- The deployment leaves a word that is no phase. -/
abbrev misdeployed : System Door Unit Unit := model Door sol[Door]{ phase = 2; } sol[Door]{ close(); }
/-- `Interface.deploys` fails for `misdeployed`: the deployed world is in no state. -/
theorem deploys_fails : (DoorElab → ¬ Interface misdeployed door.external fun _ => "close") ∧
    ¬ Follows door Door misdeployed := by
  refine ⟨fun E h => ?_, fun h => ?_⟩
  · obtain ⟨_, _, _, _, e, _, _, _, _, _, run, w⟩ := h.deploys () tx _ trivial rfl
    cases (door_ctor E).2.symm.trans e; cases run
    exact absurd (show (0 : Int) = 2 from congrArg (fun w : World Door =>
      match w.storage with | .cons (.prim n) .nil => n.1) w) (by decide)
  · obtain ⟨S, hS, here, _⟩ := h.2 (at% Door 2 0) (.init ⟨(), tx, _, trivial, rfl, rfl⟩)
    rcases List.mem_cons.1 (show S ∈ ["Open", "Closed"] from hS) with rfl | hS
    · exact absurd (num ((at_iff "Open" door_phased rfl rfl).1 here)) (by decide)
    · cases List.mem_singleton.1 hS
      exact absurd (num ((at_iff "Closed" door_phased rfl rfl).1 here)) (by decide)

/-- The main results, for one pin of the axioms. -/
theorem all : True := by
  have := @door_translated; have := @refused_translation; have := @door_deployed; have := @door_history
  have := @door_left; have := @wrong_target_refuted; have := @translated_fails; have := @persistent_fails
  have := @ctor_fails; have := @funs_fails; have := @lists_fails; have := @calls_fails
  have := @deploys_fails; have := @timed_specs; trivial
/-- info: 'Solidity.Examples.NonVacuity.MachineSpecs.all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms all
end Solidity.Examples.NonVacuity.MachineSpecs
