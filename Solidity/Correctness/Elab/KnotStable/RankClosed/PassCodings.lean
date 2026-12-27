import Solidity.Correctness.Elab.KnotStable.RankClosed.TryPushCodings
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws

/-!
# The preprocessing passes do not raise the count of encoders and decoders

For any `g` that meets `TryPushCodings.Conditions`, that module shows of each pass (`orderNamed_le`,
`fnPure_le`, `bytesPure_le`, `narrowPure_le`), at every contract, reader and scope, that a result has
at most the value of the input, and `prepared_le` has it for a statement's own expressions. This one
lifts that to nested statements, treats the passes before loop lowering, and discharges the conditions.

* `loopPrepared_kept`, `prepared_kept`: the passes keep the nested statements and do not raise the
  maximum over a statement's own expressions. So `LoopCodings.peak`, the maximum over a statement
  and its nested statements, does not rise. `passesKeep` is the hypothesis `PassesKeep` of
  `LoopCodings.loop_step`; `prepared_peak` is the same with `narrowPure`.
* `own_le`: each call that the field `own` of `StmtBounds` compares with a statement has at most the
  statement's `peak`. This is `≤`; the strict inequality of that field is not proved.
* `coding_conditions`: the conditions hold for `OutputCodings.count u`, the most that calls charge
  by `u` along one path of an expression, if `u` charges only `codingNames`: the encoders and
  decoders, `ecrecover` and `erc7201`. `codingIn_conditions` has a name declared in scope free, and
  `codings_conditions` is for `OutputCodings.codings`. So `codings_loop_step` is `loop_step` at
  `codings` with no hypothesis on the passes.

The count is along a path because a sum over all calls (`LoopCodings.calls`) is **not** kept: the
passes copy subexpressions.

* `orderNamed_raises_sum`: `orderNamed` looks an argument up once per parameter, so a sum rises where
  a contract repeats a parameter name, whichever name is counted. solc rejects such a contract, but
  the bounds are for arbitrary ones. This needs no premise. `TryPushCodings.sum_fails` has the
  consequence for `TryBounds`.
* `sum_kept_iff`: so `orderNamed` keeps the sum exactly if no name is counted. The weakest correction
  of the counted set is the empty set, which is of no use.
* `fnPure_raises_sum`: `fnPure` writes the function value of `h.selector` twice. The witness
  `(abi.encode().length == 0 ? this.g : this.g).selector` is ordinary Solidity. It has one premise, that
  the opaque `canonFnTy` keeps the type `function()`; that is evaluated and not proved.

The correction therefore leaves the counted names as they are and changes how calls add up. No
potential is defined, and `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.PassCodings
open Semantics ElabV2 ElabV3 ElabAgree StmtDecreases
open OutputCodings (count coders codingCost codings)
open LoopCodings (calls callsList most most_le peak peak_le PassesKeep)
open TryPushCodings (Conditions count_conditions le_most orderNamed_le fnPure_le bytesPure_le prepared_le)
open Correctness.Lowering.Total.FunctionTypeParserLaws (fnParts?_fnTyStr)
open Correctness.Lowering.Total.FunctionTypeParserLaws.Str (startsWith_mk drop_mk)
open Correctness.Lowering.Total.FunctionTypeRoundTrip (toNat?_mk natL)

variable {g : RawExpr → Nat} {C : Contract}

/-! ## Statements -/

/-- `s'` has the nested statements of `s`, and no expression above those of `s`. -/
def Kept (g : RawExpr → Nat) (s s' : RawStmt) : Prop :=
  s'.blocks = s.blocks ∧ most g s'.exprs ≤ most g s.exprs

theorem Kept.trans {s t r : RawStmt} (h : Kept g s t) (k : Kept g t r) : Kept g s r :=
  ⟨k.1.trans h.1, Nat.le_trans k.2 h.2⟩

/-- The maximum over a statement and its nested statements does not rise. -/
theorem Kept.peak {s s' : RawStmt} (h : Kept g s s') : peak g s' ≤ peak g s :=
  have ⟨own, deep⟩ := peak_le.mp (Nat.le_refl (LoopCodings.peak g s))
  peak_le.mpr ⟨most_le.mp (Nat.le_trans h.2 (most_le.mpr own)), h.1 ▸ deep⟩

/-- A rewriting of a statement's expressions keeps the maximum if it raises no expression. -/
theorem mapExprsM_kept {f : RawExpr → Except String RawExpr} {s s' : RawStmt}
    (keep : ∀ e out, f e = .ok out → g out ≤ g e) (run : s.mapExprsM f = .ok s') : Kept g s s' :=
  ⟨RawStmt.mapExprsM_blocks f s s' run, most_le.mpr fun e he => by
    obtain ⟨x, hx, rfl | step⟩ := RawStmt.mapExprsM_origin f s s' run e he
    · exact le_most hx
    · exact Nat.le_trans (keep x e step) (le_most hx)⟩

section Prepared
variable [FreshNames] {Γ : ECtx} (h : Conditions g)
include h

/-- The conversion of a value to the `bytesN` it is written to raises nothing. -/
private theorem toBytes_le {n : Option Nat} {o e z : RawExpr} (run : toBytesAt? C Γ n o e = .ok z) :
    g z ≤ g e := by
  unfold toBytesAt? toBytesAt widenBytes at run
  repeat' split at run
  all_goals first
    | (cases run; done)
    | (cases run
       repeat' first
        | exact Nat.le_refl _
        | (refine h.node_le rfl ?_
           simp only [RawExpr.parts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
             implies_true, and_true])
        | (refine h.written_le (.type _ _) ?_; simp only [List.forall_mem_singleton])
        | refine And.intro ?_ ?_)
    | (obtain ⟨_, _, ⟨⟩⟩ := bind_ok run; refine h.node_le rfl ?_; simp [RawExpr.parts])

/-- **`bytesStmt` keeps the maximum**, with the conversions it adds to a written value. -/
theorem bytesStmt_kept {s s' : RawStmt} (run : bytesStmt C Γ s = .ok s') : Kept g s s' := by
  refine ⟨RawStmt.bytesStmt_blocks C Γ s s' run, ?_⟩
  unfold bytesStmt at run
  obtain ⟨mid, step, finish⟩ := bind_ok run
  refine Nat.le_trans ?_ (mapExprsM_kept (bytesPure_le h) step).2
  split at finish
  case h_5 => cases finish; exact Nat.le_refl _
  all_goals
    obtain ⟨c, conv, ⟨⟩⟩ := bind_ok finish
    have := toBytes_le h conv
    simp only [RawStmt.exprs, Option.toList_some, most]
    omega

/-- **The passes before loop lowering keep the maximum.** -/
theorem loopPrepared_kept {sc : ElabScope} {s s' : RawStmt} (run : LoopPrepared C sc Γ s s') :
    Kept g s s' := by
  obtain ⟨_, _, named, fns, bytes⟩ := run
  exact ((mapExprsM_kept (orderNamed_le h sc.funs) named).trans
    (mapExprsM_kept (fnPure_le h) fns)).trans (bytesStmt_kept h bytes)

/-- **The hypothesis `PassesKeep` of `LoopCodings.loop_step` holds.** -/
theorem passesKeep (sc : ElabScope) (s : RawStmt) : PassesKeep C g sc Γ s :=
  fun _ run => (loopPrepared_kept h run).peak

/-- **All four passes keep the maximum.** -/
theorem prepared_kept {sc : ElabScope} {s s' : RawStmt} (run : Prepared C sc Γ s s') : Kept g s s' := by
  obtain ⟨_, _, _, named, fns, bytes, narrow⟩ := run
  exact ⟨(RawStmt.mapExprsM_blocks _ _ _ narrow).trans
    (loopPrepared_kept h ⟨_, _, named, fns, bytes⟩).1, prepared_le h ⟨_, _, _, named, fns, bytes, narrow⟩⟩

/-- All four passes keep the maximum over a statement and its nested statements. -/
theorem prepared_peak {sc : ElabScope} {s s' : RawStmt} (run : Prepared C sc Γ s s') :
    peak g s' ≤ peak g s := (prepared_kept h run).peak

omit [FreshNames] in
/-- A call that `StmtDecreases.requests` lists has at most the value of the expression. -/
theorem requests_le (e r : RawExpr) (hr : r ∈ requests C e) : g r ≤ g e := by
  cases e with
  | call => cases List.mem_singleton.mp hr; exact Nat.le_refl _
  | named f ns as =>
    cases List.mem_singleton.mp hr
    refine (h.named _ _ _ _ (most_le.mpr fun a ha => ?_)).1
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
    cases hl : lookupBy p (ns.zip as) with
    | none => exact h.node_le rfl nofun
    | some e => exact le_most (List.of_mem_zip (lookupBy_eq_some_mem hl)).2
  | field a | unop _ a | incDec _ a | newArr _ a =>
    exact Nat.le_trans (requests_le a r hr) (h.mem (by simp [RawExpr.parts]))
  | index a b | binop _ a b =>
    rcases List.mem_append.mp hr with q | q
    · exact Nat.le_trans (requests_le a r q) (h.mem (by simp [RawExpr.parts]))
    · exact Nat.le_trans (requests_le b r q) (h.mem (by simp [RawExpr.parts]))
  | modular _ a b c =>
    rcases List.mem_append.mp hr with q | q
    · exact Nat.le_trans (requests_le a r q) (h.mem (by simp [RawExpr.parts]))
    rcases List.mem_append.mp q with q | q
    · exact Nat.le_trans (requests_le b r q) (h.mem (by simp [RawExpr.parts]))
    · exact Nat.le_trans (requests_le c r q) (h.mem (by simp [RawExpr.parts]))
  | _ => cases hr

/-- **The requests that the field `own` of `StmtBounds` compares** are at most the statement. -/
theorem own_le {sc : ElabScope} {s s' : RawStmt} (run : Prepared C sc Γ s s') :
    ∀ e ∈ s'.exprs, ∀ r ∈ requests C e, g r ≤ peak g s := fun e he r hr =>
  Nat.le_trans (requests_le h e r hr) (Nat.le_trans (le_most he)
    (Nat.le_trans (prepared_kept h run).2 (most_le.mpr (peak_le.mp (Nat.le_refl _)).1)))

end Prepared

/-! ## The encoders and decoders -/

/-- The encoders and decoders, and the two built-ins that request an encoding. -/
def codingNames : List String := "ecrecover" :: "erc7201" :: coders

private theorem not_prefixed {p t f : String} (h : f.data = p.data ++ t.data)
    (hp : p ∈ ["uint", "int", "bool", "#abiBytes", "#bytesPrefix"]) : f ∉ codingNames := by
  intro hf
  have table : ∀ p ∈ ["uint", "int", "bool", "#abiBytes", "#bytesPrefix"], ∀ c ∈ codingNames,
      p.data.isPrefixOf c.data = false := by decide
  have := table p hp f hf
  rw [h, List.isPrefixOf_iff_prefix.mpr (List.prefix_append ..)] at this
  cases this

private theorem tyName_free (p : PrimTy) (n : Nat) : tyName p n ∉ codingNames := by
  have hp : p.toStr ∈ ["uint", "int", "bool", "#abiBytes", "#bytesPrefix"] := by cases p <;> decide
  unfold tyName
  split
  · exact not_prefixed (t := toString n) (by simp only [String.data_append]; rfl) hp
  · exact not_prefixed (t := "") (by rw [show "".data = [] from rfl, List.append_nil]) hp

private theorem empty_number : "".toNat? = none := toNat?_mk []

private theorem no_conversion : ∀ c ∈ codingNames,
    castTy? c = none ∧ bytesTy? c = none ∧ c ≠ "bool" ∧ c ≠ "address" := by
  intro c hc
  have narrow : narrowTy? c = none := by
    have table := (by decide : ∀ c ∈ codingNames,
      decide (c.data.take 4 = "uint".data) = false ∧ decide (c.data.take 3 = "int".data) = false) c hc
    unfold narrowTy?
    rw [show c.startsWith "uint" = false from (startsWith_mk c.data _).trans table.1,
      show c.startsWith "int" = false from (startsWith_mk c.data _).trans table.2]
    simp only [Bool.false_eq_true, if_false, empty_number]
  have bytes : bytesTy? c = none := by
    have table := (by decide : ∀ c ∈ codingNames,
      decide (c.data.take 5 = "bytes".data) = false ∨ natL (c.data.drop 5) = none) c hc
    unfold bytesTy?
    rcases table with no | no
    · rw [show c.startsWith "bytes" = false from (startsWith_mk c.data _).trans no]; rfl
    · rw [show c.drop 5 = ⟨c.data.drop 5⟩ from drop_mk c.data 5, toNat?_mk, no]; exact ite_self _
  refine ⟨?_, bytes, (by decide : ∀ c ∈ codingNames, c ≠ "bool" ∧ c ≠ "address") c hc⟩
  unfold castTy?
  rw [narrow]
  exact (by decide : ∀ c ∈ codingNames, (match c with
    | "uint" | "uint256" => some (PrimTy.uint, 256)
    | "int" | "int256" => some (PrimTy.int, 256)
    | _ => none) = none) c hc

/-- **A charge on encoders and decoders alone meets the conditions**, whatever each costs. -/
theorem coding_conditions {u : String → Nat} (only : ∀ f, f ∉ codingNames → u f = 0) :
    Conditions (count u) := count_conditions fun f hf => only f <| by
  cases hf with
  | type p n => exact tyName_free p n
  | primitive prim =>
    intro hc
    obtain ⟨cast, bytes, bool, address⟩ := no_conversion f hc
    simp [cast, bytes, bool, address] at prim
  | fixed hf => exact (by decide : ∀ f ∈ ["bytes24", "uint8", "uint", "int", "bytes", "keccak256",
      bytesIndexName, bytesLitName], f ∉ codingNames) f hf
  | bytePrefix n =>
    exact not_prefixed (p := "#bytesPrefix") (t := toString n) (String.data_append ..) (by decide)
  | mark n =>
    exact not_prefixed (p := "#abiBytes") (t := toString n)
      (by simp only [abiBytesMark, String.data_append]; rfl) (by decide)

/-- As `OutputCodings.codingCost`, with `ecrecover` and `erc7201`: one for each of `codingNames` that
`sc` does not declare as a function; `#sliceDecode` is no scoped name. -/
def codingIn (sc : ElabScope) (f : String) : Nat :=
  if codingNames.contains f && (f == "#sliceDecode" || sc.funs.all (·.1 != f)) then 1 else 0

/-- **The conditions hold for the encoders and decoders, with a name declared in scope free.** -/
theorem codingIn_conditions (sc : ElabScope) : Conditions (count (codingIn sc)) :=
  coding_conditions fun f hf => by
    have : codingNames.contains f = false := Bool.eq_false_iff.mpr (hf <| List.contains_iff_mem.mp ·)
    simp only [codingIn, this, Bool.false_and, Bool.false_eq_true, if_false]

/-- **The conditions hold for `OutputCodings.codings`**, in every scope. -/
theorem codings_conditions (sc : ElabScope) : Conditions (codings sc) :=
  coding_conditions fun f hf => by
    have : coders.contains f = false := Bool.eq_false_iff.mpr fun h =>
      hf (.tail _ (.tail _ (List.contains_iff_mem.mp h)))
    simp only [codingCost, this, Bool.false_and, Bool.false_eq_true, if_false]

/-- **The loop step at `codings`, with nothing assumed of the passes**: every statement that a
prepared source loop is lowered to is below the loop, by its codings or, at equal ones, by
`loopWeight`. -/
theorem codings_loop_step [FreshNames] {Γ : ECtx} {sc : ElabScope} {s s' : RawStmt}
    {ss : List RawStmt} (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s')
    (low : Lowers sc s' ss) : ∀ t ∈ ss, Prod.Lex (· < ·) (· < ·)
      (peak (codings sc) t, loopWeight t) (peak (codings sc) s, loopWeight s) :=
  LoopCodings.loop_step (LoopCodings.exprPotential_terms rfl rfl rfl rfl) source
    (passesKeep (codings_conditions sc) sc s) prep low

/-! ## A sum over all calls rises -/

/-- `contract C { function g() public {} }`. -/
private def one : Contract := { vars := [], funs := [("g", { params := [], body := [] })] }
/-- `abi.encode().length == 0 ? this.g : this.g`. -/
private def picked : RawExpr :=
  .ternary (.binop .eqB (.field (.call "abi.encode" []) "length") (.num 0))
    (.field (.name "this") "g") (.field (.name "this") "g")

private theorem picked_type [FreshNames] (canon : canonFnTy [] (fnTyStr [] [] false) = fnTyStr [] [] false) :
    ∃ ty, fnTyOfExpr one [] picked = some ty ∧ fnParts? ty = some ([], [], true) :=
  have parts (ext : Bool) : fnParts? (fnTyStr [] [] ext) = some ([], [], ext) :=
    fnParts?_fnTyStr ext (by simp) (by simp)
  ⟨fnTyStr [] [] true, by
    rw [show fnTyOfExpr one [] picked = FunDecl.extTy? one { params := [], body := [] } from rfl,
      FunDecl.extTy?, show FunDecl.sigTy? one { params := [], body := [] } =
        some (canonFnTy [] (fnTyStr [] [] false)) by
        simp only [FunDecl.sigTy?, List.mapM_nil, pure_bind]; rfl, canon]
    simp only [Option.map_some, parts], parts true⟩

/-- **`fnPure` raises a sum over all calls**, for every predicate that selects `abi.encode`:
`(abi.encode().length == 0 ? this.g : this.g).selector` has one such call and its result two,
because the pass writes the function value `v` as `v - v / 2^32 * 2^32`. `canonFnTy` is `partial`,
so that it keeps the type `function()` is a premise here, evaluated below. -/
theorem fnPure_raises_sum [FreshNames] {p : String → Bool} (hp : p "abi.encode" = true)
    (canon : canonFnTy [] (fnTyStr [] [] false) = fnTyStr [] [] false) :
    ∃ out, fnPure one [] (.field picked "selector") = .ok out ∧
      calls p (.field picked "selector") = 1 ∧ calls p out = 2 := by
  obtain ⟨ty, type, parts⟩ := picked_type canon
  obtain ⟨sel, hash⟩ : ∃ sel, fnSelector? one "g" = some sel := ⟨_, rfl⟩
  have member : fnPure one [] (.field (.name "this") "g") =
      .ok (.binop .add (.binop .mul (.env .selfAddress) (.num selShift)) (.num sel)) := by
    rw [fnPure_field_old, if_neg (by decide),
      show extMember? one [] (.field (.name "this") "g") = some (.env .selfAddress, "g") from rfl]
    simp only [hash, (fnPure_other one []).2.2.2]
    rfl
  have test : fnPure one [] (.field (.call "abi.encode" []) "length") =
      .ok (.field (.call "abi.encode" []) "length") := by
    rw [fnPure_field_old, if_neg (by decide),
      show extMember? one [] (.field (.call "abi.encode" []) "length") = none from rfl]
    simp only [fnPure_call_nil]
    rfl
  let v : RawExpr := .binop .add (.binop .mul (.env .selfAddress) (.num selShift)) (.num sel)
  let w : RawExpr := .ternary (.binop .eqB (.field (.call "abi.encode" []) "length") (.num 0)) v v
  have value : fnPure one [] picked = .ok w := by
    rw [picked, fnPure_ternary, fnPure_binop, test, (fnPure_other one []).1, member]
    rfl
  refine ⟨.binop .sub w (.binop .mul (.binop .div w (.num selShift)) (.num selShift)), ?_, ?_, ?_⟩
  · rw [fnPure_field_old, if_pos (by decide), show extMember? one [] picked = none from rfl]
    dsimp only
    rw [type]
    dsimp only
    rw [parts]
    dsimp only
    rw [value]
    rfl
  · simp [picked, calls, callsList, hp]
  · simp [w, v, calls, callsList, hp]

#guard canonFnTy [] (fnTyStr [] [] false) == fnTyStr [] [] false

/-- **`orderNamed` raises a sum over all calls** where a parameter name repeats, whichever name `f` is
counted: it looks the argument up once per parameter. `g({x: f(), x: 0})` becomes `g(f(), f())`.
The contract declares `f` too, because an undeclared `addmod` is read as an operator. -/
theorem orderNamed_raises_sum {p : String → Bool} {f : String} (hp : p f = true) :
    let funs := [("g", ({ params := [("x", .prim .uint), ("x", .prim .uint)], body := [] } : FunDecl)),
      (f, { params := [], body := [] })]
    let e : RawExpr := .named "g" ["x", "x"] [.call f [], .num 0]
    ∃ out, e.orderNamed funs = .ok out ∧ calls p out = calls p e + 1 := by
  refine ⟨.call "g" [.call f [], .call f []], ?_, ?_⟩
  · obtain ⟨n, fuel⟩ : ∃ n, RawExpr.mapMSlack +
        (RawExpr.named "g" ["x", "x"] [.call f [], .num 0]).fuel = n + 2 :=
      ⟨_, (Nat.sub_add_cancel (by simp only [RawExpr.mapMSlack]; omega)).symm⟩
    rw [RawExpr.orderNamed, RawExpr.mapM, fuel]
    simp [RawExpr.mapMFuel, lookupBy, pure, Except.pure, bind, Except.bind]
  · simp [calls, callsList, hp]

mutual
private theorem calls_none {p : String → Bool} (h : ∀ f, p f = false) : ∀ e, calls p e = 0
  | .num _ | .name _ | .bool _ | .env _ => rfl
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => by simp only [calls, calls_none h a]
  | .index a b | .binop _ a b | .assign a b | .opAssign _ a b => by
    simp only [calls, calls_none h a, calls_none h b]
  | .ternary a b c | .modular _ a b c => by
    simp only [calls, calls_none h a, calls_none h b, calls_none h c]
  | .call f as | .named f _ as => by simp [calls, h f, callsList_none h as]
  | .tuple as => by simp only [calls, callsList_none h as]
private theorem callsList_none {p : String → Bool} (h : ∀ f, p f = false) : ∀ as, callsList p as = 0
  | [] => rfl
  | a :: as => by simp only [callsList, calls_none h a, callsList_none h as]
end

/-- **No choice of names saves the sum**: at arbitrary contracts, `orderNamed` keeps a sum over all
calls exactly if it counts no name. So the weakest correction of the counted set is the empty set. -/
theorem sum_kept_iff {p : String → Bool} : (∀ funs e out, RawExpr.orderNamed funs e = .ok out →
    calls p out ≤ calls p e) ↔ ∀ f, p f = false := by
  refine ⟨fun keep f => ?_, fun none _ _ _ _ => by simp only [calls_none none, Nat.le_refl]⟩
  refine Bool.eq_false_iff.mpr fun hp => ?_
  obtain ⟨out, run, more⟩ := orderNamed_raises_sum hp
  have := keep _ _ _ run
  omega

/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCodings.passesKeep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms passesKeep
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCodings.prepared_peak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prepared_peak
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCodings.own_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms own_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCodings.codingIn_conditions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms codingIn_conditions
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCodings.codings_conditions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms codings_conditions
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCodings.fnPure_raises_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fnPure_raises_sum
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCodings.orderNamed_raises_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms orderNamed_raises_sum
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCodings.sum_kept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sum_kept_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCodings.codings_loop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms codings_loop_step
end Solidity.ElabKnotLaws.RankClosed.PassCodings
