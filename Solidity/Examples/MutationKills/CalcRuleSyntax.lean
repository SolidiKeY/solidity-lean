import Solidity.Calculus.TermLib
import Solidity.Calculus.SequentNotation
import Solidity.Calculus.Delab

/-!
# Mutation kills: the rule syntax

Each theorem states a property of the reader or the printers of `dl{ … }` and
`tm{ … }` (`Calculus/RuleSyntax/`) that a one-place change of a definition
there breaks.  The docstring names the change.  No rule, proof or example we
rebuilt caught these changes, except that of `shown_all_int`, which a round
trip in `Examples/Tactics/JoinControls.lean` catches too.

Most of these definitions are macros or printers, which the kernel cannot
unfold.  `run%`, `rejects%` and `shown%` run one while this file elaborates and
put its answer in the statement as a literal, so such a theorem fails to check
when the answer changes; it is no proof about other inputs.
-/

namespace Solidity.Examples.MutationKills.CalcRuleSyntax

open Lean (Ident MacroM Syntax TSyntax mkIdent)
open Tms

/-! ## Running the reader and the printers -/

/-- `run% e` is the string the `MacroM` program `e` returns here. -/
local elab "run% " e:term : term => do
  let ty ← Lean.Elab.Term.elabType (← `(Lean.MacroM String))
  let act ← unsafe Lean.Elab.Term.evalTerm (MacroM String) ty e
  return Lean.toExpr (← Lean.Elab.liftMacroM act)

/-- `rejects% t` is `false` where a macro reads the notation `t`, and `true`
where every one refuses it. -/
local elab "rejects% " t:term : term => do
  let refused ← try pure (← Lean.Elab.liftMacroM (Lean.Macro.expandMacro? t)).isNone
    catch _ => pure true
  return Lean.toExpr refused

/-- `shown% t` is the text `t` prints as. -/
local elab "shown% " t:term : term => do
  let e ← Lean.Elab.Term.elabTermAndSynthesize t none
  return Lean.toExpr ((← Lean.Meta.ppExpr e).pretty 1000)

/-! ## Names and scopes -/

/-- A name has a stem, also when it is all digits (kills `stemOf` without its
empty-stem case). -/
theorem stemOf_ne_empty {s : String} (h : s ≠ "") : stemOf s ≠ "" := by
  unfold stemOf
  dsimp only
  split
  · exact h
  · rename_i ht
    intro he
    exact ht (by rw [he]; rfl)

/-- In the scope of `tm{ … }` a name's spelling gives it no kind: `headOf` takes
`gsp` as the Lean variable `gsp` (kills `Scope.isRaw := false`). -/
theorem headOf_rawScope (x : Ident) : headOf rawScope x = .other x := by
  have hraw : Scope.isRaw rawScope = true := by decide
  have hcore : Scope.isCore rawScope = false := by decide
  unfold headOf
  simp only [hraw, hcore, Bool.false_eq_true, ↓reduceIte]
  split <;> simp_all [rawScope, List.lookup] <;> split at * <;> simp_all

/-- Outside a scoped rule, an undeclared `b` or `variant` reads as the fresh
local that an update of that name declares (kills `headOf` reading `variant` as
a fresh `se`). -/
theorem headOf_updFresh {Γ : Scope} (x : Ident) (v p : Lean.Term)
    (hcore : Γ.isCore = false) (hraw : Γ.isRaw = false)
    (hx : Γ.lookup x.getId.toString = none)
    (h : updFresh? x.getId.toString = some (v, p)) : headOf Γ x = .local v := by
  unfold updFresh? at h
  unfold headOf
  simp only [hraw, hcore, hx, Bool.false_eq_true, ↓reduceIte]
  split at h <;> simp_all

/-- The program schema variables are `P`, `Q`, `ω` and `body` (kills
`isProgStem` without `Q`). -/
theorem isProgStem_iff (s : String) :
    isProgStem s = true ↔ stemOf s = "P" ∨ stemOf s = "Q" ∨ stemOf s = "ω" ∨ stemOf s = "body" := by
  simp [isProgStem]

/-- A part of a dotted name keeps the characters of its first occurrence: it
starts after the parts before it and their dots, and is as long as its text
(kills `partIdent` without its `+ 1`). -/
theorem partIdent_span {x : Ident} {l t : Substring} {pos e : String.Pos} {s : String} {i : Nat}
    (hx : x.raw.getHeadInfo = .original l pos t e) (hs : (nameParts x.getId).idxOf? s = some i) :
    let start := pos.byteIdx + (((nameParts x.getId).take i).map (·.utf8ByteSize + 1)).sum
    partIdent x s = ⟨.ident (.original "".toSubstring ⟨start⟩ "".toSubstring
      ⟨start + s.utf8ByteSize⟩) s.toSubstring (.mkSimple s) []⟩ := by
  have hsum : ∀ (ps : List String) (a : Nat),
      ps.foldl (fun n p => n + p.utf8ByteSize + 1) a =
        a + (ps.map (·.utf8ByteSize + 1)).sum := by
    intro ps
    induction ps with
    | nil => simp
    | cons p ps ih => intro a; simp [ih]; omega
  simp only [partIdent, hx, hs, hsum, Nat.zero_add]
  rfl

/-! ## What an error message calls a position -/

/-- Only a memory path is called one (kills `Pos.name` with the two memory
names swapped). -/
theorem Pos_name_memoryPath (p : Pos) : p.name = "a memory path" ↔ p = .mpath := by
  cases p <;> decide

/-- Only a memory location is called one (kills `TPos.name` with `ident` and
`addr` swapped). -/
theorem TPos_name_memoryLocation (p : TPos) : p.name = "a memory location" ↔ p = .addr := by
  cases p <;> decide

/-! ## Reading statements and terms -/

section Read
variable {C : Contract} {k : Nat} {m : Modality} {Γ : Ctx}

open scoped Schema in
/-- Parentheses around the memory local of a member read change nothing (kills `isMem` false on
a parenthesised expression). -/
theorem memory_member_of_paren {s : Name} {p : PrimTy} {v : Idx Γ (.val p)}
    {mv : Idx Γ (.mem (.struct s))} {hmv : (Ty.ref (RefTy.struct s)).mapFree = true} {fld : Name}
    {hfld : C.fieldType s fld = some (.prim p)} :
    (dl{ ⟨[ v = (mv).fld; ]⟩ ⇝ { v := mv.fld } ⟨[ ]⟩ }) =
      dl{ ⟨[ v = mv.fld; ]⟩ ⇝ { v := mv.fld } ⟨[ ]⟩ } := rfl

open scoped Schema in
/-- `/// @custom:key unwind n + 1` unwinds `n + 1` times (kills
`schemaLoopSpec` reading `n + 2`). -/
theorem unwind_succ {Γb : Ctx} {n : Nat} {cond : Val C Γ .bool} {body : Prog C Γ Γb} :
    dl{ ⟨[ /// @custom:key unwind n + 1
        while (cond) body; ]⟩ ⇝ true } =
      Taclet C k m (.loop (.unwind (n + 1)) cond body) (.done true) := rfl

open scoped Schema in
/-- `marr[ie]`, an entry of an array of mappings, is read by position, as every
array's is (kills `indexTyOfStem` without `marr`). -/
theorem mapping_array_entry {A R : RefTy} {ak : ArrTy A (.ref R)} {s : Stmt C Γ Γ}
    {lsv : Idx Γ (.alias R)} {marr : SPath C Γ (.ref A)} {ie : Simple C Γ .uint} :
    dl{ ⟨[ ‹s›; ]⟩ ⇝ { lsv := marr[ie] } ⟨[ ]⟩ } =
      Taclet C k m s (.update (Upd.nil.snoc
        (.local lsv (.path (.app2 (.at (.arr ak)) marr.lower ie.lower))))) := rfl

/-- KeY's `self` is Solidity's `this` (kills `headTerm` without `self`). -/
theorem self_eq_this : (tm{ self } : Tm C Γ (.val .uint)) = tm{ this } := rfl

/-- `int[3]` is an array of `int` (kills `refTyTerm` reading `int` as
`uint`). -/
theorem fixedCopy_int (v : Tm C Γ (.sv (.ref (.fixed (.prim .int) 2)))) :
    (tm{ fixedCopy(int[3], v) } : Tm C Γ (.sv (.ref (.fixed (.prim .int) 3)))) =
      SValT.fixedCopyTo (.fixed (.prim .int) 3) v := rfl

open scoped Schema in
/-- `net(r) + a` credits the ledger (kills `schemaUpdElem` reading the credit
as a debit). -/
theorem net_credit {s : Stmt C Γ Γ} {sadr se : Simple C Γ .uint} :
    dl{ ⟨[ ‹s›; ]⟩ ⇝ { net := store(net, at(sadr), net(sadr) + se) } ⟨[ ]⟩ } =
      Taclet C k m s (.update (Upd.nil.snoc (.net sadr.lower .add se.lower))) := rfl

/-- `∀ int x` in a sequent ranges over `int` (kills `schemaPrim` reading `int`
as `uint`). -/
theorem sequent_all_int {x : Var} {φ : Fml C (.val .int :: Γ)} :
    dl{ ∀ int x ⟹ φ } = Proves C .all Γ (Hyps.nil.all x .int) φ := rfl

end Read

/-- What `mv.length` reads as, in a rule or outside one. -/
def lengthRead (rule : Bool) : MacroM String := do
  let t ← memMember rule .val Syntax.missing (mkIdent `mv) [mkIdent `length]
  return " ".intercalate (((toString (Syntax.prettyPrint t.raw)).split Char.isWhitespace).filter (· ≠ ""))

/-- Only a rule reads `mv.length` through its hypothesis `hlen`, which a term
standing alone does not have (kills `memMember` without its `core` test). -/
theorem memory_length_read :
    (run% lengthRead false) = "Term.mlen MTerm.memory mv" ∧
      (run% lengthRead true) = "Term.mlenH hlen MTerm.memory mv" := ⟨rfl, rfl⟩

/-! ## What the reader refuses -/

open scoped Schema in
/-- An invariant rule assumes the invariant it shows initially (kills
`schemaInvCore` without that comparison). -/
theorem invariant_assumed_is_shown :
    (rejects% dl{ ⟨ /// @custom:key invariant inv
          /// @custom:key decreases dec
          while (cond) body; ⟩ ⇝
        "initial": inv = TRUE ; "step": {anon(body)} (inv = TRUE → { b := cond }
          (b = TRUE ⟹ ⟨[ body ]⟩ (inv = TRUE) ; b = FALSE ⟹ ⟨[ ]⟩)) }) = false ∧
    (rejects% dl{ ⟨ /// @custom:key invariant inv
          /// @custom:key decreases dec
          while (cond) body; ⟩ ⇝
        "initial": inv = TRUE ; "step": {anon(body)} (inv = FALSE → { b := cond }
          (b = TRUE ⟹ ⟨[ body ]⟩ (inv = TRUE) ; b = FALSE ⟹ ⟨[ ]⟩)) }) = true :=
  ⟨rfl, rfl⟩

open scoped Schema in
/-- Capturing the receiver of a `pop` leaves a `pop`, not a `push` (kills
`callReceiverTaclet?` without `pop == pop'`). -/
theorem receiver_capture_keeps_pop :
    (rejects% dl{ ⟨[ fc.pop(); ]⟩ ⇝ ⟨[ aliasType storage sp = fc; sp.pop(); ]⟩ }) = false ∧
    (rejects% dl{ ⟨[ fc.pop(); ]⟩ ⇝ ⟨[ aliasType storage sp = fc; sp.push(); ]⟩ }) = true :=
  ⟨rfl, rfl⟩

/-! ## Side conditions -/

/-- The side conditions `sideConds` gives a `\find`, each as `name : type`. -/
def condsOf (s : MacroM (TSyntax `sol_stmt)) : MacroM String := do
  let cs ← sideConds (← s)
  let text (t : Lean.Term) : String :=
    " ".intercalate (((t.raw.reprint.getD "?").split Char.isWhitespace).filter (· ≠ ""))
  return "; ".intercalate (cs.toList.map fun (h, c) => s!"{h.getId.eraseMacroScopes} : {text c}")

/-- No syntax is both of kind `atom` and the token `‹`: an atom's kind is its
own text.  This is the test by which `findIdents` means to skip the names in
`‹…›`. -/
theorem escape_guard_never_fires (stx : Syntax) :
    (stx.isOfKind `atom && stx.getAtomVal == "‹") = false := by
  cases stx <;> simp [Syntax.isOfKind, Syntax.getKind, Syntax.getAtomVal]
  rintro h rfl
  exact absurd h (by decide)

/-- **The escape guard of `findIdents` does not work**: its docstring has it skip
the names in `‹…›`, but `delete ‹nsp›` still gets the condition of the schema
variable `nsp` (`escape_guard_never_fires`). -/
theorem findIdents_reads_escapes :
    (run% condsOf `(sol_stmt| delete ‹nsp›)) = "hnsp : SPath.isSimple nsp = false" := rfl

/-! ## Printing -/

section Printed
variable {C : Contract} {Γ : Ctx}

/-- `p[i]@S` is parenthesised before a member, or `S` would take the `.f`
(kills `recvTerm` without its parentheses). -/
theorem shown_member_of_checked {st f : Name} {h : C.fieldType st f = some (.prim .uint)}
    (s : Tm C Γ .st) (p : Tm C Γ (.path (.ref (.array (.ref (.struct st))))))
    (i : Tm C Γ (.val .uint)) :
    (shown% (Fml.eq (Tm.app2 .find s (.app1 (.field h) (.app3 (.atIn (.arr .dyn)) s p i))) i)) =
      "dl{ find(s, (‹p›[‹i›]@s).f) = ‹i› }" := rfl

/-- A shift prints in the direction it is written (kills `mkBinTerm` with the
two swapped). -/
theorem shown_shifts (a b : Tm C Γ (.val .uint)) :
    (shown% (tm{ a >> b } : Tm C Γ (.val .uint))) = "tm{ a >> b }" ∧
      (shown% (tm{ a << b } : Tm C Γ (.val .uint))) = "tm{ a << b }" := ⟨rfl, rfl⟩

/-- A wrapping product prints as one (kills `termOpSym?` printing `+%`). -/
theorem shown_mulW (a b : Tm C Γ (.val .uint)) :
    (shown% (tm{ a *% b } : Tm C Γ (.val .uint))) = "tm{ a *% b }" := rfl

/-- A quantifier over `int` prints `int` (kills `primName?` printing
`uint`). -/
theorem shown_all_int (φ : Fml C (.val .int :: Γ)) :
    (shown% (Fml.all (.user "x") .int φ)) = "dl{ ∀ int x; φ }" := rfl

/-- An allocated `int[]` prints its element type (kills `allocTy?` printing
`uint`). -/
theorem shown_alloc_int (m : Tm C Γ .mem) :
    (shown% (ITerm.alloc m (.array (.prim .int)) rfl)) = "tm{ freshId(addM(m, int[])) }" := rfl

end Printed

/-- `f (f f)`, a term of five nodes. -/
def fiveNodes : Lean.Expr := .app (.const `f []) (.app (.const `f []) (.const `f []))

/-- `sizeAtMost n` counts an application as one node (kills the count of two). -/
theorem sizeAtMost_counts :
    (run% pure (toString ((List.range 7).map fun n => sizeAtMost n fiveNodes))) =
      "[false, false, false, false, false, true, true]" := rfl

/-- The size bound up to which terms print as `tm{ … }` is 2000 nodes (kills it
moved by one). -/
theorem tmCutoff_eq : tmCutoff = 2000 := rfl

/-! ## Axioms -/

/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.stemOf_ne_empty' depends on axioms: [propext] -/
#guard_msgs in #print axioms stemOf_ne_empty
/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.headOf_rawScope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms headOf_rawScope
/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.headOf_updFresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms headOf_updFresh
/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.isProgStem_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms isProgStem_iff
/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.partIdent_span' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms partIdent_span
/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.Pos_name_memoryPath' does not depend on any axioms -/
#guard_msgs in #print axioms Pos_name_memoryPath
/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.TPos_name_memoryLocation' does not depend on any axioms -/
#guard_msgs in #print axioms TPos_name_memoryLocation
/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.memory_member_of_paren' depends on axioms: [propext] -/
#guard_msgs in #print axioms memory_member_of_paren
/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.unwind_succ' depends on axioms: [propext] -/
#guard_msgs in #print axioms unwind_succ
/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.mapping_array_entry' depends on axioms: [propext] -/
#guard_msgs in #print axioms mapping_array_entry
/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.self_eq_this' depends on axioms: [propext] -/
#guard_msgs in #print axioms self_eq_this
/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.fixedCopy_int' depends on axioms: [propext] -/
#guard_msgs in #print axioms fixedCopy_int
/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.net_credit' depends on axioms: [propext] -/
#guard_msgs in #print axioms net_credit
/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.sequent_all_int' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms sequent_all_int
/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.memory_length_read' does not depend on any axioms -/
#guard_msgs in #print axioms memory_length_read
/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.invariant_assumed_is_shown' does not depend on any axioms -/
#guard_msgs in #print axioms invariant_assumed_is_shown
/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.receiver_capture_keeps_pop' does not depend on any axioms -/
#guard_msgs in #print axioms receiver_capture_keeps_pop
/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.escape_guard_never_fires' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms escape_guard_never_fires
/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.findIdents_reads_escapes' does not depend on any axioms -/
#guard_msgs in #print axioms findIdents_reads_escapes
/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.shown_member_of_checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms shown_member_of_checked
/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.shown_shifts' depends on axioms: [propext] -/
#guard_msgs in #print axioms shown_shifts
/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.shown_mulW' depends on axioms: [propext] -/
#guard_msgs in #print axioms shown_mulW
/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.shown_all_int' depends on axioms: [propext] -/
#guard_msgs in #print axioms shown_all_int
/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.shown_alloc_int' depends on axioms: [propext] -/
#guard_msgs in #print axioms shown_alloc_int
/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.sizeAtMost_counts' does not depend on any axioms -/
#guard_msgs in #print axioms sizeAtMost_counts
/-- info: 'Solidity.Examples.MutationKills.CalcRuleSyntax.tmCutoff_eq' does not depend on any axioms -/
#guard_msgs in #print axioms tmCutoff_eq

end Solidity.Examples.MutationKills.CalcRuleSyntax
