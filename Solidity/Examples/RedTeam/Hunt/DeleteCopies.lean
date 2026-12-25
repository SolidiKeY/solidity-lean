import Solidity.Examples.RedTeam.Source.Run
import Solidity.Frontend.Static.WellFormedCheck
import Solidity.Lowering.P9.InferenceCuts
import Solidity.Syntax.Splice

/-!
# Hunt: delete, copies and aliasing

solc is the pinned 0.8.38 (`1835d247`), legacy and via-IR, optimizer off and on, its code run on
`@ethereumjs/evm` (Cancun).  A number in a `require` below is the one all four builds return.

## Finding: a memory struct that holds a mapping is "copied" to storage (`MappingCopy`)

**Claim.** The Source elaborator accepts a program only with solc's meaning, or refuses it.

**Culprit.** `Solidity/Source/Infer.lean:252`: an assignment is checked for mappings
(`assignRefused`) on its implicit-conversion branch only; the branch of `STy.copiesTo`, and its rule
`Typed.assignCopy` (`Solidity/Source/ExpressionTyping.lean:727`), have no such premise.  Nor does
`StmtD.declVar` (`Solidity/Source/Typing.lean:126`) refuse `M memory k;`.  `Env.structFields` has no
memory fields for such a struct, so its memory object has none and the copy writes nothing.

**Outside source.** solc refuses the declaration (TypeError 4061): "Type struct T.M memory is only
valid in storage because it contains a (nested) mapping."

**Witness.** For `s.n = 4; M memory k; s = k; return s.n;`: `well_formed` and `accepted` (the unit
passes both checks), `body_eq` (the body the elaborator returns) and `copy_writes_nothing` (it
returns `4`, although `k` was never written).  With a mapping one struct deeper the copy is partial:
it resets `s.z` and keeps `s.i.n` (the last two `#guard`s of the section, whole transactions from
the text).  No valid Solidity program is affected, and no theorem is refuted.

**Suggested fix.** Require in `Typed.assignCopy` what `Typed.assign` requires (`assignRefused`), and
refuse a memory declaration whose type holds a mapping.

## The eight attacks

`Typed` runs `sol[D]{ … }` from the fresh storage: `struct_with_mapping` (1), `array_regrown` (2),
`one_element` (3), `memory_alias` (4), `shorter_longer` (5), `onto_itself` (6), `dangling` (7),
`shared_structs` (8); the `#guard_msgs` are refusals that solc makes too.  `SourceRuns` runs programs
of the same eight kinds as text through the Source semantics, which has no `push` or `pop`.  These
are checks of the programs written here, not laws.

**Limit, already recorded.** `push(v)` over a slot written through a dangling pointer lays `v` on a
fresh slot, and solc copies over the old one (`docs/feature-work/roadmap-decisions-impact.md`, 2.11;
`arrayPush` in `docs/feature-work/roadmap-g03-ledger.md`): `push_value_fresh`.  The empty `push()` is
`Solidity/Examples/Tactics/StorageDangling.lean`.

**Refused.** A copy whose source lies inside its target needs a recursive struct
(`root = root.kids[0]`, which solc copies in place, member by member).  `contract!{ … }` refuses the
struct, and Source refuses `new N[](k)`, the way to fill `kids` without `push`.
-/

namespace Solidity.HuntDeleteCopies

namespace MappingCopy

open Solidity.Source Solidity.Source.Examples Solidity.Source.SemanticsExamples
open Solidity.Lowering.P9 Solidity.Examples.RedTeam.Source

def simple (e : Syn .simple) : Syn (.item .body) := .stmtItem (.simpleStmt e)
def assign (l r : Syn .expr) : Syn (.item .body) := simple (.exprStmt (.assign .assign l r))
def structM : Syn .typeName := .userType ⟨"M", []⟩

/-- `function f() public returns (uint) { s.n = 4; M memory k; s = k; return s.n; }` -/
def function : Syn (.part false) :=
  .function (.ident "f") .nil (some .pub) none .nil false none
    (.cons (.param u256 none none) .nil)
    (.some (.block (.cons (assign (.member (.ident "s") "n") (.lit (.num (.dec 4 0 0))))
      (.cons (simple (.declVar (.varDecl structM (some .memory) "k") .none))
      (.cons (assign (.ident "s") (.ident "k"))
      (.cons (.stmtItem (.returnStmt (.some (.member (.ident "s") "n")))) .nil))))))

/-- `contract T { struct M { uint n; mapping(uint => uint) m; } M s; … }` -/
def unit : Syn .unit := .unit (.cons (.contract false "T" .none .nil
  (.cons (.struct "M" (.structMember u256 "n") (.cons (.structMember
    (.mapping (.elem (.int false 256 (by decide)) (by decide)) none u256 none) "m") .nil))
  (.cons (.stateVar structM none none none false "s" .none) (.cons function .nil)))) .nil)

def res : Resolution := resolveUnit { pipeline := .viaIR } unit
def decl : Decl := ⟨.function, "f", some "T", false, function⟩
def frame : Frame := (decl.frame? res.env).get (by rfl)
def inferred := (ItemsD.infer (frame.ctx res.env decl.scope) frame.locals frame.body).get (by rfl)
def body : RBody res.env := RBody.ofDerivation frame inferred.2 []

theorem frame_eq : decl.frame? res.env = some frame := rfl
theorem inferred_eq :
    ItemsD.infer (frame.ctx res.env decl.scope) frame.locals frame.body = some inferred := rfl
theorem invs_eq : decl.modInvs.invList = [] := by
  rw [show decl.modInvs = .nil from rfl, Syn.invList]

theorem body_some : (elabBody res.env decl).isSome = true :=
  InferenceCuts.body_some res.env decl frame frame_eq (by rw [inferred_eq]; rfl) invs_eq

/-- Actual: the elaborator accepts the unit.  Expected: a refusal, as solc's. -/
theorem accepted : (elaborate res).isSome = true := by
  have hb : (elabBaseArgs res.env "T").isSome = true := InferenceCuts.base_some res.env "T"
    (by rw [show res.env.inheritOf "T" = .nil from rfl, Syn.inheritList]) rfl
  have h : elaborates res.env = true := by
    change (((elabBody res.env decl).isSome && true) && true &&
      ((elabBaseArgs res.env "T").isSome && true)) = true
    rw [body_some, hb]
    rfl
  simp only [elaborate, h, ↓reduceIte, Option.isSome_some]

/-- The body the elaborator returns for `f`. -/
theorem body_eq : (progOf res.env).body decl = some body := by
  have hm : (elabMods res.env decl frame decl.modInvs.invList).map Subtype.val = some [] := by
    rw [invs_eq, elabMods]
    rfl
  simp only [progOf, elabBody, frame_eq, inferred_eq]
  cases he : elabMods res.env decl frame decl.modInvs.invList with
  | none => rw [he] at hm; cases hm
  | some v =>
    obtain ⟨ms, hms⟩ := v
    simp only [he, Option.map_some, Option.some.injEq] at hm
    subst ms
    rfl

def glob : Glob res.env := ⟨progOf res.env, .viaIR, toyFixed, fun _ => w 0, fun _ _ => false,
  fun _ => .answer (.success []), w 0⟩
def fr : Fr := { this := addr 1, sender := addr 7, value := w 0, static := false, contract := "T" }

/-- `f` from the initial state: the value it returns, then what `s.n` holds. -/
def returned : Except Halt (Int × Nat) :=
  (runAt (fun n => do
    match ← runMods glob fr n body [] (.cons (intWrap IntTy.u256 0) .nil) with
    | .cons (.int x _) .nil => pure (x, ← readLen fr ⟨⟨some "T", "s"⟩, [.field 0]⟩)
    | _ => EM.halt (.stuck "result")) (s0 : St res.env) 40).1

/-- Actual: after `s = k` the member `n` is still `4`.  `k` was never written, so a copy of a
default `M` would leave `0`. -/
theorem copy_writes_nothing : returned = .ok (4, 4) := by rfl

end MappingCopy

end Solidity.HuntDeleteCopies
