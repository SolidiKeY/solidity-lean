import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.Arithmetic

/-! A capture obstruction for the requested production binding. The production
name policy recognizes a caller's `se0` as a capture even when source syntax
writes it. No simulation export is asserted for this input. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerEffectRing

open Solidity.Goals.Shrink.Lowering

local instance : FreshNames := productionNames

def contract : Contract := { vars := [] }
def locals : ECtx :=
  [("z", .val .uint), ("se0", .val .uint), ("a", .val .uint)]
def scope : ElabScope := { funs := [] }

/-- The actual capture routine omits the snapshot at every counter. -/
theorem skipped_read (next : Nat) (memo : CallMemo) :
    captureExpr contract (.name "se0") scope (locals, next) memo =
      .ok ((([], .name "se0"), (locals, next)), memo) := rfl

/-- An explicit unchecked block keeps the original source spelling. -/
def raw (i : String) (alias : Bool := false) : List RawStmt :=
  [.unchecked [.assign (.name (if alias then i else "z"))
    (.binop .sub (.assign (.name i) (.name "a")) (.name i))]]

/-- Run actual lowering, elaboration and placement, retaining all phase states
and the placed context. Counter ten avoids collisions with incoming names. -/
def produce (i : String) (alias : Bool := false) :
    Except String (Blk contract [.val .uint, .val .uint, .val .uint] ×
      ((ECtx × Nat) × CallMemo) × ((ECtx × Nat) × CallMemo)) := do
  let ec : ECtx := [("z", .val .uint), (i, .val .uint), ("a", .val .uint)]
  let ((lowered, st), memo) ← lowerLoops none (raw i alias) scope (ec, 10) {}
  let ((parts, after), memo') ← elabStmtsP contract lowered scope st memo
  let block ← SProg.chain ec.toNCtx.names ec.toNCtx.ctx parts
  pure (block, (st, memo), (after, memo'))

/-- Candidate for a test block closing the placed producer output. The controls
compare its printed form; neither that check nor this definition proves a receipt. -/
def candidate : Prog contract [.val .uint, .val .uint, .val .uint]
    [.val .uint, .val .uint, .val .uint] :=
  .cons (.block
    (.cons (.declLocal .uint (.fresh "se" 10)
      (some (.simple (.local (.there (.there .here))))))
    (.cons (.assignLocal (.there (.there .here)) (.simple (.local .here)))
    (.cons (.assignLocal (.there .here)
      (.binop .subW rfl rfl (.simple (.local .here))
        (.simple (.local (.there (.there .here)))))) .nil)))) .nil

/-- Acceptance does not enforce the missing mutable-name invariant. -/
theorem candidate_accepted : Backend.AbiWorld.PublicCompilerTotal.ProgOk [] candidate := by
  exact .cons (.block (.cons (.declSome _ _ (.local _))
    (.cons (.assignLocal _ (.local _))
      (.cons (.assignLocal _ (.binop _ _ _ (.local _)
        (.local _))) .nil)))) .nil

def sourceContext : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
def sourceLocals : List (String × Source.STy) :=
  [("z", .int .u256), ("se0", .int .u256), ("a", .int .u256)]
def sourceItems : Source.Syn (.list (.item .body)) :=
  .cons (.uncheckedItem (.block (.cons (.stmtItem (.simpleStmt
    (.exprStmt (.assign .assign (.ident "z") (.addSub .sub
      (.assign .assign (.ident "se0") (.ident "a")) (.ident "se0")))))) .nil))) .nil

/-- All names, including se0, are accepted by the actual Source typing rules. -/
def typed : Source.ItemsD sourceContext sourceLocals sourceItems sourceLocals := by
  have a : Source.Typed (sourceContext.at sourceLocals) (.ident "a") (.int .u256) :=
    .loc (i := 2) rfl rfl
  have i : Source.Typed (sourceContext.at sourceLocals) (.ident "se0") (.int .u256) :=
    .loc (i := 1) rfl rfl
  have write : Source.Typed (sourceContext.at sourceLocals)
      (.assign .assign (.ident "se0") (.ident "a")) (.int .u256) :=
    .assign (.loc (i := 1) rfl rfl) a rfl rfl
  exact .unchecked (.stmt (.expr (.assign (.loc (i := 0) rfl rfl)
    (.arith rfl write i rfl rfl rfl) rfl rfl) rfl) .nil) .nil

theorem resolved_eq : Source.RStmt.block typed.toR =
    convertedEffectArithmeticBlock .u256 .sub .here (.there .here)
      (.there (.there .here)) (.inl rfl) := rfl

/-- H8250 review candidate: at this entry, the incoming context consists of
caller locals, not captures introduced by this elaboration. Keep the existing
scope guards and register every incoming spelling before generating captures.
This does not change the legacy entry or authorize adoption by its consumers. -/
def scopeV2 (ec : ECtx) (sc : ElabScope) : ElabScope :=
  { sc with mutableFreshNames := ec.map Prod.fst ++ sc.mutableFreshNames }

/-- The versioned entry cannot mistake an incoming caller local for an
immutable capture merely because its spelling parses as a fresh name. -/
theorem scopeV2_contains (ec : ECtx) (sc : ElabScope) (x : String)
    (h : x ∈ ec.map Prod.fst) : (scopeV2 ec sc).mutableFreshNames.contains x = true := by
  apply List.contains_iff_mem.mpr
  exact List.mem_append_left _ h

/-- Unadopted versioned producer for precisely the assignment/read ring family.
All actual callbacks and both phase states are retained. The input counter and
memo are caller supplied; this definition asserts no freshness or simulation
premise. Source locals are distinguished from captures at the entry boundary.
The rejection controls show that distinct raw-name aliases still prevent
adoption; this prototype is not a general repair or simulation export. -/
def produceV2 (C : Contract) (ec : ECtx) (sc : ElabScope)
    (op : Solidity.Lowering.G16.Arithmetic.RingOp) (dest i a : String)
    (next : Nat) (memo : CallMemo) :
    Except String (Blk C ec.toNCtx.ctx ×
      ((ECtx × Nat) × CallMemo) × ((ECtx × Nat) × CallMemo)) := do
  let sc := scopeV2 ec sc
  let op := match op with | .add => BinOp.add | .sub => .sub | .mul => .mul
  let input := [.unchecked [.assign (.name dest)
    (.binop op (.assign (.name i) (.name a)) (.name i))]]
  let ((lowered, st), memo) ← lowerLoops none input sc (ec, next) memo
  let ((parts, after), memo') ← elabStmtsP C lowered sc st memo
  let block ← SProg.chain ec.toNCtx.names ec.toNCtx.ctx parts
  pure (block, (st, memo), (after, memo'))

end Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerEffectRing
