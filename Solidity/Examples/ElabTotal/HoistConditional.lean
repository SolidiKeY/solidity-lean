import Solidity.Correctness.Elab.KnotStable.HoistArgumentTrace
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings
import Solidity.Correctness.Elab.KnotStable.StmtTraceExistence.Hoist

/-! Hoist cut controls retain complete stores and distinguish reached callbacks
from refusals. These check elaboration, not execution of emitted EVM code. -/
namespace Solidity.Examples.ElabTotal.HoistConditional
open Semantics ElabAgree ElabAgree.HoistConditional

private def C : Contract := { vars := [] }
private def sc : ElabScope := { funs := [], unchecked := true }
private def st : ECtx × Nat := ([], 7)
private def memo : CallMemo := { starts := [("seed", 3)] }
private def rank (_ : ElabV2.Call) (_ : ElabScope) : Nat := 0
private abbrev cut (k : DecodeKnot C) := ElabV2.cut rank 1 k
private abbrev run (k : DecodeKnot C) (e : RawExpr) := knotF C k (.hoist e) sc st memo
variable (k : DecodeKnot C)

/-- Fractional constant refusal precedes every callback, even a zero cut. -/
example : run (ElabV2.cut rank 0 k) (.binop .div (.num 1) (.num 2)) =
    run k (.binop .div (.num 1) (.num 2)) := by
  exact foldError_cut_run rank 0 k _ sc st memo "a non-integral rational constant" rfl

/-- Folding changes the constructor from addition to a literal before Hoist. -/
example : run (ElabV2.cut rank 0 k) (.binop .add (.num 2) (.num 3)) =
    run k (.binop .add (.num 2) (.num 3)) := by
  exact leaf_cut_run rank 0 k _ (.num 5) sc st memo rfl trivial

/-- Tuple refusal also reaches no callback. -/
example : run (ElabV2.cut rank 0 k) (.tuple [.num 1]) = run k (.tuple [.num 1]) := by
  exact leaf_cut_run rank 0 k _ (.tuple [.num 1]) sc st memo rfl trivial

/-- The selected builtin keccak arity refusal survives the outer dispatcher. -/
example : run (ElabV2.cut rank 0 k) (.call "keccak256" []) =
    run k (.call "keccak256" []) := by
  exact keccakBadArity_entry_cut_run rank 0 k [] sc st memo rfl (by decide)

/-- Ecrecover has a different arity guard from the three unary hashes. -/
example : run (ElabV2.cut rank 0 k) (.call "ecrecover" [.num 1]) =
    run k (.call "ecrecover" [.num 1]) := by
  exact hashBadArity_entry_cut_run rank 0 k .ecrecover [.num 1] sc st memo rfl (by decide)

/-- All three transformed ecrecover callback categories fit a strict cut. -/
example : run (cut k) (.call "ecrecover" [.num 1, .num 2, .num 3, .num 4]) =
    run k (.call "ecrecover" [.num 1, .num 2, .num 3, .num 4]) := by
  apply ecrecover_entry_cut_run rank 1 k sc st memo _ _ _ _ rfl
  all_goals intros; exact Nat.zero_lt_succ 0

/-- Public decoding forwards the actual generated internal call. -/
example : run (cut k) (.call "abi.decode" [.name "payload", .name "uint"]) =
    run k (.call "abi.decode" [.name "payload", .name "uint"]) := by
  apply publicDecode_entry_cut_run rank 1 k _ _ sc st memo rfl
  intro _
  exact Nat.zero_lt_succ 0

/-- A malformed internal decoder bypasses all callbacks at a zero cut. -/
example : run (ElabV2.cut rank 0 k) (.call abiDecodeName []) =
    run k (.call abiDecodeName []) := by
  apply decodeBadArity_entry_cut_run rank 0 k _ [] sc st memo (Or.inr rfl) rfl
  all_goals intros; simp

/-- Complete internal decoding retains its actual state-dependent trace. -/
example : run (cut k) (.call abiDecodeName [.name "payload", .name "uint", .num 0, .num 1]) =
    run k (.call abiDecodeName [.name "payload", .name "uint", .num 0, .num 1]) := by
  apply decode_entry_cut_run rank 1 k _ _ sc st memo (Or.inr rfl) rfl
  intros
  exact Nat.zero_lt_succ 0

/-- An assignment contains a live ordinary-call child, not merely a leaf. -/
example : run (cut k) (.assign (.name "x") (.call "f" [])) =
    run k (.assign (.name "x") (.call "f" [])) := by
  apply structural_entry_cut_run rank 1 k _ sc st memo
  · intros; simp
  · intros; exact Nat.zero_lt_succ 0

/-- Byte allocation compares the generated declaration at its fresh counter. -/
example : (callBodyRec C (cut k)).abiMemBytes (.num 9) sc st memo =
    (callBodyRec C k).abiMemBytes (.num 9) sc st memo := by
  apply abiMemBytes_cut_run rank 1 k (.num 9) sc st memo
  intros
  exact Nat.zero_lt_succ 0

private def hook : DecodeKnot C := fun i => match i with
  | .stmt (.declMemory (.named "bytes") "mv7" (some (.num 9))) => do
    unless (← get).2 == 8 && (← getThe CallMemo).starts == [("seed", 3)] do
      throw "wrong reached store"
    modify fun (Γ, n) => (("mv7", .mem (.array (.prim .uint))) :: Γ, n + 4)
    modifyThe CallMemo fun m => { m with starts := ("allocated", 8) :: m.starts }
    pure []
  | _ => throw "unexpected callback"

-- A successful declaration returns its changed context, counter and memo.
#guard match (callBodyRec C (cut hook)).abiMemBytes (.num 9) sc st memo with
  | .ok ((([], "mv7"), (Γ, 12)), m) =>
    Γ == [("mv7", .mem (.array (.prim .uint)))] && m.starts == [("allocated", 8), ("seed", 3)]
  | _ => false
-- The same actual declaration cannot be skipped by a nondecreasing cut.
#guard match (callBodyRec C (ElabV2.cut rank 0 hook)).abiMemBytes (.num 9) sc st memo with
  | .error "" => true
  | _ => false

-- A named memory bytes value needs no callback, even at a zero cut.
#guard match (callBodyRec C (ElabV2.cut rank 0 hook)).abiMemBytes (.name "saved")
    sc ([("saved", .mem (.array (.prim .uint)))], 7) memo with
  | .ok ((([], "saved"), (Γ, 7)), m) =>
    Γ == [("saved", .mem (.array (.prim .uint)))] && m.starts == [("seed", 3)]
  | _ => false
-- A user declaration shadows the builtin: this is the ordinary return refusal.
#guard match knotF C hook (.hoist (.call "keccak256" []))
    { sc with funs := [("keccak256", { params := [], body := [] })] } st memo with
  | .error "keccak256 returns no value" => true
  | _ => false

/-- The successful literal ERC-7201 route needs no callback, even at zero cut. -/
example : run (ElabV2.cut rank 0 k) (.call "erc7201" [.call "#bytes" [.num 97]]) =
    run k (.call "erc7201" [.call "#bytes" [.num 97]]) := by
  exact erc7201Literal_entry_cut_run rank 0 k _ [97] sc st memo rfl rfl

/-- The selected constant measure decreases for every reached encoder statement. -/
private theorem packed_below_one {β : Type} (p : Packed.Plan C β)
    (scope : ElabScope) (store : ECtx × Nat) (cache : CallMemo) :
    Packed.Below rank 1 k p scope store cache := by
  induction p generalizing store cache with
  | pure _ => trivial
  | effect x next ih => intro a st' m' _; exact ih a st' m'
  | stmt s next ih => exact ⟨Nat.zero_lt_succ 0, fun a st' m' _ => ih a st' m'⟩

/-- All three outer routes compose argument and encoder decreases, for arbitrary
inputs and callback behavior, retaining the nonempty initial memo. -/
example (f : String) (args : List RawExpr)
    (route : f = "abi.encodePacked" ∨ f = "string.concat" ∨ f = "bytes.concat") :
    run (cut k) (.call f args) = run k (.call f args) := by
  apply packed_entry_reached_cut_run rank 1 k f args sc st memo route rfl
  · intros; exact Nat.zero_lt_succ 0
  · intros; exact packed_below_one k _ _ _ _

-- Fixed-byte marks are stripped before traversal; literal payloads are restored
-- at their original positions rather than using their zero placeholders.
#guard (encodeInputs [.call (abiBytesMark 2) [.num 7], .bytesLit [65]]).map RawExpr.toStr ==
    ([.num 7, .bytesLit [65]] : List RawExpr).map RawExpr.toStr
example : encodeRestored [.num 7, .bytesLit [65]] [.num 8, .num 0] =
    [.num 8, .bytesLit [65]] := by rfl

/-- A callback marker makes reached generated statements observable. -/
private def packedHook : DecodeKnot C := fun i => match i with
  | .stmt _ => do
    modify fun (Γ, n) => (Γ, n + 7)
    modifyThe CallMemo fun m => { m with starts := ("packed", 1) :: m.starts }
    pure []
  | _ => throw "unexpected recursive entry"

private def packedObservation (level : Nat) (f : String) (args : List RawExpr) : Bool :=
  match run (ElabV2.cut rank level packedHook) (.call f args) with
  | .ok ((_, (_, n)), m) => n > 7 && m.starts.length > 1 && m.starts.contains ("seed", 3)
  | _ => false

-- These run the outer dispatcher, not only the encoding helper.
#guard packedObservation 1 "abi.encodePacked" [.num 7, .bytesLit [65]]
#guard packedObservation 1 "string.concat" [.bytesLit [65, 0]]
#guard packedObservation 1 "bytes.concat" [.bytesLit [65]]
#guard !packedObservation 0 "abi.encodePacked" [.num 7, .bytesLit [65]]
-- Wrong string kinds refuse before an encoder callback, even with a zero cut.
#guard match run (ElabV2.cut rank 0 packedHook) (.call "string.concat" [.num 7]) with
  | .error "string.concat takes `string`s" => true
  | _ => false

/-- Constant-zero sites strictly decrease below one along every successful
statement prefix, regardless of the callback's complete returned store. -/
private theorem dispatch_statements_one (ss : List RawStmt) (scope : ElabScope)
    (store : ECtx × Nat) (cache : CallMemo) :
    CallDispatchConditional.StatementsDecrease C rank 1 k scope ss store cache := by
  induction ss generalizing store cache with
  | nil => trivial
  | cons s ss ih => exact ⟨Nat.zero_lt_succ 0, fun P st' m' _ => ih st' m'⟩

private theorem dispatch_memory_one (h : RawExpr) (ty : String) (args : List RawExpr)
    (scope : ElabScope) (store : ECtx × Nat) (cache : CallMemo) :
    CallDispatchConditional.MemoryDecrease C rank 1 k scope h ty args store cache := by
  intro d st1 m1 _
  exact ⟨dispatch_statements_one k _ _ _ _, fun P st2 m2 _ => dispatch_statements_one k _ _ _ _⟩

/-- The actual call-value arm, including storage-push and memory returns,
composes strict decreases without any callback-agreement hypothesis. -/
example (args : List RawExpr) :
    run k (.call callValueName args) = run (cut k) (.call callValueName args) := by
  apply functionValue_entry_cut_run rank 1 k sc st memo args
    (HoistFunctionValue.Entry.callValue C sc args rfl (Bool.and_false _))
  · intros; exact Nat.zero_lt_succ 0
  · intros; exact Nat.zero_lt_succ 0
  · intros; exact Nat.zero_lt_succ 0
  · intros; exact dispatch_memory_one k _ _ _ _ _ _
  · intros; exact Nat.zero_lt_succ 0

/-- A named local function value uses its reached memory or scalar route.
The entry/type premises preserve production selection and all refusals. -/
example (f ty : String) (args : List RawExpr) (store : ECtx × Nat)
    (entry : HoistFunctionValue.Entry C sc f args)
    (other : (f == callValueName) = false) (typed : fnTyOf? C store.1 f = some ty) :
    knotF C k (.hoist (.call f args)) sc store memo =
      knotF C (cut k) (.hoist (.call f args)) sc store memo := by
  apply namedFunctionValue_entry_cut_run rank 1 k sc store memo f args ty entry other rfl typed
  · intros; exact dispatch_memory_one k _ _ _ _ _ _
  · intros; exact Nat.zero_lt_succ 0

/-- Nonliteral ERC-7201 forwards the exact synthesized masking expression;
its reached structural requests suffice for complete outer-entry agreement. -/
example : run (cut k) (.call "erc7201" [.name "namespace"]) =
    run k (.call "erc7201" [.name "namespace"]) := by
  apply erc7201_entry_cut_run rank 1 k _ sc st memo rfl
  intros; exact Nat.zero_lt_succ 0

/-- ERC-7201 arity refusal reaches no callback, even at a zero cut. -/
example : run (ElabV2.cut rank 0 k) (.call "erc7201" []) = run k (.call "erc7201" []) := by
  apply erc7201_entry_cut_run rank 0 k [] sc st memo rfl
  intro a h; cases h

/-- Plain ABI encoding composes argument traversal with all reached standard
statement categories, including nested and dynamic routes selected by the input. -/
example (args : List RawExpr) : run (cut k) (.call "abi.encode" args) =
    run k (.call "abi.encode" args) := by
  apply standardEncode_entry_cut_run rank 1 k args sc st memo rfl
  · intros; exact Nat.zero_lt_succ 0
  · intro marks s m hm P args' s' m' ha site statement scope store cache reached
    exact Nat.zero_lt_succ 0

#guard packedObservation 1 "abi.encode" [.num 7, .bytesLit [65]]
#guard !packedObservation 0 "abi.encode" [.num 7, .bytesLit [65]]

/-- All selector routes instantiate reached decreases at arbitrary callback
outputs, rather than assuming successful argument or encoder evaluation. -/
example (f : String) (args : List RawExpr)
    (route : f = "abi.encodeWithSelector" ∨ f = "abi.encodeWithSignature" ∨ f = "abi.encodeCall") :
    run (cut k) (.call f args) = run k (.call f args) := by
  apply selector_entry_cut_run rank 1 k f args sc st memo route rfl
  · intros; exact Nat.zero_lt_succ 0
  · intro P sel rest marks s m returned site statement scope store cache reached
    exact Nat.zero_lt_succ 0

#guard packedObservation 1 "abi.encodeWithSelector" [.num 305419896, .num 7]
#guard packedObservation 1 "abi.encodeWithSignature" [.bytesLit [102, 40, 41], .num 7]
#guard !packedObservation 0 "abi.encodeWithSelector" [.num 305419896, .num 7]

-- Invalid selector arity refuses before traversing a receiver or any arguments.
#guard match run (ElabV2.cut rank 0 packedHook) (.call "abi.encodeWithSelector" []) with
  | .error "abi.encodeWithSelector: its selector or signature first" => true
  | _ => false

/-- The non-pure encodeCall receiver requests a recursive hoist before capture;
its returned counter and memo must be retained by preparation. -/
private def receiverHook : DecodeKnot C := fun i => match i with
  | .hoist _ => do
    modify fun (Γ, n) => (Γ, n + 11)
    modifyThe CallMemo fun m => { m with starts := ("receiver", 1) :: m.starts }
    pure ([], .num 42)
  | _ => throw "unexpected receiver entry"

private def receiverObservation (level : Nat) : Bool :=
  match selectorReceiver (ElabV2.cut rank level receiverHook) "abi.encodeCall"
      [.field (.call "probe" []) "f", .tuple []] sc st memo with
  | .ok ((_, (_, n)), m) => n == 18 && m.starts == [("receiver", 1), ("seed", 3)]
  | _ => false

#guard receiverObservation 1
#guard !receiverObservation 0
-- Pure receivers and non-encodeCall routes do not execute that prefix.
example : selectorReceiver (ElabV2.cut rank 0 receiverHook) "abi.encodeCall"
    [.field (.name "this") "f", .tuple []] sc st memo = .ok (([], st), memo) := rfl
example : selectorReceiver (ElabV2.cut rank 0 receiverHook) "abi.encodeWithSelector"
    [.field (.call "probe" []) "f", .tuple []] sc st memo = .ok (([], st), memo) := rfl

private def selectorContract : Contract :=
  { vars := [], funs := [("f", { params := [], body := [] })] }
private def selectorHook : DecodeKnot selectorContract := fun i => match i with
  | .stmt _ => do
    modifyThe CallMemo fun m => { m with starts := ("selector-body", 1) :: m.starts }
    pure []
  | _ => throw "unexpected selector request"

-- A real external-member selection reaches encoding through the outer dispatcher.
#guard match knotF selectorContract selectorHook
    (.hoist (.call "abi.encodeCall" [.field (.name "this") "f", .tuple []])) sc st memo with
  | .ok ((_, _), m) => m.starts.contains ("selector-body", 1) && m.starts.contains ("seed", 3)
  | _ => false

/-- The selected ordinary-call arm needs no equality premise for reference-aware
argument preparation or its result continuation, even with arbitrary callback outputs. -/
example (f : String) (args : List RawExpr) (scope : ElabScope) (store : ECtx × Nat)
    (entry : HoistFunctionValue.Entry C scope f args)
    (ordinary : (f == callValueName) = false)
    (untyped : scope.funs.all (·.1 != f) = true → fnTyOf? C store.1 f = none) :
    knotF C k (.hoist (.call f args)) scope store memo =
      knotF C (cut k) (.hoist (.call f args)) scope store memo := by
  apply declared_entry_cut_run rank 1 k f args scope store memo entry ordinary untyped
  intros; exact Nat.zero_lt_succ 0

private def workScope : ElabScope := { sc with funs := [
  ("work", {
    params := [("x", .prim .uint)]
    rets := [("r", .prim .uint)]
    widths := [("r", 16)]
    body := [] })] }

/-- The actual argument callback changes the counter used by the later result
allocation. The result hook rejects a stale fresh name or unprepared argument. -/
private def workHook : DecodeKnot C := fun i => match i with
  | .hoist (.call "probe" []) => do
    modify fun (Γ, n) => (Γ, n + 11)
    modifyThe CallMemo fun m => { m with starts := ("argument", 1) :: m.starts }
    pure ([], .num 4)
  | .callRet "work" [.num 4] (some (x, .uint)) 16 false false true false => do
    unless x == .fresh "se" 18 do throw "stale result name"
    modify fun (Γ, n) => (Γ, n + 3)
    modifyThe CallMemo fun m => { m with starts := ("result", 1) :: m.starts }
    pure ([], none, [])
  | _ => throw "unexpected ordinary callback"

private def workObservation (level : Nat) : Bool :=
  match knotF C (ElabV2.cut rank level workHook)
    (.hoist (.call "work" [.call "probe" []])) workScope st memo with
  | .ok (((_, .name x), (Γ, n)), m) =>
    x == "se18" && n == 22 && Γ.map (·.1) == ["se18"] &&
      m.starts == [("result", 1), ("argument", 1), ("seed", 3)]
  | _ => false
#guard workObservation 1
#guard !workObservation 0

private def failedArgument : DecodeKnot C := fun i => match i with
  | .hoist (.call "probe" []) => throw "argument refused"
  | _ => throw "unreached suffix invoked"

-- Argument failure precedes both declared-call result handling and lookup refusal.
#guard match knotF C failedArgument (.hoist (.call "work" [.call "probe" []])) workScope st memo with
  | .error "argument refused" => true
  | _ => false
#guard match run failedArgument (.call "missing" [.call "probe" []]) with
  | .error "argument refused" => true
  | _ => false
#guard match run (ElabV2.cut rank 0 failedArgument) (.call "missing" []) with
  | .error "missing is not a function declared before this one" => true
  | _ => false

/-- The selected dispatch route can be discharged without assumptions about
unselected routes, for arbitrary argument results, stores and callback behavior. -/
private theorem dispatch_below_one (f : String) (args : List RawExpr)
    (scope : ElabScope) (store : ECtx × Nat) (cache : CallMemo) :
    DispatchBelow rank 1 k f args scope store cache := by
  unfold DispatchBelow
  split
  · constructor
    · intros; exact Nat.zero_lt_succ 0
    · intros; exact Nat.zero_lt_succ 0
    · intros; exact Nat.zero_lt_succ 0
    · intros; exact dispatch_memory_one k _ _ _ _ _ _
    · intros; exact Nat.zero_lt_succ 0
  · split
    · split
      · constructor
        · intros; exact dispatch_memory_one k _ _ _ _ _ _
        · intros; exact Nat.zero_lt_succ 0
      · intros; exact Nat.zero_lt_succ 0
    · intros; exact Nat.zero_lt_succ 0

/-- One theorem now selects indirect, named-value and declared-function calls
while retaining the complete original scope and both state layers. -/
example (f : String) (args : List RawExpr) (scope : ElabScope) (store : ECtx × Nat)
    (entry : HoistFunctionValue.Entry C scope f args) :
    knotF C k (.hoist (.call f args)) scope store memo =
      knotF C (cut k) (.hoist (.call f args)) scope store memo :=
  dispatch_entry_cut_run rank 1 k f args scope store memo entry
    (dispatch_below_one k f args scope store memo)

/-- A rejected named-function type has no callback obligation at a zero cut,
and does not acquire obligations from the ordinary or indirect routes. -/
example (f ty : String) (args : List RawExpr) (scope : ElabScope) (store : ECtx × Nat)
    (entry : HoistFunctionValue.Entry C scope f args)
    (ordinary : (f == callValueName) = false)
    (undeclared : scope.funs.all (·.1 != f) = true)
    (typed : fnTyOf? C store.1 f = some ty) (unparsed : fnParts? ty = none) :
    knotF C k (.hoist (.call f args)) scope store memo =
      knotF C (ElabV2.cut rank 0 k) (.hoist (.call f args)) scope store memo := by
  apply dispatch_entry_cut_run rank 0 k f args scope store memo entry
  simp only [DispatchBelow, ordinary, Bool.false_eq_true, if_false, undeclared, if_true, typed]
  constructor
  · intro ps r ext parts _; rw [unparsed] at parts; cases parts
  · intro ps r ext p n parts _ _; rw [unparsed] at parts; cases parts

private def typedWorkStore : ECtx × Nat :=
  ([("work", .val .uint 256 [("#function()returns(uint)", 0)])], 7)
#guard (fnTyOf? C typedWorkStore.1 "work").isSome
-- A declaration shadows that local function type. The ordinary hook accepts
-- width16, whereas the named-value route would request width256.
#guard match knotF C workHook (.hoist (.call "work" [.call "probe" []]))
    workScope typedWorkStore memo with
  | .ok (((_, .name x), (Γ, n)), m) => x == "se18" && n == 22 &&
      Γ.map (·.1) == ["se18", "work"] &&
      m.starts == [("result", 1), ("argument", 1), ("seed", 3)]
  | _ => false

/-- The selected conversion alone needs its reached argument decreases;
function dispatch obligations are used only on actual conversion fallthrough. -/
example (f : String) (args : List RawExpr) (scope : ElabScope) (store : ECtx × Nat)
    (generic : Conversion.dedicated f args = false)
    (bytes : (RawExpr.call f args).bytesLit? = none)
    (earlier : (scope.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false)
    (noStruct : Conversion.select C scope f args = none →
      (scope.funs.all (·.1 != f) && !(C.structFields f).isEmpty) = false) :
    knotF C k (.hoist (.call f args)) scope store memo =
      knotF C (cut k) (.hoist (.call f args)) scope store memo := by
  apply conversionDispatch_entry_cut_run rank 1 k f args scope store memo generic bytes earlier noStruct
  unfold ConversionDispatchBelow
  split
  · intros; exact Nat.zero_lt_succ 0
  · exact dispatch_below_one k f args scope store memo

/-- Address arity refusal reaches no callback even at zero cut. No function
route or hypothetical struct-fallthrough premise is needed. -/
example : run k (.call "address" []) = run (ElabV2.cut rank 0 k) (.call "address" []) := by
  apply conversionDispatch_entry_cut_run rank 0 k "address" [] sc st memo
      (by decide) rfl (by decide)
  · intro impossible
    have selected : Conversion.select C sc "address" [] = some .address := rfl
    rw [selected] at impossible
    cases impossible
  · change ∀ a, ([] : List RawExpr) = [a] → _
    intro a impossible
    cases impossible

-- The exact malformed-arity refusal is preserved instead of a cut error.
#guard match run (ElabV2.cut rank 0 failedArgument) (.call "address" []) with
  | .error "an address conversion takes one argument" => true
  | _ => false

#guard (Conversion.select C workScope "work" [.call "probe" []]).isNone

/-- A declared ordinary function takes the dispatch side of the combined
selector, retaining the argument-prefix state and narrow return width. -/
example (noneSelected : Conversion.select C workScope "work" [.call "probe" []] = none) :
    knotF C workHook (.hoist (.call "work" [.call "probe" []])) workScope st memo =
      knotF C (cut workHook) (.hoist (.call "work" [.call "probe" []])) workScope st memo := by
  apply conversionDispatch_entry_cut_run rank 1 workHook "work" [.call "probe" []]
      workScope st memo (by decide) rfl (by decide) (fun _ => by decide)
  simpa only [ConversionDispatchBelow, noneSelected] using
    dispatch_below_one workHook "work" [.call "probe" []] workScope st memo

/-- The combined tail preserves every state component at exactly the selected
route's reached-site inequalities, without an extra struct exclusion. -/
example (f : String) (args : List RawExpr) (scope : ElabScope) (store : ECtx × Nat)
    (generic : Conversion.dedicated f args = false)
    (bytes : (RawExpr.call f args).bytesLit? = none)
    (earlier : (scope.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false)
    (below : CallTailBelow rank 1 k f args scope store memo) :
    knotF C k (.hoist (.call f args)) scope store memo =
      knotF C (cut k) (.hoist (.call f args)) scope store memo :=
  callTail_entry_cut_run rank 1 k f args scope store memo generic bytes earlier below

private def reservedStruct (ltr : Bool) : Contract :=
  { vars := [], structs := [("#sliceLength", "Pair")],
    evalOrder := { binaryLeftToRight := ltr } }
private def structHook (ltr : Bool) : DecodeKnot (reservedStruct ltr) := fun i => match i with
  | .stmt _ => do
    let (_, n) ← get
    modify fun (Γ, n) => (("visited", .val .uint) :: Γ, n + 2)
    modifyThe CallMemo fun m => { m with starts := ("statement", n) :: m.starts }
    pure []
  | _ => throw "unexpected struct callback"

-- Two arguments do not match the one-argument #sliceLength builtin. The
-- contract alias therefore reaches struct construction despite its reserved name.
#guard Conversion.dedicated "#sliceLength" [.num 1, .num 2] == false
#guard ((reservedStruct true).structFields "#sliceLength").length == 2
private def structObservation (ltr : Bool) : Bool :=
  match knotF (reservedStruct ltr) (ElabV2.cut rank 1 (structHook ltr))
    (.hoist (.call "#sliceLength" [.num 1, .num 2])) sc st memo with
  | .ok (((_, .name x), (Γ, n)), m) =>
    x == (if ltr then "mv13" else "mv7") && n == (if ltr then 20 else 14) &&
    Γ.length == (if ltr then 5 else 3) && m.starts.length == (if ltr then 6 else 4) &&
    m.starts.getLast? == some ("seed", 3)
  | _ => false
#guard structObservation true
#guard structObservation false

-- A malformed struct arity still refuses before any callback at a zero cut.
#guard match knotF (reservedStruct true) (ElabV2.cut rank 0 (structHook true))
    (.hoist (.call "#sliceLength" [])) sc st memo with
  | .error "#sliceLength has 2 members, not 0" => true
  | _ => false


/-- A refused opening needs no decrease, even at level zero, and leaves
arbitrary trailing decode arguments and element indices unvisited. -/
example (ix : RawExpr) (rest : List RawExpr) :
    run k (.call "#sliceLength" [.num 0]) =
      run (ElabV2.cut rank 0 k) (.call "#sliceLength" [.num 0]) ∧
    run k (.call "#sliceAt" [.num 0, ix]) =
      run (ElabV2.cut rank 0 k) (.call "#sliceAt" [.num 0, ix]) ∧
    run k (.call "#sliceDecode" (.num 0 :: rest)) =
      run (ElabV2.cut rank 0 k) (.call "#sliceDecode" (.num 0 :: rest)) := by
  have prelude : SlicePreludeBelow rank 0 k (.num 0) sc st memo :=
    fun _ _ _ refused => nomatch refused
  have resume (next : SliceView → RawExpr) :
      SliceResumeBelow rank 0 k (.num 0) next sc st memo :=
    fun _ _ _ refused => nomatch refused
  exact ⟨sliceLength_entry_cut_run rank 0 k _ sc st memo prelude (resume _),
    sliceAt_entry_cut_run rank 0 k _ ix sc st memo prelude (resume _),
    sliceDecode_entry_cut_run rank 0 k _ rest sc st memo prelude (resume _)⟩

/-- The selected transformed length, subscript and decoder all preserve the
complete seeded initial state under a cut admitting every reached request. -/
example (view ix : RawExpr) (rest : List RawExpr) :
    run k (.call "#sliceLength" [view]) = run (cut k) (.call "#sliceLength" [view]) ∧
    run k (.call "#sliceAt" [view, ix]) = run (cut k) (.call "#sliceAt" [view, ix]) ∧
    run k (.call "#sliceDecode" (view :: rest)) =
      run (cut k) (.call "#sliceDecode" (view :: rest)) := by
  have prelude : SlicePreludeBelow rank 1 k view sc st memo :=
    fun _ _ _ _ _ _ _ _ => Nat.zero_lt_succ 0
  have resume (next : SliceView → RawExpr) : SliceResumeBelow rank 1 k view next sc st memo :=
    fun _ _ _ _ _ _ => Nat.zero_lt_succ 0
  exact ⟨sliceLength_entry_cut_run rank 1 k _ sc st memo prelude (resume _),
    sliceAt_entry_cut_run rank 1 k _ ix sc st memo prelude (resume _),
    sliceDecode_entry_cut_run rank 1 k _ rest sc st memo prelude (resume _)⟩


private def sliceLengthHook : DecodeKnot C := fun entry => match entry with
  | .hoist (.call "observedLength" []) => do
    modify fun (Γ, n) => (("lengthResult", .val .uint) :: Γ, n + 4)
    modifyThe CallMemo fun m => {m with starts := ("lengthResult", 11) :: m.starts}
    pure ([], .num 9)
  | _ => throw "unexpected slice callback"

-- The opening allocates one name before the transformed child updates both
-- stores. The seed memo survives, and removing its decrease changes the run.
private def observedSlice : RawExpr :=
  .call "#sliceDesc" [.name "source", .num 2, .call "observedLength" []]
#guard match run (cut sliceLengthHook) (.call "#sliceLength" [observedSlice]) with
  | .ok ((([], .binop .sub (.num 9) (.num 2)), ([("lengthResult", .val .uint)], 12)), m) =>
    m.starts == [("lengthResult", 11), ("seed", 3)]
  | _ => false
#guard match run (ElabV2.cut rank 0 sliceLengthHook) (.call "#sliceLength" [observedSlice]) with
  | .error "" => true
  | _ => false


/-- A refused copy opening cannot reach a generated block even at zero cut. -/
example : run k (.call "#sliceCopy" [.num 0]) =
    run (ElabV2.cut rank 0 k) (.call "#sliceCopy" [.num 0]) := by
  apply slice_entry_cut_run rank 0 k "#sliceCopy" [.num 0] sc st memo
  change SlicePreludeBelow rank 0 k (.num 0) sc st memo ∧
    SliceCopyBodyBelow rank 0 k (.num 0) sc st memo
  constructor
  · exact fun _ _ _ refused => nomatch refused
  · exact fun _ _ _ _ refused => nomatch refused

/-- Copy dispatch retains arbitrary generated bodies and complete states;
the admitting cut supplies inequalities only when those statements are reached. -/
example (view : RawExpr) : run k (.call "#sliceCopy" [view]) =
    run (cut k) (.call "#sliceCopy" [view]) := by
  apply slice_entry_cut_run rank 1 k "#sliceCopy" [view] sc st memo
  change SlicePreludeBelow rank 1 k view sc st memo ∧
    SliceCopyBodyBelow rank 1 k view sc st memo
  constructor
  · unfold SlicePreludeBelow
    intros; exact Nat.zero_lt_succ 0
  · unfold SliceCopyBodyBelow
    intros; exact Nat.zero_lt_succ 0

/-- Slice-index dispatch needs no hypothesis on its unvisited fourth argument. -/
example (off len ix past : RawExpr) : run k (.call "#sliceIndex" [off, len, ix, past]) =
    run (cut k) (.call "#sliceIndex" [off, len, ix, past]) := by
  apply slice_entry_cut_run rank 1 k "#sliceIndex" [off, len, ix, past] sc st memo
  refine ⟨?_, ?_, ?_⟩
  · intros; exact Nat.zero_lt_succ 0
  · intros; exact Nat.zero_lt_succ 0
  · intros; constructor <;> (intros; exact Nat.zero_lt_succ 0)

/-- Byte-index dispatch follows both operand captures and its numeric width. -/
example (b i : RawExpr) (n : Nat) : run k (.call "#bytesIndex" [b, i, .num n]) =
    run (cut k) (.call "#bytesIndex" [b, i, .num n]) := by
  apply slice_entry_cut_run rank 1 k "#bytesIndex" [b, i, .num n] sc st memo
  refine ⟨?_, ?_⟩
  · intros; exact Nat.zero_lt_succ 0
  · intros; constructor <;> (intros; exact Nat.zero_lt_succ 0)

/-- A malformed arity or nonliteral byte width is unselected, preserving the
ordinary call/struct fallthrough rather than imposing another route's premise. -/
example (b i : RawExpr) :
    ¬ SliceEntryBelow rank 1 k "#sliceLength" [b, i] sc st memo ∧
    ¬ SliceEntryBelow rank 1 k "#bytesIndex" [b, i, .name "width"] sc st memo := by
  exact ⟨fun h => h, fun h => h⟩

private def indexCaptureHook : DecodeKnot C := fun entry => match entry with
  | .hoist (.call "heldIndex" []) => do
    modify fun (Γ, n) => (Γ, n + 4)
    modifyThe CallMemo fun m => {m with starts := ("index", 11) :: m.starts}
    pure ([], .binop .add (.num 1) (.num 2))
  | .stmt (.decl (.named "uint") x (some (.binop .add (.num 1) (.num 2)))) => do
    let (_, n) ← get
    let m ← getThe CallMemo
    throw s!"held {x} at {n} memo {m.starts.length}"
  | _ => throw "unexpected index request"
private def indexOnly (entry : ElabV2.Call) (_ : ElabScope) : Nat :=
  match entry with | .hoist _ => 0 | _ => 1

-- The reached declaration uses the counter and memo returned by index
-- hoisting. Removing just that statement's decrease changes the refusal.
#guard match run indexCaptureHook
    (.call "#sliceIndex" [.num 0, .num 9, .call "heldIndex" [], .call "unvisited" []]) with
  | .error "held se11 at 12 memo 2" => true
  | _ => false
#guard match run (ElabV2.cut indexOnly 1 indexCaptureHook)
    (.call "#sliceIndex" [.num 0, .num 9, .call "heldIndex" [], .call "unvisited" []]) with
  | .error "" => true
  | _ => false

-- A direct literal index reaches no declaration or fourth-argument callback.
#guard match run (ElabV2.cut rank 0 indexCaptureHook)
    (.call "#sliceIndex" [.num 0, .num 9, .num 2, .call "unvisited" []]) with
  | .ok (((P, .num 2), ([], 7)), m) => P.length == 1 && m.starts == [("seed", 3)]
  | _ => false


attribute [local irreducible] EarlyBuiltinBelow

/-- An empty byte-prefix argument list refuses before every recursive site,
so the selected builtin agrees even at an empty cut. -/
example (f : String) (hprefix : f.startsWith "#bytesPrefix" = true) :
    run k (.call f []) = run (ElabV2.cut rank 0 k) (.call f []) := by
  have invalid (n : Nat) (a : RawExpr) : ¬ HoistBytesPrefix.Accepted C f [] st.1 n a := by
    intro accepted
    cases accepted.2.2.1
  have below : BytesPrefixBelow rank 0 k f [] sc st memo :=
    ⟨fun n a accepted => (invalid n a accepted).elim,
      ⟨fun n a accepted => (invalid n a accepted).elim,
        fun n a accepted => (invalid n a accepted).elim,
        fun n a accepted => (invalid n a accepted).elim⟩⟩
  apply earlyBuiltin_entry_cut_run rank 0 k f [] sc st memo
  have builtin : sc.funs.all (·.1 != f) = true := rfl
  simpa only [EarlyBuiltinBelow, builtin, hprefix, Bool.true_and, if_true] using below

private theorem prefixStatementsBelow (ss : List RawStmt) (s : ECtx × Nat) (m : CallMemo) :
    HoistEncodeConditional.StmtsBelow rank 1 k sc ss s m := by
  induction ss generalizing s m with
  | nil => trivial
  | cons t ts ih => exact ⟨Nat.zero_lt_succ 0, fun _ s' m' _ => ih s' m'⟩

private theorem prefixAdmitted (f : String) (args : List RawExpr) :
    BytesPrefixBelow rank 1 k f args sc st memo :=
  ⟨fun _ _ _ _ _ => Nat.zero_lt_succ 0,
    ⟨fun _ _ _ _ _ _ _ _ _ => Nat.zero_lt_succ 0,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => prefixStatementsBelow k _ _ _,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_lt_succ 0⟩⟩

/-- The selected prefix/ERC route retains arbitrary arguments and complete
states when each reached request is admitted by the cut. -/
example (f : String) (args : List RawExpr)
    (route : f.startsWith "#bytesPrefix" = true ∨ f = "erc7201") :
    run k (.call f args) = run (cut k) (.call f args) := by
  have builtin : sc.funs.all (·.1 != f) = true := rfl
  apply earlyBuiltin_entry_cut_run rank 1 k f args sc st memo
  rcases route with hprefix | name
  · simpa only [EarlyBuiltinBelow, builtin, hprefix, Bool.true_and, if_true]
      using prefixAdmitted k f args
  · subst f
    have noPrefix : "erc7201".startsWith "#bytesPrefix" = false := by decide
    simp only [EarlyBuiltinBelow, builtin, noPrefix, Bool.true_and, Bool.false_eq_true, if_false,
      show ("erc7201" == "erc7201") = true from rfl, if_true]
    intros; exact Nat.zero_lt_succ 0

/-- Shadowed names impose no early-builtin obligations: ordinary dispatch
remains responsible for them, regardless of spelling or argument list. -/
example (f : String) (args : List RawExpr) (scope : ElabScope)
    (shadowed : scope.funs.all (·.1 != f) = false) :
    ¬ EarlyBuiltinBelow rank 1 k f args scope st memo := by
  simp only [EarlyBuiltinBelow, shadowed, Bool.false_and, Bool.false_eq_true, if_false, not_false_eq_true]

#guard match run (ElabV2.cut rank 0 indexCaptureHook)
    (.call "#bytesPrefix0" [.call "unvisited" []]) with
  | .error "a fixed byte prefix needs one through 32 bytes" => true
  | _ => false
#guard match run (ElabV2.cut rank 0 indexCaptureHook) (.call "#bytesPrefix4" []) with
  | .error "a fixed byte prefix takes one bytes argument" => true
  | _ => false

/-- Shared plain/packed obligations admit precisely the reached requests. -/
private theorem encodingPayloadAdmitted (f : String) (args : List RawExpr) :
    PlainEncodingBelow rank 1 k f args sc st memo := by
  refine ⟨?_, ?_⟩
  · intros; exact Nat.zero_lt_succ 0
  · intro marks s m hm P args' s' m' ha
    split
    · intro site statement scope store cache reached
      exact Nat.zero_lt_succ 0
    · exact packed_below_one k _ _ _ _

/-- Selector preparation and its successful encoder suffix retain their own
reached states; a failed preparation introduces no suffix obligation. -/
private theorem selectorAdmitted (f : String) (args : List RawExpr) :
    (∀ site, DecodeReached k (fun K => selectorPreparation K f args) sc st memo site →
      rank site.entry site.scope < 1) ∧
    (∀ P sel rest marks s m,
      selectorPreparation k f args sc st memo = .ok (((P, sel, rest, marks), s), m) →
      ∀ site, HoistEncodeConditional.EncodingM.StandardBelow rank 1 k false
        rest marks (some sel) sc s m site) := by
  constructor
  · intros; exact Nat.zero_lt_succ 0
  · intro P sel rest marks s m returned site statement scope store cache reached
    exact Nat.zero_lt_succ 0

/-- The unified dispatcher covers every encoding name with arbitrary inputs
and callback behavior, preserving the existing nonempty memo control. -/
example (f : String) (args : List RawExpr)
    (route : f = "abi.encodeWithSelector" ∨ f = "abi.encodeWithSignature" ∨
      f = "abi.encodeCall" ∨ f = "abi.encode" ∨ f = "abi.encodePacked" ∨
      f = "string.concat" ∨ f = "bytes.concat") :
    run (cut k) (.call f args) = run k (.call f args) := by
  rcases route with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply encoding_entry_cut_run rank 1 k _ args sc st memo
  all_goals first | exact selectorAdmitted k _ args | exact encodingPayloadAdmitted k _ args

/-- A shadowed encoding name is excluded, so no builtin decrease premise
can replace the ordinary-call dispatch obligation. -/
example (f : String) (args : List RawExpr) (scope : ElabScope)
    (shadowed : scope.funs.all (·.1 != f) = false) :
    ¬ EncodingEntryBelow rank 1 k f args scope st memo := by
  simp only [EncodingEntryBelow, shadowed, Bool.false_eq_true, if_false, not_false_eq_true]

/-- The suffix inequalities refer only to actual successful prefix results. -/
private theorem hashContinuationAdmitted (input : ElabM (SProg C × RawExpr))
    (ty member : String) : HashContinuationBelow rank 1 k input ty member sc st memo := by
  constructor <;> intros <;> exact Nat.zero_lt_succ 0

/-- The unified hash entry covers every kind and arity for arbitrary callback
behavior, including failed operands and generated declarations. -/
example (kind : HashKind) (args : List RawExpr) :
    run (cut k) (.call kind.toStr args) = run k (.call kind.toStr args) := by
  apply hash_entry_cut_run rank 1 k kind args sc st memo rfl
  unfold HashEntryBelow
  split
  · intro a b c d same
    exact ⟨Nat.zero_lt_succ 0, hashContinuationAdmitted k _ _ _⟩
  · intro a same
    exact ⟨fun _ _ => Nat.zero_lt_succ 0, hashContinuationAdmitted k _ _ _⟩

/-- Empty calls refuse before any hash callback at the empty cut. -/
example (kind : HashKind) :
    run (ElabV2.cut rank 0 k) (.call kind.toStr []) = run k (.call kind.toStr []) := by
  apply hash_entry_cut_run rank 0 k kind [] sc st memo rfl
  unfold HashEntryBelow
  split
  · intro a b c d impossible; cases impossible
  · intro a impossible; cases impossible

/-- The result callback must observe the context/counter/memo returned by
byte capture and use the exact member and width selected by the hash kind. -/
private def hashResultHook (kind : HashKind) : DecodeKnot C := fun i => match i with
  | .stmt (.decl (.named ty) "se12" (some (.field (.name "mv7") member))) => do
    unless ty == (if kind == .ripemd160 then "bytes20" else "bytes32") &&
        member == hashMember kind && (← get).2 == 13 &&
        (← getThe CallMemo).starts == [("allocated", 8), ("seed", 3)] do
      throw "wrong reached hash result"
    modifyThe CallMemo fun m => { m with starts := ("hashed", 13) :: m.starts }
    pure []
  | other => hook other

private def hashEntryObservation (kind : HashKind) (level : Nat) : Bool :=
  match run (ElabV2.cut rank level (hashResultHook kind)) (.call kind.toStr [.num 9]) with
  | .ok ((([], .name "se12"), (Γ, 13)), m) =>
    Γ == [("mv7", .mem (.array (.prim .uint)))] &&
      m.starts == [("hashed", 13), ("allocated", 8), ("seed", 3)]
  | _ => false

#guard hashEntryObservation .keccak 1
#guard hashEntryObservation .sha256 1
#guard hashEntryObservation .ripemd160 1
#guard !hashEntryObservation .keccak 0

-- Admitting byte capture alone cannot hide the reached result declaration.
private def hashResultRank (entry : ElabV2.Call) (_ : ElabScope) : Nat :=
  match entry with | .stmt (.decl ..) => 1 | _ => 0
#guard match run (ElabV2.cut hashResultRank 1 (hashResultHook .sha256))
    (.call "sha256" [.num 9]) with
  | .error "" => true
  | _ => false

attribute [local irreducible] EncodingEntryBelow

/-- Generic dispatch selects each hash's own actual-site contract, without
requiring encoding or ordinary-call obligations for the same argument list. -/
example (kind : HashKind) (args : List RawExpr)
    (below : HashEntryBelow rank 1 k kind args sc st memo) :
    run (cut k) (.call kind.toStr args) = run k (.call kind.toStr args) := by
  cases kind
  all_goals apply genericCall_entry_cut_run rank 1 k _ args sc st memo rfl rfl
  all_goals exact below

section EncodingRouting
attribute [local irreducible] GenericCallBelow

/-- Encoding selection excludes hash, decode and function-tail footprints. -/
example (f : String) (args : List RawExpr)
    (route : f = "abi.encodeWithSelector" ∨ f = "abi.encodeWithSignature" ∨
      f = "abi.encodeCall" ∨ f = "abi.encode" ∨ f = "abi.encodePacked" ∨
      f = "string.concat" ∨ f = "bytes.concat")
    (below : EncodingEntryBelow rank 1 k f args sc st memo) :
    run (cut k) (.call f args) = run k (.call f args) := by
  have generic : Conversion.dedicated f args = false := by
    rcases route with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have bytes : (RawExpr.call f args).bytesLit? = none := by
    rcases route with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact genericCall_entry_cut_run rank 1 k f args sc st memo generic bytes
    (encodingBelow_generic rank 1 k f args sc st memo route rfl below)

end EncodingRouting

/-- Both decoder names reach the same producer at the original complete state. -/
example (f : String) (args : List RawExpr) (route : f = "abi.decode" ∨ f = abiDecodeName)
    (below : ∀ site, DecodeReached k (fun K => hoistDecode C K f args) sc st memo site →
      rank site.entry site.scope < 1) :
    run (cut k) (.call f args) = run k (.call f args) := by
  rcases route with rfl | rfl
  all_goals apply genericCall_entry_cut_run rank 1 k _ args sc st memo rfl rfl
  all_goals exact below

/-- A shadowed builtin selects only the ordinary tail, even when its spelling
would otherwise select hashing, encoding or a decoder. -/
example (f : String) (args : List RawExpr) (scope : ElabScope) (store : ECtx × Nat)
    (shadowed : scope.funs.all (·.1 != f) = false)
    (generic : Conversion.dedicated f args = false)
    (bytes : (RawExpr.call f args).bytesLit? = none)
    (below : CallTailBelow rank 1 k f args scope store memo) :
    knotF C (cut k) (.hoist (.call f args)) scope store memo =
      knotF C k (.hoist (.call f args)) scope store memo := by
  apply genericCall_entry_cut_run rank 1 k f args scope store memo generic bytes
  simpa only [GenericCallBelow, shadowed, Bool.false_eq_true, if_false] using below

/-- The complete dispatcher keeps an array type refusal under a zero cut,
without a decrease premise for its never-reached generated block. -/
example (args : List RawExpr) (err : String)
    (refused : inlineArrayTy C st.1 args = .error err) :
    run (ElabV2.cut rank 0 k) (.call "#array" args) = run k (.call "#array" args) := by
  apply hoist_cut_agreement rank k
  change ∀ T, inlineArrayTy C st.1 args = .ok T → _
  intro T typed
  rw [refused] at typed
  cases typed

/-- The whole-entry theorem consumes the reached array callback decreases. -/
example : run (cut k) (.call "#array" [.num 7, .num 8]) =
    run k (.call "#array" [.num 7, .num 8]) := by
  apply hoist_entry_cut_run rank 1 k
  change ∀ T, inlineArrayTy C st.1 [.num 7, .num 8] = .ok T → _
  intro T typed s next store reached
  exact Nat.zero_lt_one

/-- Literal materialization is selected by the full dispatcher with the actual
allocation counter and memo, not a generic-call or unrelated slice obligation. -/
example : run (cut k) (.call "#bytes" [.num 0, .num 255]) =
    run k (.call "#bytes" [.num 0, .num 255]) := by
  apply hoist_entry_cut_run rank 1 k
  change ∀ s next store, HoistArrayStmtReached C k sc
    (bytesLiteralBody [0, 255] (toString (Var.fresh "mv" st.2)))
    (st.1, st.2 + 1) memo s next store → _
  intro s next store reached
  exact Nat.zero_lt_one

/-- A malformed special-name arity falls through; the whole-entry theorem
requires its selected generic footprint, not the valid slice-copy footprint. -/
example (below : GenericCallBelow rank 1 k "#sliceCopy" [] sc st memo) :
    run (cut k) (.call "#sliceCopy" []) = run k (.call "#sliceCopy" []) := by
  exact hoist_entry_cut_run rank 1 k _ sc st memo below

/-- Non-call expressions retain only their actual structural callback sites. -/
example (x : String) (rhs : RawExpr)
    (below : ∀ site, DecodeReached k
      (fun K => (callBodyRec C K).hoist (.assign (.name x) rhs)) sc st memo site →
      rank site.entry site.scope < 1) :
    run (cut k) (.assign (.name x) rhs) = run k (.assign (.name x) rhs) :=
  hoist_entry_cut_run rank 1 k _ sc st memo below

end Solidity.Examples.ElabTotal.HoistConditional
