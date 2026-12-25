import Solidity.Calculus.TacletShapes.Key
import Solidity.Calculus.TacletShapes.Lean

/-!
# Mutation kills: taclet shapes

Checks of the definitions in `Calculus/TacletShapes/` that fail under a one-change mutant
of them, although the modules importing those definitions still checked under it (mutation
run of the protocol in `docs/audits/direction-tools/mutation-run/`). `lex`,
`declared` and `goalsOf` do not reduce in the kernel, so their checks are `#guard`s; `sortOf`,
`ruleShape`, `reduceNames` and `lineOf` run in `MetaM`, so theirs are `run_meta`s.

Mutants of `Derive.lean` with no kill, because no rule line the notation writes tells them apart:
* `kindOf` without the outer `RefTy.array` test: a path is indexed by a `Ty`, whose head is never
  `RefTy.array` (the reference inside it is tested apart, see `Paths`);
* `lineBody?` stopping at the next `]{`: a printed line has that text only where `dl[J]{` opens;
* `ruleShape` without `keySpelling` on the `\find`: it is all inside `⟨[ ]⟩`, where `true` and
  `false` stay, and a statement holds none of the logic's symbols;
* `ruleShape` without the filter of new locals already listed: the printer primes a new local whose
  name a variable of the line has;
* `ruleShape` without the trim of `\add`: a premise's antecedent is a formula without a program.
-/

namespace Solidity.Examples.MutationKills.TacletShapes

open Lean Meta Solidity.TacletShapes

/-! ## Tokens -/

/-- Each operator of more than one character is one token, never its prefix. -/
def longOperators : List String :=
  ["<<=", ">>=", "==>", "<->", "⟨[", "]⟩", "->", ":=", "||", "&&", "**", "<<", ">>", "<=", ">=",
    "==", "!=", "++", "--", "+=", "-=", "*=", "/=", "%="]

#guard longOperators.all fun op => lex s!"x{op}y" == ["x", op, "y"]

-- Subscripts are digits, primes and underscores belong to the name, a string is one token.
#guard lex "sp₀.f_x[i₉] = sp';" == ["sp0", ".", "f_x", "[", "i9", "]", "=", "sp'", ";"]
#guard lex "\"if s#se true\": p" == ["\"if s#se true\"", ":", "p"]

/-- The logic's symbols are respelled; `true` and `false` only outside every program
bracket, however deep. -/
theorem keySpelling_symbols :
    keySpelling ["true", "∧", "¬", "false", "→", "‖", "⟹", "⟨[", "true", "⟨[", "]⟩", "false",
      "true", "]⟩", "false", "true"] =
    ["TRUE", "&", "!", "FALSE", "->", "||", "==>", "⟨[", "true", "⟨[", "]⟩", "false",
      "true", "]⟩", "FALSE", "TRUE"] := by decide +kernel

/-- A separator splits outside each kind of bracket and never inside one. -/
theorem splitTop_brackets :
    ∀ b ∈ [("⟨[", "]⟩"), ("(", ")"), ("{", "}"), ("[", "]")],
      splitTop ";" ["a", b.1, "b", ";", "c", b.2, ";", "d"] =
        [["a", b.1, "b", ";", "c", b.2], ["d"]] := by decide +kernel

-- `"Holds": h ⟹ p; ; c : d` is two goals: the antecedent keeps its arrow in `\add`, an empty
-- goal is dropped and a head that is no string is no label.
#guard goalsOf ["\"Holds\"", ":", "h", "==>", "p", ";", ";", "c", ":", "d"] ==
  [⟨"Holds", ["p"], ["h", "==>"], []⟩, ⟨"", ["c", ":", "d"], [], []⟩]

/-- What a goal or a shape leaves out is empty. -/
theorem defaults :
    ({} : Goal) = ⟨"", [], [], []⟩ ∧
      ({ modality := "#mod", find := [], goals := [] } :
         Solidity.TacletShapes.Shape) = ⟨"#mod", [], [], [], [], []⟩ :=
  ⟨rfl, rfl⟩

-- Declarations at the head and after `;`, `⟨[`, `{` and `}`, in each location; their type
-- becomes `T`.
#guard declared
    (lex "uint x = e; _A storage _s = p; ⟨[ uint y = e; { M memory m = q; } B z = f; ]⟩")
  == ([("x", "\\program Variable"), ("_s", "\\program Variable[storage]"),
        ("y", "\\program Variable"), ("m", "\\program Variable[memory]"),
        ("z", "\\program Variable")],
      lex "T x = e; T storage _s = p; ⟨[ T y = e; { T memory m = q; } T z = f; ]⟩")
-- No declaration: after another token, or with a type or a variable that is no name.
#guard ["a + uint x = e;", "( A x = e )", "1 x = e;", "* storage x = e;", "a [ = e;", "a 1 = e;",
  "x = e;"].all fun s => declared (lex s) == ([], lex s)
#guard declared (lex "A storage = b = c;") == ([("storage", "\\program Variable")],
  lex "T storage = b = c;")

/-- A statement variable and a block lose every `;` after them, an expression none. -/
theorem dropStatementSemis_ends :
    dropStatementSemis ["body"] ["{", "body", ";", ";", "}", ";", ";", "x", ";", ";"] =
      ["{", "body", "}", "x", ";", ";"] := by simp [dropStatementSemis]

/-- The parts of a call and the sorts that carry their own `;`. -/
theorem call_parts :
    callVars.map (·.1) = ["fc", "fbs", "ic"] ∧
      callVars.lookup "fc" = some "\\program InternalCallExpression" ∧
      (∀ x ∈ ["fbs", "ic"], (callVars.lookup x).any statementSorts.contains = true) ∧
      "\\program Statement" ∈ statementSorts := by decide +kernel

/-! ## Sorts -/

/-- Fail unless `got` returns `want`. -/
def expect {α : Type} [BEq α] [ToString α] (got : MetaM α) (want : α) : MetaM Unit := do
  let g ← got
  unless g == want do throwError "got {toString g}, expected {toString want}"

/-- `sortOf` of each of the last `n` binders of the proposition `d`. -/
def binderSorts (d : Lean.Name) (n : Nat) (simple? : Option Bool := none)
    (afterDot : Bool := false) : MetaM (List String) := do
  let some v := (← getConstInfo d).value? | throwError "no definition: {d}"
  forallTelescope v fun xs _ =>
    (xs.toList.drop (xs.size - n)).mapM fun x => do sortOf (← inferType x) simple? afterDot

/-- A path type behind an abbreviation. -/
abbrev Aliased (C : Contract) (Γ : Ctx) (T : Ty) : Type := SPath C Γ T

/-- Storage paths, one per kind of type they lead to. -/
def Paths : Prop :=
  ∀ (C : Contract) (Γ : Ctx) (T E : Ty) (R : RefTy) (K : PrimTy) (_ : SPath C Γ T)
    (_ : SPath C Γ (.prim K)) (_ : SPath C Γ (.array E)) (_ : SPath C Γ (.ref (.array E)))
    (_ : SPath C Γ (.mapping K E)) (_ : SPath C Γ (.ref (.mapping K E)))
    (_ : SPath C Γ (.ref (.struct "S"))) (_ : SPath C Γ (.ref R)) (_ : Aliased C Γ T), True

run_meta do
  expect (binderSorts ``Paths 9)
    ["\\program Path[storage]", "\\program Path[storage,primitive]",
      "\\program Path[storage,array]", "\\program Path[storage,array]",
      "\\program Path[storage,mapping]", "\\program Path[storage,mapping]",
      "\\program Path[storage]", "\\program Path[storage,reference]", "\\program Path[storage]"]

/-- One binder of each family `sortOf` names. -/
def Binders : Prop :=
  ∀ (C : Contract) (Γ : Ctx) (T : Ty) (R : RefTy) (K : PrimTy) (_ : SPath C Γ T) (_ : Loc C Γ T)
    (_ : MPath C Γ T) (_ : MLoc C Γ T) (_ : Val C Γ K) (_ : Simple C Γ K) (_ : Idx Γ (.val K))
    (_ : Idx Γ (.alias R)) (_ : Idx Γ (.mem R)) (_ : SHole C Γ T) (_ : MHole C Γ T)
    (_ : VHole C Γ K) (_ : Prog C Γ Γ) (_ : String) (_ : Nat), True

/-- The sorts of `Binders`, given those of its paths, its value and its string. -/
def binderRow (sloc mloc val str : String) : List String :=
  [sloc, sloc, mloc, mloc, val, "\\program SimpleExpression[primitive]", "\\program Variable",
    "\\program Variable[storage]", "\\program Path[memory,simple]", "\\program Expression",
    "\\program Expression", "\\program Expression", "\\program Statement", str, "lean:Nat"]

run_meta do
  expect (binderSorts ``Binders 15) <| binderRow "\\program Path[storage]" "\\program Path[memory]"
    "\\program Expression[primitive]" "\\program Path[storage,simple,global]"
  expect (binderSorts ``Binders 15 (some true) true) <| binderRow "\\program Path[storage,simple]"
    "\\program Path[memory,simple]" "\\program Expression[primitive]" "\\program Field"
  expect (binderSorts ``Binders 15 (some false)) <| binderRow "\\program Path[storage,complex]"
    "\\program Path[memory,complex]" "\\program NonSimpleExpression[primitive]"
    "\\program Path[storage,simple,global]"

/-! ## Derived shapes -/

/-- The rules are those of the four origin tables. -/
theorem mem_rows {r : Lean.Name × KeyOrigin} :
    r ∈ rows ↔ r ∈ RuleShapes.tacletOrigins ∨ r ∈ RuleShapes.callbackOrigins ∨
      r ∈ RuleShapes.storageOrigins ∨ r ∈ RuleShapes.memoryOrigins := by
  simp [rows]

/-- Every row has its shape, in the order of the rows. -/
theorem leanShapes_names : leanShapes.map (·.1) = rows.map (·.1) := by decide +kernel

/-- What holds of every derived shape: no flags and no `\addprogvars`; `post` first among
distinct schema variables, each other one occurring in the text; every `\varcond` a
`\new` of one of them; none of `‖ ⟹ ∧ ¬ →` left in the text. -/
def wellFormed (s : Solidity.TacletShapes.Shape) : Bool :=
  let text := s.find ++ s.goals.flatMap fun g => g.add ++ g.replacewith
  let vars : List String := s.schemaVars.map (·.1)
  s.flags.isEmpty && s.goals.all (·.progvars.isEmpty) &&
    s.schemaVars.head? == some ("post", "\\formula") && decide vars.Nodup &&
    vars.tail.all text.contains &&
    s.varconds.all (fun c => vars.any fun x => c == ["\\new", x]) &&
    !["‖", "⟹", "∧", "¬", "→"].any text.contains

/-- Every derived shape is `wellFormed`. -/
theorem leanShapes_wellFormed : leanShapes.all (wellFormed ·.2) = true := by decide +kernel

/-- `if (se) thenStm else elseStm`: two labelled goals, the branches without a `;`. -/
theorem ifElseSplit_shape : leanShape? ``Taclet.ifElseSplit = some
    ⟨"#mod", ["⟨[", "if", "(", "se", ")", "thenStm", "else", "elseStm", "]⟩"],
      [],
      [⟨"if s#se true", ["⟨[", "thenStm", "]⟩"], ["se", "=", "TRUE", "==>"], []⟩,
        ⟨"if s#se false", ["⟨[", "elseStm", "]⟩"], ["se", "=", "FALSE", "==>"], []⟩],
      [("post", "\\formula"), ("thenStm", "\\program Statement"),
        ("elseStm", "\\program Statement"), ("se", "\\program SimpleExpression[primitive]")], []⟩ :=
      by decide +kernel

/-- `while (cond) body`: a block and a body in the `\find` and the goal carry no `;`. -/
theorem whileUnwind_shape : leanShape? ``Taclet.whileUnwind = some
    ⟨"#mod", ["⟨[", "while", "(", "cond", ")", "body", "]⟩"],
      [],
      [⟨"", ["⟨[", "if", "(", "cond", ")", "{", "body", "while", "(", "cond", ")", "body", "}",
        "]⟩"], [], []⟩],
      [("post", "\\formula"), ("body", "\\program Statement"),
        ("cond", "\\program Expression[primitive]")], []⟩ := by decide +kernel

/-- `f(args)` is KeY's `fbs`, listed although no binder has that name. -/
theorem functionBodyExpand_shape : leanShape? ``Taclet.functionBodyExpand = some
    ⟨"#mod", ["⟨[", "fbs", "]⟩"],
      [],
      [⟨"", ["⟨[", "expand_function_body", "(", "fbs", ")", ";", "]⟩"], [], []⟩],
      [("post", "\\formula"), ("fbs", "\\program FunctionBody")], []⟩ := by decide +kernel

/-- `nsp.fld = e`: two new locals, a side condition read as `complex`. -/
theorem storageFieldWrite_shape : leanShape? ``Taclet.storageFieldWrite_unfold_leftFst = some
    ⟨"#mod", ["⟨[", "nsp", ".", "fld", "=", "e", ";", "]⟩"],
      [["\\new", "se"], ["\\new", "sp"]],
      [⟨"", ["⟨[", "T", "se", "=", "e", ";", "T", "storage", "sp", "=", "nsp", ";", "sp", ".",
        "fld", "=", "se", ";", "]⟩"], [], []⟩],
      [("post", "\\formula"), ("nsp", "\\program Path[storage,complex]"),
        ("fld", "\\program Field"), ("e", "\\program Expression[primitive]"),
        ("se", "\\program Variable"), ("sp", "\\program Variable[storage]")], []⟩ :=
      by decide +kernel

/-- `v = se && nse`: `true` and `false` stay lower case in a program. -/
theorem logicalAnd_shape : leanShape? ``Taclet.logicalAndShortCircuitRhs = some
    ⟨"#mod", ["⟨[", "v", "=", "se", "&&", "nse", ";", "]⟩"],
      [],
      [⟨"", ["⟨[", "if", "(", "se", ")", "{", "v", "=", "nse", ";", "v", "=", "v", "&&", "true",
        ";", "}", "else", "{", "v", "=", "false", ";", "}", "]⟩"], [], []⟩],
      [("post", "\\formula"), ("v", "\\program Variable"),
        ("se", "\\program SimpleExpression[primitive]"),
        ("nse", "\\program NonSimpleExpression[primitive]")], []⟩ := by decide +kernel

/-- `pv = sadr.send(se)` in the box: `TRUE` and `FALSE` in an update. -/
theorem sendBox_shape : leanShape? ``Taclet.sendNoCallbackBox = some
    ⟨"#box", ["⟨[", "pv", "=", "sadr", ".", "send", "(", "se", ")", ";", "]⟩"],
      [],
      [⟨"send succeeded", ["{", "pay", "(", "sadr", ",", "se", ")", "||", "pv", ":=", "TRUE", "}",
        "⟨[", "]⟩"], [], []⟩,
        ⟨"send failed", ["{", "pv", ":=", "FALSE", "}", "⟨[", "]⟩"], [], []⟩],
      [("post", "\\formula"), ("pv", "\\program Variable"),
        ("sadr", "\\program SimpleExpression[primitive]"),
        ("se", "\\program SimpleExpression[primitive]")], []⟩ := by decide +kernel

/-- `mv₁ = mv₂`: the subscripts of the binders are digits. -/
theorem memoryRootRebind_shape : leanShape? ``Taclet.memoryRootRebind = some
    ⟨"#mod", ["⟨[", "mv1", "=", "mv2", ";", "]⟩"],
      [],
      [⟨"", ["{", "mv1", ":=", "mv2", "}", "⟨[", "]⟩"], [], []⟩],
      [("post", "\\formula"), ("mv1", "\\program Path[memory,simple]"),
        ("mv2", "\\program Path[memory,simple]")], []⟩ := by decide +kernel

/-- `gsp = sp.fr`: a path in the logic is in KeY's long form, `consr(sp, fr)`, and a name is a
field only after a `.`, else a state variable. -/
theorem storageFieldReadStoreRoot_shape : leanShape? ``Taclet.storageFieldReadStoreRoot = some
    ⟨"#mod", ["⟨[", "gsp", "=", "sp", ".", "fr", ";", "]⟩"],
      [],
      [⟨"", ["{", "storage", ":=", "save", "(", "storage", ",", "gsp", ",", "find", "(", "storage",
        ",", "consr", "(", "sp", ",", "fr", ")", ")", ")", "}", "⟨[", "]⟩"], [], []⟩],
      [("post", "\\formula"), ("gsp", "\\program Path[storage,simple,global]"),
        ("sp", "\\program Path[storage,simple]"), ("fr", "\\program Field")], []⟩ := by
  decide +kernel

/-- `revert()` keeps the modality apart. -/
theorem revert_modalities :
    (leanShape? ``Taclet.revertBox).map (·.modality) = some "#box" ∧
      (leanShape? ``Taclet.revertDiamond).map (·.modality) = some "#diamond" := by decide +kernel

/-! ## Statements no rule has

`ruleShape` reads a constant's type, so a statement that assumes `False` shows what the origin
tables do not: `pv = fc` with a binder named `fc`, two locals of one name, a variable only the
premise names and a proof whose name is in the text. -/

section
open scoped Solidity.Schema

set_option linter.unusedVariables false in
/-- Not a rule: `pv = fc` captured twice in `se`, the second time as another value. -/
theorem twoCaptures {C : Contract} {k : Nat} {Γ : Ctx} {m : Modality} {pv : Idx Γ (.val .bool)}
    {fc e₂ : Val C Γ .bool} : False → ∀ (T : True),
    dl{ ⟨[ pv = fc; ]⟩ ⇝ ⟨[ T se = fc; T se = e₂; pv = se; ]⟩ } := False.elim

end

run_meta do
  let s ← ruleShape ``twoCaptures
  expect (pure s.varconds) [["\\new", "se"]]
  expect (pure s.schemaVars) [("post", "\\formula"), ("pv", "\\program Variable"),
    ("fc", "\\program Expression[primitive]"), ("e2", "\\program Expression[primitive]"),
    ("se", "\\program Variable")]

-- A `LeanTaclet` rule has a shape though no row names one; a constant of no family has none.
run_meta do
  expect (return (← ruleShape ``LeanTaclet.ifElseJoin).schemaVars.map (·.1))
    ["post", "thenStm", "elseStm", "se", "u"]
/-- error: Nat.succ is not a rule -/
#guard_msgs in run_meta discard <| ruleShape ``Nat.succ

-- A table that does not reduce to a list is refused, not read as empty.
run_meta withLocalDeclD `names (← mkAppM ``List #[mkConst ``Lean.Name]) fun e => do
  let refused ← try discard <| reduceNames e; pure false catch _ => pure true
  unless refused do throwError "accepted"

/-- `lineOf` of a rule's conclusion, its statement changed by `f`. -/
def lineWith (n : Lean.Name) (f : Expr → Expr) : MetaM (List String × List String) := do
  forallTelescope (← getConstInfo n).type fun _ e =>
    lineOf (mkAppN e.getAppFn (e.getAppArgs.modify (e.getAppNumArgs - 2) f))

-- A `\find` stated by hand is the premise's program in a block, `;` and braces kept.
run_meta do
  let p := lex "⟨[ T memory mv = src; mv1[ie] = mv; ]⟩"
  expect (lineWith ``PortedMemoryTaclet.memoryIndexWriteStorageRefRhsCapture id)
    (["⟨[", "{"] ++ (p.drop 1).dropLast ++ ["}", ";", "]⟩"], p)

/-- `{ }`, the empty block in the context of the statement `s`. -/
def emptyBlock (s : Expr) : Expr :=
  let (C, Γ) := (s.getArg! 0, s.getArg! 1)
  mkAppN (mkConst ``Stmt.block) #[C, Γ, Γ, mkApp2 (mkConst ``Prog.nil) C Γ]

-- Any other block is not the premise's program, so its line is refused.
run_meta do
  let refused ← try
      discard <| lineWith ``PortedMemoryTaclet.memoryIndexWriteStorageRefRhsCapture emptyBlock
      pure false
    catch ex => pure ((← ex.toMessageData.toString).startsWith "not a rule line")
  unless refused do throwError "accepted"

/-! ## Parsed and derived shapes -/

/-- One rule and the checkpoint taclet it transcribes, with what differs between their
shapes: names (`rename`, which may list a name the taclet lacks),
sorts (`sorts`, the variables whose sorts differ) and the `\find`. -/
structure Claim where
  key : KeyTaclet
  rule : Lean.Name
  rename : List (String × String) := [("pvType", "T"), ("aliasType", "T")]
  sorts : List String := []
  find : Bool := true

/-- The checkpoint's twelve taclets, each with the rule of the same name. -/
def claims : List Claim := [
  { key := .memoryFieldRead_unfold_rightSndResult
    rule := ``PortedMemoryTaclet.memoryFieldRead_unfold_rightSndResult
    rename := [("pvType", "T"), ("pv", "se")], sorts := ["nlhs"] },
  { key := .memoryIndexRead_unfold_rightSndResult
    rule := ``PortedMemoryTaclet.memoryIndexRead_unfold_rightSndResult
    rename := [("pvType", "T"), ("pv", "se")], sorts := ["nlhs"] },
  { key := .memoryFieldWriteCaptureSrc
    rule := ``PortedMemoryTaclet.memoryFieldWriteCaptureSrc },
  { key := .memoryIndexWriteMemRefRhsCapture
    rule := ``PortedMemoryTaclet.memoryIndexWriteMemRefRhsCapture },
  { key := .memoryIndexWriteStorageRefRhsCapture
    rule := ``PortedMemoryTaclet.memoryIndexWriteStorageRefRhsCapture
    sorts := ["mv1"], find := false },
  { key := .storageCopyAssignmentValue
    rule := ``PortedStorage.StorageTaclet.storageCopyAssignmentValue },
  { key := .storagePopReferenceDiscard
    rule := ``PortedStorage.StorageTaclet.storagePopReferenceDiscard },
  { key := .storagePopReference_unfold_leftFstReceiver
    rule := ``PortedStorage.StorageTaclet.storagePopReference_unfold_leftFstReceiver },
  { key := .storagePopReference_unfold_leftCallReceiver
    rule := ``PortedStorage.StorageTaclet.storagePopReference_unfold_leftCallReceiver },
  { key := .storageFieldRead_unfold_rightCallReceiver
    rule := ``PortedStorage.StorageTaclet.storageFieldRead_unfold_rightCallReceiver },
  { key := .storageIndexRead_unfold_rightCallReceiver
    rule := ``PortedStorage.StorageTaclet.storageIndexRead_unfold_rightCallReceiver },
  { key := .storageLocalRootPush_unfold_leftCallReceiver
    rule := ``PortedStorage.StorageTaclet.storageLocalRootPush_unfold_leftCallReceiver }]

/-- A sort without the `[primitive]` that a Lean value's type adds to solkey's
`Expression` and `SimpleExpression`. -/
def unqualified (sort : String) : String :=
  if sort == "\\program Expression[primitive]" then "\\program Expression"
  else if sort == "\\program SimpleExpression[primitive]" then "\\program SimpleExpression"
  else sort

/-- The two shapes agree up to what the claim lists, `\newTypeOf(x, e)` read as `\new(x)`, the
order of the schema variables, the `\program Type` variables and `unqualified`. -/
def Claim.agrees (c : Claim) : Bool :=
  match keyShapes.lookup c.key, leanShape? c.rule with
  | some k, some l =>
    let name x := (c.rename.lookup x).getD x
    let vars (vs : List (String × String)) := vs.filter fun v => v.2 != "\\program Type"
    let sort (v : String × String) := if c.sorts.contains v.1 then "" else unqualified v.2
    let kv := (vars k.schemaVars).map fun v => (name v.1, sort v)
    let lv := l.schemaVars.map fun v => (v.1, sort v)
    k.modality == l.modality && (k.find.map name == l.find) == c.find &&
      k.goals.map (fun g => { g with
        replacewith := g.replacewith.map name, add := g.add.map name }) == l.goals &&
      k.varconds.map (fun v => ["\\new", name (v.getD 1 "")]) == l.varconds &&
      kv.all lv.contains && lv.all kv.contains && k.flags == l.flags
  | _, _ => false

/-- Each of the twelve parsed shapes agrees with its rule's derived shape up to its claim. -/
theorem claims_agree : claims.all Claim.agrees = true := by decide +kernel

/-- The claims are the checkpoint, in order, and each is a row of the storage or memory origins. -/
theorem claims_rows :
    claims.map (·.key) = keyShapes.map (·.1) ∧
      claims.all (fun c => (RuleShapes.storageOrigins ++ RuleShapes.memoryOrigins).contains
        (c.rule, .taclet c.key)) = true := by decide +kernel

/-- Parts of the parsed shapes that `claims_agree` does not compare: the expression whose type
each new local takes, the sort of `nlhs`, and the statement `mv1[ie] = src` whose Lean rule is stated on
the block that captures `src`. -/
theorem checkpoint_rest :
    keyShapes.flatMap (·.2.varconds) =
        [("pv", "nlhs"), ("pv", "nlhs"), ("mv", "nmp"), ("mv", "nmp"), ("mv", "src"), ("pv", "sp"),
          ("sp", "nsp"), ("sp", "fc"), ("sp", "fc"), ("sp", "fc"), ("sp", "fc")].map
          (fun v => ["\\newTypeOf", v.1, v.2]) ∧
      keyShapes.filterMap (·.2.schemaVars.lookup "nlhs") =
        ["\\program Path[complex,primitive]", "\\program Path[complex,primitive]"] ∧
      (keyShapes.lookup .memoryIndexWriteStorageRefRhsCapture).map
          (fun k => (k.find, k.schemaVars.lookup "mv1")) =
        some (["⟨[", "mv1", "[", "ie", "]", "=", "src", ";", "]⟩"],
          some "\\program Path[memory]") := by decide +kernel

/-- The derived sides that the claims exempt: `nlhs` is a storage path, `mv1` leads to a
reference, and the `\find` of the index write is the block of its goal. -/
theorem exempted_derived :
    [``PortedMemoryTaclet.memoryFieldRead_unfold_rightSndResult,
        ``PortedMemoryTaclet.memoryIndexRead_unfold_rightSndResult].map
        (fun r => (leanShape? r).bind (·.schemaVars.lookup "nlhs")) =
        [some "\\program Path[storage,primitive]", some "\\program Path[storage,primitive]"] ∧
      (leanShape? ``PortedMemoryTaclet.memoryIndexWriteStorageRefRhsCapture).map
          (fun s => (s.find, s.schemaVars.lookup "mv1")) =
        some (["⟨[", "{", "T", "memory", "mv", "=", "src", ";", "mv1", "[", "ie", "]", "=", "mv",
          ";", "}", "]⟩"], some "\\program Path[memory,reference]") := by decide +kernel

/-- info: 'Solidity.Examples.MutationKills.TacletShapes.keySpelling_symbols' does not depend on any axioms -/
#guard_msgs in #print axioms keySpelling_symbols
/-- info: 'Solidity.Examples.MutationKills.TacletShapes.splitTop_brackets' does not depend on any axioms -/
#guard_msgs in #print axioms splitTop_brackets
/-- info: 'Solidity.Examples.MutationKills.TacletShapes.defaults' does not depend on any axioms -/
#guard_msgs in #print axioms defaults
/-- info: 'Solidity.Examples.MutationKills.TacletShapes.dropStatementSemis_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dropStatementSemis_ends
/-- info: 'Solidity.Examples.MutationKills.TacletShapes.call_parts' depends on axioms: [propext] -/
#guard_msgs in #print axioms call_parts
/-- info: 'Solidity.Examples.MutationKills.TacletShapes.mem_rows' depends on axioms: [propext] -/
#guard_msgs in #print axioms mem_rows
/-- info: 'Solidity.Examples.MutationKills.TacletShapes.leanShapes_names' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms leanShapes_names
/-- info: 'Solidity.Examples.MutationKills.TacletShapes.leanShapes_wellFormed' does not depend on any axioms -/
#guard_msgs in #print axioms leanShapes_wellFormed
/-- info: 'Solidity.Examples.MutationKills.TacletShapes.ifElseSplit_shape' does not depend on any axioms -/
#guard_msgs in #print axioms ifElseSplit_shape
/-- info: 'Solidity.Examples.MutationKills.TacletShapes.whileUnwind_shape' does not depend on any axioms -/
#guard_msgs in #print axioms whileUnwind_shape
/-- info: 'Solidity.Examples.MutationKills.TacletShapes.functionBodyExpand_shape' does not depend on any axioms -/
#guard_msgs in #print axioms functionBodyExpand_shape
/-- info: 'Solidity.Examples.MutationKills.TacletShapes.storageFieldWrite_shape' does not depend on any axioms -/
#guard_msgs in #print axioms storageFieldWrite_shape
/-- info: 'Solidity.Examples.MutationKills.TacletShapes.logicalAnd_shape' does not depend on any axioms -/
#guard_msgs in #print axioms logicalAnd_shape
/-- info: 'Solidity.Examples.MutationKills.TacletShapes.sendBox_shape' does not depend on any axioms -/
#guard_msgs in #print axioms sendBox_shape
/-- info: 'Solidity.Examples.MutationKills.TacletShapes.memoryRootRebind_shape' does not depend on any axioms -/
#guard_msgs in #print axioms memoryRootRebind_shape
/-- info: 'Solidity.Examples.MutationKills.TacletShapes.storageFieldReadStoreRoot_shape' does not depend on any axioms -/
#guard_msgs in #print axioms storageFieldReadStoreRoot_shape
/-- info: 'Solidity.Examples.MutationKills.TacletShapes.revert_modalities' does not depend on any axioms -/
#guard_msgs in #print axioms revert_modalities
/-- info: 'Solidity.Examples.MutationKills.TacletShapes.twoCaptures' depends on axioms: [propext] -/
#guard_msgs in #print axioms twoCaptures
/-- info: 'Solidity.Examples.MutationKills.TacletShapes.claims_agree' does not depend on any axioms -/
#guard_msgs in #print axioms claims_agree
/-- info: 'Solidity.Examples.MutationKills.TacletShapes.claims_rows' does not depend on any axioms -/
#guard_msgs in #print axioms claims_rows
/-- info: 'Solidity.Examples.MutationKills.TacletShapes.checkpoint_rest' does not depend on any axioms -/
#guard_msgs in #print axioms checkpoint_rest
/-- info: 'Solidity.Examples.MutationKills.TacletShapes.exempted_derived' does not depend on any axioms -/
#guard_msgs in #print axioms exempted_derived

end Solidity.Examples.MutationKills.TacletShapes
