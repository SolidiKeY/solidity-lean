import Solidity.Frontend.StatementGrammarH28.AtomDerives
import Solidity.Frontend.StatementGrammarH28.FixtureData
import Solidity.Frontend.StatementGrammarH28.TryCoverage

namespace Solidity.Examples.MutationKills.StatementGrammar

open Solidity.Source Solidity.Frontend.Checked Solidity.Frontend.StatementGrammarH28

/-!
# Mutation kills: the statement grammar

Each theorem marked "Mutants:" fails under the one-change mutants its docstring lists.
They mutate definitions of `Frontend/StatementGrammarH28/`, and every module there and
every test under `tests/h28-sol/statement-grammar/` that depends on the mutated file still
checked under them.  "Restricted" means that one constructor of an inductive relation got
an extra hypothesis or a narrower context: soundness and uniqueness theorems still hold of
the smaller relation, so only a theorem that builds witnesses notices.

The witnesses here use identifiers and Boolean literals as expressions.  No completeness of
the expression parser is claimed.
-/

/-! ## The Boolean fragment has parse and print witnesses -/

theorem nested_items_atoms {k : SCtx} {xs : Syn (.list (.item k))} {ts : List Tok} {d : Nat}
    (h : NestedItems xs ts d) :
    ∃ parts b, parts.flatten = ts ∧ AtomItems xs parts b ∧ AtomItemsP xs parts := by
  induction h with
  | nil => exact ⟨[], 0, rfl, .nil, .nil⟩
  | returnCons _ ih =>
    obtain ⟨parts, b, rfl, hi, hp⟩ := ih
    exact ⟨_ :: parts, _, rfl, .stmtCons .returnNone hi, .stmtCons .returnNone hp⟩
  | breakCons _ ih =>
    obtain ⟨parts, b, rfl, hi, hp⟩ := ih
    exact ⟨_ :: parts, _, rfl, .stmtCons .breakStmt hi, .stmtCons .breakStmt hp⟩
  | continueCons _ ih =>
    obtain ⟨parts, b, rfl, hi, hp⟩ := ih
    exact ⟨_ :: parts, _, rfl, .stmtCons .continueStmt hi, .stmtCons .continueStmt hp⟩
  | blockCons _ _ ihy ihx =>
    obtain ⟨qs, c, rfl, hy, py⟩ := ihy
    obtain ⟨parts, b, rfl, hx, px⟩ := ihx
    exact ⟨_ :: parts, _, rfl, .stmtCons (.block hy) hx, .stmtCons (.block py) px⟩
  | uncheckedCons _ _ ihy ihx =>
    obtain ⟨qs, c, rfl, hy, py⟩ := ihy
    obtain ⟨parts, b, rfl, hx, px⟩ := ihx
    exact ⟨_ :: parts, _, rfl, .uncheckedCons hy hx, .uncheckedCons py px⟩

/-- `do x while (b);`, over the token list the Boolean fragments write. -/
theorem do_atoms {l u b : Bool} {x : Syn (.stmt ⟨true, u⟩)} {ts : List Tok}
    (h : (∃ a, AtomStmt x ts a) ∧ AtomStmtP x ts) :
    (∃ a, AtomStmt (Syn.doWhile (l := l) x (.lit (.bool b))) ([.kw .do_] ++ ts ++
      [.kw .while_, .punct .lparen, .bool b, .punct .rparen, .punct .semi]) a) ∧
    AtomStmtP (Syn.doWhile (l := l) x (.lit (.bool b))) ([.kw .do_] ++ ts ++
      [.kw .while_, .punct .lparen, .bool b, .punct .rparen, .punct .semi]) := by
  obtain ⟨⟨a, hx⟩, px⟩ := h
  have hd := AtomStmt.doLoop (l := l) (bool_atom_rparen b) hx
  have pd := AtomStmtP.doLoop (l := l) (prints_to_of_atom (bool_atom_yield b)) px
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hd pd ⊢
  exact ⟨⟨_, hd⟩, pd⟩

theorem while_atoms {l u b : Bool} {x : Syn (.stmt ⟨true, u⟩)} {ts : List Tok}
    (h : (∃ a, AtomStmt x ts a) ∧ AtomStmtP x ts) :
    let ws := [.kw .while_, .punct .lparen, .bool b, .punct .rparen] ++ ts
    (∃ a, AtomStmt (Syn.whileStmt (l := l) (.lit (.bool b)) x) ws a) ∧
      AtomStmtP (Syn.whileStmt (l := l) (.lit (.bool b)) x) ws := by
  obtain ⟨⟨_, hx⟩, px⟩ := h
  exact ⟨⟨_, .whileLoop (bool_atom_rparen b) hx⟩,
    .whileLoop (prints_to_of_atom (bool_atom_yield b)) px⟩

theorem boolean_loops_atoms {k : SCtx} {x : Syn (.stmt k)} {ts : List Tok} {d : Nat}
    (h : BooleanLoops x ts d) : (∃ a, AtomStmt x ts a) ∧ AtomStmtP x ts := by
  induction h with
  | block h =>
    obtain ⟨parts, b, rfl, hi, hp⟩ := nested_items_atoms h
    exact ⟨⟨_, .block hi⟩, .block hp⟩
  | whileLoop _ ih => exact while_atoms ih
  | forLoop _ ih =>
    obtain ⟨⟨_, hx⟩, px⟩ := ih
    exact ⟨⟨_, .forLoop hx⟩, .forLoop px⟩
  | doLoop _ ih => exact do_atoms ih

/-- Every statement of the recursive Boolean fragment has a parse witness and a print
witness over the same tokens: whatever its context, however deep its blocks, and with
open or closed branches and loop bodies.

Mutants: `AtomStmt.ifNone`, `ifSome`, `whileLoop` and their `AtomStmtP` twins restricted to
a closed body or else branch; `AtomStmtP.ifSome` restricted to a closed then branch;
`block` and `uncheckedCons` of both relations restricted to nonempty blocks;
`AtomItemsP.stmtCons` restricted to the last item; `AtomStmtP.returnNone` restricted to
loops, `AtomStmtP.breakStmt` to checked code, `AtomItemsP.uncheckedCons` to code outside
loops. -/
theorem boolean_statements_atoms {k : SCtx} {x : Syn (.stmt k)} {ts : List Tok} {d : Nat}
    (h : BooleanStatements x ts d) : (∃ a, AtomStmt x ts a) ∧ AtomStmtP x ts := by
  induction h with
  | loops h => exact boolean_loops_atoms h
  | @ifNone _ b _ _ _ _ ih =>
    obtain ⟨⟨_, hx⟩, px⟩ := ih
    exact ⟨⟨_, .ifNone (bool_atom_rparen b) hx⟩,
      .ifNone (prints_to_of_atom (bool_atom_yield b)) px⟩
  | @ifSome _ b _ _ _ _ _ _ _ _ hc iht ihe =>
    obtain ⟨⟨_, ht⟩, pt⟩ := iht
    obtain ⟨⟨_, he⟩, pe⟩ := ihe
    exact ⟨⟨_, .ifSome (bool_atom_rparen b) ht he hc⟩,
      .ifSome (prints_to_of_atom (bool_atom_yield b)) pt pe⟩
  | whileLoop _ ih => exact while_atoms ih
  | forLoop _ ih =>
    obtain ⟨⟨_, hx⟩, px⟩ := ih
    exact ⟨⟨_, .forLoop hx⟩, .forLoop px⟩
  | doLoop _ ih => exact do_atoms ih

theorem boolean_items_atoms {k : SCtx} {xs : Syn (.list (.item k))} {parts : List (List Tok)}
    {b : Nat} (h : BooleanListBound xs parts b) :
    (∃ a, AtomItems xs parts a) ∧ AtomItemsP xs parts := by
  induction h with
  | nil => exact ⟨⟨_, .nil⟩, .nil⟩
  | cons hx _ ih =>
    obtain ⟨⟨_, hh⟩, ph⟩ := boolean_statements_atoms hx
    obtain ⟨⟨_, ht⟩, pt⟩ := ih
    exact ⟨⟨_, .stmtCons hh ht⟩, .stmtCons ph pt⟩

theorem boolean_catch_atoms {k : SCtx} {c : Syn (.catchClause k)} {ts : List Tok} {b : Nat}
    (h : BooleanCatch c ts b) : (∃ a, AtomCatch c ts a) ∧ AtomCatchP c ts := by
  cases h with
  | plain hb =>
    obtain ⟨⟨_, hi⟩, hp⟩ := boolean_items_atoms hb
    exact ⟨⟨_, .plain hi⟩, .plain hp⟩
  | signature name param hb =>
    obtain ⟨⟨_, hi⟩, hp⟩ := boolean_items_atoms hb
    exact ⟨⟨_, .sig (bool_params_atom param) rfl hi⟩,
      .sig (bool_param_prints_to param) nil_prints
        (by simp only [commaSep, List.intersperse, List.flatten_cons, List.flatten_nil,
          List.append_nil]) hp⟩

/-- Every list of Boolean catch clauses, named or not, empty bodied or not, has a parse
witness and a print witness over the same clause tokens. -/
theorem boolean_catches_atoms {k : SCtx} {cs : Syn (.list (.catchClause k))}
    {parts : List (List Tok)} {b : Nat} (h : BooleanCatchList cs parts b) :
    (∃ a, AtomCatches cs parts a) ∧ AtomCatchesP cs parts := by
  induction h with
  | nil => exact ⟨⟨_, .nil⟩, .nil⟩
  | cons hc _ ih =>
    obtain ⟨⟨_, hh⟩, ph⟩ := boolean_catch_atoms hc
    obtain ⟨⟨_, ht⟩, pt⟩ := ih
    exact ⟨⟨_, .cons hh ht⟩, .cons ph pt⟩

/-- `try x { } …` and `try x returns (bool) { } …` with any Boolean catch clauses.

Mutants: `tryS` and `tryRets` of `AtomStmt` and `AtomStmtP` restricted to one clause;
`AtomCatches.cons` and `AtomCatchesP.cons` restricted to the last clause; `AtomCatch.plain`
and `AtomCatchP.plain` restricted to an empty body; `AtomCatch.sig` and `AtomCatchP.sig`
restricted to named clauses, `AtomCatchP.sig` to unnamed ones. -/
theorem boolean_try_atoms {k : SCtx} (x : String) {c : Syn (.catchClause k)} {cts : List Tok}
    {d : Nat} {cs : Syn (.list (.catchClause k))} {cparts : List (List Tok)} {b : Nat}
    (hc : BooleanCatch c cts d) (hs : BooleanCatchList cs cparts b) :
    let noRets : List Tok := [.kw .try_, .ident x, .punct .lbrace, .punct .rbrace]
    let rets : List Tok := [.kw .try_, .ident x, .kw .returns, .punct .lparen, .elem .bool,
      .punct .rparen, .punct .lbrace, .punct .rbrace]
    let bool : Syn (.list .param) := .cons (.param (.elem .bool) .none .none) .nil
    ((∃ a, AtomStmt (.tryStmt (.ident x) .nil (.block .nil) c cs)
        (noRets ++ cts ++ cparts.flatten) a) ∧
      AtomStmtP (.tryStmt (.ident x) .nil (.block .nil) c cs) (noRets ++ cts ++ cparts.flatten)) ∧
    (∃ a, AtomStmt (.tryStmt (.ident x) bool (.block .nil) c cs)
        (rets ++ cts ++ cparts.flatten) a) ∧
      AtomStmtP (.tryStmt (.ident x) bool (.block .nil) c cs)
        (rets ++ cts ++ cparts.flatten) := by
  obtain ⟨⟨_, hc⟩, pc⟩ := boolean_catch_atoms hc
  obtain ⟨⟨_, hs⟩, ps⟩ := boolean_catches_atoms hs
  exact ⟨⟨⟨_, .tryS (ident_expr_brace x) .nil (fun _ => rfl) hc hs⟩,
      .tryS (ident_prints_to x) .nil pc ps⟩,
    ⟨_, .tryRets (ident_expr_returns x) bool_rets_atom .nil hc hs⟩,
    .tryRets (ident_prints_to x) (rps := [[.elem .bool]]) (fun _ => rfl) (by simp) rfl .nil pc ps⟩

/-! ## Optional parts of a `for` header -/

def optIdent : Option String → Syn (.opt .expr)
  | none => .none
  | some x => .some (.ident x)

def optInit : Option String → Syn (.opt .simple)
  | none => .none
  | some x => .some (.exprStmt (.ident x))

theorem opt_ident_atom (x : Option String) {p : Punct} (hp : p = .semi ∨ p = .rparen) :
    ∃ a, OptAtom p (optIdent x) (optToks idt x) a := by
  cases x with
  | none => exact ⟨_, .none⟩
  | some x =>
    refine ⟨5, .some (fun n s => ?_) (by intro h; cases h) (by intro h; cases h)⟩
    rcases hp with rfl | rfl <;> rfl

theorem opt_ident_prints (x : Option String) : PrintsTo (optIdent x) (optToks idt x) := by
  cases x with
  | none => exact none_prints_to
  | some x => exact ⟨[[.ident x]], fun _ => rfl, rfl⟩

/-- `for (init; cond; update) x`: each of the three header parts may be absent or present,
independently of the others, for the parse relation and the print relation.

Mutants: `OptAtom.none` and `OptAtom.some` restricted to `;`; `AtomStmt.forAtom` and
`AtomStmtP.forAtom` restricted to a present condition or an absent update;
`AtomStmt.forInit` and `AtomStmtP.forInit` restricted to a present condition or update. -/
theorem for_header_atoms {l u : Bool} (i c v : Option String) (hi : i ≠ some "revert")
    {x : Syn (.stmt ⟨true, u⟩)} {ts : List Tok} (h : (∃ a, AtomStmt x ts a) ∧ AtomStmtP x ts) :
    let ws := [.kw .for_, .punct .lparen] ++ optToks idt i ++ [.punct .semi] ++ optToks idt c ++
      [.punct .semi] ++ optToks idt v ++ [.punct .rparen] ++ ts
    let f := Syn.forStmt (l := l) (optInit i) (optIdent c) (optIdent v) x
    (∃ a, AtomStmt f ws a) ∧ AtomStmtP f ws := by
  obtain ⟨⟨_, hx⟩, px⟩ := h
  obtain ⟨_, hc⟩ := opt_ident_atom c (.inl rfl)
  obtain ⟨_, hv⟩ := opt_ident_atom v (.inr rfl)
  cases i with
  | none =>
    exact ⟨⟨_, .forAtom hc hv hx⟩, .forAtom (opt_ident_prints c) (opt_ident_prints v) px⟩
  | some i =>
    have hs : simpleHeadList [.ident i] = true := bne_iff_ne.mpr fun e => hi (congrArg some e)
    exact ⟨⟨_, .forInit (ident_simple_atom i) hs hc hv hx⟩,
      .forInit (simple_ident_prints_to i) (opt_ident_prints c) (opt_ident_prints v) px⟩

/-! ## Statements allowed in every context -/

/-- `emit x();`.  Mutant: `AtomStmtP.emitS` restricted to checked loops. -/
theorem emit_atoms {k : SCtx} (x : String) :
    let ts := [.kw .emit, .ident x, .punct .lparen, .punct .rparen, .punct .semi]
    (∃ a, AtomStmt (k := k) (.emit (.ident x) (.positional .nil)) ts a) ∧
      AtomStmtP (k := k) (.emit (.ident x) (.positional .nil)) ts :=
  ⟨⟨_, .emitS (ident_path_atom x) empty_args_atom rfl rfl⟩,
    .emitS (ident_prints_to x) empty_args_prints_to⟩

/-- `assembly { }` and `assembly "evmasm" { }`.  Mutant: `AtomStmt.asm` without the dialect. -/
theorem assembly_atoms {k : SCtx} (evm : Bool) :
    let ts := [.kw .assembly] ++ evmToks evm ++ [.punct .lbrace, .punct .rbrace]
    (∃ a, AtomStmt (k := k) (.assembly evm [] .nil) ts a) ∧
      AtomStmtP (k := k) (.assembly evm [] .nil) ts := by
  have h := AtomStmt.asm (k := k) (evm := evm) .none empty_yul_body rfl
  have p := AtomStmtP.asm (k := k) (evm := evm) (flags := []) rfl
    (body := .nil) (bs := []) ⟨[], nil_prints, rfl⟩
  rw [List.append_nil] at h
  change AtomStmtP _
    (([.kw .assembly] ++ evmToks evm ++ []) ++ [.punct .lbrace, .punct .rbrace]) at p
  rw [List.append_nil] at p
  exact ⟨⟨_, h⟩, p⟩

/-! ## Budgets -/

/-- Nesting costs three units for a block item and two for an `unchecked` item.
Mutants: `NestedItems.blockCons` charges 4; `NestedItems.uncheckedCons` or
`AtomItems.uncheckedCons` charges 3. -/
theorem nested_budgets {l : Bool} :
    NestedItems (k := ⟨l, false⟩) (.cons (.stmtItem (.blockStmt (.block .nil))) .nil)
      (braces []) 3 ∧
    NestedItems (k := ⟨l, false⟩) (.cons (.uncheckedItem (.block .nil)) .nil)
      (.kw .unchecked :: braces []) 2 ∧
    AtomItems (k := ⟨l, false⟩) (.cons (.uncheckedItem (.block .nil)) .nil)
      [.kw .unchecked :: braces []] 2 :=
  ⟨.blockCons .nil .nil, .uncheckedCons .nil .nil, .uncheckedCons .nil .nil⟩

/-- A clause list costs its dearest clause, not the sum.  Mutant: `AtomCatches.cons` adds. -/
theorem catches_budget {k : SCtx} {c : Syn (.catchClause k)} {ts : List Tok} {d : Nat}
    (h : AtomCatch c ts d) : AtomCatches (.cons c (.cons c .nil)) [ts, ts] d := by
  have hs := AtomCatches.cons h (.cons h .nil)
  rwa [Nat.max_zero, Nat.max_self] at hs

/-! ## Token classes -/

/-- Exactly six roots are framed by their first semicolon.  Mutants: `SemiRoot` drops
`continueLoop`, `breakLoop`, `returnValue` or `emitEvent`. -/
theorem semiRoot_iff (r : Root) : SemiRoot r = true ↔
    r ∈ [.simple, .continueLoop, .breakLoop, .returnValue, .emitEvent, .revertError] := by
  cases r <;> decide

/-- A scan that meets no semicolon has no suffix.  Mutant: `semiSuffix [] = some []`. -/
theorem semiSuffix_none {ts : List Tok} (h : SemiFree ts) : semiSuffix ts = none := by
  have := semiFree_scan_frame h []
  rwa [List.append_nil] at this

/-- The continuation tokens are exactly `else`, `catch` and `unchecked`.  Mutants: `boundaryToken`
drops `else` or adds `returns`. -/
theorem boundaryToken_iff (t : Tok) :
    boundaryToken t = true ↔ t ∈ [.kw .else_, .kw .catch_, .kw .unchecked] := by
  constructor
  · intro h
    unfold boundaryToken at h
    split at h
    · exact .head _
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.head _))
    · cases h
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> rfl

/-- The hard statement tokens are the fixed first tokens of the statement roots, the
contextual identifier `revert` excepted.  Mutant: `hardStatementToken` adds `else`. -/
theorem hardStatementToken_iff (t : Tok) :
    hardStatementToken t = true ↔ ∃ r : Root, r ≠ .revertError ∧ r.firstToken = some t := by
  constructor
  · intro h
    unfold hardStatementToken at h
    split at h
    · exact ⟨.block, by decide, rfl⟩
    · exact ⟨.conditional, by decide, rfl⟩
    · exact ⟨.forLoop, by decide, rfl⟩
    · exact ⟨.whileLoop, by decide, rfl⟩
    · exact ⟨.doLoop, by decide, rfl⟩
    · exact ⟨.continueLoop, by decide, rfl⟩
    · exact ⟨.breakLoop, by decide, rfl⟩
    · exact ⟨.tryCatch, by decide, rfl⟩
    · exact ⟨.returnValue, by decide, rfl⟩
    · exact ⟨.emitEvent, by decide, rfl⟩
    · exact ⟨.assembly, by decide, rfl⟩
    · cases h
  · rintro ⟨r, hr, h⟩
    cases r <;> cases h <;> first | rfl | exact absurd rfl hr

/-- The tokens a simple statement cannot start with in these relations.  Mutants: `simpleHead` also
excludes `(`, `[`, `returns` or Boolean literals. -/
theorem simpleHead_false_iff (t : Tok) : simpleHead t = false ↔
    t ∈ [.kw .if_, .kw .for_, .kw .while_, .kw .do_, .kw .continue_, .kw .break_, .kw .try_,
      .kw .return_, .kw .emit, .kw .assembly, .kw .unchecked, .kw .else_, .kw .catch_,
      .punct .lbrace, .punct .rbrace, .punct .semi, .ident "revert"] := by
  cases t with
  | kw k => cases k <;> simp [simpleHead]
  | punct p => cases p <;> simp [simpleHead]
  | ident x => simp [simpleHead]
  | _ => simp [simpleHead]

/-- After `revert`, only an identifier selects the `revert` statement.  Mutants: `revertExprNext`
refuses the empty list or a semicolon. -/
theorem revertExprNext_false_iff (ts : List Tok) :
    revertExprNext ts = false ↔ ∃ x rest, ts = .ident x :: rest := by
  constructor
  · intro h
    unfold revertExprNext at h
    split at h
    · exact ⟨_, _, rfl⟩
    · cases h
  · rintro ⟨_, _, rfl⟩
    rfl

/-! ## The fixture inventory -/

/-- A checked fixture is accepted exactly when its source parses, and then its profile and
its constructor observations are those of the parsed tree.  Mutants: `statementFixtureCheck`
ignores `accepts` or `profile`. -/
theorem statementFixtureCheck_sound {c : StatementFixture} (h : statementFixtureCheck c = true) :
    (c.accepts = true ↔ ∃ u, parse (ascii c.source) = .ok u) ∧
    ∀ u, parse (ascii c.source) = .ok u →
      (g0Rejections u).isEmpty = c.profile ∧ ∀ ctor ∈ c.required, ctor ∈ fixtureBodyCtors u := by
  unfold statementFixtureCheck at h
  cases hp : parse (ascii c.source) with
  | error e =>
    simp only [hp, Bool.not_eq_true'] at h
    simp [h]
  | ok u =>
    simp only [hp, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at h
    refine ⟨⟨fun _ => ⟨u, rfl⟩, fun _ => h.1.1⟩, fun v hv => ?_⟩
    cases hv
    exact ⟨h.1.2, h.2⟩

/-- Every statement and item constructor must be observed in some fixture.  Mutants:
`requiredStatementCtors` drops `blockStmt` or `uncheckedItem`. -/
theorem statement_ctors_required {k : SCtx} :
    (∀ s : Syn (.stmt k), s.ctor ∈ requiredStatementCtors) ∧
    ∀ x : Syn (.item k), x.ctor ∈ requiredStatementCtors := by
  constructor
  · intro s
    cases s <;> exact List.contains_iff_mem.mp rfl
  · intro x
    cases x <;> exact List.contains_iff_mem.mp rfl

/-- info: 'Solidity.Examples.MutationKills.StatementGrammar.boolean_statements_atoms' depends on axioms: [propext] -/
#guard_msgs in #print axioms boolean_statements_atoms
/-- info: 'Solidity.Examples.MutationKills.StatementGrammar.boolean_try_atoms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms boolean_try_atoms
/-- info: 'Solidity.Examples.MutationKills.StatementGrammar.for_header_atoms' depends on axioms: [propext] -/
#guard_msgs in #print axioms for_header_atoms
/-- info: 'Solidity.Examples.MutationKills.StatementGrammar.emit_atoms' depends on axioms: [propext] -/
#guard_msgs in #print axioms emit_atoms
/-- info: 'Solidity.Examples.MutationKills.StatementGrammar.assembly_atoms' depends on axioms: [propext] -/
#guard_msgs in #print axioms assembly_atoms
/-- info: 'Solidity.Examples.MutationKills.StatementGrammar.nested_budgets' does not depend on any axioms -/
#guard_msgs in #print axioms nested_budgets
/-- info: 'Solidity.Examples.MutationKills.StatementGrammar.catches_budget' depends on axioms: [propext] -/
#guard_msgs in #print axioms catches_budget
/-- info: 'Solidity.Examples.MutationKills.StatementGrammar.semiRoot_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms semiRoot_iff
/-- info: 'Solidity.Examples.MutationKills.StatementGrammar.semiSuffix_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms semiSuffix_none
/-- info: 'Solidity.Examples.MutationKills.StatementGrammar.boundaryToken_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms boundaryToken_iff
/-- info: 'Solidity.Examples.MutationKills.StatementGrammar.hardStatementToken_iff' does not depend on any axioms -/
#guard_msgs in #print axioms hardStatementToken_iff
/-- info: 'Solidity.Examples.MutationKills.StatementGrammar.simpleHead_false_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms simpleHead_false_iff
/-- info: 'Solidity.Examples.MutationKills.StatementGrammar.revertExprNext_false_iff' does not depend on any axioms -/
#guard_msgs in #print axioms revertExprNext_false_iff
/-- info: 'Solidity.Examples.MutationKills.StatementGrammar.statementFixtureCheck_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms statementFixtureCheck_sound
/-- info: 'Solidity.Examples.MutationKills.StatementGrammar.statement_ctors_required' depends on axioms: [propext] -/
#guard_msgs in #print axioms statement_ctors_required

end Solidity.Examples.MutationKills.StatementGrammar
