import Solidity.Correctness.Lowering.Total.Decode

/-!
# Lexical scopes for the full-domain decoder (H2010/H3765)

Additive prerequisite of `Solidity.Goals.lowerLoopsCorrect`. Reuse the landed
spelling, then retain a block around direct declarations in control bodies.
This is a syntax interface, not a semantic adapter or an execution-horizon law.
Raw syntax still erases source braces and empty-else presence; this pass cannot
recover their provenance. The frozen decoder and its coverage remain unchanged.
-/
namespace Solidity.Correctness.Lowering.Total.Decode.LexicalScope
open Source (Syn SCtx)

/-- A direct declaration needs a lexical block when used as a control body. -/
def enclose {k : SCtx} (s : Syn (.stmt k)) : Syn (.stmt k) :=
  if s.isDecl then .blockStmt (.block (.cons (.stmtItem s) .nil)) else s

/-- Enclosure changes neither the declaration nor its initializer. -/
theorem enclose_decl {k : SCtx} (d : Syn .varDecl) (e : Syn (.opt .expr)) :
    enclose (k := k) (.simpleStmt (.declVar d e)) =
      .blockStmt (.block (.cons (.stmtItem (.simpleStmt (.declVar d e))) .nil)) := rfl

/-- Ordinary statements retain their spelling exactly. -/
theorem enclose_of_not_decl {k : SCtx} (s : Syn (.stmt k)) (h : s.isDecl = false) :
    enclose s = s := by simp only [enclose, h, Bool.false_eq_true, ↓reduceIte]

/-- Every control body produced by enclosure satisfies inference's scope guard. -/
theorem enclose_not_decl {k : SCtx} (s : Syn (.stmt k)) : (enclose s).isDecl = false := by
  cases h : s.isDecl with
  | false => simp only [enclose, h, Bool.false_eq_true, ↓reduceIte]
  | true => simp only [enclose, h, ↓reduceIte]; rfl

/-- A retained scope is never enclosed twice. -/
theorem enclose_idem {k : SCtx} (s : Syn (.stmt k)) : enclose (enclose s) = enclose s :=
  enclose_of_not_decl _ (enclose_not_decl s)

/-- One structural traversal of Source syntax. Expressions and simple statements are
leaves; list/block/item wrappers only guide traversal to nested control bodies. -/
private def retain : {c : Source.Cat} → Syn c → Syn c
  | _, .blockStmt b => .blockStmt (retain b)
  | _, .block b => .block (retain b)
  | _, .stmtItem s => .stmtItem (retain s)
  | _, .uncheckedItem b => .uncheckedItem (retain b)
  | _, .cons a rest => .cons (retain a) (retain rest)
  | _, .ifStmt c s .none => .ifStmt c (enclose (retain s)) .none
  | _, .ifStmt c s (.some t) => .ifStmt c (enclose (retain s)) (.some (enclose (retain t)))
  | _, .whileStmt c s => .whileStmt c (enclose (retain s))
  | _, .doWhile s c => .doWhile (enclose (retain s)) c
  | _, .forStmt i c p s => .forStmt i c p (enclose (retain s))
  | _, s => s
termination_by structural _ s => s

/-- Retain declaration scopes without rewriting expressions or simple statements.
Unsupported statements stay exact; in particular this is not a new `try` decoder. -/
abbrev stmt {k : SCtx} (s : Syn (.stmt k)) : Syn (.stmt k) := retain s

/-- Traverse ordinary blocks and unchecked items with their original context indices. -/
abbrev items {k : SCtx} (b : Syn (.list (.item k))) : Syn (.list (.item k)) := retain b

/-- The pass leaves the test expression and the optional-else association exact. -/
theorem stmt_if {k : SCtx} (c : Syn .expr) (s t : Syn (.stmt k)) :
    stmt (.ifStmt c s (.some t)) =
      .ifStmt c (enclose (stmt s)) (.some (enclose (stmt t))) := rfl

/-- While bodies acquire a scope; the guard and loop/unchecked indices are unchanged. -/
theorem stmt_while {l u : Bool} (c : Syn .expr) (s : Syn (.stmt ⟨true, u⟩)) :
    stmt (k := ⟨l, u⟩) (.whileStmt c s) = .whileStmt c (enclose (stmt s)) := rfl

/-- Do-while keeps its post-test in precisely the same position. -/
theorem stmt_doWhile {l u : Bool} (s : Syn (.stmt ⟨true, u⟩)) (c : Syn .expr) :
    stmt (k := ⟨l, u⟩) (.doWhile s c) = .doWhile (enclose (stmt s)) c := rfl

/-- Initializers, updates, and optional guards are shared verbatim. -/
theorem stmt_for {l u : Bool} (i : Syn (.opt .simple)) (c p : Syn (.opt .expr))
    (s : Syn (.stmt ⟨true, u⟩)) :
    stmt (k := ⟨l, u⟩) (.forStmt i c p s) = .forStmt i c p (enclose (stmt s)) := rfl

/-- Enclosing an already retained body leaves nothing further to retain. -/
private theorem retain_enclose {k : SCtx} {s : Syn (.stmt k)} (h : retain s = s) :
    retain (enclose s) = enclose s := by
  cases hd : s.isDecl with
  | false => rw [enclose_of_not_decl _ hd, h]
  | true =>
      simp only [enclose, hd, ↓reduceIte]
      change Syn.blockStmt (.block (.cons (.stmtItem (retain s)) .nil)) = _
      rw [h]

/-- Induction motive for the `else` arm, which `retain` reaches through `some`. -/
private def RetainedArm : {c : Source.Cat} → Syn c → Prop
  | _, .some t => retain (retain t) = retain t
  | _, _ => True

private theorem retain_idem_arm {c : Source.Cat} (s : Syn c) :
    retain (retain s) = retain s ∧ RetainedArm s := by
  induction s with
  | some t ih => exact ⟨rfl, ih.1⟩
  | ifStmt c s t ihc ihs iht =>
      cases t with
      | none => exact ⟨by simp only [retain, retain_enclose ihs.1, enclose_idem], trivial⟩
      | some t =>
          have ht : retain (retain t) = retain t := iht.2
          exact ⟨by simp only [retain, retain_enclose ihs.1, enclose_idem, retain_enclose ht, enclose_idem], trivial⟩
  | whileStmt c s ihc ihs => exact ⟨by simp only [retain, retain_enclose ihs.1, enclose_idem], trivial⟩
  | doWhile s c ihs ihc => exact ⟨by simp only [retain, retain_enclose ihs.1, enclose_idem], trivial⟩
  | forStmt i c p s ihi ihc ihp ihs =>
      exact ⟨by simp only [retain, retain_enclose ihs.1, enclose_idem], trivial⟩
  | blockStmt b ih => exact ⟨by simp only [retain, ih.1], trivial⟩
  | block b ih => exact ⟨by simp only [retain, ih.1], trivial⟩
  | stmtItem s ih => exact ⟨by simp only [retain, ih.1], trivial⟩
  | uncheckedItem b ih => exact ⟨by simp only [retain, ih.1], trivial⟩
  | cons a rest iha ihr => exact ⟨by simp only [retain, iha.1, ihr.1], trivial⟩
  | _ => exact ⟨rfl, trivial⟩

private theorem retain_idem {c : Source.Cat} (s : Syn c) : retain (retain s) = retain s :=
  (retain_idem_arm s).1

/-- The pass is idempotent: one traversal already retains every necessary scope. -/
theorem stmt_idem {k : SCtx} (s : Syn (.stmt k)) : stmt (stmt s) = stmt s := retain_idem s

/-- Block-level idempotence, through ordinary and unchecked items. -/
theorem items_idem {k : SCtx} (b : Syn (.list (.item k))) : items (items b) = items b :=
  retain_idem b

/-- Inference's scope guard at every nesting depth: no `if` arm and no loop body below
is a direct declaration. Statements outside the traversal carry no obligation. -/
def guarded : {c : Source.Cat} → Syn c → Bool
  | _, .blockStmt b => guarded b
  | _, .block b => guarded b
  | _, .stmtItem s => guarded s
  | _, .uncheckedItem b => guarded b
  | _, .cons a rest => guarded a && guarded rest
  | _, .ifStmt _ s .none => !s.isDecl && guarded s
  | _, .ifStmt _ s (.some t) => (!s.isDecl && guarded s) && (!t.isDecl && guarded t)
  | _, .whileStmt _ s => !s.isDecl && guarded s
  | _, .doWhile s _ => !s.isDecl && guarded s
  | _, .forStmt _ _ _ s => !s.isDecl && guarded s
  | _, _ => true
termination_by structural _ s => s

private theorem guarded_enclose {k : SCtx} {s : Syn (.stmt k)} (h : guarded s = true) :
    (!(enclose s).isDecl && guarded (enclose s)) = true := by
  rw [enclose_not_decl]
  cases hd : s.isDecl with
  | false => rw [enclose_of_not_decl _ hd, h]; rfl
  | true =>
      simp only [enclose, hd, ↓reduceIte]
      change (!false && (guarded s && true)) = true
      rw [h]; rfl

private def GuardedArm : {c : Source.Cat} → Syn c → Prop
  | _, .some t => guarded (retain t) = true
  | _, _ => True

private theorem guarded_retain_arm {c : Source.Cat} (s : Syn c) :
    guarded (retain s) = true ∧ GuardedArm s := by
  induction s with
  | some t ih => exact ⟨rfl, ih.1⟩
  | ifStmt c s t ihc ihs iht =>
      cases t with
      | none => exact ⟨by simp only [retain, guarded, guarded_enclose ihs.1], trivial⟩
      | some t =>
          have ht : guarded (retain t) = true := iht.2
          exact ⟨by simp only [retain, guarded, guarded_enclose ihs.1, guarded_enclose ht,
            Bool.and_self], trivial⟩
  | whileStmt c s ihc ihs => exact ⟨by simp only [retain, guarded, guarded_enclose ihs.1], trivial⟩
  | doWhile s c ihs ihc => exact ⟨by simp only [retain, guarded, guarded_enclose ihs.1], trivial⟩
  | forStmt i c p s ihi ihc ihp ihs =>
      exact ⟨by simp only [retain, guarded, guarded_enclose ihs.1], trivial⟩
  | blockStmt b ih => exact ⟨by simp only [retain, guarded, ih.1], trivial⟩
  | block b ih => exact ⟨by simp only [retain, guarded, ih.1], trivial⟩
  | stmtItem s ih => exact ⟨by simp only [retain, guarded, ih.1], trivial⟩
  | uncheckedItem b ih => exact ⟨by simp only [retain, guarded, ih.1], trivial⟩
  | cons a rest iha ihr => exact ⟨by simp only [retain, guarded, iha.1, ihr.1, Bool.and_self], trivial⟩
  | _ => exact ⟨rfl, trivial⟩

/-- After the pass every `if` arm and loop body, at any depth under blocks and unchecked
items, satisfies the scope guard. `try` and assembly are outside the traversal. -/
theorem stmt_guarded {k : SCtx} (s : Syn (.stmt k)) : guarded (stmt s) = true :=
  (guarded_retain_arm s).1

/-- The block-level form of the global scope guard. -/
theorem items_guarded {k : SCtx} (b : Syn (.list (.item k))) : guarded (items b) = true :=
  (guarded_retain_arm b).1

/-- The additive raw interface shares all of the landed statement spelling. -/
def spellStmt (k : SCtx) (s : RawStmt) : Option (Syn (.stmt k)) :=
  (Decode.stmt k s).map stmt

/-- The additive block interface also traverses nested unchecked items. -/
def spellItems (k : SCtx) (ss : List RawStmt) : Option (Syn (.list (.item k))) :=
  (Decode.items k ss).map items

mutual
/-- Any already typed statement is a fixed point: no successful old spelling changes. -/
theorem stmt_fixed {C : Source.Ctx} : ∀ {k : SCtx} {L L' : List (String × Source.STy)}
    {s : Syn (.stmt k)}, Source.StmtD C L s L' → stmt s = s
  | _, _, _, _, .block db => by
      change Syn.blockStmt (.block (items _)) = _
      rw [items_fixed db]
  | _, _, _, _, .ifThen dc hd ds => by
      change Syn.ifStmt _ (enclose (stmt _)) .none = _
      rw [stmt_fixed ds, enclose_of_not_decl _ hd]
  | _, _, _, _, .ifElse dc hd ht ds dt => by
      change Syn.ifStmt _ (enclose (stmt _)) (.some (enclose (stmt _))) = _
      rw [stmt_fixed ds, stmt_fixed dt, enclose_of_not_decl _ hd, enclose_of_not_decl _ ht]
  | _, _, _, _, .whileLoop dc hd ds => by
      change Syn.whileStmt _ (enclose (stmt _)) = _
      rw [stmt_fixed ds, enclose_of_not_decl _ hd]
  | _, _, _, _, .doWhile hd ds dc => by
      change Syn.doWhile (enclose (stmt _)) _ = _
      rw [stmt_fixed ds, enclose_of_not_decl _ hd]
  | _, _, _, _, .forLoop dc dp hd ds => by
      change Syn.forStmt .none _ _ (enclose (stmt _)) = _
      rw [stmt_fixed ds, enclose_of_not_decl _ hd]
  | _, _, _, _, .forInit di dc dp hd ds => by
      change Syn.forStmt (.some _) _ _ (enclose (stmt _)) = _
      rw [stmt_fixed ds, enclose_of_not_decl _ hd]
  | _, _, _, _, .expr .. => rfl
  | _, _, _, _, .placeholder .. => rfl
  | _, _, _, _, .declVar .. => rfl
  | _, _, _, _, .declTuple .. => rfl
  | _, _, _, _, .declInit .. => rfl
  | _, _, _, _, .brk .. => rfl
  | _, _, _, _, .cont .. => rfl
  | _, _, _, _, .ret .. => rfl
  | _, _, _, _, .retVal .. => rfl
  | _, _, _, _, .retTuple .. => rfl
  | _, _, _, _, .emit .. => rfl
  | _, _, _, _, .revertError .. => rfl
  | _, _, _, _, .tryCall .. => rfl
  | _, _, _, _, .tryLibrary .. => rfl
  | _, _, _, _, .rethrow .. => rfl
/-- Fixed-point law includes declarations in ordinary blocks and unchecked items. -/
theorem items_fixed {C : Source.Ctx} : ∀ {k : SCtx} {L L' : List (String × Source.STy)}
    {b : Syn (.list (.item k))}, Source.ItemsD C L b L' → items b = b
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .stmt ds dr => by
      change Syn.cons (.stmtItem (stmt _)) (items _) = _
      rw [stmt_fixed ds, items_fixed dr]
  | _, _, _, _, .unchecked db dr => by
      change Syn.cons (.uncheckedItem (.block (items _))) (items _) = _
      rw [items_fixed db, items_fixed dr]

end

/-- Successful old inference retains its exact syntax, hence its exact inference result
at every inference fuel (and at the default syntactic budget). -/
theorem infer_success_fixed {C : Source.Ctx} {k : SCtx} {L : List (String × Source.STy)}
    {s : Syn (.stmt k)} {n : Nat} {d : Source.StmtInferred C L s}
    (_h : Source.StmtD.inferN n C L s = some d) : stmt s = s :=
  stmt_fixed d.2

/-- Block spelling of any old successful decode remains exact. -/
theorem items_infer_success_fixed {C : Source.Ctx} {k : SCtx}
    {L : List (String × Source.STy)} {b : Syn (.list (.item k))}
    {n : Nat} {d : (L' : List (String × Source.STy)) × Source.ItemsD C L b L'}
    (_h : Source.ItemsD.inferN n C L b = some d) : items b = b :=
  items_fixed d.2

/-- A previously successful raw block keeps its exact spelling, not just its acceptance. -/
theorem spellItems_preserved (k : SCtx) (ss : List RawStmt)
    {C : Source.Ctx} {L L' : List (String × Source.STy)}
    {b : Syn (.list (.item k))} (hb : Decode.items k ss = some b)
    (d : Source.ItemsD C L b L') : spellItems k ss = some b := by
  simp only [spellItems, hb, Option.map_some, items_fixed d]

/-- The analogous exact preservation law for the statement entry point. -/
theorem spellStmt_preserved (k : SCtx) (s : RawStmt)
    {C : Source.Ctx} {L L' : List (String × Source.STy)}
    {b : Syn (.stmt k)} (hb : Decode.stmt k s = some b)
    (d : Source.StmtD C L b L') : spellStmt k s = some b := by
  simp only [spellStmt, hb, Option.map_some, stmt_fixed d]

/-- A new block is a lexical boundary: the declaration's extended locals stay inside. -/
def scopedDerivation {C : Source.Ctx} {k : SCtx} {L L' : List (String × Source.STy)}
    {s : Syn (.stmt k)} (d : Source.StmtD C L s L') :
    Source.StmtD C L (.blockStmt (.block (.cons (.stmtItem s) .nil))) L :=
  .block (.stmt d .nil)

/-- Scope boundary for any typed body: a declaration is typed inside its retained block
and its binding stays there; every other body keeps its own derivation. -/
def encloseDerivation {C : Source.Ctx} {k : SCtx} {L L' : List (String × Source.STy)}
    {s : Syn (.stmt k)} (d : Source.StmtD C L s L') :
    (L₂ : List (String × Source.STy)) × Source.StmtD C L (enclose s) L₂ :=
  if h : s.isDecl = false then ⟨L', (enclose_of_not_decl s h).symm ▸ d⟩
  else ⟨L, (show enclose s = .blockStmt (.block (.cons (.stmtItem s) .nil)) by
    simp only [enclose, eq_true_of_ne_false h, ↓reduceIte]) ▸ scopedDerivation d⟩

/-- A declaration body exposes exactly the outer locals after enclosure. -/
theorem encloseDerivation_decl_locals {C : Source.Ctx} {k : SCtx}
    {L L' : List (String × Source.STy)} {s : Syn (.stmt k)} (d : Source.StmtD C L s L')
    (h : s.isDecl = true) : (encloseDerivation d).1 = L := by
  simp only [encloseDerivation, h, Bool.true_eq_false, ↓reduceDIte]

/-- A `while` over any typed body, declarations included, is typed after enclosure. -/
def whileDerivation {C : Source.Ctx} {l u : Bool} {L L' : List (String × Source.STy)}
    {c : Syn .expr} {s : Syn (.stmt ⟨true, u⟩)} (dc : Source.Typed (C.at L) c .bool)
    (d : Source.StmtD C L s L') :
    Source.StmtD C (k := ⟨l, u⟩) L (.whileStmt c (enclose s)) L :=
  .whileLoop dc (enclose_not_decl s) (encloseDerivation d).2

/-- The same law for a `do`-`while` body; the post-test is typed in the outer locals. -/
def doWhileDerivation {C : Source.Ctx} {l u : Bool} {L L' : List (String × Source.STy)}
    {c : Syn .expr} {s : Syn (.stmt ⟨true, u⟩)} (d : Source.StmtD C L s L')
    (dc : Source.Typed (C.at L) c .bool) :
    Source.StmtD C (k := ⟨l, u⟩) L (.doWhile (enclose s) c) L :=
  .doWhile (enclose_not_decl s) (encloseDerivation d).2 dc

/-- An `if` without `else` over any typed arm. -/
def ifThenDerivation {C : Source.Ctx} {k : SCtx} {L L' : List (String × Source.STy)}
    {c : Syn .expr} {s : Syn (.stmt k)} (dc : Source.Typed (C.at L) c .bool)
    (d : Source.StmtD C L s L') : Source.StmtD C L (.ifStmt c (enclose s) .none) L :=
  .ifThen dc (enclose_not_decl s) (encloseDerivation d).2

/-- Both arms of an `if`-`else` are scoped independently. -/
def ifElseDerivation {C : Source.Ctx} {k : SCtx} {L L₁ L₂ : List (String × Source.STy)}
    {c : Syn .expr} {s t : Syn (.stmt k)} (dc : Source.Typed (C.at L) c .bool)
    (ds : Source.StmtD C L s L₁) (dt : Source.StmtD C L t L₂) :
    Source.StmtD C L (.ifStmt c (enclose s) (.some (enclose t))) L :=
  .ifElse dc (enclose_not_decl s) (enclose_not_decl t) (encloseDerivation ds).2
    (encloseDerivation dt).2

/-- A `for` without initializer: guard and update keep their outer-local typing. -/
def forLoopDerivation {C : Source.Ctx} {l u : Bool} {L L' : List (String × Source.STy)}
    {c p : Syn (.opt .expr)} {s : Syn (.stmt ⟨true, u⟩)} (dc : Source.OptCond (C.at L) c)
    (dp : Source.OptExpr (C.at L) p) (d : Source.StmtD C L s L') :
    Source.StmtD C (k := ⟨l, u⟩) L (.forStmt .none c p (enclose s)) L :=
  .forLoop dc dp (enclose_not_decl s) (encloseDerivation d).2

/-- A `for` with initializer: the body is scoped inside the initializer's locals,
which the guard and the update still see. -/
def forInitDerivation {C : Source.Ctx} {l u : Bool} {L L₁ L₂ : List (String × Source.STy)}
    {i : Syn .simple} {c p : Syn (.opt .expr)} {s : Syn (.stmt ⟨true, u⟩)}
    (di : Source.StmtD C (k := ⟨true, u⟩) L (.simpleStmt i) L₁)
    (dc : Source.OptCond (C.at L₁) c) (dp : Source.OptExpr (C.at L₁) p)
    (d : Source.StmtD C L₁ s L₂) :
    Source.StmtD C (k := ⟨l, u⟩) L (.forStmt (.some i) c p (enclose s)) L :=
  .forInit di dc dp (enclose_not_decl s) (encloseDerivation d).2

/-- Exact inference preservation, including its proof-valued result, at every old fuel.
The equality is heterogeneous only because inference is indexed by the input syntax. -/
theorem infer_preserved {C : Source.Ctx} {k : SCtx} {L L' : List (String × Source.STy)}
    {s : Syn (.stmt k)} (d : Source.StmtD C L s L') (n : Nat) :
    HEq (Source.StmtD.inferN n C L (stmt s)) (Source.StmtD.inferN n C L s) := by
  rw [stmt_fixed d]

/-- Exact preservation at the old default inference budget, too. -/
theorem infer_default_preserved {C : Source.Ctx} {k : SCtx}
    {L L' : List (String × Source.STy)} {s : Syn (.stmt k)} (d : Source.StmtD C L s L') :
    HEq (Source.StmtD.infer C L (stmt s)) (Source.StmtD.infer C L s) := by
  rw [stmt_fixed d]

/-- Blocks consume additional *inference* fuel. This is not a statement about execution
horizons: it merely unfolds the unchanged inference algorithm at a lexical boundary. -/
theorem scoped_infer {C : Source.Ctx} {k : SCtx} {L : List (String × Source.STy)}
    {s : Syn (.stmt k)} {n : Nat} {d : Source.StmtInferred C L s}
    (h : Source.StmtD.inferN (n + 1) C L s = some d) :
    Source.StmtD.inferN (n + 3) C L (.blockStmt (.block (.cons (.stmtItem s) .nil))) =
      some ⟨L, scopedDerivation d.2⟩ := by
  unfold Source.StmtD.inferN
  unfold Source.ItemsD.inferN
  rcases k with ⟨l, u⟩
  cases l <;> cases u <;> dsimp only <;> rw [h] <;> rfl

/-- H3765: enclosure is noninjective on declaration bodies.
The two distinct Source trees have exactly the same enclosed body; this law
does not assert a Source-to-Raw erasure relation or a semantic mismatch. -/
theorem brace_provenance_obstruction {k : SCtx} (d : Syn .varDecl)
    (e : Syn (.opt .expr)) :
    let s : Syn (.stmt k) := .simpleStmt (.declVar d e)
    let b : Syn (.stmt k) := .blockStmt (.block (.cons (.stmtItem s) .nil))
    s ≠ b ∧ enclose s = enclose b := by
  constructor
  · intro h
    cases h
  · rfl

/-- H3765: the landed decoder has no empty-else presence bit. This equation records
its precise choice rather than claiming that a missing branch was reconstructed. -/
theorem empty_else_choice (k : SCtx) (c : RawExpr) (ss : List RawStmt)
    (c' : Syn .expr) (b : Syn (.list (.item k)))
    (hc : Decode.expr c = some c') (hb : Decode.items k ss = some b) :
    spellStmt k (.ite c ss []) = some (.ifStmt c' (enclose (stmt (Decode.unbrace b))) .none) := by
  unfold spellStmt
  change (do
    let c ← Decode.expr c
    let b ← Decode.items k ss
    pure (Syn.ifStmt c (Decode.unbrace b) .none)).map stmt = _
  rw [hc, hb]
  rfl

end Solidity.Correctness.Lowering.Total.Decode.LexicalScope
