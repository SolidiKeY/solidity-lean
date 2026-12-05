import Solidity.Correctness.Lowering.Total.Decode.WithExpr

/-!
# Full-domain decoding: checked and unchecked arithmetic (additive)

The model writes wrapping per operator (`addW` …) and reads the scope flag
`ElabScope.unchecked` for signed `-` and `/`; Source writes it per block. This
component reads a request's scope and its `unchecked`/`checked` statements
into Source positions. The frozen decoder is unchanged and is recovered on
every request it decodes (`decode_withExpr`, `decode_frozen`).

A raw position is read in one of four modes (`Mode`); the frozen reading is
tried first where it is faithful. Refused, not guessed (`none` is a gap):
* checked and wrapping operators together under an unchecked caller scope
  (Source has no checked position inside `unchecked`);
* `ignoringOverflow`, whose guard assumes the run away as no Source statement does.
That a `some` means what the model gives the same request is not shown here.
-/
namespace Solidity.Correctness.Lowering.Total.Decode.Checkedness

open Source (Syn SCtx)

/-- How the arithmetic at a raw position is read. -/
inductive Mode where
  /-- Checked scope, checked Source position: the frozen reading. -/
  | plain
  /-- Inside a raw `unchecked`: the model rewrites `+ - * **` to wrap first. -/
  | wrap
  /-- Unchecked scope, in its Source `unchecked` block: only wrapping forms. -/
  | scoped
  /-- Unchecked scope, checked Source position: no wrapping form, `-` or `/`. -/
  | guarded
  deriving DecidableEq, Repr

/-- The checked operator a wrapping form is written as inside `unchecked`. -/
def unwrap : BinOp → BinOp
  | .addW => .add | .subW => .sub | .mulW => .mul | .powW => .pow | op => op

/-- The operator table of a mode: the Source-side operator, or a refusal. -/
def Mode.arith : Mode → BinOp → Option BinOp
  | .plain, op => some op
  | .wrap, op => some (unwrap op)
  | .scoped, .add | .scoped, .sub | .scoped, .mul | .scoped, .pow => none
  | .scoped, op => some (unwrap op)
  | .guarded, .addW | .guarded, .subW | .guarded, .mulW | .guarded, .powW
  | .guarded, .div => none
  | .guarded, op => some op

/-- Whether `++`/`--` may be spelled: checked in the model, so not inside the
caller scope's `unchecked` block. -/
def Mode.bumps (m : Mode) : Bool := m != .scoped

/-- Whether unary `-` may be spelled at the mode's Source position. -/
def Mode.negates (m : Mode) : Bool := m != .guarded

mutual
/-- A raw expression with the mode's operator table applied at every node. -/
def norm (m : Mode) : RawExpr → Option RawExpr
  | .binop op a b => do pure (.binop (← m.arith op) (← norm m a) (← norm m b))
  | .opAssign op l r => do pure (.opAssign (← m.arith op) (← norm m l) (← norm m r))
  | .incDec op e => if m.bumps then (norm m e).map (.incDec op) else none
  | .unop .neg a => if m.negates then (norm m a).map (.unop .neg) else none
  | .unop op a => (norm m a).map (.unop op)
  | .field e f => (norm m e).map (.field · f)
  | .index e k => do pure (.index (← norm m e) (← norm m k))
  | .ternary c a b => do pure (.ternary (← norm m c) (← norm m a) (← norm m b))
  | .newArr U n => (norm m n).map (.newArr U)
  | .call f args => (norms m args).map (.call f)
  | .modular op a b k => do pure (.modular op (← norm m a) (← norm m b) (← norm m k))
  | .named f ns args => (norms m args).map (.named f ns)
  | .tuple es => (norms m es).map .tuple
  | .assign l r => do pure (.assign (← norm m l) (← norm m r))
  | e => some e
/-- `norm` on a list, in order. -/
def norms (m : Mode) : List RawExpr → Option (List RawExpr)
  | [] => some []
  | e :: es => do pure ((← norm m e) :: (← norms m es))
end

/-- The statement head under a mode: a compound assignment's operator. -/
def head (m : Mode) : RawStmt → Option RawStmt
  | .opAssign op l r => (m.arith op).map (.opAssign · l r)
  | s => some s

/-- `head` on a `for` initializer or update, which has at most one statement. -/
def heads (m : Mode) : List RawStmt → Option (List RawStmt)
  | [s] => (head m s).map fun s => [s]
  | ss => some ss

/-- How the leaves of a statement are read: its expressions, its head, and
the statements of a `for` header. -/
structure Reading where
  expr : RawExpr → Option (Syn .expr)
  hd : RawStmt → Option RawStmt
  hds : List RawStmt → Option (List RawStmt)

variable (T : Tables) (spell : RawExpr → Option (Syn .expr))

/-- The frozen reading: the supplied spelling, statements as written. -/
def Reading.frozen : Reading := ⟨spell, some, some⟩

/-- A mode's own reading: its operator table, then the supplied spelling. -/
def Reading.ofMode (m : Mode) : Reading :=
  ⟨fun e => (norm m e).bind spell, head m, heads m⟩

/-- Read a leaf in a mode. Inside a raw `unchecked`, where every operator
wraps, the frozen reading is kept where it succeeds and the wrapping forms are
read otherwise. Under an unchecked caller scope only the mode's table is used. -/
def Mode.read {α : Type} (m : Mode) (f : Reading → Option α) : Option α :=
  match m with
  | .plain => f (.frozen spell)
  | .wrap => (f (.frozen spell)).or (f (.ofMode spell .wrap))
  | m => f (.ofMode spell m)

/-- A raw `unchecked` block as an item: an `unchecked` block at a checked
Source position, a plain block where the position already wraps. -/
def region : (k : SCtx) → Syn (.list (.item ⟨k.loop, true⟩)) → Syn (.item k)
  | ⟨_, false⟩, b => .uncheckedItem (.block b)
  | ⟨_, true⟩, b => .stmtItem (.blockStmt (.block b))

/-- Whether an explicit `checked { … }` region may stand at the mode's
position: not inside a raw `unchecked`, where the model refuses it. -/
def Mode.regions (m : Mode) : Bool := m != .wrap

mutual
/-- Statements in a mode: the frozen traversal with its leaves read by
`Mode.read`, and a `checked { … }` region as a block of the same mode. An
`ignoringOverflow` region is not read. -/
def stmt (m : Mode) (k : SCtx) : RawStmt → Option (Syn (.stmt k))
  | .ite c thn els => do
      let c ← m.read spell (·.expr c)
      let thn ← items m k thn
      match els with
      | [] => pure (.ifStmt c (unbrace thn) .none)
      | e :: els => pure (.ifStmt c (unbrace thn) (.some (unbrace (← items m k (e :: els)))))
  | .ret none => some (.returnStmt .none)
  | .ret (some e) => (m.read spell (·.expr e)).map fun e => .returnStmt (.some e)
  | .block b => (items m k b).map fun b => .blockStmt (.block b)
  | .checked .checking b =>
      if m.regions then (items m k b).map fun b => .blockStmt (.block b) else none
  | .whileLoop _ c b | .loop _ c b => do
      pure (.whileStmt (← m.read spell (·.expr c)) (unbrace (← items m ⟨true, k.unchecked⟩ b)))
  | .doWhile _ b c => do
      pure (.doWhile (unbrace (← items m ⟨true, k.unchecked⟩ b)) (← m.read spell (·.expr c)))
  | .forLoop _ init c upd b => do
      let init ← m.read spell fun R => (R.hds init).bind (Tables.WithExpr.initializer T R.expr)
      let c ← match c with
        | none => pure .none
        | some c => (m.read spell (·.expr c)).map Syn.some
      let upd ← m.read spell fun R => (R.hds upd).bind (Tables.WithExpr.update R.expr)
      pure (.forStmt init c upd (unbrace (← items m ⟨true, k.unchecked⟩ b)))
  | .brk => jump true k
  | .cont => jump false k
  | s => (m.read spell fun R => (R.hd s).bind (Tables.WithExpr.simple T R.expr)).map .simpleStmt
/-- The items of a block in a mode. A raw `unchecked` block is read in `wrap`
mode at a wrapping Source position (`region`). -/
def items (m : Mode) (k : SCtx) : List RawStmt → Option (Syn (.list (.item k)))
  | [] => some .nil
  | .unchecked b :: rest => do
      pure (.cons (region k (← items .wrap ⟨k.loop, true⟩ b)) (← items m k rest))
  | s :: rest => do pure (.cons (.stmtItem (← stmt m k s)) (← items m k rest))
end

/-- **The body of a request under its scope.** A checked scope reads the
statements as the frozen decoder does. An unchecked scope reads them at a
checked position when nothing in them depends on the scope, and otherwise as
one Source `unchecked` block. `ignoringOverflow` is not read. -/
def body (sc : ElabScope) (raw : List RawStmt) : Option (Syn (.list (.item .body))) :=
  if sc.overflow = some .ignoring then none
  else if sc.unchecked then
    (items T spell .guarded .body raw).or
      ((items T spell .scoped ⟨false, true⟩ raw).map fun b =>
        .cons (.uncheckedItem (.block b)) .nil)
  else items T spell .plain .body raw

/-- The request guard without its two checkedness conjuncts. -/
def admitted (r : Request) : Bool := r.callee.isNone && r.input.returnSlots.isNone

/-- Context and local decoding and Source inference over a chosen body, as in
the frozen decoder. -/
def finish (r : Request) (b : Option (Syn (.list (.item .body)))) : Option SourceProgram := do
  let C ← T.context r
  let L ← T.locals r.input.before.locals.1
  let b ← b
  let ⟨L', d⟩ ← Source.ItemsD.infer C L b
  pure ⟨C.env, C.rets, C.inModifier, .body, Source.tysOf L, Source.tysOf L', d.toR⟩

/-- **The checkedness component.** The frozen request decoder with the scope
read by `body` instead of refused. -/
def decode (r : Request) : Option SourceProgram :=
  if admitted r then finish T r (body T spell r.input.scope r.input.raw) else none

/-! ## Definitional laws -/

theorem read_plain {α : Type} (f : Reading → Option α) :
    Mode.plain.read spell f = f (.frozen spell) := rfl

/-- A raw `unchecked` block is read in `wrap` mode, whatever the outer mode:
a Source `unchecked` block at a checked position, a plain block where the
position already wraps (Source does not nest `unchecked`). -/
theorem items_unchecked (m : Mode) (k : SCtx) (b rest : List RawStmt) :
    items T spell m k (.unchecked b :: rest) = (do
      pure (.cons (region k (← items T spell .wrap ⟨k.loop, true⟩ b))
        (← items T spell m k rest))) := by
  simp only [items]

/-- An explicit checked region stays in its mode: it is never read in `wrap`
mode, and inside a raw `unchecked` it is refused. -/
theorem stmt_checked (m : Mode) (k : SCtx) (b : List RawStmt) :
    stmt T spell m k (.checked .checking b) =
      if m.regions then (items T spell m k b).map fun b => .blockStmt (.block b) else none := by
  simp only [stmt]

theorem stmt_ignoring (m : Mode) (k : SCtx) (b : List RawStmt) :
    stmt T spell m k (.checked .ignoring b) = none := by
  cases m <;> simp [stmt, Mode.read, Reading.frozen, Reading.ofMode, head, Tables.WithExpr.simple]

theorem body_checked {sc : ElabScope} (raw : List RawStmt) (hu : sc.unchecked = false)
    (ho : sc.overflow ≠ some .ignoring) :
    body T spell sc raw = items T spell .plain .body raw := by
  simp only [body, if_neg ho, hu, Bool.false_eq_true, if_false]

/-- An unchecked caller scope: a checked position where nothing depends on
the scope, else one Source `unchecked` block read as written. -/
theorem body_unchecked {sc : ElabScope} (raw : List RawStmt) (hu : sc.unchecked = true)
    (ho : sc.overflow ≠ some .ignoring) :
    body T spell sc raw = (items T spell .guarded .body raw).or
      ((items T spell .scoped ⟨false, true⟩ raw).map fun b =>
        .cons (.uncheckedItem (.block b)) .nil) := by
  simp only [body, if_neg ho, hu, if_true]

theorem body_ignoring {sc : ElabScope} (raw : List RawStmt) (ho : sc.overflow = some .ignoring) :
    body T spell sc raw = none := by
  simp only [body, if_pos ho]

/-- The component keeps the callee and return-slot conjuncts of the frozen
guard; the parent composes their readers. -/
theorem decode_admitted {r : Request} {s : SourceProgram} (h : decode T spell r = some s) :
    r.callee = none ∧ r.input.returnSlots = none := by
  unfold decode at h
  split at h
  · simpa [admitted] using ‹admitted r = true›
  · cases h

/-! ## The frozen decoder is recovered -/

/-- The modes in which the frozen reading is tried first. -/
def Mode.keeps : Mode → Bool
  | .plain | .wrap => true
  | _ => false

theorem read_keeps {α : Type} {m : Mode} (hm : m.keeps = true) {f : Reading → Option α} {x : α}
    (h : f (.frozen spell) = some x) : m.read spell f = some x := by
  cases m <;> simp_all [Mode.keeps, Mode.read]

theorem expr_keeps {m : Mode} (hm : m.keeps = true) {e : RawExpr} {x : Syn .expr}
    (h : spell e = some x) : m.read spell (·.expr e) = some x :=
  read_keeps spell hm (f := (·.expr e)) h

theorem simple_keeps {m : Mode} (hm : m.keeps = true) {s : RawStmt} {y : Syn .simple}
    (h : Tables.WithExpr.simple T spell s = some y) :
    (m.read spell fun R => (R.hd s).bind (Tables.WithExpr.simple T R.expr)) = some y :=
  read_keeps spell hm (f := fun R => (R.hd s).bind (Tables.WithExpr.simple T R.expr)) h

/-- Split a successful chain of binds into its successful steps. -/
local macro "unbind" f:ident "at" h:ident : tactic => `(tactic|
  simp only [$f:ident, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Option.map_eq_some_iff] at $h:ident)

mutual
/-- In a mode that tries the frozen reading first, every statement the frozen
traversal spells is spelled the same. -/
theorem stmt_keeps : (k : SCtx) → (s : RawStmt) → ∀ (m : Mode), m.keeps = true →
    ∀ x, Tables.WithExpr.stmt T spell k s = some x → stmt T spell m k s = some x
  | k, .ite c thn [] => by
      intro m hm x h
      unbind Tables.WithExpr.stmt at h
      obtain ⟨c', hc, thn', ht, rfl⟩ := h
      simp [stmt, expr_keeps spell hm hc, items_keeps k thn m hm thn' ht]
  | k, .ite c thn (e :: els) => by
      intro m hm x h
      unbind Tables.WithExpr.stmt at h
      obtain ⟨c', hc, thn', ht, els', he, rfl⟩ := h
      simp [stmt, expr_keeps spell hm hc, items_keeps k thn m hm thn' ht,
        items_keeps k (e :: els) m hm els' he]
  | k, .ret none => by intro m hm x h; simpa [Tables.WithExpr.stmt, stmt] using h
  | k, .ret (some e) => by
      intro m hm x h
      unbind Tables.WithExpr.stmt at h
      obtain ⟨e', he, rfl⟩ := h
      simp [stmt, expr_keeps spell hm he]
  | k, .block b => by
      intro m hm x h
      unbind Tables.WithExpr.stmt at h
      obtain ⟨b', hb, rfl⟩ := h
      simp [stmt, items_keeps k b m hm b' hb]
  | k, .whileLoop _ c b | k, .loop _ c b => by
      intro m hm x h
      unbind Tables.WithExpr.stmt at h
      obtain ⟨c', hc, b', hb, rfl⟩ := h
      simp [stmt, expr_keeps spell hm hc, items_keeps _ b m hm b' hb]
  | k, .doWhile _ b c => by
      intro m hm x h
      unbind Tables.WithExpr.stmt at h
      obtain ⟨b', hb, c', hc, rfl⟩ := h
      simp [stmt, expr_keeps spell hm hc, items_keeps _ b m hm b' hb]
  | k, .forLoop _ init c upd b => by
      intro m hm x h
      cases c <;> unbind Tables.WithExpr.stmt at h
      all_goals
        obtain ⟨i', hi, c', hc, u', hu, b', hb, rfl⟩ := h
        have hi := read_keeps spell hm
          (f := fun R => (R.hds init).bind (Tables.WithExpr.initializer T R.expr)) hi
        have hu := read_keeps spell hm
          (f := fun R => (R.hds upd).bind (Tables.WithExpr.update R.expr)) hu
      · subst hc
        simp [stmt, hi, hu, items_keeps _ b m hm b' hb]
      · obtain ⟨c'', hc, rfl⟩ := hc
        simp [stmt, hi, hu, expr_keeps spell hm hc, items_keeps _ b m hm b' hb]
  | k, .brk | k, .cont => by intro m hm x h; simpa [Tables.WithExpr.stmt, stmt] using h
  | k, .checked _ _ => by intro m hm x h; simp [Tables.WithExpr.stmt, Tables.WithExpr.simple] at h
  | k, (.assign ..) | k, (.decl ..) | k, (.declStorage ..) | k, (.declMemory ..) | k, (.delete ..)
  | k, (.opAssign ..) | k, (.incDec ..) | k, (.pushOpAssign ..) | k, (.pushIncDec ..)
  | k, (.call ..) | k, (.assignIncDec ..) | k, (.assignPush ..) | k, (.declStoragePush ..)
  | k, (.declPush ..) | k, (.require ..) | k, (.assert ..) | k, .revert | k, (.revertMsg ..)
  | k, (.requireMsg ..) | k, (.revertReason ..) | k, (.requireReason ..) | k, (.revertRaw ..)
  | k, (.revertErr ..) | k, (.requireErr ..) | k, .assumeFalse | k, (.eval ..) | k, (.unchecked ..)
  | k, (.tryCall ..) | k, (.send ..) | k, (.tupleDecl ..) | k, (.tupleAssign ..) | k, .hole => by
      intro m hm x h
      unbind Tables.WithExpr.stmt at h
      obtain ⟨y, hy, rfl⟩ := h
      simp [stmt, simple_keeps T spell hm hy]
theorem items_keeps : (k : SCtx) → (b : List RawStmt) → ∀ (m : Mode), m.keeps = true →
    ∀ x, Tables.WithExpr.items T spell k b = some x → items T spell m k b = some x
  | k, [] => by intro m hm x h; simpa [Tables.WithExpr.items, items] using h
  | k, .unchecked b :: rest => by
      intro m hm x h
      unbind Tables.WithExpr.items at h
      obtain ⟨b', hb, u, hu, rest', hr, rfl⟩ := h
      have hreg : u = region k b' := by
        rcases k with ⟨l, _ | _⟩ <;> simp_all [uncheckedItem, region]
      simp [items, items_keeps _ b .wrap rfl b' hb, items_keeps k rest m hm rest' hr, hreg]
  | k, (.assign ..) :: rest | k, (.decl ..) :: rest | k, (.declStorage ..) :: rest
  | k, (.declMemory ..) :: rest | k, (.delete ..) :: rest | k, (.opAssign ..) :: rest
  | k, (.incDec ..) :: rest | k, (.pushOpAssign ..) :: rest | k, (.pushIncDec ..) :: rest
  | k, (.call ..) :: rest | k, (.assignIncDec ..) :: rest | k, (.assignPush ..) :: rest
  | k, (.declStoragePush ..) :: rest | k, (.declPush ..) :: rest | k, (.ite ..) :: rest
  | k, (.require ..) :: rest | k, (.assert ..) :: rest | k, .revert :: rest
  | k, (.revertMsg ..) :: rest | k, (.requireMsg ..) :: rest | k, (.revertReason ..) :: rest
  | k, (.requireReason ..) :: rest | k, (.revertRaw ..) :: rest | k, (.revertErr ..) :: rest
  | k, (.requireErr ..) :: rest | k, .assumeFalse :: rest | k, (.ret ..) :: rest
  | k, (.eval ..) :: rest | k, (.checked ..) :: rest | k, (.tryCall ..) :: rest
  | k, (.send ..) :: rest | k, (.tupleDecl ..) :: rest | k, (.tupleAssign ..) :: rest
  | k, (.block ..) :: rest | k, (.whileLoop ..) :: rest | k, (.forLoop ..) :: rest
  | k, (.doWhile ..) :: rest | k, .brk :: rest | k, .cont :: rest | k, (.loop ..) :: rest
  | k, .hole :: rest => by
      intro m hm x h
      unbind Tables.WithExpr.items at h
      obtain ⟨s', hs, rest', hr, rfl⟩ := h
      simp [items, stmt_keeps k _ m hm s' hs, items_keeps k rest m hm rest' hr]
end

/-- **Conservativity.** Every request the frozen decoder decodes, with any
tables and any expression spelling, is decoded to the same program. -/
theorem decode_withExpr {r : Request} {s : SourceProgram}
    (h : WithExpr.decode T spell r = some s) : decode T spell r = some s := by
  have hp := WithExpr.decode_guard T spell h
  change (if plain r then finish T r _ else none) = some s at h
  rw [if_pos hp] at h
  simp only [plain, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    Option.isNone_iff_eq_none] at hp
  obtain ⟨⟨⟨hc, hr⟩, hu⟩, ho⟩ := hp
  have hb : body T spell r.input.scope r.input.raw = items T spell .plain .body r.input.raw :=
    body_checked T spell _ hu (by simp [ho])
  rw [decode, hb, if_pos (by simp [admitted, hc, hr])]
  cases hi : Tables.WithExpr.items T spell .body r.input.raw with
  | none => simp [finish, hi] at h
  | some b => rw [items_keeps T spell _ _ .plain rfl b hi]; rwa [hi] at h

/-- Every request the landed `Decode.decode` decodes is decoded to the same
program at the landed tables. -/
theorem decode_frozen {r : Request} {s : SourceProgram} (h : Decode.decode r = some s) :
    decode tables1 tables1.expr r = some s :=
  decode_withExpr tables1 tables1.expr
    (by rw [WithExpr.decode_original, decode_tables1]; exact h)

theorem decode_eq_frozen {r : Request} (h : (Decode.decode r).isSome = true) :
    decode tables1 tables1.expr r = Decode.decode r := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h
  rw [hs, decode_frozen hs]

end Solidity.Correctness.Lowering.Total.Decode.Checkedness
