import Solidity.Correctness.Lowering.Total.Decode.WithExpr

/-!
# Full-domain decoding: checked and unchecked arithmetic (additive)

The model writes wrapping per operator (`addW` …) and reads the scope flag
`ElabScope.unchecked` for signed `-` and `/`; Source writes it per block. This
component reads a request's scope and its `unchecked`/`checked` statements
into Source positions. The frozen decoder is unchanged and is recovered on
every request it decodes (`decode_withExpr`, `decode_frozen`).

A raw position is read in one of four modes (`Mode`). The frozen reading is
tried first where it is faithful, so a supplied expression spelling keeps its
own results; the mode's operator table applies to what it refuses.

Left open, and refused rather than guessed (`none` is a coverage gap):
* a statement that needs both a checked and a wrapping operator under an
  unchecked caller scope (Source has no checked position inside `unchecked`);
* `ignoringOverflow` (as scope mode or as a region): its guard assumes the
  run away, which no Source statement does.
That a `some` means what the model gives the same request is not shown here.
-/
namespace Solidity.Correctness.Lowering.Total.Decode.Checkedness

open Source (Syn SCtx)

/-- How the arithmetic at a raw position is read. -/
inductive Mode where
  /-- Checked scope, checked Source position: the frozen reading. -/
  | plain
  /-- Inside a raw `unchecked { … }`: the model rewrites `+ - * **` to their
  wrapping forms before elaborating, so every operator wraps. -/
  | wrap
  /-- Unchecked caller scope, inside the Source `unchecked` block: operators
  are read as written, so only the wrapping forms may appear. -/
  | scoped
  /-- Unchecked caller scope, checked Source position: no wrapping form and
  no signed-sensitive `-` or `/` (the scope makes those wrap). -/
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
def Mode.bumps : Mode → Bool
  | .scoped => false
  | _ => true

/-- Whether unary `-` may be spelled at the mode's Source position. -/
def Mode.negates : Mode → Bool
  | .guarded => false
  | _ => true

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

/-- Read a leaf in a mode. `plain` is the frozen reading. Inside a raw
`unchecked`, where every operator wraps, the frozen reading is kept where it
succeeds and the wrapping forms are read otherwise. Under an unchecked caller
scope only the mode's table is faithful. -/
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
def Mode.regions : Mode → Bool
  | .wrap => false
  | _ => true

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

theorem read_wrap {α : Type} (f : Reading → Option α) :
    Mode.wrap.read spell f = (f (.frozen spell)).or (f (.ofMode spell .wrap)) := rfl

theorem read_scoped {α : Type} (f : Reading → Option α) :
    Mode.scoped.read spell f = f (.ofMode spell .scoped) := rfl

theorem read_guarded {α : Type} (f : Reading → Option α) :
    Mode.guarded.read spell f = f (.ofMode spell .guarded) := rfl

/-- A wrapping operator is the checked one inside the scope's `unchecked`
block; the checked one is refused there, and conversely outside it. -/
theorem arith_scoped :
    Mode.scoped.arith .addW = some .add ∧ Mode.scoped.arith .add = none ∧
    Mode.guarded.arith .add = some .add ∧ Mode.guarded.arith .addW = none ∧
    Mode.wrap.arith .add = some .add ∧ Mode.wrap.arith .addW = some .add :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem norm_binop (m : Mode) (op : BinOp) (a b : RawExpr) :
    norm m (.binop op a b) = (do pure (.binop (← m.arith op) (← norm m a) (← norm m b))) := by
  simp only [norm]

/-- A raw `unchecked` block at a checked position is a Source `unchecked`
block whose statements are read in `wrap` mode, whatever the outer mode. -/
theorem items_unchecked (m : Mode) (l : Bool) (b rest : List RawStmt) :
    items T spell m ⟨l, false⟩ (.unchecked b :: rest) = (do
      pure (.cons (.uncheckedItem (.block (← items T spell .wrap ⟨l, true⟩ b)))
        (← items T spell m ⟨l, false⟩ rest))) := by
  simp only [items, region]

/-- Where the position already wraps, it is a plain block: Source does not
nest `unchecked`. -/
theorem items_nested (m : Mode) (l : Bool) (b rest : List RawStmt) :
    items T spell m ⟨l, true⟩ (.unchecked b :: rest) = (do
      pure (.cons (.stmtItem (.blockStmt (.block (← items T spell .wrap ⟨l, true⟩ b))))
        (← items T spell m ⟨l, true⟩ rest))) := by
  simp only [items, region]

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

mutual
/-- In a mode that tries the frozen reading first, every statement the frozen
traversal spells is spelled the same. -/
theorem stmt_keeps : (m : Mode) → m.keeps = true → (k : SCtx) → (s : RawStmt) →
    (x : Syn (.stmt k)) → Tables.WithExpr.stmt T spell k s = some x → stmt T spell m k s = some x
  | m, hm, k, .ite c thn [], x, h => by
      simp only [Tables.WithExpr.stmt, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨c', hc, thn', ht, rfl⟩ := h
      simp [stmt, expr_keeps spell hm hc, items_keeps m hm k thn thn' ht]
  | m, hm, k, .ite c thn (e :: els), x, h => by
      simp only [Tables.WithExpr.stmt, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨c', hc, thn', ht, els', he, rfl⟩ := h
      simp [stmt, expr_keeps spell hm hc, items_keeps m hm k thn thn' ht,
        items_keeps m hm k (e :: els) els' he]
  | m, hm, k, .ret none, x, h => by simpa [Tables.WithExpr.stmt, stmt] using h
  | m, hm, k, .ret (some e), x, h => by
      simp only [Tables.WithExpr.stmt, Option.map_eq_some_iff] at h
      obtain ⟨e', he, rfl⟩ := h
      simp [stmt, expr_keeps spell hm he]
  | m, hm, k, .block b, x, h => by
      simp only [Tables.WithExpr.stmt, Option.map_eq_some_iff] at h
      obtain ⟨b', hb, rfl⟩ := h
      simp [stmt, items_keeps m hm k b b' hb]
  | m, hm, k, .whileLoop _ c b, x, h | m, hm, k, .loop _ c b, x, h => by
      simp only [Tables.WithExpr.stmt, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨c', hc, b', hb, rfl⟩ := h
      simp [stmt, expr_keeps spell hm hc, items_keeps m hm _ b b' hb]
  | m, hm, k, .doWhile _ b c, x, h => by
      simp only [Tables.WithExpr.stmt, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨b', hb, c', hc, rfl⟩ := h
      simp [stmt, expr_keeps spell hm hc, items_keeps m hm _ b b' hb]
  | m, hm, k, .forLoop _ init c upd b, x, h => by
      cases c <;>
        simp only [Tables.WithExpr.stmt, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h
      all_goals
        obtain ⟨i', hi, c', hc, u', hu, b', hb, rfl⟩ := h
        have hi := read_keeps spell hm
          (f := fun R => (R.hds init).bind (Tables.WithExpr.initializer T R.expr)) hi
        have hu := read_keeps spell hm
          (f := fun R => (R.hds upd).bind (Tables.WithExpr.update R.expr)) hu
      · subst hc
        simp [stmt, hi, hu, items_keeps m hm _ b b' hb]
      · obtain ⟨c'', hc, rfl⟩ := hc
        simp [stmt, hi, hu, expr_keeps spell hm hc, items_keeps m hm _ b b' hb]
  | m, hm, k, .brk, x, h | m, hm, k, .cont, x, h => by simpa [Tables.WithExpr.stmt, stmt] using h
  | m, hm, k, .checked _ _, x, h => by simp [Tables.WithExpr.stmt, Tables.WithExpr.simple] at h
  | m, hm, k, (.assign ..), x, h | m, hm, k, (.decl ..), x, h
  | m, hm, k, (.declStorage ..), x, h | m, hm, k, (.declMemory ..), x, h
  | m, hm, k, (.delete ..), x, h | m, hm, k, (.opAssign ..), x, h
  | m, hm, k, (.incDec ..), x, h | m, hm, k, (.pushOpAssign ..), x, h
  | m, hm, k, (.pushIncDec ..), x, h | m, hm, k, (.call ..), x, h
  | m, hm, k, (.assignIncDec ..), x, h | m, hm, k, (.assignPush ..), x, h
  | m, hm, k, (.declStoragePush ..), x, h | m, hm, k, (.declPush ..), x, h
  | m, hm, k, (.require ..), x, h | m, hm, k, (.assert ..), x, h
  | m, hm, k, .revert, x, h | m, hm, k, (.revertMsg ..), x, h
  | m, hm, k, (.requireMsg ..), x, h | m, hm, k, (.revertReason ..), x, h
  | m, hm, k, (.requireReason ..), x, h | m, hm, k, (.revertRaw ..), x, h
  | m, hm, k, (.revertErr ..), x, h | m, hm, k, (.requireErr ..), x, h
  | m, hm, k, .assumeFalse, x, h | m, hm, k, (.eval ..), x, h
  | m, hm, k, (.unchecked ..), x, h | m, hm, k, (.tryCall ..), x, h
  | m, hm, k, (.send ..), x, h | m, hm, k, (.tupleDecl ..), x, h
  | m, hm, k, (.tupleAssign ..), x, h | m, hm, k, .hole, x, h => by
      simp only [Tables.WithExpr.stmt, Option.map_eq_some_iff] at h
      obtain ⟨y, hy, rfl⟩ := h
      simp [stmt, simple_keeps T spell hm hy]
theorem items_keeps : (m : Mode) → m.keeps = true → (k : SCtx) → (b : List RawStmt) →
    (x : Syn (.list (.item k))) → Tables.WithExpr.items T spell k b = some x →
    items T spell m k b = some x
  | m, hm, k, [], x, h => by simpa [Tables.WithExpr.items, items] using h
  | m, hm, k, .unchecked b :: rest, x, h => by
      simp only [Tables.WithExpr.items, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨b', hb, u, hu, rest', hr, rfl⟩ := h
      have hreg : u = region k b' := by
        rcases k with ⟨l, _ | _⟩ <;> simp_all [uncheckedItem, region]
      simp [items, items_keeps .wrap rfl _ b b' hb, items_keeps m hm k rest rest' hr, hreg]
  | m, hm, k, (.assign ..) :: rest, x, h | m, hm, k, (.decl ..) :: rest, x, h
  | m, hm, k, (.declStorage ..) :: rest, x, h | m, hm, k, (.declMemory ..) :: rest, x, h
  | m, hm, k, (.delete ..) :: rest, x, h | m, hm, k, (.opAssign ..) :: rest, x, h
  | m, hm, k, (.incDec ..) :: rest, x, h | m, hm, k, (.pushOpAssign ..) :: rest, x, h
  | m, hm, k, (.pushIncDec ..) :: rest, x, h | m, hm, k, (.call ..) :: rest, x, h
  | m, hm, k, (.assignIncDec ..) :: rest, x, h | m, hm, k, (.assignPush ..) :: rest, x, h
  | m, hm, k, (.declStoragePush ..) :: rest, x, h | m, hm, k, (.declPush ..) :: rest, x, h
  | m, hm, k, (.ite ..) :: rest, x, h | m, hm, k, (.require ..) :: rest, x, h
  | m, hm, k, (.assert ..) :: rest, x, h | m, hm, k, .revert :: rest, x, h
  | m, hm, k, (.revertMsg ..) :: rest, x, h | m, hm, k, (.requireMsg ..) :: rest, x, h
  | m, hm, k, (.revertReason ..) :: rest, x, h | m, hm, k, (.requireReason ..) :: rest, x, h
  | m, hm, k, (.revertRaw ..) :: rest, x, h | m, hm, k, (.revertErr ..) :: rest, x, h
  | m, hm, k, (.requireErr ..) :: rest, x, h | m, hm, k, .assumeFalse :: rest, x, h
  | m, hm, k, (.ret ..) :: rest, x, h | m, hm, k, (.eval ..) :: rest, x, h
  | m, hm, k, (.checked ..) :: rest, x, h | m, hm, k, (.tryCall ..) :: rest, x, h
  | m, hm, k, (.send ..) :: rest, x, h | m, hm, k, (.tupleDecl ..) :: rest, x, h
  | m, hm, k, (.tupleAssign ..) :: rest, x, h | m, hm, k, (.block ..) :: rest, x, h
  | m, hm, k, (.whileLoop ..) :: rest, x, h | m, hm, k, (.forLoop ..) :: rest, x, h
  | m, hm, k, (.doWhile ..) :: rest, x, h | m, hm, k, .brk :: rest, x, h
  | m, hm, k, .cont :: rest, x, h | m, hm, k, (.loop ..) :: rest, x, h
  | m, hm, k, .hole :: rest, x, h => by
      simp only [Tables.WithExpr.items, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨s', hs, rest', hr, rfl⟩ := h
      simp [items, stmt_keeps m hm k _ s' hs, items_keeps m hm k rest rest' hr]
end

/-- The frozen request decoder is `finish` over the frozen traversal. -/
theorem withExpr_finish (r : Request) : WithExpr.decode T spell r =
    if plain r then finish T r (Tables.WithExpr.items T spell .body r.input.raw) else none := rfl

/-- **Conservativity.** Every request the frozen decoder decodes, with any
tables and any expression spelling, is decoded to the same program. -/
theorem decode_withExpr {r : Request} {s : SourceProgram}
    (h : WithExpr.decode T spell r = some s) : decode T spell r = some s := by
  have hp := WithExpr.decode_guard T spell h
  rw [withExpr_finish, if_pos hp] at h
  simp only [plain, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    Option.isNone_iff_eq_none] at hp
  obtain ⟨⟨⟨hc, hr⟩, hu⟩, ho⟩ := hp
  have hb : body T spell r.input.scope r.input.raw = items T spell .plain .body r.input.raw :=
    body_checked T spell _ hu (by simp [ho])
  rw [decode, hb, if_pos (by simp [admitted, hc, hr])]
  cases hi : Tables.WithExpr.items T spell .body r.input.raw with
  | none => simp [finish, hi] at h
  | some b => rw [items_keeps T spell .plain rfl _ _ b hi]; rwa [hi] at h

/-- Every request the landed `Decode.decode` decodes is decoded to the same
program at the landed tables. -/
theorem decode_frozen {r : Request} {s : SourceProgram} (h : Decode.decode r = some s) :
    decode tables1 tables1.expr r = some s :=
  decode_withExpr tables1 tables1.expr
    (by rw [WithExpr.decode_original, decode_tables1]; exact h)

end Solidity.Correctness.Lowering.Total.Decode.Checkedness
