import Solidity.Correctness.Elab.HoistEncodeCongruence
import Solidity.Syntax.Elab.MeasureV2
import Solidity.Syntax.Elab.Stmt
import Solidity.Correctness.Elab.KnotStable.HoistEncodePackedConditional

/-! Conditional cut agreement for the statement callbacks used by ABI encoding.
The predicates retain the actual state and memo of every reached callback;
failed prefixes impose no obligations on their unexecuted suffixes. -/
namespace Solidity.ElabAgree.HoistEncodeConditional
open Semantics

variable {C : Contract} {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- Strict decreases along the executed prefix of a generated statement list.
Only successful callback results advance to the next statement. -/
def StmtsBelow (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope) :
    List RawStmt → ECtx × Nat → CallMemo → Prop
  | [], _, _ => True
  | s :: ss, st, memo =>
    WellFoundedRelation.rel (μ (.stmt s) sc) level ∧
      ∀ P st' memo', k (.stmt s) sc st memo = .ok ((P, st'), memo') →
        StmtsBelow μ level k sc ss st' memo'

/-- Generated statements run identically over the cut, including failure and
complete final state, provided just the reached statement entries decrease. -/
theorem stmts_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope)
    (ss : List RawStmt) (st : ECtx × Nat) (memo : CallMemo)
    (hstmt : StmtsBelow μ level k sc ss st memo) :
    elabStmtsPWith C (fun s => ElabV2.cut μ level k (.stmt s)) ss sc st memo =
      elabStmtsPWith C (fun s => k (.stmt s)) ss sc st memo := by
  induction ss generalizing st memo with
  | nil => rfl
  | cons s ss ih =>
    rcases hstmt with ⟨hlt, htail⟩
    have hcut : ElabV2.cut μ level k (.stmt s) sc st memo =
        k (.stmt s) sc st memo := by
      simp only [ElabV2.cut, if_pos hlt]
      rfl
    change (do
      let ((P, st'), memo') ← ElabV2.cut μ level k (.stmt s) sc st memo
      let ((Q, st''), memo'') ←
        elabStmtsPWith C (fun s => ElabV2.cut μ level k (.stmt s)) ss sc st' memo'
      pure ((P ++ Q, st''), memo'')) = (do
      let ((P, st'), memo') ← k (.stmt s) sc st memo
      let ((Q, st''), memo'') ← elabStmtsPWith C (fun s => k (.stmt s)) ss sc st' memo'
      pure ((P ++ Q, st''), memo''))
    rw [hcut]
    cases hr : k (.stmt s) sc st memo with
    | error err => rfl
    | ok out =>
      rcases out with ⟨⟨P, st'⟩, memo'⟩
      dsimp only [Bind.bind, Except.bind]
      rw [ih st' memo' (htail P st' memo' hr)]

/-- Production callback categories; each final hypothesis names one category. -/
inductive Site where
  | selector | nestedBytes | nestedBody | dynamicBytes | dynamicLength
  | arrayLength | scalarWord | body

/-- A callback-parametric computation with a sufficient invocation footprint.
The constructors below track exact requests and successful prefix states.
The internal congruence is proved by the constructors, never assumed by the
production-facing cut contract. -/
structure EncodingM (C : Contract) (β : Type) where
  run : (RawStmt → ElabM (SProg C)) → ElabM β
  reaches : (RawStmt → ElabM (SProg C)) → ElabScope → ECtx × Nat → CallMemo →
    Site → RawStmt → ElabScope → ECtx × Nat → CallMemo → Prop
  congr : ∀ f g sc st memo,
    (∀ site s sc' st' memo', reaches f sc st memo site s sc' st' memo' →
      f s sc' st' memo' = g s sc' st' memo') →
    run f sc st memo = run g sc st memo

namespace EncodingM
variable {β γ : Type}

/-- Lift an unchanged elaborator action, which makes no recursive request. -/
def lift (x : ElabM β) : EncodingM C β where
  run := fun _ => x
  reaches := fun _ _ _ _ _ _ _ _ _ => False
  congr := by intros; rfl

/-- Return without making a recursive request. -/
def pure (a : β) : EncodingM C β := lift (Pure.pure a)

/-- A statement request records its exact scope, context, counter and memo. -/
def request (tag : Site) (t : RawStmt) : EncodingM C (SProg C) where
  run := fun f => f t
  reaches := fun _ sc st memo site s sc' st' memo' =>
    site = tag ∧ s = t ∧ sc' = sc ∧ st' = st ∧ memo' = memo
  congr := by
    intro f g sc st memo h
    exact h tag t sc st memo ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Continuation requests occur only after a successful prefix, at precisely
its resulting state and memo. -/
def bind (x : EncodingM C β) (next : β → EncodingM C γ) : EncodingM C γ where
  run := fun f sc st memo =>
    match x.run f sc st memo with
    | .error e => .error e
    | .ok ((a, sta), ma) => (next a).run f sc sta ma
  reaches := fun f sc st memo site s sc' st' memo' =>
    x.reaches f sc st memo site s sc' st' memo' ∨
      ∃ a sta ma, x.run f sc st memo = .ok ((a, sta), ma) ∧
        (next a).reaches f sc sta ma site s sc' st' memo'
  congr := by
    intro f g sc st memo h
    have hx := x.congr f g sc st memo
      (fun site s sc' st' memo' hr => h site s sc' st' memo' (Or.inl hr))
    rw [← hx]
    cases he : x.run f sc st memo with
    | error e => rfl
    | ok v =>
      rcases v with ⟨⟨a, sta⟩, ma⟩
      exact (next a).congr f g sc sta ma
        (fun site s sc' st' memo' hr =>
          h site s sc' st' memo' (Or.inr ⟨a, sta, ma, he, hr⟩))

instance : Monad (EncodingM C) where
  pure := EncodingM.pure
  bind := EncodingM.bind

instance : MonadLift ElabM (EncodingM C) where
  monadLift := lift

/-- Erasure of tracked bind is ordinary elaborator bind. -/
theorem run_bind (x : EncodingM C β) (next : β → EncodingM C γ)
    (f : RawStmt → ElabM (SProg C)) :
    (EncodingM.bind x next).run f = (x.run f >>= fun a => (next a).run f) := by
  funext sc st memo
  change (match x.run f sc st memo with
    | .error e => .error e
    | .ok ((a, sta), ma) => (next a).run f sc sta ma) = (do
      let ((a, sta), ma) ← x.run f sc st memo
      (next a).run f sc sta ma)
  cases x.run f sc st memo with
  | error e => rfl
  | ok v => rcases v with ⟨⟨a, sta⟩, ma⟩; rfl

/-- The cut preserves a tracked computation when every reached statement
strictly decreases. No callback equality or stability is a premise. -/
theorem cut_run (x : EncodingM C β)
    (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (hbelow : ∀ site s sc' st' memo',
      x.reaches (fun s => k (.stmt s)) sc st memo site s sc' st' memo' →
      WellFoundedRelation.rel (μ (.stmt s) sc') level) :
    x.run (fun s => ElabV2.cut μ level k (.stmt s)) sc st memo =
      x.run (fun s => k (.stmt s)) sc st memo := by
  symm
  apply x.congr
  intro site s sc' st' memo' hr
  simp only [ElabV2.cut, if_pos (hbelow site s sc' st' memo' hr)]
  rfl

/-- Erasure of a pure result retains both state layers unchanged. -/
theorem run_pure (a : β) (f : RawStmt → ElabM (SProg C)) :
    (Pure.pure a : EncodingM C β).run f = (Pure.pure a : ElabM β) := rfl

/-- Generated statements retain their source order and concatenated programs. -/
def statements (site : Site) : List RawStmt → EncodingM C (SProg C)
  | [] => pure []
  | s :: ss => do
    let P ← request site s
    let Q ← statements site ss
    pure (P ++ Q)

/-- The tracked list is exactly the production statement-list helper. -/
theorem run_statements (site : Site) (ss : List RawStmt)
    (f : RawStmt → ElabM (SProg C)) :
    (statements site ss).run f = elabStmtsPWith C f ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [statements, Bind.bind, run_bind, request, pure, lift, ih, elabStmtsPWith]

/-- Tracked iteration erases to the production list loop, including early exit. -/
theorem run_forIn {δ : Type} (xs : List δ) (init : β)
    (step : δ → β → EncodingM C (ForInStep β))
    (f : RawStmt → ElabM (SProg C)) :
    (forIn xs init step).run f = forIn xs init (fun a b => (step a b).run f) := by
  induction xs generalizing init with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.forIn_cons, Bind.bind, run_bind]
    congr 1
    funext r
    cases r <;> simp only [run_pure, ih]

variable [FreshNames]

/-- Byte capture retains the production memory-name fast path and otherwise
requests the declaration after allocating its fresh memory name. -/
def bytes (site : Site) (a : RawExpr) : EncodingM C (SProg C × String) := do
  if let .name x := a then
    if let .ok (.mpath ..) := synth C (← lift nctx) a then return ([], x)
  let x := toString (← lift (freshCapture "mv"))
  pure (← statements site [.declMemory (.named "bytes") x (some a)], x)

/-- Erasing the byte footprint gives the unchanged production implementation. -/
theorem run_bytes (site : Site) (a : RawExpr) (f : RawStmt → ElabM (SProg C)) :
    (bytes site a).run f = abiMemBytesWith C f a := by
  unfold bytes abiMemBytesWith
  cases a <;> simp only [Bind.bind, run_bind, run_pure, lift, pure, run_statements]
  congr 1
  funext Γ
  split <;> simp_all only [Bind.bind, run_bind, run_pure, run_statements]

/-- Byte capture cut agreement asks for strict decreases only at requests
reached by its unchanged production implementation. -/
theorem bytes_cut_run (site : Site) (a : RawExpr)
    (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (hcapture : ∀ tag s sc' st' memo',
      (bytes site a).reaches (fun s => k (.stmt s)) sc st memo tag s sc' st' memo' →
      WellFoundedRelation.rel (μ (.stmt s) sc') level) :
    abiMemBytesWith C (fun s => ElabV2.cut μ level k (.stmt s)) a sc st memo =
      abiMemBytesWith C (fun s => k (.stmt s)) a sc st memo := by
  rw [← run_bytes site a, ← run_bytes site a]
  exact cut_run _ μ level k sc st memo hcapture

/-- The production nested encoder with statement invocation tracking. -/
def nested (args : List RawExpr) (marks : List (Option AbiKind))
    (sel : Option RawExpr) : EncodingM C (Option (SProg C × RawExpr)) := do
  let Γ ← lift ctx
  let tyOf (a : RawExpr) : Option AbiTy :=
    match synth C Γ.toNCtx a with
    | .ok (.mpath (.ref R) _) | .ok (.path (.ref R) _) => AbiTy.of (.ref R) (placeShape C Γ a) ""
    | _ => none
  unless args.any (fun a => (tyOf a).any (!·.flat)) do return none
  let mut P : SProg C := []
  let mut ms : List (AbiTy × RawExpr) := []
  for (a, mark) in args.zip marks do
    match mark with
    | some k => ms := ms ++ [(.val k, a)]
    | none =>
      if a.bytesLit?.isSome then
        let (Q, x) ← bytes .nestedBytes a
        P := P ++ Q
        ms := ms ++ [(.bytes, .name x)]
      else match synth C (← lift nctx) a with
        | .ok (.mpath (.ref _) _) | .ok (.path (.ref _) _) =>
          let some t := tyOf a | lift (throw s!"{a.toStr}: a mapping is not ABI-encoded")
          ms := ms ++ [(t, a)]
        | .ok _ => ms := ms ++ [(.val (← lift (abiKind C a)), a)]
        | .error e => lift (throw e)
  let r := toString (← lift (freshCapture "mv"))
  let tot ← lift abiFresh
  let p ← lift abiFresh
  let base : Nat := if sel.isSome then 4 else 0
  let (sz, n) ← lift (abiTupleSizeGen ms)
  let selW : List RawStmt ← match sel with
    | none => pure []
    | some e => do
      let w ← lift abiFresh
      pure (.decl (.named "uint") w (some e) :: abiBytes r (.num 0) (.name w) 4)
  let S : List RawStmt := sz ++ [.decl (.named "uint") tot (some (n.addN base)),
    .declMemory (.named "bytes") r (some (.newArr (.named "bytes") (.name tot))),
    .decl (.named "uint") p (some (.num base))] ++ selW ++ (← lift (abiTupleWriteGen r ms p))
  return some (P ++ (← statements .nestedBody S), .name r)

/-- The tracked nested encoder erases to the unchanged production helper. -/
theorem run_nested (args : List RawExpr) (marks : List (Option AbiKind))
    (sel : Option RawExpr) (f : RawStmt → ElabM (SProg C)) :
    (nested args marks sel).run f =
      abiEncodeNested? C (abiKind C) (abiMemBytesWith C f)
        (elabStmtsPWith C f) args marks sel := by
  have htype (Γ : ECtx) (a : RawExpr) :
      nested.match_1 Γ (fun _ => Option AbiTy) (synth C Γ.toNCtx a)
        (fun R _ => AbiTy.of (.ref R) (placeShape C Γ a) "")
        (fun R _ => AbiTy.of (.ref R) (placeShape C Γ a) "") (fun _ => none) =
      abiEncodeNested?.match_1 C Γ (fun _ => Option AbiTy) (synth C Γ.toNCtx a)
        (fun R _ => AbiTy.of (.ref R) (placeShape C Γ a) "")
        (fun R _ => AbiTy.of (.ref R) (placeShape C Γ a) "") (fun _ => none) := by
    cases synth C Γ.toNCtx a with
    | error e => rfl
    | ok t =>
      cases t with
      | path T p => cases T <;> rfl
      | mpath T p => cases T <;> rfl
      | val p v => rfl
  unfold nested abiEncodeNested?
  simp only [htype]
  simp only [Bind.bind, run_bind, lift, pure]
  congr 1
  funext Γ
  split
  · simp only [Bind.bind, run_bind, run_pure, run_forIn]
    congr 1
    funext u
    congr 1
    · congr 1
      funext am acc
      rcases am with ⟨a, mark⟩
      cases mark <;> simp only [Bind.bind, run_bind, run_pure]
      split <;> simp only [Bind.bind, run_bind, run_pure, run_bytes]
      congr 1
      funext Γ'
      split <;> simp_all only [Bind.bind, run_bind, run_pure]
      all_goals split <;> simp_all only [Bind.bind, run_bind, run_pure]
    · funext acc
      cases sel <;> simp only [Bind.bind, run_bind, run_pure, run_statements]
  · exact run_pure _ _

/-- Nested encoding preserves its complete run over the cut. The premise
ranges only over statement entries actually reached by the production run. -/
theorem nested_cut_run (args : List RawExpr) (marks : List (Option AbiKind))
    (sel : Option RawExpr) (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (h_nestedStatements : ∀ site s sc' st' memo',
      (nested args marks sel).reaches (fun s => k (.stmt s)) sc st memo site s sc' st' memo' →
      WellFoundedRelation.rel (μ (.stmt s) sc') level) :
    abiEncodeNested? C (abiKind C) (abiMemBytesWith C (fun s => ElabV2.cut μ level k (.stmt s)))
      (elabStmtsPWith C (fun s => ElabV2.cut μ level k (.stmt s))) args marks sel sc st memo =
    abiEncodeNested? C (abiKind C) (abiMemBytesWith C (fun s => k (.stmt s)))
      (elabStmtsPWith C (fun s => k (.stmt s))) args marks sel sc st memo := by
  rw [← run_nested, ← run_nested]
  exact cut_run _ μ level k sc st memo h_nestedStatements


omit [FreshNames] in
/-- Lifting an unchanged elaborator effect adds no callback requests. -/
theorem run_lift (x : ElabM β) (f : RawStmt → ElabM (SProg C)) :
    (liftM x : EncodingM C β).run f = x := rfl

/-- Standard encoding tracks the nested attempt and its exact flat fallback. -/
def standard (strs : Bool) (args : List RawExpr) (marks : List (Option AbiKind))
    (sel : Option RawExpr) : EncodingM C (SProg C × RawExpr) := do
  if let some r ← nested args marks sel then return r
  let mut P : SProg C := []
  let base : Nat := if sel.isSome then 4 else 0
  let selW : Option String ← match sel with
    | none => Pure.pure none
    | some e => match e.litVal? with
      | some v => Pure.pure (some ("#" ++ toString v.toNat))
      | none => do
        let w := toString (← freshCapture "se")
        P := P ++ (← statements .selector [.decl (.named "uint") w (some e)])
        Pure.pure (some w)
  let mut parts : List (AbiKind × String × String × Option (List Nat) × RawExpr) := []
  for (a, mark) in args.zip marks do
    let k ← match mark with
      | some k => Pure.pure k
      | none => abiKind C a
    if strs && k != .dyn then lift (throw "string.concat takes `string`s")
    match k, a.bytesLit? with
    | .dyn, some bs => parts := parts ++ [(k, "", "", some bs, a)]
    | .dyn, none =>
      let (Q, x) ← bytes .dynamicBytes a
      let L := toString (← freshCapture "se")
      let R ← statements .dynamicLength [.decl (.named "uint") L (some (.field (.name x) "length"))]
      P := P ++ Q ++ R
      parts := parts ++ [(k, x, L, none, a)]
    | .arr _, _ =>
      let L := toString (← freshCapture "se")
      P := P ++ (← statements .arrayLength [.decl (.named "uint") L (some (.field a "length"))])
      parts := parts ++ [(k, "", L, none, a)]
    | .fixed .., _ => parts := parts ++ [(k, "", "", none, a)]
    | .tuple _, _ =>
      parts := parts ++ [(k, "", "", none, a)]
    | _, _ =>
      let Γn ← nctx
      let lit : Option Nat := match a with
        | .field b g => enumLit? C Γn b g
        | _ => none
      match lit.orElse fun _ => k.litWord? a with
      | some v => parts := parts ++ [(k, "#" ++ toString v, "", none, a)]
      | none =>
        let w := toString (← freshCapture "se")
        P := P ++ (← statements .scalarWord [.decl (.named "uint") w (some (k.word a))])
        parts := parts ++ [(k, w, "", none, a)]
  let r := toString (← freshCapture "mv")
  let tot := toString (← freshCapture "se")
  let head := (parts.map fun (k, _) => k.headWords).sum
  let len (L : String) (lit : Option (List Nat)) : RawExpr :=
    match lit with
    | some bs => .num bs.length
    | none => .name L
  let pad : RawExpr → RawExpr
    | .num m => .num ((m + 31) / 32 * 32)
    | e => abiPad e
  let words (L : String) : RawExpr := .binop .mul (.num 32) (.name L)
  let total : RawExpr := parts.foldl (fun acc (k, _, L, lit, _) =>
      match k with
      | .dyn =>
        .binop .add acc ((pad (len L lit)).addN 32)
      | .arr _ => .binop .add acc ((words L).addN 32)
      | .tuple _ => acc
      | _ => acc)
    (.num (base + 32 * head))
  let mut S : List RawStmt := [.decl (.named "uint") tot (some total),
    .declMemory (.named "bytes") r (some (.newArr (.named "bytes") (.name tot)))]
  let o := toString (← freshCapture "se")
  S := S ++ [.decl (.named "uint") o (some (.num (32 * head)))]
  if let some w := selW then S := S ++ abiWrite r (.num 0) w 4
  let atO (k : Nat) : RawExpr := (RawExpr.name o).addN (base + k)
  let bytesAt (p : RawExpr) (x L : String) (lit : Option (List Nat)) : ElabM (List RawStmt) := do
    match lit with
    | some bs =>
      Pure.pure (bs.zipIdx.filterMap fun (b, j) =>
        if b == 0 then none else some (.assign (.index (.name r) (p.addN j)) (.num b)))
    | none => Pure.pure (abiCopy r x (toString (← freshCapture "se")) L p)
  let wordAt (p : RawExpr) (k : AbiKind) (e : RawExpr) : ElabM (List RawStmt) := do
    let w := toString (← freshCapture "se")
    Pure.pure (.decl (.named "uint") w (some (k.word e)) :: abiEncodeStaticE r p k (.name w))
  let elemsAt (p : RawExpr) (k : AbiKind) (x : RawExpr) (L : String) : ElabM (List RawStmt) := do
    let j := toString (← freshCapture "se")
    let body ← wordAt (.binop .add p (words j)) k (.index x (.name j))
    Pure.pure [.decl (.named "uint") j (some (.num 0)),
      .whileLoop {} (.binop .lt (.name j) (.name L))
        (body ++ [.assign (.name j) (.binop .add (.name j) (.num 1))])]
  let mut hpos := 0
  for (k, x, L, lit, a) in parts do
    match k with
    | .dyn =>
      let lenW : List RawStmt := match lit with
        | some bs => abiLitBytes r (atO 0) bs.length 32
        | none => abiBytes r (atO 0) (.name L) 32
      S := S ++ abiBytes r (.num (base + hpos)) (.name o) 32 ++ lenW ++
        (← bytesAt (atO 32) x L lit) ++
        [.assign (.name o) (.binop .add ((RawExpr.name o).addN 32) (pad (len L lit)))]
    | .arr ek =>
      S := S ++ abiBytes r (.num (base + hpos)) (.name o) 32 ++ abiBytes r (atO 0) (.name L) 32 ++
        (← elemsAt (atO 32) ek a L) ++
        [.assign (.name o) (.binop .add ((RawExpr.name o).addN 32) (words L))]
    | .fixed ek n =>
      for j in [0:n] do S := S ++ (← wordAt (.num (base + hpos + 32 * j)) ek (.index a (.num j)))
    | .tuple s =>
      for ((f, ek), j) in ((AbiKind.ofStruct s).getD []).zipIdx do
        S := S ++ (← wordAt (.num (base + hpos + 32 * j)) ek (.field a f))
    | _ => S := S ++ abiStatic r (base + hpos) k x
    hpos := hpos + 32 * k.headWords
  Pure.pure (P ++ (← statements .body S), .name r)


attribute [local irreducible] abiMemBytesWith elabStmtsPWith abiKind nctx freshCapture

/-- The tracked standard encoder is exactly the production encoder. -/
theorem run_standard
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (strs : Bool) (args : List RawExpr) (marks : List (Option AbiKind))
    (sel : Option RawExpr) :
    (standard strs args marks sel).run (fun s => k (.stmt s)) =
      abiEncodeWith C (callBodyRec C k) true strs args marks sel := by
  have bind_step {β γ : Type} {x y : ElabM β} {f g : β → ElabM γ}
      (hx : x = y) (hf : ∀ a, f a = g a) : (x >>= f) = (y >>= g) :=
    (congrArg (fun x => x >>= f) hx).trans
      (congrArg (fun g => y >>= g) (funext hf))
  have loop_step {β γ : Type} (xs : List β) (init : γ)
      {f g : β → γ → ElabM (ForInStep γ)} (h : ∀ a b, f a b = g a b) :
      forIn xs init f = forIn xs init g :=
    congrArg (fun f => forIn xs init f) (funext fun a => funext (h a))
  have normalizeBind : @Bind.bind (EncodingM C) _ = @EncodingM.bind C := rfl
  unfold standard abiEncodeWith
  extract_lets P base parts len pad words hpos finish start B S K len' pad' finish' start'
  have hB (a : RawExpr) : B a = abiMemBytesWith C (fun s => k (.stmt s)) a := rfl
  have hS (ss : List RawStmt) : S ss = elabStmtsPWith C (fun s => k (.stmt s)) ss := rfl
  have hf (P : SProg C) (selW : Option String) :
      (finish P selW).run (fun s => k (.stmt s)) = finish' P selW := by
    dsimp -zeta only [finish, finish']
    simp -zeta only [normalizeBind, run_bind, run_forIn]
    congr 1
    · congr 1
      funext a acc
      rcases a with ⟨a, mark⟩
      extract_lets P0 ps0 arg arg'
      have ha : ∀ P ps kind,
          (arg P ps kind).run (fun s => k (.stmt s)) = arg' P ps kind := by
        intro P ps kind
        dsimp -zeta only [arg, arg']
        extract_lets body body'
        have hb : ∀ P ps u,
            (body P ps u).run (fun s => k (.stmt s)) = body' P ps u := by
          intro P ps u
          dsimp only [body, body']
          repeat' first
            | with_reducible rfl
            | simp only [*, -bind_step, -loop_step, run_bind, run_lift, run_pure, run_statements, run_bytes,
                B, S, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            | split
            | (with_reducible apply bind_congr; intro)
        split <;> simp only [run_bind, run_pure, pure_bind, hb, lift]
      cases mark <;> simp only [run_bind, run_lift, run_pure, pure_bind, ha, K]
    · funext acc
      repeat' first
        | with_reducible rfl
        | simp only [*, -bind_step, -loop_step, run_bind, run_lift, run_pure, run_forIn, run_statements,
            S, pure_bind, ↓reduceIte, Std.Range.forIn_eq_forIn_range']
        | split
        | (intro)
        | (with_reducible apply bind_step)
        | (apply loop_step; intros)
  have hs (u : PUnit) : (start u).run (fun s => k (.stmt s)) = start' u := by
    dsimp only [start, start']
    repeat' first
      | with_reducible rfl
      | simp only [*, -bind_step, -loop_step, run_bind, run_lift, run_pure, run_statements, S, pure_bind]
      | split
      | (with_reducible apply bind_congr; intro)
  simp only [↓reduceIte, normalizeBind, run_bind, run_nested, B, S, K]
  congr 1
  funext out
  cases out <;> simp only [run_bind, run_pure, pure_bind, hs]


/-- A named production site decreases only at its reached requests, with the
exact scope, local state and memo delivered by the successful prefix. -/
def StandardBelow (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (strs : Bool) (args : List RawExpr) (marks : List (Option AbiKind))
    (sel : Option RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (site : Site) : Prop :=
  ∀ s sc' st' memo',
    (standard strs args marks sel).reaches (fun s => k (.stmt s))
      sc st memo site s sc' st' memo' →
    WellFoundedRelation.rel (μ (.stmt s) sc') level

/-- Standard encoding keeps its complete result and final state over the cut.
Each decrease premise names an actual production callback category. -/
theorem standard_cut_run
    (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (strs : Bool) (args : List RawExpr) (marks : List (Option AbiKind))
    (sel : Option RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (h_selector : StandardBelow μ level k strs args marks sel sc st memo .selector)
    (h_nestedBytes : StandardBelow μ level k strs args marks sel sc st memo .nestedBytes)
    (h_nestedBody : StandardBelow μ level k strs args marks sel sc st memo .nestedBody)
    (h_dynamicBytes : StandardBelow μ level k strs args marks sel sc st memo .dynamicBytes)
    (h_dynamicLength : StandardBelow μ level k strs args marks sel sc st memo .dynamicLength)
    (h_arrayLength : StandardBelow μ level k strs args marks sel sc st memo .arrayLength)
    (h_scalarWord : StandardBelow μ level k strs args marks sel sc st memo .scalarWord)
    (h_body : StandardBelow μ level k strs args marks sel sc st memo .body) :
    abiEncodeWith C (callBodyRec C (ElabV2.cut μ level k)) true strs args marks sel sc st memo =
      abiEncodeWith C (callBodyRec C k) true strs args marks sel sc st memo := by
  rw [← run_standard, ← run_standard]
  apply cut_run
  intro site
  cases site with
  | selector => exact h_selector
  | nestedBytes => exact h_nestedBytes
  | nestedBody => exact h_nestedBody
  | dynamicBytes => exact h_dynamicBytes
  | dynamicLength => exact h_dynamicLength
  | arrayLength => exact h_arrayLength
  | scalarWord => exact h_scalarWord
  | body => exact h_body

/-- Full encoding-family export for Hoist composition. Dispatch chooses the
route; its owner discharges strict decreases at that route's reached requests.
The packed/string route reuses its landed production proof. -/
theorem abiEncode_cut_run
    (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (std strs : Bool) (args : List RawExpr) (marks : List (Option AbiKind))
    (sel : Option RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (h_standardStatements : std = true →
      ∀ site, StandardBelow μ level k strs args marks sel sc st memo site)
    (h_packedStatements : std = false →
      Packed.Below μ level k (Packed.encode C strs args marks sel) sc st memo) :
    abiEncodeWith C (callBodyRec C (ElabV2.cut μ level k)) std strs args marks sel sc st memo =
      abiEncodeWith C (callBodyRec C k) std strs args marks sel sc st memo := by
  cases std with
  | false =>
    exact Packed.abiEncodePacked_cut_run C μ level k strs args marks sel sc st memo
      (h_packedStatements rfl)
  | true =>
    exact standard_cut_run μ level k strs args marks sel sc st memo
      (h_standardStatements rfl .selector) (h_standardStatements rfl .nestedBytes)
      (h_standardStatements rfl .nestedBody) (h_standardStatements rfl .dynamicBytes)
      (h_standardStatements rfl .dynamicLength) (h_standardStatements rfl .arrayLength)
      (h_standardStatements rfl .scalarWord) (h_standardStatements rfl .body)

end EncodingM
end Solidity.ElabAgree.HoistEncodeConditional
