import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites

/-! # What `lowerLoops` returns: structured loops only

Every successful run of the producer `lowerLoops`, for every scope, state and return-slot argument:

* `lowerLoops_structured`: has no `while`, `for`, `do … while`, `break` or `continue` at any depth,
  if the input's `for` headers have none;
* `lowerLoops_noReturnInLoop`: has no `return` in a loop, if the input's `for` headers put none
  there and the input has no `try` in a loop.

`loopFinish` copies a `for`'s initialisation and update unlowered, so neither holds of every raw
input: the counterexamples are in `Solidity.Examples.Lowering.Loops.OutputShape`. A `try` in a loop
is lowered as if outside it, after the test `RawStmt.hasJump`, which runs the `partial def`
`RawStmt.anyDeep`: no proof can use its answer, hence the premise.

`lowerLoop_abrupt`: a closed loop reports no `break` and no `continue`, for every raw input. -/
namespace Solidity.Correctness.Lowering.Loops.OutputShape

open Solidity.LowerKernel
open Solidity.Correctness.Lowering.Total
open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites

/-! ## The predicates -/

/-- A loop, lowered or not. -/
def isLoop (s : RawStmt) : Bool := s matches .whileLoop .. | .forLoop .. | .doWhile .. | .loop ..

/-- A `try`. -/
def isTry (s : RawStmt) : Bool := s matches .tryCall ..

/-- `N` holds of the statement and of every one in its blocks, at any depth. `N`'s flag, `i` for the
statement itself, says whether a loop is around (a `for`'s header counts as in it). -/
inductive Holds (N : Bool → RawStmt → Prop) : Bool → RawStmt → Prop
  | mk {i s} : N i s → (∀ b ∈ s.blocks, ∀ t ∈ b, Holds N (i || isLoop s) t) → Holds N i s

/-- `Holds` of each statement of a block. -/
def All (N : Bool → RawStmt → Prop) (i : Bool) (ss : List RawStmt) : Prop := ∀ s ∈ ss, Holds N i s

theorem all_one {N : Bool → RawStmt → Prop} {i s} (h : Holds N i s) : All N i [s] :=
  List.forall_mem_singleton.mpr h

/-- Not a loop still to be lowered, a `break` or a `continue`. -/
def StructuredNode (_ : Bool) : RawStmt → Prop
  | .whileLoop .. | .forLoop .. | .doWhile .. | .brk | .cont => False
  | _ => True

/-- Not a `return` in a loop. -/
def ReturnNode (i : Bool) (s : RawStmt) : Prop := i = true → ¬ s matches .ret _

/-- **(1)** No `while`, `for`, `do … while`, `break` or `continue`, at any depth. -/
def Structured : List RawStmt → Prop := All StructuredNode false

/-- **(2)** No `return` inside a loop, at any depth. -/
def NoReturnInLoop : List RawStmt → Prop := All ReturnNode false

/-- No `try` inside a loop, at any depth. -/
def NoTryInLoop : List RawStmt → Prop := All (fun i s => i = true → isTry s = false) false

/-- `N` holds of a `for`'s initialisation, where the loop is, and of its update, in the loop. -/
def Header (N : Bool → RawStmt → Prop) (i : Bool) : RawStmt → Prop
  | .forLoop _ init _ upd _ => All N i init ∧ All N true upd
  | _ => True

/-- `N` holds of every `for` header of the input, which the lowerer copies as it is. -/
def Headers (N : Bool → RawStmt → Prop) : List RawStmt → Prop := All (Header N) false

/-! ## What one step keeps -/

theorem Holds.both {M N K : Bool → RawStmt → Prop} (le : ∀ i s, M i s → N i s → K i s) {i s}
    (h : Holds M i s) : Holds N i s → Holds K i s := by
  induction h with
  | mk h _ ih => exact fun | .mk k ks => .mk (le _ _ h k) fun b hb t ht => ih b hb t ht (ks b hb t ht)

/-- `N` does not ask whether a loop is around. -/
def Uniform (N : Bool → RawStmt → Prop) : Prop := ∀ i j s, N i s → N j s

theorem Holds.move {N : Bool → RawStmt → Prop} (u : Uniform N) {i s} (h : Holds N i s) :
    ∀ j, Holds N j s := by
  induction h with
  | mk h _ ih => exact fun j => .mk (u _ _ _ h) fun b hb t ht => ih b hb t ht _

/-- What the walk asks of the input: `Header`, and a `try` in a loop only if `N` is `Uniform`. -/
def Input (N : Bool → RawStmt → Prop) (i : Bool) (s : RawStmt) : Prop :=
  Header N i s ∧ (i = true → isTry s = true → Uniform N)

theorem Input.uniform {N : Bool → RawStmt → Prop} (u : Uniform N) : Uniform (Input N) := by
  rintro i j s ⟨h, _⟩
  refine ⟨?_, fun _ _ => u⟩
  cases s <;> first | trivial | exact ⟨fun t ht => (h.1 t ht).move u j, h.2⟩

/-- The node predicates of the walk: they allow whatever is structured and no `return` in a loop. -/
def Allows (N : Bool → RawStmt → Prop) : Prop := ∀ i s, StructuredNode i s → ReturnNode i s → N i s

/-- What lowering `inp` to `out` keeps, in (`i = true`) or outside a loop. -/
def Keeps (N : Bool → RawStmt → Prop) (i : Bool) (inp out : List RawStmt) : Prop :=
  All (Input N) i inp → All N i out

section Keeps
variable {N : Bool → RawStmt → Prop} (ok : Allows N) {i : Bool} {s s' : RawStmt}
  {ss ss' : List RawStmt}
include ok

/-- A statement the lowerer adds: it is allowed anywhere, and so are its blocks. -/
theorem holds_new (hs : ∀ b ∈ s.blocks, All N (i || isLoop s) b)
    (h : ∀ i, StructuredNode i s ∧ ReturnNode i s := by exact fun _ => ⟨trivial, nofun⟩) :
    Holds N i s := .mk (ok _ _ (h i).1 (h i).2) hs

theorem holds_ite (g : RawExpr) (h : All N i ss) : Holds N i (.ite g ss []) :=
  holds_new ok (by simpa [RawStmt.blocks, isLoop, All] using h)

theorem holds_block (h : All N i ss) : Holds N i (.block ss) :=
  holds_new ok (by simpa [RawStmt.blocks, isLoop, All] using h)

/-- A statement lowered block by block; `pairs` are its blocks and their outputs. -/
theorem keeps_node {j : Bool} (pairs : List (List RawStmt × List RawStmt))
    (hs : s.blocks = pairs.map (·.1)) (hs' : s'.blocks = pairs.map (·.2))
    (h : ∀ q ∈ pairs, Keeps N j q.1 q.2)
    (plain : isLoop s = false ∧ isLoop s' = false ∧ ∀ i, StructuredNode i s' ∧ ReturnNode i s' := by
      exact ⟨rfl, rfl, fun _ => ⟨trivial, nofun⟩⟩)
    (hj : i = j ∨ i = true ∧ isTry s = true := by exact .inl rfl) : Keeps N i [s] [s'] := by
  intro k
  obtain ⟨⟨_, tr⟩, ks⟩ := k s (.head _)
  rw [plain.1, Bool.or_false] at ks
  refine all_one (holds_new ok (fun b hb t ht => ?_) plain.2.2)
  rw [plain.2.1, Bool.or_false]
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hs' ▸ hb)
  have input := ks q.1 (hs ▸ List.mem_map_of_mem hq)
  rcases hj with rfl | ⟨on, isT⟩
  · exact h q hq input t ht
  · have u := tr on isT
    exact (h q hq (fun t ht => (input t ht).move (Input.uniform u) j) t ht).move u i

end Keeps

theorem keeps_cons {N i s ss ss'} {s' : RawStmt} (h : Keeps N i [s] [s']) (k : Keeps N i ss ss') :
    Keeps N i (s :: ss) (s' :: ss') := fun a =>
  have ⟨a, b⟩ := List.forall_mem_cons.mp a
  List.forall_mem_cons.mpr ⟨h (all_one a) _ (.head _), k b⟩

/-- The rewrite of an effectful `while` condition keeps the premise. -/
theorem input_rewrite {N i s} (g : loopGuard s = true) (h : Holds (Input N) i s) :
    Holds (Input N) i (loopRewrite s) := by
  cases s <;> simp only [loopGuard, loopParts, Bool.false_and, Bool.false_eq_true] at g
  have ⟨_, h⟩ := h
  have body := h _ (.head _)
  have node : ∀ {j s b}, Header N j s → isTry s = false → s.blocks = b →
      (∀ c ∈ b, All (Input N) (j || isLoop s) c) → Holds (Input N) j s :=
    fun a b c d => .mk ⟨a, by simp [b]⟩ (c ▸ d)
  have brk : All (Input N) true [.brk] := all_one (node trivial rfl rfl nofun)
  have one := @List.forall_mem_singleton (List RawStmt)
  cases i <;> exact node trivial rfl rfl (one.mpr (List.forall_mem_cons.mpr
    ⟨node trivial rfl rfl (List.forall_mem_cons.mpr ⟨brk, one.mpr nofun⟩),
      all_one (node trivial rfl rfl (one.mpr body))⟩))

/-! ## The runs -/

/-- Every successful run of `x` from the flags `fl` ends in `Q`. -/
private def Ends {α : Type} (fl : LoopFlags) (Q : α → LoopFlags → Prop) (x : LowerM α) : Prop :=
  ∀ sc st memo value final after cache,
    (((x.run fl).run sc).run st).run memo = .ok (((value, final), after), cache) → Q value final

section Calls
variable {α β : Type} {fl : LoopFlags} {Q R : α → LoopFlags → Prop}

private theorem ends_pure (a : α) (h : Q a fl) : Ends fl Q (pure a) := by
  intro _ _ _ _ _ _ _ run; cases run; exact h

private theorem ends_throw (why : String) : Ends fl Q (throw why) := by
  intro _ _ _ _ _ _ _ run; cases run

private theorem ends_bind {R : β → LoopFlags → Prop} {x : LowerM β} {f : β → LowerM α}
    (hx : Ends fl R x) (hf : ∀ a fl', R a fl' → Ends fl' Q (f a)) : Ends fl Q (x >>= f) := by
  intro sc st memo value final after cache run
  obtain ⟨a, mid, _, _, child, rest⟩ := (run_bind_success_iff x f _ _ _ _ _ _ _ _).mp run
  exact hf a mid (hx _ _ _ _ _ _ _ child) _ _ _ _ _ _ _ rest

private theorem ends_get (f : LoopFlags → LowerM α) (h : Ends fl Q (f fl)) :
    Ends fl Q (get >>= f) := h

private theorem ends_set (new : LoopFlags) (f : PUnit → LowerM α) (h : Ends new Q (f PUnit.unit)) :
    Ends fl Q (set new >>= f) := h

private theorem ends_lift (x : Except String β) (f : β → LowerM α)
    (h : ∀ a, x = .ok a → Ends fl Q (f a)) :
    Ends fl Q ((show LowerM β from liftM (ElabM.lift x)) >>= f) := by
  cases x with
  | error why => exact ends_throw why
  | ok a => exact h a rfl

private theorem ends_mono {x : LowerM α} (h : Ends fl Q x) (le : ∀ a fl', Q a fl' → R a fl') :
    Ends fl R x := fun _ _ _ _ _ _ _ run => le _ _ (h _ _ _ _ _ _ _ run)

private theorem ends_any (x : LowerM α) : Ends fl (fun _ _ => True) x := fun _ _ _ _ _ _ _ _ => trivial

/-- Using a flag, new or not, stays in or outside the loop. -/
private theorem ends_flag [FreshNames] (k : Abrupt) :
    Ends fl (fun _ fl' => fl'.inLoop = fl.inLoop) (LoopFlags.flag k) := by
  intro sc st memo value final after cache run
  rw [flag_run] at run
  split at run <;> cases run <;> cases k <;> rfl

attribute [local irreducible] Ends

private theorem ends_notAny [FreshNames] (ks : List Abrupt) (c : Option RawExpr) :
    Ends fl (fun _ fl' => fl'.inLoop = fl.inLoop) (notAny ks c) := by
  have flags : ∀ fl : LoopFlags, Ends fl (fun _ fl' => fl'.inLoop = fl.inLoop)
      (ks.mapM fun k => do pure (RawExpr.unop .not (.name (← LoopFlags.flag k)))) := by
    induction ks with
    | nil => exact fun _ => ends_pure _ rfl
    | cons k ks ih =>
      intro fl
      simp only [List.mapM_cons, bind_assoc, pure_bind]
      exact ends_bind (ends_flag k) fun _ _ h => ends_bind (ih _) fun _ _ h' =>
        ends_pure _ (h'.trans h)
  refine ends_bind (flags fl) fun _ _ h => ?_
  split <;> exact ends_pure _ h

end Calls

/-- What a closed loop reports, in (`i = true`) or outside another: at most `return`. -/
def Closed (i : Bool) (ab : List Abrupt) : Prop := ab = [] ∨ i = true ∧ ab = [.ret]

set_option hygiene false in
/-- To the next join point `h`, over any statements so far. -/
local macro "walk " h:term : tactic => `(tactic| (
  intros
  repeat' first
    | split
    | rw [pure_bind]
    | dsimp only
    | with_reducible refine ends_bind (ends_notAny _ _) fun _ _ _ => ?_
    | with_reducible refine ends_get _ ?_
    | with_reducible refine ends_set _ _ ?_
    | ((with_reducible apply $h) <;> (repeat' first
        | assumption | exact flag _ _ _ | exact set _ _ _ | exact hg _ | apply add); done)))

variable {N : Bool → RawStmt → Prop}

/-- Finishing a loop, whose lowered body `R` is about, keeps `N` if its parts do (`H`). -/
private theorem ends_loopFinish [FreshNames] (ok : Allows N) {H : Prop} (spec : RawLoopSpec)
    (c : RawExpr) (init upd : List RawStmt) (isDo : Bool) (outer : LoopFlags)
    {x : LowerM (List RawStmt × List Abrupt)} (hi : H → All N outer.inLoop init)
    (hu : H → All N true upd)
    (h : ∀ fl : LoopFlags, fl.inLoop = true → Ends fl (fun v _ => H → All N true v.1) x) :
    Ends outer (fun v fl => (fl.inLoop = outer.inLoop ∧ (H → All N outer.inLoop [v.1])) ∧
      Closed outer.inLoop v.2) (loopFinish spec c init upd isDo x) := by
  refine ends_get _ (ends_set _ _ (ends_bind (h _ rfl) fun ⟨body, ab⟩ flb hb => ?_))
  let G := fun i ss => H → All N i ss
  have one : ∀ {i s}, Holds N i s → G i [s] := fun h _ => all_one h
  have flag : ∀ i x b, G i [.declBool x b] := fun _ _ _ =>
    one (holds_new ok nofun)
  have set : ∀ i x b, G i [.setBool x b] := fun _ _ _ =>
    one (holds_new ok nofun)
  have add : ∀ {i a b}, G i a → G i b → G i (a ++ b) := fun h k on t ht =>
    (List.mem_append.mp ht).elim (h on t) (k on t)
  have hg : ∀ g, G true [.ite g upd []] := fun g on => one (holds_ite ok g (hu on)) on
  have hn : G true [] := fun _ => nofun
  have loop : ∀ {spec c d}, G true d → G outer.inLoop [.loop spec c d] := fun hd on =>
    all_one (holds_new ok (List.forall_mem_singleton.mpr (by simpa [isLoop] using hd on)))
  have block : ∀ {a}, G outer.inLoop a → G outer.inLoop [.block a] := fun ha on =>
    one (holds_block ok (ha on)) on
  change G true body at hb; change G _ init at hi; change G true upd at hu
  generalize hQ : (fun (v : RawStmt × List Abrupt) (fl : LoopFlags) =>
    (fl.inLoop = outer.inLoop ∧ (H → All N outer.inLoop [v.1])) ∧ Closed outer.inLoop v.2) = Q
  dsimp -zeta only
  extract_lets exits before iter cond heads returns ab' j2 j1 j0
  have h2 : ∀ a b c d y fl, G outer.inLoop a → G true d → Ends fl Q (j2 a b c d y) := by
    intro a b c d y fl ha hd
    simp -zeta only [j2]
    extract_lets j3
    have h3 : ∀ a b c y fl, G outer.inLoop a → Ends fl Q (j3 a b c y) := by
      intro a b c y fl ha
      simp -zeta only [j3]
      refine ends_get _ ?_
      extract_lets retX j5 j4
      have h5 : ∀ a b y fl, G outer.inLoop a → Ends fl Q (j5 a b y) := by
        intro a b y fl ha
        simp -zeta only [j5]
        extract_lets spec' w j7 j6
        have hw : G outer.inLoop [w] := loop hd
        have h7 : ∀ a y fl, G outer.inLoop a → Ends fl Q (j7 a y) := by
          intro a y fl ha
          simp -zeta only [j7]
          refine ends_set _ _ ?_
          have hab : ab' = if returns then [Abrupt.ret] else [] := rfl
          have tail : outer.inLoop = false → ∀ r, G outer.inLoop [w, .ite r [.ret none] []] :=
            fun off r => add hw (one (holds_ite ok r (all_one
              (.mk (ok _ _ trivial (by simp [ReturnNode, off])) nofun))))
          clear_value returns w
          subst hQ
          dsimp only
          cases returns <;> cases ho : outer.inLoop <;> simp only [hab, ho] at tail hw ha block ⊢ <;>
            repeat' first
              | split
              | rw [pure_bind]
              | exact ends_pure _ ⟨⟨rfl, hw⟩, by simp_all [Closed]⟩
              | exact ends_pure _ ⟨⟨rfl, block (add ha hw)⟩, by simp_all [Closed]⟩
              | exact ends_pure _ ⟨⟨rfl, block (add ha (tail (by trivial) _))⟩, by simp_all [Closed]⟩
        clear_value j7
        have h6 : ∀ a y fl, G outer.inLoop a → Ends fl Q (j6 a y) := by
          simp -zeta only [j6]; walk h7
        clear_value j6
        walk h6
      clear_value j5
      have h4 : ∀ a b y fl, G outer.inLoop a → Ends fl Q (j4 a b y) := by
        simp -zeta only [j4]; walk h5
      clear_value j4
      walk h4
    clear_value j3
    walk h3
  clear_value j2
  have h1 : ∀ a b c d y fl, G outer.inLoop a → G true d → Ends fl Q (j1 a b c d y) := by
    simp -zeta only [j1]; walk h2
  clear_value j1
  have h0 : ∀ a b c d y fl, G outer.inLoop a → G true d → Ends fl Q (j0 a b c d y) := by
    simp -zeta only [j0]; walk h1
  clear_value j0
  split
  · refine ends_bind (ends_any _) fun _ _ _ => ?_
    walk h0
  · walk h0

/-- Return lowering only assigns. -/
private theorem lowerReturn_all (ok : Allows N) (rs : List String) (e : RawExpr)
    (pre : List RawStmt) (h : lowerReturn rs e = .ok pre) : All N true pre := by
  unfold lowerReturn at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact all_one
        (holds_new ok nofun))
    | (cases h; intro t ht; obtain ⟨⟨n, e⟩, _, rfl⟩ := List.mem_map.mp ht
       exact holds_new ok nofun)

/-- The walk's postcondition: the loop flag is back, and the output keeps `N`. -/
private abbrev Post (N : Bool → RawStmt → Prop) (i : Bool) (inp out : List RawStmt)
    (fl : LoopFlags) : Prop := fl.inLoop = i ∧ Keeps N i inp out

variable {L : ListCalls} {P : StmtCalls}
  (hL : ∀ fl rs ss, Ends fl (fun v => Post N fl.inLoop ss v.1) (L rs ss))
  (hP : ∀ fl rs s, Ends fl (fun v => Post N fl.inLoop [s] [v.1]) (P rs s))
include hL

private theorem ends_list [FreshNames] (ok : Allows N)
    (hP : ∀ fl rs s, Ends fl (fun v => Post N fl.inLoop [s] [v.1]) (P rs s)) (fl : LoopFlags)
    (rs : Option (List String)) (ss : List RawStmt) :
    Ends fl (fun v => Post N fl.inLoop ss v.1) (LowerKernel.listStep L P rs ss) := by
  cases ss with
  | nil => exact ends_pure _ ⟨rfl, fun _ => nofun⟩
  | cons s ss =>
    refine ends_bind (hP fl rs s) fun ⟨s', ab⟩ fl1 ⟨e1, f1⟩ => ?_
    have rest := hL fl1 rs ss
    rw [e1] at rest
    have last : Keeps N fl.inLoop (s :: ss) [s'] := fun a =>
      f1 (all_one (a s (.head _)))
    dsimp only at f1 ⊢
    split
    · exact ends_bind rest fun _ _ ⟨e2, f2⟩ => ends_pure _ ⟨e2, keeps_cons f1 f2⟩
    · split
      · exact ends_pure _ ⟨e1, last⟩
      · refine ends_bind rest fun ⟨ss', ab'⟩ fl2 ⟨e2, f2⟩ => ?_
        dsimp only at f2 ⊢
        split
        · exact ends_pure _ ⟨e2, last⟩
        · exact ends_bind (ends_notAny ab none) fun g _ e3 => ends_pure _ ⟨e3.trans e2,
            keeps_cons f1 fun a => all_one (holds_ite ok g (f2 a))⟩

/-- The next call of `L`, its flags read back to the first ones. -/
private theorem ends_call {α : Type} {fl : LoopFlags} {i : Bool} (at_ : fl.inLoop = i)
    {rs : Option (List String)} {ss : List RawStmt} {Q : α → LoopFlags → Prop}
    {f : List RawStmt × List Abrupt → LowerM α}
    (h : ∀ v fl', fl'.inLoop = i → Keeps N i ss v.1 → Ends fl' Q (f v)) :
    Ends fl Q (L rs ss >>= f) :=
  ends_bind (at_ ▸ hL fl rs ss) fun v fl' q => h v fl' q.1 q.2

private theorem ends_stmt [FreshNames] (ok : Allows N)
    (hP : ∀ fl rs s, Ends fl (fun v => Post N fl.inLoop [s] [v.1]) (P rs s)) (fl : LoopFlags)
    (rs : Option (List String)) (s : RawStmt) :
    Ends fl (fun v => Post N fl.inLoop [s] [v.1]) (LowerKernel.stmtStep L P rs s) := by
  have jump : ∀ {i s x pre}, All N i pre → Keeps N i [s] [.block (pre ++ [.setBool x true])] :=
    fun h _ => all_one (holds_block ok (List.forall_mem_append.mpr
      ⟨h, all_one (holds_new ok nofun)⟩))
  cases s <;> simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside, LowerKernel.stmtInside,
    bind_assoc, pure_bind, bind_pure, if_true, if_false, Bool.false_eq_true]
  case whileLoop | forLoop | doWhile | loop => exact hP fl rs _
  all_goals
    refine ends_get _ ?_
    cases i : fl.inLoop <;> simp only [Bool.false_eq_true, if_true, if_false, bind_pure, not_true,
      not_false_eq_true, pure_bind]
  case brk.false | cont.false => exact ends_throw _
  case brk.true | cont.true =>
    exact ends_bind (ends_flag _) fun _ _ e => ends_pure _ ⟨e.trans i, fun _ =>
      all_one (holds_new ok nofun)⟩
  case ret.false => exact ends_pure _ ⟨i, fun _ => all_one
    (.mk (ok _ _ trivial nofun) nofun)⟩
  case ret.true e =>
    split
    · cases e with
      | none => exact ends_bind (ends_flag _) fun _ _ e =>
          ends_pure _ ⟨e.trans i, jump (pre := []) nofun⟩
      | some e => exact ends_lift _ _ fun pre hp => ends_bind (ends_flag _) fun _ _ e =>
          ends_pure _ ⟨e.trans i, jump (lowerReturn_all ok _ _ _ hp)⟩
    · exact ends_throw _
  case block.false b | unchecked.false b | checked.false _ b
      | block.true b | unchecked.true b | checked.true _ b =>
    exact ends_call hL i fun v _ e f =>
      ends_pure _ ⟨e, keeps_node ok [(b, v.1)] rfl rfl (by simpa using f)⟩
  case ite.false _ t e | ite.true _ t e =>
    exact ends_call hL i fun v _ e1 f => ends_call hL e1 fun w _ e2 g => ends_pure _
      ⟨e2, keeps_node ok [(t, v.1), (e, w.1)] rfl rfl (by simpa using ⟨f, g⟩)⟩
  case tryCall.false ok' err _ pnc other =>
    exact ends_call hL i fun a _ e1 f1 => ends_call hL e1 fun b _ e2 f2 => ends_call hL e2
      fun c _ e3 f3 => ends_call hL e3 fun d _ e4 f4 => ends_pure _ ⟨e4, keeps_node ok
        [(ok', a.1), (err, b.1), (pnc, c.1), (other, d.1)] rfl rfl (by simpa using ⟨f1, f2, f3, f4⟩)⟩
  case tryCall.true ok' err _ pnc other =>
    split
    · exact ends_throw _
    · refine ends_get _ (ends_set _ _ (ends_bind (R := fun v _ => Keeps N true [_] [v.1]) ?_
        fun _ _ q => ends_set _ _ (ends_pure _ ⟨i, q⟩)))
      exact ends_call hL rfl fun a _ e1 f1 => ends_call hL e1 fun b _ e2 f2 => ends_call hL e2
        fun c _ e3 f3 => ends_call hL e3 fun d _ _ f4 => ends_pure _ (keeps_node ok
          [(ok', a.1), (err, b.1), (pnc, c.1), (other, d.1)] rfl rfl (by simpa using ⟨f1, f2, f3, f4⟩)
          (hj := .inr ⟨rfl, rfl⟩))
  all_goals exact ends_pure _ ⟨i, keeps_node (j := _) ok [] rfl rfl nofun⟩

private theorem ends_loop [FreshNames] (ok : Allows N)
    (hP : ∀ fl rs s, Ends fl (fun v fl' => Post N fl.inLoop [s] [v.1] fl' ∧ Closed fl.inLoop v.2)
      (P rs s)) (fl : LoopFlags) (rs : Option (List String)) (s : RawStmt) :
    Ends fl (fun v fl' => Post N fl.inLoop [s] [v.1] fl' ∧ Closed fl.inLoop v.2)
      (LowerKernel.loopStep L P rs s) := by
  rw [← factoredStep_eq]
  unfold factoredStep
  rcases parts : loopParts s with ⟨spec, c, init, upd, body, isDo⟩
  dsimp only
  split
  · next g =>
    simpa only [bind_pure] using ends_mono (hP fl rs (loopRewrite s)) fun v _ q =>
      ⟨⟨q.1.1, fun a => q.1.2 (all_one
        (input_rewrite g (a s (.head _))))⟩, q.2⟩
  · have sub : All (Input N) fl.inLoop [s] →
        All N fl.inLoop init ∧ All N true upd ∧ All (Input N) true body := by
      intro a
      obtain ⟨⟨h, _⟩, k⟩ := a s (.head _)
      cases s <;> simp only [loopParts, Prod.mk.injEq] at parts <;>
        obtain ⟨-, -, rfl, rfl, rfl, -⟩ := parts <;>
        simp_all [Header, All, RawStmt.blocks, isLoop]
    exact ends_loopFinish ok spec c init upd isDo fl (fun a => (sub a).1) (fun a => (sub a).2.1)
      fun fl' on => ends_mono (hL fl' rs body) fun _ _ q a => (on ▸ q.2) (sub a).2.2

omit hL
/-- The walk, over the lowerer's depth induction (`derive`). -/
private theorem ends_derive [FreshNames] (ok : Allows N) (depth : Nat) :
    (∀ fl rs ss, Ends fl (fun v => Post N fl.inLoop ss v.1) ((derive depth).list rs ss)) ∧
    (∀ fl rs s, Ends fl (fun v => Post N fl.inLoop [s] [v.1]) ((derive depth).stmt rs s)) ∧
    (∀ fl rs s, Ends fl (fun v fl' => Post N fl.inLoop [s] [v.1] fl' ∧ Closed fl.inLoop v.2)
      ((derive depth).loop rs s)) := by
  induction depth with
  | zero => exact ⟨fun _ _ _ => ends_throw _, fun _ _ _ => ends_throw _, fun _ _ _ => ends_throw _⟩
  | succ depth ih =>
    obtain ⟨hL, hS, hP⟩ := ih
    exact ⟨ends_list hL ok hS, ends_stmt hL ok fun fl rs s => ends_mono (hP fl rs s) fun _ _ q => q.1,
      ends_loop hL ok hP⟩

/-! ## The producer -/

variable [FreshNames] {rs : Option (List String)} {ss out : List RawStmt} {sc : ElabScope}
  {st st' : ECtx × Nat} {memo memo' : CallMemo}

/-- What the walk says of a successful run of `lowerLoops`, for any `N` it allows. -/
theorem lowerLoops_keeps (ok : Allows N)
    (run : (((lowerLoops rs ss).run sc).run st).run memo = .ok ((out, st'), memo')) :
    Keeps N false ss out := by
  have key := (ends_derive ok (listMeasure ss + 1)).1 {} rs ss
  rw [derive_list_eq_lowerList _ rs ss (Nat.lt_succ_self _)] at key
  unfold Ends at key
  change (do let r ← (do let p ← lowerList rs ss {} sc st memo; pure ((p.1.1.1, p.1.2), p.2) :
    Except String _); pure ((r.1.1.1, r.1.2), r.2)) = _ at run
  cases h : lowerList rs ss {} sc st memo with
  | error why => rw [h] at run; cases run
  | ok v => rw [h] at run; cases run; exact (key _ _ _ _ _ _ _ h).2

/-- **(3)** What `lowerLoops` returns has no `while`, `for`, `do … while`, `break` or `continue`, at
any scope, state and return slots, if the input's `for` headers, which it copies, have none. -/
theorem lowerLoops_structured (headers : Headers StructuredNode ss)
    (run : (((lowerLoops rs ss).run sc).run st).run memo = .ok ((out, st'), memo')) :
    Structured out :=
  lowerLoops_keeps (fun _ _ h _ => h) run fun s hs =>
    (headers s hs).both (fun _ _ h _ => ⟨h, fun _ _ _ _ _ => id⟩) (headers s hs)

/-- **(4)** What `lowerLoops` returns has no `return` in a loop, if the input's `for` headers put
none there and the input has no `try` in a loop. -/
theorem lowerLoops_noReturnInLoop (headers : Headers ReturnNode ss) (noTry : NoTryInLoop ss)
    (run : (((lowerLoops rs ss).run sc).run st).run memo = .ok ((out, st'), memo')) :
    NoReturnInLoop out :=
  lowerLoops_keeps (fun _ _ _ h => h) run fun s hs => (headers s hs).both
    (fun _ _ h k => ⟨h, fun on t => by simp [k on] at t⟩) (noTry s hs)

/-- **(5)** Once a loop is closed, the kinds reported are none or, in another loop, `return` alone:
never `break` or `continue`. No premise on the input. -/
theorem lowerLoop_abrupt {s out : RawStmt} {ab : List Abrupt} {fl fl' : LoopFlags}
    (run : ((((lowerLoop rs s).run fl).run sc).run st).run memo =
      .ok ((((out, ab), fl'), st'), memo')) :
    (ab = [] ∨ fl.inLoop = true ∧ ab = [.ret]) ∧ .brk ∉ ab ∧ .cnt ∉ ab := by
  have key := (ends_derive (N := fun _ _ => True) (fun _ _ _ _ => trivial) (loopMeasure s + 1)).2.2 fl rs s
  rw [derive_loop_eq_lowerLoop _ rs s (Nat.lt_succ_self _)] at key
  unfold Ends at key
  have kinds := (key _ _ _ _ _ _ _ run).2
  refine ⟨kinds, ?_⟩
  rcases kinds with h | ⟨_, h⟩ <;> cases h <;> decide

#print axioms lowerLoops_structured
#print axioms lowerLoops_noReturnInLoop
#print axioms lowerLoop_abrupt

end Solidity.Correctness.Lowering.Loops.OutputShape
