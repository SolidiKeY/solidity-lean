import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.Receipts

/-! Loop-flag provenance for the standalone raw loop lowerer. One walk over the
finite lowerer induction carries, through every constructor, nested loop entry,
return sharing, restoration and `try` isolation: the cache bound on the brk/cnt/ret
slots, and the fact that every name the emitted syntax declares or binds, at any
depth, is one the input already had or a supported flag spelling (`first`, `brk`,
`cnt`, `ret`) at an index of the run's counter interval. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopProvenance

open Solidity.LowerKernel
open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags
open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites

/-- Every name the statement declares or binds, at any depth, satisfies `q`. -/
def Ok (q : String → Prop) (s : RawStmt) : Prop :=
  ∀ x ∈ s.flatMapDeep (fun t => t.declared?.toList ++ t.binds), q x
/-- The same for every statement of a block. -/
def OkL (q : String → Prop) (ss : List RawStmt) : Prop := ∀ t ∈ ss, Ok q t

private theorem swap {q : String → Prop} {f : RawStmt → List String} {b : List RawStmt} :
    (∀ x t, t ∈ b → x ∈ f t → q x) ↔ ∀ t, t ∈ b → ∀ x, x ∈ f t → q x :=
  ⟨fun h t ht x hx => h x t ht hx, fun h x t ht hx => h t ht x hx⟩

/-- The statement's own names, and each of its blocks. -/
theorem ok_iff (q : String → Prop) (s : RawStmt) :
    Ok q s ↔ (∀ x, s.declared? = some x ∨ x ∈ s.binds → q x) ∧ ∀ b ∈ s.blocks, OkL q b := by
  cases s <;> rw [Ok, RawStmt.flatMapDeep] <;>
    first
      | (intros; contradiction)
      | simp only [RawStmt.blocks, OkL, Ok, List.mem_append, List.mem_flatMap, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq, List.append_nil, or_imp, forall_and,
          Option.mem_toList, forall_exists_index, and_imp, and_true, implies_true, false_imp_iff,
          swap]

/-- Admitted by `P`, or a generated loop flag: a supported base at an index in `[floor, n)`. -/
def Gen [FreshNames] (P : String → Prop) (floor n : Nat) (x : String) : Prop :=
  P x ∨ ∃ base ∈ ["first", "brk", "cnt", "ret"], ∃ i, floor ≤ i ∧ i < n ∧ x = FreshNames.name base i

theorem Gen.up [FreshNames] {P : String → Prop} {floor n m : Nat} {x : String}
    (g : Gen P floor n x) (le : n ≤ m) : Gen P floor m x :=
  g.imp id fun ⟨b, hb, i, lo, hi, eq⟩ => ⟨b, hb, i, lo, Nat.lt_of_lt_of_le hi le, eq⟩
theorem Ok.up [FreshNames] {P : String → Prop} {floor n m : Nat} {s : RawStmt}
    (g : Ok (Gen P floor n) s) (le : n ≤ m) : Ok (Gen P floor m) s := fun x hx => (g x hx).up le
theorem OkL.up [FreshNames] {P : String → Prop} {floor n m : Nat} {ss : List RawStmt}
    (g : OkL (Gen P floor n) ss) (le : n ≤ m) : OkL (Gen P floor m) ss := fun t ht => (g t ht).up le
theorem Ok.gen [FreshNames] {P : String → Prop} {floor n : Nat} {s : RawStmt} (h : Ok P s) :
    Ok (Gen P floor n) s := fun x hx => .inl (h x hx)
theorem OkL.gen [FreshNames] {P : String → Prop} {floor n : Nat} {ss : List RawStmt}
    (h : OkL P ss) : OkL (Gen P floor n) ss := fun t ht => (h t ht).gen

theorem okL_nil {q : String → Prop} : OkL q [] := fun _ h => nomatch h
theorem okL_cons {q : String → Prop} {s : RawStmt} {ss : List RawStmt} (h : Ok q s)
    (hs : OkL q ss) : OkL q (s :: ss) :=
  fun t ht => (List.mem_cons.mp ht).elim (fun e => e ▸ h) (hs t)
theorem okL_append {q : String → Prop} {a b : List RawStmt} (ha : OkL q a) (hb : OkL q b) :
    OkL q (a ++ b) := fun t ht => (List.mem_append.mp ht).elim (ha t) (hb t)

/-- A statement that declares and binds nothing of its own, its blocks admitted. -/
theorem ok_node {q : String → Prop} {s : RawStmt} (h1 : s.declared? = none) (h2 : s.binds = [])
    (hk : ∀ b ∈ s.blocks, OkL q b) : Ok q s :=
  (ok_iff q s).mpr ⟨by intro y hy; simp [h1, h2] at hy, hk⟩
theorem ok_ret {q : String → Prop} (e : Option RawExpr) : Ok q (.ret e) :=
  ok_node rfl rfl (by simp [RawStmt.blocks])
theorem ok_setBool {q : String → Prop} (x : String) (b : Bool) : Ok q (.setBool x b) :=
  ok_node rfl rfl (by simp [RawStmt.setBool, RawStmt.blocks])
theorem ok_declBool {q : String → Prop} {x : String} (b : Bool) (h : q x) : Ok q (.declBool x b) :=
  (ok_iff q _).mpr ⟨by intro y hy; simp [RawStmt.declBool, RawStmt.declared?, RawStmt.binds] at hy
                       exact hy ▸ h, by simp [RawStmt.declBool, RawStmt.blocks]⟩
theorem ok_block {q : String → Prop} {b : List RawStmt} (h : OkL q b) : Ok q (.block b) :=
  ok_node rfl rfl (by simpa [RawStmt.blocks] using h)
theorem ok_unchecked {q : String → Prop} {b : List RawStmt} (h : OkL q b) : Ok q (.unchecked b) :=
  ok_node rfl rfl (by simpa [RawStmt.blocks] using h)
theorem ok_checked {q : String → Prop} {o : OFMode} {b : List RawStmt} (h : OkL q b) :
    Ok q (.checked o b) := ok_node rfl rfl (by simpa [RawStmt.blocks] using h)
theorem ok_ite {q : String → Prop} {c : RawExpr} {t e : List RawStmt} (ht : OkL q t)
    (he : OkL q e) : Ok q (.ite c t e) := ok_node rfl rfl (by simpa [RawStmt.blocks] using ⟨ht, he⟩)
theorem ok_loop {q : String → Prop} {a : RawLoopSpec} {c : RawExpr} {b : List RawStmt}
    (h : OkL q b) : Ok q (.loop a c b) := ok_node rfl rfl (by simpa [RawStmt.blocks] using h)
theorem ok_try [FreshNames] {P : String → Prop} {floor n : Nat} {e : RawExpr} {g : String}
    {as : List RawExpr} {rets : List (RawTy × String)} {code : Option String}
    {a b c d a' b' c' d' : List RawStmt} (old : Ok P (.tryCall e g as rets a b code c d))
    (ha : OkL (Gen P floor n) a') (hb : OkL (Gen P floor n) b') (hc : OkL (Gen P floor n) c')
    (hd : OkL (Gen P floor n) d') : Ok (Gen P floor n) (.tryCall e g as rets a' b' code c' d') :=
  (ok_iff _ _).mpr ⟨fun y hy => .inl (((ok_iff _ _).mp old).1 y hy),
    by simpa [RawStmt.blocks] using ⟨ha, hb, hc, hd⟩⟩
/-- The synthetic rewrite of an effectful `while` condition adds no name. -/
theorem ok_rewrite {q : String → Prop} (spec : RawLoopSpec) (c : RawExpr) {body : List RawStmt}
    (h : OkL q body) :
    Ok q (.whileLoop spec (.bool true) [.ite (.unop .not c) [.brk] [], .block body]) :=
  ok_node rfl rfl (by simpa [RawStmt.blocks] using okL_cons (ok_ite (okL_cons
    (ok_node rfl rfl (by simp [RawStmt.blocks])) okL_nil) okL_nil) (okL_cons (ok_block h) okL_nil))

/-- Return lowering only assigns. -/
theorem lowerReturn_ok {q : String → Prop} (rs : List String) (e : RawExpr) (pre : List RawStmt)
    (h : lowerReturn rs e = .ok pre) : OkL q pre := by
  have leaf : ∀ s : RawStmt, s.declared? = none → s.binds = [] → s.blocks = [] → Ok q s :=
    fun s h1 h2 h3 => ok_node h1 h2 (by simp [h3])
  have one : ∀ s : RawStmt, s.declared? = none → s.binds = [] → s.blocks = [] → OkL q [s] :=
    fun s h1 h2 h3 => okL_cons (leaf s h1 h2 h3) okL_nil
  unfold lowerReturn at h
  split at h
  case h_4 =>
    split at h
    · cases h
    · split at h <;> cases h
      · exact one _ (by simp [RawStmt.declared?]) (by simp [RawStmt.binds]) (by simp [RawStmt.blocks])
      · intro t ht
        obtain ⟨⟨n, e⟩, _, rfl⟩ := List.mem_map.mp ht
        exact leaf _ (by simp [RawStmt.declared?]) (by simp [RawStmt.binds]) (by simp [RawStmt.blocks])
  all_goals first
    | (cases h; exact one _ (by simp [RawStmt.declared?]) (by simp [RawStmt.binds]) (by simp [RawStmt.blocks]))
    | cases h

/-- A cached flag is a generated name of the interval. -/
theorem cached_gen [FreshNames] {P : String → Prop} {floor n : Nat} {fl : LoopFlags}
    (held : CacheBetween floor n fl) (k : Abrupt) (x : String) (slot : selected k fl = some x) :
    Gen P floor n x := by
  have between : FlagBetween floor n (base k) (selected k fl) := by
    cases k
    · exact held.2.1
    · exact held.2.2.1
    · exact held.2.2.2
  rw [slot] at between
  obtain ⟨i, above, below, rfl⟩ := between
  exact .inr ⟨base k, by cases k <;> simp [base], i, above, below, rfl⟩

/-- From a counter `c` and flags `fl`, a successful run keeps locals and memo, never
lowers the counter, keeps the cache inside `[floor, counter)` and ends in `R`. -/
private def Em [FreshNames] {α : Type} (floor c : Nat) (fl : LoopFlags)
    (R : Nat → α → LoopFlags → Prop) (x : LowerM α) : Prop :=
  ∀ scope locals memo value final after cache,
    ((((x.run fl).run scope).run (locals, c)).run memo) = .ok (((value, final), after), cache) →
    after.1 = locals ∧ cache = memo ∧ c ≤ after.2 ∧ CacheBetween floor after.2 final ∧
      R after.2 value final

private theorem em_pure [FreshNames] {α : Type} {floor c : Nat} {fl : LoopFlags}
    {R : Nat → α → LoopFlags → Prop} (a : α) (held : CacheBetween floor c fl) (h : R c a fl) :
    Em floor c fl R (pure a : LowerM α) := by
  intro scope locals memo value final after cache run
  cases run
  exact ⟨rfl, rfl, Nat.le_refl _, held, h⟩

private theorem em_throw [FreshNames] {α : Type} {floor c : Nat} {fl : LoopFlags}
    {R : Nat → α → LoopFlags → Prop} (why : String) : Em floor c fl R (throw why : LowerM α) := by
  intro scope locals memo value final after cache run
  cases run

private theorem em_throw_bind [FreshNames] {α β : Type} {floor c : Nat} {fl : LoopFlags}
    {R : Nat → β → LoopFlags → Prop} (why : String) (f : α → LowerM β) :
    Em floor c fl R ((throw why : LowerM α) >>= f) := by
  intro scope locals memo value final after cache run
  cases run

private theorem em_bind [FreshNames] {α β : Type} {floor c : Nat} {fl : LoopFlags}
    {R : Nat → α → LoopFlags → Prop} {S : Nat → β → LoopFlags → Prop} {x : LowerM α}
    {f : α → LowerM β} (hx : Em floor c fl R x)
    (hf : ∀ a n fl', c ≤ n → CacheBetween floor n fl' → R n a fl' → Em floor n fl' S (f a)) :
    Em floor c fl S (x >>= f) := by
  intro scope locals memo value final after cache run
  obtain ⟨a, mid, st, m, child, finish⟩ :=
    (run_bind_success_iff x f fl final scope (locals, c) after memo cache value).mp run
  rcases st with ⟨locals1, c1⟩
  obtain ⟨h1, h2, le, held, r⟩ := hx scope locals memo a mid _ m child
  dsimp only at h1 le held r
  subst h1 h2
  obtain ⟨g1, g2, le', held', s⟩ := hf a c1 mid le held r scope _ _ value final after cache finish
  exact ⟨g1, g2, Nat.le_trans le le', held', s⟩

private theorem em_get_bind [FreshNames] {α : Type} {floor c : Nat} {fl : LoopFlags}
    {R : Nat → α → LoopFlags → Prop} (f : LoopFlags → LowerM α) (hf : Em floor c fl R (f fl)) :
    Em floor c fl R (get >>= f) := hf

private theorem em_set_bind [FreshNames] {α : Type} {floor c : Nat} {fl : LoopFlags}
    {R : Nat → α → LoopFlags → Prop} (new : LoopFlags) (f : PUnit → LowerM α)
    (hf : Em floor c new R (f PUnit.unit)) : Em floor c fl R (set new >>= f) := hf

/-- The `first` capture, the only capture the walk meets, takes the current index. -/
private theorem em_capture_bind [FreshNames] {α : Type} {floor c : Nat} {fl : LoopFlags}
    {R : Nat → α → LoopFlags → Prop} (f : Var → LowerM α)
    (hf : Em floor (c + 1) fl R (f (.fresh "first" c))) :
    Em floor c fl R ((show LowerM Var from freshCapture "first") >>= f) := by
  intro scope locals memo value final after cache run
  rw [run_bind_ok _ _ fl fl scope (locals, c) (locals, c + 1) memo memo (.fresh "first" c) rfl] at run
  obtain ⟨g1, g2, le, rest⟩ := hf scope locals memo value final after cache run
  exact ⟨g1, g2, Nat.le_of_succ_le le, rest⟩

private theorem em_lift_bind [FreshNames] {α β : Type} {floor c : Nat} {fl : LoopFlags}
    {R : Nat → β → LoopFlags → Prop} (x : Except String α) (f : α → LowerM β)
    (hf : ∀ a, x = .ok a → Em floor c fl R (f a)) :
    Em floor c fl R ((show LowerM α from liftM (ElabM.lift x)) >>= f) := by
  cases x with
  | error why => exact em_throw why
  | ok a => exact hf a rfl

/-- The real abrupt-flag site, reusing or allocating: its slot is filled, none cleared. -/
private theorem em_flag [FreshNames] {floor c : Nat} {fl : LoopFlags} (k : Abrupt)
    (held : CacheBetween floor c fl) :
    Em floor c fl (fun _ x fl' => selected k fl' = some x ∧
      ∀ k', (selected k' fl).isSome → (selected k' fl').isSome) (LoopFlags.flag k) := by
  intro scope locals memo value final after cache run
  rcases after with ⟨locals', stop⟩
  have cached := (flag_cache_between floor c k fl final scope locals locals' memo cache value stop
    held run).1
  rw [flag_run] at run
  split at run <;> cases run
  · exact ⟨rfl, rfl, Nat.le_refl _, cached, by assumption, fun _ h => h⟩
  · refine ⟨rfl, rfl, Nat.le_succ _, cached, by cases k <;> rfl, fun k' h => ?_⟩
    cases k <;> cases k' <;> first | exact h | rfl

private theorem em_flags [FreshNames] {floor : Nat} (ks : List Abrupt) :
    ∀ c fl, CacheBetween floor c fl → Em floor c fl (fun _ _ fl' =>
      (∀ k, (selected k fl).isSome → (selected k fl').isSome) ∧ ∀ k ∈ ks, (selected k fl').isSome)
      (ks.mapM fun k => do pure (RawExpr.unop .not (.name (← LoopFlags.flag k)))) := by
  induction ks with
  | nil => exact fun c fl held => em_pure _ held ⟨fun _ h => h, fun _ h => nomatch h⟩
  | cons k ks ih =>
    intro c fl held
    rw [List.mapM_cons, bind_assoc]
    refine em_bind (em_flag k held) ?_
    rintro x n fl1 le held1 ⟨slot, keep1⟩
    rw [pure_bind]
    refine em_bind (ih n fl1 held1) ?_
    rintro gs m fl2 le2 held2 ⟨keep2, all⟩
    refine em_pure _ held2 ⟨fun k' h => keep2 k' (keep1 k' h), fun k' hk' => ?_⟩
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact keep2 _ (by rw [slot]; rfl)
    · exact all k' hk'

/-- The guard visits every flag of `ks`, leaving each slot filled. -/
private theorem em_notAny [FreshNames] {floor c : Nat} {fl : LoopFlags} (ks : List Abrupt)
    (cond : Option RawExpr) (held : CacheBetween floor c fl) :
    Em floor c fl (fun _ _ fl' => ∀ k ∈ ks, (selected k fl').isSome) (notAny ks cond) := by
  unfold notAny
  refine em_bind (em_flags ks c fl held) ?_
  rintro gs n fl' le held' ⟨_, all⟩
  split <;> exact em_pure _ held' all

/-- Isolation runs from an empty cache and restores the caller's flags. -/
private theorem em_outside [FreshNames] {α : Type} {floor c : Nat} {fl : LoopFlags}
    {R S : Nat → α → LoopFlags → Prop} (x : LowerM α) (held : CacheBetween floor c fl)
    (hx : CacheBetween floor c {} → Em floor c {} R x) (post : ∀ n a f, R n a f → S n a fl) :
    Em floor c fl S (LowerM.outside x) := by
  intro scope locals memo value final after cache run
  rw [outside_run] at run
  cases child : ((((x.run {}).run scope).run (locals, c)).run memo) with
  | error why => simp only [child, Except.map] at run; cases run
  | ok receipt =>
    rcases receipt with ⟨⟨⟨a, flags⟩, st⟩, m⟩
    simp only [child, Except.map] at run
    obtain ⟨g1, g2, le, _, r⟩ := hx ⟨held.1, trivial, trivial, trivial⟩ scope locals memo a flags st m child
    cases run
    exact ⟨g1, g2, le, held.mono le, post _ _ _ r⟩

private theorem restore_between [FreshNames] {floor n : Nat} (outer fl : LoopFlags)
    (ho : CacheBetween floor n outer) (hf : CacheBetween floor n fl) :
    CacheBetween floor n { outer with ret := if !outer.inLoop then outer.ret else fl.ret } := by
  refine ⟨ho.1, ho.2.1, ho.2.2.1, ?_⟩
  dsimp only
  split
  · exact ho.2.2.2
  · exact hf.2.2.2

/-- Postconditions of the walk: emitted names admitted at the final counter. -/
private abbrev RL [FreshNames] (P : String → Prop) (floor : Nat) :
    Nat → List RawStmt × List Abrupt → LoopFlags → Prop := fun n v _ => OkL (Gen P floor n) v.1
private abbrev RS [FreshNames] (P : String → Prop) (floor : Nat) :
    Nat → RawStmt × List Abrupt → LoopFlags → Prop := fun n v _ => Ok (Gen P floor n) v.1

attribute [local irreducible] Em

set_option hygiene false in
scoped macro "held_tac" : tactic => `(tactic|
  first | assumption | exact CacheBetween.mono (by assumption) (by omega))
set_option hygiene false in
scoped macro "ok_tac" : tactic => `(tactic|
  repeat' first
    | assumption
    | exact Ok.gen (by assumption)
    | exact OkL.gen (by assumption)
    | exact Ok.up (by assumption) (by omega)
    | exact OkL.up (by assumption) (by omega)
    | exact lowerReturn_ok _ _ _ (by assumption)
    | apply okL_nil
    | apply okL_cons
    | apply okL_append
    | apply ok_block
    | apply ok_unchecked
    | apply ok_checked
    | apply ok_ite
    | apply ok_loop
    | apply ok_ret
    | apply ok_setBool
    | apply ok_try (by assumption)
    | dsimp only)
set_option hygiene false in
scoped macro "em_step" : tactic => `(tactic|
  first
    | rw [pure_bind]
    | rw [bind_assoc]
    | (with_reducible refine em_pure _ (by held_tac) ?_; ok_tac)
    | with_reducible apply em_throw
    | with_reducible apply em_throw_bind
    | with_reducible apply em_get_bind
    | (with_reducible apply em_lift_bind; intro pre hpre)
    | (refine em_bind (em_flag _ (by held_tac)) ?_; rintro x n fl' le _ ⟨_, _⟩)
    | (refine em_bind (hL _ _ _ _ (by held_tac)
        (by first | exact sub | exact sub.1 | exact sub.2 | exact sub.2.1 | exact sub.2.2.1
                  | exact sub.2.2.2)) ?_
       rintro ⟨_, _⟩ n fl' le _ _)
    | exact hP _ _ _ _ held ok
    | (refine em_outside (R := RS P floor) _ (by held_tac) ?_ (fun _ _ _ r => r); intro _)
    | split
    | dsimp only)

private theorem em_list [FreshNames] (P : String → Prop) (floor : Nat) (L : ListCalls)
    (Q : StmtCalls)
    (hL : ∀ c fl rs input, CacheBetween floor c fl → OkL P input →
      Em floor c fl (RL P floor) (L rs input))
    (hS : ∀ c fl rs input, CacheBetween floor c fl → Ok P input →
      Em floor c fl (RS P floor) (Q rs input))
    (c : Nat) (fl : LoopFlags) (rs : Option (List String)) (input : List RawStmt)
    (held : CacheBetween floor c fl) (ok : OkL P input) :
    Em floor c fl (RL P floor) (LowerKernel.listStep L Q rs input) := by
  cases input with
  | nil => exact em_pure _ held okL_nil
  | cons s ss =>
    have tail : OkL P ss := fun t ht => ok t (List.mem_cons_of_mem _ ht)
    simp only [LowerKernel.listStep]
    refine em_bind (hS c fl rs s held (ok s List.mem_cons_self)) ?_
    rintro ⟨s', ab⟩ n fl1 le held1 ok1
    dsimp only at ok1 ⊢
    split
    · refine em_bind (hL n fl1 rs ss held1 tail) ?_
      rintro ⟨ss', ab'⟩ m fl2 le2 held2 ok2
      exact em_pure _ held2 (okL_cons (ok1.up le2) ok2)
    · split
      · exact em_pure _ held1 (okL_cons ok1 okL_nil)
      · refine em_bind (hL n fl1 rs ss held1 tail) ?_
        rintro ⟨ss', ab'⟩ m fl2 le2 held2 ok2
        dsimp only at ok2 ⊢
        split
        · exact em_pure _ held2 (okL_cons (ok1.up le2) okL_nil)
        · refine em_bind (em_notAny ab none held2) ?_
          rintro g k fl3 le3 held3 _
          exact em_pure _ held3 (okL_cons (ok1.up (by omega))
            (okL_cons (ok_ite (ok2.up le3) okL_nil) okL_nil))

private theorem em_stmt [FreshNames] (P : String → Prop) (floor : Nat) (L : ListCalls)
    (Q : StmtCalls)
    (hL : ∀ c fl rs input, CacheBetween floor c fl → OkL P input →
      Em floor c fl (RL P floor) (L rs input))
    (hP : ∀ c fl rs input, CacheBetween floor c fl → Ok P input →
      Em floor c fl (RS P floor) (Q rs input))
    (c : Nat) (fl : LoopFlags) (rs : Option (List String)) (input : RawStmt)
    (held : CacheBetween floor c fl) (ok : Ok P input) :
    Em floor c fl (RS P floor) (LowerKernel.stmtStep L Q rs input) := by
  have sub := ((ok_iff _ _).mp ok).2
  cases input <;>
    simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside, LowerKernel.stmtInside,
      bind_assoc, pure_bind, bind_pure] <;>
    (try simp only [RawStmt.blocks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at sub) <;>
    repeat' em_step

private theorem em_loopFinish [FreshNames] (P : String → Prop) (floor : Nat)
    (spec : RawLoopSpec) (c0 : RawExpr) (init upd : List RawStmt) (isDo : Bool)
    {x : LowerM (List RawStmt × List Abrupt)}
    (h : ∀ c fl, CacheBetween floor c fl → Em floor c fl (RL P floor) x)
    (c : Nat) (outer : LoopFlags) (held : CacheBetween floor c outer)
    (hi : OkL P init) (hu : OkL P upd) :
    Em floor c outer (RS P floor) (loopFinish spec c0 init upd isDo x) := by
  unfold loopFinish
  with_reducible apply em_get_bind
  with_reducible apply em_set_bind
  refine em_bind (h c _ held.loopEntry) ?_
  rintro ⟨body, ab⟩ n fl1 le held1 (okBody : OkL (Gen P floor n) body)
  dsimp -zeta only
  extract_lets exits before iter cond heads returns ab' afterUpdate afterContinue afterFirst
  have safeUpdate : ∀ m fl before cond heads iter y, n ≤ m → CacheBetween floor m fl →
      OkL (Gen P floor m) before → OkL (Gen P floor m) iter →
      Em floor m fl (RS P floor) (afterUpdate before cond heads iter y) := by
    intro m fl before cond heads iter y le1 heldM okB okI
    simp -zeta only [afterUpdate]
    extract_lets afterExitGuard
    have safeExitGuard : ∀ m fl before cond heads y, n ≤ m → CacheBetween floor m fl →
        OkL (Gen P floor m) before → OkL (Gen P floor m) iter →
        (exits.isEmpty = false → ∀ k ∈ exits, (selected k fl).isSome) →
        Em floor m fl (RS P floor) (afterExitGuard before cond heads y) := by
      intro m fl before cond heads y le1 heldM okB okI filled
      simp -zeta only [afterExitGuard]
      with_reducible apply em_get_bind
      have hr : (returns && !outer.inLoop) = true → Gen P floor m (fl.ret.getD "") := by
        intro on
        have on' : returns = true := by simp_all
        have mem : Abrupt.ret ∈ exits := List.contains_iff_mem.mp on'
        have some := filled (List.isEmpty_eq_false_iff_exists_mem.mpr ⟨_, mem⟩) _ mem
        cases hret : fl.ret with
        | none => simp [selected, hret] at some
        | some r => exact cached_gen heldM .ret r hret
      have heldSet := restore_between outer fl (held.mono (by omega)) heldM
      extract_lets retX afterReturnHead afterBreakHead
      have safeReturnHead : ∀ a b y, OkL (Gen P floor m) a →
          Em floor m fl (RS P floor) (afterReturnHead a b y) := by
        intro a b y okA
        simp -zeta only [afterReturnHead]
        extract_lets spec' w afterState afterResult
        have okW : Ok (Gen P floor m) w := ok_loop okI
        have safeState : ∀ a y, OkL (Gen P floor m) a →
            Em floor m fl (RS P floor) (afterState a y) := by
          intro a y okA
          simp -zeta only [afterState]
          with_reducible apply em_set_bind
          generalize ({ outer with ret := if (!outer.inLoop) = true then outer.ret else fl.ret } :
            LoopFlags) = new at heldSet ⊢
          dsimp only
          repeat' first
            | split
            | rw [pure_bind]
            | (with_reducible refine em_pure _ heldSet ?_; ok_tac)
        clear_value afterState
        have safeResult : ∀ a y, OkL (Gen P floor m) a →
            Em floor m fl (RS P floor) (afterResult a y) := by
          intro a y okA
          simp -zeta only [afterResult]
          split
          · next on =>
            dsimp only
            rw [pure_bind]
            exact safeState _ _ (okL_append okA (okL_cons (ok_declBool false (hr on)) okL_nil))
          · rw [pure_bind]
            exact safeState _ _ okA
        clear_value afterResult
        split
        · next x hx =>
          dsimp only
          rw [pure_bind]
          exact safeResult _ _ (okL_append okA
            (okL_cons (ok_declBool false (cached_gen heldM .brk x hx)) okL_nil))
        · rw [pure_bind]
          exact safeResult _ _ okA
      clear_value afterReturnHead
      have safeBreakHead : ∀ a b y, OkL (Gen P floor m) a →
          Em floor m fl (RS P floor) (afterBreakHead a b y) := by
        intro a b y okA
        simp -zeta only [afterBreakHead]
        split <;> (try dsimp only) <;> rw [pure_bind] <;> exact safeReturnHead _ _ _ okA
      clear_value afterBreakHead
      split <;> (try dsimp only) <;> rw [pure_bind] <;> exact safeBreakHead _ _ _ okB
    clear_value afterExitGuard
    split
    · rw [pure_bind]
      exact safeExitGuard m fl before cond heads _ le1 heldM okB okI (by intro h; simp_all)
    · refine em_bind (em_notAny exits (some cond) heldM) ?_
      rintro g k fl2 le2 held2 all
      dsimp only
      rw [pure_bind]
      exact safeExitGuard k fl2 before g heads _ (by omega) held2 (okB.up le2) (okI.up le2)
        (fun _ => all)
  clear_value afterUpdate
  have safeContinue : ∀ m fl before cond heads iter y, n ≤ m → CacheBetween floor m fl →
      OkL (Gen P floor m) before → OkL (Gen P floor m) iter →
      Em floor m fl (RS P floor) (afterContinue before cond heads iter y) := by
    intro m fl before cond heads iter y le1 heldM okB okI
    simp -zeta only [afterContinue]
    dsimp only
    split
    · rw [pure_bind]
      exact safeUpdate _ _ _ _ _ _ _ le1 heldM okB (okL_append okI (okBody.up le1))
    · split
      · rw [pure_bind]
        exact safeUpdate _ _ _ _ _ _ _ le1 heldM okB
          (okL_append (okL_append okI (okBody.up le1)) hu.gen)
      · refine em_bind (em_notAny exits none heldM) ?_
        rintro g k fl2 le2 held2 _
        rw [pure_bind]
        exact safeUpdate k fl2 _ _ _ _ _ (by omega) held2 (okB.up le2)
          (okL_append (okL_append (okI.up le2) (okBody.up (by omega)))
            (okL_cons (ok_ite hu.gen okL_nil) okL_nil))
  clear_value afterContinue
  have safeFirst : ∀ m fl before cond heads iter y, n ≤ m → CacheBetween floor m fl →
      OkL (Gen P floor m) before → OkL (Gen P floor m) iter →
      Em floor m fl (RS P floor) (afterFirst before cond heads iter y) := by
    intro m fl before cond heads iter y le1 heldM okB okI
    simp -zeta only [afterFirst]
    with_reducible apply em_get_bind
    split
    · next x hx =>
      dsimp only
      rw [pure_bind]
      exact safeContinue _ _ _ _ _ _ _ le1 heldM okB
        (okL_append okI (okL_cons (ok_declBool false (cached_gen heldM .cnt x hx)) okL_nil))
    · rw [pure_bind]
      exact safeContinue _ _ _ _ _ _ _ le1 heldM okB okI
  clear_value afterFirst
  split
  · with_reducible apply em_capture_bind
    dsimp only
    rw [pure_bind]
    exact safeFirst (n + 1) fl1 _ _ _ _ _ (by omega) (held1.mono (by omega))
      (okL_append hi.gen (okL_cons (ok_declBool true
        (.inr ⟨"first", by simp, n, held1.1, by omega, rfl⟩)) okL_nil))
      (okL_cons (ok_setBool _ _) okL_nil)
  · rw [pure_bind]
    exact safeFirst n fl1 _ _ _ _ _ (Nat.le_refl _) held1 hi.gen okL_nil

private theorem em_derive [FreshNames] (P : String → Prop) (floor : Nat) (depth : Nat) :
    (∀ c fl rs input, CacheBetween floor c fl → OkL P input →
      Em floor c fl (RL P floor) ((derive depth).list rs input)) ∧
    (∀ c fl rs input, CacheBetween floor c fl → Ok P input →
      Em floor c fl (RS P floor) ((derive depth).stmt rs input)) ∧
    (∀ c fl rs input, CacheBetween floor c fl → Ok P input →
      Em floor c fl (RS P floor) ((derive depth).loop rs input)) := by
  induction depth with
  | zero => exact ⟨fun _ _ _ _ _ _ => em_throw _, fun _ _ _ _ _ _ => em_throw _,
      fun _ _ _ _ _ _ => em_throw _⟩
  | succ depth ih =>
    obtain ⟨hL, hS, hP⟩ := ih
    refine ⟨em_list P floor _ _ hL hS, em_stmt P floor _ _ hL hP, ?_⟩
    intro c fl rs s held ok
    change Em floor c fl (RS P floor) (LowerKernel.loopStep _ _ rs s)
    have facts : OkL P (loopParts s).2.2.1 ∧ OkL P (loopParts s).2.2.2.1 ∧
        OkL P (loopParts s).2.2.2.2.1 := by
      have sub := ((ok_iff _ _).mp ok).2
      cases s <;> simp only [loopParts] <;>
        (try simp only [RawStmt.blocks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq] at sub) <;>
        first
          | exact ⟨okL_nil, okL_nil, okL_nil⟩
          | exact ⟨okL_nil, okL_nil, sub⟩
          | exact ⟨sub.1, sub.2.2, sub.2.1⟩
    have rew : Ok P (loopRewrite s) := ok_rewrite _ _ facts.2.2
    rw [← factoredStep_eq]
    unfold factoredStep
    generalize loopParts s = parts at facts ⊢
    rcases parts with ⟨spec, c0, init, upd, body, isDo⟩
    dsimp only at facts ⊢
    split
    · simpa only [bind_pure] using hP c fl rs (loopRewrite s) held rew
    · exact em_loopFinish P floor spec c0 init upd isDo
        (fun c' fl' h' => hL c' fl' rs body h' facts.2.2) c fl held facts.1 facts.2.1

/-- From any cache bounded by `[floor, counter)`, a successful run keeps locals and
memo, never lowers the counter and leaves every cached flag a canonical spelling
of its own base with index in `[floor, final counter)`. -/
def Keeps [FreshNames] (floor : Nat) {α : Type} (x : LowerM α) : Prop :=
  ∀ fl scope locals counter memo value final after cache, CacheBetween floor counter fl →
    ((((x.run fl).run scope).run (locals, counter)).run memo) = .ok (((value, final), after), cache) →
    after.1 = locals ∧ cache = memo ∧ counter ≤ after.2 ∧ CacheBetween floor after.2 final

/-- From such a cache, a successful run emits only names `P` admits or supported flag
spellings at indices in `[floor, final counter)`, at any depth of `out`. -/
def Emits [FreshNames] (P : String → Prop) (floor : Nat) {α : Type} (out : α → List RawStmt)
    (x : LowerM α) : Prop :=
  ∀ fl scope locals counter memo value final after cache, CacheBetween floor counter fl →
    ((((x.run fl).run scope).run (locals, counter)).run memo) = .ok (((value, final), after), cache) →
    OkL (Gen P floor after.2) (out value)

/-- Actual list lowering keeps cache provenance and emits only admitted or generated
names, for all raw constructors, nested loops and return paths; the only premise is
that `P` admits the names the input itself declares or binds. -/
theorem lowerList_walk [FreshNames] (P : String → Prop) (floor : Nat)
    (rs : Option (List String)) (input : List RawStmt) (admitted : OkL P input) :
    Keeps floor (lowerList rs input) ∧ Emits P floor (·.1) (lowerList rs input) := by
  have key : ∀ c fl, CacheBetween floor c fl → Em floor c fl (RL P floor) (lowerList rs input) := by
    intro c fl held
    rw [← derive_list_eq_lowerList _ rs input (Nat.lt_succ_self _)]
    exact (em_derive P floor _).1 c fl rs input held admitted
  unfold Em at key
  exact ⟨fun fl sc l c m v f a ca held run => by
      obtain ⟨h1, h2, h3, h4, _⟩ := key c fl held sc l m v f a ca run; exact ⟨h1, h2, h3, h4⟩,
    fun fl sc l c m v f a ca held run => (key c fl held sc l m v f a ca run).2.2.2.2⟩

/-- The same for actual statement lowering. -/
theorem lowerStmt_walk [FreshNames] (P : String → Prop) (floor : Nat)
    (rs : Option (List String)) (input : RawStmt) (admitted : Ok P input) :
    Keeps floor (lowerStmt rs input) ∧ Emits P floor (fun v => [v.1]) (lowerStmt rs input) := by
  have key : ∀ c fl, CacheBetween floor c fl → Em floor c fl (RS P floor) (lowerStmt rs input) := by
    intro c fl held
    rw [← derive_stmt_eq_lowerStmt _ rs input (Nat.lt_succ_self _)]
    exact (em_derive P floor _).2.1 c fl rs input held admitted
  unfold Em at key
  exact ⟨fun fl sc l c m v f a ca held run => by
      obtain ⟨h1, h2, h3, h4, _⟩ := key c fl held sc l m v f a ca run; exact ⟨h1, h2, h3, h4⟩,
    fun fl sc l c m v f a ca held run => okL_cons (key c fl held sc l m v f a ca run).2.2.2.2 okL_nil⟩

/-- The same for actual loop lowering: entry reset, nested return sharing, restoration. -/
theorem lowerLoop_walk [FreshNames] (P : String → Prop) (floor : Nat)
    (rs : Option (List String)) (input : RawStmt) (admitted : Ok P input) :
    Keeps floor (lowerLoop rs input) ∧ Emits P floor (fun v => [v.1]) (lowerLoop rs input) := by
  have key : ∀ c fl, CacheBetween floor c fl → Em floor c fl (RS P floor) (lowerLoop rs input) := by
    intro c fl held
    rw [← derive_loop_eq_lowerLoop _ rs input (Nat.lt_succ_self _)]
    exact (em_derive P floor _).2.2 c fl rs input held admitted
  unfold Em at key
  exact ⟨fun fl sc l c m v f a ca held run => by
      obtain ⟨h1, h2, h3, h4, _⟩ := key c fl held sc l m v f a ca run; exact ⟨h1, h2, h3, h4⟩,
    fun fl sc l c m v f a ca held run => okL_cons (key c fl held sc l m v f a ca run).2.2.2.2 okL_nil⟩

/-- Cache provenance needs no premise on the input. -/
theorem lowerList_cache_between [FreshNames] (floor : Nat) (rs : Option (List String))
    (input : List RawStmt) : Keeps floor (lowerList rs input) :=
  (lowerList_walk (fun _ => True) floor rs input fun _ _ _ _ => trivial).1
theorem lowerStmt_cache_between [FreshNames] (floor : Nat) (rs : Option (List String))
    (input : RawStmt) : Keeps floor (lowerStmt rs input) :=
  (lowerStmt_walk (fun _ => True) floor rs input fun _ _ => trivial).1
theorem lowerLoop_cache_between [FreshNames] (floor : Nat) (rs : Option (List String))
    (input : RawStmt) : Keeps floor (lowerLoop rs input) :=
  (lowerLoop_walk (fun _ => True) floor rs input fun _ _ => trivial).1

/-- A generated loop-flag identity of any supported base in the interval. -/
def Separated [FreshNames] (names : List String) (base : String) (i : Nat) : Prop :=
  FreshNames.parse (FreshNames.name base i) = some (base, i) ∧
    FreshNames.name base i ∉ names ∧
    ∀ spelling ∈ names, FreshNames.parse spelling ≠ some (base, i)

/-- Every loop-flag base at an index at or above a reserved floor round-trips and
differs from each protected spelling and each protected parsed alias. -/
theorem interval_separated [FreshNames] (names : List String) (start floor i : Nat)
    (base : String) (reserved : ValuesV2.nextIndex names start ≤ floor) (above : floor ≤ i)
    (supported : base ∈ ["first", "brk", "cnt", "ret"]) : Separated names base i := by
  apply atOrAbove_safe names start i base (Nat.le_trans reserved above)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at supported ⊢
  rcases supported with rfl | rfl | rfl | rfl <;> simp

/-- Each cached flag is the canonical spelling of its own base at an index of the
interval, hence separated from the protected names. -/
theorem cache_separated [FreshNames] (names : List String) (start floor stop : Nat)
    (fl : LoopFlags) (reserved : ValuesV2.nextIndex names start ≤ floor)
    (held : CacheBetween floor stop fl) (k : Abrupt) (x : String)
    (slot : selected k fl = some x) :
    ∃ i, floor ≤ i ∧ i < stop ∧ x = FreshNames.name (base k) i ∧ Separated names (base k) i := by
  have between : FlagBetween floor stop (base k) (selected k fl) := by
    cases k
    · exact held.2.1
    · exact held.2.2.1
    · exact held.2.2.2
  rw [slot] at between
  obtain ⟨i, above, below, rfl⟩ := between
  exact ⟨i, above, below, rfl, fresh_disjoint k names start i (Nat.le_trans reserved above)⟩

/-- A real abrupt-flag call from a bounded cache returns a separated identity in
the interval of its final counter, whether it reuses a cached flag or allocates. -/
theorem flag_site_separated [FreshNames] (names : List String) (start floor counter : Nat)
    (k : Abrupt) (fl fl' : LoopFlags) (scope : ElabScope) (locals locals' : ECtx)
    (memo memo' : CallMemo) (name : String) (stop : Nat)
    (reserved : ValuesV2.nextIndex names start ≤ floor) (held : CacheBetween floor counter fl)
    (run : Solidity.LoopFlags.flag k fl scope (locals, counter) memo =
      .ok (((name, fl'), (locals', stop)), memo')) :
    CacheBetween floor stop fl' ∧
      ∃ i, floor ≤ i ∧ i < stop ∧ name = FreshNames.name (base k) i ∧ Separated names (base k) i := by
  obtain ⟨cached, i, above, below, spelled⟩ := flag_cache_between floor counter k fl fl' scope
    locals locals' memo memo' name stop held run
  refine ⟨cached, i, above, below, ?_, fresh_disjoint k names start i (Nat.le_trans reserved above)⟩
  cases k <;> exact spelled

/-- A successful reserved run is the actual empty-cache `lowerList` run at the
reserved floor, keeping caller locals and memo. Interval separation follows from
the floor alone; `reserved_run_declarations` bounds the names the run emitted. -/
theorem reserved_run_provenance [FreshNames] (extra : List String) (rs : Option (List String))
    (input output : List RawStmt) (scope : ElabScope) (locals : ECtx) (start : Nat)
    (memo memo' : CallMemo) (after : ECtx × Nat)
    (run : (((lowerWithReservedFlags extra rs input).run scope).run (locals, start)).run memo =
      .ok ((output, after), memo')) :
    let names := protectedNames extra scope locals
    let floor := ValuesV2.nextIndex names start
    ∃ kinds flags,
      ((((lowerList rs input).run {}).run scope).run (locals, floor)).run memo =
        .ok ((((output, kinds), flags), after), memo') ∧
      after.1 = locals ∧ memo' = memo ∧ floor ≤ after.2 ∧ CacheBetween floor after.2 flags ∧
      (∀ k x, selected k flags = some x →
        ∃ i, floor ≤ i ∧ i < after.2 ∧ x = FreshNames.name (base k) i ∧ Separated names (base k) i) ∧
      ∀ base ∈ ["first", "brk", "cnt", "ret"], ∀ i, floor ≤ i → i < after.2 →
        Separated names base i := by
  intro names floor
  obtain ⟨kinds, flags, body, _, _, _⟩ := reserved_entry_receipt extra rs input output scope
    locals start memo memo' after run
  obtain ⟨keptLocals, keptMemo, grows, cached⟩ := lowerList_cache_between floor rs input {} scope
    locals floor memo (output, kinds) flags after memo' ⟨Nat.le_refl _, trivial, trivial, trivial⟩ body
  exact ⟨kinds, flags, body, keptLocals, keptMemo, grows, cached,
    fun k x slot => cache_separated names start floor after.2 flags (Nat.le_refl _) cached k x slot,
    fun base supported i above _ =>
      interval_separated names start floor i base (Nat.le_refl _) above supported⟩

/-- Every name a successful reserved run declares or binds, at any depth of its
output, is admitted by `P` (which admits the input's own) or is a supported flag
spelling at an index of the run's counter interval, separated from every protected
name. Names the input itself declares are only admitted, not separated. -/
theorem reserved_run_declarations [FreshNames] (extra : List String) (rs : Option (List String))
    (input output : List RawStmt) (scope : ElabScope) (locals : ECtx) (start : Nat)
    (memo memo' : CallMemo) (after : ECtx × Nat) (P : String → Prop) (admitted : OkL P input)
    (run : (((lowerWithReservedFlags extra rs input).run scope).run (locals, start)).run memo =
      .ok ((output, after), memo')) :
    let names := protectedNames extra scope locals
    let floor := ValuesV2.nextIndex names start
    OkL (fun x => P x ∨ ∃ base ∈ ["first", "brk", "cnt", "ret"], ∃ i, floor ≤ i ∧ i < after.2 ∧
      x = FreshNames.name base i ∧ Separated names base i) output := by
  intro names floor
  obtain ⟨kinds, flags, body, _⟩ := reserved_run_provenance extra rs input output scope locals
    start memo memo' after run
  intro t ht x hx
  rcases (lowerList_walk P floor rs input admitted).2 {} scope locals floor memo (output, kinds)
    flags after memo' ⟨Nat.le_refl _, trivial, trivial, trivial⟩ body t ht x hx
    with p | ⟨base, supported, i, above, below, rfl⟩
  · exact .inl p
  · exact .inr ⟨base, supported, i, above, below, rfl,
      interval_separated names start floor i base (Nat.le_refl _) above supported⟩

#print axioms lowerStmt_walk
#print axioms lowerLoop_walk
#print axioms reserved_run_provenance
#print axioms reserved_run_declarations

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopProvenance
