import Solidity.Syntax.Elab.Values

/-!
# `decreases` clauses of functions, as data

A tuple of clauses of the specification language (`SpecExpr`) for each named
function (KeY's `measured_by`), the errors its checks report, and the groups of
mutually recursive functions the tuples are compared in, by the raw contract's
calls by name.  A function with another call (`unreadableCall`) is refused.
-/

namespace Solidity.DecreasesSpec

open Semantics (lookupBy)

/-- A component of a `decreases` tuple.  `bound`, if given, is a number the
component stays *below* where the function is entered.  A group owes one bound
of its functions' (`RecGroup.bound`, `RecGroup.Defined`), not each its own. -/
structure Component where
  expr : SpecExpr
  bound : Option Nat := none
  deriving Repr, Inhabited

/-- `decreases e₁, …, eₙ` of the function `fn`. -/
structure Clause where
  fn : String
  tuple : List Component
  deriving Repr, Inhabited

/-- Why a declaration is refused: the function, and the component from 1. -/
inductive Error where
  | unknownFunction (f : String)
  | duplicateClause (f : String)
  | emptyTuple (f : String)
  | unreadableCall (f call : String)
  | notRecursive (f : String)
  | missingClause (f g : String)
  | lengths (f : String) (n : Nat) (g : String) (m : Nat)
  | readsReturn (f : String) (i : Nat) (x : String)
  | readsOld (f : String) (i : Nat)
  | notUint (f : String) (i : Nat) (sort : String)
  | illFormed (f : String) (i : Nat) (reason : String)
  | context (f reason : String)
  deriving DecidableEq, Repr

def Error.toStr : Error → String
  | .unknownFunction f => s!"decreases: {f} is not a function of the contract"
  | .duplicateClause f => s!"{f} has two `decreases` clauses"
  | .emptyTuple f => s!"{f}: a `decreases` clause needs a component"
  | .unreadableCall f c => s!"{f}: {c} names no function, so the recursive group cannot be read"
  | .notRecursive f => s!"{f} is not recursive: it takes no `decreases` clause"
  | .missingClause f g => if f = g then s!"{f} has no `decreases` clause" else
      s!"{g} is mutually recursive with {f}, and has no `decreases` clause"
  | .lengths f n g m => s!"{f} decreases {n} component(s), {g} of the same recursive group {m}"
  | .readsReturn f i x => s!"{f}: component {i} of `decreases` reads the return variable {x}"
  | .readsOld f i => s!"{f}: component {i} of `decreases` reads `\\old`; it is read at entry"
  | .notUint f i s => s!"{f}: component {i} of `decreases` is a {s}, not a uint"
  | .illFormed f i r => s!"{f}: component {i} of `decreases`: {r}"
  | .context f r => s!"{f}: {r}"

instance : ToString Error := ⟨Error.toStr⟩

/-! ## Recursive groups

Computed on the table of the calls by name, which the kernel evaluates; the
functions a function reaches are the elaborator's `reachable` (`reach_calls`),
which `reachableC` extends by calls through values: `unreadableCall` refuses them. -/

/-- Each function with what it calls by name (casts and built-ins among them). -/
def calls (funs : List (Name × FunDecl)) : List (String × List String) :=
  funs.map fun (f, d) => (f, d.callees)

/-- `k` rounds of the calls `todo`, past the functions `seen`. -/
def rounds (t : List (String × List String)) : Nat → List String → List String → List String
  | 0, seen, _ => seen
  | k + 1, seen, todo =>
    let next := (todo.filter fun g => !seen.contains g && (lookupBy g t).isSome).eraseDups
    if next.isEmpty then seen
    else rounds t k (seen ++ next) (next.flatMap fun g => (lookupBy g t).getD [])

/-- The functions of the table `f` reaches by one call or more. -/
def reach (t : List (String × List String)) (f : String) : List String :=
  rounds t (t.length + 1) [] ((lookupBy f t).getD [])

/-- The functions mutually recursive with `f`, in declaration order (`f` among
them if it is recursive; none otherwise). -/
def group (t : List (String × List String)) (f : String) : List String :=
  (t.map (·.1)).filter fun g => (reach t f).contains g && (reach t g).contains f

theorem lookupBy_calls (funs : List (Name × FunDecl)) (g : String) :
    lookupBy g (calls funs) = (lookupBy g funs).map FunDecl.callees := by
  induction funs with
  | nil => rfl
  | cons p funs ih => simp only [calls, List.map_cons, lookupBy] at ih ⊢; split <;> simp [ih]

private theorem rounds_forIn (funs : List (Name × FunDecl)) : (k i : Nat) →
    (seen todo : List String) → rounds (calls funs) k seen todo =
      (Id.run (forIn (List.range' i k) (⟨seen, todo⟩ : MProd _ _) fun _ st =>
        let next := (st.2.filter fun g => !st.1.contains g && (lookupBy g funs).isSome).eraseDups
        if next.isEmpty then pure (.done ⟨st.1, st.2⟩)
        else pure (.yield ⟨st.1 ++ next,
          next.flatMap fun g => ((lookupBy g funs).map FunDecl.callees).getD []⟩))).1
  | 0, _, _, _ => rfl
  | k + 1, i, seen, todo => by
    simp only [rounds, List.range'_succ, List.forIn_cons, lookupBy_calls, Option.isSome_map]
    split
    · rfl
    · exact rounds_forIn funs k _ _ _

/-- The functions reached are those of the elaborator's calls by name. -/
theorem reach_calls (funs : List (Name × FunDecl)) (f : String) :
    reach (calls funs) f = reachable funs f := by
  unfold reach
  rw [rounds_forIn _ _ 0, lookupBy_calls, calls, List.length_map]
  unfold reachable reachableBy
  simp only [Std.Range.forIn_eq_forIn_range', Std.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  rfl

private theorem mem_names {t : List (String × List String)} {g : String}
    (h : (lookupBy g t).isSome = true) : g ∈ t.map (·.1) := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 h
  exact List.mem_map.2 ⟨_, Semantics.lookupBy_eq_some_mem hd, rfl⟩

private theorem mem_eraseDups_loop {x : String} : (l acc : List String) →
    (x ∈ List.eraseDupsBy.loop (· == ·) l acc ↔ x ∈ l ∨ x ∈ acc)
  | [], acc => by simp [List.eraseDupsBy.loop]
  | a :: l, acc => by
    unfold List.eraseDupsBy.loop
    split <;> rw [mem_eraseDups_loop] <;> grind

private theorem mem_eraseDups {x : String} {l : List String} : x ∈ l.eraseDups ↔ x ∈ l :=
  (mem_eraseDups_loop l []).trans (or_iff_left List.not_mem_nil)

/-- `g` calls the function `h` of the table by name. -/
def Calls (t : List (String × List String)) (g h : String) : Prop :=
  h ∈ (lookupBy g t).getD [] ∧ (lookupBy h t).isSome = true

/-- Enough rounds hold the calls of what they hold. -/
private theorem rounds_closed (t : List (String × List String)) : (k : Nat) →
    (seen todo : List String) → (∀ g ∈ seen, ∀ h, Calls t g h → h ∈ seen ∨ h ∈ todo) →
    (t.map (·.1)).countP (fun g => !seen.contains g) < k →
    (∀ h, (lookupBy h t).isSome = true → h ∈ seen ∨ h ∈ todo → h ∈ rounds t k seen todo) ∧
    ∀ g ∈ rounds t k seen todo, ∀ h, Calls t g h → h ∈ rounds t k seen todo
  | 0, _, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | k + 1, seen, todo, hc, hn => by
    unfold rounds
    generalize hx : (todo.filter fun g => !seen.contains g && (lookupBy g t).isSome).eraseDups
      = next
    have hm : ∀ h, (lookupBy h t).isSome = true → h ∈ seen ∨ h ∈ todo → h ∈ seen ++ next := by
      intro h hd hs
      refine List.mem_append.2 ((Classical.em (h ∈ seen)).imp_right fun hc => ?_)
      exact hx ▸ mem_eraseDups.2 (List.mem_filter.2 ⟨hs.resolve_left hc, by simp [hc, hd]⟩)
    cases next with
    | nil =>
      simp only [List.append_nil] at hm
      exact ⟨hm, fun g hg h hh => hm h hh.2 (hc g hg h hh)⟩
    | cons a as =>
      obtain ⟨_, ha⟩ := List.mem_filter.1 (mem_eraseDups.1 (hx ▸ List.mem_cons_self : a ∈ _))
      obtain ⟨h1, h2⟩ := rounds_closed t k (seen ++ a :: as)
        ((a :: as).flatMap fun g => (lookupBy g t).getD []) (fun g hg h hh => by
          rcases List.mem_append.1 hg with hg | hg
          · exact .inl (hm h hh.2 (hc g hg h hh))
          · exact .inr (List.mem_flatMap.2 ⟨g, hg, hh.1⟩)) (by
          refine Nat.lt_of_lt_of_le ?_ (Nat.le_of_lt_succ hn)
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
            decide_eq_false_iff_not] at ha
          obtain ⟨l, r, hlr⟩ := List.append_of_mem (mem_names ha.2)
          have mono : ∀ l : List String, l.countP (fun g => !(seen ++ a :: as).contains g) ≤
              l.countP (fun g => !seen.contains g) := fun l =>
            List.countP_mono_left fun g _ => by simp +contextual
          have := mono l
          have := mono r
          simp only [hlr, List.countP_append, List.countP_cons, List.contains_eq_mem,
            List.mem_append, List.mem_cons, true_or, or_true, decide_true, Bool.not_true, ha.1,
            decide_false, Bool.not_false, if_true, Bool.false_eq_true, if_false] at *
          omega)
      exact ⟨fun h hd hs => h1 h hd (.inl (hm h hd hs)), h2⟩

/-- `reach` holds the functions `f` calls, and those its functions call. -/
theorem reach_closed (t : List (String × List String)) (f : String) :
    (∀ h, Calls t f h → h ∈ reach t f) ∧ ∀ g ∈ reach t f, ∀ h, Calls t g h → h ∈ reach t f := by
  have := rounds_closed t (t.length + 1) [] ((lookupBy f t).getD []) nofun
    (Nat.lt_succ_of_le (Nat.le_trans List.countP_le_length (Nat.le_of_eq (List.length_map _))))
  exact ⟨fun h hc => this.1 h hc.2 (.inr hc.1), this.2⟩

theorem mem_reach {t : List (String × List String)} {f g : String}
    (h : Relation.TransGen (Calls t) f g) : g ∈ reach t f := by
  induction h with
  | single h => exact (reach_closed t f).1 _ h
  | tail _ h ih => exact (reach_closed t f).2 _ ih _ h

/-- **The group is complete**: every function on a cycle of calls by name through `f`. -/
theorem mem_group {t : List (String × List String)} {f g : String}
    (h : Relation.TransGen (Calls t) f g) (h' : Relation.TransGen (Calls t) g f) :
    g ∈ group t f := by
  have hd : (lookupBy g t).isSome = true := by cases h with | single h | tail _ h => exact h.2
  simp only [group, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem]
  exact ⟨mem_names hd, mem_reach h, mem_reach h'⟩

/-- **The group is closed under direct calls**: a function a member calls is a
member, unless it never calls back. -/
theorem group_closed {t : List (String × List String)} {f g h : String} (hg : g ∈ group t f)
    (hc : Calls t g h) (hb : f ∈ reach t h) : h ∈ group t f := by
  simp only [group, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem] at hg ⊢
  exact ⟨mem_names hc.2, (reach_closed t f).2 g hg.2.1 h hc, hb⟩

/-! ## Calls that name no function -/

/-- A call of `d` whose callee the raw syntax does not name: through a
function value (also a variable named as a function), an external call
`a.f(…)`, `try a.f(…)` and `a.call{value: v}("")`, which may re-enter. -/
def unreadableCall (C : Contract) (d : FunDecl) : Option String :=
  let stmts := d.body ++ d.mods.flatMap (·.body)
  let vars := (d.params ++ d.rets).map (·.1) ++ RawStmt.declsList stmts ++
    d.mods.flatMap (·.params.map (·.1)) ++ C.vars.map (·.1)
  (d.callees.findSome? fun h =>
    if h == callValueName then some "a call through a function value"
    else if vars.contains h then some s!"the call through the variable {h}" else none) <|>
  (stmts.flatMap (RawStmt.flatMapDeep fun s => match s with
    | .call (.name _) _ => []
    | .call (.field _ m) _ => if ["push", "pop", "transfer"].contains m then []
        else [s!"the member call .{m}(…)"]
    | .call _ _ => ["a call through a function value"]
    | .tryCall _ g .. => [s!"try .{g}(…)"]
    | .send _ _ _ _ true => ["a value call .call{value: …}"]
    | _ => [])).head?

/-- What the checks read of a contract: each function's calls by name, and the first other one. -/
structure Graph where
  calls : List (String × List String)
  unreadable : List (String × String)
  deriving DecidableEq, Repr

def graph (C : Contract) : Graph :=
  ⟨calls C.funs, C.funs.filterMap fun (f, d) => (unreadableCall C d).map (f, ·)⟩

end Solidity.DecreasesSpec
