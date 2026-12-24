import Solidity.Frontend.SolcJson.Contract

/-!
# solc's JSON: state-machine directives

The `@custom:key` directives of a state-machine specification, read from a
node's NatSpec text to plain data:

```
/// @custom:key machine VAR            above a contract, at most once
/// @custom:key in S1, S2: P           above a contract
/// @custom:key transition S1, S2 -> T above a function
```

Names and the fact `P` stay text. Resolving them against an enum, a state
variable or the specification grammar is the caller's, as is asking for a
`machine` line where there are `in` or `transition` lines.

`nodeClauses` reads them beside the clauses `keyClauses` knows.
`keyClauses_eq` says both split a text into the same clauses,
`nodeClauses_of_no_directive` that a text without the three directives reads as
before, its error included, and `nodeClauses_source_order` that both result
lists are in source order.
-/

namespace Solidity.Frontend

/-- One state-machine directive, its names and its fact as written. -/
inductive MachineDirective where
  /-- `machine VAR`: the state variable that holds the machine's state. -/
  | machine (stateVar : String)
  /-- `in S1, S2: P`: the fact `P` holds in each of the states. -/
  | stateFact (states : List String) (fact : String)
  /-- `transition S1, S2 -> T`: the function goes from one of the sources to `T`. -/
  | transition (sources : List String) (target : String)
  deriving Repr, DecidableEq, Inhabited

/-- Where a NatSpec text stands. -/
inductive DirectivePlace where
  | contract
  | function
  deriving Repr, DecidableEq, Inhabited

/-- What a node's NatSpec says: its state-machine directives and its other
`@custom:key` clauses, each in source order. -/
structure NodeClauses where
  directives : List MachineDirective := []
  clauses : List KeyClause := []
  deriving Inhabited

/-! ## Splitting a text into clauses -/

/-- The clause bodies of a text's lines, `cur` being the open clause: a tag
starts a line, and a clause runs to the next tag (`keyClauses`' rule, by
`keyClauses_eq`). -/
def clauseBodies (cur : Option String) : List String → List String
  | [] => cur.toList
  | l :: ls =>
    match tagWord? l with
    | some (w, rest) =>
      cur.toList ++ clauseBodies (if w == "@custom:key" then some rest else none) ls
    | none => clauseBodies (cur.map (· ++ "\n" ++ l)) ls

/-- The bodies of a NatSpec text's `@custom:key` clauses, in source order. -/
def docBodies (doc : String) : List String := clauseBodies none (doc.splitOn "\n")

/-- `keyClauses`' loop from any open clause and any clauses already read. -/
private theorem keyClauses_loop (ls : List String) (cur : Option String) (out : Array KeyClause) :
    (do
      let r ← forIn (m := Except String) ls (⟨cur, out⟩ : MProd (Option String) (Array KeyClause))
        fun l r =>
          match tagWord? l with
          | some (w, rest) =>
            match r.fst with
            | some b => (fun a => ForInStep.yield
                ⟨if w = "@custom:key" then some rest else none, r.snd.push a⟩) <$> keyClause b
            | _ => pure (.yield ⟨if w = "@custom:key" then some rest else none, r.snd⟩)
          | none => pure (.yield ⟨r.fst.map (· ++ "\n" ++ l), r.snd⟩)
      match r.fst with
      | some b => (fun a => r.snd.toList ++ [a]) <$> keyClause b
      | _ => pure r.snd.toList) =
      (out.toList ++ ·) <$> (clauseBodies cur ls).mapM keyClause := by
  induction ls generalizing cur out with
  | nil => cases cur <;> simp [clauseBodies]
  | cons l ls ih =>
    rw [List.forIn_cons, clauseBodies]
    cases h : tagWord? l with
    | none => simpa using ih _ _
    | some p =>
      cases cur with
      | none => simpa using ih _ _
      | some b =>
        cases hb : keyClause b with
        | error e => simp [hb]; rfl
        | ok k => simpa [hb] using ih _ (out.push k)

/-- `keyClauses` is `keyClause` on each body, the first error in source order
winning. -/
theorem keyClauses_eq (doc : String) : keyClauses doc = (docBodies doc).mapM keyClause := by
  simpa [keyClauses, docBodies] using keyClauses_loop (doc.splitOn "\n") none #[]

/-! ## One directive -/

/-- A body's words, as `keyClause` splits them. -/
def bodyWords (body : String) : List String :=
  (body.split Char.isWhitespace).filter (· != "")

/-- Is this clause one of the three state-machine directives? -/
def isMachineBody (body : String) : Bool :=
  (bodyWords body).head?.any ["machine", "in", "transition"].contains

/-- A Solidity identifier's shape. Keywords are not told apart: no declaration
has one as its name, so resolving the name refuses it. -/
def isIdentifierText (s : String) : Bool :=
  let start (c : Char) := c.isAlpha || c == '_' || c == '$'
  match s.toList with
  | [] => false
  | c :: cs => start c && cs.all fun c => start c || c.isDigit

/-- `s` without surrounding spaces, if it is an identifier; `key` names the
directive in the error. -/
def directiveName (key what s : String) : Except String String := do
  let s := s.trim
  if s.isEmpty then throw s!"`@custom:key {key}` has an empty {what} name"
  unless isIdentifierText s do
    throw s!"`@custom:key {key}`: the {what} name `{s}` is not an identifier"
  pure s

/-- A comma-separated list of distinct state names. -/
def stateNames (key s : String) : Except String (List String) := do
  let names ← (s.splitOn ",").mapM (directiveName key "state")
  if let some n := names.find? fun n => names.count n > 1 then
    throw s!"`@custom:key {key}` repeats the state `{n}`"
  pure names

/-- `in S1, S2: P`, after its word. The first colon ends the names, so the fact
may have its own. -/
def stateFactOf (rest : String) : Except String MachineDirective := do
  match rest.splitOn ":" with
  | names :: fact :: more =>
    let states ← stateNames "in" names
    let fact := (":".intercalate (fact :: more)).trim
    if fact.isEmpty then throw "`@custom:key in` needs a fact after the colon"
    pure (.stateFact states fact)
  | _ => throw s!"`@custom:key in` needs a colon between the states and the fact, got `{rest}`"

/-- `transition S1, S2 -> T`, after its word. -/
def transitionOf (rest : String) : Except String MachineDirective := do
  match rest.splitOn "->" with
  | [names, target] =>
    let sources ← stateNames "transition" names
    if target.contains ',' then
      throw s!"`@custom:key transition` takes one target state, got `{target.trim}`"
    pure (.transition sources (← directiveName "transition" "target state" target))
  | [_] => throw s!"`@custom:key transition` needs `->` before its target state, got `{rest}`"
  | _ => throw s!"`@custom:key transition` takes one `->` and one target state, got `{rest}`"

/-- The directive of a body `isMachineBody` accepts, whitespace collapsed as in
`keyClause`. A directive in the wrong place is refused before its text is read.

A trailing `;` is treated as in the existing clauses: `keyClause` keeps it in
the text and strips nothing. So it stays in the fact of `in`, for the
specification reader to judge as in an `invariant`; after a name (`machine
state;`) it makes the name no identifier, which is refused. -/
def machineDirective (place : DirectivePlace) (body : String) :
    Except String MachineDirective := do
  let ws := bodyWords body
  let rest := " ".intercalate ws.tail
  match ws.head?, place with
  | some "machine", .contract => return .machine (← directiveName "machine" "variable" rest)
  | some "in", .contract => stateFactOf rest
  | some "transition", .function => transitionOf rest
  | some "transition", .contract =>
    throw "`@custom:key transition` goes above a function, not above a contract"
  | some w, .function => throw s!"`@custom:key {w}` goes above a contract, not above a function"
  | _, _ => throw "not a state-machine directive"

/-! ## A node's clauses -/

/-- One clause: a directive, or what `keyClause` reads. -/
def nodeClause (place : DirectivePlace) (body : String) :
    Except String (MachineDirective ⊕ KeyClause) :=
  if isMachineBody body then .inl <$> machineDirective place body else .inr <$> keyClause body

/-- Is it a `machine` line? -/
def MachineDirective.isMachine : MachineDirective → Bool
  | .machine _ => true
  | _ => false

/-- The clauses of a list of bodies: the first error in source order, then a
second `machine` line. -/
def bodiesClauses (place : DirectivePlace) (bodies : List String) : Except String NodeClauses := do
  let read ← bodies.mapM (nodeClause place)
  let directives := read.filterMap Sum.getLeft?
  if directives.countP (·.isMachine) > 1 then
    throw "`@custom:key machine` is given twice: a contract has one state variable"
  pure { directives, clauses := read.filterMap Sum.getRight? }

/-- The state-machine directives and the other `@custom:key` clauses of the
NatSpec text of a node standing at `place`. An unknown directive has
`keyClause`'s error. -/
def nodeClauses (place : DirectivePlace) (doc : String) : Except String NodeClauses :=
  bodiesClauses place (docBodies doc)

/-! ## The reader changes nothing else, and keeps the order -/

/-- A clause `keyClause` accepts is none of the three directives. -/
theorem isMachineBody_of_keyClause {body : String} {c : KeyClause}
    (h : keyClause body = .ok c) : isMachineBody body = false := by
  cases hw : (bodyWords body).head? with
  | none => simp [isMachineBody, hw]
  | some w =>
    cases hk : ["box", "skip", "invariant", "requires", "ensures", "assignable"].contains w with
    | false =>
      unfold bodyWords at hw
      simp only [keyClause, hw, hk] at h
      cases h
    | true =>
      simp only [isMachineBody, hw, Option.any_some]
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem mapM_nodeClause (place : DirectivePlace) (bodies : List String)
    (h : ∀ body ∈ bodies, isMachineBody body = false) :
    bodies.mapM (nodeClause place) = List.map Sum.inr <$> bodies.mapM keyClause := by
  induction bodies with
  | nil => rfl
  | cons b bs ih =>
    have hb : nodeClause place b = .inr <$> keyClause b := by simp [nodeClause, h b]
    rw [List.mapM_cons, List.mapM_cons, hb, ih fun x hx => h x (.tail _ hx)]
    cases keyClause b <;> cases bs.mapM keyClause <;> rfl

private theorem filter_nodeClause {place : DirectivePlace} (bodies : List String)
    {read : List (MachineDirective ⊕ KeyClause)}
    (h : bodies.mapM (nodeClause place) = .ok read) :
    (bodies.filter isMachineBody).mapM (machineDirective place)
        = .ok (read.filterMap Sum.getLeft?) ∧
      (bodies.filter (!isMachineBody ·)).mapM keyClause = .ok (read.filterMap Sum.getRight?) := by
  induction bodies generalizing read with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    rw [List.mapM_cons] at h
    cases hb : nodeClause place b with
    | error e => rw [hb] at h; cases h
    | ok x =>
      cases hs : bs.mapM (nodeClause place) with
      | error e => rw [hb, hs] at h; cases h
      | ok xs =>
        rw [hb, hs] at h
        cases h
        obtain ⟨hl, hr⟩ := ih hs
        cases hm : isMachineBody b with
        | true =>
          cases hd : machineDirective place b with
          | error e => simp only [nodeClause, hm, hd] at hb; cases hb
          | ok d =>
            simp only [nodeClause, hm, hd] at hb
            cases hb
            simp only [List.filter_cons, hm, ↓reduceIte, List.mapM_cons, hd, hl]
            exact ⟨rfl, hr⟩
        | false =>
          cases hd : keyClause b with
          | error e => simp only [nodeClause, hm, hd] at hb; cases hb
          | ok d =>
            simp only [nodeClause, hm, hd] at hb
            cases hb
            simp only [List.filter_cons, hm, Bool.not_false, ↓reduceIte, List.mapM_cons, hd, hr]
            exact ⟨hl, rfl⟩

/-- **Nothing changes without a directive.** A text none of whose clauses is a
`machine`, `in` or `transition` line gives no machine data and exactly
`keyClauses`' result, its error included. -/
theorem nodeClauses_of_no_directive (place : DirectivePlace) (doc : String)
    (h : ∀ body ∈ docBodies doc, isMachineBody body = false) :
    nodeClauses place doc = (fun clauses => { directives := [], clauses }) <$> keyClauses doc := by
  rw [nodeClauses, bodiesClauses, mapM_nodeClause place _ h, keyClauses_eq]
  cases (docBodies doc).mapM keyClause with
  | error e => rfl
  | ok cs =>
    have hl : (cs.map Sum.inr).filterMap (Sum.getLeft? (α := MachineDirective)) = [] := by simp
    have hr : (cs.map Sum.inr).filterMap (Sum.getRight? (α := MachineDirective)) = cs := by
      simp [List.filterMap_map, Function.comp_def]
    show (if _ then _ else _) = _
    rw [hl, hr]
    rfl

/-- So a text `keyClauses` accepts today reads the same. -/
theorem nodeClauses_of_keyClauses {doc : String} {cs : List KeyClause} (place : DirectivePlace)
    (h : keyClauses doc = .ok cs) :
    nodeClauses place doc = .ok { directives := [], clauses := cs } := by
  rw [nodeClauses_of_no_directive place doc, h]
  · rfl
  · rw [keyClauses_eq] at h
    intro body hb
    generalize docBodies doc = bodies at h hb
    induction bodies generalizing cs with
    | nil => cases hb
    | cons b bs ih =>
      rw [List.mapM_cons] at h
      cases hk : keyClause b with
      | error e => rw [hk] at h; cases h
      | ok c =>
        cases hs : bs.mapM keyClause with
        | error e => rw [hk, hs] at h; cases h
        | ok cs' =>
          cases hb with
          | head => exact isMachineBody_of_keyClause hk
          | tail _ hb => exact ih hs hb

/-- **Source order.** The directives are the readings, one by one and in order,
of the text's directive clauses, and the other clauses those of the rest. -/
theorem nodeClauses_source_order {place : DirectivePlace} {doc : String} {r : NodeClauses}
    (h : nodeClauses place doc = .ok r) :
    ((docBodies doc).filter isMachineBody).mapM (machineDirective place) = .ok r.directives ∧
      ((docBodies doc).filter (!isMachineBody ·)).mapM keyClause = .ok r.clauses := by
  unfold nodeClauses bodiesClauses at h
  cases hs : (docBodies doc).mapM (nodeClause place) with
  | error e => rw [hs] at h; cases h
  | ok read =>
    rw [hs] at h
    replace h : (if _ then _ else _) = _ := h
    split at h
    · cases h
    · cases h
      exact filter_nodeClause _ hs

end Solidity.Frontend
