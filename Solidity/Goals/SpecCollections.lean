import Solidity.Tools.Goal
import Solidity.Calculus.SpecCollections.Lower
import Solidity.Calculus.SpecCollections.Notation
import Solidity.Examples.SpecCollections.Contracts

/-!
# The goal of the specification-only collections

`a ⇝ b` on terms: wherever `a` is defined, `b` is, with the same value.  On
formulas: both hold in the same states.  The right of a law on terms may be defined
where its left is not; `collectionDefinedness` says where each symbol is.  `#0` is the binder's value,
`‹t.up›` the term `t` under it; `%0` and `t.upL` the same for a logical variable.
-/

namespace Solidity.Goals

open Solidity.Goal Solidity.SpecCollections Solidity.Examples.SpecCollections.Contracts

section Laws

variable (C : Contract) (Γ : Ctx) (Δ : List CSrt)

/-- Where each symbol is defined: a total one where its arguments are, a partial
one at an index in range or a key in the domain, a comprehension where its body is
at every element. -/
def collectionDefinedness : Prop :=
  (∀ (a b s : CSrt) (o : COp1 a s) (o' : COp2 a b s) (x : CTm C Γ Δ a) (y : CTm C Γ Δ b),
    dl{cfml wd(‹.app1 o x›) ⇝ wd(x)} ∧
    (o'.total = true → dl{cfml wd(‹.app2 o' x y›) ⇝ wd(x) & wd(y)})) ∧
  ∀ (p q k v : PrimTy) (c : CSrt) (d : Dom c p) (x : Var) (S : CTm C Γ Δ c)
    (g : CTm C (.val p :: Γ) Δ (.val .bool)) (s : CTm C Γ Δ (.seq p)) (i j : CTm C Γ Δ .int)
    (a : CTm C Γ Δ (.val p)) (n : CTm C Γ Δ (.mset p)) (m : CTm C Γ Δ (.map k v))
    (key : CTm C Γ Δ (.val k)) (w : CTm C Γ Δ (.val v)) (T : CTm C Γ Δ (.set k))
    (body : CTm C (.val k :: Γ) Δ (.val v)) (c' : CSrt) (e : Img c p c' q) (t : CTm C (.val p :: Γ) Δ (.val q))
    (cond : CTm C Γ Δ (.val .bool)) (l r : CTm C Γ Δ c),
    dl{cfml wd(cond ? l : r) ⇝ wd(cond) & (cond -> wd(l)) & (¬cond -> wd(r))} ∧
    dl{cfml wd(s[i]) ⇝ wd(s) & wd(i) & 0 <= i & i < |s|} ∧
    dl{cfml wd(s[i .. j]) ⇝ 0 <= i & i <= j & j <= |s|} ∧
    dl{cfml wd(s[i := a]) ⇝ wd(a) & 0 <= i & i < |s|} ∧
    dl{cfml wd(msetUpdate(n, a, i)) ⇝ wd(n) & wd(a) & 0 <= i} ∧
    dl{cfml wd(mapUpdate(m, key, w)) ⇝ wd(m) & wd(key) & wd(w)} ∧
    dl{cfml wd(mapGet(m, key)) ⇝ key ∈ m} ∧
    dl{cfml wd({‹x› ∈[d] S | g}) ⇝ wd(S) & (∀ ‹x› : p; #0 ∈[d] ‹S.up› -> wd(g))} ∧
    dl{cfml wd({‹x› ∈[e] S ↦ t}) ⇝ wd(S) & (∀ ‹x› : p; #0 ∈[e.dom] ‹S.up› -> wd(t))} ∧
    dl{cfml wd(map{‹x› ∈ T ↦ body}) ⇝ wd(T) & (∀ ‹x› : k; #0 ∈ ‹T.up› -> wd(body))} ∧
    dl{cfml wd((∀ ‹x› ∈[d] S, g)) ⇝ wd(S) & (∀ ‹x› : p; #0 ∈[d] ‹S.up› -> wd(g))}

/-- Length and elements of an update, a concatenation and a slice, and
extensionality. -/
def sequenceLaws : Prop :=
  ∀ (p : PrimTy) (s t : CTm C Γ Δ (.seq p)) (i j k : CTm C Γ Δ .int) (x : CTm C Γ Δ (.val p)),
    dl{cterm |s[i := x]| ⇝ |s|} ∧
    dl{cterm |[x]| ⇝ 1} ∧
    dl{cterm |s ++ t| ⇝ |s| + |t|} ∧
    dl{cterm |s[i .. j]| ⇝ j - i} ∧
    dl{cterm s[i := x][j] ⇝ (i == j) ? x : s[j]} ∧
    dl{cterm [x][i] ⇝ x} ∧
    dl{cterm (s ++ t)[i] ⇝ (i < |s|) ? s[i] : t[i - |s|]} ∧
    dl{cterm s[i .. j][k] ⇝ s[i + k]} ∧
    dl{cterm s[0 .. i] ++ s[i .. |s|] ⇝ s} ∧
    dl{cterm s[0 .. i] ++ [s[i]] ⇝ s[0 .. i + 1]} ∧
    dl{cterm s ++ seqEmpty ⇝ s} ∧
    dl{cfml x ∈ s ⇝ !(∀ % : .int; !(‹s.upL›[%0] == ‹x.upL›))} ∧
    dl{cterm x ∈ (s ++ t) ⇝ (x ∈ s) ∨ (x ∈ t)} ∧
    dl{cfml s == t ⇝ |s| == |t| &
      (∀ % : .int; (0 <= %0 ∧ %0 < |‹s.upL›|) -> ‹s.upL›[%0] == ‹t.upL›[%0])}

/-- Membership in, and the cardinality of, a union, an intersection, a
difference and an insertion. -/
def setLaws : Prop :=
  ∀ (p : PrimTy) (c : CSrt) (d : Dom c p) (S : CTm C Γ Δ c) (s t : CTm C Γ Δ (.set p))
    (x y : CTm C Γ Δ (.val p)),
    dl{cterm x ∈ set([y]) ⇝ x == y} ∧
    dl{cterm x ∈ (s ∪ t) ⇝ (x ∈ s) ∨ (x ∈ t)} ∧
    dl{cterm x ∈ (s ∩ t) ⇝ (x ∈ s) ∧ (x ∈ t)} ∧
    dl{cterm x ∈ (s \ t) ⇝ (x ∈ s) ∧ ¬(x ∈ t)} ∧
    dl{cterm x ∈ set[d](S) ⇝ x ∈[d] S} ∧
    dl{cfml s ⊆ t ⇝ wd(s) & wd(t) & (∀ x : p; x ∈ ‹s.up› -> x ∈ ‹t.up›)} ∧
    dl{cfml s == t ⇝ (s ⊆ t) & (t ⊆ s)} ∧
    dl{cterm |s ∪ t| + |s ∩ t| ⇝ |s| + |t|} ∧
    dl{cterm |s ∪ set([x])| ⇝ (x ∈ s) ? |s| : |s| + 1} ∧
    dl{cfml |set[d](S)| <= |S|[d] ⇝ wd(S)}

/-- Multiplicities, and the multiset of a sequence under an update and a swap. -/
def multisetLaws : Prop :=
  ∀ (p : PrimTy) (s t : CTm C Γ Δ (.seq p)) (m n : CTm C Γ Δ (.mset p)) (i j : CTm C Γ Δ .int)
    (x y : CTm C Γ Δ (.val p)),
    dl{cterm x ∈ m ⇝ 0 < count(m, x)} ∧
    dl{cterm count(multiset([x]), y) ⇝ (x == y) ? 1 : 0} ∧
    dl{cterm count(m ⊎ n, x) ⇝ count(m, x) + count(n, x)} ∧
    dl{cterm count(m ⊓ n, x) ⇝ (count(m, x) <= count(n, x)) ? count(m, x) : count(n, x)} ∧
    dl{cterm count(m ∸ n, x) ⇝ (count(n, x) <= count(m, x)) ? count(m, x) - count(n, x) : 0} ∧
    dl{cterm count(msetUpdate(m, x, i), y) ⇝ (y == x) ? i : count(m, y)} ∧
    dl{cterm |m ⊎ n| ⇝ |m| + |n|} ∧
    dl{cterm |multiset(s)| ⇝ |s|} ∧
    dl{cterm multiset(s ++ t) ⇝ multiset(s) ⊎ multiset(t)} ∧
    dl{cfml m == n ⇝ wd(m) & wd(n) & (∀ x : p; count(‹m.up›, x) == count(‹n.up›, x))} ∧
    dl{cterm count(multiset(s[i := x]), y) ⇝
      (count(multiset(s), y) - ((s[i] == y) ? 1 : 0)) + ((x == y) ? 1 : 0)} ∧
    dl{cterm multiset(s[i := s[j]][j := s[i]]) ⇝ multiset(s)}

/-- Domain and values of an update, a removal and an override. -/
def mapLaws : Prop :=
  ∀ (k v : PrimTy) (m n : CTm C Γ Δ (.map k v)) (x a : CTm C Γ Δ (.val k)) (y : CTm C Γ Δ (.val v))
    (z : Var) (g : CTm C (.val k :: Γ) Δ (.val .bool)),
    dl{cterm a ∈ mapUpdate(m, x, y) ⇝ (a == x) ∨ (a ∈ m)} ∧
    dl{cterm a ∈ mapRemove(m, x) ⇝ (a ∈ m) ∧ ¬(a == x)} ∧
    dl{cterm a ∈ mapOverride(m, n) ⇝ (a ∈ m) ∨ (a ∈ n)} ∧
    dl{cterm mapGet(mapUpdate(m, x, y), a) ⇝ (a == x) ? y : mapGet(m, a)} ∧
    dl{cterm mapGet(mapRemove(m, x), a) ⇝ mapGet(m, a)} ∧
    dl{cterm mapGet(mapOverride(m, n), a) ⇝ (a ∈ n) ? mapGet(n, a) : mapGet(m, a)} ∧
    dl{cterm mapGet({‹z› ∈ m | g}, a) ⇝ mapGet(m, a)} ∧
    dl{cfml m == n ⇝ (set(m) == set(n)) &
      (∀ x : k; x ∈ ‹m.up› -> mapGet(‹m.up›, x) == mapGet(‹n.up›, x))}

/-- Bounded quantifiers, filters, images and map comprehensions, reduced to
quantification over the primitive type of the elements. -/
def comprehensionLaws : Prop :=
  ∀ (p q k v : PrimTy) (c c' : CSrt) (d : Dom c p) (e : Img c p c' q) (x : Var) (S : CTm C Γ Δ c)
    (g : CTm C (.val p :: Γ) Δ (.val .bool)) (a : CTm C Γ Δ (.val p))
    (t : CTm C (.val p :: Γ) Δ (.val q)) (b : CTm C Γ Δ (.val q)) (T : CTm C Γ Δ (.set k))
    (body : CTm C (.val k :: Γ) Δ (.val v)) (key : CTm C Γ Δ (.val k)) (w : CTm C Γ Δ (.val v))
    (s : CTm C Γ Δ (.seq p)) (i : CTm C Γ Δ .int),
    dl{cfml (∀ ‹x› ∈[d] S, g) ⇝ wd(S) & (∀ ‹x› : p; #0 ∈[d] ‹S.up› -> g)} ∧
    dl{cfml (∃ ‹x› ∈[d] S, g) ⇝
      wd((∃ ‹x› ∈[d] S, g)) & (∃ ‹x› : p; #0 ∈[d] ‹S.up› & g)} ∧
    dl{cfml a ∈[d] {‹x› ∈[d] S | g} ⇝
      wd({‹x› ∈[d] S | g}) & (∃ ‹x› : p; #0 == ‹a.up› & #0 ∈[d] ‹S.up› & g)} ∧
    dl{cterm |{‹x› ∈[d] S | g}|[d] + |{‹x› ∈[d] S | ¬g}|[d] ⇝ |S|[d]} ∧
    dl{cfml b ∈[e.cod] {‹x› ∈[e] S ↦ t} ⇝
      wd({‹x› ∈[e] S ↦ t}) & (∃ ‹x› : p; #0 ∈[e.dom] ‹S.up› & t == ‹b.up›)} ∧
    dl{cterm |{‹x› ∈[(.seq : Img _ _ (.seq q) q)] s ↦ t}| ⇝ |s|} ∧
    dl{cfml {‹x› ∈[(.seq : Img _ _ (.seq q) q)] s ↦ t}[i] == b ⇝
      wd({‹x› ∈[(.seq : Img _ _ (.seq q) q)] s ↦ t}) &
        (∃ ‹x› : p; ‹s.up›[‹i.up›] == #0 & t == ‹b.up›)} ∧
    dl{cterm key ∈ map{‹x› ∈ T ↦ body} ⇝ key ∈ T} ∧
    dl{cfml mapGet(map{‹x› ∈ T ↦ body}, key) == w ⇝
      wd(map{‹x› ∈ T ↦ body}) & (∃ ‹x› : k; #0 == ‹key.up› & #0 ∈ ‹T.up› & body == ‹w.up›)}

/-- `r[..]` of a storage array at a path: where it is defined, its length and
elements, and what a write, a push and a pop make of it; a save or a push under
another state variable leaves it. -/
def storageViewLaws : Prop :=
  ∀ (R : RefTy) (p : PrimTy) (a : ArrTy R (.prim p)) (st : Tm C Γ .st)
    (r : Tm C Γ (.path (.ref R))) (d : Tm C Γ (.path (.ref (.array (.prim p)))))
    (i : Tm C Γ (.val .uint)) (x : Tm C Γ (.val p)),
    (∀ (σ : State C Γ) (ρ : CEnv Δ), (dl{cfml wd(array2seq[a](st, r))} : CFml C Γ Δ).sat σ ρ ↔
      ∃ s q v, st.eval σ = some s ∧ r.eval σ = some q ∧ s.find q = some v) ∧
    TRule (Δ := Δ) dl{cterm |array2seq[.dyn](st, d)|} dl{cterm toInt(tm(.app2 .len st d))} ∧
    TRule (Δ := Δ) dl{cterm array2seq[a](st, r)[toInt(tm(i))]} dl{cterm tm(storGet a st r i)} ∧
    TRule (Δ := Δ) dl{cterm tm(storGet a st r i)} dl{cterm array2seq[a](st, r)[toInt(tm(i))]} ∧
    TRule (Δ := Δ) dl{cterm array2seq[a](storPut a st r i x, r)}
      dl{cterm array2seq[a](st, r)[toInt(tm(i)) := tm(x)]} ∧
    TRule (Δ := Δ) dl{cterm array2seq[.dyn](.app3 .push st d (.app1 .sval x), d)}
      dl{cterm array2seq[.dyn](st, d) ++ [tm(x)]} ∧
    TRule (Δ := Δ) dl{cterm array2seq[.dyn](.app2 .pop st d, d)}
      dl{cterm array2seq[.dyn](st, d)[0 .. |array2seq[.dyn](st, d)| - 1]} ∧
    (∀ (T : Ty) (q : Tm C Γ (.path T)) (y : Tm C Γ (.sv T)),
      (∀ (σ : State C Γ) (s : SRef C T) (t : SRef C (.ref R)),
        q.eval σ = some s → r.eval σ = some t → s.root ≠ t.root) →
      TRule (Δ := Δ) dl{cterm array2seq[a](.app3 .save st q y, r)}
        dl{cterm array2seq[a](st, r)}) ∧
    (∀ (E : Ty) (q : Tm C Γ (.path (.ref (.array E)))) (y : Tm C Γ (.sv E)),
      (∀ (σ : State C Γ) (s : SRef C (.ref (.array E))) (t : SRef C (.ref R)),
        q.eval σ = some s → r.eval σ = some t → s.root ≠ t.root) →
      TRule (Δ := Δ) dl{cterm array2seq[a](.app3 .push st q y, r)}
        dl{cterm array2seq[a](st, r)})

/-- `i[..]` of a memory array at an identity; a write to another object leaves it. -/
def memoryViewLaws : Prop :=
  ∀ (R : RefTy) (p : PrimTy) (a : ArrTy R (.prim p)) (m : Tm C Γ .mem) (o : Tm C Γ (.ident R))
    (d : Tm C Γ (.ident (.array (.prim p)))) (i : Tm C Γ (.val .uint)) (x : Tm C Γ (.val p)),
    (∀ (σ : State C Γ) (ρ : CEnv Δ), (dl{cfml wd(memory2seq[a](m, o))} : CFml C Γ Δ).sat σ ρ ↔
      ∃ g, ∃ id : Nat, m.eval σ = some g ∧ o.eval σ = some id ∧
        ∃ q, HRef.ofId? g.H' R id = some q) ∧
    TRule (Δ := Δ) dl{cterm |memory2seq[.dyn](m, d)|} dl{cterm toInt(tm(.app2 .mlen m d))} ∧
    TRule (Δ := Δ) dl{cterm memory2seq[a](m, o)[toInt(tm(i))]} dl{cterm tm(memGet a m o i)} ∧
    TRule (Δ := Δ) dl{cterm tm(memGet a m o i)} dl{cterm memory2seq[a](m, o)[toInt(tm(i))]} ∧
    TRule (Δ := Δ) dl{cterm memory2seq[a](memPut a m o i x, o)}
      dl{cterm memory2seq[a](m, o)[toInt(tm(i)) := tm(x)]} ∧
    (∀ (R' : RefTy) (q : PrimTy) (b : ArrTy R' (.prim q)) (o' : Tm C Γ (.ident R'))
      (y : Tm C Γ (.val q)) (s : CTm C Γ Δ (.seq p)) (σ : State C Γ) (ρ : CEnv Δ),
      o'.eval σ ≠ (o.eval σ : Option Nat) →
      (dl{cfml memory2seq[a](memPut b m o' i y, o) == s}).sat σ ρ →
      (dl{cfml memory2seq[a](m, o) == s}).sat σ ρ)

/-- The formulas of the calculus keep their meaning, halting terms included, and
a collection formula is reduced to them: membership in a finite display is
`Fml.finiteMember`, in a filter of literal values `Fml.filteredMember`, in an array
an index that reads the element, each with its definedness beside it. -/
def meaningPreserved : Prop :=
  (∀ (φ : Fml C Γ) (σ : State C Γ) (ρ : CEnv Δ),
    (dl{cfml base(φ)} : CFml C Γ Δ).sat σ ρ ↔ holds σ φ) ∧
  (∀ φ ψ : Fml C Γ,
    FRule (Δ := Δ) dl{cfml base(.not φ)} dl{cfml !base(φ)} ∧
    FRule (Δ := Δ) dl{cfml base(.and φ ψ)} dl{cfml base(φ) & base(ψ)} ∧
    FRule (Δ := Δ) dl{cfml base(.imp φ ψ)} dl{cfml base(φ) -> base(ψ)}) ∧
  (∀ (x : Var) (p : PrimTy) (φ : Fml C (.val p :: Γ)),
    FRule (Δ := Δ) dl{cfml base(.all x p φ)} dl{cfml (∀ ‹x› : p; base(φ))}) ∧
  (∀ (Γ' : Ctx) (m : Modality) (P : Prog C Γ Γ') (φ : Fml C Γ'),
    FRule (Δ := Δ) dl{cfml base(.modal m P .nil φ)} dl{cfml (⟨[P]⟩[m] base(φ))}) ∧
  (∀ c : Tm C Γ (.val .bool), FRule (Δ := Δ) dl{cfml tm(c)}
    dl{cfml wd(tm(c)) & base(.eq c (.app0 (.lit (p := .bool) true)))}) ∧
  ∀ (p : PrimTy) (a b : Tm C Γ (.val p)) (x : Var) (items : List (Tm C Γ (.val p)))
    (vals : List p.Denote) (g : Tm C (.val p :: Γ) (.val .bool)) (st : Tm C Γ .st)
    (r : Tm C Γ (.path (.ref (.array (.prim p))))) (m : Tm C Γ .mem)
    (o : Tm C Γ (.ident (.array (.prim p)))),
    FRule (Δ := Δ) dl{cfml tm(a) == tm(b)} dl{cfml wd(tm(a)) & wd(tm(b)) & base(.eq a b)} ∧
    FRule (Δ := Δ) dl{cfml tm(a) ∈ ‹.setLit (items.map .tm)›}
      dl{cfml wd(tm(a)) & wd(‹.setLit (items.map .tm)›) & base(Fml.finiteMember a items)} ∧
    FRule (Δ := Δ)
      dl{cfml tm(a) ∈ {‹x› ∈ ‹.setLit ((vals.map fun v => .app0 (.lit v)).map .tm)› | tm(g)}}
      dl{cfml wd(tm(a)) &
        wd({‹x› ∈ ‹.setLit ((vals.map fun v => .app0 (.lit v)).map .tm)› | tm(g)}) &
        base(Fml.filteredMember x a vals (.eq g (.app0 (.lit (p := .bool) true))))} ∧
    FRule (Δ := Δ) dl{cfml tm(a) ∈ array2seq[.dyn](st, r)}
      dl{cfml wd(array2seq[.dyn](st, r)) & (∃ i : .uint;
        tm(storGet .dyn (st.wk (.drop .refl)) (r.wk (.drop .refl)) (.pvV .here)) ==
          tm(a.wk (.drop .refl)))} ∧
    FRule (Δ := Δ) dl{cfml tm(a) ∈ memory2seq[.dyn](m, o)}
      dl{cfml wd(memory2seq[.dyn](m, o)) & (∃ i : .uint;
        tm(memGet .dyn (m.wk (.drop .refl)) (o.wk (.drop .refl)) (.pvV .here)) ==
          tm(a.wk (.drop .refl)))}

end Laws

/-- **Specification-only finite sets, sequences, multisets and maps**: where their
terms are defined, their laws, and the views of storage and memory arrays, for every
contract and context, over a calculus whose own formulas keep their meaning.  Two
uses: a sort of a memory array of any length leaves the multiset of its elements
and an ordered array (`sortSpec`), and a member list keeps
`|set(list[..])| == count` (`membersInv`), true of the initial state.  Both hold
under the box and under the diamond, which here as everywhere accept a run that is
out of gas; the diamond excludes divergence and a revert. -/
@[goal Solidity.Examples.Goals.SpecCollections.spec_collections "dv7-spec-collections"]
def specCollections : Prop :=
  (∀ (C : Contract) (Γ : Ctx) (Δ : List CSrt),
    collectionDefinedness C Γ Δ ∧ sequenceLaws C Γ Δ ∧ setLaws C Γ Δ ∧ multisetLaws C Γ Δ ∧
    mapLaws C Γ Δ ∧ comprehensionLaws C Γ Δ ∧ storageViewLaws C Γ Δ ∧ memoryViewLaws C Γ Δ ∧
    meaningPreserved C Γ Δ) ∧
  (∀ (m : Modality) (σ : State ExchangeSort [.mem (.array (.prim .uint))]), (sortSpec m).sat σ ()) ∧
  membersInv.sat (Δ := []) (State.init Members) () ∧
  (∀ (m : Modality) (σ : State Members [.val .uint]), (addSpec m).sat σ ())

end Solidity.Goals
