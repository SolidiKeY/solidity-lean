import Solidity.Frontend.Testing
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers
import Solidity.Tools.Run
import Solidity.Examples.Stress.Eip712Hashing.Encoding

/-!
# Stress test: an EIP-712 contract

`Eip712Hashing/Eip712Hashing.sol` enters as solc's own AST (`solc_import`): solc vouches for
the source, and a refusal costs one function instead of the file. The contract is unchanged.

* `refused`: ten of the nineteen functions elaborate; the guards name the other nine and why.
* `transferOwnership_*`, `setPaused_*`, `cancel_*`: what the storage functions change, keep and
  refuse. `cancel`'s own `spec!` stays open (`cancel_spec_open`).
* `isHash`: the hash of every field shape against `Value.enc`, on concrete values only, one of
  them the example the EIP publishes.
* `item_inj`, `order_inj`: distinct members have distinct pre-images, for orders up to a named
  collision. They speak of `Value.enc`; only the runs above tie it to the contract's functions.

`recover` has no theorem here: `sol_symex` does not finish on its 128-byte buffer in a minute.
`Eip712Hashing/Refusals.lean` holds the refusals that need no import.
-/

solc_import "Eip712Hashing/Eip712Hashing.ast.json" hash 0xb175a0ac8481a883
  as Solidity.Examples.Stress.Eip712Hashing.Eip712Hashing testing

namespace Solidity.Examples.Stress.Eip712Hashing

open scoped Scoped

/-! ### What the frontend takes -/

/-- The rows of the import report with status `s` whose reason mentions `why`. -/
def refused (s : Frontend.ImportStatus) (why : String) : List String :=
  (Eip712Hashing.report.filter fun r => reprStr r.status == reprStr s && (r.reason.splitOn why).length > 1).map (·.name)

#guard (Eip712Hashing.report.filter fun r => reprStr r.status == reprStr Frontend.ImportStatus.elaborated).map (·.name) =
  ["transferOwnership", "setPaused", "hashPerson", "hashMail", "hashItem", "hashItems", "hashWords", "hashOrder",
    "recover", "cancel"]
#guard refused .excluded "blockField.chainid" =
  ["constructor", "setDomain", "domainSeparator", "hashTypedData", "verifyMail", "authorize", "_setDomain",
    "_buildSeparator"]
#guard refused .unsupported "inside an expression in `unchecked`" = ["useNonce"]

/-! ### Storage functions -/

local instance : InContract := ⟨Eip712Hashing⟩

theorem transferOwnership_spec : ⊢ spec!{ transferOwnership } := by sol_prove
theorem setPaused_spec : ⊢ spec!{ setPaused } := by sol_prove

theorem transferOwnership_stranger :
    ⊨ᶠ dl!{ ¬ (msg.sender == owner) → [ transferOwnership(a); ] false where address a } := by sol_symex; sol_decide
theorem transferOwnership_zero : ⊨ᶠ dl!{ [ transferOwnership(address(0)); ] false } := by sol_symex; sol_decide
theorem transferOwnership_returns :
    ⊨ᶠ dl!{ msg.sender == owner → ¬ (a == 0) → ⟨ transferOwnership(a); ⟩ owner == a where address a } := by
  sol_symex; sol_decide
theorem setPaused_returns : ⊨ᶠ dl!{ msg.sender == owner → ⟨ setPaused(b); ⟩ true where bool b } := by
  sol_symex; sol_decide
theorem setPaused_stranger : ⊨ᶠ dl!{ [ setPaused(b); ] msg.sender == owner where bool b } := by sol_symex; sol_decide

theorem cancel_returns :
    ⊨ᶠ dl!{ spent[msg.sender][h] == false → ⟨ cancel(h); ⟩ spent[msg.sender][h] == true } := by sol_symex; sol_decide
theorem cancel_twice : ⊨ᶠ dl!{ spent[msg.sender][h] == true → [ cancel(h); ] false } := by sol_symex; sol_decide
/-- If `cancel` returns (`cancel_returns`, `cancel_twice` say when), every other order id, of any
maker, keeps its flag; so does this id of every other maker. -/
theorem cancel_keeps_ids : ⊨ᶠ dl!{ ¬ (i == h) → (spent[k][i] == true → [ cancel(h); ] spent[k][i] == true) ∧
    (spent[k][i] == false → [ cancel(h); ] spent[k][i] == false) } := by sol_symex <;> sol_decide
theorem cancel_keeps_makers :
    ⊨ᶠ dl!{ ¬ (k == msg.sender) → (spent[k][i] == true → [ cancel(h); ] spent[k][i] == true) ∧
      (spent[k][i] == false → [ cancel(h); ] spent[k][i] == false) } := by sol_symex <;> sol_decide
theorem cancel_keeps_nonces : ⊨ᶠ dl!{ owner == o → nonces[k] == n → [ cancel(h); ] (owner == o ∧ nonces[k] == n)
    where address o } := by sol_symex; sol_decide
/-- The two-key frame of `spent` in `cancel`'s `assignable`; `cancel_keeps_ids` and
`cancel_keeps_makers` are what holds instead. -/
theorem cancel_spec_open : True := by
  fail_if_success have : ⊢ spec!{ cancel } := by sol_prove
  trivial

/-! ### The struct hashes -/

/-- An ASCII string's bytes. -/
def ascii (s : String) : List UInt8 := s.toList.map fun c => c.toNat.toUInt8

def itemValue (p : Word × Word) : Value :=
  .struct (ascii "Item(address token,uint256 amount)") [.word p.1, .word p.2]
def personValue (name : String) (wallet : Word) : Value :=
  .struct (ascii "Person(string name,address wallet)") [.bytes (ascii name), .word wallet]
def mailValue (sender receiver : Value) (contents : String) : Value :=
  .struct (ascii "Mail(Person from,Person to,string contents)Person(string name,address wallet)")
    [sender, receiver, .bytes (ascii contents)]
/-- The members of an `Order`, a `bool` as `0` or `1`. -/
def orderValue (maker : Word) (deposit : Word × Word) (wanted : List (Word × Word)) (fees : List Word)
    (expiry fill salt : Word) : Value :=
  .struct (ascii ("Order(address maker,Item deposit,Item[] wanted,uint256[] fees,uint64 expiry,bool partialFill," ++
    "bytes32 salt)Item(address token,uint256 amount)"))
    [.word maker, itemValue deposit, .array (wanted.map itemValue), .array (fees.map .word), .word expiry, .word fill,
      .word salt]

instance (n : Nat) : OfNat Word n := ⟨uintOfNat n⟩

/-- Running `ss` from a fresh state leaves in `h` the 32 bytes `v` encodes to. -/
def isHash [FreshNames] (ss : List RawStmt) (v : Value) : Bool :=
  match elabProgS Eip712Hashing ss with
  | .ok ⟨_, P⟩ => match Prog.localAfterT (Tools.freshState Eip712Hashing) P "h" with
    | .ok (some (.uint w)) => word32 w == v.enc
    | _ => false
  | .error _ => false

#guard isHash (sol_raw!{ bytes32 h = hashItem(5, 6); }) (itemValue (5, 6))
#guard !isHash (sol_raw!{ bytes32 h = hashItem(5, 6); }) (itemValue (6, 5))
#guard isHash (sol_raw!{ bytes32 h = hashPerson(Person("Cow", 7)); }) (personValue "Cow" 7)
#guard isHash (sol_raw!{ uint256[] memory a = new uint256[](2); a[0] = 6; a[1] = 7;
  bytes32 h = hashWords(a); }) (.array [.word 6, .word 7])
#guard isHash (sol_raw!{ Item[] memory a = new Item[](0); bytes32 h = hashItems(a); }) (.array [])
#guard isHash (sol_raw!{ Item[] memory a = new Item[](2); a[0] = Item(1, 2); a[1] = Item(3, 4);
  bytes32 h = hashItems(a); }) (.array [itemValue (1, 2), itemValue (3, 4)])
#guard isHash (sol_raw!{
  bytes32 h = hashMail(Mail(Person("Cow", 0xCD2a3d9F938E13CD947Ec05AbC7FE734Df8DD826),
    Person("Bob", 0xbBbBBBBbbBBBbbbBbbBbbbbBBbBbbbbBbBbbBBbB), "Hello, Bob!")); })
  (mailValue (personValue "Cow" 0xCD2a3d9F938E13CD947Ec05AbC7FE734Df8DD826)
    (personValue "Bob" 0xbBbBBBBbbBBBbbbBbbBbbbbBBbBbbbbBbBbbBBbB) "Hello, Bob!")
#guard isHash (sol_raw!{ Item[] memory a = new Item[](2); a[0] = Item(1, 2); a[1] = Item(3, 4);
  uint256[] memory f = new uint256[](2); f[0] = 6; f[1] = 7;
  bytes32 h = hashOrder(Order(9, Item(5, 6), a, f, 8, true, 10)); })
  (orderValue 9 (5, 6) [(1, 2), (3, 4)] [6, 7] 8 1 10)
#guard isHash (sol_raw!{ Item[] memory a = new Item[](0); uint256[] memory f = new uint256[](0);
  bytes32 h = hashOrder(Order(9, Item(5, 6), a, f, 8, false, 10)); }) (orderValue 9 (5, 6) [] [] 8 0 10)
-- The mail hash the EIP publishes for its example.
#guard (mailValue (personValue "Cow" 0xCD2a3d9F938E13CD947Ec05AbC7FE734Df8DD826)
    (personValue "Bob" 0xbBbBBBBbbBBBbbbBbbBbbbbBBbBbbbbBbBbbBBbB) "Hello, Bob!").enc =
  word32 (uintOfNat 0xc52c0ee5d84264471806290a3f2c4cecfc5490626bf912d01f240d7a274b371e)

/-! ### Distinct members, distinct pre-images -/

/-- Two items with one pre-image are equal: the members are atomic, so there is no collision to exclude. -/
theorem item_inj {t a t' a' : Word} (h : word32 (hashBytes (ascii "Item(address token,uint256 amount)")) ++
    encs [.word t, .word a] = word32 (hashBytes (ascii "Item(address token,uint256 amount)")) ++
    encs [.word t', .word a']) : t = t' ∧ a = a' := by
  rcases encs_inj _ _ (by simp only [Sames, Value.Same, and_self]) (List.append_cancel_left h) with e | ⟨p, hp, _⟩
  · simpa using e
  · simp [hasheds, Value.hashed] at hp

theorem sames_map {α : Type} (f : α → Value) (hf : ∀ x y, (f x).Same (f y)) :
    ∀ xs ys : List α, Sames (xs.map f) (ys.map f)
  | [], _ => by simp only [List.map_nil, Sames]
  | _ :: _, [] => by simp only [List.map_nil, List.map_cons, Sames]
  | x :: xs, y :: ys => by simp only [List.map_cons, Sames]; exact ⟨hf x y, sames_map f hf xs ys⟩

/-- Two orders with one hash are equal member by member, or two different strings hashed on
the way, one for each order, collide. -/
theorem order_inj {m m' e e' p p' s s' : Word} {d d' : Word × Word} {ws ws' : List (Word × Word)} {fs fs' : List Word}
    (h : (orderValue m d ws fs e p s).enc = (orderValue m' d' ws' fs' e' p' s').enc) :
    (m = m' ∧ d = d' ∧ ws = ws' ∧ fs = fs' ∧ e = e' ∧ p = p' ∧ s = s') ∨
      Collides (orderValue m d ws fs e p s).hashed (orderValue m' d' ws' fs' e' p' s').hashed := by
  have hs : ∀ x y, (itemValue x).Same (itemValue y) := fun x y => by
    simp only [itemValue, Value.Same, Sames, and_self, List.length_cons]
  have hw : ∀ x y, (Value.word x).Same (.word y) := fun x y => by simp only [Value.Same]
  have hi : ∀ x y, itemValue x = itemValue y → x = y := fun x y e => by
    simp only [itemValue, Value.struct.injEq, List.cons.injEq, Value.word.injEq] at e
    exact Prod.ext e.2.1 e.2.2.1
  refine (Value.enc_inj _ _ ?_ h).imp_left fun e => ?_
  · simp only [orderValue, Value.Same, Sames, List.length_cons, hs, sames_map _ hs, sames_map _ hw, and_self]
  · simp only [orderValue, Value.struct.injEq, List.cons.injEq, Value.word.injEq, Value.array.injEq, true_and,
      and_true, List.map_inj_right hi, List.map_inj_right fun _ _ => Value.word.inj] at e
    exact ⟨e.1, hi _ _ e.2.1, e.2.2⟩

/-- info: 'Solidity.Examples.Stress.Eip712Hashing.order_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms order_inj
/-- info: 'Solidity.Examples.Stress.Eip712Hashing.cancel_keeps_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cancel_keeps_ids
/-- info: 'Solidity.Examples.Stress.Eip712Hashing.transferOwnership_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transferOwnership_spec

end Solidity.Examples.Stress.Eip712Hashing
