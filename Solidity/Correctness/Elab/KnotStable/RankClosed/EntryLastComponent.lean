import Solidity.Correctness.Elab.KnotStable.RankClosed.CallTrailing
import Solidity.Correctness.Elab.KnotStable.RankClosed.ReasonTrailing
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementClosed
import Solidity.Correctness.Elab.KnotStable.RankClosed.PassCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.PassCostTrailing
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat

/-!
# A last component that drops where hoists are prepared

The common rank of the elaborator compares a leading component, a payment and `FreshCallValue.refined C`.
On a tie of the first two, `refined C` can rise where a pass writes calls: from `if (x[y] == b) {}` to its
hoist. `level` is a component to stand in front of it. It is a pair of numbers in lexicographic order, and
depends on neither the contract nor the scope.

* `depth e` counts along the costliest path of `e`. First the nodes whose arms write statements after a
  pass: `**`, `/`, conversions to `bytesN`, `#bytesPrefix`, `#callValue`, the members `selector` and
  `address`. Then the conditionals (`&&`, `||`, `?:`, compound assignment) above all of these.
* The arguments of an encoder count nothing (`encoder`), since `fnPure` writes conversions to `bytesN` there.
* `level` of a statement is one conditional above its expressions, and one more for each invariant that a loop
  joins. `quiet` statements, which are no site of an own hoist, are level with their expressions,
  and a call statement `e(as);` counts as `#callValue(e, as)`. A declaration of the syntactic form `T x = y.m`
  (`word`), which holds a word of hashed bytes, counts nothing.

This file proves that **no pass before the hoists raises the depth** (`prepared_depth`): `orderNamed`, `fnPure`,
`bytesPure` and `narrowPure`, for every contract, scope and typing context.

**The rank** is `closing d q`: any earlier components `d`, then `level`, then any `q` in `Nat`, lexicographically.
`d` stands for the leading and the payment component and has to stay (`Stays`) at each site. The theorems on
whole structures ask that at every field of `Sites` and at every block, which is more than they use.

* **It drops, whatever `q` does,** from a statement to what its prepared expressions request: in the fields `own`,
  `data` and `held` of `HoistBoundsV2` at any statements (`hoist_bounds`; `read` needs a drop of `q`), and in the low
  inputs of `transfer` (`transfer`) and of a lowered loop (`loweredLoop`). So it does from a call statement to
  its call (`called_falls`).
* **A drop of `q` is kept** exactly where `level` does not rise, at a tie of `d` (`keeps`, `keeps_iff`). It does not
  rise to a statement of a block (`nested`); in `BranchBoundsV2`, the revert of `requireReason` included
  (`branch_bounds`); from any statement but `word` to what its expressions request (`asked_keeps`); from a hoist
  to the requests of `MemberRequest` and `EarlyRequest`, but at an encoder (`member_keeps`), and to the
  statements of `Generated` and `EarlyGenerated`, `#bytesPrefix` included (`generated_keeps`); in the call tail,
  with the premises below (`tail_level`). `trailing_inputs` takes `ReasonTrailing.trailing C` for `q`.
* **Where `level` can rise, so that `d` has to drop**: from the hoist of an encoder to its arguments and to the
  statements that it writes; from `abi.decode` and slices to theirs; from a function value that is called by its
  name to the selector chain (`chain`); from a `.callRet` of `#callValue` to a call statement of its dispatch
  (`FreshCallValue.CapturePays`). That the leading and the payment component drop there is not proved.
* **At sites of `PassCostTrailing`**: the rank drops at `if (x[y] == b) {}` and at a computed reason of `require`
  (`sites_fall`), and keeps the drop of `refined C` at `prefix_rises`, where `pending C` loses it at a tie of `d`
  (`prefix_keeps`).
* **No base of `CallTrailing`**, which is in `Nat` and drops with every drop of `refined C` (`Follows`), drops from
  `if (x[y] == b) {}` to its hoist (`no_base`). So, at a tie of `d`, such a base cannot
  replace a component in front of `refined C`; `level` is one choice of that component.

**Named premises.** `Shallow R`: an output of a hoist is no deeper than its input. It is not proved of production.
In `tail_level` also: the call is no encoder, no declared function has a name that is counted, no member of a
struct literal is called `selector` or `address`, and a selector chain is requested only by `#callValue`.

**Not treated**: the encoder, decoder and slice arms, `sourceLoop` before it is lowered, the statements that
`unchecked` rewrites, `try` and the dispatch of a `.callRet`. `Solidity.Goals.elabKernelTotal` is not proved.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryLastComponent
open Semantics ElabV2 ElabAgree ElabAgree.StmtDecreases LoopPreparationPeak
open HoistCallTailDecreases (Requests Output powerBlock)
open LoopCodings (most most_le)
open PassCodings (Kept mapExprsM_kept)
open TryPushCodings (le_most)
open ElabNarrowBounds (obs_pure obs_any)
open StatementLexLift (pair Stays rel_iff)

variable {C : Contract} {sc sc' : ElabScope} {f : String} {a b e x : RawExpr} {as bs : List RawExpr}
  {s t : RawStmt} {i j : Call} {R : RawExpr → RawExpr → Prop} {B n : Nat} {p q r : Nat × Nat}

/-! ## The component -/
/-- The calls that count: a conversion to `bytesN`, what the passes make of it, and a call of a function value.
Their arms write `if` statements. -/
def counted (f : String) : Bool := (bytesTy? f).isSome || f.startsWith "#bytesPrefix" || f == callValueName
/-- An encoder. Its arguments are not counted, since `fnPure` writes conversions to `bytesN` there. -/
def encoder (f : String) : Bool := f == "abi.encodeCall" || encodeBuiltin f
/-- Above a node that is counted in the first coordinate: the conditionals below it are forgotten. -/
def up (p : Nat × Nat) : Nat × Nat := (p.1 + 1, 0)
/-- Above `n` conditionals. -/
def raise (n : Nat) (p : Nat × Nat) : Nat × Nat := (p.1, p.2 + n)
/-- The larger of two in lexicographic order. -/
def sup (p q : Nat × Nat) : Nat × Nat := if p.1 < q.1 then q else if q.1 < p.1 then p else (p.1, max p.2 q.2)
/-- What an operator counts. Narrowing writes a conditional below a signed quotient, so `/` counts first. -/
def step : BinOp → Nat × Nat → Nat × Nat
  | .pow | .div => up
  | .and | .or => raise 1
  | _ => id
/-- What a call counts. -/
def toll (f : String) (p : Nat × Nat) : Nat × Nat := if counted f then up p else if encoder f then (0, 0) else p
mutual
/-- **The depth** along the costliest path: the nodes counted first, and the conditionals above them all. -/
def depth : RawExpr → Nat × Nat
  | .num _ | .name _ | .bool _ | .env _ => (0, 0)
  | .field a m => if m = "selector" ∨ m = "address" then up (depth a) else depth a
  | .unop _ a | .incDec _ a | .newArr _ a => depth a
  | .index a b | .assign a b => sup (depth a) (depth b)
  | .binop op a b => step op (sup (depth a) (depth b))
  | .opAssign _ a b => raise 1 (sup (depth a) (depth b))
  | .ternary a b c => raise 1 (sup (depth a) (sup (depth b) (depth c)))
  | .modular _ a b c => sup (depth a) (sup (depth b) (depth c))
  | .call f as | .named f _ as => toll f (depths as)
  | .tuple as => depths as
def depths : List RawExpr → Nat × Nat
  | [] => (0, 0)
  | a :: as => sup (depth a) (depths as)
end
/-- The most invariants that a loop in `s` joins by `&&`. -/
def joined (s : RawStmt) : Nat := most (fun | .tuple as => as.length | _ => 0) (s.flatMapDeep fun
  | .loop a .. | .whileLoop a .. | .doWhile a .. | .forLoop a .. => [.tuple a.inv]
  | _ => [])
/-- The declaration of a word read from the bytes that a hash captured. -/
def word : RawStmt → Bool
  | .decl _ _ (some (.field (.name _) _)) => true
  | _ => false
/-- The statements that are no site of an own hoist. -/
def quiet : RawStmt → Bool
  | .decl .. | .declMemory .. | .declStorage .. | .assign .. => true
  | _ => false
/-- The expressions of a statement. The statement `e(as);` counts as the call of the function value `e`. -/
def asks : RawStmt → List RawExpr
  | .call e as => [.call callValueName (e :: as)]
  | s => s.exprs
/-- The depth of a statement and of those nested in it. -/
def deep (s : RawStmt) : Nat × Nat := depths (s.flatMapDeep asks)
/-- **The component**, in lexicographic order. A statement that is not `quiet` is above its expressions. -/
def level : Call → Nat × Nat
  | .hoist e => depth e
  | .callRet f as .. => depth (.call f as)
  | .stmt s => if word s then (0, 0) else if quiet s then deep s else raise (joined s + 1) (deep s)

/-! ## At the named sites -/
section Sites
open RankPotential (byteTest byteAt)
private def lowered : RawExpr := .binop .eqB (byteAt (.name "y")) (.name "b")
private def sent (a : RawExpr) : Call := .stmt (.call (.field (.env .msgSender) "transfer") [a])
#guard level (.stmt (.ite (byteTest (.name "y")) [] [])) == (0, 1)
#guard level (.stmt (.loop {} (byteTest (.name "y")) [])) == (0, 1)
#guard level (.hoist lowered) == (0, 0)
#guard level (sent (.call "f" [])) == (1, 1) && level (.hoist (.call "f" [])) == (0, 0)
#guard level (.stmt (PassCostTrailing.prefixStep "b" "w")) == (0, 1) && level (.hoist PassCostTrailing.prefixed) == (1, 0)
-- An encoder counts nothing, and its arguments do: `d` has to drop there.
#guard level (.hoist (.call "abi.encode" [.binop .and (.name "p") (.name "q")])) == (0, 0)
#guard level (.hoist (.binop .and (.name "p") (.name "q"))) == (0, 1)
end Sites

/-! ## The order -/
/-- `p` does not exceed `q` in lexicographic order. -/
def Le (p q : Nat × Nat) : Prop := p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 ≤ q.2
theorem Le.trans (h : Le p q) (k : Le q r) : Le p r := by unfold Le at *; omega
theorem Le.refl (p : Nat × Nat) : Le p p := .inr ⟨rfl, Nat.le_refl _⟩
/-- A pair as a number, to a base `B`: the lemmas on the passes are about numbers. -/
def enc (B : Nat) (p : Nat × Nat) : Nat := p.1 * (B + 1) + min p.2 B
theorem enc_le : enc B p ≤ enc B q ↔ p.1 < q.1 ∨ p.1 = q.1 ∧ min p.2 B ≤ min q.2 B := by
  unfold enc; rcases Nat.lt_trichotomy p.1 q.1 with h | h | h
  · have := Nat.mul_le_mul_right (B + 1) h; rw [Nat.succ_mul] at this; omega
  · rw [h]; omega
  · have := Nat.mul_le_mul_right (B + 1) h; rw [Nat.succ_mul] at this; omega
theorem le_iff : Le p q ↔ ∀ B, enc B p ≤ enc B q := by
  simp only [enc_le, Le]; exact ⟨fun h B => by omega, fun h => by have := h (p.2 + q.2); omega⟩
theorem enc_sup (B : Nat) (p q : Nat × Nat) : enc B (sup p q) = max (enc B p) (enc B q) := by
  have := @enc_le B p q; have := @enc_le B q p
  unfold sup; split
  · omega
  · split
    · omega
    · have : p.1 = q.1 := by omega
      simp only [enc, this] at *; omega
theorem sup_zero : sup p (0, 0) = p := by obtain ⟨_ | _, _⟩ := p <;> simp [sup]
theorem zero_sup : sup (0, 0) p = p := by obtain ⟨_ | _, _⟩ := p <;> simp [sup]
theorem enc_zero (B : Nat) : enc B (0, 0) = 0 := by simp [enc]
theorem sup_fst (p q : Nat × Nat) : (sup p q).1 = max p.1 q.1 := by unfold sup; repeat' split
                                                                    all_goals (try dsimp only); omega
theorem up_mono (h : enc B p ≤ enc B q) : enc B (up p) ≤ enc B (up q) := by rw [enc_le] at *; dsimp only [up]; omega
theorem raise_mono (h : enc B p ≤ enc B q) : enc B (raise n p) ≤ enc B (raise n q) := by
  rw [enc_le] at *; dsimp only [raise]; omega
theorem le_up (p : Nat × Nat) : Le p (up p) := .inl (Nat.lt_succ_self _)
theorem le_raise (n : Nat) (p : Nat × Nat) : Le p (raise n p) := .inr ⟨rfl, Nat.le_add_right _ _⟩
theorem enc_up (h : n ≤ enc B p) : n ≤ enc B (up p) := Nat.le_trans h (le_iff.1 (le_up p) B)
theorem enc_raise {m : Nat} (h : n ≤ enc B p) : n ≤ enc B (raise m p) := Nat.le_trans h (le_iff.1 (le_raise m p) B)
theorem step_eq : step .pow = up ∧ step .div = up ∧ step .and = raise 1 ∧ step .or = raise 1 ∧ ∀ op : BinOp,
    (op = .pow → False) → (op = .div → False) → (op = .and → False) → (op = .or → False) → step op = id :=
  ⟨rfl, rfl, rfl, rfl, fun op => step.eq_5 op⟩
theorem step_mono {op : BinOp} (h : enc B p ≤ enc B q) : enc B (step op p) ≤ enc B (step op q) := by
  cases op <;> first | exact h | exact up_mono h | exact raise_mono h
theorem le_step {op : BinOp} (h : n ≤ enc B p) : n ≤ enc B (step op p) := by
  cases op <;> first | exact h | exact enc_up h | exact enc_raise h
theorem toll_mono (h : enc B p ≤ enc B q) : enc B (toll f p) ≤ enc B (toll f q) := by
  unfold toll; repeat' split
  · exact up_mono h
  · exact Nat.le_refl _
  · exact h
theorem depths_le : enc B (depths as) ≤ n ↔ ∀ a ∈ as, enc B (depth a) ≤ n := by
  induction as <;> simp_all [depths, enc_sup, enc_zero, Nat.max_le]
theorem depth_mem (h : x ∈ as) : enc B (depth x) ≤ enc B (depths as) := depths_le.1 (Nat.le_refl _) x h

/-! ## Names -/
section
open Correctness.Lowering.Total.FunctionTypeParserLaws Correctness.Lowering.Total.FunctionTypeRoundTrip
private theorem heads {l : List Char} (five : l.take 5 = "bytes".data → natL (l.drop 5) = none)
    (twelve : l.take 12 ≠ "#bytesPrefix".data) (own : l ≠ callValueName.data) : counted ⟨l⟩ = false := by
  have ty : bytesTy? ⟨l⟩ = none := by
    unfold bytesTy?; rw [startsWith_lit, Str.drop_mk, toNat?_mk]
    split
    · rw [five (of_decide_eq_true ‹_›)]
    · rfl
  have ne : ((⟨l⟩ : String) == callValueName) = false :=
    beq_eq_false_iff_ne.mpr fun h => own (congrArg String.data h)
  rw [counted, ty, ne, (startsWith_lit l "#bytesPrefix").trans (decide_eq_false twelve)]; rfl
private abbrev encoders : List String := ["abi.encode", "abi.encodePacked", "string.concat", "bytes.concat",
  "abi.encodeWithSelector", "abi.encodeWithSignature", "abi.encodeCall"]
private abbrev plain : List String := ["bytes", "string", "uint8", "uint", "int", "keccak256", "sha256", "ripemd160",
  "uint256", "#array", "ecrecover", "erc7201", bytesIndexName, bytesLitName]
private theorem plain_names : ∀ f ∈ plain ++ encoders, counted f = false := fun f h => by
  have := List.all_eq_true.mp (show (plain ++ encoders).all (fun f =>
    decide (f.data.take 5 = "bytes".data → natL (f.data.drop 5) = none) &&
      f.data.take 12 != "#bytesPrefix".data && f.data != callValueName.data) = true by decide) f h
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at this
  exact heads this.1.1 this.1.2 this.2
end
private theorem encoder_eq (h : encoder f = true) : toll f p = (0, 0) := by
  have : f ∈ encoders := by
    simp only [encoder, encodeBuiltin, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with rfl | h <;> first | decide | exact h
  rw [toll, plain_names f (List.mem_append_right _ this), h]; rfl
private theorem plain_eq (h : f ∈ plain) : toll f p = p := by
  rw [toll, plain_names f (List.mem_append_left _ h), (by decide : ∀ f ∈ plain, encoder f = false) f h]; rfl
private theorem counted_eq (h : counted f = true) : toll f p = up p := if_pos h
/-- The calls to generated names that the passes write. -/
private theorem writes : (∀ P n p, toll (tyName P n) p = p) ∧ (∀ n p, toll (abiBytesMark n) p = p) ∧
    ∀ (n : Nat) p, toll ("#bytesPrefix" ++ toString n) p = up p := by
  refine ⟨fun P n p => ?_, fun n p => ?_, fun n p => counted_eq ?_⟩
  · have : counted (tyName P n) = false ∧ encoder (tyName P n) = false := by
      unfold tyName; split <;> cases P <;> exact ⟨heads (fun h => absurd h (by simp))
        (by simp) (by simp [callValueName]),
        by simp [encoder, encodeBuiltin, String.ext_iff, PrimTy.toStr, toString]⟩
    rw [toll, this.1, this.2]; rfl
  · have : counted (abiBytesMark n) = false ∧ encoder (abiBytesMark n) = false :=
      ⟨heads (fun h => absurd h (by simp)) (by simp) (by simp [callValueName]),
        by simp [encoder, encodeBuiltin, String.ext_iff, abiBytesMark, toString]⟩
    rw [toll, this.1, this.2]; rfl
  · show (_ || String.startsWith ⟨"#bytesPrefix".data ++ (toString n).data⟩ _ || _) = true
    rw [(Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit _ _).trans
      (decide_eq_true (List.take_left' rfl)), Bool.or_true, Bool.true_or]
/-- The calls to fixed names that the passes and the arms write. -/
private theorem fixed_eq : (∀ p, toll "uint8" p = p) ∧ (∀ p, toll "uint" p = p) ∧ (∀ p, toll "int" p = p) ∧
    (∀ p, toll "bytes" p = p) ∧ (∀ p, toll "string" p = p) ∧ (∀ p, toll "uint256" p = p) ∧
    (∀ p, toll "#array" p = p) ∧ (∀ p, toll "keccak256" p = p) ∧ (∀ p, toll "ecrecover" p = p) ∧
    (∀ p, toll "erc7201" p = p) ∧ (∀ p, toll bytesIndexName p = p) ∧
    (∀ p, toll callValueName p = up p) ∧ ∀ p, toll "abi.encode" p = (0, 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => counted_eq (by simp [counted]),
    fun _ => encoder_eq (by decide)⟩ <;> exact fun _ => plain_eq (by decide)
private theorem literal_eq (bs : List Nat) : depth (.bytesLit bs) = (0, 0) := by
  have : depths (bs.map RawExpr.num) = (0, 0) := by induction bs <;> simp_all [depths, depth, sup]
  rw [RawExpr.bytesLit, depth, plain_eq (by decide), this]

/-! ## The passes -/
attribute [local irreducible] depth depths
/-- Reduce depths to those of the variables. -/
local macro "sound" : tactic => `(tactic| (
  (try simp only [fixed_eq, depths, depth, step_eq, id, sup_zero] at *) <;>
    (try with_reducible first
      | refine up_mono ?_ | refine raise_mono ?_ | refine step_mono ?_ | refine enc_up ?_) <;>
    (try simp only [enc_sup, enc_zero] at *) <;> first | with_reducible exact Nat.le_refl _ | omega))
private theorem args_le (h : ArgsLE (fun e => enc B (depth e)) bs as) : enc B (depths bs) ≤ enc B (depths as) := by
  induction h <;> simp only [depths, enc_sup] at * <;> omega
/-- Rebuild a node from parts that are no deeper. -/
local macro "rebuild" : tactic => `(tactic| (
  (try simp only [depth] at *) <;> (try split) <;> first
    | omega
    | ((try with_reducible first
          | refine up_mono ?_ | refine raise_mono ?_ | refine step_mono ?_ | refine toll_mono ?_) <;>
        (try simp only [enc_sup] at *) <;> omega)))
private theorem constructors : Constructors fun e => enc B (depth e) := by
  constructor
  case call | named | tuple => intros; have := args_le ‹_›; rebuild
  all_goals intros; rebuild
private theorem selected (ps ns : List String) :
    enc B (depths (ps.map fun p => (lookupBy p (ns.zip as)).getD (.num 0))) ≤ enc B (depths as) :=
  depths_le.2 fun a ha => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
    cases hl : lookupBy p (ns.zip as)
    · simp only [Option.getD_none, depth, enc_zero]; exact Nat.zero_le _
    · exact depth_mem (List.of_mem_zip (lookupBy_eq_some_mem hl)).2
private theorem order_terms : OrderTerms fun e => enc B (depth e) where
  modular f op a b k h := by
    have : encoder f = false := by
      unfold ModOp.ofName? at h; split at h <;> first | decide | cases h
    simp only [depth, toll, this, depths, sup_zero, Bool.false_eq_true, if_false]; split
    · exact enc_up (Nat.le_refl _)
    · exact Nat.le_refl _
  select f ns args ps := by rw [depth, depth]; exact toll_mono (selected ps ns)
private theorem casts : ByteCasts fun e => enc B (depth e) where
  literal _ _ := by simp only [depth, enc_zero]; exact Nat.zero_le _
  widen m n e _ := by unfold widenBytes; (try simp only [depth, writes]); sound
section Passes
variable [FreshNames] {Γ : ECtx}
private theorem byte_terms : ByteTerms C Γ fun e => enc B (depth e) := by
  constructor
  case erase => intro f a h; have : f = "bytes" ∨ f = "string" := by simpa [dynBytesTy] using h
                rcases this with rfl | rfl <;> sound
  case fixed =>
    intro f n o a out ty run; dsimp only; rw [depth, counted_eq (by simp [counted, ty])]
    cases lit : o.bytesLit? <;> simp only [lit, pure_bind] at run
    case some => obtain ⟨_, _, run⟩ := bind_ok run; cases run; simp only [depth, enc_zero]; exact Nat.zero_le _
    split at run <;> cases run <;> (repeat' split) <;> (try unfold widenBytes) <;>
      (try simp only [depth, writes]) <;> sound
  case byteIndex => intro n b i y run; unfold bytesAt at run; (repeat' split at run) <;> cases run <;> sound
  all_goals intros; (try simp only [depth, writes]); sound
private theorem member_le (hm : extMember? C Γ e = some (x, f)) :
    ∃ a, e = .field a f ∧ Le (depth x) (depth a) ∧ Le (depth a) (depth e) ∧ x.nodes < e.nodes := by
  have size := extMember?_nodes hm
  unfold extMember? extRecv? at hm; repeat' split at hm
  all_goals simp only [Option.map_some, Option.map_none, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hm
  all_goals obtain ⟨rfl, rfl⟩ := hm
  all_goals refine ⟨_, rfl, by (try simp only [depth]); exact .refl _, ?_, size⟩
  all_goals rw [depth.eq_5]; split <;> first | exact le_up _ | exact .refl _
omit [FreshNames] in
private theorem maps {G : RawExpr → Except String RawExpr} (run : as.mapM G = .ok bs)
    (keep : ∀ a ∈ as, ∀ b, G a = .ok b → enc B (depth b) ≤ enc B (depth a)) :
    enc B (depths bs) ≤ enc B (depths as) := by
  induction as generalizing bs with
  | nil => cases run; exact Nat.le_refl _
  | cons a as ih =>
    rw [List.mapM_cons] at run; obtain ⟨b, hb, run⟩ := bind_ok run; obtain ⟨cs, hs, run⟩ := bind_ok run
    cases run; have := keep a (.head _) b hb; have := ih hs fun x hx => keep x (.tail _ hx)
    simp only [depths, enc_sup]; omega
/-- Take the results of a pass on the parts of a node. -/
local macro "parts " run:ident ih:ident many:ident : tactic => `(tactic| repeat' first
  | (obtain ⟨b, hb, h⟩ := bind_ok $run; clear $run; have $run := h; clear h; have := $ih _ (by omega) b hb)
  | (obtain ⟨bs, hs, h⟩ := bind_ok $run; clear $run; have $run := h; clear h; have := $many (by omega) hs))
/-- The member arm: a member of the function's type is counted, as the quotient that takes it apart is. -/
private theorem field_keep {out : RawExpr} {m : String} (run : fnPure C Γ (.field e m) = .ok out)
    (ih : ∀ a, a.nodes ≤ e.nodes → ∀ b, fnPure C Γ a = .ok b → enc B (depth b) ≤ enc B (depth a)) :
    enc B (depth out) ≤ enc B (depth (.field e m)) := by
  have he := ih e (Nat.le_refl _)
  have one : enc B (depth e) ≤ enc B (depth (.field e m)) := by
    rw [depth]; split <;> first | exact enc_up (Nat.le_refl _) | exact Nat.le_refl _
  rw [fnPure_field] at run
  extract_lets base typed at run
  have hbase (u : PUnit) (hb : base u = .ok out) : enc B (depth out) ≤ enc B (depth (.field e m)) := by
    dsimp -zeta only [base] at hb; split at hb
    · rename_i hm; obtain ⟨_, ⟨⟩, less, _, small⟩ := member_le hm; have := le_iff.1 less B
      split at hb
      · obtain ⟨b, eb, hb⟩ := bind_ok hb; cases hb
        have := ih _ (Nat.le_of_lt_succ (by simpa [RawExpr.nodes, Nat.add_comm] using small)) b eb
        refine Nat.le_trans ?_ one; simp only [depth, step_eq, id, sup_zero]; omega
      · cases hb
    · obtain ⟨b, eb, hb⟩ := bind_ok hb; cases hb; have := he b eb; simp only [depth]
      split <;> first | exact up_mono this | exact this
  have htyped (hm : (m == "selector" || m == "address") = true) (u : Unit) (hb : typed u = .ok out) :
      enc B (depth out) ≤ enc B (depth (.field e m)) := by
    replace hm : m = "selector" ∨ m = "address" := by simpa using hm
    dsimp -zeta only [typed] at hb; split at hb
    · split at hb
      · obtain ⟨b, eb, hb⟩ := bind_ok hb; have := up_mono (he b eb); have := enc_up (Nat.le_refl (enc B (depth b)))
        split at hb <;> cases hb <;> simp only [depth, step_eq, id, sup_zero, enc_sup, if_pos hm] <;> omega
      · exact hbase PUnit.unit (by simpa only [pure_bind] using hb)
    · exact hbase PUnit.unit (by simpa only [pure_bind] using hb)
  split at run
  · split at run
    · rename_i hm; obtain ⟨_, _, less, le, small⟩ := member_le hm
      extract_lets selector at run
      split at run
      · obtain ⟨b, eb, run⟩ := bind_ok run; cases run
        exact Nat.le_trans (ih _ (by omega) _ eb) (Nat.le_trans (le_iff.1 (less.trans le) B) one)
      · simp only [pure_bind] at run; dsimp -zeta only [selector] at run; split at run <;> cases run
        simp only [depth, enc_zero]; exact Nat.zero_le _
    · exact htyped ‹_› () (by simpa only [pure_bind] using run)
  · exact hbase PUnit.unit (by simpa only [pure_bind] using run)
/-- **The function-value pass**, whose conversions to `bytesN` stand below encoders. -/
theorem fn_keep (e out : RawExpr) (run : fnPure C Γ e = .ok out) : enc B (depth out) ≤ enc B (depth e) := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) (b : RawExpr) (hb : fnPure C Γ a = .ok b) := fn_keep a b hb
  have many {as bs} (small : RawExpr.nodesList as < e.nodes) (hs : as.mapM (fnPure C Γ) = .ok bs) :=
    maps hs fun a ha b hb => ih a (by have := RawExpr.nodes_lt_of_mem ha; omega) b hb
  obtain ⟨num, name, bool, env⟩ := fnPure_other C Γ
  cases e <;> simp only [RawExpr.nodes] at ih many
  case field e m => exact field_keep run fun a ha => ih a (by omega)
  case call f as =>
    cases as with
    | nil => rw [fnPure_call_nil] at run; cases run; exact Nat.le_refl _
    | cons h as =>
      simp only [RawExpr.nodesList] at ih many
      by_cases code : (f == "abi.encodeCall") = true
      · have code' : encoder f = true := by simp [encoder, code]
        rw [fnPure_encodeCall C Γ f h as code] at run; dsimp only at run
        repeat' first
          | (cases run; done) | (cases run; simp only [depth, encoder_eq code']; exact Nat.le_refl _)
          | split at run | obtain ⟨_, _, run⟩ := bind_ok run
      by_cases own : (encodeBuiltin f && (lookupBy f C.funs).isNone) = true
      · have code' : encoder f = true := by simp_all [encoder]
        rw [fnPure_encodeBuiltin C Γ f h as code own] at run; obtain ⟨_, _, run⟩ := bind_ok run
        cases run; simp only [depth, encoder_eq code']; exact Nat.le_refl _
      by_cases val : (f == callValueName) = true
      · rw [fnPure_callValue C Γ f h as code own val] at run; dsimp only at run; split at run
        · obtain ⟨x, rfl, less, _, small⟩ := member_le ‹_›; have := le_iff.1 less B
          obtain ⟨c, hc, run⟩ := bind_ok run; have low := Nat.le_trans (ih _ (by omega) c hc) this
          obtain ⟨_, ⟨⟩, run⟩ := bind_ok run; parts run ih many
          cases run; simp only [depth, depths]; refine toll_mono ?_; simp only [enc_sup]
          have := up_mono low; split <;> omega
        · parts run ih many; cases run; simp only [depth, depths]; refine toll_mono ?_; simp only [enc_sup]; omega
      · rw [fnPure_call_cons C Γ f h as code own val] at run; parts run ih many
        cases run; simp only [depth, depths]; refine toll_mono ?_; simp only [enc_sup]; omega
  all_goals
    simp only [num, name, bool, env, fnPure_index, fnPure_binop, fnPure_unop, fnPure_ternary, fnPure_incDec,
      fnPure_newArr, fnPure_modular, fnPure_named, fnPure_tuple, fnPure_assign, fnPure_opAssign] at run
    parts run ih many; cases run; rebuild
termination_by e.nodes
omit [FreshNames] in
/-- The conditional that narrowing writes below a signed quotient is not seen above it. -/
private theorem quotient (a b : RawExpr) : let m := RawExpr.binop .eqB b (.unop .neg (.num 1))
    enc B (depth (.call "int" [.binop .mulW (.call "uint" [.binop .div a (.ternary m (.unop .neg b) b)])
      (.ternary m (.num (2 ^ 256 - 1)) (.num 1))])) ≤ enc B (depth (.binop .div a b)) := by
  simp only [fixed_eq, depths, depth, step_eq, id, sup_zero, enc_sup]
  refine Nat.max_le.2 ⟨?_, ?_⟩ <;> rw [enc_le] <;> dsimp only [up, raise] <;> simp only [sup_fst] <;> omega
/-- Narrowing at a node. -/
private theorem node_keep (unc : Bool) (e : RawExpr) :
    ElabNarrowBounds.Obs (narrowWrapNode C unc Γ e) (fun x => enc B (depth x) ≤ enc B (depth e)) := by
  unfold narrowWrapNode; dsimp only
  repeat' first
    | cases ‹RawExpr.binop _ _ _ = .binop .shl _ _› | with_reducible exact obs_pure (Nat.le_refl _)
    | (with_reducible refine obs_pure ?_; (repeat' split) <;> (try simp only [depth, writes]) <;>
        first | sound | (with_reducible refine le_step ?_; sound)
       done)
    | with_reducible exact obs_pure (quotient _ _)
    | (intro _ run; cases run; done)
    | rw [pure_bind] | with_reducible refine iteInduction (motive := (ElabNarrowBounds.Obs · _)) (fun _ => ?_) fun _ => ?_
    | with_reducible refine obs_any fun _ => ?_ | split
/-- **The narrowing pass.** -/
theorem narrow_keep (unc : Bool) (e out : RawExpr) (run : narrowPure C unc Γ e = .ok out) :
    enc B (depth out) ≤ enc B (depth e) := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) (b : RawExpr) (hb : narrowPure C unc Γ a = .ok b) :=
    narrow_keep unc a b hb
  have many {as bs} (small : RawExpr.nodesList as < e.nodes) (hs : as.mapM (narrowPure C unc Γ) = .ok bs) :=
    maps hs fun a ha b hb => ih a (by have := RawExpr.nodes_lt_of_mem ha; omega) b hb
  obtain ⟨num, name, bool, env, tuple, assign, opAssign⟩ := narrowPure_other C unc Γ
  cases e <;> simp only [RawExpr.nodes] at ih many
  all_goals simp only [num, name, bool, env, tuple, assign, opAssign, narrowPure_binop, narrowPure_unop,
    narrowPure_field, narrowPure_index, narrowPure_ternary, narrowPure_incDec, narrowPure_newArr, narrowPure_call,
    narrowPure_modular, narrowPure_named] at run
  case' index a k =>
    replace run : (do pure (RawExpr.index (← narrowPure C unc Γ a) (← narrowPure C unc Γ k))) = Except.ok out := by
      repeat' split at run
      · exact (bind_ok run).choose_spec.2
      all_goals simpa only [pure_bind] using run
  all_goals parts run ih many; first | refine Nat.le_trans (node_keep unc _ _ run) ?_ | cases run
  all_goals rebuild
termination_by e.nodes
/-- **An expression that preparation leaves is no deeper than the statement.** -/
theorem prepared_depth (prep : Prepared C sc Γ s t) (he : e ∈ t.exprs) : Le (depth e) (deep s) := by
  obtain ⟨_, _, _, h₁, h₂, h₃, h₄⟩ := prep
  have bytes {s t : RawStmt} (run : bytesStmt C Γ s = .ok t) (B : Nat) : Kept (fun e => enc B (depth e)) s t := by
    refine ⟨RawStmt.bytesStmt_blocks C Γ s t run, ?_⟩
    unfold bytesStmt at run; obtain ⟨mid, h, run⟩ := bind_ok run
    refine Nat.le_trans ?_ (mapExprsM_kept (bytesPure_keep constructors casts byte_terms) h).2
    split at run
    case h_5 => cases run; exact Nat.le_refl _
    all_goals
      obtain ⟨c, conv, ⟨⟩⟩ := bind_ok run; have := toBytesAt_keep (casts (B := B)) _ _ _ _ conv
      simp only [RawStmt.exprs, Option.toList_some, most]; omega
  refine le_iff.2 fun B => Nat.le_trans (Nat.le_trans (le_most (g := fun e => enc B (depth e)) he)
    (((mapExprsM_kept (orderNamed_keep constructors order_terms _) h₁).trans (mapExprsM_kept fn_keep h₂)).trans
      ((bytes h₃ B).trans (mapExprsM_kept (narrow_keep _) h₄))).2)
    (most_le.2 fun a ha => Nat.le_trans ?_ (depths_le.2 fun x hx => depth_mem (as := s.flatMapDeep asks) (by
      rw [RawStmt.flatMapDeep_eq]; exact List.mem_append_left _ hx)))
  cases s <;> first | exact depth_mem ha | skip
  rw [asks, depths, depths, sup_zero, depth, fixed_eq.2.2.2.2.2.2.2.2.2.2.2.1]; exact enc_up (depth_mem ha)
/-- Preparation keeps the number of invariants. -/
theorem prepared_invariants {a a' : RawLoopSpec} {c c' : RawExpr} {b : List RawStmt}
    (prep : Prepared C sc Γ (.loop a c b) (.loop a' c' b)) : a'.inv.length = a.inv.length := by
  have same {G : RawExpr → Except String RawExpr} : ∀ (as : List RawExpr) bs, as.mapM G = .ok bs →
      bs.length = as.length := fun as => by
    induction as with
    | nil => intro _ h; cases h; rfl
    | cons a as ih =>
      intro _ h; rw [List.mapM_cons] at h
      obtain ⟨_, _, h⟩ := bind_ok h; obtain ⟨_, hs, h⟩ := bind_ok h; cases h; exact congrArg (· + 1) (ih _ hs)
  have mapped {G : RawExpr → Except String RawExpr} {a c t} (run : (RawStmt.loop a c b).mapExprsM G = .ok t) :
      ∃ a' c', t = .loop a' c' b ∧ a'.inv.length = a.inv.length := by
    simp only [RawStmt.mapExprsM] at run
    obtain ⟨a', ha, run⟩ := bind_ok run; obtain ⟨c', _, run⟩ := bind_ok run; cases run
    unfold RawLoopSpec.mapM at ha
    obtain ⟨inv, hi, ha⟩ := bind_ok ha; obtain ⟨_, _, ha⟩ := bind_ok ha; cases ha
    exact ⟨_, c', rfl, same _ _ hi⟩
  obtain ⟨_, _, _, h₁, h₂, h₃, h₄⟩ := prep
  obtain ⟨_, _, rfl, k₁⟩ := mapped h₁; obtain ⟨_, _, rfl, k₂⟩ := mapped h₂
  obtain ⟨_, h, h₃⟩ := bind_ok h₃; obtain ⟨_, _, rfl, k₃⟩ := mapped h; cases h₃
  obtain ⟨_, _, eq, k₄⟩ := mapped h₄; cases eq; omega
end Passes

/-! ## Requests -/
theorem Le.fst (h : Le p q) : p.1 ≤ q.1 := by unfold Le at h; omega
theorem toll_up (f : String) (h : Le p q) : Le (toll f p) (up q) := by
  unfold toll Le up at *; repeat' split
  all_goals (try dsimp only); omega
private theorem level_top (s : RawStmt) :
    Le (level (.stmt s)) (if quiet s = true then deep s else raise (joined s + 1) (deep s)) := by
  unfold level Le; dsimp only; repeat' split
  all_goals (try dsimp only); omega
/-- Decide a goal at a statement that is written out, from the inequality `h` at every base. -/
local macro "written " h:term : tactic => `(tactic| (
  refine (level_top _).trans (le_iff.2 fun B => ?_); have low := $h B
  simp only [quiet, deep, joined, RawStmt.flatMapDeep_eq, RawStmt.blocks, asks, RawStmt.exprs, RawLoopSpec.exprs, ↓literal_eq, writes,
    fixed_eq, depth, depths, step_eq, id, sup_zero, zero_sup, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append, Option.toList, List.map_nil, List.length_nil, most, Nat.max_self, enc_sup, enc_zero,
    beq_self_eq_true, if_true, show (BinOp.or == BinOp.and) = false from rfl, Bool.false_eq_true, if_false,
    String.reduceEq, or_self] at low ⊢
  first
    | (with_reducible refine raise_mono ?_; (try simp only [enc_sup, enc_zero]) <;> omega)
    | (with_reducible refine enc_raise ?_; simp only [enc_sup]; omega) | omega
    | (rw [enc_le] at *; simp only [up, raise, sup_fst] at *; omega)))
/-- An operand is no deeper than its node, but for the arguments of an encoder. -/
theorem part_level (ha : a ∈ HoistBuiltinDecreases.operands e) (n : ∀ f as, e = .call f as → encoder f = false) :
    Le (depth a) (depth e) := le_iff.2 fun B => by
  cases e with
  | call f as =>
    rw [depth, toll, n f as rfl]; have := depth_mem (B := B) ha; split <;> first | exact enc_up this | exact this
  | _ =>
    simp only [HoistBuiltinDecreases.operands, List.mem_cons, List.not_mem_nil, or_false, depth] at ha ⊢
    try with_reducible first | refine le_step ?_ | refine enc_raise ?_
    all_goals (try simp only [enc_sup]); (try rcases ha with rfl | rfl | rfl) <;> (try split) <;>
      first | omega | exact enc_up (by omega)
/-- **What hoisting `e` requests is no deeper**, if no output is. -/
theorem requests_level (out : ∀ a b, R a b → Le (depth b) (depth a)) (h : Requests C R e i) : Le (level i) (depth e) := by
  have output {a b} (o : Output R a b) : Le (depth b) (depth a) :=
    o.elim (fun ⟨_, h⟩ => by subst h; simp only [depth, Le]; omega) (out _ _)
  induction h with
  | call => exact .refl _
  | named f ns args => exact le_iff.2 fun _ => order_terms.select ..
  | @operand e _ _ ha _ ih =>
    exact ih.trans (part_level (by revert ha; cases e <;> first | exact id | exact nofun) (by rintro _ _ rfl; cases ha))
  | generated g =>
    cases g <;> try simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at *
    case power ha hb hs =>
      have := (output ha).fst; have := (output hb).fst; rcases hs with rfl | rfl <;> written fun _ => Nat.le_refl 0
    case shortCircuit op _ _ _ _ short ha hs =>
      cases op <;> cases short <;> rcases hs with rfl | rfl <;> written le_iff.1 (out _ _ ha)
    case ternary hc hs => rcases hs with rfl | rfl | rfl <;> written le_iff.1 (out _ _ hc)
    case assign o => written le_iff.1 (output o)
    case opAssign => written fun _ => Nat.le_refl 0
/-- **From a statement to one nested in it.** -/
theorem nested_level {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b) : Le (level (.stmt t)) (level (.stmt s)) := by
  have dark : word s = false ∧ quiet s = false := by cases s <;> first | exact ⟨rfl, rfl⟩ | cases hb
  have inner (g : RawStmt → List RawExpr) : ∀ x ∈ t.flatMapDeep g, x ∈ s.flatMapDeep g := fun x hx => by
    rw [RawStmt.flatMapDeep_eq (s := s)]
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨b, hb, List.mem_flatMap.2 ⟨t, ht, hx⟩⟩)
  have low : Le (deep t) (deep s) := le_iff.2 fun _ => depths_le.2 fun x hx => depth_mem (inner _ x hx)
  have more : joined t ≤ joined s :=
    most_le.2 fun x hx => most_le.1 (show joined s ≤ joined s from Nat.le_refl _) x (inner _ x hx)
  refine (level_top t).trans ?_; rw [level, dark.1, dark.2]; simp only [Bool.false_eq_true, if_false]
  unfold Le raise at *; dsimp only; split <;> (try dsimp only) <;> omega
theorem deep_le (h : word s = false) : Le (deep s) (level (.stmt s)) := by
  rw [level, h]; simp only [Bool.false_eq_true, if_false]; split <;> first | exact .refl _ | exact le_raise _ _
/-- **Below a statement that is not `quiet`** is all that is no deeper than its expressions. -/
theorem below (dark : word s = false ∧ quiet s = false) (h : Le p (raise (joined s) (deep s))) :
    WellFoundedRelation.rel p (level (.stmt s)) := by
  refine Prod.lex_def.2 (show p.1 < (level (.stmt s)).1 ∨ p.1 = (level (.stmt s)).1 ∧
    p.2 < (level (.stmt s)).2 from ?_)
  rw [level, dark.1, dark.2]; unfold Le raise at h; simp only [Bool.false_eq_true, if_false, raise]; omega

/-! ## The arms of the hoist -/
section Arms
open HoistBuiltinDecreases (MemberRequest Generated EarlyRequest EarlyGenerated)
private theorem holder_level {T y : String} : Le (level (.stmt (holder T y e))) (depth e) := by
  rw [level]; simp only [holder, word, quiet, deep, RawStmt.flatMapDeep_eq, RawStmt.blocks, asks, RawStmt.exprs, Option.toList,
    List.flatMap_nil, List.append_nil, depths, sup_zero, if_true, Bool.false_eq_true, if_false]; exact .refl _
/-- **The members that a hoist asks for again** are no deeper, but for the arguments of an encoder. -/
theorem member_level (q : MemberRequest C e a ∨ EarlyRequest e a) (n : ∀ f as, e = .call f as → encoder f = false) :
    Le (depth a) (depth e) := by
  rcases q with (h | _ | _) | ⟨a⟩ | ⟨a, w, hf, _⟩
  · exact part_level h n
  · exact le_iff.2 fun _ => order_terms.select ..
  · simp only [depth, fixed_eq, Le]; omega
  · simp only [erc7201Synth, depth, depths, fixed_eq, step_eq, id, sup_zero, Le]; omega
  · simp only [depth, depths, writes, sup_zero, Le]; omega
/-- **The statements of `Generated` and `EarlyGenerated`** are not above the hoist, if no output is deeper. -/
theorem generated_level (out : ∀ a b, R a b → Le (depth b) (depth a)) (g : Generated R e s ∨ EarlyGenerated R e s) :
    Le (level (.stmt s)) (depth e) := by
  have atom {e} (h : ElabCaptureProof.CaptureAtom e) : Le (depth e) (0, 0) := by
    rcases ElabCaptureProof.captureAtom_cases e h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp only [depth, literal_eq] <;> exact .refl _
  rcases g with g | g <;> cases g
  case inl.power hx hy body hs =>
    have : (depth _).1 ≤ 0 := (atom hx).fst; have : (depth _).1 ≤ 0 := (atom hy).fst
    cases body; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> written fun _ => Nat.le_refl 0
  case inl.shortLeft short h => cases ‹BinOp› <;> cases short <;> written le_iff.1 (out _ _ h)
  case inl.shortRight short => cases ‹BinOp› <;> cases short <;> written fun _ => Nat.le_refl 0
  case inl.conditional h body hs =>
    cases body <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs <;>
      (first | rcases hs with rfl | rfl | skip) <;> (try subst hs) <;> written le_iff.1 (out _ _ h)
  case inl.assign h held =>
    rcases held with rfl | held
    · written le_iff.1 (out _ _ h)
    · written le_iff.1 (atom held)
  case inl.opAssign => written fun _ => Nat.le_refl 0
  case inl.array hs =>
    simp only [inlineArrayBody, List.mem_cons, List.mem_map] at hs; rcases hs with rfl | ⟨⟨a, i⟩, mem, rfl⟩
    · written fun _ => Nat.le_refl 0
    · written fun B => depth_mem (B := B) (List.fst_mem_of_mem_zipIdx mem)
  case inl.bytes lit hs =>
    simp only [bytesLiteralBody, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨_, _, rfl⟩ <;> written fun _ => Nat.le_refl 0
  case inl.hashBytes kind _ _ _ h =>
    exact (holder_level).trans ((out _ _ h).trans (part_level (.head _) (by rintro _ _ ⟨⟩; cases kind <;> decide)))
  case inl.recoverBytes h =>
    have := out _ _ h; simp only [depth, fixed_eq] at this; exact holder_level.trans (this.trans (by unfold Le; omega))
  case inl.hashWord => rw [level, word]; simp only [if_true]; unfold Le; omega
  case inr.prefixBytes f a a' x pre h =>
    have hf : counted f = true := by simp [counted, pre]
    refine holder_level.trans ((out _ _ h).trans (.trans ?_ (.trans (le_up _) (by
      rw [depth, counted_eq hf]; exact .refl _))))
    simp only [depths, sup_zero]; unfold HoistBytesPrefix.operand; split
    · simp only [depth, depths, fixed_eq, sup_zero]; exact .refl _
    · exact .refl _
  case inr.prefixStep pre _ hs =>
    rw [depth, counted_eq (by simp [counted, pre])]
    simp only [HoistBytesPrefix.stmts, HoistBytesPrefix.step, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨_, _, rfl⟩ <;> written fun _ => Nat.le_refl 0
end Arms
/-! ## The rank -/
section Rank
open HoistBuiltinDecreases (MemberRequest Generated EarlyRequest EarlyGenerated BuiltinBoundsV2)
open AnyHoistV2 (HoistBoundsV2 BranchBoundsV2)
variable {α : Type} [WellFoundedRelation α] {d : Call → ElabScope → α} {q : Call → ElabScope → Nat}
/-- **The rank**: `d`, for the leading and the payment component, then `level`, then `q`. -/
noncomputable abbrev closing (d : Call → ElabScope → α) (q : Call → ElabScope → Nat) :=
  pair (fun i sc => (d i sc, level i)) q
/-- **Where `level` drops** `d` only has to stay, whatever `q` does. -/
theorem falls (stay : Stays d i sc' (d j sc)) (low : WellFoundedRelation.rel (level i) (level j)) :
    WellFoundedRelation.rel (closing d q i sc') (closing d q j sc) :=
  rel_iff.2 (.inl (Prod.lex_def.2 (stay.imp_right (⟨·, low⟩))))
/-- **Where `level` does not rise** a drop of `q` is kept. -/
theorem keeps (stay : Stays d i sc' (d j sc)) (le : Le (level i) (level j)) (low : q i sc' < q j sc) :
    WellFoundedRelation.rel (closing d q i sc') (closing d q j sc) := by
  rcases le with h | ⟨h, k⟩
  · exact falls stay (Prod.lex_def.2 (.inl h))
  · rcases Nat.lt_or_eq_of_le k with k | k
    · exact falls stay (Prod.lex_def.2 (.inr ⟨h, k⟩))
    · exact rel_iff.2 (stay.elim (fun s => .inl (Prod.lex_def.2 (.inl s)))
        fun s => .inr ⟨Prod.ext s (Prod.ext h k), low⟩)
/-- **And only there**, at a tie of `d`: the exact condition at every site where `q` drops. -/
theorem keeps_iff (tie : d i sc' = d j sc) (low : q i sc' < q j sc) :
    WellFoundedRelation.rel (closing d q i sc') (closing d q j sc) ↔ Le (level i) (level j) := by
  refine ⟨fun h => ?_, fun le => keeps (.inr tie) le low⟩
  rcases rel_iff.1 h with h | ⟨h, _⟩
  · rcases Prod.lex_def.1 h with h | ⟨_, h⟩
    · have h : WellFoundedRelation.rel (d i sc') (d j sc) := h; rw [tie] at h; exact absurd h (Stratified.irrefl _)
    · exact (Prod.lex_def.1 h).imp_right fun h => ⟨h.1, Nat.le_of_lt h.2⟩
  · exact .inr ⟨congrArg (·.2.1) h, Nat.le_of_eq (congrArg (·.2.2) h)⟩
/-- What is asked of the output relation: an output is no deeper than its input. -/
def Shallow (R : RawExpr → RawExpr → Prop) : Prop := ∀ a b, R a b → Le (depth b) (depth a)

variable {Γ : ECtx} {S : RawStmt → Prop}
/-- What `require` with a reason or a message writes is no higher. -/
private theorem revert_level (dark : word s = false ∧ quiet s = false) (h : Le (depth e) (deep s))
    (ht : t = .revertReason e ∨ ∃ m, t = .revertMsg m) : Le (level (.stmt t)) (level (.stmt s)) := by
  rw [level.eq_3 s, dark.1, dark.2]; unfold Le raise at *; rcases ht with rfl | ⟨m, rfl⟩ <;>
    simp only [level, word, quiet, joined, deep, RawStmt.flatMapDeep_eq, RawStmt.blocks, asks, RawStmt.exprs,
      List.flatMap_nil, List.append_nil, depths, sup_zero, most, raise, Bool.false_eq_true, if_false] at * <;> omega
private theorem asked_falls [FreshNames] (out : Shallow R) (prep : Prepared C sc Γ s t) (he : e ∈ t.exprs)
    (hi : Requests C R e i) (dark : word s = false ∧ quiet s = false) :
    WellFoundedRelation.rel (level i) (level (.stmt s)) :=
  below dark ((requests_level out hi).trans ((prepared_depth prep he).trans (le_raise _ _)))
/-- **The hoists of a prepared statement**, at any statements `S`: `HoistBoundsV2` holds with any `q` that
drops from `requireReason` to the revert that reads the holder. -/
theorem hoist_bounds [FreshNames] (out : Shallow R)
    (stay : StatementOwnNested.Sites C R S fun i sc s sc' => Stays d i sc (d (.stmt s) sc'))
    (read : ∀ c m x sc, q (.stmt (.revertReason (.name x))) {sc with top := false} < q (.stmt (.requireReason c m)) sc) :
    HoistBoundsV2 C R (closing d q) S where
  own s s' Γ sc hs one prep e he i hi := falls (stay.hoistOwn _ _ _ _ hs one prep e he i hi)
    (asked_falls out prep he hi (by cases s <;> first | exact ⟨rfl, rfl⟩ | cases one))
  data w form m m' v x Γ sc hs prep hv := falls (stay.data w form m m' v x Γ sc hs prep hv) (by
    rcases form with rfl | rfl <;> exact below ⟨rfl, rfl⟩ (holder_level.trans ((out _ _ hv).trans
      ((prepared_depth prep (.head _)).trans (le_raise _ _)))))
  held c c' m m' v x Γ sc hs prep hv := falls (stay.held c c' m m' v x Γ sc hs prep hv)
    (below ⟨rfl, rfl⟩ (holder_level.trans ((out _ _ hv).trans
      ((prepared_depth prep (.tail _ (.head _))).trans (le_raise _ _)))))
  read c m x sc hs := keeps (stay.read c m x sc hs)
    (revert_level ⟨rfl, rfl⟩ (by simp only [depth, Le]; omega) (.inl rfl)) (read c m x sc)
/-- **To a statement of a block** every drop of `q` is kept, at any scopes. -/
theorem nested {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b)
    (stay : Stays d (.stmt t) sc' (d (.stmt s) sc)) (low : q (.stmt t) sc' < q (.stmt s) sc) :
    WellFoundedRelation.rel (closing d q (.stmt t) sc') (closing d q (.stmt s) sc) :=
  keeps stay (nested_level hb ht) low
/-- **`BranchBoundsV2`** carries over from `q`, the revert of `requireReason` included. -/
theorem branch_bounds [FreshNames] (stay : StatementOwnNested.Sites C R S fun i sc s sc' => Stays d i sc (d (.stmt s) sc'))
    (inner : ∀ s sc, ∀ b ∈ s.blocks, ∀ t ∈ b, Stays d (.stmt t) {sc with top := false} (d (.stmt s) sc))
    (low : BranchBoundsV2 C q) : BranchBoundsV2 C (closing d q) where
  branch c t e sc s hs := hs.elim
    (fun h => nested (.head _) h (inner (.ite c t e) sc _ (.head _) s h) (low.branch c t e sc s hs))
    fun h => nested (.tail _ (.head _)) h (inner (.ite c t e) sc _ (.tail _ (.head _)) s h) (low.branch c t e sc s hs)
  body a c ss sc t ht := nested (.head _) ht (inner (.loop a c ss) sc _ (.head _) t ht) (low.body a c ss sc t ht)
  message c m sc := keeps (stay.message c m sc)
    (revert_level (e := .num 0) ⟨rfl, rfl⟩ (by simp only [depth, Le]; omega) (.inr ⟨_, rfl⟩))
    (low.message c m sc)
  reason c c' m m' Γ sc prep lit := keeps (stay.reason c c' m m' Γ sc prep lit)
    (revert_level ⟨rfl, rfl⟩ (prepared_depth prep (.tail _ (.head _))) (.inl rfl)) (low.reason c c' m m' Γ sc prep lit)
/-- **The low input of `transfer`**, under its original guard: whatever `q` does. -/
theorem transfer [FreshNames] (out : Shallow R) {b b' : RawExpr} {as as' : List RawExpr}
    (prep : Prepared C sc Γ (.call (.field b "transfer") as) (.call (.field b' "transfer") as'))
    (hi : Requests C R b' i ∨ ∃ a ∈ as', Requests C R a i)
    (stay : Stays d i sc (d (.stmt (.call (.field b "transfer") as)) sc)) :
    WellFoundedRelation.rel (closing d q i sc) (closing d q (.stmt (.call (.field b "transfer") as)) sc) := by
  refine falls stay ?_
  rcases hi with hi | ⟨a, ha, hi⟩
  · refine below ⟨rfl, rfl⟩ ((requests_level out hi).trans (.trans ?_
      ((prepared_depth prep (.head _)).trans (le_raise _ _))))
    exact part_level (e := .field b' "transfer") (.head _) nofun
  · exact asked_falls out prep (.tail _ ha) hi ⟨rfl, rfl⟩
/-- Joining `n` conditions counts `n` conditionals. -/
private theorem and_level (x : RawExpr) : ∀ xs : List RawExpr, (∀ y ∈ x :: xs, Le (depth y) p) →
    Le (depth (.andAll xs x)) (raise xs.length p)
  | [], h => h x (.head _)
  | y :: ys, h => by
    have one := h y (.tail _ (.head _))
    have rest := and_level x ys fun z hz => h z ((List.mem_cons.1 hz).elim (· ▸ .head _) fun hz => .tail _ (.tail _ hz))
    refine le_iff.2 fun B => ?_
    rw [show RawExpr.andAll (y :: ys) x = .binop .and y (.andAll ys x) from rfl, depth, step_eq.2.2.1]
    show _ ≤ enc B (raise 1 (raise ys.length p))
    exact raise_mono (by rw [enc_sup]; exact Nat.max_le.2 ⟨enc_raise (le_iff.1 one B), le_iff.1 rest B⟩)
/-- **The low input of `loweredLoop`**, under its original guard: the invariants that are joined are counted. -/
theorem loweredLoop [FreshNames] (out : Shallow R) {a a' : RawLoopSpec} {c c' : RawExpr} {ss : List RawStmt}
    (prep : Prepared C sc Γ (.loop a c ss) (.loop a' c' ss)) (he : e ∈ loopHoists a' c') (hi : Requests C R e i)
    (stay : Stays d i sc (d (.stmt (.loop a c ss)) sc)) :
    WellFoundedRelation.rel (closing d q i sc) (closing d q (.stmt (.loop a c ss)) sc) := by
  refine falls stay (below ⟨rfl, rfl⟩ ((requests_level out hi).trans ?_))
  have own {x} (hx : x ∈ a'.exprs ++ [c']) (k) : Le (depth x) (raise k (deep (.loop a c ss))) :=
    (prepared_depth prep hx).trans (le_raise _ _)
  have more : a.inv.length ≤ joined (.loop a c ss) := by
    unfold joined; rw [RawStmt.flatMapDeep_eq]; exact Nat.le_max_left _ _
  have dec : (loopNormal a').dec = a'.dec := by unfold loopNormal; split <;> rfl
  have qinv : (loopNormal a').qinv = a'.qinv := by unfold loopNormal; split <;> rfl
  rcases List.mem_cons.mp he with rfl | he
  · exact own (by simp) _
  simp only [clauseHoists, dec, qinv, List.mem_append] at he
  rcases he with he | he | he
  · have inv : (loopNormal a').inv = a'.inv ∨ (loopNormal a').inv = [.bool true] := by
      unfold loopNormal; split <;> simp
    rcases inv with inv | inv <;> rw [inv] at he
    · cases h : a'.inv with
      | nil => rw [h] at he; cases he
      | cons i is =>
        rw [h] at he; cases List.mem_singleton.1 he
        have last : (i :: is).getLast?.getD i = (i :: is).getLast (by simp) := by
          rw [List.getLast?_eq_getLast (by simp)]; rfl
        refine .trans (and_level _ _ fun y hy => prepared_depth prep ?_) ?_
        · have : y ∈ i :: is := (List.mem_cons.1 hy).elim (fun h => h ▸ last ▸ List.getLast_mem _) (List.dropLast_subset _ ·)
          simp only [RawStmt.exprs, RawLoopSpec.exprs, h, List.mem_append]; exact .inl (.inl (.inl this))
        · have := prepared_invariants prep; rw [h] at this; unfold Le raise; rw [List.length_dropLast]; dsimp only; omega
    · cases List.mem_singleton.1 he; show Le (depth (.bool true)) _; rw [depth]; unfold Le; omega
  · cases h : a'.dec with
    | none => rw [h] at he; cases he
    | some d =>
      have low := own (x := d) (by simp [RawLoopSpec.exprs, h]) (joined (.loop a c ss))
      rw [h] at he; split at he
      · rename_i eq; cases eq; rw [depth] at low; exact (le_iff.2 fun B => depth_mem he).trans low
      · cases List.mem_singleton.1 he; exact low
  · exact own (by simp only [RawLoopSpec.exprs, List.mem_append]; exact .inl (.inl (.inr he))) _
/-- **From a hoist to a member that it asks for again** a drop of `q` is kept, but at an encoder. -/
theorem member_keeps (h : MemberRequest C e a ∨ EarlyRequest e a) (n : ∀ f as, e = .call f as → encoder f = false)
    (stay : Stays d (.hoist a) sc (d (.hoist e) sc)) (low : q (.hoist a) sc < q (.hoist e) sc) :
    WellFoundedRelation.rel (closing d q (.hoist a) sc) (closing d q (.hoist e) sc) := keeps stay (member_level h n) low
/-- **From a hoist to a statement that it writes** at a structural node or a built-in of `Generated` or
`EarlyGenerated`, the first conditional of `#bytesPrefix` among them, a drop of `q` is kept. -/
theorem generated_keeps (out : Shallow R) (g : Generated R e s ∨ EarlyGenerated R e s)
    (stay : Stays d (.stmt s) sc (d (.hoist e) sc)) (low : q (.stmt s) sc < q (.hoist e) sc) :
    WellFoundedRelation.rel (closing d q (.stmt s) sc) (closing d q (.hoist e) sc) := keeps stay (generated_level out g) low
/-- **Two of the three sites of `PassCostTrailing.refined_rises`**: `if (x[y] == b) {}`, and a computed reason of
`require` that a pass wraps. The rank drops there, whatever `q` does. -/
theorem sites_fall (x : String)
    (one : Stays d (.hoist (RankPotential.byteAt (.name "y"))) sc (d (.stmt PassCostTrailing.test) sc))
    (two : Stays d (.stmt (holder "string" x PassCostTrailing.wrapped)) sc
      (d (.stmt (.requireReason PassCostTrailing.zero PassCostTrailing.element)) sc)) :
    WellFoundedRelation.rel (closing d q (.hoist (RankPotential.byteAt (.name "y"))) sc)
      (closing d q (.stmt PassCostTrailing.test) sc) ∧
    WellFoundedRelation.rel (closing d q (.stmt (holder "string" x PassCostTrailing.wrapped)) sc)
      (closing d q (.stmt (.requireReason PassCostTrailing.zero PassCostTrailing.element)) sc) := by
  refine ⟨falls one (below ⟨rfl, rfl⟩ ?_), falls two (below ⟨rfl, rfl⟩ (holder_level.trans ?_))⟩ <;>
    simp [PassCostTrailing.wrapped, RankPotential.byteAt, level, depth, depths, step_eq, fixed_eq, sup, Le] <;>
    exact (Nat.eq_zero_or_pos _).symm.imp_right Eq.symm
/-- **From the hoist of `#bytesPrefix4(bytes(d))` to its first conditional**, where `pending C` rises, the drop of
`refined C` is kept. -/
theorem prefix_keeps (b w : String)
    (stay : Stays d (.stmt (PassCostTrailing.prefixStep b w)) sc (d (.hoist PassCostTrailing.prefixed) sc)) :
    WellFoundedRelation.rel (closing d (FreshCallValue.refined C) (.stmt (PassCostTrailing.prefixStep b w)) sc)
      (closing d (FreshCallValue.refined C) (.hoist PassCostTrailing.prefixed) sc) :=
  keeps stay (.inl (by
    simp [level, word, quiet, joined, deep, RawStmt.flatMapDeep_eq, RawStmt.blocks, asks, RawStmt.exprs, most, raise,
      PassCostTrailing.prefixStep, PassCostTrailing.prefixed, depth, depths, step_eq, fixed_eq, sup_zero,
      show ∀ p, toll "#bytesPrefix4" p = up p from writes.2.2 4, up])) (PassCostTrailing.prefix_rises b w).1
/-- **No base of `CallTrailing`** drops from `if (x[y] == b) {}` to its hoist. -/
theorem no_base {t : Call → ElabScope → Nat}
    (follows : CallTrailing.Follows C t) :
    ¬ t (.hoist (RankPotential.byteAt (.name "y"))) sc < t (.stmt PassCostTrailing.test) sc :=
  Nat.lt_asymm (follows _ _ _ _ (PassCostTrailing.refined_rises "x").1)
end Rank
/-! ## The call tail and call statements -/
section Tail
open TailLexLift (TailRequest)
variable {α : Type} [WellFoundedRelation α] {d : Call → ElabScope → α} {q : Call → ElabScope → Nat} {Γ : ECtx}
/-- **At any statement** but a declaration of the form `T x = y.m` (`word`), every drop of `q` to what
its own expressions request is kept. -/
theorem asked_keeps [FreshNames] (out : Shallow R) (prep : Prepared C sc Γ s t) (he : e ∈ t.exprs) (hi : Requests C R e i)
    (dark : word s = false) (stay : Stays d i sc' (d (.stmt s) sc)) (low : q i sc' < q (.stmt s) sc) :
    WellFoundedRelation.rel (closing d q i sc') (closing d q (.stmt s) sc) :=
  keeps stay ((requests_level out hi).trans ((prepared_depth prep he).trans (deep_le dark))) low
/-- **Below a call statement** `e(as);` is every call whose arguments are no deeper than `e` and `as`, that of
the function value included. -/
theorem called_falls {bs : List RawExpr} (h : Le (depths bs) (depths (e :: as)))
    (stay : Stays d i sc' (d (.stmt (.call e as)) sc))
    (hi : level i = depth (.call f bs)) :
    WellFoundedRelation.rel (closing d q i sc') (closing d q (.stmt (.call e as)) sc) := by
  refine falls stay (below ⟨rfl, rfl⟩ (.trans ?_ (le_raise _ _))); rw [hi, depth]
  refine (toll_up f h).trans (le_iff.2 fun B => ?_)
  rw [show up (depths (e :: as)) = depth (.call callValueName (e :: as)) by simp only [depth, fixed_eq]]
  refine depth_mem ?_; rw [RawStmt.flatMapDeep_eq]; exact List.mem_append_left _ (.head _)
/-- The selector chain of a memory dispatch counts nothing first but the tests of its tag. -/
private theorem chain_level {cands : List (String × Nat)} (names : ∀ c ∈ cands, counted c.1 = false) (tag : RawExpr)
    (dst : String) (ys : List String) {fail : RawStmt} (h : fail = .revert ∨ fail = CallArm.panicRevert) :
    (level (.stmt (CallArm.memoryChain tag dst (ys.map .name) fail cands))).1 ≤ (depth tag).1 := by
  have fst {as n} : (depths as).1 ≤ n ↔ ∀ a ∈ as, (depth a).1 ≤ n := by
    induction as <;> simp_all [depths, sup_fst, Nat.max_le]
  have ys0 : (depths (ys.map .name)).1 = 0 := Nat.le_zero.1 (fst.2 fun a ha => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha; simp only [depth]; exact Nat.le_refl _)
  suffices (deep (CallArm.memoryChain tag dst (ys.map .name) fail cands)).1 ≤ (depth tag).1 by
    have := (level_top (CallArm.memoryChain tag dst (ys.map .name) fail cands)).fst
    split at this <;> exact Nat.le_trans this ‹_›
  refine fst.2 ?_
  induction cands with
  | nil =>
    rcases h with rfl | rfl <;> simp [CallArm.memoryChain, CallArm.panicRevert, RawStmt.flatMapDeep_eq, RawStmt.blocks, asks,
      RawStmt.exprs, literal_eq]
  | cons c cs ih =>
    have ih := ih fun c hc => names c (.tail _ hc)
    have call : (depth (.call c.1 (ys.map .name))).1 = 0 := by
      rw [depth, toll, names c (.head _)]; simp only [Bool.false_eq_true, if_false]; split <;> first | rfl | exact ys0
    rw [CallArm.memoryChain, List.foldr_cons, ← CallArm.memoryChain, RawStmt.flatMapDeep_eq]
    have one : (RawStmt.assign (.name dst) (.call c.1 (ys.map .name))).flatMapDeep asks =
        [.name dst, .call c.1 (ys.map .name)] := by rw [RawStmt.flatMapDeep_eq]; rfl
    simp only [one, RawStmt.blocks, asks, RawStmt.exprs, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.forall_mem_append,
      List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ⟨?_, by rw [call]; exact Nat.zero_le _⟩, ih⟩ <;> simp only [depth, step_eq, id, sup_zero] <;> omega
/-- **The call tail**: no request is above the call, but for an encoder, and for the selector chain of a
function value that is called by its name; if no declared function has a counted name and no member of a struct
literal is `selector` or `address`. -/
theorem tail_level (out : Shallow R) (r : TailRequest C R sc f as i) (code : encoder f = false)
    (names : ∀ g, sc.funs.any (·.1 == g) = true → counted g = false)
    (members : ∀ m ∈ C.structFields f, m.1 ≠ "selector" ∧ m.1 ≠ "address")
    (chain : ∀ tag dst ys fail cands, i = .stmt (CallArm.memoryChain tag dst ys fail cands) → f = callValueName) :
    Le (level i) (depth (.call f as)) := by
  have mem {a} (h : a ∈ as) : Le (depth a) (depth (.call f as)) := part_level h (by rintro _ _ ⟨⟩; exact code)
  cases r
  case conversion h => exact (requests_level out h).trans (mem (.head _))
  case argument => exact (requests_level out ‹_›).trans (mem ‹_›)
  case lateCopy => written fun _ => Nat.le_refl 0
  case declaredResult prep _ _ =>
    simp only [level, depth]; refine le_iff.2 fun B => toll_mono (depths_le.2 fun b hb => ?_)
    rcases prep b hb with h | ⟨a, ha, ⟨x, rfl⟩ | h⟩
    · exact depth_mem h
    · simp only [depth, enc_zero, Nat.zero_le]
    · exact Nat.le_trans (le_iff.1 (out _ _ h) B) (depth_mem ha)
  case valueResult => exact .refl _
  case structCapture =>
    have := le_iff.1 (mem (List.of_mem_zip ‹_ ∈ List.zip _ _›).2)
    unfold ElabV3.StructLiterals.capture; split <;> written this
  case structWrite values _ _ _ _ _ =>
    have hv := ‹_ ∨ _›; have hs := ‹_ ∈ ElabV3.StructLiterals.writes _ _ _ _›
    have low : ∀ v ∈ values, Le (depth v) (depth (.call f as)) := fun v h => by
      rcases hv with ⟨_, rfl⟩ | ⟨_, ys, rfl⟩
      · exact mem h
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; simp only [depth, Le]; omega
    simp only [ElabV3.StructLiterals.writes, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨m, hm, rfl⟩
    · written fun _ => Nat.le_refl 0
    · obtain ⟨n₁, n₂⟩ := members _ (List.of_mem_zip hm).1
      have low := low _ (List.of_mem_zip hm).2
      refine (level_top _).trans (le_iff.2 fun B => ?_)
      simp only [quiet, if_true, deep, RawStmt.flatMapDeep_eq, RawStmt.blocks, asks, RawStmt.exprs, List.flatMap_nil,
        List.append_nil, depths, sup_zero, enc_sup]
      rw [depth.eq_5, if_neg (by simp [n₁, n₂]), depth, enc_zero, Nat.zero_max]; exact le_iff.1 low B
  case base h => exact (requests_level out h).trans (.trans
    (by simp only [depth, String.reduceEq, or_self, if_false]; exact .refl _) (mem (.head _)))
  case push b b' _ _ _ h => have := (out _ _ h).fst; written fun _ => Nat.le_refl 0
  case redirect g rest _ _ =>
    simp only [level]; rw [depth, depth, fixed_eq.2.2.2.2.2.2.2.2.2.2.2.1, depths, depth, zero_sup]
    exact toll_up g (.refl _)
  case dispatchCapture h rest T y e s _ _ _ =>
    have v := ‹HoistCallTailDecreases.ValueCall _ _ _ _ _ _›; have he := ‹_ ∨ _ ∨ _›; have hs := ‹_ ∈ [_, _, _, _]›
    have low : Le (depth e) (depth (.call f as)) := by
      rcases he with rfl | he | ⟨_, rfl⟩
      · rcases v.callee with ⟨rfl, rfl⟩ | ⟨_, rfl, _⟩
        · exact mem (.head _)
        · simp only [depth, Le]; omega
      · rcases v.callee with ⟨rfl, rfl⟩ | ⟨_, _, rfl⟩
        · exact mem (.tail _ he)
        · exact mem he
      · simp only [depth, Le]; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> written le_iff.1 low
  case dispatchTree h rest tag dst ys cands _ _ _ _ _ =>
    have v := ‹HoistCallTailDecreases.ValueCall _ _ _ _ _ _›; have ht := ‹_ ∨ _ ∨ _›
    obtain rfl := chain _ _ _ _ _ rfl
    have tagged : (depth tag).1 ≤ (depths as).1 := by
      rcases ht with rfl | ht | ⟨_, rfl⟩ <;> rcases v.callee with ⟨_, rfl⟩ | ⟨_, rfl, rfl⟩
      all_goals first
        | (simp only [depth]; exact Nat.zero_le _)
        | exact (le_iff.2 fun B => depth_mem (.head _)).fst
        | exact (le_iff.2 fun B => depth_mem (.tail _ ht)).fst
        | exact (le_iff.2 fun B => depth_mem ht).fst
    have plain : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true := ‹_›
    refine .inl (Nat.lt_of_le_of_lt (chain_level (fun c hc => names c.1 (plain c hc)) _ _ _ (by split <;> simp)) ?_)
    rw [depth, fixed_eq.2.2.2.2.2.2.2.2.2.2.2.1]; exact Nat.lt_succ_of_le tagged
end Tail
/-- **At `ReasonTrailing.trailing C`**: the hoists of a prepared statement, and the branches with the revert of
`requireReason`. What is left is asked of `d` and of `R`. -/
theorem trailing_inputs [FreshNames] {α : Type} [WellFoundedRelation α] {d : Call → ElabScope → α}
    {S : RawStmt → Prop} (out : Shallow R)
    (stay : StatementOwnNested.Sites C R S fun i sc s sc' => Stays d i sc (d (.stmt s) sc'))
    (inner : ∀ s sc, ∀ b ∈ s.blocks, ∀ t ∈ b, Stays d (.stmt t) {sc with top := false} (d (.stmt s) sc)) :
    AnyHoistV2.HoistBoundsV2 C R (closing d (ReasonTrailing.trailing C)) S ∧
      AnyHoistV2.BranchBoundsV2 C (closing d (ReasonTrailing.trailing C)) :=
  have ⟨b, body, message⟩ := ReasonTrailing.trailing_scopeBounds C
  ⟨hoist_bounds out stay ReasonTrailing.read_drops, branch_bounds stay inner
    ⟨b.branch, body, message, fun _ _ _ _ _ _ prep lit => ReasonTrailing.reason_drops prep lit⟩⟩
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastComponent.prepared_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prepared_depth
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastComponent.prepared_invariants' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prepared_invariants
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastComponent.trailing_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms trailing_inputs
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastComponent.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transfer
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastComponent.loweredLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loweredLoop
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastComponent.member_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms member_keeps
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastComponent.generated_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms generated_keeps
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastComponent.tail_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tail_level
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastComponent.called_falls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms called_falls
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastComponent.asked_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms asked_keeps
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastComponent.keeps_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms keeps_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastComponent.sites_fall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sites_fall
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastComponent.prefix_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prefix_keeps
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastComponent.no_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms no_base
end Solidity.ElabKnotLaws.RankClosed.EntryLastComponent
