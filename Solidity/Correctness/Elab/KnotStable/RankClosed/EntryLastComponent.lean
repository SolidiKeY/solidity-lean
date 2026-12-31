import Solidity.Correctness.Elab.KnotStable.RankClosed.ReasonTrailing
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementClosed
import Solidity.Correctness.Elab.KnotStable.RankClosed.PassCodings
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat

/-!
# A last component that drops where hoists are prepared

The common rank of the elaborator compares a leading component, a payment and `FreshCallValue.refined C`.
On a tie of the first two, `refined C` rises where a pass writes conditionals: from `if (x[y] == b) {}` to its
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

It is the first of two parts. No comparison between two calls of the elaborator is proved here but the levels
at the named sites, so nothing is claimed yet of the rank, and `Solidity.Goals.elabKernelTotal` is not proved.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryLastComponent
open Semantics ElabV2 ElabAgree ElabAgree.StmtDecreases LoopPreparationPeak
open HoistCallTailDecreases (Requests Output powerBlock)
open LoopCodings (most most_le)
open PassCodings (Kept mapExprsM_kept)
open TryPushCodings (le_most)
open ElabNarrowBounds (Obs obs_pure obs_any)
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
private def first : RawStmt := .ite (.binop .lt (.num 0) (.field (.name "b") "length"))
  [.assign (.name "w") (.binop .add (.binop .mul (.name "w") (.num 256)) (.call "uint8" [.index (.name "b") (.num 0)]))]
  [.assign (.name "w") (.binop .mul (.name "w") (.num 256))]
#guard level (.stmt (.ite (byteTest (.name "y")) [] [])) == (0, 1)
#guard level (.stmt (.loop {} (byteTest (.name "y")) [])) == (0, 1)
#guard level (.hoist lowered) == (0, 0)
#guard level (sent (.call "f" [])) == (1, 1) && level (.hoist (.call "f" [])) == (0, 0)
#guard level (.stmt first) == (0, 1) && level (.hoist (.call "#bytesPrefix4" [.call "bytes" [.name "d"]])) == (1, 0)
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
  (try simp only [↓literal_eq, writes, fixed_eq, depths, depth, step_eq, id, sup_zero, zero_sup] at *) <;>
    (try with_reducible first
      | refine up_mono ?_ | refine raise_mono ?_ | refine step_mono ?_ | refine enc_up ?_ | refine le_step ?_) <;>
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
  widen m n e _ := by unfold widenBytes; sound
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
    split at run <;> cases run <;> (repeat' split) <;> (try unfold widenBytes) <;> sound
  case byteIndex => intro n b i y run; unfold bytesAt at run; (repeat' split at run) <;> cases run <;> sound
  all_goals intros; sound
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
    Obs (narrowWrapNode C unc Γ e) (fun x => enc B (depth x) ≤ enc B (depth e)) := by
  unfold narrowWrapNode; dsimp only
  repeat' first
    | cases ‹RawExpr.binop _ _ _ = .binop .shl _ _› | with_reducible exact obs_pure (Nat.le_refl _)
    | (with_reducible refine obs_pure ?_; (repeat' split) <;> sound; done)
    | with_reducible exact obs_pure (quotient _ _)
    | (intro _ run; cases run; done)
    | rw [pure_bind] | with_reducible refine iteInduction (motive := (Obs · _)) (fun _ => ?_) fun _ => ?_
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
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastComponent.prepared_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prepared_depth
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastComponent.prepared_invariants' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prepared_invariants
end Solidity.ElabKnotLaws.RankClosed.EntryLastComponent
