import Solidity.Examples.SolkeyOpen.SolcHigherLevel
import Solidity.Examples.SolkeyOpen.SolcArithmetic
import Solidity.Calculus.HashSwap

/-!
# Bitwise or and mixed wrapping addition, at run level

Three obligations `Examples/SolkeyOpen/` leaves open because no closer reads
the word operation: `creationF3_obligation`, `creationF4_obligation`
(`creationData |= 0x300`, `|= 0x4000`) and
`checkedCalledByUncheckedWraps_obligation` (a checked `add16` inside an
`unchecked` sum).  All three are true.

| result | kind |
|---|---|
| `creationF3_run`, `creationF4_run` | run: the call returns, its exact final state |
| `creationF3_valid`, `creationF4_valid` | validity (`⊨ᶠ`), from the runs |
| `creationF3_derives`, `creationF4_derives` | derivability (`⊢`) |
| `wrapSum_returns`, `sumThen_reverts`, `wrapSum_returns_iff` | run: the sum, for all inputs |
| `control_reverts` | run: `add16` reverts inside the unchecked sum |
| `checked_run` | run: the function returns where its `require` holds |
| `checked_derives` | derivability (`⊢`) |
| `checked_valid` | validity (`⊨ᶠ`), from the derivation by soundness |

No completeness result gives `⊢ φ` from `⊨ᶠ φ`, so each derivation is its own:
the strategy's walk (`sol_prove`), then its one leaf closed by the rule
`Proves.closeValid` (`sol_leaf`), whose premise, the leaf's validity, is proved
by hand.  The smallest closer rule each leaf lacks, not added here:

* `creationF3`, `creationF4`: the range of `|`, `0 ≤ x | n < 2^256` for words
  `x` and `n` (`or_inRange`).  `sol_spec_prep` leaves exactly that goal.
* `checkedCalledByUncheckedWraps`: for a premise that captures `x == n` with a
  parameter `x` and a literal `n`, a split on `x = n`, which replaces `x` by
  `n` or refutes the premise.  With the three literals in place the closer
  evaluates `+%` and `%` itself (`sol_close`); no new law for them is needed.
-/

namespace Solidity.Examples.TotalSpecs.OpenWordOperations

/-- A typed `uint` value. -/
abbrev Word := PrimTy.uint.Denote

/-- The range of a word, as inequalities. -/
theorem inRange_iff (n : Int) :
    PrimTy.uint.inRange n = true ↔ 0 ≤ n ∧ n < ((2 ^ 256 : Nat) : Int) := decide_eq_true_iff

/-- An integer in range is its word. -/
theorem ofInt?_eq {n : Int} (h : PrimTy.uint.inRange n = true) :
    PrimTy.uint.ofInt? n = some ⟨n, h⟩ := dif_pos h

namespace SolcHigherLevel

open Solidity.Examples.SolkeyOpen.SolcHigherLevel
local instance : InContract := ⟨SolcHigherLevel⟩
open scoped Scoped

/-! ## `creationData |= n` -/

/-- **`|` stays in range**: what the closer lacks for these leaves. -/
theorem or_inRange (d : Word) {n : Nat} (hn : PrimTy.uint.inRange n = true) :
    PrimTy.uint.inRange ((d.1.toNat ||| n : Nat) : Int) = true := by
  have hd := (inRange_iff _).1 d.2
  exact PrimTy.inRange_uint_of_lt (Nat.or_lt_two_pow ((Int.toNat_lt hd.1).2 hd.2)
    (Int.ofNat_lt.1 ((inRange_iff _).1 hn).2))

/-- The word `d ||| n`, Lean's `Nat` bitwise or. -/
def orWord (d : Word) (n : Nat) (hn : PrimTy.uint.inRange n = true) : Word :=
  ⟨((d.1.toNat ||| n : Nat) : Int), or_inRange d hn⟩

theorem uintBitwise_or (d : Word) (n : Nat) :
    Semantics.uintBitwise (· ||| ·) d.1 n = ((d.1.toNat ||| n : Nat) : Int) := by
  rw [← Semantics.uintBitwise_natCast, Int.toNat_of_nonneg ((inRange_iff _).1 d.2).1]

/-- The model's `|` on words is Lean's, and never reverts. -/
theorem evalT_or (d : Word) (n : Nat) (hn : PrimTy.uint.inRange n = true) :
    BinOp.evalT .bor (p := .uint) rfl d ⟨n, hn⟩ = some (orWord d n hn) := by
  show PrimTy.uint.ofInt? (Semantics.uintBitwise (· ||| ·) d.1 n) = _
  rw [uintBitwise_or, ofInt?_eq (or_inRange d hn)]
  rfl

/-- The contract's storage. -/
def layout (x d : Word) : Storage SolcHigherLevel := .cons (.prim x) (.cons (.prim d) .nil)

/-- The state variable `x`. -/
def xOf : Storage SolcHigherLevel → Word
  | .cons (.prim x) _ => x

/-- The state variable `creationData`. -/
def dataOf : Storage SolcHigherLevel → Word
  | .cons _ (.cons (.prim d) _) => d

theorem layout_eta (s : Storage SolcHigherLevel) : s = layout (xOf s) (dataOf s) := by
  match s with
  | .cons (.prim _) (.cons (.prim _) .nil) => rfl

/-- `dataOf` is what the program reads as `creationData`. -/
theorem read_creationData (σ : State SolcHigherLevel []) :
    (Val.read (.root "creationData" rfl) : Val SolcHigherLevel [] .uint).evalT σ =
      .ok (dataOf σ.storage) := by
  obtain ⟨st, H, hp, env, net, sb, tx⟩ := σ
  match st with
  | .cons (.prim _) (.cons (.prim _) .nil) => rfl

/-- `f();` for `function f() public { creationData |= n; }`. -/
def orCall (f : Name) (n : Nat) (hn : PrimTy.uint.inRange n = true) : Prog SolcHigherLevel [] [] :=
  .cons (.call f .nil .none (.cons (.assign (.root "creationData" rfl) (.val (.binop .bor rfl rfl
    (.read (.root "creationData" rfl)) (.simple (.lit (p := .uint) n hn))))) .nil)) .nil

/-- From every state the call returns, and changes `creationData` alone, to
its bitwise or with `n`. -/
theorem orCall_run (f : Name) (n : Nat) (hn : PrimTy.uint.inRange n = true)
    (σ : State SolcHigherLevel []) : Prog.runSt σ (orCall f n hn) =
      .ok { σ with storage := layout (xOf σ.storage) (orWord (dataOf σ.storage) n hn) } := by
  obtain ⟨st, H, hp, env, net, sb, tx⟩ := σ
  rw [layout_eta st]
  generalize xOf st = x, dataOf st = d
  let src : Val SolcHigherLevel [] .uint := .binop .bor rfl rfl
    (.read (.root "creationData" rfl)) (.simple (.lit (p := .uint) n hn))
  have hv : src.evalT ⟨layout x d, H, hp, env, net, sb, tx⟩ = .ok (orWord d n hn) :=
    congrArg TRes.ofOpt (evalT_or d n hn)
  have hs : TRun.seq (TRun.assign (.root "creationData" rfl) (.val src)) TRun.nil
      ⟨layout x d, H, hp, env, net, sb, tx⟩ =
        .ok ⟨⟨layout x (orWord d n hn), H, hp, env, net, sb, tx⟩, List.prefix_refl _⟩ := by
    unfold TRun.seq; simp only [TRun.assign, Src.valueT, hv]; rfl
  unfold orCall
  rw [Prog.runSt_cons]
  show ((TRun.call .nil .none .refl (TRun.seq (TRun.assign _ _) TRun.nil) _).map _).bind _ = _
  rw [TRun.call_eq]
  show ((TRun.callFrom .none .refl _ _
    ⟨⟨layout x d, H, hp, env, net, sb, tx⟩, List.prefix_refl _⟩).map _).bind _ = _
  unfold TRun.callFrom
  rw [hs]; rfl

/-- **`creationF3()` returns** from every state (the obligation's premises are
not needed), with `creationData ||| 0x300` and nothing else changed. -/
theorem creationF3_run (σ : State SolcHigherLevel []) :
    Prog.runSt σ (sol{ creationF3(); } : Prog SolcHigherLevel [] []) = .ok { σ with
      storage := layout (xOf σ.storage) (orWord (dataOf σ.storage) 0x300 rfl) } :=
  orCall_run "creationF3" 0x300 rfl σ

/-- **`creationF4()` returns**, with `creationData ||| 0x4000`. -/
theorem creationF4_run (σ : State SolcHigherLevel []) :
    Prog.runSt σ (sol{ creationF4(); } : Prog SolcHigherLevel [] []) = .ok { σ with
      storage := layout (xOf σ.storage) (orWord (dataOf σ.storage) 0x4000 rfl) } :=
  orCall_run "creationF4" 0x4000 rfl σ

theorem orCall_valid (f : Name) (n : Nat) (hn : PrimTy.uint.inRange n = true)
    (A B : Fml SolcHigherLevel []) :
    ⊨ᶠ (Fml.imp A (.imp B (.modal .diamond (orCall f n hn) .nil .tt))) := by
  intro σ _ _
  refine (holds_modal_iff σ _ .nil .tt).2 ?_
  rw [orCall_run]
  exact ⟨trivial, nofun⟩

/-- Validity of `creationF3_obligation`. -/
theorem creationF3_valid : ⊨ᶠ creationF3_obligation := orCall_valid "creationF3" 0x300 rfl _ _

/-- Validity of `creationF4_obligation`. -/
theorem creationF4_valid : ⊨ᶠ creationF4_obligation := orCall_valid "creationF4" 0x4000 rfl _ _

/-- What `sol_spec_prep` leaves of either leaf. -/
theorem or_leaf (d : Word) (n : Nat) (hn : PrimTy.uint.inRange n = true)
    (h : 0 ≤ Semantics.uintBitwise (· ||| ·) d.1 n →
      ¬ Semantics.uintBitwise (· ||| ·) d.1 n < ((2 ^ 256 : Nat) : Int)) : False := by
  rw [uintBitwise_or] at h
  exact ((inRange_iff _).1 (or_inRange d hn)).elim h

/-- Derivability of `creationF3_obligation`. -/
theorem creationF3_derives : ⊢ creationF3_obligation := by
  unfold creationF3_obligation
  sol_prove; sol_leaf; sol_spec_prep
  exact or_leaf _ 0x300 rfl (by assumption)

/-- Derivability of `creationF4_obligation`. -/
theorem creationF4_derives : ⊢ creationF4_obligation := by
  unfold creationF4_obligation
  sol_prove; sol_leaf; sol_spec_prep
  exact or_leaf _ 0x4000 rfl (by assumption)

end SolcHigherLevel

namespace SolcArithmetic

open Solidity.Examples.SolkeyOpen.SolcArithmetic
local instance : InContract := ⟨SolcArithmetic⟩
open scoped Scoped

/-! ## The function's statements -/

abbrev W : LTy := .val .uint

/-- The program of an obligation, behind its parameters and premises. -/
def program {C : Contract} : {Γ : Ctx} → Fml C Γ → (Γ : Ctx) × (Γ' : Ctx) × Prog C Γ Γ'
  | _, .bind _ _ _ φ | _, .imp _ φ => program φ
  | _, .modal _ P _ _ => ⟨_, _, P⟩
  | Γ, _ => ⟨Γ, Γ, .nil⟩

/-- The obligation's program, `checkedCalledByUncheckedWraps(a, b, c);`, at the
locals `c, b, a`. -/
def whole : Prog SolcArithmetic [W, W, W] [W, W, W] :=
  (program checkedCalledByUncheckedWraps_obligation).2.2

/-- `σ` with the parameters `a`, `b`, `c`. -/
abbrev start (σ : State SolcArithmetic []) (a b c : Word) : State SolcArithmetic [W, W, W] :=
  σ.withEnv (c, b, a, ())

/-- The same with `r`, the capture `c'` of `c`, and `add16`'s result `s` declared. -/
abbrev mid (σ : State SolcArithmetic []) (s c' r a b c : Word) :
    State SolcArithmetic [W, W, W, W, W, W] := σ.withEnv (s, c', r, c, b, a, ())

abbrev zero : Word := PrimTy.dflt .uint

/-- `add16`'s body: the sum, then the `uint16` check. -/
def addBody : Prog SolcArithmetic [W, W, W] [W, W, W] :=
  .cons (.assignLocal .here (.binop .add rfl rfl
      (.simple (.local (.there (.there .here)))) (.simple (.local (.there .here)))))
    (.cons (.require (.binop .le rfl rfl (.simple (.local .here)) (.simple (.lit 65535 rfl)))) .nil)

def addArgs : Args SolcArithmetic [W, W, W, W, W, W] [W, W] :=
  (Args.nil.snoc .uint (.fresh "se" 7)
    (.simple (.local (.there (.there (.there (.there (.there .here)))))))).snoc
    .uint (.fresh "se" 8) (.simple (.local (.there (.there (.there (.there .here))))))

/-- `add16(a, b) +% c`, then `% 2^16`. -/
def outerVal : Val SolcArithmetic [W, W, W, W, W, W] .uint :=
  .binop .mod rfl rfl (.binop .addW rfl rfl (.simple (.local .here))
    (.simple (.local (.there .here)))) (.simple (.lit 65536 rfl))

/-- `uint16 r; unchecked { r = add16(a, b) + c; }`, then `T`.  The last
locals are `add16`'s result, `c`'s capture, `r`, then the parameters `c, b, a`. -/
def sumThen {Γ : Ctx} (T : Prog SolcArithmetic [W, W, W, W, W, W] Γ) :
    Prog SolcArithmetic [W, W, W] Γ :=
  .cons (.declLocal .uint (.fresh "se" 4) none)
    (.cons (.declLocal .uint (.fresh "se" 5) (some (.simple (.local (.there .here)))))
    (.cons (.declLocal .uint (.fresh "se" 6) none)
    (.cons (.call "add16" addArgs (.val .uint (.fresh "se" 9) (some .here)) addBody)
    (.cons (.assignLocal (.there (.there .here)) outerVal) T))))

def wrapSum : Prog SolcArithmetic [W, W, W] [W, W, W, W, W, W] := sumThen .nil

/-- info: "uint se4; uint se5 = _; uint se6; se6 = add16(_, _); se4 = (se6 +% se5) % 65536;" -/
#guard_msgs in #eval Prog.toStr [] wrapSum

def params : Args SolcArithmetic [W, W, W] [W, W, W] :=
  ((Args.nil.snoc .uint (.fresh "se" 1) (.simple (.local (.there (.there .here))))).snoc
    .uint (.fresh "se" 2) (.simple (.local (.there .here)))).snoc
    .uint (.fresh "se" 3) (.simple (.local .here))

/-- `x == n`. -/
def eqLit {Γ : Ctx} (i : Idx Γ W) (n : Nat) (hn : PrimTy.uint.inRange n = true) :
    Val SolcArithmetic Γ .bool :=
  .binop .eqB rfl rfl (.simple (.local i)) (.simple (.lit (p := .uint) n hn))

/-- `assert(r == 0);` -/
def check : Prog SolcArithmetic [W, W, W, W, W, W] [W, W, W, W, W, W] :=
  .cons (.assert (eqLit (.there (.there .here)) 0 rfl)) .nil

/-- `require(a == 0xe000 && b == 0x1000 && c == 0x1000);`, the sum, the `assert`. -/
def body : Prog SolcArithmetic [W, W, W] [W, W, W, W, W, W] :=
  .cons (.require (.binop .and rfl rfl (eqLit (.there (.there .here)) 0xe000 rfl)
    (.binop .and rfl rfl (eqLit (.there .here) 0x1000 rfl) (eqLit .here 0x1000 rfl))))
    (sumThen check)

/-- The statements above are the obligation's own. -/
theorem whole_eq : whole =
    .cons (.call "checkedCalledByUncheckedWraps" params (.rets .nil) body) .nil := rfl

/-! ## The runs -/

/-- A call whose body changes its own locals alone, or halts. -/
theorem call_run {C : Contract} {Γ Γ' ps rs Γf : Ctx} (f : Name) (args : Args C Γ ps)
    (ret : CallRet Γ rs Γ') (body : Prog C (rs ++ ps) Γf) (σ : State C Γ) {a : TEnv C σ.H ps}
    (ha : args.evalT σ = .ok a) (r : TRes (TEnv C σ.H Γf))
    (h : Prog.runSt (ret.enterT (σ.withEnv a)).st body = r.map (σ.withEnv ·)) :
    Stmt.runSt σ (.call f args ret body) = r.map fun e =>
      σ.withEnv (ret.leaveT σ.env (TEnv.take rs (TEnv.drop body.ext e))) := by
  show (TRun.call args ret body.ext body.runR σ).map (·.st) = _
  rw [TRun.call_eq, ha]
  show (TRun.callFrom ret body.ext body.runR σ (ret.enterT (σ.withEnv a))).map (·.st) = _
  unfold Prog.runSt Prog.run at h
  unfold TRun.callFrom
  revert h
  cases Prog.runR body (ret.enterT (σ.withEnv a)).st with
  | error => cases r <;> intro h <;> cases h; rfl
  | ok o =>
    obtain ⟨st, ext⟩ := o; cases r <;> intro h <;> cases h
    simp only [bind, Except.bind, pure, Except.pure, Except.map]
    rw [TEnv.wk_self]; rfl

/-- `add16(a, b)` returns `a + b` below `2^16`. -/
theorem addBody_ok {Γ : Ctx} (σ : State SolcArithmetic Γ) (a b : Word)
    (hs : PrimTy.uint.inRange (a.1 + b.1) = true) (h : a.1 + b.1 < 2 ^ 16) :
    Prog.runSt (σ.withEnv (Δ := [W, W, W]) (zero, b, a, ())) addBody =
      .ok (σ.withEnv (Δ := [W, W, W]) (⟨a.1 + b.1, hs⟩, b, a, ())) := by
  unfold addBody
  rw [Prog.runSt_cons, Stmt.runSt_assignLocal]
  show ((Except.map _ (TRes.ofOpt (PrimTy.uint.ofInt? (a.1 + b.1)))).bind _) = _
  rw [ofInt?_eq hs]
  refine Prog.runSt_require_true ?_ .nil
  exact congrArg Except.ok (decide_eq_true (show a.1 + b.1 ≤ 65535 by omega))

/-- `add16(a, b)` reverts from `2^16` on. -/
theorem addBody_error {Γ : Ctx} (σ : State SolcArithmetic Γ) (a b : Word)
    (h : ¬ a.1 + b.1 < 2 ^ 16) :
    Prog.runSt (σ.withEnv (Δ := [W, W, W]) (zero, b, a, ())) addBody = .error .revert := by
  unfold addBody
  rw [Prog.runSt_cons, Stmt.runSt_assignLocal]
  show ((Except.map _ (TRes.ofOpt (PrimTy.uint.ofInt? (a.1 + b.1)))).bind _) = _
  by_cases hs : PrimTy.uint.inRange (a.1 + b.1) = true
  · rw [ofInt?_eq hs]
    refine Prog.runSt_require_false ?_ .nil
    exact congrArg Except.ok (decide_eq_false (show ¬ a.1 + b.1 ≤ 65535 by omega))
  · rw [show PrimTy.uint.ofInt? (a.1 + b.1) = none from dif_neg hs]; rfl

/-- The outer sum: wrapped at `2^256`, then at `2^16`, which is `2^16` alone. -/
theorem outerVal_eval (σ : State SolcArithmetic []) (s c x y v w : Word) :
    ∃ r : Word, r.1 = (s.1 + c.1) % 2 ^ 16 ∧ outerVal.evalT (mid σ s c x w v y) = .ok r := by
  have h1 : PrimTy.uint.inRange ((s.1 + c.1) % Semantics.uintBound) = true :=
    (inRange_iff _).2 ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have e : ((s.1 + c.1) % Semantics.uintBound).tmod 65536 = (s.1 + c.1) % 65536 := by
    rw [Int.tmod_eq_emod_of_nonneg (Int.emod_nonneg _ (by decide)),
      Int.emod_emod_of_dvd _ (by decide)]
  have h2 : PrimTy.uint.inRange (((s.1 + c.1) % Semantics.uintBound).tmod 65536) = true := by
    rw [e]; exact (inRange_iff _).2 ⟨by omega, by omega⟩
  refine ⟨⟨_, h2⟩, e, ?_⟩
  have hw : Val.evalT (mid σ s c x w v y)
      (.binop .addW rfl rfl (.simple (.local .here)) (.simple (.local (.there .here))) :
        Val SolcArithmetic _ .uint) = .ok ⟨_, h1⟩ := congrArg TRes.ofOpt (dif_pos h1)
  unfold outerVal
  rw [Val.evalT, hw]
  exact congrArg TRes.ofOpt (dif_pos h2)

variable (σ : State SolcArithmetic []) (a b c : Word) {Γ : Ctx}
  (T : Prog SolcArithmetic [W, W, W, W, W, W] Γ)

/-- The three declarations, run. -/
theorem sumThen_run : Prog.runSt (start σ a b c) (sumThen T) =
      (Stmt.runSt (mid σ zero c zero a b c)
        (.call "add16" addArgs (.val .uint (.fresh "se" 9) (some .here)) addBody)).bind
          fun τ => Prog.runSt τ (.cons (.assignLocal (.there (.there .here)) outerVal) T) := by
  unfold sumThen
  rw [Prog.runSt_cons, Stmt.runSt_declLocal_none, TRes.ok_bind, Prog.runSt_declLocal_cons]
  show Prog.runSt (σ.withEnv (Δ := [W, W, W, W, W]) (c, zero, c, b, a, ())) _ = _
  rw [Prog.runSt_cons, Stmt.runSt_declLocal_none, TRes.ok_bind]
  exact Prog.runSt_cons _ _ _

/-- Where `a + b < 2^16` the sum runs to `T`, at the state it leaves. -/
theorem sumThen_ok (h : a.1 + b.1 < 2 ^ 16) :
    ∃ s r : Word, s.1 = a.1 + b.1 ∧ r.1 = (a.1 + b.1 + c.1) % 2 ^ 16 ∧
      Prog.runSt (start σ a b c) (sumThen T) = Prog.runSt (mid σ s c r a b c) T := by
  have hs : PrimTy.uint.inRange (a.1 + b.1) = true := (inRange_iff _).2 (by
    have := (inRange_iff _).1 a.2; have := (inRange_iff _).1 b.2; omega)
  obtain ⟨r, hr, he⟩ := outerVal_eval σ ⟨_, hs⟩ c zero c b a
  refine ⟨⟨_, hs⟩, r, rfl, hr, ?_⟩
  rw [sumThen_run, call_run "add16" addArgs (.val .uint _ (some .here)) addBody
    (mid σ zero c zero a b c) (a := (b, a, ())) rfl (.ok (⟨_, hs⟩, b, a, ()))
    (addBody_ok _ a b hs h)]
  show (Except.ok _).bind _ = _
  rw [TRes.ok_bind, Prog.runSt_cons, Stmt.runSt_assignLocal]
  show ((Except.map _ (outerVal.evalT (mid σ ⟨_, hs⟩ c zero a b c))).bind _) = _
  rw [he]; rfl

/-- **Where `2^16 ≤ a + b` the sum reverts**, although it is `unchecked`. -/
theorem sumThen_reverts (h : ¬ a.1 + b.1 < 2 ^ 16) :
    Prog.runSt (start σ a b c) (sumThen T) = .error .revert := by
  rw [sumThen_run, call_run "add16" addArgs (.val .uint _ (some .here)) addBody
    (mid σ zero c zero a b c) (a := (b, a, ())) rfl (.error .revert) (addBody_error _ a b h)]
  rfl

/-- **Where `a + b < 2^16` the sum returns**, with `add16`'s result `a + b`
and `r = (a + b + c) mod 2^16`; nothing but the locals changes.  `a`, `b` and
`c` are any `uint`s, `uint16`s among them. -/
theorem wrapSum_returns (h : a.1 + b.1 < 2 ^ 16) :
    ∃ s r : Word, s.1 = a.1 + b.1 ∧ r.1 = (a.1 + b.1 + c.1) % 2 ^ 16 ∧
      Prog.runSt (start σ a b c) wrapSum = .ok (mid σ s c r a b c) :=
  sumThen_ok σ a b c .nil h

/-- **Exactly when it returns**: `a + b < 2^16`, whatever `c` is. -/
theorem wrapSum_returns_iff :
    (∃ τ, Prog.runSt (start σ a b c) wrapSum = .ok τ) ↔ a.1 + b.1 < 2 ^ 16 := by
  refine ⟨fun ⟨τ, hτ⟩ => Decidable.byContradiction fun h => ?_, fun h => ?_⟩
  · cases (sumThen_reverts σ a b c .nil h).symm.trans hτ
  · obtain ⟨s, r, -, -, hr⟩ := wrapSum_returns σ a b c h
    exact ⟨_, hr⟩

/-- The values of the function's `require`: `add16` gives `0xf000`, and adding
`0x1000` to it unchecked wraps to `0`. -/
theorem wrapSum_at_require :
    ∃ s r : Word, s.1 = 0xf000 ∧ r.1 = 0 ∧
      Prog.runSt (start σ ⟨0xe000, rfl⟩ ⟨0x1000, rfl⟩ ⟨0x1000, rfl⟩) wrapSum =
        .ok (mid σ s ⟨0x1000, rfl⟩ r ⟨0xe000, rfl⟩ ⟨0x1000, rfl⟩ ⟨0x1000, rfl⟩) :=
  wrapSum_returns σ ⟨0xe000, rfl⟩ ⟨0x1000, rfl⟩ ⟨0x1000, rfl⟩ (by decide)

/-- **Control**: `a = 0xf000`, `b = 0x1000`.  `add16` reverts for every `c`,
although the outer sum is unchecked. -/
theorem control_reverts :
    Prog.runSt (start σ ⟨0xf000, rfl⟩ ⟨0x1000, rfl⟩ c) wrapSum = .error .revert :=
  sumThen_reverts σ ⟨0xf000, rfl⟩ ⟨0x1000, rfl⟩ c .nil (by decide)

/-! ## The whole function -/

/-- **Where the `require` holds the function returns**, its caller's state
unchanged: the `assert` passes. -/
theorem checked_run :
    Prog.runSt (start σ ⟨0xe000, rfl⟩ ⟨0x1000, rfl⟩ ⟨0x1000, rfl⟩) whole =
      .ok (start σ ⟨0xe000, rfl⟩ ⟨0x1000, rfl⟩ ⟨0x1000, rfl⟩) := by
  let a : Word := ⟨0xe000, rfl⟩; let b : Word := ⟨0x1000, rfl⟩
  obtain ⟨s, r, -, hr, he⟩ := sumThen_ok σ a b b check (by decide)
  obtain rfl : r = zero := Subtype.ext hr
  have hb : Prog.runSt (start σ a b b) body = .ok (mid σ s b zero a b b) := by
    unfold body
    rw [Prog.runSt_require_true rfl, he]; rfl
  rw [whole_eq, Prog.runSt_cons, call_run _ params (.rets .nil) body
    (start σ a b b) (a := (b, b, a, ())) rfl (.ok (s, b, zero, b, b, a, ())) hb]
  rfl

/-! ## The derivation

`sol_prove` leaves one leaf, a stack of updates over the parameters.  Its
validity is proved by stepping through them, each value computed before the
next is set, by cases on the three equations of the `require`. -/

open Lean Meta Elab Tactic in
/-- Compute the value the first update sets; fails where it is not a variable
or a literal. -/
elab "eval_step" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some e := ty.find? (·.isAppOf ``Tm.eval) | throwError "eval_step: nothing to evaluate"
  let v ← withDefault (reduce e (skipTypes := true) (skipProofs := true))
  unless v.isAppOfArity ``Option.some 2 && (v.appArg!.isFVar || (← isConstructorApp v.appArg!)) do
    throwError "eval_step: not a value{indentExpr v}"
  let ty ← whnfCore (ty.replace fun x => if x == e then some v else none)
  replaceMainGoal [← g.change (← Core.betaReduce ty)]

theorem ne_lit {x y : Word} {o : Option Bool} (h : x ≠ y) (e : some (decide (x.1 = y.1)) = o) :
    o = some false :=
  e.symm.trans (congrArg some (decide_eq_false fun h' => h (Subtype.ext h')))

/-- One binder, update or premise of the leaf. -/
macro "leaf_step" : tactic => `(tactic| first
  | exact fun h => Bool.noConfusion (Option.some.inj h)
  | refine (Upd.afterT_lands_iff (Upd.lands_pop_nil _ _) _ _).2 ?_
  | (first
      | refine (Decide.Upd.afterT_local1 .box _ _ _ rfl _).2 ?_
      | refine (Decide.Upd.afterT_decl1 .box _ _ _ rfl _).2 ?_
     first
      | eval_step
      | (generalize hv : Tm.eval _ _ = o; cases ne_lit (by assumption) hv))
  | refine fun (_ : PrimTy.Denote _) => ?_
  | refine fun (_ : holds _ _) => ?_)

/-- Derivability of `checkedCalledByUncheckedWraps_obligation`. -/
theorem checked_derives : ⊢ checkedCalledByUncheckedWraps_obligation := by
  unfold checkedCalledByUncheckedWraps_obligation
  sol_prove; sol_leaf
  intro σ a b c _
  by_cases ha : a = (⟨0xe000, rfl⟩ : Word)
  case neg => repeat leaf_step
  by_cases hb : b = (⟨0x1000, rfl⟩ : Word)
  case neg => subst ha; repeat leaf_step
  by_cases hc : c = (⟨0x1000, rfl⟩ : Word)
  case neg => subst ha hb; repeat leaf_step
  subst ha hb hc; repeat leaf_step
  rfl

/-- Validity of `checkedCalledByUncheckedWraps_obligation`, from its derivation
by soundness.  The obligation is a box: it says that the `assert` never fails;
that the function returns where its `require` holds is `checked_run`. -/
theorem checked_valid : ⊨ᶠ checkedCalledByUncheckedWraps_obligation := checked_derives.fmlValid

end SolcArithmetic

/-! ## Axioms -/

/-- info: 'Solidity.Examples.TotalSpecs.OpenWordOperations.SolcHigherLevel.creationF3_derives' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SolcHigherLevel.creationF3_derives
/-- info: 'Solidity.Examples.TotalSpecs.OpenWordOperations.SolcHigherLevel.creationF4_derives' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SolcHigherLevel.creationF4_derives
/-- info: 'Solidity.Examples.TotalSpecs.OpenWordOperations.SolcHigherLevel.orCall_valid' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SolcHigherLevel.orCall_valid
/-- info: 'Solidity.Examples.TotalSpecs.OpenWordOperations.SolcArithmetic.wrapSum_returns_iff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SolcArithmetic.wrapSum_returns_iff
/-- info: 'Solidity.Examples.TotalSpecs.OpenWordOperations.SolcArithmetic.checked_run' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SolcArithmetic.checked_run
/-- info: 'Solidity.Examples.TotalSpecs.OpenWordOperations.SolcArithmetic.checked_derives' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SolcArithmetic.checked_derives

end Solidity.Examples.TotalSpecs.OpenWordOperations
