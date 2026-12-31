import Solidity.Calculus.HashSwap
import Solidity.Examples.Benchmark.Bytes.HexDigit
import Solidity.Examples.TotalSpecs.Support

/-!
# The hex digit lookup: a total specification

`hexDigit` of `Examples/Benchmark/Bytes/HexDigit.lean` (OpenZeppelin's
`HEX_DIGITS[value & 0xf]`) with `requires true` and the port's two `ensures` clauses
(`hexDigit_total`); its runs return (`hexDigitRun_eq`).  `HexDigit` declares no state
variable, so that the storage is kept says nothing more here (`hexFrame_iff`).  The two
facts the port names as missing are `and_fifteen_eq_mod` and `literal_byte`; the obligation it
records as unknown is `spec_hexDigit`.

`sol_symex; sol_close` runs out of heartbeats on the leaf of the lookup (in
`sol_close_eval`), so the leaf is walked here one update at a time (`walk_lookup`).
-/

namespace Solidity.Examples.TotalSpecs.HexDigit

open Solidity.Examples.Benchmark.Bytes.HexDigit
local instance : InContract := ⟨HexDigit⟩
open scoped Scoped

/-! ## The formulas -/

/-- The frame after the call: `value`, the snapshots, the result. -/
abbrev Post : Ctx := [.val .uint] ++ (Olds ++ [.val .uint])

/-- The locals of `Post`, as the clauses of `hexDigit` name them. -/
def postLocals : List (String × LTy) :=
  [("value", .val .uint), ("old", .old), ("oldNet", .oldNet), ("result", .val .uint)]

/-- `hex_ensures% ls`: the conjunction of the port's `ensures` clauses of `hexDigit`,
compiled by the specification compiler and read at the locals `ls`;
`hex_ensures% ls e`: the clause `e` instead.  (`cdlIn` does not read `%`.) -/
syntax "hex_ensures% " term:max (ppSpace spec_expr)? : term

open Lean Elab Term in
elab_rules : term
  | `(hex_ensures% $ls) => elabAgainstQ (mkIdent ``HexDigit) fun q =>
      `(((specPiecesWithContextV1 HexDigit "hexDigit").bind fun s =>
        NRead.conj s.ensures (ctxOfLocals $ls)).map (Fml.quote $q))
  | `(hex_ensures% $ls $e:spec_expr) => do
      let e ← liftMacroM (expandSpec e)
      elabAgainstQ (mkIdent ``HexDigit) fun q =>
        `(((specPiecesWithContextV1 HexDigit "hexDigit").bind fun s => do
          (← SpecExpr.fml HexDigit s.postContext $e) (ctxOfLocals $ls)).map (Fml.quote $q))

/-- `bytes1 r = hexDigit(value);`, the call whose return and body the statements name. -/
def hexCall : Fml HexDigit [] := dl!{ [ bytes1 r = hexDigit(value); ] true }

/-- `ensures value % 16 < 10 -> \result == 48 + value % 16;
ensures value % 16 >= 10 -> \result == 87 + value % 16;`, read off the port. -/
def hexEnsures : Fml HexDigit Post := hex_ensures% postLocals

/-- `ensures \result == 48 + value % 16;`, the digits only. -/
def digitsOnly : Fml HexDigit Post := hex_ensures% postLocals \result == 48 + value % 16

/-- The frame: `HexDigit` declares no state variable, so there is no location to
name; `hexFrame_iff` says what this keeps. -/
def hexFrame : Fml HexDigit Post := cdlIn![uint se1, old, oldNet, uint se2]{ true }

/-! ## The two facts -/

/-- A small literal of the program, as a word. -/
abbrev word (n : Nat) (h : PrimTy.uint.inRange n = true := by decide) : PrimTy.uint.Denote := ⟨n, h⟩

/-- **`x & 15 = x % 16`** on words: `Nat.and_two_pow_sub_one_eq_mod` at `k = 4`
(through `Decide.band_mask`). -/
theorem and_fifteen_eq_mod (x : PrimTy.uint.Denote) :
    BinOp.evalT .band rfl x (word 15) = BinOp.evalT .mod rfl x (word 16) :=
  (Decide.band_mask rfl x (word 15) 4 rfl).trans (Decide.mod_pow_eval x 4 (by decide)).symm

/-- The word `i`, a nibble. -/
def nibble (i : Fin 16) : PrimTy.uint.Denote := word i.1 (by revert i; decide)

/-- The ASCII code of the digit `i`: `'0' + i` below ten, `'a' + i - 10` from ten. -/
def digit (i : Fin 16) : PrimTy.uint.Denote :=
  word (if i.1 < 10 then 48 + i.1 else 87 + i.1) (by revert i; decide)

/-- **The byte of `"0123456789abcdef"` at each index below 16**: the term
`HEX_DIGITS[i]` elaborates to, `(HEX_DIGITS >> 8 *% (15 -% i)) % 256 % 256`. -/
theorem literal_byte : ∀ i : Fin 16,
    ((BinOp.evalT .subW rfl (word 15) (nibble i)).bind fun a =>
      (BinOp.evalT .mulW rfl (word 8) a).bind fun b =>
      (BinOp.evalT .shr rfl (word 0x30313233343536373839616263646566) b).bind fun c =>
      (BinOp.evalT .mod rfl c (word 256)).bind fun d => BinOp.evalT .mod rfl d (word 256)) =
    some (digit i) := by decide +kernel

/-- The sixteen digits differ. -/
theorem digit_inj : ∀ i j : Fin 16, digit i = digit j ↔ i = j := by decide

/-- The nibble of a word, and that `v % 16` evaluates to it. -/
theorem exists_nibble (v : PrimTy.uint.Denote) : ∃ i : Fin 16, v.val % 16 = i.1 ∧
    BinOp.evalT .mod rfl v (word 16) = some (nibble i) := by
  have hi : v.val % 16 = ((v.val % 16).toNat : Int) := by omega
  exact ⟨⟨(v.val % 16).toNat, by omega⟩, hi,
    (Decide.mod_pow_eval v 4 (by decide)).trans (Decide.uint_ofInt?_of_val hi.symm)⟩

/-! ## What the formulas say -/

section Formulas

variable {C : Contract} {Γ : Ctx} {σ : State C Γ}

/-- A binary operator evaluated from its operands, where it does not short-circuit. -/
theorem eval_binop {p : PrimTy} {op : BinOp} {h : op.accepts p = true} {a b : Tm C Γ (.val p)}
    {x y : p.Denote} (ha : a.eval σ = some x) (hb : b.eval σ = some y)
    (hs : op.shortT x = none := by rfl) : (Tm.app2 (.binop op h) a b).eval σ = op.evalT h x y := by
  show (a.eval σ).bind (fun x => binopT op h x (b.eval σ)) = _
  rw [ha, hb, Option.bind_some]
  unfold binopT
  rw [hs]
  rfl

end Formulas

/-- `48 + i` and `87 + i` do not overflow. -/
theorem plus_nibble : ∀ i : Fin 16, ∃ x y : PrimTy.uint.Denote,
    BinOp.evalT .add rfl (word 48) (nibble i) = some x ∧ x.val = 48 + i.1 ∧
    BinOp.evalT .add rfl (word 87) (nibble i) = some y ∧ y.val = 87 + i.1 := by
  intro i
  exact ⟨word (48 + i.1) (by revert i; decide), word (87 + i.1) (by revert i; decide),
    by revert i; decide, rfl, by revert i; decide, rfl⟩

section

variable (ρ : State HexDigit Post) (i : Fin 16)
  (hi : (TEnv.get (.there (.there (.there .here))) ρ.env : PrimTy.uint.Denote).val % 16 = i.1)

include hi

/-- `value % 16` in the frame after the call. -/
theorem eval_value : Tm.eval ρ (.app2 (.binop .mod rfl) (.pvV (.there (.there (.there .here))))
    (.app0 (.lit (word 16)))) = some (nibble i) := by
  obtain ⟨j, hj, hm⟩ := exists_nibble (TEnv.get (.there (.there (.there .here))) ρ.env)
  obtain rfl : i = j := Fin.ext (by omega)
  exact (eval_binop rfl rfl).trans hm

/-- `digitsOnly` says that the result is 48 plus the nibble. -/
theorem digitsOnly_iff : holds ρ digitsOnly ↔
    (TEnv.get .here ρ.env : PrimTy.uint.Denote).val = 48 + i.1 := by
  obtain ⟨x, _, hx, hxv, -⟩ := plus_nibble i
  have h48 := Tm.denote_eval ρ _ x ((eval_binop (op := .add) (h := rfl)
    (a := .app0 (.lit (word 48))) rfl (eval_value ρ i hi)).trans hx)
  refine (Iff.of_eq (congrArg (some (TEnv.get .here ρ.env) = ·) h48)).trans ?_
  rw [← hxv]
  exact Option.some_inj.trans Subtype.ext_iff

/-- The port's clauses say that the result is the digit of the nibble. -/
theorem hexEnsures_iff : holds ρ hexEnsures ↔ TEnv.get .here ρ.env = digit i := by
  obtain ⟨x, y, hx, hxv, hy, hyv⟩ := plus_nibble i
  have hv := eval_value ρ i hi
  have hlt := Tm.denote_eval ρ _ _ ((eval_binop (op := .lt) (h := rfl)
    (b := .app0 (.lit (word 10))) hv rfl).trans rfl)
  have hge := Tm.denote_eval ρ _ _ ((eval_binop (op := .ge) (h := rfl)
    (b := .app0 (.lit (word 10))) hv rfl).trans rfl)
  have h48 := Tm.denote_eval ρ _ x ((eval_binop (op := .add) (h := rfl)
    (a := .app0 (.lit (word 48))) rfl hv).trans hx)
  have h87 := Tm.denote_eval ρ _ y ((eval_binop (op := .add) (h := rfl)
    (a := .app0 (.lit (word 87))) rfl hv).trans hy)
  have hs : holds ρ hexEnsures ↔
      ((some (decide ((i.1 : Int) < 10)) = some true → some (TEnv.get .here ρ.env) = some x) ∧
        (some (decide ((i.1 : Int) ≥ 10)) = some true → some (TEnv.get .here ρ.env) = some y)) :=
    and_congr (imp_congr (Iff.of_eq (congrArg (· = some true) hlt))
        (Iff.of_eq (congrArg (some (TEnv.get .here ρ.env) = ·) h48)))
      (imp_congr (Iff.of_eq (congrArg (· = some true) hge))
        (Iff.of_eq (congrArg (some (TEnv.get .here ρ.env) = ·) h87)))
  have hd : digit i = if i.1 < 10 then x else y := by
    refine Subtype.ext ?_
    unfold digit
    split <;> simp only [*, Int.natCast_add] <;> rfl
  rw [hs, hd]
  simp only [Option.some.injEq, decide_eq_true_eq]
  split
  · exact ⟨fun h => h.1 (by omega), fun h => ⟨fun _ => h, fun _ => by omega⟩⟩
  · exact ⟨fun h => h.2 (by omega), fun h => ⟨fun _ => by omega, fun _ => h⟩⟩

end

/-- `hexFrame` holds exactly where the whole storage is the one at entry (`old`): both
always, as a contract without state variables has one storage. -/
theorem hexFrame_iff (ρ : State HexDigit Post) :
    holds ρ hexFrame ↔ ρ.storage = TEnv.get (.there (.there .here)) ρ.env := by
  have hs : ∀ s t : Storage HexDigit, s = t := fun
    | .nil, .nil => rfl
  exact ⟨fun _ => hs _ _, fun _ => trivial⟩

/-! ## The total specification -/

section Steps

variable {C : Contract} {Γ : Ctx} {m : Modality} {σ : State C Γ} {x : Var}

/-- A hidden binder introduced. -/
theorem bind_step {t : LTy} {φ : Fml C (t :: Γ)} (h : ∀ v, holds (σ.push v) φ) :
    holds σ (.bind m x t φ) := h

/-- A frame end under what it exports. -/
theorem drop_step {Δ : Ctx} {h : Thin Δ Γ} {φ : Fml C Δ} (hφ : holds (σ.thin h) φ) :
    holds σ (.upd m (.drop .nil h) φ) := (Upd.afterT_lands_iff (Upd.lands_drop_nil h σ) m _).2 hφ

/-- `{x := t} φ`, `x` declared: `φ` with the value of `t` pushed. -/
theorem decl_step {p : PrimTy} {t : Tm C Γ (.val p)} {φ : Fml C (.val p :: Γ)} (v : p.Denote)
    (ht : t.eval σ = some v) (h : holds (σ.push (t := .val p) v) φ)
    (hp : (Upd.decl .nil x (.val t) : Upd C Γ (.val p :: Γ)).pushFree = true := by rfl) :
    holds σ (.upd m (.decl .nil x (.val t)) φ) := by
  refine (Decide.Upd.afterT_decl1 m σ x t hp _).2 ?_
  rw [ht]; exact h

/-- `{x := t} φ`, `x` a local: `φ` with `x` set to the value of `t`. -/
theorem set_step {p : PrimTy} {i : Idx Γ (.val p)} {t : Tm C Γ (.val p)} {φ : Fml C Γ}
    (v : p.Denote) (ht : t.eval σ = some v) (h : holds (σ.setLocal i v) φ)
    (hp : (Upd.snoc .nil (.local i (.val t)) : Upd C Γ Γ).pushFree = true := by rfl) :
    holds σ (.upd m (.snoc .nil (.local i (.val t))) φ) := by
  refine (Decide.Upd.afterT_local1 m σ i t hp _).2 ?_
  rw [ht]; exact h

end Steps

/-- `upd_step v h`: the leaf's next update sets a local to `v`, by `h`. -/
local macro "upd_step " v:term:max ppSpace h:term:max : tactic => `(tactic|
  ((repeat first
      | refine bind_step fun _ => ?_
      | refine (holds_upd_popNil _ _ _ _).2 ?_
      | refine drop_step ?_)
   first | refine decl_step $v $h ?_ | refine set_step $v $h ?_))

/-- The leaf of the lookup walked in a state whose `value` is `v` (`hv`), nibble `i`
(`hm`), down to the last update. -/
local macro "walk_lookup " i:term:max ppSpace hv:term:max ppSpace hm:term:max : tactic => `(tactic|
  (have hd := literal_byte $i
   simp only [Option.bind_eq_some_iff] at hd
   obtain ⟨a, ha, b, hb, c, hc, d, hd, he⟩ := hd
   upd_step (word 0) rfl
   upd_step (word 0x30313233343536373839616263646566) rfl
   upd_step (word 0x30313233343536373839616263646566) rfl
   upd_step (nibble $i) ((congrArg (BinOp.evalT .band rfl · (word 15)) $hv).trans
     ((and_fifteen_eq_mod _).trans $hm))
   upd_step true (congrArg some (decide_eq_true (Int.ofNat_lt.2 (Fin.is_lt $i))))
   first | refine ⟨fun _ => ?_, fun h => nomatch h⟩ | refine fun _ => ?_
   upd_step a ha
   upd_step b hb
   upd_step c hc
   upd_step d hd
   upd_step (digit $i) he
   upd_step (digit $i) rfl))

/-- `requires true; ensures value % 16 < 10 -> \result == 48 + value % 16;
ensures value % 16 >= 10 -> \result == 87 + value % 16;`, the storage kept: `hexDigit`
returns for every `value`, since `value & 0xf` is an index of the `bytes16`.  The revert
half is vacuous under `requires true`. -/
theorem hexDigit_total :
    TotalSpec (call_part% 1 hexCall) (call_part% 2 hexCall) cdlIn![uint se1]{ true }
      hexEnsures hexFrame := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 hexCall) ?_, fun _ h => absurd trivial h⟩
  sol_symex
  intro σ v _ τ hτ
  replace hτ : TEnv.get (.there (.there .here)) τ.env = v := hτ.2.2 (.there (.there .here))
  obtain ⟨i, hi, hm⟩ := exists_nibble v
  walk_lookup i hτ hm
  refine (holds_upd_popNil _ _ _ _).2 ?_
  exact ⟨(hexEnsures_iff _ i (hτ ▸ hi)).2 rfl, trivial⟩

/-! ## The port's obligation -/

/-- `hexDigitTarget`, which the port records as unknown, by `hexDigit_total` at the
box. The port's call returns through a one-element return list, the same frame. -/
theorem hexDigitTarget_valid : ⊨ᶠ hexDigitTarget := by
  unfold hexDigitTarget
  sol_step
  total_contract .pure ⟨hexDigit_total.normal, hexDigit_total.revert⟩
  all_goals (sol_symex; sol_close)

/-- The port's clauses at the caller's locals, where `hexDigitTarget` ends: `value`,
`result` and the capture the call returns through. -/
theorem callerEnsures_of (ρ : State HexDigit [.val .uint, .val .uint, .val .uint]) (i : Fin 16)
    (hi : (TEnv.get (.there (.there .here)) ρ.env : PrimTy.uint.Denote).val % 16 = i.1)
    (hr : TEnv.get (.there .here) ρ.env = digit i) :
    holds ρ (hex_ensures% [("value", LTy.val .uint), ("result", LTy.val .uint),
      ("se2", LTy.val .uint)]) :=
  (hexEnsures_iff (ρ.withEnv (Δ := Post) (TEnv.get (.there .here) ρ.env, ρ.net, ρ.storage,
    TEnv.get (.there (.there .here)) ρ.env, ())) i hi).2 hr

/-- `hexDigitTarget` derived in the calculus: the form of a proved entry of the corpus
census, which still lists it as unknown. -/
theorem spec_hexDigit : ⊢ hexDigitTarget := by
  unfold hexDigitTarget
  sol_prove
  sol_leaf
  intro σ v _
  obtain ⟨i, hi, hm⟩ := exists_nibble v
  upd_step (word 0) rfl
  upd_step v rfl
  walk_lookup i rfl hm
  upd_step (digit i) rfl
  refine callerEnsures_of _ i ?_ ?_
  · exact hi
  · rfl

/-! ## Runs -/

/-- `hexDigit` run in a state whose parameter is `value`: the result and the storage after. -/
def hexDigitRun (σ : State HexDigit [.val .uint]) : TRes (PrimTy.uint.Denote × Storage HexDigit) :=
  (Prog.run ((call_part% 1 hexCall).enterT σ).st (call_part% 2 hexCall)).map fun o =>
    (TEnv.get .here (o.st.drop (Prog.ext (call_part% 2 hexCall))).env, o.st.storage)

/-- A statement that halts only by a revert, then a program that does. -/
theorem run_cons_revertOnly {C : Contract} {Γ Γ₁ Γ₂ : Ctx} {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂}
    (hs : ∀ σ, (Stmt.run σ s).RevertOnly) (hP : ∀ σ, (Prog.run σ P).RevertOnly) (σ : State C Γ) :
    (Prog.run σ (.cons s P)).RevertOnly := by
  have h : (s.runR σ).RevertOnly := hs σ
  show (TRun.seq s.runR P.runR σ).RevertOnly
  unfold TRun.seq
  revert h
  cases s.runR σ with
  | ok o => exact fun _ => TRes.RevertOnly.map' (hP o.st) _
  | error e' => intro h e he; cases he; exact h _ rfl

/-- A declaration with a value halts only by a revert. -/
theorem run_decl_revertOnly {C : Contract} {Γ : Ctx} {p : PrimTy} {x : Var} (e : Val C Γ p)
    (σ : State C Γ) : (Stmt.run σ (.declLocal p x (some e))).RevertOnly :=
  (Val.evalT_revertOnly σ e).bind fun _ => TRes.RevertOnly.ok _

/-- The run of `hexDigit` from the total specification: it returns (the body halts only by
a revert, which `requires true` excludes) the digit of `value % 16`, `value` and the
storage unchanged. -/
theorem run_ok (σ : State HexDigit [.val .uint]) (i : Fin 16)
    (hi : (TEnv.get .here σ.env : PrimTy.uint.Denote).val % 16 = i.1) :
    ∃ o, Prog.run ((call_part% 1 hexCall).enterT σ).st (call_part% 2 hexCall) = .ok o ∧
      (TEnv.get (.there .here) (o.st.drop (Prog.ext (call_part% 2 hexCall))).env :
        PrimTy.uint.Denote).val % 16 = i.1 ∧
      TEnv.get .here (o.st.drop (Prog.ext (call_part% 2 hexCall))).env = digit i ∧
      o.st.storage = σ.storage := by
  have hn := hexDigit_total.normal σ trivial
  have hr : (Prog.run ((call_part% 1 hexCall).enterT σ).st (call_part% 2 hexCall)).RevertOnly :=
    run_cons_revertOnly (run_decl_revertOnly _) (run_cons_revertOnly (run_decl_revertOnly _)
      (run_cons_revertOnly (run_decl_revertOnly _) (run_cons_revertOnly
        (fun σ => Stmt.run_revertOnly _ rfl σ) (run_cons_revertOnly (run_decl_revertOnly _)
          (fun σ => Prog.run_revertOnly _ rfl σ))))) _
  have hf := fun o => Prog.run_frame (μ := .pure) (call_part% 2 hexCall) rfl 0
    (σ := ((call_part% 1 hexCall).enterT σ).st) (o := o)
  revert hn hr hf
  cases Prog.run ((call_part% 1 hexCall).enterT σ).st (call_part% 2 hexCall) with
  | error e => exact fun hn hr _ => nomatch (hr e rfl).symm.trans hn.1
  | ok o =>
    intro hn _ hf
    obtain ⟨hg, hl⟩ := hf o rfl
    have hv := (congrArg (fun v : PrimTy.uint.Denote => v.val % 16)
      (eq_of_heq (hl _ (.there .here) (Nat.zero_le _) (by decide)))).trans hi
    exact ⟨o, rfl, hv, (hexEnsures_iff (State.withOlds [.val .uint] σ.net σ.storage
      (o.st.drop _)) i hv).1 hn.1.1, (hg.keeps nofun).1⟩

/-- **`hexDigit` returns**, for every `value`: the digit of `value % 16`, the storage kept. -/
theorem hexDigitRun_eq (σ : State HexDigit [.val .uint]) (i : Fin 16)
    (hi : (TEnv.get .here σ.env : PrimTy.uint.Denote).val % 16 = i.1) :
    hexDigitRun σ = .ok (digit i, σ.storage) := by
  obtain ⟨o, ho, -, hd, hs⟩ := run_ok σ i hi
  unfold hexDigitRun
  rw [ho]
  exact congrArg Except.ok (Prod.ext hd hs)

/-- **Two values give the same digit exactly when they agree modulo 16**, from any two
states. -/
theorem same_digit_iff (σ τ : State HexDigit [.val .uint]) :
    (hexDigitRun σ).map Prod.fst = (hexDigitRun τ).map Prod.fst ↔
      (TEnv.get .here σ.env : PrimTy.uint.Denote).val % 16 =
        (TEnv.get .here τ.env : PrimTy.uint.Denote).val % 16 := by
  obtain ⟨i, hi, -⟩ := exists_nibble (TEnv.get .here σ.env)
  obtain ⟨j, hj, -⟩ := exists_nibble (TEnv.get .here τ.env)
  rw [hexDigitRun_eq σ i hi, hexDigitRun_eq τ j hj, hi, hj]
  exact (Except.ok.injEq _ _ ▸ digit_inj i j).trans (by omega)

/-! ## Control -/

/-- **`\result == 48 + value % 16` alone is no valid `ensures`**, not even at the box:
`hexDigit(10)` is `'a'`, 97, not 58. -/
theorem not_digitsOnly : ¬ FunContract (call_part% 1 hexCall) (call_part% 2 hexCall)
    cdlIn![uint se1]{ true } digitsOnly .box := by
  intro hc
  let σ : State HexDigit [.val .uint] := (State.init HexDigit).push (t := .val .uint) (word 10)
  have hn := hc σ trivial
  obtain ⟨o, ho, hv, hd, -⟩ := run_ok σ 10 rfl
  rw [ho] at hn
  have h := (digitsOnly_iff (State.withOlds [.val .uint] σ.net σ.storage (o.st.drop _)) 10 hv).1 hn.1
  exact absurd ((congrArg Subtype.val hd).symm.trans h) (by decide)

/-- …so `hexDigit` has no total specification with that clause. -/
theorem not_total_digitsOnly : ¬ TotalSpec (call_part% 1 hexCall) (call_part% 2 hexCall)
    cdlIn![uint se1]{ true } digitsOnly hexFrame := fun h =>
  not_digitsOnly fun σ hσ => Modality.afterRunTR_imp (h.box σ hσ) fun _ => And.left

/-- info: 'Solidity.Examples.TotalSpecs.HexDigit.hexDigit_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hexDigit_total

/-- info: 'Solidity.Examples.TotalSpecs.HexDigit.hexFrame_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hexFrame_iff

/-- info: 'Solidity.Examples.TotalSpecs.HexDigit.hexDigitTarget_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hexDigitTarget_valid

/-- info: 'Solidity.Examples.TotalSpecs.HexDigit.spec_hexDigit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_hexDigit

/-- info: 'Solidity.Examples.TotalSpecs.HexDigit.hexDigitRun_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hexDigitRun_eq

/-- info: 'Solidity.Examples.TotalSpecs.HexDigit.same_digit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms same_digit_iff

/-- info: 'Solidity.Examples.TotalSpecs.HexDigit.not_total_digitsOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_total_digitsOnly

end Solidity.Examples.TotalSpecs.HexDigit
