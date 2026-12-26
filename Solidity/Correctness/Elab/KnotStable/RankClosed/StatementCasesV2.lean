import Solidity.Correctness.Elab.KnotStable.StmtDecreases
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws

/-! **The Stmt arm by its statement forms, for a potential in any well-founded order.**

`selected` concludes `StmtArmConditional.StmtSelectedDecreases C p`, the one assumption of the
Stmt arm, for every contract `C` and every potential `p : Call → ElabScope → α`. It is
**conditional** on `StatementFamilies C p`, one hypothesis per statement family. No potential
is fixed and `Solidity.Goals.elabKernelTotal` is not proved: the step `et3r-rank-closed-stmt`
is to discharge the fields at the final potential.

Each field is `StmtSelectedDecreasesAt C p` at the raw statements of its family, at every scope,
state and memo, and mentions no bounds structure. The fields marked *here* ask nothing of the
potential and are proved below under the field's name, in every order. The others are to be
proved by the step in their row:

* **rest**: `et3r-stmt-decrease-bounds-rest`
* **try**: `et3r-try-decreases-general-order`
* **push**: `et3r-receiver-push-general-order`

| field | statement forms | step |
|---|---|---|
| `inertStmt` | `revert`, `revertMsg`, `assumeFalse`, `brk`, `cont`, `hole`, `ret` without a value | here |
| `returned` | `ret` with a value | here |
| `decl`, `declStorage`, `declMemory` | the same names, without a value | here |
| `revertReason` | `revertReason` of a bytes literal | here |
| `revertReasonComputed` | `revertReason` of any other reason | rest |
| `declInit`, `declStorageInit` | `decl`, `declStorage` with a value | rest |
| `declMemoryInit`; `sliceBase` | `declMemory` with a value; the one at type `#sliceBase` | rest |
| `assign`, `delete`, `incDec`, `assignIncDec` | the same names | rest |
| `opAssign`; `opAssignOther` | `opAssign` if `hasCompoundAssign`; at the other operators | rest |
| `assignPush`, `declPush`, `declStoragePush` | the same names | rest |
| `pushIncDec`, `pushOpAssign` | the same names, inside `unchecked` or not | rest |
| `receiverPush` | `call`: `f(args).push(a)` | push |
| `pushValue`, `pushEmpty`, `pushMany` | `call`: other `b.push(a)`; `b.push()`; `push` of more arguments | rest |
| `pop`, `transfer` | `call`: `b.pop(…)`; `r.transfer(…)` | rest |
| `callName`, `callMember`, `callValue` | `call`: a name; another member; any other callee | rest |
| `conditional`, `require`, `assert` | `ite`, `require`, `assert` | rest |
| `discarded`, `requireMsg` | `eval`, `requireMsg` | rest |
| `requireReason`; `requireReasonComputed` | `requireReason` of a bytes literal; of any other reason | rest |
| `revertRaw`, `revertErr`, `requireErr` | the same names | rest |
| `block`, `unchecked`, `checked` | the same names | rest |
| `tryCall` | `tryCall` | try |
| `send`; `sendAllGas` | `send`, not forwarding all the gas; forwarding it | rest |
| `tupleDecl`, `tupleAssign` | the same names, but from `#sliceDecode` of a view | rest |
| `tupleDeclSlice`, `tupleAssignSlice` | `tupleDecl`, `tupleAssign` from `#sliceDecode` of a view | rest |
| `loop` | `whileLoop`, `forLoop`, `doWhile` | rest |
| `loweredLoop` | `loop` | rest | -/
namespace Solidity.ElabKnotLaws.RankClosed.StatementCasesV2
open Semantics ElabV2 ElabAgree
open ElabAgree.StmtArmConditional (StmtSelectedDecreasesAt StmtSelectedDecreases)
open ElabAgree.StmtDecreases (Prepared inert sourceLoop)

section Families
variable [FreshNames] (C : Contract) {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))] (p : Call → ElabScope → α)

/-- The selected decrease of `s` at every scope, state and memo. -/
abbrev Always (s : RawStmt) : Prop := ∀ sc st memo, StmtSelectedDecreasesAt C p s sc st memo

/-- **The statement families**, one hypothesis each; the module's table says which step is to
prove which. -/
structure StatementFamilies : Prop where
  /-- Statements without an expression or a block. -/
  inertStmt : ∀ s, inert s = true → Always C p s
  /-- `return e;` -/
  returned : ∀ e, Always C p (.ret (some e))
  /-- `T x;` -/
  decl : ∀ T x, Always C p (.decl T x none)
  /-- `T x = e;` -/
  declInit : ∀ T x e, Always C p (.decl T x (some e))
  /-- `T storage x;` -/
  declStorage : ∀ T x, Always C p (.declStorage T x none)
  /-- `T storage x = e;` -/
  declStorageInit : ∀ T x e, Always C p (.declStorage T x (some e))
  /-- `T memory x;` -/
  declMemory : ∀ T x, Always C p (.declMemory T x none)
  /-- `T memory x = e;` -/
  declMemoryInit : ∀ T x e, T ≠ .named "#sliceBase" → Always C p (.declMemory T x (some e))
  /-- The captured base of a calldata slice, which production treats before every pass. -/
  sliceBase : ∀ x e, Always C p (.declMemory (.named "#sliceBase") x (some e))
  /-- `l = r;` -/
  assign : ∀ l r, Always C p (.assign l r)
  /-- `delete e;` -/
  delete : ∀ e, Always C p (.delete e)
  /-- `e++;`, `e--;` -/
  incDec : ∀ op e, Always C p (.incDec op e)
  /-- `x = e++;`, `x = e--;` -/
  assignIncDec : ∀ x op e, Always C p (.assignIncDec x op e)
  /-- `l op= r;` for `+= -= *= /= %=`. -/
  opAssign : ∀ op l r, op.hasCompoundAssign = true → Always C p (.opAssign op l r)
  /-- `l op= r;` for the other operators. -/
  opAssignOther : ∀ op l r, op.hasCompoundAssign = false → Always C p (.opAssign op l r)
  /-- `l = b.push();` -/
  assignPush : ∀ l b, Always C p (.assignPush l b)
  /-- `T x = b.push();` -/
  declPush : ∀ T x b, Always C p (.declPush T x b)
  /-- `T storage x = b.push();` -/
  declStoragePush : ∀ T x b, Always C p (.declStoragePush T x b)
  /-- `b.push()++;`, `b.push()--;` -/
  pushIncDec : ∀ op b, Always C p (.pushIncDec op b)
  /-- `b.push() op= r;` -/
  pushOpAssign : ∀ op b r, Always C p (.pushOpAssign op b r)
  /-- `f(args).push(a);` -/
  receiverPush : ∀ f args a, Always C p (.call (.field (.call f args) "push") [a])
  /-- `b.push(a);` where `b` is no call. -/
  pushValue : ∀ b a, (∀ f args, b ≠ .call f args) → Always C p (.call (.field b "push") [a])
  /-- `b.push();`, `b` a call or not. -/
  pushEmpty : ∀ b, Always C p (.call (.field b "push") [])
  /-- `push` of two arguments or more. -/
  pushMany : ∀ b a a' args, Always C p (.call (.field b "push") (a :: a' :: args))
  /-- `b.pop(…);`, `b` a call or not. -/
  pop : ∀ b args, Always C p (.call (.field b "pop") args)
  /-- `r.transfer(…);` -/
  transfer : ∀ r args, Always C p (.call (.field r "transfer") args)
  /-- `f(args);`, any call by name: a function, the constructor, a builtin or a function value. -/
  callName : ∀ f args, Always C p (.call (.name f) args)
  /-- `b.m(args);` for any other member. -/
  callMember : ∀ b m args, m ≠ "push" → m ≠ "pop" → m ≠ "transfer" →
    Always C p (.call (.field b m) args)
  /-- A call through a value that is neither a name nor a member. -/
  callValue : ∀ f args, (∀ g, f ≠ .name g) → (∀ b m, f ≠ .field b m) → Always C p (.call f args)
  /-- `if (c) t else e` -/
  conditional : ∀ c t e, Always C p (.ite c t e)
  /-- `require(c);` -/
  require : ∀ c, Always C p (.require c)
  /-- `assert(c);` -/
  assert : ∀ c, Always C p (.assert c)
  /-- Operands evaluated and dropped. -/
  discarded : ∀ args, Always C p (.eval args)
  /-- `require(c, "m");` -/
  requireMsg : ∀ c m, Always C p (.requireMsg c m)
  /-- `revert(s);` of a bytes literal. -/
  revertReason : ∀ m, m.bytesLit?.isSome = true → Always C p (.revertReason m)
  /-- `revert(s);` of any other reason; the passes may still leave a literal. -/
  revertReasonComputed : ∀ m, m.bytesLit?.isSome = false → Always C p (.revertReason m)
  /-- `require(c, s);` of a bytes literal. -/
  requireReason : ∀ c m, m.bytesLit?.isSome = true → Always C p (.requireReason c m)
  /-- `require(c, s);` of any other reason; the passes may still leave a literal. -/
  requireReasonComputed : ∀ c m, m.bytesLit?.isSome = false → Always C p (.requireReason c m)
  /-- The rethrow of raw revert data. -/
  revertRaw : ∀ d, Always C p (.revertRaw d)
  /-- `revert E(args);` -/
  revertErr : ∀ e args, Always C p (.revertErr e args)
  /-- `require(c, E(args));` -/
  requireErr : ∀ c e args, Always C p (.requireErr c e args)
  /-- `{ ss }` -/
  block : ∀ ss, Always C p (.block ss)
  /-- `unchecked { ss }` -/
  unchecked : ∀ ss, Always C p (.unchecked ss)
  /-- `checked { ss }`, `ignoringOverflow { ss }` -/
  checked : ∀ o ss, Always C p (.checked o ss)
  /-- `try e.g(args) returns (rets) { ok } catch …` -/
  tryCall : ∀ e g args rets ok err code pnc other,
    Always C p (.tryCall e g args rets ok err code pnc other)
  /-- `x = r.send(a);` and its declaration. -/
  send : ∀ T x r a, Always C p (.send T x r a false)
  /-- `(x, ) = r.call{value: a}("");` and its declaration, which forward all the gas. -/
  sendAllGas : ∀ T x r a, Always C p (.send T x r a true)
  /-- `(T x, …) = e;` -/
  tupleDecl : ∀ vs e, (∀ view rest, e ≠ .call "#sliceDecode" (view :: rest)) →
    Always C p (.tupleDecl vs e)
  /-- `(T x, …)` decoded from a calldata slice, which production treats before every pass. -/
  tupleDeclSlice : ∀ vs view rest,
    Always C p (.tupleDecl vs (.call "#sliceDecode" (view :: rest)))
  /-- `(l, …) = e;` -/
  tupleAssign : ∀ ls e, (∀ view rest, e ≠ .call "#sliceDecode" (view :: rest)) →
    Always C p (.tupleAssign ls e)
  /-- `(l, …)` decoded from a calldata slice, which production treats before every pass. -/
  tupleAssignSlice : ∀ ls view rest,
    Always C p (.tupleAssign ls (.call "#sliceDecode" (view :: rest)))
  /-- `while`, `for` and `do … while`. -/
  loop : ∀ s, sourceLoop s = true → Always C p s
  /-- A loop as `lowerLoops` leaves it. -/
  loweredLoop : ∀ a c ss, Always C p (.loop a c ss)
end Families

variable [FreshNames] {C : Contract} {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))] {p : Call → ElabScope → α}

/-- No field asks for more than the conclusion of `selected`: each is an instance of it. -/
theorem StatementFamilies.of_selected (h : StmtSelectedDecreases C p) : StatementFamilies C p := by
  have all (s) : Always C p s := h s
  constructor <;> intros <;> with_reducible first | exact all _ | exact all _ _ _ _

/-! ### The fields that ask nothing of the potential -/

/-- A certificate whose sites satisfy every predicate has no site to pay for. -/
private theorem silent {s : RawStmt} (h : ∀ B sc st memo, StmtDecreases.Below C
    (knotWith (ElabV3.weightedRank C p) C) B (fun K => knotF C K (.stmt s)) sc st memo) :
    Always C p s := fun sc st memo =>
  h (fun site => WellFoundedRelation.rel (ElabV3.weightedRank C p site.entry site.scope)
    (ElabV3.weightedRank C p (.stmt s) sc)) sc st memo

/-- Statements without an expression or a block hand nothing to the knot. -/
theorem inertStmt (s : RawStmt) (h : inert s = true) : Always C p s :=
  silent fun _ => StmtDecreases.inert_below s h

/-- `return e;` reaches production only outside a function's body, where it is refused. -/
theorem returned (e : RawExpr) : Always C p (.ret (some e)) :=
  silent fun _ => StmtDecreases.ret_below e

/-- `T x;` hands nothing to the knot. -/
theorem decl (T : RawTy) (x : String) : Always C p (.decl T x none) :=
  silent fun _ => StmtDecreases.decl_below T x

/-- `T storage x;` hands nothing to the knot. -/
theorem declStorage (T : RawTy) (x : String) : Always C p (.declStorage T x none) :=
  silent fun _ => StmtDecreases.declStorage_below T x

/-- `T memory x;` hands nothing to the knot. -/
theorem declMemory (T : RawTy) (x : String) : Always C p (.declMemory T x none) :=
  silent fun _ => StmtDecreases.declMemory_below T x

section Literal
variable (C)

omit [FreshNames] in
private theorem nums {F : RawExpr → Except String RawExpr}
    (num : ∀ n, F (.num n) = .ok (.num n))
    (bs : List Nat) : (bs.map RawExpr.num).mapM F = .ok (bs.map .num) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.map_cons, List.mapM_cons, num, ih]; rfl

omit [FreshNames] in
private theorem ordered (funs : List (Name × FunDecl)) (bs : List Nat) :
    (RawExpr.bytesLit bs).orderNamed funs = .ok (.bytesLit bs) := by
  obtain ⟨n, fuel⟩ : ∃ n, RawExpr.mapMSlack + (RawExpr.bytesLit bs).fuel = n + 1 + 1 :=
    ⟨_, (Nat.sub_add_cancel (m := 2) (by unfold RawExpr.mapMSlack; omega)).symm⟩
  unfold RawExpr.orderNamed RawExpr.mapM
  rw [fuel, RawExpr.mapMFuel_succ]
  have node : ModOp.ofName? bytesLitName = none := by decide
  simp only [RawExpr.bytesLit, node, ite_self]
  change ((bs.map RawExpr.num).mapM (RawExpr.mapMFuel _ (n + 1)) >>=
    fun as => pure (RawExpr.call bytesLitName as) : Except String RawExpr) = _
  rw [nums (F := RawExpr.mapMFuel _ (n + 1)) fun _ => rfl]; rfl

private theorem fn (Γ : ECtx) (bs : List Nat) :
    fnPure C Γ (.bytesLit bs) = .ok (.bytesLit bs) := by
  cases bs with
  | nil => exact fnPure_call_nil C Γ _
  | cons b bs =>
    rw [RawExpr.bytesLit, List.map_cons, fnPure_call_cons C Γ _ _ _ (by decide)
      (by rw [show encodeBuiltin bytesLitName = false by decide]; simp) (by decide), (fnPure_other C Γ).1,
      nums (fnPure_other C Γ).1]
    rfl

private theorem typed (Γ : ECtx) (w : Option Nat) (n : Nat) :
    toBytesAt? C Γ w (.num n) (.num n) = .ok (.num n) := by
  cases w <;> simp only [toBytesAt?, toBytesAt, RawExpr.bytesLit?, (bytesOf?_other C Γ).1] <;> rfl

omit [FreshNames] in
private theorem retyped {β : Type} {g : (β × RawExpr) × RawExpr → Except String RawExpr}
    (h : ∀ d n, g ((d, .num n), .num n) = .ok (.num n)) (ds : List β) (bs : List Nat)
    (len : ds.length = bs.length) :
    ((ds.zip (bs.map RawExpr.num)).zip (bs.map RawExpr.num)).mapM g = .ok (bs.map .num) := by
  induction ds generalizing bs with
  | nil => cases bs with | nil => rfl | cons => cases len
  | cons d ds ih => cases bs with
    | nil => cases len
    | cons b bs =>
      simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, h, ih bs (Nat.succ.inj len)]
      rfl

private theorem bytes (Γ : ECtx) (bs : List Nat) :
    bytesPure C Γ (.bytesLit bs) = .ok (.bytesLit bs) := by
  have width : bytesTy? bytesLitName = none := by
    unfold bytesTy? bytesLitName
    rw [show "#bytes".startsWith "bytes" = false from
      (Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit "#bytes".data "bytes").trans
        (by decide)]; rfl
  rw [RawExpr.bytesLit, bytesPure_call C Γ _ _ (by decide), nums (bytesPure_other C Γ).1]
  simp only [show bytesLitName.startsWith "#bytesPrefix" = false by decide,
    show (bytesLitName == "string.concat") = false by decide,
    show (bytesLitName == "bytes.concat") = false by decide,
    show (bytesLitName == "erc7201") = false by decide,
    width, show dynBytesTy bytesLitName = false by decide,
    show encodeBuiltin bytesLitName = false by decide, Bool.false_and, Bool.false_eq_true, if_false]
  cases lookupBy bytesLitName C.funs with
  | none => rfl
  | some d =>
    by_cases len : d.params.length = bs.length
    · have same := retyped (g := fun x => toBytesAt? C Γ (lookupBy (x.1.1.1 ++ "#bytes") d.widths)
        x.1.2 x.2) (fun _ _ => typed C Γ _ _) _ _ len
      simp only [len, List.length_map, bne_self_eq_false, Bool.false_eq_true, if_false,
        bind_pure_comp, pure_bind]
      change (RawExpr.call bytesLitName <$> List.mapM _ _ : Except String RawExpr) = _
      rw [same]; rfl
    · simp only [List.length_map, bne_iff_ne, ne_eq, len, not_false_eq_true, if_true]; rfl

private theorem narrow (unc : Bool) (Γ : ECtx) (bs : List Nat) :
    narrowPure C unc Γ (.bytesLit bs) = .ok (.bytesLit bs) := by
  rw [RawExpr.bytesLit, narrowPure_call, nums (narrowPure_other C unc Γ).1]; rfl

/-- The passes keep a literal reason. -/
private theorem kept {sc : ElabScope} {Γ : ECtx} {m m' : RawExpr} (h : m.bytesLit?.isSome = true)
    (prep : Prepared C sc Γ (.revertReason m) (.revertReason m')) : m'.bytesLit?.isSome = true := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp h
  cases bytesLit_shape m bs hbs
  obtain ⟨s₁, s₂, s₃, one, two, three, four⟩ := prep
  simp only [RawStmt.mapExprsM, ordered] at one; cases one
  simp only [RawStmt.mapExprsM, fn] at two; cases two
  simp only [bytesStmt, RawStmt.mapExprsM, bytes] at three; cases three
  simp only [RawStmt.mapExprsM, narrow] at four; cases four
  exact h

end Literal

/-- `revert(s);` of a bytes literal hands nothing to the knot. -/
theorem revertReason (m : RawExpr) (h : m.bytesLit?.isSome = true) : Always C p (.revertReason m) :=
  silent fun _ sc st memo => StmtDecreases.revertReason_below m sc st memo fun _ prep => kept C h prep

/-! ### The case split -/

/-- Call statements, split by callee and, at `push`, by receiver and argument count. -/
theorem call (fam : StatementFamilies C p) (f : RawExpr) (args : List RawExpr) :
    Always C p (.call f args) := by
  by_cases named : ∃ g, f = .name g
  · obtain ⟨g, rfl⟩ := named; exact fam.callName g args
  by_cases member : ∃ b m, f = .field b m
  · obtain ⟨b, m, rfl⟩ := member
    by_cases isPush : m = "push"
    · subst isPush
      match args with
      | [] => exact fam.pushEmpty b
      | a :: a' :: args => exact fam.pushMany b a a' args
      | [a] =>
        by_cases receiver : ∃ g as, b = .call g as
        · obtain ⟨g, as, rfl⟩ := receiver; exact fam.receiverPush g as a
        · exact fam.pushValue b a fun g as same => receiver ⟨g, as, same⟩
    by_cases isPop : m = "pop"
    · subst isPop; exact fam.pop b args
    by_cases isTransfer : m = "transfer"
    · subst isTransfer; exact fam.transfer b args
    exact fam.callMember b m args isPush isPop isTransfer
  exact fam.callValue f args (fun g same => named ⟨g, same⟩) fun b m same => member ⟨b, m, same⟩

/-- **The Stmt arm's assumption, by cases on the statement**, from one hypothesis per statement
family, for a potential in any well-founded order. -/
theorem selected (fam : StatementFamilies C p) : StmtSelectedDecreases C p := by
  intro s
  show Always C p s
  cases s with
  | assign l r => exact fam.assign l r
  | decl T x e => cases e with
    | none => exact fam.decl T x
    | some e => exact fam.declInit T x e
  | declStorage T x e => cases e with
    | none => exact fam.declStorage T x
    | some e => exact fam.declStorageInit T x e
  | declMemory T x e => cases e with
    | none => exact fam.declMemory T x
    | some e =>
      by_cases slice : T = .named "#sliceBase"
      · subst slice; exact fam.sliceBase x e
      · exact fam.declMemoryInit T x e slice
  | delete e => exact fam.delete e
  | opAssign op l r =>
    cases compound : op.hasCompoundAssign with
    | true => exact fam.opAssign op l r compound
    | false => exact fam.opAssignOther op l r compound
  | incDec op e => exact fam.incDec op e
  | pushOpAssign op b r => exact fam.pushOpAssign op b r
  | pushIncDec op b => exact fam.pushIncDec op b
  | call f args => exact call fam f args
  | assignIncDec x op e => exact fam.assignIncDec x op e
  | assignPush l b => exact fam.assignPush l b
  | declStoragePush T x b => exact fam.declStoragePush T x b
  | declPush T x b => exact fam.declPush T x b
  | ite c t e => exact fam.conditional c t e
  | require c => exact fam.require c
  | assert c => exact fam.assert c
  | revert => exact fam.inertStmt _ rfl
  | revertMsg m => exact fam.inertStmt _ rfl
  | requireMsg c m => exact fam.requireMsg c m
  | revertReason m =>
    cases lit : m.bytesLit?.isSome with
    | true => exact fam.revertReason m lit
    | false => exact fam.revertReasonComputed m lit
  | requireReason c m =>
    cases lit : m.bytesLit?.isSome with
    | true => exact fam.requireReason c m lit
    | false => exact fam.requireReasonComputed c m lit
  | revertRaw d => exact fam.revertRaw d
  | revertErr e args => exact fam.revertErr e args
  | requireErr c e args => exact fam.requireErr c e args
  | assumeFalse => exact fam.inertStmt _ rfl
  | ret e => cases e with
    | none => exact fam.inertStmt _ rfl
    | some e => exact fam.returned e
  | eval args => exact fam.discarded args
  | unchecked ss => exact fam.unchecked ss
  | checked o ss => exact fam.checked o ss
  | tryCall e g args rets ok err code pnc other =>
    exact fam.tryCall e g args rets ok err code pnc other
  | send T x r a full => cases full with
    | false => exact fam.send T x r a
    | true => exact fam.sendAllGas T x r a
  | tupleDecl vs e =>
    by_cases slice : ∃ view more, e = .call "#sliceDecode" (view :: more)
    · obtain ⟨view, more, rfl⟩ := slice; exact fam.tupleDeclSlice vs view more
    · exact fam.tupleDecl vs e fun view more same => slice ⟨view, more, same⟩
  | tupleAssign ls e =>
    by_cases slice : ∃ view more, e = .call "#sliceDecode" (view :: more)
    · obtain ⟨view, more, rfl⟩ := slice; exact fam.tupleAssignSlice ls view more
    · exact fam.tupleAssign ls e fun view more same => slice ⟨view, more, same⟩
  | block ss => exact fam.block ss
  | whileLoop a c ss => exact fam.loop _ rfl
  | forLoop a i c u ss => exact fam.loop _ rfl
  | doWhile a ss c => exact fam.loop _ rfl
  | brk => exact fam.inertStmt _ rfl
  | cont => exact fam.inertStmt _ rfl
  | loop a c ss => exact fam.loweredLoop a c ss
  | hole => exact fam.inertStmt _ rfl

/-- `selected` at a potential in `Nat × Nat`, whose order is the lexicographic one. -/
example (p : Call → ElabScope → Nat × Nat) (fam : StatementFamilies C p) :
    (∀ a b : Nat × Nat, WellFoundedRelation.rel a b ↔ Prod.Lex (· < ·) (· < ·) a b) ∧
      StmtSelectedDecreases C p :=
  ⟨fun _ _ => .rfl, selected fam⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementCasesV2.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms selected

end Solidity.ElabKnotLaws.RankClosed.StatementCasesV2
