import Solidity.Syntax.Elab.UncheckedQuotRemProducerV2.WideningCaptureLaws

/-! Widening assignment hoisting and preprocessing. Public receipts remain to be integrated. -/
namespace Solidity.UncheckedQuotRemProducerV2
variable (C : Contract) [FreshNames]

theorem hoistAssign_widening_tree_run (stmt : RawStmt → ElabM (SProg C))
    (Γ : ECtx) (d a b : String) (n k : Nat) (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256) (narrow : n < 256)
    (ha : Semantics.lookupBy a Γ = some (.val .int n))
    (hb : Semantics.lookupBy b Γ = some (.val .int n))
    (ia ib : Idx Γ.toNCtx.ctx (.val .int))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib)
    (sc : ElabScope) (memo : CallMemo) :
    let ltr := C.evalOrder.binaryLeftToRight
    let first := if ltr then ia else ib
    let last := if ltr then ib else ia
    let lastName := if ltr then b else a
    let x := toString (Var.fresh "se" k)
    let y := toString (Var.fresh "se" (k + 1))
    let z := toString (Var.fresh "se" (k + 2))
    let after1 : ECtx := (x, .val .int 256) :: Γ
    let after2 : ECtx := (y, .val .int 256) :: after1
    let chosen : Idx after1.toNCtx.ctx (.val .int) :=
      if Var.ofName x = Var.ofName lastName then .here else .there last
    let half : Val C after2.toNCtx.ctx .uint := .simple (.lit ((2 ^ (n-1) : Nat) : Int)
      (PrimTy.inRange_uint_of_lt (Nat.pow_lt_pow_right (by decide) (by omega : n-1 < 256))))
    let modulus : Val C after2.toNCtx.ctx .uint := .simple (.lit ((2 ^ n : Nat) : Int)
      (PrimTy.inRange_uint_of_lt (Nat.pow_lt_pow_right (by decide) narrow)))
    let value : Val C after2.toNCtx.ctx .int := .unop .toInt rfl rfl (.binop .subW rfl rfl
      (.binop .mod rfl rfl (.binop .addW rfl rfl
        (.unop .toUint rfl rfl (.binop .div rfl rfl
          (.simple (.local (if ltr then .there .here else .here)))
          (.simple (.local (if ltr then .here else .there .here)))))
        half) modulus) half)
    hoistAssignWith C (hoist C stmt) (.name d) (.call (tyName .int n)
      [.binop .div (.call "int" [.name a]) (.call "int" [.name b])]) sc (Γ, k) memo =
      (match Semantics.lookupBy "int" C.enums with
      | some _ => .error "a int where a uint is expected"
      | none => do
        checkFresh C Γ x
        checkFresh C after1 y
        match Semantics.lookupBy (tyName .int n) C.enums with
        | some _ => .error "a int where a uint is expected"
        | none => do
          checkFresh C after2 z
          pure ((([SStmt.of Γ.toNCtx (.declLocal .int (.fresh "se" k)
              (some (.simple (.local first)))),
            SStmt.of after1.toNCtx (.declLocal .int (.fresh "se" (k + 1))
              (some (.simple (.local chosen)))),
            SStmt.of after2.toNCtx (.declLocal .int (.fresh "se" (k + 2)) (some value))],
            .assign (.name d) (.name z)), ((z, .val .int n) :: after2, k + 3)), memo)) := by
  dsimp only
  have tree := hoist_widening_tree_run C stmt Γ a b n k valid narrow
    ha hb ia ib hta hia htb hib sc memo
  dsimp only at tree
  have fail {err : String} (h : hoist C stmt (.call (tyName .int n)
      [.binop .div (.call "int" [.name a]) (.call "int" [.name b])]) sc (Γ, k) memo = .error err) :
      hoistAssignWith C (hoist C stmt) (.name d) (.call (tyName .int n)
        [.binop .div (.call "int" [.name a]) (.call "int" [.name b])]) sc (Γ, k) memo = .error err := by
    apply hoistAssign_rhs_error C stmt d _ sc (Γ, k) memo err
    simpa only [hoistTop_call] using h
  cases enums : Semantics.lookupBy "int" C.enums with
  | some members =>
    simp only [enums] at tree ⊢
    exact fail tree
  | none =>
    simp only [enums] at tree ⊢
    cases fresh1 : checkFresh C Γ (toString (Var.fresh "se" k)) with
    | error err =>
      simp only [fresh1, bind, Except.bind] at tree ⊢
      exact fail tree
    | ok unit1 =>
      cases unit1
      simp only [fresh1, bind, Except.bind] at tree ⊢
      cases fresh2 : checkFresh C ((toString (Var.fresh "se" k), .val .int 256) :: Γ)
          (toString (Var.fresh "se" (k + 1))) with
      | error err =>
        simp only [fresh2, bind, Except.bind] at tree ⊢
        exact fail tree
      | ok unit2 =>
        cases unit2
        simp only [fresh2, bind, Except.bind] at tree ⊢
        cases outer : Semantics.lookupBy (tyName .int n) C.enums with
        | some members =>
          simp only [outer] at tree ⊢
          exact fail tree
        | none =>
          simp only [outer] at tree ⊢
          cases fresh3 : checkFresh C
            ((toString (Var.fresh "se" (k + 1)), .val .int 256) ::
              (toString (Var.fresh "se" k), .val .int 256) :: Γ)
            (toString (Var.fresh "se" (k + 2))) with
          | error err =>
            simp only [fresh3, bind, Except.bind] at tree ⊢
            exact fail tree
          | ok unit3 =>
            cases unit3
            simp only [fresh3, bind, Except.bind, pure, Except.pure] at tree ⊢
            exact hoistAssign_capture_result C stmt d (tyName .int n) _ _ _
              .int n (k + 2) (k + 3) sc (Γ, k) memo memo tree
/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistAssign_widening_tree_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hoistAssign_widening_tree_run

theorem hoistStmt_widening_tree_run (stmt : RawStmt → ElabM (SProg C))
    (Γ : ECtx) (d a b : String) (n k : Nat) (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256) (narrow : n < 256)
    (ha : Semantics.lookupBy a Γ = some (.val .int n))
    (hb : Semantics.lookupBy b Γ = some (.val .int n))
    (ia ib : Idx Γ.toNCtx.ctx (.val .int))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib)
    (id : Idx Γ.toNCtx.ctx (.val .int))
    (htd : Γ.toNCtx.lookupTy (Var.ofName d) = some (.val .int))
    (hid : Γ.toNCtx.idx (Var.ofName d) (.val .int) = .ok id)
    (sc : ElabScope) (memo : CallMemo) :
    let ltr := C.evalOrder.binaryLeftToRight
    let first := if ltr then ia else ib
    let last := if ltr then ib else ia
    let lastName := if ltr then b else a
    let x := toString (Var.fresh "se" k)
    let y := toString (Var.fresh "se" (k + 1))
    let z := toString (Var.fresh "se" (k + 2))
    let after1 : ECtx := (x, .val .int 256) :: Γ
    let after2 : ECtx := (y, .val .int 256) :: after1
    let chosen : Idx after1.toNCtx.ctx (.val .int) :=
      if Var.ofName x = Var.ofName lastName then .here else .there last
    let half : Val C after2.toNCtx.ctx .uint := .simple (.lit ((2 ^ (n-1) : Nat) : Int)
      (PrimTy.inRange_uint_of_lt (Nat.pow_lt_pow_right (by decide) (by omega : n-1 < 256))))
    let modulus : Val C after2.toNCtx.ctx .uint := .simple (.lit ((2 ^ n : Nat) : Int)
      (PrimTy.inRange_uint_of_lt (Nat.pow_lt_pow_right (by decide) narrow)))
    let value : Val C after2.toNCtx.ctx .int := .unop .toInt rfl rfl (.binop .subW rfl rfl
      (.binop .mod rfl rfl (.binop .addW rfl rfl
        (.unop .toUint rfl rfl (.binop .div rfl rfl
          (.simple (.local (if ltr then .there .here else .here)))
          (.simple (.local (if ltr then .here else .there .here)))))
        half) modulus) half)
    (callbackRecord C (hoist C stmt) stmt).hoistStmt
      (.assign (.name d) (.call (tyName .int n)
        [.binop .div (.call "int" [.name a]) (.call "int" [.name b])])) sc (Γ, k) memo =
      (match Semantics.lookupBy "int" C.enums with
      | some _ => .error "a int where a uint is expected"
      | none => do
        checkFresh C Γ x
        checkFresh C after1 y
        match Semantics.lookupBy (tyName .int n) C.enums with
        | some _ => .error "a int where a uint is expected"
        | none => do
          checkFresh C after2 z
          pure ((([SStmt.of Γ.toNCtx (.declLocal .int (.fresh "se" k)
              (some (.simple (.local first)))),
            SStmt.of after1.toNCtx (.declLocal .int (.fresh "se" (k + 1))
              (some (.simple (.local chosen)))),
            SStmt.of after2.toNCtx (.declLocal .int (.fresh "se" (k + 2)) (some value))],
            .assign (.name d) (.name z)), ((z, .val .int n) :: after2, k + 3)), memo)) := by
  dsimp only
  rw [callback_assignment_run C stmt d (tyName .int n) _ Γ k .int id
    (name_synth C Γ.toNCtx d .int id htd hid)
    (by rw [signed_cast_type n valid]; rfl) sc memo]
  exact hoistAssign_widening_tree_run C stmt Γ d a b n k valid narrow
    ha hb ia ib hta hia htb hib sc memo
/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistStmt_widening_tree_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hoistStmt_widening_tree_run

/-- Named scalar assignments contain no named-call arguments to reorder. -/
theorem orderNamed_named_assignment (fs : List (Name × FunDecl))
    (d a b : String) (op : BinOp) :
    (RawStmt.assign (.name d) (.binop op (.name a) (.name b))).mapExprsM
      (RawExpr.orderNamed fs) = .ok (.assign (.name d) (.binop op (.name a) (.name b))) := by
  have fuel (e : RawExpr) : ∃ q, RawExpr.mapMSlack + e.fuel = (q + 1) + 1 := by
    refine ⟨RawExpr.mapMSlack + e.fuel - 2, ?_⟩
    unfold RawExpr.mapMSlack
    omega
  have on (fs : List (Name × FunDecl)) (x : String) :
      RawExpr.orderNamed fs (.name x) = .ok (.name x) := by
    unfold RawExpr.orderNamed RawExpr.mapM
    obtain ⟨q, hq⟩ := fuel (.name x)
    rw [hq]; rfl
  have ob (fs : List (Name × FunDecl)) (op : BinOp) :
      RawExpr.orderNamed fs (.binop op (.name a) (.name b)) =
        .ok (.binop op (.name a) (.name b)) := by
    unfold RawExpr.orderNamed RawExpr.mapM
    obtain ⟨q, hq⟩ := fuel (.binop op (.name a) (.name b))
    rw [hq]; rfl
  simp only [RawStmt.mapExprsM, on, ob]
  rfl
/-- info: 'Solidity.UncheckedQuotRemProducerV2.orderNamed_named_assignment' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms orderNamed_named_assignment

theorem preprocess_int_div_widening (rc : ElabRec C) (Γ : ECtx) (d a b : String)
    (n k : Nat) (narrow : n < 256) (sc : ElabScope) (memo : CallMemo)
    (unc : sc.unchecked = true)
    (hd : Semantics.lookupBy d Γ = some (.val .int n))
    (ha : Semantics.lookupBy a Γ = some (.val .int n))
    (hb : Semantics.lookupBy b Γ = some (.val .int n)) :
    elabStmtPWith C rc (.assign (.name d) (.binop .div (.name a) (.name b))) sc (Γ, k) memo =
      (do
        let (P, s) ← rc.hoistStmt (.assign (.name d) (.call (tyName .int n)
          [.binop .div (.call "int" [.name a]) (.call "int" [.name b])]))
        let Γ' ← ctx
        match s with
        | .declStorage T _ (some e) | .declMemory T _ (some e) =>
          ElabM.lift (shapeCheck C Γ' (← ElabM.lift (elabTyW C T)).2 e)
        | .assign l r =>
          if (widthPath? C Γ' l).any (fun (entry : List (String × Nat) × String × Ty) => entry.2.2 matches .ref _) then
            match synth C Γ'.toNCtx l with
            | .ok (.path (.ref _) (.loc _)) => ElabM.lift (storageCopyShape C Γ' (placeShape C Γ' l) r)
            | _ => ElabM.lift (shapeCheck C Γ' (placeShape C Γ' l) r)
        | _ => pure ()
        let Q ← rc.elabStmt1 s
        match s with
        | .declStorage T x _ | .declMemory T x _ | .declStoragePush T x _ =>
          declareShape x (← ElabM.lift (elabTyW C T)).2
        | _ => pure ()
        pure (P ++ Q)) sc (Γ, k) memo := by
  let raw := RawStmt.assign (.name d)
    (.binop .div (.name a) (.name b))
  have ordered (fs : List (Name × FunDecl)) : raw.mapExprsM (RawExpr.orderNamed fs) = .ok raw :=
    orderNamed_named_assignment fs d a b .div
  have functions : raw.mapExprsM (fnPure C Γ) = .ok raw := by
    simp [raw, RawStmt.mapExprsM, fnPure_binop, fnPure_other]
    rfl
  have bd : bytesOf? C Γ (.name d) = none := by
    simp [bytesOf?_name, hd, localBytes?, LocalTy.shape, Semantics.lookupBy]
  have bytes : bytesStmt C Γ raw = .ok raw := by
    simp [bytesStmt, raw, RawStmt.mapExprsM, bytesPure_binop,
      bytesPure_other, bd, toBytesAt?]; rfl
  let widened := RawStmt.assign (.name d) (.call (tyName .int n)
    [.binop .div (.call "int" [.name a]) (.call "int" [.name b])])
  have narrowed : raw.mapExprsM (narrowPure C sc.unchecked Γ) = .ok widened := by
    have hn := narrow_int_quotrem C true false Γ a b n ha hb
    simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, narrow] at hn
    simp only [raw, widened, RawStmt.mapExprsM, unc, narrowPure_other, hn, pure_bind]
    rfl
  have wp (x : String) (hx : Semantics.lookupBy x Γ = some (.val .int n)) :
      widthPath? C Γ (.name x) = none := by simp [widthPath?, hx]
  have wd := wp d hd
  have ua : narrowWhole C Γ (.name a) = false := by simp [narrowWhole, placeShape, wp a ha]
  have ub : narrowWhole C Γ (.name b) = false := by simp [narrowWhole, placeShape, wp b hb]
  have ud : narrowWhole C Γ (.name d) = false := by simp [narrowWhole, placeShape, wd]
  have read_run {α : Type} (f : ElabScope → ElabM α) :
      ((read : ElabM ElabScope) >>= f) sc (Γ, k) memo = f sc sc (Γ, k) memo := rfl
  have ctx_run {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) sc (Γ, k) memo = f Γ sc (Γ, k) memo := rfl
  have lift_ok {α : Type} (x : α) : ElabM.lift (.ok x) = (pure x : ElabM α) := rfl
  change elabStmtPWith C rc raw sc (Γ, k) memo = _
  unfold elabStmtPWith
  simp only [raw, pure_bind, Bool.false_eq_true, ↓reduceIte]
  dsimp only [raw] at ordered functions bytes narrowed
  simp only [read_run, ordered, lift_ok, pure_bind]
  simp only [read_run, ctx_run, pure_bind, functions, bytes, lift_ok, ite_self]
  simp only [Bool.false_eq_true, ↓reduceIte, ctx_run, wd, Option.any]
  simp only [RawStmt.exprs, List.map_cons, List.map_nil, List.forIn_cons,
    List.forIn_nil, Bool.false_eq_true, ↓reduceIte, narrowWholeUse?_name,
    narrowWholeUse?_binop, ud, ua, ub, Option.orElse, pure_bind,
    read_run, ctx_run, narrowed, lift_ok, bind_pure_comp]
  rfl
/-- info: 'Solidity.UncheckedQuotRemProducerV2.preprocess_int_div_widening' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms preprocess_int_div_widening
end Solidity.UncheckedQuotRemProducerV2

namespace Solidity.UncheckedQuotRemProducerV2
variable (C : Contract)
/-- Three actual successful capture checks retain the destination's raw type. -/
theorem lookup_after_three_fresh (Γ : ECtx) (d x y z : String)
    (old tx ty tz : LocalTy) (hd : Semantics.lookupBy d Γ = some old)
    (fx : checkFresh C Γ x = .ok ())
    (fy : checkFresh C ((x, tx) :: Γ) y = .ok ())
    (fz : checkFresh C ((y, ty) :: (x, tx) :: Γ) z = .ok ()) :
    Semantics.lookupBy d ((z, tz) :: (y, ty) :: (x, tx) :: Γ) = some old := by
  exact lookup_after_fresh C _ z d tz old
    (lookup_after_fresh C _ y d ty old
      (lookup_after_fresh C Γ x d tx old hd fx) fy) fz
variable [FreshNames]
/-- A scalar destination still has no reference-width path after those captures. -/
theorem widthPath_after_three_fresh (Γ : ECtx) (d x y z : String)
    (p : PrimTy) (n : Nat) (rows : List (String × Nat)) (tx ty tz : LocalTy)
    (hd : Semantics.lookupBy d Γ = some (.val p n rows))
    (fx : checkFresh C Γ x = .ok ())
    (fy : checkFresh C ((x, tx) :: Γ) y = .ok ())
    (fz : checkFresh C ((y, ty) :: (x, tx) :: Γ) z = .ok ()) :
    widthPath? C ((z, tz) :: (y, ty) :: (x, tx) :: Γ) (.name d) = none := by
  have preserved := lookup_after_three_fresh C Γ d x y z _ tx ty tz hd fx fy fz
  simp only [widthPath?, preserved]
/-- Width erasure does not erase the actual parsed-collision choice of typed slot. -/
theorem int_capture_idx_width (Γ : ECtx) (capture d : String) (n : Nat) :
    (ECtx.toNCtx ((capture, LocalTy.val .int n) :: Γ)).idx (Var.ofName d) (.val .int) =
      if Var.ofName capture = Var.ofName d then .ok .here
      else (Γ.toNCtx.idx (Var.ofName d) (.val .int)).map Idx.there := by
  exact int_capture_idx Γ capture d
/-- Actual destination slot after three signed captures, including every parsed collision. -/
theorem int_three_capture_idx (Γ : ECtx) (d x y z : String) (nx ny nz : Nat)
    (id : Idx Γ.toNCtx.ctx (.val .int))
    (hid : Γ.toNCtx.idx (Var.ofName d) (.val .int) = .ok id) :
    let after : ECtx := (z, .val .int nz) :: (y, .val .int ny) :: (x, .val .int nx) :: Γ
    let chosen : Idx after.toNCtx.ctx (.val .int) :=
      if Var.ofName z = Var.ofName d then .here
      else if Var.ofName y = Var.ofName d then .there .here
      else if Var.ofName x = Var.ofName d then .there (.there .here)
      else .there (.there (.there id))
    after.toNCtx.idx (Var.ofName d) (.val .int) = .ok chosen := by
  dsimp only
  simp only [int_capture_idx_width, hid]
  by_cases hz : Var.ofName z = Var.ofName d <;>
    by_cases hy : Var.ofName y = Var.ofName d <;>
      by_cases hx : Var.ofName x = Var.ofName d <;> simp only [hz, hy, hx, ↓reduceIte] <;> rfl
/-- Signed type lookup survives even when a parsed collision selects a new signed capture. -/
theorem int_three_capture_type (Γ : ECtx) (d x y z : String) (nx ny nz : Nat)
    (htd : Γ.toNCtx.lookupTy (Var.ofName d) = some (.val .int)) :
    (ECtx.toNCtx ((z, .val .int nz) :: (y, .val .int ny) :: (x, .val .int nx) :: Γ)).lookupTy
      (Var.ofName d) = some (.val .int) := by
  change (if Var.ofName z = Var.ofName d then some (LTy.val .int)
    else if Var.ofName y = Var.ofName d then some (LTy.val .int)
    else if Var.ofName x = Var.ofName d then some (LTy.val .int)
    else Γ.toNCtx.lookupTy (Var.ofName d)) = _
  simp only [htd, ite_self]
/-- info: 'Solidity.UncheckedQuotRemProducerV2.lookup_after_three_fresh' depends on axioms: [propext] -/
#guard_msgs in
#print axioms lookup_after_three_fresh
/-- info: 'Solidity.UncheckedQuotRemProducerV2.widthPath_after_three_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms widthPath_after_three_fresh
/-- info: 'Solidity.UncheckedQuotRemProducerV2.int_capture_idx_width' depends on axioms: [propext] -/
#guard_msgs in
#print axioms int_capture_idx_width
/-- info: 'Solidity.UncheckedQuotRemProducerV2.int_three_capture_idx' depends on axioms: [propext] -/
#guard_msgs in
#print axioms int_three_capture_idx
/-- info: 'Solidity.UncheckedQuotRemProducerV2.int_three_capture_type' depends on axioms: [propext] -/
#guard_msgs in
#print axioms int_three_capture_type
end Solidity.UncheckedQuotRemProducerV2

namespace Solidity.UncheckedQuotRemProducerV2
variable (C : Contract) [FreshNames]
/-- Equal raw scalar widths make the actual named assignment postlude empty. -/
theorem narrowPost_name (Γ : ECtx) (d r : String) (p : PrimTy) (n k : Nat)
    (rd rr : List (String × Nat))
    (hd : Semantics.lookupBy d Γ = some (.val p n rd))
    (hr : Semantics.lookupBy r Γ = some (.val p n rr)) (sc : ElabScope) (memo : CallMemo) :
    narrowPost C (.name d) (.name r) sc (Γ, k) memo = .ok (([], (Γ, k)), memo) := by
  have tr := raw_name_type C Γ r p n rr hr
  have fit : fitCheck C Γ p n (.name r) = .ok () := by
    simp [fitCheck, RawExpr.litVal?, tr, Nat.lt_irrefl]
    rfl
  have cn : checkedNarrow? C Γ (.name r) = none := rfl
  have hc {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) sc (Γ, k) memo = f Γ sc (Γ, k) memo := rfl
  unfold narrowPost
  simp only [hc, raw_name_type C Γ d p n rd hd, fit, cn, tr]
  rfl
/-- Actual final named scalar assignment arm, with complete state and coincident slots. -/
theorem name_assignment (Γ : ECtx) (d r : String) (p : PrimTy) (n k : Nat)
    (rd rr : List (String × Nat))
    (hd : Semantics.lookupBy d Γ = some (.val p n rd))
    (hr : Semantics.lookupBy r Γ = some (.val p n rr))
    (id ir : Idx Γ.toNCtx.ctx (.val p))
    (htd : Γ.toNCtx.lookupTy (Var.ofName d) = some (.val p))
    (hid : Γ.toNCtx.idx (Var.ofName d) (.val p) = .ok id)
    (htr : Γ.toNCtx.lookupTy (Var.ofName r) = some (.val p))
    (hir : Γ.toNCtx.idx (Var.ofName r) (.val p) = .ok ir)
    (rc : ElabRec C) (sc : ElabScope) (memo : CallMemo) :
    elabStmt1With C rc (.assign (.name d) (.name r)) sc (Γ, k) memo =
      .ok (([SStmt.of Γ.toNCtx (.assignLocal id (.simple (.local ir)))], (Γ, k)), memo) := by
  have run_bind {α β : Type} (x : ElabM α) (f : α → ElabM β) :
      (x >>= f) sc (Γ, k) memo =
        (do let ((v, st), m) ← x sc (Γ, k) memo; f v sc st m) := rfl
  have bind_ok {α β : Type} (x : α) (f : α → Except String β) :
      (Except.ok x >>= f) = f x := rfl
  have hg : (get : ElabM (ECtx × Nat)) sc (Γ, k) memo =
      .ok (((Γ, k), (Γ, k)), memo) := rfl
  have hp {α : Type} (x : α) :
      (pure x : ElabM α) sc (Γ, k) memo = .ok ((x, (Γ, k)), memo) := rfl
  have lift_ok {α : Type} (x : α) : ElabM.lift (.ok x) = (pure x : ElabM α) := rfl
  have post := narrowPost_name C Γ d r p n k rd rr hd hr sc memo
  have hs := name_synth C Γ.toNCtx d p id htd hid
  have hq := name_check C Γ.toNCtx r p ir htr hir
  unfold elabStmt1With
  simp only [run_bind, post, bind_ok]
  simp only [synthM, nctx, pure_bind, run_bind, hg, bind_ok, hs,
    lift_ok, hp, checkIn, hq]
  rfl

/-- info: 'Solidity.UncheckedQuotRemProducerV2.narrowPost_name' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms narrowPost_name
/-- info: 'Solidity.UncheckedQuotRemProducerV2.name_assignment' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms name_assignment
end Solidity.UncheckedQuotRemProducerV2

namespace Solidity.UncheckedQuotRemProducerV2
variable (C : Contract) [FreshNames]
/-- The actual final signed assignment after three captures, retaining all parsed aliases. -/
theorem int_assignment_after_three (Γ : ECtx) (d x y z : String) (n k : Nat)
    (rows : List (String × Nat))
    (hd : Semantics.lookupBy d Γ = some (.val .int n rows))
    (fx : checkFresh C Γ x = .ok ())
    (fy : checkFresh C ((x, .val .int 256) :: Γ) y = .ok ())
    (fz : checkFresh C ((y, .val .int 256) :: (x, .val .int 256) :: Γ) z = .ok ())
    (id : Idx Γ.toNCtx.ctx (.val .int))
    (htd : Γ.toNCtx.lookupTy (Var.ofName d) = some (.val .int))
    (hid : Γ.toNCtx.idx (Var.ofName d) (.val .int) = .ok id)
    (rc : ElabRec C) (sc : ElabScope) (memo : CallMemo) :
    let after : ECtx := (z, .val .int n) :: (y, .val .int 256) :: (x, .val .int 256) :: Γ
    let chosen : Idx after.toNCtx.ctx (.val .int) :=
      if Var.ofName z = Var.ofName d then .here
      else if Var.ofName y = Var.ofName d then .there .here
      else if Var.ofName x = Var.ofName d then .there (.there .here)
      else .there (.there (.there id))
    elabStmt1With C rc (.assign (.name d) (.name z)) sc (after, k) memo =
      .ok (([SStmt.of after.toNCtx (.assignLocal chosen (.simple (.local .here)))], (after, k)), memo) := by
  dsimp only
  apply name_assignment C
    ((z, .val .int n) :: (y, .val .int 256) :: (x, .val .int 256) :: Γ)
    d z .int n k rows []
  · exact lookup_after_three_fresh C Γ d x y z _ _ _ _ hd fx fy fz
  · simp [Semantics.lookupBy]
  · exact int_three_capture_type Γ d x y z 256 256 n htd
  · exact int_three_capture_idx Γ d x y z 256 256 n id hid
  · change (if Var.ofName z = Var.ofName z then some (LTy.val .int) else _) = _
    simp
  · change NCtx.idx ((Var.ofName z, .val .int) ::
      ECtx.toNCtx ((y, .val .int 256) :: (x, .val .int 256) :: Γ)) (Var.ofName z) (.val .int) = _
    simp [NCtx.idx, NCtx.find]
    rfl
/-- info: 'Solidity.UncheckedQuotRemProducerV2.int_assignment_after_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms int_assignment_after_three
end Solidity.UncheckedQuotRemProducerV2
namespace Solidity.UncheckedQuotRemProducerV2
variable (C : Contract)
/-- Divisor-only instrumentation of the actual narrowing initializer retains
both its operand divisor guard and its generated modulus guard, in that order. -/
theorem narrow_quotient_guards (Γ : NCtx) (x : Var)
    (ia ib : Idx Γ.ctx (.val .int)) (h m : Nat)
    (hr : PrimTy.uint.inRange (h : Int) = true)
    (mr : PrimTy.uint.inRange (m : Int) = true) :
    let half : Val C Γ.ctx .uint := .simple (.lit (h : Int) hr)
    let modulus : Val C Γ.ctx .uint := .simple (.lit (m : Int) mr)
    let v : Val C Γ.ctx .int := .unop .toInt rfl rfl (.binop .subW rfl rfl
      (.binop .mod rfl rfl (.binop .addW rfl rfl
        (.unop .toUint rfl rfl (.binop .div rfl rfl (.simple (.local ia)) (.simple (.local ib))))
        half) modulus) half)
    guardProg C [SStmt.of Γ (.declLocal .int x (some v))] =
      [SStmt.of Γ (panicStmt 0x12 (.binop .neB rfl rfl
        (.simple (.local ib)) (.simple (.lit 0 (by decide))))),
       SStmt.of Γ (panicStmt 0x12 (.binop .neB rfl rfl
        modulus (.simple (.lit 0 (by decide))))),
       SStmt.of Γ (.declLocal .int x (some v))] := by
  simp [guardProg, guardStmt, SStmt.of, Stmt.panics, Val.panics, Checked.divPG,
    Checked.pg, Checked.range, Checked.rangeI, Checked.rangeU, BinOp.isArith, BinOp.ret, UnOp.ret,
    Checked.cmpI, Checked.cmpU, Checked.litI, Checked.litU]
/-- info: 'Solidity.UncheckedQuotRemProducerV2.narrow_quotient_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms narrow_quotient_guards
end Solidity.UncheckedQuotRemProducerV2

namespace Solidity.UncheckedQuotRemProducerV2
variable (C : Contract) [FreshNames]
/-- The actual guarded widening sequence chains through all three capture contexts. -/
theorem chain_widening_sequence (Γ : NCtx) (x y z : Var) (ltr : Bool)
    (first : Idx Γ.ctx (.val .int))
    (second : Idx (.val .int :: Γ.ctx) (.val .int))
    (dest : Idx (.val .int :: .val .int :: .val .int :: Γ.ctx) (.val .int))
    (h m : Nat) (hr : PrimTy.uint.inRange (h : Int) = true)
    (mr : PrimTy.uint.inRange (m : Int) = true) :
    let Γ1 : NCtx := (x, .val .int) :: Γ
    let Γ2 : NCtx := (y, .val .int) :: Γ1
    let Γ3 : NCtx := (z, .val .int) :: Γ2
    let half : Val C Γ2.ctx .uint := .simple (.lit (h : Int) hr)
    let modulus : Val C Γ2.ctx .uint := .simple (.lit (m : Int) mr)
    let ia : Idx Γ2.ctx (.val .int) := if ltr then .there .here else .here
    let ib : Idx Γ2.ctx (.val .int) := if ltr then .here else .there .here
    let v : Val C Γ2.ctx .int := .unop .toInt rfl rfl (.binop .subW rfl rfl
      (.binop .mod rfl rfl (.binop .addW rfl rfl
        (.unop .toUint rfl rfl (.binop .div rfl rfl (.simple (.local ia)) (.simple (.local ib))))
        half) modulus) half)
    let g1 : Val C Γ2.ctx .bool := .binop .neB rfl rfl
      (.simple (.local ib)) (.simple (.lit 0 (by decide)))
    let g2 : Val C Γ2.ctx .bool := .binop .neB rfl rfl
      modulus (.simple (.lit 0 (by decide)))
    SProg.chain Γ.names Γ.ctx (guardProg C
      [SStmt.of Γ (.declLocal .int x (some (.simple (.local first)))),
       SStmt.of Γ1 (.declLocal .int y (some (.simple (.local second)))),
       SStmt.of Γ2 (.declLocal .int z (some v)),
       SStmt.of Γ3 (.assignLocal dest (.simple (.local .here)))]) =
      .ok ⟨Γ3.ctx, .cons (.declLocal .int x (some (.simple (.local first))))
        (.cons (.declLocal .int y (some (.simple (.local second))))
          (.cons (panicStmt 0x12 g1) (.cons (panicStmt 0x12 g2)
            (.cons (.declLocal .int z (some v))
              (.cons (.assignLocal dest (.simple (.local .here))) .nil)))))⟩ := by
  dsimp only
  have gd (Δ : NCtx) (name : Var) (i : Idx Δ.ctx (.val .int)) :
      guardStmt C (SStmt.of Δ (.declLocal .int name (some (.simple (.local i))))) =
        [SStmt.of Δ (.declLocal .int name (some (.simple (.local i))))] := rfl
  have ga (Δ : NCtx) (i j : Idx Δ.ctx (.val .int)) :
      guardStmt C (SStmt.of Δ (.assignLocal i (.simple (.local j)))) =
        [SStmt.of Δ (.assignLocal i (.simple (.local j)))] := rfl
  have nd {Δ : Ctx} (names : List Var) (name : Var) (v : Val C Δ .int) :
      (Stmt.declLocal .int name (some v)).outNames names = name :: names := rfl
  have na {Δ : Ctx} (names : List Var) (i j : Idx Δ (.val .int)) :
      (Stmt.assignLocal i (.simple (.local j)) : Stmt C Δ Δ).outNames names = names := rfl
  have ng {Δ : Ctx} (names : List Var) (g : Val C Δ .bool) :
      (panicStmt 0x12 g).outNames names = names := rfl
  have narrowed := narrow_quotient_guards C ((y, .val .int) :: (x, .val .int) :: Γ) z
    (if ltr then .there .here else .here) (if ltr then .here else .there .here) h m hr mr
  simp only [guardProg, List.flatMap_cons, List.flatMap_nil, List.append_nil] at narrowed ⊢
  rw [gd, gd, ga, narrowed]
  simp [SProg.chain, SStmt.place, ng, nd, na]
  rfl
/-- info: 'Solidity.UncheckedQuotRemProducerV2.chain_widening_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chain_widening_sequence
end Solidity.UncheckedQuotRemProducerV2

namespace Solidity.UncheckedQuotRemProducerV2
variable (C : Contract) [FreshNames]
/-- Placement of the actual raw capture contexts, with every parsed-alias slot retained. -/
theorem chain_widening_raw_sequence (Γ : ECtx) (d a b : String) (n k : Nat)
    (narrow : n < 256) (ia ib id : Idx Γ.toNCtx.ctx (.val .int)) :
    let ltr := C.evalOrder.binaryLeftToRight
    let first := if ltr then ia else ib
    let last := if ltr then ib else ia
    let lastName := if ltr then b else a
    let x := toString (Var.fresh "se" k)
    let y := toString (Var.fresh "se" (k + 1))
    let z := toString (Var.fresh "se" (k + 2))
    let after1 : ECtx := (x, .val .int 256) :: Γ
    let after2 : ECtx := (y, .val .int 256) :: after1
    let after3 : ECtx := (z, .val .int n) :: after2
    let dest : Idx after3.toNCtx.ctx (.val .int) :=
      if Var.ofName z = Var.ofName d then .here
      else if Var.ofName y = Var.ofName d then .there .here
      else if Var.ofName x = Var.ofName d then .there (.there .here)
      else .there (.there (.there id))
    let chosen : Idx after1.toNCtx.ctx (.val .int) :=
      if Var.ofName x = Var.ofName lastName then .here else .there last
    let half : Val C after2.toNCtx.ctx .uint := .simple (.lit ((2 ^ (n-1) : Nat) : Int)
      (PrimTy.inRange_uint_of_lt (Nat.pow_lt_pow_right (by decide) (by omega : n-1 < 256))))
    let modulus : Val C after2.toNCtx.ctx .uint := .simple (.lit ((2 ^ n : Nat) : Int)
      (PrimTy.inRange_uint_of_lt (Nat.pow_lt_pow_right (by decide) narrow)))
    let value : Val C after2.toNCtx.ctx .int := .unop .toInt rfl rfl (.binop .subW rfl rfl
      (.binop .mod rfl rfl (.binop .addW rfl rfl
        (.unop .toUint rfl rfl (.binop .div rfl rfl
          (.simple (.local (if ltr then .there .here else .here)))
          (.simple (.local (if ltr then .here else .there .here)))))
        half) modulus) half)
    let g1 : Val C after2.toNCtx.ctx .bool := .binop .neB rfl rfl
      (.simple (.local (if ltr then .here else .there .here))) (.simple (.lit 0 (by decide)))
    let g2 : Val C after2.toNCtx.ctx .bool := .binop .neB rfl rfl
      modulus (.simple (.lit 0 (by decide)))
    SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx (guardProg C
      [SStmt.of Γ.toNCtx (.declLocal .int (.fresh "se" k)
              (some (.simple (.local first)))),
            SStmt.of after1.toNCtx (.declLocal .int (.fresh "se" (k + 1))
              (some (.simple (.local chosen)))),
            SStmt.of after2.toNCtx (.declLocal .int (.fresh "se" (k + 2)) (some value)),
            SStmt.of after3.toNCtx (.assignLocal dest (.simple (.local .here)))]) =
      .ok ⟨after3.toNCtx.ctx, .cons (.declLocal .int (.fresh "se" k) (some (.simple (.local first))))
        (.cons (.declLocal .int (.fresh "se" (k+1)) (some (.simple (.local chosen))))
          (.cons (panicStmt 0x12 g1) (.cons (panicStmt 0x12 g2)
            (.cons (.declLocal .int (.fresh "se" (k+2)) (some value))
              (.cons (.assignLocal dest (.simple (.local .here))) .nil)))))⟩ := by
  dsimp only
  have parse (j : Nat) : Var.ofName (toString (Var.fresh "se" j)) = .fresh "se" j := by
    change (match FreshNames.parse (FreshNames.name "se" j) with
      | some (b, i) => Var.fresh b i | none => Var.user _) = _
    rw [FreshNames.roundTrip "se" (by simp) j]
  simp only [SStmt.of, ECtx.toNCtx, List.map_cons, LocalTy.toLTy]
  rw [parse k, parse (k+1), parse (k+2)]
  simpa only [SStmt.of, ECtx.toNCtx, List.map_cons, LocalTy.toLTy, parse] using chain_widening_sequence C Γ.toNCtx
    (.fresh "se" k) (.fresh "se" (k+1)) (.fresh "se" (k+2)) C.evalOrder.binaryLeftToRight
    (if C.evalOrder.binaryLeftToRight then ia else ib)
    (if Var.ofName (toString (Var.fresh "se" k)) =
        Var.ofName (if C.evalOrder.binaryLeftToRight then b else a) then .here
      else .there (if C.evalOrder.binaryLeftToRight then ib else ia))
    (if Var.ofName (toString (Var.fresh "se" (k+2))) = Var.ofName d then .here
      else if Var.ofName (toString (Var.fresh "se" (k+1))) = Var.ofName d then .there .here
      else if Var.ofName (toString (Var.fresh "se" k)) = Var.ofName d then .there (.there .here)
      else .there (.there (.there id)))
    (2^(n-1)) (2^n)
    (PrimTy.inRange_uint_of_lt (Nat.pow_lt_pow_right (by decide) (by omega : n-1 < 256)))
    (PrimTy.inRange_uint_of_lt (Nat.pow_lt_pow_right (by decide) narrow))
/-- info: 'Solidity.UncheckedQuotRemProducerV2.chain_widening_raw_sequence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms chain_widening_raw_sequence
end Solidity.UncheckedQuotRemProducerV2
namespace Solidity.UncheckedQuotRemProducerV2
variable (C : Contract) [FreshNames]
variable (stmt : RawStmt → ElabM (SProg C))
    (Γ : ECtx) (d a b : String) (n k : Nat) (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256) (narrow : n < 256)
    (hd : Semantics.lookupBy d Γ = some (.val .int n))
    (ha : Semantics.lookupBy a Γ = some (.val .int n))
    (hb : Semantics.lookupBy b Γ = some (.val .int n))
    (ia ib : Idx Γ.toNCtx.ctx (.val .int))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib)
    (id : Idx Γ.toNCtx.ctx (.val .int))
    (htd : Γ.toNCtx.lookupTy (Var.ofName d) = some (.val .int))
    (hid : Γ.toNCtx.idx (Var.ofName d) (.val .int) = .ok id)
    (sc : ElabScope) (memo : CallMemo) (unc : sc.unchecked = true)
include valid hd ha hb hta hia htb hib htd hid unc
theorem closed_int_div_widening_run :
    let ltr := C.evalOrder.binaryLeftToRight
    let first := if ltr then ia else ib
    let last := if ltr then ib else ia
    let lastName := if ltr then b else a
    let x := toString (Var.fresh "se" k)
    let y := toString (Var.fresh "se" (k + 1))
    let z := toString (Var.fresh "se" (k + 2))
    let after1 : ECtx := (x, .val .int 256) :: Γ
    let after2 : ECtx := (y, .val .int 256) :: after1
    let after3 : ECtx := (z, .val .int n) :: after2
    let dest : Idx after3.toNCtx.ctx (.val .int) :=
      if Var.ofName z = Var.ofName d then .here
      else if Var.ofName y = Var.ofName d then .there .here
      else if Var.ofName x = Var.ofName d then .there (.there .here)
      else .there (.there (.there id))
    let chosen : Idx after1.toNCtx.ctx (.val .int) :=
      if Var.ofName x = Var.ofName lastName then .here else .there last
    let half : Val C after2.toNCtx.ctx .uint := .simple (.lit ((2 ^ (n-1) : Nat) : Int)
      (PrimTy.inRange_uint_of_lt (Nat.pow_lt_pow_right (by decide) (by omega : n-1 < 256))))
    let modulus : Val C after2.toNCtx.ctx .uint := .simple (.lit ((2 ^ n : Nat) : Int)
      (PrimTy.inRange_uint_of_lt (Nat.pow_lt_pow_right (by decide) narrow)))
    let value : Val C after2.toNCtx.ctx .int := .unop .toInt rfl rfl (.binop .subW rfl rfl
      (.binop .mod rfl rfl (.binop .addW rfl rfl
        (.unop .toUint rfl rfl (.binop .div rfl rfl
          (.simple (.local (if ltr then .there .here else .here)))
          (.simple (.local (if ltr then .here else .there .here)))))
        half) modulus) half)
    closedStmtPWith C stmt (.assign (.name d) (.binop .div (.name a) (.name b))) sc (Γ, k) memo =
      (match Semantics.lookupBy "int" C.enums with
      | some _ => .error "a int where a uint is expected"
      | none => do
        checkFresh C Γ x
        checkFresh C after1 y
        match Semantics.lookupBy (tyName .int n) C.enums with
        | some _ => .error "a int where a uint is expected"
        | none => do
          checkFresh C after2 z
          pure (([SStmt.of Γ.toNCtx (.declLocal .int (.fresh "se" k)
              (some (.simple (.local first)))),
            SStmt.of after1.toNCtx (.declLocal .int (.fresh "se" (k + 1))
              (some (.simple (.local chosen)))),
            SStmt.of after2.toNCtx (.declLocal .int (.fresh "se" (k + 2)) (some value)),
            SStmt.of after3.toNCtx (.assignLocal dest (.simple (.local .here)))], (after3, k + 3)), memo)) := by
  dsimp only
  rw [closedStmtPWith_eq]
  unfold elabStmtPClosedWith
  rw [preprocess_int_div_widening C _ Γ d a b n k narrow sc memo unc hd ha hb]
  have hoisted := hoistStmt_widening_tree_run C stmt Γ d a b n k valid narrow
    ha hb ia ib hta hia htb hib id htd hid sc memo
  dsimp only at hoisted
  have run_bind {α β : Type} (x : ElabM α) (f : α → ElabM β) :
      (x >>= f) sc (Γ, k) memo =
        (do let ((v, st), m) ← x sc (Γ, k) memo; f v sc st m) := rfl
  simp only [run_bind]
  rw [hoisted]
  cases enums : Semantics.lookupBy "int" C.enums with
  | some members => simp [bind, Except.bind]
  | none =>
    cases fresh1 : checkFresh C Γ (toString (Var.fresh "se" k)) with
    | error err => simp [bind, Except.bind, fresh1]
    | ok unit1 =>
      cases unit1
      cases fresh2 : checkFresh C ((toString (Var.fresh "se" k), .val .int 256) :: Γ)
          (toString (Var.fresh "se" (k + 1))) with
      | error err => simp [bind, Except.bind, fresh1, fresh2]
      | ok unit2 =>
        cases unit2
        cases outer : Semantics.lookupBy (tyName .int n) C.enums with
        | some members => simp [bind, Except.bind, fresh1, fresh2]
        | none =>
          cases fresh3 : checkFresh C
            ((toString (Var.fresh "se" (k + 1)), .val .int 256) ::
              (toString (Var.fresh "se" k), .val .int 256) :: Γ)
            (toString (Var.fresh "se" (k + 2))) with
          | error err => simp [bind, Except.bind, fresh1, fresh2, fresh3]
          | ok unit3 =>
            cases unit3
            have wd := widthPath_after_three_fresh C Γ d
              (toString (Var.fresh "se" k)) (toString (Var.fresh "se" (k+1)))
              (toString (Var.fresh "se" (k+2))) .int n [] (.val .int 256) (.val .int 256) (.val .int n) hd fresh1 fresh2 fresh3
            have arm := int_assignment_after_three C Γ d
              (toString (Var.fresh "se" k)) (toString (Var.fresh "se" (k+1)))
              (toString (Var.fresh "se" (k+2))) n (k+3) [] hd fresh1 fresh2 fresh3
              id htd hid
            simp only [fresh1, fresh2, fresh3, bind, Except.bind, pure, Except.pure]
            have rb {α β : Type} (x : ElabM α) (f : α → ElabM β) (st : ECtx × Nat) (m : CallMemo) :
                ReaderT.bind x f sc st m =
                  (do let ((v, st'), m') ← x sc st m; f v sc st' m') := rfl
            have cg (st : ECtx × Nat) (m : CallMemo) :
                ctx sc st m = .ok ((st.1, st), m) := rfl
            have pg {α : Type} (x : α) (st : ECtx × Nat) (m : CallMemo) :
                (ReaderT.pure x : ElabM α) sc st m = Except.ok ((x, st), m) := rfl
            simp only [rb, cg, pg, bind, Except.bind, wd, Option.any, Bool.false_eq_true, ↓reduceIte]
            simp only [callbackRecord, elabRecWithProducers, elabRecWithCallbacks, elabStmt1ClosedWith]
            rw [arm]
            rfl
/-- info: 'Solidity.UncheckedQuotRemProducerV2.closed_int_div_widening_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms closed_int_div_widening_run
/-- Complete actual public result, including all closed refusals and generated guard mapping. -/
theorem public_int_div_widening_run :
    let ltr := C.evalOrder.binaryLeftToRight
    let first := if ltr then ia else ib
    let last := if ltr then ib else ia
    let lastName := if ltr then b else a
    let x := toString (Var.fresh "se" k)
    let y := toString (Var.fresh "se" (k + 1))
    let z := toString (Var.fresh "se" (k + 2))
    let after1 : ECtx := (x, .val .int 256) :: Γ
    let after2 : ECtx := (y, .val .int 256) :: after1
    let after3 : ECtx := (z, .val .int n) :: after2
    let dest : Idx after3.toNCtx.ctx (.val .int) :=
      if Var.ofName z = Var.ofName d then .here
      else if Var.ofName y = Var.ofName d then .there .here
      else if Var.ofName x = Var.ofName d then .there (.there .here)
      else .there (.there (.there id))
    let chosen : Idx after1.toNCtx.ctx (.val .int) :=
      if Var.ofName x = Var.ofName lastName then .here else .there last
    let half : Val C after2.toNCtx.ctx .uint := .simple (.lit ((2 ^ (n-1) : Nat) : Int)
      (PrimTy.inRange_uint_of_lt (Nat.pow_lt_pow_right (by decide) (by omega : n-1 < 256))))
    let modulus : Val C after2.toNCtx.ctx .uint := .simple (.lit ((2 ^ n : Nat) : Int)
      (PrimTy.inRange_uint_of_lt (Nat.pow_lt_pow_right (by decide) narrow)))
    let value : Val C after2.toNCtx.ctx .int := .unop .toInt rfl rfl (.binop .subW rfl rfl
      (.binop .mod rfl rfl (.binop .addW rfl rfl
        (.unop .toUint rfl rfl (.binop .div rfl rfl
          (.simple (.local (if ltr then .there .here else .here)))
          (.simple (.local (if ltr then .here else .there .here)))))
        half) modulus) half)
    elabStmtsP C [.assign (.name d) (.binop .div (.name a) (.name b))] sc (Γ, k) memo =
      Except.map (fun (result : (SProg C × (ECtx × Nat)) × CallMemo) =>
        ((guardProg C result.1.1, result.1.2), result.2))
      (match Semantics.lookupBy "int" C.enums with
      | some _ => .error "a int where a uint is expected"
      | none => do
        checkFresh C Γ x
        checkFresh C after1 y
        match Semantics.lookupBy (tyName .int n) C.enums with
        | some _ => .error "a int where a uint is expected"
        | none => do
          checkFresh C after2 z
          pure (([SStmt.of Γ.toNCtx (.declLocal .int (.fresh "se" k)
              (some (.simple (.local first)))),
            SStmt.of after1.toNCtx (.declLocal .int (.fresh "se" (k + 1))
              (some (.simple (.local chosen)))),
            SStmt.of after2.toNCtx (.declLocal .int (.fresh "se" (k + 2)) (some value)),
            SStmt.of after3.toNCtx (.assignLocal dest (.simple (.local .here)))], (after3, k + 3)), memo)) := by
  dsimp only
  have selected_run : selected sc Γ (.assign (.name d) (.binop .div (.name a) (.name b))) = true := by
    simp [selected, integerLocal, hd, ha, hb, valid, unc]
  rw [elabStmtsP_single C _ sc (Γ, k) memo (prepareEntry_selected sc Γ _ selected_run),
    elabStmtP_eq, step_run, if_pos selected_run]
  rw [closed_int_div_widening_run C _ Γ d a b n k valid narrow hd ha hb
    ia ib hta hia htb hib id htd hid sc memo unc]
/-- info: 'Solidity.UncheckedQuotRemProducerV2.public_int_div_widening_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms public_int_div_widening_run
/-- Exact receipt existence for the actual public run and chain, retaining all refusal tests. -/
theorem receipt_int_div_widening_iff :
    let ltr := C.evalOrder.binaryLeftToRight
    let first := if ltr then ia else ib
    let last := if ltr then ib else ia
    let lastName := if ltr then b else a
    let x := toString (Var.fresh "se" k)
    let y := toString (Var.fresh "se" (k + 1))
    let z := toString (Var.fresh "se" (k + 2))
    let after1 : ECtx := (x, .val .int 256) :: Γ
    let after2 : ECtx := (y, .val .int 256) :: after1
    let after3 : ECtx := (z, .val .int n) :: after2
    let dest : Idx after3.toNCtx.ctx (.val .int) :=
      if Var.ofName z = Var.ofName d then .here
      else if Var.ofName y = Var.ofName d then .there .here
      else if Var.ofName x = Var.ofName d then .there (.there .here)
      else .there (.there (.there id))
    let chosen : Idx after1.toNCtx.ctx (.val .int) :=
      if Var.ofName x = Var.ofName lastName then .here else .there last
    let half : Val C after2.toNCtx.ctx .uint := .simple (.lit ((2 ^ (n-1) : Nat) : Int)
      (PrimTy.inRange_uint_of_lt (Nat.pow_lt_pow_right (by decide) (by omega : n-1 < 256))))
    let modulus : Val C after2.toNCtx.ctx .uint := .simple (.lit ((2 ^ n : Nat) : Int)
      (PrimTy.inRange_uint_of_lt (Nat.pow_lt_pow_right (by decide) narrow)))
    let value : Val C after2.toNCtx.ctx .int := .unop .toInt rfl rfl (.binop .subW rfl rfl
      (.binop .mod rfl rfl (.binop .addW rfl rfl
        (.unop .toUint rfl rfl (.binop .div rfl rfl
          (.simple (.local (if ltr then .there .here else .here)))
          (.simple (.local (if ltr then .here else .there .here)))))
        half) modulus) half)
    let g1 : Val C after2.toNCtx.ctx .bool := .binop .neB rfl rfl
      (.simple (.local (if ltr then .here else .there .here))) (.simple (.lit 0 (by decide)))
    let g2 : Val C after2.toNCtx.ctx .bool := .binop .neB rfl rfl
      modulus (.simple (.lit 0 (by decide)))
    Receipt C Γ.toNCtx.names Γ.toNCtx.ctx
      [.assign (.name d) (.binop .div (.name a) (.name b))] sc (Γ, k) (after3, k+3)
      memo memo (guardProg C [SStmt.of Γ.toNCtx (.declLocal .int (.fresh "se" k)
              (some (.simple (.local first)))),
            SStmt.of after1.toNCtx (.declLocal .int (.fresh "se" (k + 1))
              (some (.simple (.local chosen)))),
            SStmt.of after2.toNCtx (.declLocal .int (.fresh "se" (k + 2)) (some value)),
            SStmt.of after3.toNCtx (.assignLocal dest (.simple (.local .here)))])
      ⟨after3.toNCtx.ctx, .cons (.declLocal .int (.fresh "se" k) (some (.simple (.local first))))
        (.cons (.declLocal .int (.fresh "se" (k+1)) (some (.simple (.local chosen))))
          (.cons (panicStmt 0x12 g1) (.cons (panicStmt 0x12 g2)
            (.cons (.declLocal .int (.fresh "se" (k+2)) (some value))
              (.cons (.assignLocal dest (.simple (.local .here))) .nil)))))⟩ ↔
      Semantics.lookupBy "int" C.enums = none ∧
      checkFresh C Γ x = .ok () ∧ checkFresh C after1 y = .ok () ∧
      Semantics.lookupBy (tyName .int n) C.enums = none ∧
      checkFresh C after2 z = .ok () := by
  dsimp only
  unfold Receipt
  rw [public_int_div_widening_run C Γ d a b n k valid narrow hd ha hb
    ia ib hta hia htb hib id htd hid sc memo unc]
  rw [chain_widening_raw_sequence C Γ d a b n k narrow ia ib id]
  simp only [and_true]
  cases enums : Semantics.lookupBy "int" C.enums with
  | some members => simp [enums, Except.map]
  | none =>
    cases fresh1 : checkFresh C Γ (toString (Var.fresh "se" k)) with
    | error err => simp [enums, fresh1, Except.map, bind, Except.bind]
    | ok unit1 =>
      cases unit1
      cases fresh2 : checkFresh C ((toString (Var.fresh "se" k), .val .int 256) :: Γ)
          (toString (Var.fresh "se" (k+1))) with
      | error err => simp [enums, fresh1, fresh2, Except.map, bind, Except.bind]
      | ok unit2 =>
        cases unit2
        cases outer : Semantics.lookupBy (tyName .int n) C.enums with
        | some members => simp [enums, fresh1, fresh2, outer, Except.map, bind, Except.bind]
        | none =>
          cases fresh3 : checkFresh C
            ((toString (Var.fresh "se" (k+1)), .val .int 256) ::
              (toString (Var.fresh "se" k), .val .int 256) :: Γ)
            (toString (Var.fresh "se" (k+2))) with
          | error err => simp [enums, fresh1, fresh2, outer, fresh3, Except.map, bind, Except.bind]
          | ok unit3 =>
            cases unit3
            simp [enums, fresh1, fresh2, outer, fresh3, Except.map, bind, Except.bind, pure, Except.pure]
/-- info: 'Solidity.UncheckedQuotRemProducerV2.receipt_int_div_widening_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms receipt_int_div_widening_iff
end Solidity.UncheckedQuotRemProducerV2
