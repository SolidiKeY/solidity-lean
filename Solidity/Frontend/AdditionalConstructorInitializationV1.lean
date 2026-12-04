import Solidity.Calculus.TermWk

/-!
Typed components of the additional ERC20 initialization obligation approved in
H5711. These components do not admit a source or override its ordinary skip.
The producer must still validate the complete frozen source/capture identity,
construct the unchanged call and domain, and prove snapshot preservation.
-/

namespace Solidity.Frontend.AdditionalConstructorInitializationV1

abbrev BytesRef : RefTy := .array (.prim .uint)
abbrev Inputs : Ctx := [.val .uint, .mem BytesRef, .mem BytesRef]
abbrev Ghosts : Ctx := .val .uint :: .old :: Inputs

/-- Intrinsic root checks; erased width/string metadata still needs capture validation. -/
structure Layout (C : Contract) : Prop where
  name : C.rootType "name" = some (.ref BytesRef)
  symbol : C.rootType "symbol" = some (.ref BytesRef)
  decimals : C.rootType "decimals" = some (.prim .uint)
  totalSupply : C.rootType "totalSupply" = some (.prim .uint)
  balanceOf : C.rootType "balanceOf" = some (.ref (.mapping .uint (.prim .uint)))
  allowance : C.rootType "allowance" =
    some (.ref (.mapping .uint (.ref (.mapping .uint (.prim .uint)))))

variable {C : Contract}

/-- Copy both original memory inputs into ghost storage, never real storage. -/
def snapshot (layout : Layout C) : Tm C Inputs .st :=
  .app3 .save
    (.app3 .save (.app0 .mtSt) (.app0 (.root "name" layout.name))
      (.app2 .copyMem (.app0 .memory) (.pvI (.there (.there .here)))))
    (.app0 (.root "symbol" layout.symbol))
    (.app2 .copyMem (.app0 .memory) (.pvI (.there .here)))

/-- Parallel right-hand sides read the original inputs, including decimals. -/
def ghostUpdate (layout : Layout C) : Upd C Inputs Ghosts :=
  .decl (.decl .nil (.fresh "u01InputStorage" 0) (.store (snapshot layout)))
    (.fresh "u01InputDecimals" 0) (.val (.pvV .here))

private def readUInt {Γ : Ctx} (store : Tm C Γ .st)
    (path : Tm C Γ (.path (.prim .uint))) : Tm C Γ (.val .uint) :=
  .app2 .find store path

/-- Extensional byte equality: lengths and all elements below that length. -/
def byteContentsEqual {Γ : Ctx} (before : Tm C Γ .st)
    (root : Tm C Γ (.path (.ref BytesRef))) : Fml C Γ :=
  .and (.eq (.app2 .len (.app0 .storage) root) (.app2 .len before root))
    (.all (.fresh "u01ByteIndex" 0) .uint
      (.imp
        (.eq (.app2 (.binop .lt rfl) (.pvV .here)
          (.app2 .len (before.wk (.drop .refl)) (root.wk (.drop .refl))))
          (.app0 (.lit true)))
        (.eq
          (readUInt (.app0 .storage)
            (.app2 (.at (.arr .dyn)) (root.wk (.drop .refl)) (.pvV .here)))
          (readUInt (before.wk (.drop .refl))
            (.app2 (.at (.arr .dyn)) (root.wk (.drop .refl)) (.pvV .here))))))

/-- One conjunction; both mapping keys range over all uint256 values. -/
def postcondition {Γ : Ctx} (layout : Layout C)
    (decimals : Idx Γ (.val .uint)) (before : Idx Γ .old) : Fml C Γ :=
  .and (byteContentsEqual (.pvS before) (.app0 (.root "name" layout.name)))
  (.and (byteContentsEqual (.pvS before) (.app0 (.root "symbol" layout.symbol)))
  (.and (.eq (readUInt (.app0 .storage) (.app0 (.root "decimals" layout.decimals)))
             (.pvV decimals))
  (.and (.eq (readUInt (.app0 .storage) (.app0 (.root "totalSupply" layout.totalSupply)))
             (.app0 (.lit ⟨0, rfl⟩)))
  (.and
    (.all (.fresh "u01BalanceKey" 0) .uint
      (.eq (readUInt (.app0 .storage)
        (.app2 (.at .map) (.app0 (.root "balanceOf" layout.balanceOf)) (.pvV .here)))
        (.app0 (.lit ⟨0, rfl⟩))))
    (.all (.fresh "u01AllowanceOwner" 0) .uint
      (.all (.fresh "u01AllowanceSpender" 0) .uint
        (.eq (readUInt (.app0 .storage)
          (.app2 (.at .map)
            (.app2 (.at .map) (.app0 (.root "allowance" layout.allowance))
              (.pvV (.there .here))) (.pvV .here)))
          (.app0 (.lit ⟨0, rfl⟩)))))))))

end Solidity.Frontend.AdditionalConstructorInitializationV1
