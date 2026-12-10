import Solidity.Frontend.SolcJson.ConstValCanonical

/-!
# Former names of the total `constVal`

`Frontend.constVal` is total in `Body.lean`; its parts and lemmas are under
`Frontend.ConstVal` (`ConstValCanonical.lean`). This module keeps the names of
the earlier separate copy as aliases of those declarations.
-/

namespace Solidity.Frontend.SolcJson.ConstValTotal

export Solidity.Frontend (constVal)
export Solidity.Frontend.ConstVal (constAnd constOr constXor getObjVal_sizeOf_lt arr_sizeOf_lt
  constComponent? constComponent?_eq constComponent_sizeOf_lt constLiteral constUnary constBinary
  constVal_literal constVal_tuple constVal_unary constVal_binary constVal_other
  make_canonical ofInt_canonical pow_canonical foldlAux_inv parseRational_canonical
  constLiteral_canonical constUnary_canonical constBinary_canonical constVal_canonical)

end Solidity.Frontend.SolcJson.ConstValTotal
