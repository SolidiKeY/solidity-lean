import Solidity.Calculus.Sum.Spec
import Solidity.Calculus.Spec

namespace Solidity.MappingSum

/-- Reuse the spec compiler's actual scoped call, including its argument positions. -/
syntax "sumCall[" term "]{" ident "}" : term

open Lean Elab Term Meta in
elab_rules : term
  | `(sumCall[$c:term]{ $f:ident }) =>
    elabAgainst c fun q =>
      `((specObligationWithContextV1 $c $(quote (f.getId.toString false))).map
        fun o => (Prog.quoteShared $q o.modal.program).1)

end Solidity.MappingSum
