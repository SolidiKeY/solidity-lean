
### Complete-original governance admission review

This packet extends the retained governance original-source support boundary;
it supplies no implementation, approval or complete-original verification credit.
Every original-source verdict remains **UNKNOWN**. H16 Source ownership, H22
frozen ExtCall, the DutchAuction selfdestruct exclusion and the live model-leaves
scope remain unchanged. The parent must compose admission with the independent
observation and theorem packets and retain all remaining acceptance obligations.
The canonical `Solidity.Goals.benchmarkCorpus` remains read-only and Unstated;
this review does not bind its statement.

#### Existing admission boundaries

Paths below are relative to `Solidity/`. These are distinct producers, not a
single certified source-to-model pipeline.

| Producer and existing declaration | Accepted/refused boundary |
| --- | --- |
| `Source/Resolve.lean`, `Env.resolve (E : Env) (locals : List String) (scope : Option String) (x : String) : Option Denot` | Locals, declarations, then builtin name recognition; no status check. `Builtin.status` excludes selfdestruct. `addressMemberStatus` excludes call/delegatecall/staticcall; the value option label does not admit a payload call. |
| `Source/Infer.lean`, `tryMagic`, `Typed.inferN`; `Source/ExpressionTyping.lean`, `Builtin.callTy` | Magic members require admitted member status, member type and context guards (including msg.value). Named builtin calls require admitted status and a successful call type. No selfdestruct call type is provided. Namespace recognition does not admit all namespace members. |
| `Source/ExpressionTyping.lean`, `Typed.transfer`, `Typed.send`; `Source/Infer.lean`, member-call arm | A payable-address receiver and one argument implicitly convertible to uint256 yield empty tuple / Boolean respectively. Nonpayable receiver, wrong arity/type or other address calls refuse. |
| `Source/ExpressionTyping.lean`, `Typed.extCall`, `Typed.extCallValue`, `extOverloads`, `Decl.fnSig` | Contract receiver, typed arguments, exactly one public/external overload and a signature yield `STy.ret rs`. The value variant additionally requires implicit uint256 value and payable mutability, with exactly the single named value option. This is typing, not foreign callee-closure certification. |
| `Syntax/Grammar.lean`, `expandStmt`; `Syntax/Raw.lean`, `RawStmt.send (T : Option RawTy) (x r a : RawExpr) (full : Bool)` | The special `(ok,) = r.call{value:a}("")` and Boolean-declaration forms produce send with full=true. Nonempty literal calldata is explicitly refused. The node has no payload field; bare discarded send is not read. |
| `Syntax/Scoped.lean`, `Stmt.transfer (r a : Val C Γ .uint) : Stmt C Γ Γ`, `Stmt.send (pv : Idx Γ (.val .bool)) (r a : Val C Γ .uint) (full : Bool) : Stmt C Γ Γ` | Intrinsic payment operands are uint values, distinct from Source payable-address typing. `Syntax/Elab/Arms.lean` checks operands and the Boolean send destination. |
| `Syntax/Elab/Stmt.lean`, `callValueWith`, `elabValueCallWith` | External member dispatch looks up the function in active `C.funs` and requires primitive returns; missing function refuses. Empty-calldata self-receive specialization creates a receive call with no arguments, otherwise full-gas send. Neither path establishes arbitrary original payload or foreign API association. |

`Syntax/Scoped.lean` already defines `ExtCall (C : Contract) (Γ : Ctx)` with
`addr : Simple C Γ .uint`, `fn : Name`, `args : List (ExtArg C Γ)`,
`mode : CallMode`, and `invocation : InvocationId`. Its existence is not an
original payload producer law; the documented mode/invocation fields are not
yet read by semantics/rules. No replacement or extension is authorized here.
Raw/scoped require, assert, revert and revert-data paths are not selfdestruct.
`Stmt.assumeFalse` is explicitly non-source assumed-away execution and cannot
replace original termination.

#### Unapproved producer requirements

The prior-art lowering audit requires association with the actual successful
producer output, including state/freshness and failure, rather than a selected
intrinsic program. The frontend-interface audit separates declaration-table
checks from authentic compiler execution and complete source resolution. The
semantic-fidelity machine audit retains gas/depth, real callee reachability,
payment rollback and terminal-observation adequacy as external obligations.
These audits supply review criteria, not laws for these governance originals.

Required signatures and laws remain open: complete pinned source/import-closure
to admitted declarations; admitted Source to actual elaborated output; actual
foreign receiver/callee and inherited ABI association; arbitrary payload and
return/error bytes; payment failure, rollback and callback observations; and
original termination/continuation observations. Their inputs, observations,
quantifiers and forward/backward PassCorrect obligations require owner review.
No signature, premise, semantic choice or exclusion is selected or frozen here.
Missing historical artifacts are **UNVERIFIABLE**, never reconstructed.

| Module | Its examples |
|---|---|
