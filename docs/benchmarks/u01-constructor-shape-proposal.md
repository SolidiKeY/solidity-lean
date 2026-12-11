# U01 constructor argument shape proposal

This bounded proposal addresses a producer limitation encountered by the H5711
reconstruction route. It is not implementation approval, a skip override or U01
acceptance. The original ERC20 source, expected verdict, input domain and all
budgets remain unchanged.

## Existing behavior

The approved route calls `elabProgAtS.go` on the unchanged
`constructor(_name, _symbol, _decimals)` statement. Its source parameter context
retains the narrow byte-element shapes of the two strings.

`elabStmtPWith` in `Solidity/Syntax/Elab/Arms.lean` converts a named call statement
to `RawExpr.call` for `narrowWholeUse?`. That expression checker obtains reference
parameter positions from `C.funs` or function-value metadata, whereas the explicit
constructor is stored in `C.ctor`. It consequently rejects the whole `_name`
reference before the downstream constructor argument `shapeCheck` is reached.
The ordinary skipped row must remain untouched. Reconstructing the call does not
authorize deleting narrow metadata or relaxing the whole-reference refusal.

## Option A: checked constructor statement specialization

Request explicit existing-body approval and exclusive allocation for exactly
`Solidity/Syntax/Elab/Arms.lean`. Keep the signature of
`elabStmtPWith (rc : ElabRec C) (s : RawStmt) : ElabM (SProg C)` unchanged.
Use the already allocated constructor example module for controls.

Specialize only the named `constructor` statement preprocessing branch when
`C.ctor = some d`:

1. Check actual argument count against `d.params` before zipping.
2. For each reference parameter `(n, T)`, require
   `shapeCheck C Γ (shapeUnder d.widths n) argument` to succeed before classifying
   that argument for `narrowWholeAt?`.
3. Keep primitive arguments under ordinary `narrowWholeUse?`.
4. Continue through existing narrowing, hoisting, `elabCtorWith`, and call-frame
   elaboration. Retain all later shape, location, arity and top-level checks.
5. For `C.ctor = none`, retain existing preprocessing and the existing implicit
   constructor path. The U01 component independently requires an explicit constructor.

Retain provisional array checks after hoisting, unsafe ternary/index checks and
branch-shape agreement. Do not change the global expression checker or constructor
endpoint. Invalid diagnostic precedence may change; byte-identical error text is
not promised. Additional proof repair paths require separate allocation.

## Controls and resource boundary

Check matching and mismatched reference shapes, short and long arity, invalid
locations, primitive misuse, unsafe ternary/index cases, nested calls, ordinary
function behavior and implicit constructors. Reproduce the unchanged selected
ERC20 call while retaining its ordinary skipped row. These checks do not prove
constructor correctness or admit the full suite.

The common preprocessing change may slow checking. Measure its cost with the
unchanged resource limits and normal gates; no heartbeat increase is proposed.

## Option B: separate additive route

Retain the existing body and refusal. Prepare a separately reviewed additive V2
constructor-call route with exact signatures and write paths before implementation.
This changes the planned reconstruction route and leaves the original U01
obligation incomplete pending design and delivery.
