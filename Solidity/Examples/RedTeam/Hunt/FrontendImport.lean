import Solidity.Frontend.Testing
import Solidity.Calculus.Symex
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.SolSpec
import Solidity.Calculus.Surface

/-!
# Red-team hunt: three contracts the solc JSON import reads with another meaning

Each fixture is the output of `scripts/solc-ast.mjs` (solc 0.8.38) for the source
its section quotes, inlined so that the witness is one file. The solc results were
measured outside this file: soljson 0.8.38 in EthereumJS at Osaka, optimizer off and on.

1. `ParenImmutable`: an immutable assigned through parentheses is inlined as 0.
2. `ReturnNameParam`: a callee's parameter named `_ret` is captured by the name the
   import gives an unnamed return variable, and the caller is accepted.
3. `BaseArgsViaIR`: via IR, base-constructor arguments given by two contracts are
   evaluated in the legacy pipeline's order.

For 1 and 2 the obligation of a false `ensures` clause is a theorem. No headline or
endpoint theorem is involved.
-/

open Lean Elab Command in
/-- `solc_import` of a fixture given as text: the text goes to a temporary file and
the unchanged command, which checks its hash, reads it from there. -/
syntax (name := solcImportInline) "solc_import_inline " str " hash " num " as " ident
  (&" testing")? : command

open Lean Elab Command in
/-- Elaborates `solc_import_inline`; the temporary file is removed afterwards. -/
@[command_elab solcImportInline]
def Solidity.Examples.RedTeam.Hunt.FrontendImport.elabSolcImportInline : CommandElab := fun stx => do
  let some text := stx[1].isStrLit? | throwUnsupportedSyntax
  let (handle, path) ← IO.FS.createTempFile
  try
    handle.putStr text
    handle.flush
    let file := Syntax.mkStrLit path.toString
    let digest : TSyntax `num := ⟨stx[3]⟩
    let name : TSyntax `ident := ⟨stx[5]⟩
    elabCommand (← if stx[6].isNone then `(solc_import $file hash $digest as $name)
      else `(solc_import $file hash $digest as $name testing))
  finally IO.FS.removeFile path

solc_import_inline r#"{
 "header": {
  "solcVersion": "0.8.38+commit.1835d247.Emscripten.clang",
  "sourceSha256": "9a431bbbd7d8c0a596119108c6d36ddce8ba99c009312b1c0ca29464ea8f859d",
  "solkeyCommit": "unknown",
  "source": "ParenImmutable.sol",
  "provenanceVersion": 1,
  "compilerFile": "soljson-v0.8.38+commit.1835d247.js",
  "compilerSha256": "6c74ffba0ea4cf9521e78b16052a98208770bb7677616de08ced239f4312d390",
  "validationStage": "analysis",
  "settings": {
   "viaIR": false,
   "evmVersion": "osaka",
   "optimizer": {
    "enabled": false,
    "runs": 200
   },
   "libraries": {},
   "remappings": [],
   "outputSelection": {
    "*": {
     "": [
      "ast"
     ]
    }
   }
  },
  "acceptedPragmas": [
   [
    "solidity",
    "^",
    "0.8",
    ".38"
   ]
  ]
 },
 "ast": {"id":23,"nodeType":"SourceUnit","nodes":[{"literals":["solidity","^","0.8",".38"],"nodeType":"PragmaDirective","src":"39:24:0","line":2},{"canonicalName":"ParenImmutable","contractKind":"contract","id":22,"name":"ParenImmutable","nodeType":"ContractDefinition","nodes":[{"constant":false,"id":3,"mutability":"immutable","name":"z","nodeType":"VariableDeclaration","src":"94:16:0","line":4,"stateVariable":true,"storageLocation":"default","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","src":"94:4:0","line":4,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"visibility":"internal"},{"body":{"nodeType":"Block","src":"130:12:0","line":5,"statements":[{"expression":{"leftHandSide":{"components":[{"name":"z","nodeType":"Identifier","referencedDeclaration":3,"src":"133:1:0","line":5,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}}],"isInlineArray":false,"nodeType":"TupleExpression","src":"132:3:0","line":5,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"Assignment","operator":"=","rightHandSide":{"kind":"number","nodeType":"Literal","src":"138:1:0","line":5,"typeDescriptions":{"typeString":"int_const 7","typeIdentifier":"t_rational_7_by_1"},"value":"7"},"src":"132:7:0","line":5,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"ExpressionStatement","src":"132:7:0","line":5}]},"id":12,"kind":"constructor","name":"","nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[],"src":"127:2:0","line":5},"returnParameters":{"nodeType":"ParameterList","parameters":[],"src":"130:0:0","line":5},"src":"116:26:0","line":5,"stateMutability":"nonpayable","visibility":"public"},{"body":{"nodeType":"Block","src":"230:13:0","line":7,"statements":[{"expression":{"name":"z","nodeType":"Identifier","referencedDeclaration":3,"src":"239:1:0","line":7,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"Return","src":"232:8:0","line":7}]},"documentation":{"nodeType":"StructuredDocumentation","src":"147:36:0","line":6,"text":"@custom:key ensures \\result == 0"},"functionSelector":"6d4ce63c","id":21,"kind":"function","name":"get","nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[],"src":"200:2:0","line":7},"returnParameters":{"nodeType":"ParameterList","parameters":[{"constant":false,"id":16,"mutability":"mutable","name":"","nodeType":"VariableDeclaration","src":"224:4:0","line":7,"stateVariable":false,"storageLocation":"default","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","src":"224:4:0","line":7,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"visibility":"internal"}],"src":"223:6:0","line":7},"src":"188:55:0","line":7,"stateMutability":"view","visibility":"public"}],"src":"64:181:0","line":3}],"src":"39:207:0","line":2}
}
"# hash 0xb65db05475fe2a47
  as Solidity.Examples.RedTeam.Hunt.FrontendImport.ParenImmutable testing

solc_import_inline r#"{
 "header": {
  "solcVersion": "0.8.38+commit.1835d247.Emscripten.clang",
  "sourceSha256": "e4e96f22727ff03cb110882fc23f79d7380a4295cba4332ab37565895fdba59f",
  "solkeyCommit": "unknown",
  "source": "ReturnNameParam.sol",
  "provenanceVersion": 1,
  "compilerFile": "soljson-v0.8.38+commit.1835d247.js",
  "compilerSha256": "6c74ffba0ea4cf9521e78b16052a98208770bb7677616de08ced239f4312d390",
  "validationStage": "analysis",
  "settings": {
   "viaIR": false,
   "evmVersion": "osaka",
   "optimizer": {
    "enabled": false,
    "runs": 200
   },
   "libraries": {},
   "remappings": [],
   "outputSelection": {
    "*": {
     "": [
      "ast"
     ]
    }
   }
  },
  "acceptedPragmas": [
   [
    "solidity",
    "^",
    "0.8",
    ".38"
   ]
  ]
 },
 "ast": {"id":24,"nodeType":"SourceUnit","nodes":[{"literals":["solidity","^","0.8",".38"],"nodeType":"PragmaDirective","src":"39:24:0","line":2},{"canonicalName":"ReturnNameParam","contractKind":"contract","id":23,"name":"ReturnNameParam","nodeType":"ContractDefinition","nodes":[{"body":{"nodeType":"Block","src":"147:16:0","line":4,"statements":[{"expression":{"name":"_ret","nodeType":"Identifier","referencedDeclaration":3,"src":"156:4:0","line":4,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"Return","src":"149:11:0","line":4}]},"id":11,"kind":"function","name":"id","nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[{"constant":false,"id":3,"mutability":"mutable","name":"_ret","nodeType":"VariableDeclaration","src":"107:9:0","line":4,"stateVariable":false,"storageLocation":"default","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","src":"107:4:0","line":4,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"visibility":"internal"}],"src":"106:11:0","line":4},"returnParameters":{"nodeType":"ParameterList","parameters":[{"constant":false,"id":6,"mutability":"mutable","name":"","nodeType":"VariableDeclaration","src":"141:4:0","line":4,"stateVariable":false,"storageLocation":"default","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","src":"141:4:0","line":4,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"visibility":"internal"}],"src":"140:6:0","line":4},"src":"95:68:0","line":4,"stateMutability":"pure","visibility":"internal"},{"body":{"nodeType":"Block","src":"251:17:0","line":6,"statements":[{"expression":{"arguments":[{"kind":"number","nodeType":"Literal","src":"263:1:0","line":6,"typeDescriptions":{"typeString":"int_const 5","typeIdentifier":"t_rational_5_by_1"},"value":"5"}],"expression":{"name":"id","nodeType":"Identifier","referencedDeclaration":11,"src":"260:2:0","line":6,"typeDescriptions":{"typeString":"function (uint256) pure returns (uint256)","typeIdentifier":"t_function_internal_pure$_t_uint256_$returns$_t_uint256_$"}},"kind":"functionCall","names":[],"nodeType":"FunctionCall","src":"260:5:0","line":6,"tryCall":false,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"Return","src":"253:12:0","line":6}]},"documentation":{"nodeType":"StructuredDocumentation","src":"168:36:0","line":5,"text":"@custom:key ensures \\result == 0"},"functionSelector":"6d4ce63c","id":22,"kind":"function","name":"get","nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[],"src":"221:2:0","line":6},"returnParameters":{"nodeType":"ParameterList","parameters":[{"constant":false,"id":15,"mutability":"mutable","name":"","nodeType":"VariableDeclaration","src":"245:4:0","line":6,"stateVariable":false,"storageLocation":"default","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","src":"245:4:0","line":6,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"visibility":"internal"}],"src":"244:6:0","line":6},"src":"209:59:0","line":6,"stateMutability":"pure","visibility":"public"}],"src":"64:206:0","line":3}],"src":"39:232:0","line":2}
}
"# hash 0xf160b7de759fd939
  as Solidity.Examples.RedTeam.Hunt.FrontendImport.ReturnNameParam testing

solc_import_inline r#"{
 "header": {
  "solcVersion": "0.8.38+commit.1835d247.Emscripten.clang",
  "sourceSha256": "8bc3324e55f776cc3c7b6ba0f007a64461e427c14864041e353c433ea2b1b706",
  "solkeyCommit": "unknown",
  "source": "BaseArgsViaIR.sol",
  "provenanceVersion": 1,
  "compilerFile": "soljson-v0.8.38+commit.1835d247.js",
  "compilerSha256": "6c74ffba0ea4cf9521e78b16052a98208770bb7677616de08ced239f4312d390",
  "validationStage": "analysis",
  "settings": {
   "viaIR": true,
   "evmVersion": "osaka",
   "optimizer": {
    "enabled": false,
    "runs": 200
   },
   "libraries": {},
   "remappings": [],
   "outputSelection": {
    "*": {
     "": [
      "ast"
     ]
    }
   }
  },
  "acceptedPragmas": [
   [
    "solidity",
    "^",
    "0.8",
    ".38"
   ]
  ]
 },
 "ast": {"id":85,"nodeType":"SourceUnit","nodes":[{"literals":["solidity","^","0.8",".38"],"nodeType":"PragmaDirective","src":"39:24:0","line":2},{"canonicalName":"N","contractKind":"contract","id":18,"name":"N","nodeType":"ContractDefinition","nodes":[{"constant":false,"id":3,"mutability":"mutable","name":"n","nodeType":"VariableDeclaration","src":"77:6:0","line":3,"stateVariable":true,"storageLocation":"default","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","src":"77:4:0","line":3,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"visibility":"internal"},{"body":{"nodeType":"Block","src":"124:24:0","line":3,"statements":[{"expression":{"leftHandSide":{"name":"n","nodeType":"Identifier","referencedDeclaration":3,"src":"126:1:0","line":3,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"Assignment","operator":"=","rightHandSide":{"commonType":{"typeIdentifier":"t_uint256","typeString":"uint256"},"leftExpression":{"name":"n","nodeType":"Identifier","referencedDeclaration":3,"src":"130:1:0","line":3,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"BinaryOperation","operator":"+","rightExpression":{"kind":"number","nodeType":"Literal","src":"134:1:0","line":3,"typeDescriptions":{"typeString":"int_const 1","typeIdentifier":"t_rational_1_by_1"},"value":"1"},"src":"130:5:0","line":3,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"src":"126:9:0","line":3,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"ExpressionStatement","src":"126:9:0","line":3},{"expression":{"name":"n","nodeType":"Identifier","referencedDeclaration":3,"src":"144:1:0","line":3,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"Return","src":"137:8:0","line":3}]},"id":17,"kind":"function","name":"inc","nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[],"src":"97:2:0","line":3},"returnParameters":{"nodeType":"ParameterList","parameters":[{"constant":false,"id":6,"mutability":"mutable","name":"","nodeType":"VariableDeclaration","src":"118:4:0","line":3,"stateVariable":false,"storageLocation":"default","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","src":"118:4:0","line":3,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"visibility":"internal"}],"src":"117:6:0","line":3},"src":"85:63:0","line":3,"stateMutability":"nonpayable","visibility":"internal"}],"src":"64:86:0","line":3},{"baseContracts":[{"baseName":{"name":"N","nodeType":"IdentifierPath","referencedDeclaration":18,"src":"165:1:0","line":4},"nodeType":"InheritanceSpecifier","src":"165:1:0","line":4}],"canonicalName":"A","contractKind":"contract","id":33,"linearizedBaseContracts":[33,18],"name":"A","nodeType":"ContractDefinition","nodes":[{"constant":false,"id":22,"mutability":"mutable","name":"a","nodeType":"VariableDeclaration","src":"169:6:0","line":4,"stateVariable":true,"storageLocation":"default","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","src":"169:4:0","line":4,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"visibility":"internal"},{"body":{"nodeType":"Block","src":"197:10:0","line":4,"statements":[{"expression":{"leftHandSide":{"name":"a","nodeType":"Identifier","referencedDeclaration":22,"src":"199:1:0","line":4,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"Assignment","operator":"=","rightHandSide":{"name":"x","nodeType":"Identifier","referencedDeclaration":24,"src":"203:1:0","line":4,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"src":"199:5:0","line":4,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"ExpressionStatement","src":"199:5:0","line":4}]},"id":32,"kind":"constructor","name":"","nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[{"constant":false,"id":24,"mutability":"mutable","name":"x","nodeType":"VariableDeclaration","src":"189:6:0","line":4,"stateVariable":false,"storageLocation":"default","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","src":"189:4:0","line":4,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"visibility":"internal"}],"src":"188:8:0","line":4},"returnParameters":{"nodeType":"ParameterList","parameters":[],"src":"197:0:0","line":4},"src":"177:30:0","line":4,"stateMutability":"nonpayable","visibility":"public"}],"src":"151:58:0","line":4},{"baseContracts":[{"baseName":{"name":"N","nodeType":"IdentifierPath","referencedDeclaration":18,"src":"224:1:0","line":5},"nodeType":"InheritanceSpecifier","src":"224:1:0","line":5}],"canonicalName":"M","contractKind":"contract","id":48,"linearizedBaseContracts":[48,18],"name":"M","nodeType":"ContractDefinition","nodes":[{"constant":false,"id":37,"mutability":"mutable","name":"m","nodeType":"VariableDeclaration","src":"228:6:0","line":5,"stateVariable":true,"storageLocation":"default","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","src":"228:4:0","line":5,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"visibility":"internal"},{"body":{"nodeType":"Block","src":"256:10:0","line":5,"statements":[{"expression":{"leftHandSide":{"name":"m","nodeType":"Identifier","referencedDeclaration":37,"src":"258:1:0","line":5,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"Assignment","operator":"=","rightHandSide":{"name":"x","nodeType":"Identifier","referencedDeclaration":39,"src":"262:1:0","line":5,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"src":"258:5:0","line":5,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"ExpressionStatement","src":"258:5:0","line":5}]},"id":47,"kind":"constructor","name":"","nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[{"constant":false,"id":39,"mutability":"mutable","name":"x","nodeType":"VariableDeclaration","src":"248:6:0","line":5,"stateVariable":false,"storageLocation":"default","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","src":"248:4:0","line":5,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"visibility":"internal"}],"src":"247:8:0","line":5},"returnParameters":{"nodeType":"ParameterList","parameters":[],"src":"256:0:0","line":5},"src":"236:30:0","line":5,"stateMutability":"nonpayable","visibility":"public"}],"src":"210:58:0","line":5},{"baseContracts":[{"baseName":{"name":"M","nodeType":"IdentifierPath","referencedDeclaration":48,"src":"283:1:0","line":6},"nodeType":"InheritanceSpecifier","src":"283:1:0","line":6}],"canonicalName":"B","contractKind":"contract","id":59,"linearizedBaseContracts":[59,48,18],"name":"B","nodeType":"ContractDefinition","nodes":[{"body":{"nodeType":"Block","src":"310:2:0","line":6,"statements":[]},"id":58,"kind":"constructor","modifiers":[{"arguments":[{"arguments":[],"expression":{"name":"inc","nodeType":"Identifier","referencedDeclaration":17,"src":"303:3:0","line":6,"typeDescriptions":{"typeString":"function () returns (uint256)","typeIdentifier":"t_function_internal_nonpayable$__$returns$_t_uint256_$"}},"kind":"functionCall","names":[],"nodeType":"FunctionCall","src":"303:5:0","line":6,"tryCall":false,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}}],"kind":"baseConstructorSpecifier","modifierName":{"name":"M","nodeType":"IdentifierPath","referencedDeclaration":48,"src":"301:1:0","line":6},"nodeType":"ModifierInvocation","src":"301:8:0","line":6}],"name":"","nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[],"src":"298:2:0","line":6},"returnParameters":{"nodeType":"ParameterList","parameters":[],"src":"310:0:0","line":6},"src":"287:25:0","line":6,"stateMutability":"nonpayable","visibility":"public"}],"src":"269:45:0","line":6},{"baseContracts":[{"baseName":{"name":"A","nodeType":"IdentifierPath","referencedDeclaration":33,"src":"341:1:0","line":7},"nodeType":"InheritanceSpecifier","src":"341:1:0","line":7},{"baseName":{"name":"B","nodeType":"IdentifierPath","referencedDeclaration":59,"src":"344:1:0","line":7},"nodeType":"InheritanceSpecifier","src":"344:1:0","line":7}],"canonicalName":"BaseArgsViaIR","contractKind":"contract","id":84,"linearizedBaseContracts":[84,59,48,33,18],"name":"BaseArgsViaIR","nodeType":"ContractDefinition","nodes":[{"body":{"nodeType":"Block","src":"371:35:0","line":7,"statements":[{"expression":{"arguments":[{"commonType":{"typeIdentifier":"t_uint256","typeString":"uint256"},"leftExpression":{"name":"a","nodeType":"Identifier","referencedDeclaration":22,"src":"380:1:0","line":7,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"BinaryOperation","operator":"==","rightExpression":{"kind":"number","nodeType":"Literal","src":"385:1:0","line":7,"typeDescriptions":{"typeString":"int_const 2","typeIdentifier":"t_rational_2_by_1"},"value":"2"},"src":"380:6:0","line":7,"typeDescriptions":{"typeString":"bool","typeIdentifier":"t_bool"}}],"expression":{"name":"assert","nodeType":"Identifier","referencedDeclaration":-3,"src":"373:6:0","line":7,"typeDescriptions":{"typeString":"function (bool) pure","typeIdentifier":"t_function_assert_pure$_t_bool_$returns$__$"}},"kind":"functionCall","names":[],"nodeType":"FunctionCall","src":"373:14:0","line":7,"tryCall":false,"typeDescriptions":{"typeString":"tuple()","typeIdentifier":"t_tuple$__$"}},"nodeType":"ExpressionStatement","src":"373:14:0","line":7},{"expression":{"arguments":[{"commonType":{"typeIdentifier":"t_uint256","typeString":"uint256"},"leftExpression":{"name":"m","nodeType":"Identifier","referencedDeclaration":37,"src":"396:1:0","line":7,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"BinaryOperation","operator":"==","rightExpression":{"kind":"number","nodeType":"Literal","src":"401:1:0","line":7,"typeDescriptions":{"typeString":"int_const 1","typeIdentifier":"t_rational_1_by_1"},"value":"1"},"src":"396:6:0","line":7,"typeDescriptions":{"typeString":"bool","typeIdentifier":"t_bool"}}],"expression":{"name":"assert","nodeType":"Identifier","referencedDeclaration":-3,"src":"389:6:0","line":7,"typeDescriptions":{"typeString":"function (bool) pure","typeIdentifier":"t_function_assert_pure$_t_bool_$returns$__$"}},"kind":"functionCall","names":[],"nodeType":"FunctionCall","src":"389:14:0","line":7,"tryCall":false,"typeDescriptions":{"typeString":"tuple()","typeIdentifier":"t_tuple$__$"}},"nodeType":"ExpressionStatement","src":"389:14:0","line":7}]},"id":83,"kind":"constructor","modifiers":[{"arguments":[{"arguments":[],"expression":{"name":"inc","nodeType":"Identifier","referencedDeclaration":17,"src":"364:3:0","line":7,"typeDescriptions":{"typeString":"function () returns (uint256)","typeIdentifier":"t_function_internal_nonpayable$__$returns$_t_uint256_$"}},"kind":"functionCall","names":[],"nodeType":"FunctionCall","src":"364:5:0","line":7,"tryCall":false,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}}],"kind":"baseConstructorSpecifier","modifierName":{"name":"A","nodeType":"IdentifierPath","referencedDeclaration":33,"src":"362:1:0","line":7},"nodeType":"ModifierInvocation","src":"362:8:0","line":7}],"name":"","nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[],"src":"359:2:0","line":7},"returnParameters":{"nodeType":"ParameterList","parameters":[],"src":"371:0:0","line":7},"src":"348:58:0","line":7,"stateMutability":"nonpayable","visibility":"public"}],"src":"315:93:0","line":7}],"src":"39:370:0","line":2}
}
"# hash 0x55471a92ba2c91ad
  as Solidity.Examples.RedTeam.Hunt.FrontendImport.BaseArgsViaIR

namespace Solidity.Examples.RedTeam.Hunt.FrontendImport

open Solidity.Frontend
open scoped Solidity.Scoped

/-! ## 1. An immutable assigned through parentheses

    // SPDX-License-Identifier: UNLICENSED
    pragma solidity ^0.8.38;
    contract ParenImmutable {
        uint immutable z;
        constructor() { (z) = 7; }
        /// @custom:key ensures \result == 0
        function get() public view returns (uint) { return z; }
    }

Claim: with solc 0.8.38 `get()` returns 7 (both pipelines), so its `ensures` clause is
false. The import accepts the constructor and `get`, and the clause is proved.

Culprit: `writtenIds` (Solidity/Frontend/SolcJson/Body.lean:1139) collects a write only
when the target is a bare `Identifier`. A `TupleExpression` target is missed, so
`readContract` takes `z` for an immutable nothing writes and inlines its default
(`immutables`, Solidity/Frontend/SolcJson/Contract.lean:1173). Via IR this inlining is
off for a contract with bases (`phasedInits`). The assignment's own target is replaced by
the constant too (`assignText`, Body.lean:1943), and the constructor is still accepted.
Observed outside this file
with the same outcome: the qualified target `C.z = 3`; and the tuple target
`(x, y) = (5, 6)`, where the constructor is refused but the functions that read `x`
and `y` are accepted at 0. Suggested fix: collect every declaration referenced as an
assigned component of the target, through tuples, parentheses and `C.z`. -/

#guard ParenImmutable.report.map (fun r => (r.name, r.status)) ==
  [("constructor", .elaborated), ("get", .elaborated)]

/-- The false clause `\result == 0` of `get`, as the testing API states it, is valid
(solc: `get()` is 7). -/
theorem paren_immutable_spec : Fml.Valid (cspec[ParenImmutable]{ get }) := by
  sol_spec_try

/--
info: 'Solidity.Examples.RedTeam.Hunt.FrontendImport.paren_immutable_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms paren_immutable_spec

/-! ## 2. A callee's parameter named `_ret`

    // SPDX-License-Identifier: UNLICENSED
    pragma solidity ^0.8.38;
    contract ReturnNameParam {
        function id(uint _ret) internal pure returns (uint) { return _ret; }
        /// @custom:key ensures \result == 0
        function get() public pure returns (uint) { return id(5); }
    }

Claim: with solc 0.8.38 `get()` returns 5 (both pipelines), so its `ensures` clause is
false. The import refuses `id` in its own row, for the name `_ret`, but accepts its
caller `get`, and the clause is proved: in the inlined call the return variable, also
named `_ret`, hides the parameter, and `return _ret` returns the default.

Culprit: an unnamed return variable is named `_ret`, or `_ret0`, `_ret1`, … of several
(Solidity/Syntax/Contract.lean:328, `retNames` at Solidity/Frontend/Import.lean:206), and
`renames` (Solidity/Frontend/SolcJson/Contract.lean:154) does not reserve those names.
The precheck that leaves out the callers of a refused function (`badMembers`,
Solidity/Frontend/Import.lean:733) passes `id`; only its later row is refused.
Suggested fix: rename a source local that has one of them, as one named like a state
variable is; and leave a caller out when its callee's row is refused, not only its precheck. -/

#guard ReturnNameParam.report.map (fun r => (r.name, r.status)) ==
  [("id", .unsupported), ("get", .elaborated)]

/-- The false clause `\result == 0` of `get`, as the testing API states it, is valid
(solc: `get()` is 5). -/
theorem return_name_param_spec : Fml.Valid (cspec[ReturnNameParam]{ get }) := by
  sol_spec_try

/--
info: 'Solidity.Examples.RedTeam.Hunt.FrontendImport.return_name_param_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms return_name_param_spec

/-! ## 3. Base-constructor arguments via IR

    // SPDX-License-Identifier: UNLICENSED
    pragma solidity ^0.8.38;
    contract N { uint n; function inc() internal returns (uint) { n = n + 1; return n; } }
    contract A is N { uint a; constructor(uint x) { a = x; } }
    contract M is N { uint m; constructor(uint x) { m = x; } }
    contract B is M { constructor() M(inc()) {} }
    contract BaseArgsViaIR is A, B { constructor() A(inc()) { assert(a == 2); assert(m == 1); } }

Claim: via IR, solc 0.8.38 evaluates the arguments contract by contract, most derived
first: `A`'s, given by `BaseArgsViaIR`, before `M`'s, given by `B`. So `a` is 1, `m` is
2, and the deployment reverts with `Panic(0x01)`. The legacy pipeline evaluates them
along the linearization, so `a` is 2 and `m` is 1, and deploys. The import of the
via-IR fixture succeeds: it has the legacy order. The source semantics has the via-IR
order here (`Source/BaseArgOrder.lean`, `src2`), so two parts of the model disagree.

Culprit: `compositeBody` (Solidity/Frontend/SolcJson/Contract.lean:2056) evaluates the
arguments along the linearization in both pipelines. Suggested fix: under via IR,
order them by the contract that gives them (`ctorArgs`), or refuse arguments with
effects given by more than one contract. -/

/-- The fixture is the via-IR one, and the import reads it so. -/
example : BaseArgsViaIR.evalOrder.binaryLeftToRight = true := by decide

#guard BaseArgsViaIR.report.map (fun r => (r.name, r.status)) == [("constructor", .elaborated)]

/-- The model's deployment succeeds (solc via IR: `Panic(0x01)`). -/
theorem base_args_deploys :
    (Prog.run (State.init BaseArgsViaIR) BaseArgsViaIR.constructor).isOk = true := by
  decide +kernel

/--
info: 'Solidity.Examples.RedTeam.Hunt.FrontendImport.base_args_deploys' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms base_args_deploys

end Solidity.Examples.RedTeam.Hunt.FrontendImport
