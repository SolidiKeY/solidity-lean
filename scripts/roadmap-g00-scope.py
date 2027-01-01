#!/usr/bin/env python3
"""Roadmap G00 reconciliation of the feature manifest and upstream ledger.

Reads docs/solidity-features.json and docs/solidity-upstream-inventory.json
(never writes them; `--write` rewrites only this document's generated block) and prints the G00 ledger as Markdown: every manifest row
and every upstream symbol classified as in-profile, upstream-rejected or
unresolved, the feature combinations, and the owning roadmap groups.

The historical exclusion tiers below are transcribed from the repository
history (docs/feature-work/roadmap-g00-scope.md, "Exclusion evidence").
Tier A, the attributable user decision, is read from the manifest's
`decision` field and confirmed against the "**User decision (date):**"
marker of the section it cites (docs/solidity-scope.md, "User decisions
(2026-10-29)"). `--check` fails if a manifest ID is unowned, an owner
override names an unknown ID or group, an excluded ID has no evidence entry,
a cited decision is not in its record, or an `abstract` row has no Profile Q2
outcome, or a decision cites a question for rows it does not cover.

Usage: python3 scripts/roadmap-g00-scope.py [--check | --write] [--root DIR]
`--write` replaces the generated block of docs/feature-work/roadmap-g00-scope.md;
`--check` also fails if that block is stale.
Standard library only.
"""

import argparse
import collections
import importlib.util
import json
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True  # importing the audit must not leave scripts/__pycache__
_spec = importlib.util.spec_from_file_location(
    "solidity_feature_audit", Path(__file__).resolve().parent / "solidity-feature-audit.py")
audit = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(audit)

# docs/coverage-plan.md names its areas and work packages; these are their IDs here.
PLAN_AREAS = {name: f"G{i:02d}" for i, name in enumerate((
    "Profile and pins|Interface specification|Build measurement|Obligation ledger|Restriction audit|"
    "Frontend specification|EVM specification|Gates and controls|"
    "Lexer|Type syntax|Expression syntax|Statement and unit syntax|Imports and resolution|Static typing|"
    "Inheritance and binding|Admission|"
    "Scalar expressions|Effectful expressions|Aggregates|Control flow and modifiers|Callables|"
    "ABI and exceptions|Source world|Transient, environment and composition|"
    "Unified compiler interface|Primitive values|Expressions and stack discipline|Storage representation|"
    "Storage access|Storage copies|Storage allocation|Environment and builtins|"
    "Memory representation|Allocation|Memory paths|Location copies|Control flow and loops|Internal calls|"
    "Failures and revert data|Transient state|"
    "ABI input and dispatch|ABI output|External calls|Payments|Creation and deployment|Assembly and encoding|"
    "EVM primitive bridge|EVM call and transaction bridge|"
    "Frontend composition|Runtime theorem|Deployment and transactions|Calculus transfer|Differential testing|"
    "SolKey re-pin|Proof reproduction|Final audit").split("|"))}
PLAN_CHILDREN = {f"{parent} — {name}": f"{group}.{i:02d}" for group, (parent, names) in {
    "G18": ("Aggregates", "Declaration graph|Storage aggregates|Memory aggregates|Calldata aggregates|"
            "Conversions and copies|Aggregate composition"),
    "G22": ("Source world", "Typed source calls|Source callbacks|Source creation|Source libraries|World composition"),
    "G24": ("Unified interface", "Slot interface|State interface|Statement interface|Unified entry"),
    "G27": ("Storage representation", "Struct representation|Mapping representation|Array representation|"
            "Recursive representation|Storage composition"),
    "G29": ("Storage copies", "Copy traversal|Clear and alias|Copy composition"),
    "G35": ("Location copies", "Storage to memory|Memory to storage|Calldata copies|Memory copies|"
            "Recursive traversal|Copy composition"),
    "G36": ("Control flow", "Structured flow|General loops|Effectful loop traces"),
    "G37": ("Internal calls", "Call frames|Recursive execution|Function dispatch"),
    "G42": ("External calls", "Self calls|External calls|Callbacks|Libraries|External function values|Call composition"),
    "G44": ("Creation", "Constructor code|Creation artifacts|Create execution"),
    "G45": ("Assembly", "Instruction selection|Stack lowering|Labels and loops|Assembler|Byte encoding|"
            "Assembly composition"),
    "G46": ("EVM bridge", "Numeric EVM bridge|Memory EVM bridge|Storage EVM bridge|Environment EVM bridge|"
            "Hash EVM bridge|Machine composition"),
    "G49": ("Runtime theorem", "Backend composition|Runtime theorem|Coverage and progress"),
    "G50": ("Deployment and transactions", "Deployment theorem|Transactions theorem"),
    "G51": ("Calculus transfer", "Rule soundness|Specification transfer"),
    "G54": ("Proof reproduction", "Clean proof targets|Suite proof targets|Trust and closure"),
}.items() for i, name in enumerate(names.split("|"), 1)}


def plan_text(root):
    """docs/coverage-plan.md with the IDs of its named areas, packages and VM queues."""
    queued = {"transient/environment and composition": "G23"}
    queued.update((k.split(" — ")[1].lower(), v) for k, v in PLAN_CHILDREN.items())
    queued.update((k.lower(), v) for k, v in PLAN_AREAS.items())

    def row(m):
        first = m[1]
        if first in PLAN_CHILDREN:
            return f"| {PLAN_CHILDREN[first]} — {first.split(' — ')[1]} |"
        return f"| {PLAN_AREAS.get(first, first)} |"

    text = (root / "docs/coverage-plan.md").read_text()
    text = re.sub(r"^\| ([^|\n]+) \|", row, text, flags=re.M)
    return re.sub(r"^\| (V\d\d) \| ([^|\n]+) \|", lambda m: f"| {m[1]} | " + ", ".join(
        queued.get(x.strip().lower(), x.strip()) for x in m[2].split(",")) + " |", text, flags=re.M)

# Evidence tiers for each `scope: exclude` row. "B" = named as deliberately
# out of scope in docs/semantic-gaps.md at the root commit c3a3eef, before
# PR #5 (419f8a4) created the manifest; "B-" = only covered
# by a generic clause there; "C" = first appears in 419f8a4. These are the
# history before the decision. Tier "A" is an explicit user-decision marker
# (the repository's convention is "**User decision (date)**",
# docs/kernel-port.md); it is computed by `decision_tier`, not stored here.
EXCLUSION_EVIDENCE = {
    "inlineAssembly": ("B", "inline assembly other than a canonical whole-byte-buffer rethrow"),
    "gasleft": ("B", "`gasleft()`"),
    "gasOption": ("B-", "gas stipends beyond `transfer`/`send` (the `{gas:}` option is not named)"),
    "rawCalldata": ("B", "raw calldata (`msg.data`, `msg.sig`)"),
    "rawReturndata": ("B", "raw returndata"),
    "lowLevelCall": ("B", "low-level `call(data)` with arbitrary bytes"),
    "delegatecall": ("C", "not named before 419f8a4"),
    "lowLevelStaticcall": ("C", "not named before 419f8a4"),
    "selfdestruct": ("B", "`selfdestruct`"),
    "create2Salt": ("B", "`create2` salts"),
    "addressCode": ("B", "`address.code`, `extcodesize`"),
    "addressCodehash": ("C", "not named before 419f8a4"),
    "storageLayout": ("B-", "storage layout (slot numbers, packing); `layout at` not named"),
    "memoryLayout": ("C", "not named before 419f8a4"),
    "transientLayout": ("C", "not named before 419f8a4"),
    "eventLog": ("B", "the log is dropped; argument effects are kept"),
    "machineResources": ("B-", "compiler-verification.md: \"no gas, no stack limit\" (a model property, not a profile decision)"),
    "blockNumber": ("B", "`block.number`"),
    "txOrigin": ("B", "`tx.origin`"),
    "blockBasefee": ("B", "`block.basefee`"),
    "blockCoinbase": ("B-", "generic block-field clause"),
    "blockDifficulty": ("B-", "generic block-field clause"),
    "blockPrevrandao": ("B-", "generic block-field clause"),
    "blockGaslimit": ("B-", "generic block-field clause"),
    "blockChainid": ("B-", "generic block-field clause"),
    "blockBlobbasefee": ("B-", "generic block-field clause"),
    "blockSlotnum": ("B-", "generic block-field clause (Amsterdam-gated; no pinned EVM target accepts it)"),
    "txGasprice": ("B-", "generic block/transaction-field clause"),
    "blockhashBuiltin": ("C", "a builtin, not a field; not named before 419f8a4"),
    "blobhashBuiltin": ("C", "a builtin, not a field; not named before 419f8a4"),
}

# Owners per obligation stage: source definition, syntax/static checking,
# lowering, backend/EVM. Composition owners (S05, G15, G48-G55) own every
# row and are stated once in the document, not repeated here.
CATEGORY_OWNERS = {
    "lexical": ("S00", "G08", "G16", "G25"),
    "types": ("S00 S01", "G09 G13", "G18", "G27 G32"),
    "declarations": ("S00 S01", "G09 G11 G14", "G20", "G40 G44"),
    "expressions": ("S02", "G10 G13", "G16 G17", "G25 G26"),
    "statements": ("S03.01", "G11", "G19", "G36.01"),
    "storage": ("S04.01", "G09 G13", "G18.02", "G27 G28"),
    "calls": ("S03.03", "G10 G14", "G22", "G42"),
    "environment": ("S04.02", "G10 G13", "G23", "G31 G46.04"),
    "builtins": ("S02", "G10 G13", "G16", "G25"),
    "abi": ("S04.02", "G10 G13", "G21", "G40 G41"),
    "metadata": ("S01 S04.02", "G13", "G23", "G31"),
    "semantics": ("S02", "G13", "G16", "G25"),
}

OWNER_OVERRIDES = {
    # lexical
    "pragmaVersion": ("S00", "G08 G11", "—", "—"),
    "pragmaAbicoder": ("S00 S04.02", "G08 G11", "G21", "G40 G41"),
    "pragmaOther": ("S00", "G08 G11", "—", "—"),
    "comments": ("S00", "G08", "—", "—"),
    "identifiers": ("S00 S01", "G08 G12", "G16 G17", "G26"),
    "stringLiterals": ("S00 S02", "G08", "G18.03", "G33"),
    "hexLiterals": ("S00 S02", "G08", "G18.03", "G33"),
    "unicodeLiterals": ("S00 S02", "G08", "G18.03", "G33"),
    # types
    "integerTypes": ("S00 S01", "G09 G13", "G16", "G25"),
    "boolType": ("S00 S01", "G09 G13", "G16", "G25"),
    "addressTypes": ("S00 S01", "G09 G13", "G16", "G25 G42"),
    "fixedBytesTypes": ("S00 S01", "G09 G13", "G16", "G25"),
    "enumTypes": ("S00 S01", "G09 G13", "G16", "G25"),
    "valueTypes": ("S00 S01", "G09 G13", "G16", "G25"),
    "internalFunctionTypes": ("S00 S01", "G09 G13", "G20", "G37.03"),
    "externalFunctionTypes": ("S00 S01 S04.03", "G09 G13", "G20 G22.04", "G42.05"),
    "tupleTypes": ("S00 S01", "G09 G13", "G17", "G26"),
    "mappings": ("S00 S01 S04.01", "G09 G13", "G18.02", "G27.02"),
    "fixedArrays": ("S00 S01 S04.01", "G09 G13", "G18", "G27.03 G32"),
    "dynamicArrays": ("S00 S01 S04.01", "G09 G13", "G18", "G27.03 G32"),
    "dynamicBytesType": ("S00 S01 S04.01", "G09 G13", "G18", "G27.03 G32"),
    "stringType": ("S00 S01 S04.01", "G09 G13", "G18", "G27.03 G32"),
    "structTypes": ("S00 S01 S04.01", "G09 G13", "G18", "G27.01 G32"),
    "recursiveTypes": ("S00 S01 S04.01", "G09 G13", "G18.01", "G27.04 G35.05"),
    "storageLocation": ("S01 S04.01", "G09 G13", "G18.02", "G27 G28"),
    "memoryLocation": ("S01 S04.01", "G09 G13", "G18.03", "G32 G34"),
    "calldataLocation": ("S01 S04.01", "G09 G13", "G18.04", "G35.03 G40 G46.02"),
    # declarations
    "sourceUnits": ("S00", "G11 G12", "G23", "G44"),
    "imports": ("S00", "G11 G12", "G23", "G44.02"),
    "contracts": ("S00 S01", "G11 G14", "G20", "G40 G44"),
    "interfaces": ("S00 S01", "G11 G14", "G20", "G42"),
    "libraries": ("S00 S01 S03.03", "G11 G14", "G22.04", "G42.04 G44.02"),
    "freeFunctions": ("S00 S01", "G11 G12", "G20", "G37"),
    "functions": ("S00 S01 S03", "G11 G13", "G20", "G37 G40"),
    "modifiers": ("S03.02", "G11 G14", "G19", "G36.01 G37"),
    "modifierPlaceholder": ("S03.02", "G11", "G19", "G36.01"),
    "constructors": ("S03.02 S04.04", "G11 G14", "G19 G22.03", "G44.01"),
    "receiveFunction": ("S03.03 S04.04", "G11 G14", "G20", "G40"),
    "fallbackFunction": ("S03.03 S04.04", "G11 G14", "G20", "G40"),
    "stateVariables": ("S01 S04.01", "G09 G11", "G18.02", "G27 G44.01"),
    "constants": ("S01", "G09 G13", "G16", "G25"),
    "immutables": ("S01 S04.03", "G09 G13", "G19", "G44.01"),
    "publicGetters": ("S01 S03.03", "G13 G14", "G20", "G40 G41"),
    "visibility": ("S01", "G11 G14", "G20", "G40"),
    "stateMutability": ("S01 S03.03", "G11 G13", "G20 G22", "G40 G42"),
    "overrideDeclarations": ("S01", "G11 G14", "G20", "G37"),
    "inheritance": ("S01 S03.02", "G11 G14", "G19 G20", "G44.01"),
    "structDeclarations": ("S00 S01", "G09", "G18", "G27.01 G32"),
    "enumDeclarations": ("S00 S01", "G09", "G16", "G25"),
    "valueTypeDeclarations": ("S00 S01", "G09 G13", "G16", "G25"),
    "errorDeclarations": ("S00 S01 S04.02", "G09 G11", "G21", "G38 G41"),
    "eventDeclarations": ("S00 S01", "G09 G11", "G23", "G31"),
    "usingFor": ("S01", "G11 G14", "G20", "G37"),
    "operatorAliases": ("S01", "G11 G13 G14", "G16 G20", "G25 G37"),
    # expressions
    "parentheses": ("S00 S02", "G10", "G16", "G26"),
    "names": ("S01 S02", "G10 G12", "G16 G17", "G26"),
    "memberAccess": ("S02", "G10 G13", "G17 G18", "G26 G28 G34"),
    "indexAccess": ("S02", "G10 G13", "G17 G18", "G26 G28 G34"),
    "rangeAccess": ("S02", "G10 G13", "G18.04 G21", "G35.03"),
    "functionCalls": ("S02 S03.03", "G10 G13", "G20", "G37 G42"),
    "namedArguments": ("S02", "G10 G13", "G20", "G37"),
    "callOptions": ("S02 S03.03", "G10 G15", "G22", "G42 G43 G44.03"),
    "arithmetic": ("S02", "G10 G13", "G16", "G25"),
    "comparisons": ("S02", "G10 G13", "G16", "G25"),
    "bitwise": ("S02", "G10 G13", "G16", "G25"),
    "shifts": ("S02", "G10 G13", "G16", "G25"),
    "unaryArithmetic": ("S02", "G10 G13", "G16", "G25"),
    "increments": ("S02", "G10 G13", "G17", "G26 G28"),
    "assignment": ("S02", "G10 G13", "G17", "G26 G28 G34"),
    "compoundAssignment": ("S02", "G10 G13", "G17", "G26 G28"),
    "shortCircuit": ("S02", "G10", "G17", "G26"),
    "conditional": ("S02", "G10 G13", "G17", "G26"),
    "tupleExpressions": ("S02", "G10 G13", "G17", "G26"),
    "inlineArrays": ("S02", "G10 G13", "G18.03", "G33"),
    "structConstruction": ("S02", "G10 G13", "G18.03", "G33"),
    "newMemory": ("S02 S04.01", "G10 G13", "G18.03", "G33"),
    "deleteExpression": ("S02 S04.01", "G10 G13", "G18.05", "G28 G30 G34"),
    "explicitConversions": ("S01 S02", "G10 G13", "G16 G18.05", "G25 G35"),
    "implicitConversions": ("S01", "G13", "G16 G18.05", "G25 G35"),
    "metaTypeExpression": ("S01", "G10 G13", "G23", "G31"),
    # statements
    "returnStatement": ("S03.01", "G11", "G19", "G36.01 G37"),
    "variableDeclarations": ("S03.01", "G11 G13", "G17 G19", "G26"),
    "expressionStatements": ("S03.01", "G11", "G17", "G26"),
    "uncheckedBlock": ("S02 S03.01", "G11", "G16", "G25"),
    "forStatement": ("S03.01", "G11", "G19", "G36"),
    "whileStatement": ("S03.01", "G11", "G19", "G36"),
    "doWhileStatement": ("S03.01", "G11", "G19", "G36"),
    "emitStatement": ("S03.01 S04.02", "G11", "G23", "G31"),
    "revertStatement": ("S03.01 S04.02", "G11", "G21", "G38"),
    "tryStatement": ("S03.03 S04.03", "G11", "G21 G22", "G38 G42"),
    "catchClauses": ("S03.03 S04.02", "G11", "G21", "G38 G41"),
    "canonicalRethrow": ("S03.01 S04.02", "G11 G15", "G21", "G38"),
    # storage
    "arrayLength": ("S04.01", "G10 G13", "G18", "G28 G34"),
    "arrayPush": ("S04.01", "G10 G13", "G18.02", "G30"),
    "arrayPushReference": ("S04.01", "G10 G13", "G18.02", "G30"),
    "arrayPop": ("S04.01", "G10 G13", "G18.02", "G30"),
    "storageAliasing": ("S04.01", "G13", "G18.02", "G28"),
    "memoryAliasing": ("S04.01", "G13", "G18.03", "G34"),
    "storageCopy": ("S04.01", "G13", "G18.05", "G29"),
    "deleteMappingTails": ("S04.01", "G13", "G18.05", "G29 G30"),
    "danglingReferences": ("S04.01", "G13", "G18.05", "G28 G30"),
    "transientState": ("S04.03", "G09 G13", "G23", "G39 G46.03"),
    "logicalStorageBase": ("S04.01", "G09 G13", "G18.02", "G27.05"),
    # calls
    "internalCalls": ("S03.03", "G10 G14", "G20", "G37"),
    "recursiveCalls": ("S03.03 S03.04", "G10 G14", "G20", "G37.02"),
    "functionValues": ("S03.03", "G10 G13", "G20", "G37.03 G42.05"),
    "extensionCalls": ("S03.03", "G10 G14", "G20", "G37"),
    "externalSelfCalls": ("S03.03", "G10 G14", "G22.01", "G42.01"),
    "externalTypedCalls": ("S03.03 S04.03", "G10 G14", "G22.01", "G42.02"),
    "callbackSemantics": ("S03.03 S04.03", "G13", "G22.02", "G42.03"),
    "externalLibraryCalls": ("S03.03 S04.03", "G10 G14", "G22.04", "G42.04"),
    "sendTransfer": ("S03.03 S04.03", "G10 G13", "G22", "G43"),
    "emptyDataValueCall": ("S03.03 S04.03", "G10 G13", "G22", "G43"),
    "valueOption": ("S03.03 S04.03", "G10 G13", "G22", "G43"),
    "newContract": ("S03.03 S04.04", "G10 G13", "G22.03", "G44.03"),
    "creationTry": ("S03.03 S04.04", "G11 G13", "G22.03", "G44.03"),
    # environment
    "msgSender": ("S04.02", "G10 G13", "G23", "G31 G46.04"),
    "msgValue": ("S04.02", "G10 G13", "G23", "G31 G43"),
    "thisAddress": ("S04.02", "G10 G13", "G23", "G31 G46.04"),
    "addressBalance": ("S04.02 S04.03", "G10 G13", "G23", "G31 G43"),
    "blockTimestamp": ("S04.02", "G10 G13", "G23", "G31 G46.04"),
    # builtins
    "assertBuiltin": ("S02 S04.02", "G10 G13", "G21", "G38"),
    "requireBuiltin": ("S02 S04.02", "G10 G13", "G21", "G38"),
    "revertBuiltin": ("S02 S04.02", "G10 G13", "G21", "G38"),
    "addmodBuiltin": ("S02", "G10 G13", "G16", "G25"),
    "mulmodBuiltin": ("S02", "G10 G13", "G16", "G25"),
    "keccakBuiltin": ("S04.02", "G10 G13", "G23", "G31 G46.05"),
    "sha256Builtin": ("S04.02", "G10 G13", "G23", "G31 G46.05"),
    "ripemd160Builtin": ("S04.02", "G10 G13", "G23", "G31 G46.05"),
    "ecrecoverBuiltin": ("S04.02", "G10 G13", "G23", "G31 G46.05"),
    "bytesConcat": ("S02", "G10 G13", "G18.03", "G33 G35"),
    "stringConcat": ("S02", "G10 G13", "G18.03", "G33 G35"),
    "wrapUnwrap": ("S02", "G10 G13", "G16", "G25"),
    "erc7201Builtin": ("S02 S04.02", "G10 G13", "G23", "G31 G46.05"),
    # metadata
    "typeName": ("S01", "G13", "G23", "G31"),
    "interfaceId": ("S01", "G13", "G23", "G31"),
    "functionSelector": ("S01 S04.02", "G13", "G23", "G31 G40"),
    "functionAddress": ("S04.03", "G13", "G22.04", "G42.05"),
    "errorEventSelector": ("S01 S04.02", "G13", "G23", "G31"),
    "typeBounds": ("S01", "G13", "G16", "G25"),
    "creationCode": ("S04.02", "G13", "G23", "G44.02"),
    "runtimeCode": ("S04.02", "G13", "G23", "G44.02"),
    # semantics
    "checkedArithmetic": ("S02", "G13", "G16", "G25"),
    "uncheckedArithmetic": ("S02", "G13", "G16", "G25"),
    "exactConstants": ("S01", "G13", "G16", "G25"),
    "evaluationOrder": ("S02 S03", "G13", "G16 G17", "G26"),
    "defaultInitialization": ("S02 S04.01", "G13", "G18", "G30 G33"),
    "referenceCopyRules": ("S04.01", "G13", "G18.05", "G29 G35"),
    "panicCodes": ("S04.02", "G13", "G21", "G38"),
    "revertPayloads": ("S04.02", "G13", "G21", "G38 G41"),
    "rollback": ("S03.04 S04.03", "G13", "G21 G22", "G38 G39 G47"),
    "termination": ("S03.04", "G13", "G19", "G36.03 G37.02 G49.03"),
    "typeValidation": ("S01", "G13", "—", "—"),
    "featureDetection": ("S05", "G15", "—", "—"),
    "nonpayableEntry": ("S04.04", "G13", "G22.05", "G40 G43"),
    "abiEntryValidation": ("S04.02", "G13", "G21", "G40"),
    "constructorLifetime": ("S04.04", "G14", "G22.03", "G44 G50.01"),
    "staticCallRestriction": ("S03.03 S04.03", "G13", "G22", "G42.02 G42.05"),
    "worldAssumptions": ("S04.03", "G13", "G22", "G47"),
    # Profile Q6 (user decision 2026-10-29): full support. Ranges are whole roadmap
    # waves; the sibling fixed-point-semantics task designs the semantics.
    "fixedPoint": ("S00 S01 S02", "G08–G15", "G16–G23", "G24–G47"),
}

# Rejections: a precise refusal is an obligation for every
# non-profile row whatever its evidence (S00: "Include syntax outside the
# profile for precise rejection"; G15: exact profile classification).
# Owners: S00 G15 for "exclude" (observation side: G01/G06), S00 G08 G11 G15 for "upstream".
REJECTIONS = {
    "exclude": "precise refusal",
    "upstream": "match the pinned compiler's acceptance boundary",
}
REJECTION_NOTES = {
    "blockSlotnum": " (Amsterdam-gated; no pinned EVM target accepts it)",
    "eventLog": " (the log is dropped; argument effects are kept)",
}
STAGES = ("source", "syntax", "lowering", "backend")

# G00 supplement (the ledger file is not edited): the symbols the canonical
# rethrow `assembly { revert(add(d, 32), mload(d)) }` needs. The ledger maps
# them to `inlineAssembly` only, which would leave this in-profile row's
# syntax unowned.
RETHROW_SYMBOLS = {
    "parserRules": ["yulBlock", "yulStatement", "yulExpression", "yulFunctionCall", "yulPath", "yulLiteral"],
    "lexerRules": ["Assembly", "AssemblyLBrace", "YulEVMBuiltin", "YulIdentifier", "YulDecimalNumber",
                   "YulLParen", "YulRParen", "YulComma", "YulRBrace", "YulWS"],
    "yulBuiltins": ["revert", "add", "mload"],
    "compilerTokens": ["Assembly"],
}

# Upstream-incomplete rather than invalid: the obligation is solc's exact
# acceptance boundary, not blanket rejection (Q6 in the document).
# `fixedPoint` was the only entry; Profile Q6 moved it into the profile.
UPSTREAM_NOTES = {}

DECISION_MARKER = "**User decision ({date}):**"
# The question each decided scope must cite and its permitted outcomes. The
# Profile Q1 decision ("All 30 confirmed") covers exactly the rows of
# EXCLUSION_EVIDENCE; a later exclusion needs a decision of its own.
DECISIONS = {
    "exclude": ("G00 Q1", {"approvedExclusion"}),
    "abstract": ("G00 Q2", {"approved", "replace", "provedSpecialCase", "followsG01"}),
}
DECIDED_ROWS = {"G00 Q1": set(EXCLUSION_EVIDENCE), "G00 Q6": {"fixedPoint"},
                "G00 Q4 (revised)": {"evaluationOrder", "pragmaAbicoder"}}

GROUPS = ({f"S0{i}" for i in range(6)} | {f"G{i:02d}" for i in range(56)})

# Combinations the scope document names: one source construct whose
# classification needs several feature IDs. "in" parts are owned; "out" parts
# are exclusions (approved by Profile Q1).
COMBINATIONS = [
    ("`f{value:v,gas:g}(…)`", ["callOptions", "valueOption"], ["gasOption"], "G15 G22 G43"),
    ("`new C{salt:s,value:v}(…)`", ["callOptions", "newContract", "valueOption"], ["create2Salt"], "G15 G22.03 G44.03"),
    ("byte-oriented `fallback(bytes calldata) returns (bytes memory)`", ["fallbackFunction"], ["rawCalldata", "rawReturndata"], "G15 G20 G40"),
    ("`emit E(args)` under a log-observing property", ["emitStatement", "eventDeclarations"], ["eventLog"], "G15 G23 G31"),
    ("`assembly { revert(add(d,32), mload(d)) }` vs any other assembly", ["canonicalRethrow"], ["inlineAssembly"], "G15 G21 G38"),
    ("`(bool ok,) = a.call{value:v}(\"\")` vs `a.call(data)`", ["emptyDataValueCall", "callOptions", "valueOption"], ["lowLevelCall", "rawReturndata"], "G15 G22 G43"),
    ("literal `layout at` base vs physical layout", ["logicalStorageBase"], ["storageLayout"], "G09 G15 G27.05"),
    ("`T transient x` vs physical transient slots", ["transientState"], ["transientLayout"], "G15 G23 G39"),
    ("loops/recursion vs gas/stack exhaustion", ["termination", "recursiveCalls"], ["machineResources"], "G01 G36.03 G37.02 G49.03"),
    ("`send`/`transfer` vs exact stipend", ["sendTransfer"], ["gasOption", "machineResources"], "G15 G22 G43"),
    ("`type(C).creationCode`/`runtimeCode` vs `address.code`", ["creationCode", "runtimeCode"], ["addressCode", "addressCodehash"], "G15 G44.02"),
    ("`block.timestamp` vs other `block.*`/`tx.*` members and hashes", ["blockTimestamp"],
     ["blockCoinbase", "blockDifficulty", "blockPrevrandao", "blockNumber", "blockGaslimit", "blockChainid",
      "blockBasefee", "blockBlobbasefee", "blockSlotnum", "txOrigin", "txGasprice", "blockhashBuiltin",
      "blobhashBuiltin"], "G15 G23"),
    ("`msg.sender`/`msg.value` vs `msg.data`/`msg.sig`", ["msgSender", "msgValue"], ["rawCalldata"], "G15 G23"),
    ("`msg.data[4:]` (slice of raw calldata)", ["rangeAccess", "calldataLocation"], ["rawCalldata"], "G15 G21"),
    ("`catch (bytes memory d)` vs raw low-level return bytes", ["catchClauses", "revertPayloads"], ["rawReturndata"], "G15 G21 G38"),
    ("`view` external call vs low-level `staticcall`", ["staticCallRestriction", "externalTypedCalls"], ["lowLevelStaticcall"], "G15 G42"),
    ("linked library call vs `delegatecall`", ["externalLibraryCalls"], ["delegatecall"], "G15 G42.04"),
]


DOC = "docs/feature-work/roadmap-g00-scope.md"
BEGIN = "<!-- BEGIN generated by scripts/roadmap-g00-scope.py -->"
END = "<!-- END generated by scripts/roadmap-g00-scope.py -->"


def load(root):
    features = json.loads((root / "docs/solidity-features.json").read_text())
    ledger = json.loads((root / "docs/solidity-upstream-inventory.json").read_text())
    plan = plan_text(root)
    children = set(re.findall(r"^\| ([SG]\d\d\.\d\d) —", plan, re.M))
    return features, ledger, children


def targets_of(kind, name, targets):
    if name in RETHROW_SYMBOLS.get(kind, ()) and "canonicalRethrow" not in targets:
        return list(targets) + ["canonicalRethrow"]
    return targets


def decision_section(root, record):
    """The lines of the section a decision's `record` (path#anchor) names."""
    path, _, anchor = record.partition("#")
    if not anchor or not (root / path).is_file():
        return None
    lines = (root / path).read_text().splitlines()
    slug = lambda h: re.sub(r"[^a-z0-9 -]", "", h.lower()).replace(" ", "-")
    heads = [i for i, l in enumerate(lines) if l.startswith("#") and slug(l.lstrip("#").strip()) == anchor]
    if len(heads) != 1:
        return None
    out = []
    for line in lines[heads[0] + 1:]:
        if line.startswith("#"):
            break
        out.append(line)
    return "\n".join(out)


def decision_tier(root, feature):
    """"A" when the row cites a user decision whose record carries the marker
    and the question's table row; otherwise None."""
    d = feature.get("decision")
    if not d:
        return None
    section = decision_section(root, d["record"])
    if section is None or DECISION_MARKER.format(date=d["date"]) not in section \
            or f"| {audit.printed(d['question'])} " not in section:
        return None
    return "A"


def g00_status(scope, decided=False):
    if scope == "exclude":
        return "excluded" if decided else "unresolved"
    return {"model": "in-profile", "abstract": "in-profile", "upstream": "upstream-rejected"}[scope]


def expand(cell):
    """Owner tokens of a cell; `Gaa–Gbb` stands for every group in the range."""
    toks = []
    for tok in cell.split():
        m = re.fullmatch(r"G(\d\d)–G(\d\d)", tok)
        toks += [f"G{i:02d}" for i in range(int(m[1]), int(m[2]) + 1)] if m and m[1] < m[2] else [tok]
    return [t for t in toks if t != "—"]


def owners(feature):
    return OWNER_OVERRIDES.get(feature["id"], CATEGORY_OWNERS.get(feature["category"]))


def check(root, features, ledger, children):
    errors = []
    for f in features["features"]:
        if "decision" in f and decision_tier(root, f) != "A":
            errors.append(f"{f['id']}: decision {f['decision']['question']} not found in {f['decision']['record']}")
        d = f.get("decision") or {}
        if f["scope"] in DECISIONS:
            q, outcomes = DECISIONS[f["scope"]]
            if d.get("question") != q or d.get("outcome") not in outcomes:
                errors.append(f"{f['id']}: {f['scope']} row needs a {q} decision with an outcome in {sorted(outcomes)}")
        if d.get("question") in DECIDED_ROWS and f["id"] not in DECIDED_ROWS[d["question"]]:
            errors.append(f"{f['id']}: {d['question']} does not cover this row")
    for q, rows in DECIDED_ROWS.items():
        cited = {f["id"] for f in features["features"] if (f.get("decision") or {}).get("question") == q}
        for key in sorted(rows - cited):
            errors.append(f"{key}: no {q} decision cited")
    for kind, names in RETHROW_SYMBOLS.items():
        for name in names:
            if name not in ledger["symbols"].get(kind, {}):
                errors.append(f"rethrow supplement: unknown symbol {kind}.{name}")
    ids = {f["id"] for f in features["features"]}
    for key in list(OWNER_OVERRIDES) + list(EXCLUSION_EVIDENCE):
        if key not in ids:
            errors.append(f"unknown feature ID {key}")
    for name, ins, outs, own in COMBINATIONS:
        for key in ins + outs:
            if key not in ids:
                errors.append(f"combination {name}: unknown ID {key}")
        for key in outs:
            if key in ids and next(f for f in features["features"] if f["id"] == key)["scope"] != "exclude":
                errors.append(f"combination {name}: {key} is not excluded")
        for key in ins:
            if key in ids and next(f for f in features["features"] if f["id"] == key)["scope"] not in ("model", "abstract"):
                errors.append(f"combination {name}: {key} is not in profile")
    groups_used = set()
    for row in list(OWNER_OVERRIDES.values()) + list(CATEGORY_OWNERS.values()):
        for cell in row:
            if re.search(r"–", cell) and not all(re.fullmatch(r"G\d\d(–G\d\d)?|[SG]\d\d(\.\d\d)?", x) for x in cell.split()):
                errors.append(f"malformed owner cell {cell}")
            groups_used.update(expand(cell))
    for _, _, _, own in COMBINATIONS:
        groups_used.update(own.split())
    for g in groups_used:
        if g.split(".")[0] not in GROUPS or ("." in g and g not in children):
            errors.append(f"unknown group or work package {g}")
    for f in features["features"]:
        if f["scope"] in ("model", "abstract"):
            o = owners(f)
            if o is None or len(o) != 4 or not all(o) or o[0] == "—" or o[1] == "—":
                errors.append(f"no source/syntax owner for in-profile {f['id']}")
        if f["scope"] == "exclude" and f["id"] not in EXCLUSION_EVIDENCE:
            errors.append(f"no evidence entry for excluded {f['id']}")
    symbol_ids = {x for kind in ledger["symbols"].values() for xs in kind.values() for x in xs}
    for key in symbol_ids - ids:
        errors.append(f"ledger symbol maps to unknown ID {key}")
    return errors


def symbol_status(targets, status):
    kinds = {status[t] for t in targets}
    if len(kinds) == 1:
        return kinds.pop()
    if "in-profile" in kinds:
        for k in ("unresolved", "excluded"):
            if k in kinds:
                return "combination-" + k
        return "combination-upstream"
    return "nonprofile-mixed"


def report(root, features, ledger):
    rows = features["features"]
    tier = {f["id"]: decision_tier(root, f) for f in rows}
    status = {f["id"]: g00_status(f["scope"], tier[f["id"]] == "A") for f in rows}
    scope = {f["id"]: f["scope"] for f in rows}
    out = []
    emit = out.append
    up = features["upstream"]
    emit(f"Manifest pin: `{up['repository']}` `{up['tag']}` `{up['commit']}`, "
         f"{len(up['sources'])} inspected files; ledger commit `{ledger['commit']}`.")
    emit("")
    emit("### Counts")
    emit("")
    emit("| status | manifest scope | rows |")
    emit("|---|---|---|")
    for (st, sc), n in sorted(collections.Counter((status[f["id"]], f["scope"]) for f in rows).items()):
        emit(f"| {st} | {sc} | {n} |")
    emit(f"| **total** | | **{len(rows)}** |")
    emit("")
    current = collections.Counter((f["scope"], f["current"]) for f in rows)
    emit("Current implementation statuses (informative; `fixedPoint` is "
         "model/missing by user decision): "
         + ", ".join(f"{s}/{c} {n}" for (s, c), n in sorted(current.items())) + ".")
    emit("")
    sym = collections.Counter()
    per_kind = collections.defaultdict(lambda: collections.defaultdict(list))
    for kind, table in ledger["symbols"].items():
        for name, targets in table.items():
            st = symbol_status(targets_of(kind, name, targets), status)
            sym[st] += 1
            per_kind[kind][st].append(name)
    emit("| upstream symbols | count |")
    emit("|---|---|")
    for st, n in sorted(sym.items()):
        emit(f"| {st} | {n} |")
    emit(f"| **total** | **{sum(sym.values())}** |")
    emit("")
    unmapped = sorted(set(scope) - {x for t in ledger["symbols"].values() for xs in t.values() for x in xs})
    emit(f"Manifest rows with no ledger symbol (semantic requirements, enumerated by hand): "
         f"{len(unmapped)} — " + ", ".join(f"`{u}`" for u in unmapped) + ".")
    emit("")
    emit("### Manifest rows")
    emit("")
    emit("The obligation column names the stages with a row-specific obligation (source definition, syntax "
         "and static checking, lowering, backend and EVM), or the refusal an out-of-profile row needs.")
    emit("")
    emit("| ID | category | scope | status | evidence | obligation |")
    emit("|---|---|---|---|---|---|")
    for f in sorted(rows, key=lambda f: (status[f["id"]], f["category"], f["id"])):
        st = status[f["id"]]
        d = f.get("decision")
        if st == "in-profile":
            o = owners(f)
            ev = "in profile" + (" (abstraction)" if f["scope"] == "abstract" else "")
            if d:
                ev += ": " if f["scope"] == "abstract" else "; settings: " if d["outcome"] == "twoPipelines" else "; "
                ev += f"`{d['outcome']}`"
            emit(f"| `{f['id']}` | {f['category']} | {f['scope']} | {st} | {ev} | {', '.join(s for s, c in zip(STAGES, o) if c != '—')} |")
        elif st in ("excluded", "unresolved"):
            ev = f"user decision (`{d['outcome']}`)" if st == "excluded" else ": ".join(EXCLUSION_EVIDENCE[f["id"]])
            emit(f"| `{f['id']}` | {f['category']} | {f['scope']} | {st} | {ev} | {REJECTIONS['exclude']}{REJECTION_NOTES.get(f['id'], '')} |")
        elif f["id"] in UPSTREAM_NOTES:
            emit(f"| `{f['id']}` | {f['category']} | {f['scope']} | {st} | {UPSTREAM_NOTES[f['id']]} | {REJECTIONS['upstream']} |")
        else:
            emit(f"| `{f['id']}` | {f['category']} | {f['scope']} | {st} | upstream pin | {REJECTIONS['upstream']} |")
    emit("")
    emit("### Upstream symbols by kind")
    emit("")
    for kind in ledger["symbols"]:
        parts = []
        for st in ("in-profile", "combination-unresolved", "combination-excluded", "combination-upstream",
                   "unresolved", "excluded", "nonprofile-mixed", "upstream-rejected"):
            names = per_kind[kind].get(st)
            if names:
                parts.append(f"{st} ({len(names)}): " + ", ".join(f"`{n}`" for n in sorted(names)))
        emit(f"- **{kind}** — " + "; ".join(parts))
    emit("")
    emit("### Ledger combinations (symbols mapped to in-profile and non-profile rows)")
    emit("")
    emit("| kind | symbol | in-profile IDs | other IDs |")
    emit("|---|---|---|---|")
    for kind, table in ledger["symbols"].items():
        for name, targets in sorted(table.items()):
            targets = targets_of(kind, name, targets)
            if symbol_status(targets, status).startswith("combination"):
                ins = [t for t in targets if status[t] == "in-profile"]
                oth = [t for t in targets if status[t] != "in-profile"]
                mark = " (supplement)" if name in RETHROW_SYMBOLS.get(kind, ()) else ""
                emit(f"| {kind} | `{name}`{mark} | {', '.join(ins)} | {', '.join(oth)} |")
    emit("")
    emit("### Named feature combinations")
    emit("")
    emit("| construct | in-profile IDs | excluded IDs |")
    emit("|---|---|---|")
    for name, ins, outs, own in COMBINATIONS:
        emit(f"| {name} | {', '.join(ins)} | {', '.join(outs)} |")
    return "\n".join(out)


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--root", default=str(Path(__file__).resolve().parent.parent))
    args = ap.parse_args()
    features, ledger, children = load(Path(args.root))
    errors = check(Path(args.root), features, ledger, children)
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    doc = Path(args.root) / DOC
    text = doc.read_text()
    start, end = text.index(BEGIN) + len(BEGIN), text.index(END)
    block = "\n" + report(Path(args.root), features, ledger) + "\n"
    if args.write:
        doc.write_text(text[:start] + block + text[end:])
        return 0
    if args.check:
        if text[start:end] != block:
            print(f"{DOC}: generated block is stale (run --write)", file=sys.stderr)
            return 1
        n = sum(1 for f in features["features"] if f["scope"] in ("model", "abstract"))
        a = sum(1 for f in features["features"] if f["scope"] == "exclude" and decision_tier(Path(args.root), f) == "A")
        print(f"roadmap-g00: {len(features['features'])} rows, {n} in-profile owned, "
              f"{len(EXCLUSION_EVIDENCE)} exclusions with evidence entries ({a} tier A), "
              f"{len(COMBINATIONS)} named combinations; 0 errors")
        return 0
    print(report(Path(args.root), features, ledger))
    return 0


if __name__ == "__main__":
    sys.exit(main())
