"""Actual scalar storage importer mutations, with unmodified controls and reduced witnesses."""
import json
import os
import re
from pathlib import Path
import subprocess
import sys
import tempfile
from solidity_differential.engine import MUTANT_BUILD_TIMEOUT, HarnessError, command, write_json
from solidity_differential.mutations import release, snapshot

MUTANTS = {
    'import-event-scratch-competing-guard': (
        'if scratchArgument && guardedArguments.size > 1 then',
        'if false then'),
    'denote-custom-error-fixed-bytes-signature': (
        '| .bytesN n => if 0 < n && n < 32 then some s!"bytes{n}" else none',
        '| .bytesN n => if 0 < n && n < 32 then some "bytes32" else none'),
    'import-string-event-data-before-indexed-guard': (
        'unless kind == "Identifier" || kind == "Literal" do\n        failAt argument "event data arguments before an indexed argument must be variables or literals"',
        'unless true do\n        failAt argument "event data arguments before an indexed argument must be variables or literals"'),
    # `<param>.slot` of a top-level struct one slot off, and of a mapping-indexed
    # struct without its keys: both read and write the wrong storage word.
    'import-storage-struct-param-slot-top': (
        '    return (#[], .literal info.slot)',
        '    return (#[], .literal (info.slot + 1))'),
    'import-storage-struct-param-slot-keyed': (
        '  computeSPathBaseSlot path info 0 at_\n\nprivate def scalarMappingRead',
        '  return (#[], .literal info.slot)\n\nprivate def scalarMappingRead'),
    'import-encoding-arg-super-revert-guard': (
        '        resolveSuperFn? env (seen.head? <|> env.stack.head?) id',
        '        some id'),
    'denote-custom-error-signed-signature': (
        '| .intN bits => if 0 < bits && bits ≤ 256 && bits % 8 == 0 then some s!"int{bits}" else none',
        '| .intN bits => if 0 < bits && bits ≤ 256 && bits % 8 == 0 then some s!"uint{bits}" else none'),
    'import-bare-empty-revert': ('return #[.revertEmpty]',
                               'return #[.require (.literal 0) "mutated bare revert payload"]'),
    'import-dynamic-revert-string-selector': ('[.literal (0x08c379a0 * 2 ^ 224)]',
                                              '[.literal (0x08c379a1 * 2 ^ 224)]'),
    'import-dynamic-revert-string-order': (
        'return condition.pre ++ buffer.pre |>.push (.ite condition.expr [] revertStmts.toList)',
        'return condition.pre.push (.ite condition.expr [] (buffer.pre ++ revertStmts).toList)'),
    'import-void-fallthrough': ('out := out.push .stop', 'out := out.push (.require (.literal 0) "mutated void return") |>.push .stop'),
    'denote-scalar-sibling-mask': ('let cleared := Verity.Core.Uint256.and current (Verity.Core.Uint256.not shiftedMaskNat)', 'let cleared := Verity.Core.Uint256.and current 0'),
    'import-scalar-read': ('pure { pre, expr := .storage name }', 'pure { pre, expr := .literal 0 }'),
    'import-scalar-slot': ('slot := some slot, packedBits, isTransient }', 'slot := some (slot + 1), packedBits, isTransient }'),
    'import-scalar-offset': ('some { offset, width }', 'some { offset := if width == 128 then 128 - offset else offset, width }'),
    'import-scalar-write': ('return (pre ++ value.pre).push (.setStorage name stored)', 'return (pre ++ value.pre).push (.setStorage name (.literal 0))'),
    'import-scalar-delete': ('          return ← lowerStorageBytesWrite name pre target right\n      markField name\n      let value ← if deleting then pure ({ pre := #[], expr := .literal 0 } : Val) else do', '          return ← lowerStorageBytesWrite name pre target right\n      markField name\n      let value ← if deleting then pure ({ pre := #[], expr := .literal 1 } : Val) else do'),
}

MUTANTS.update({'import-mapping-layout': ('if width == 256 then none else some { offset := 0, width }',
                           'if width == 256 then none else some { offset := 1, width }'),
 'import-mapping-read-one': ('Expr.structMember field key "__solidity_value"',
                             'Expr.structMember field (.literal 0) "__solidity_value"'),
 'import-mapping-read-two': ('Expr.structMember2 field key1 key2 "__solidity_value"',
                             'Expr.structMember2 field key2 key1 "__solidity_value"'),
 'import-mapping-write-one': ('Stmt.setStructMember (splitSPathField field).1 key "__solidity_value" value',
                              'Stmt.setStructMember (splitSPathField field).1 key "__solidity_value" (.literal 0)'),
 'import-mapping-write-two': ('Stmt.setStructMember2 (splitSPathField field).1 key1 key2 "__solidity_value" value',
                              'Stmt.setStructMember2 (splitSPathField field).1 key2 key1 "__solidity_value" value'),
 'import-mapping-delete': ('    unless info.scalarMapping && info.keyCount == count do\n      failAt target "only scalar mapping values are writable"\n    markField name\n    let value ← if deleting then pure ({ pre := #[], expr := (.literal 0 : Expr) } : Val) else do', '    unless info.scalarMapping && info.keyCount == count do\n      failAt target "only scalar mapping values are writable"\n    markField name\n    let value ← if deleting then pure ({ pre := #[], expr := (.literal 1 : Expr) } : Val) else do'),
 'import-mapping-bool-literal': ('| "true" => pure 1', '| "true" => pure 0'),
 'import-mapping-bool-read': ('if info.booleanMapping then Expr.logicalNot (.logicalNot read) else read', 'if info.booleanMapping then Expr.logicalNot read else read')})


MUTANTS.update({
    'import-logical-and-branch': ('then Stmt.ite a.expr rhs.toList []', 'then Stmt.ite a.expr [] rhs.toList'),
    'import-logical-or-branch': ('else Stmt.ite a.expr [] rhs.toList', 'else Stmt.ite a.expr rhs.toList []'),
    'import-logical-initial-value': ('a.pre.push (.letVar dest a.expr)', 'a.pre.push (.letVar dest (.logicalNot a.expr))'),
    # Swaps pipeline evaluation order of arithmetic binary ops with stateful internal helpers (#3050).
    'import-stateful-binary-swap-order': (
        '  if hasStatefulArithmetic then\n    if env.viaIR then\n',
        '  if hasStatefulArithmetic then\n    if !env.viaIR then\n'),
    # Drops pre-call letVar capture of the left operand before a stateful right operand (#3050).
    'import-stateful-binary-drop-hoist': (
        '  if hasStatefulArithmetic then\n    if env.viaIR then\n      let leftCap ← captureAssignedValue left\n',
        '  if hasStatefulArithmetic then\n    if env.viaIR then\n      let leftCap := left\n'),
    # Reverses positional scalar argument evaluation order on stateful multi-arg helper calls (#3050).
    'import-stateful-call-args-swap-order': (
        '      let orderedArgPre := vals.foldl\n        (fun acc v => match v with | .scalar s => acc ++ s.pre | _ => acc) #[]\n',
        '      let orderedArgPre := vals.foldl\n        (fun acc v => match v with | .scalar s => s.pre ++ acc | _ => acc) #[]\n'),
})


MUTANTS.update({
    'import-event-converted-binding': ('value := { pre := value.pre.push (.letVar binding value.expr), expr := .localVar binding }', 'value := { pre := value.pre.push (.letVar binding (.literal 0)), expr := .localVar binding }'),
    'import-event-indexed': ('kind := if indexed then .indexed else .unindexed', 'kind := .unindexed'),
    'import-event-drop': ('pure (pre.push (.emit name values))', 'pure pre'),
    'import-event-values': ('pure (pre.push (.emit name values))', 'pure (pre.push (.emit name (values.map (fun _ => .literal 0))))'),
    'import-event-signature': ('failAt declaration "anonymous events are unsupported"\n  let name ← mStr (← mField declaration "name")',
        'failAt declaration "anonymous events are unsupported"\n  let originalName ← mStr (← mField declaration "name")\n  let name := originalName ++ "Mutated"'),
    'observe-event-word': ('| .uint256 | .bytes32 => pure (value % 2^256)', '| .uint256 | .bytes32 => pure 0'),
    'observe-event-narrow': ('pure (value % 2^bits)', 'pure 0'),
    'observe-event-address': ('| .address => pure (value % 2^160)', '| .address => pure 0'),
    'observe-event-bool': ('| .bool => pure (if value == 0 then 0 else 1)', '| .bool => pure (if value == 0 then 1 else 0)'),
    # Dispatches every overload call to the first FunctionSpec sharing `name` instead of the
    # 4-byte selector match: diverges on `credit(address,uint256,uint256)` (#3052).
    'sequence-overloaded-first-candidate': (
        '        pure (some selected.1)\n',
        '        pure (some (candidates.headD selected.1))\n'),
    # Allows a base contract's virtual implementation to overwrite a derived contract's
    # override during C3 candidate collection: diverges on overridden `compute(uint256)` (#3052).
    'import-overloaded-inheritance-override-dedup': (
        '      if !effective[idx]!.implemented && cand.implemented then\n        effective.set! idx cand\n',
        '      if cand.implemented then\n        effective.set! idx cand\n'),
})


MUTANTS.update({
    'import-if-root-swap': ('            (lowerRootStatements · stmtIsTail)\n          out := out ++ condition.pre |>.push (.ite condition.expr (yesSetup ++ yesOut).toList\n            noOut.toList)', '            (lowerRootStatements · stmtIsTail)\n          out := out ++ condition.pre |>.push (.ite condition.expr noOut.toList\n            (yesSetup ++ yesOut).toList)'),
    'import-if-root-else-drop': ('            (lowerRootStatements · stmtIsTail)',
                                 '            (fun _ => lowerRootStatements #[] stmtIsTail)'),
    'import-if-helper-swap': ('let branch := Stmt.ite condition.expr (assign yesPre yesResult).toList\n            (assign noPre noResult).toList',
                              'let branch := Stmt.ite condition.expr (assign noPre noResult).toList\n            (assign yesPre yesResult).toList'),
    'import-if-helper-guard-swap': ('(.ite condition.expr yesPre.toList noPre.toList) ++ tail',
                                    '(.ite condition.expr noPre.toList yesPre.toList) ++ tail'),
})

MUTANTS.update({
    # Skips zero-fill length on Yul `calldatacopy(dst, calldatasize(), len)` (#3045).
    'import-yul-arena-zero-fill-skip': (
        '            |>.push (.calldatacopy dstAtom.expr .calldatasize lenAtom.expr)\n',
        '            |>.push (.calldatacopy dstAtom.expr .calldatasize (.literal 0))\n'),
    # Drops free-memory pointer (`0x40`) update on arena bump/align/reset (#3045).
    'import-yul-arena-free-ptr-update-drop': (
        '                out := out ++ valAtom.pre |>.push (.mstore (.literal 64) valAtom.expr)\n',
        '                out := out ++ valAtom.pre\n'),
})

# An address immutable assigned from a constructor argument read as the contract's own
# address: the rule this slice replaces.
MUTANTS.update({
    'import-immutable-self-address': (
        '      | _ => Expr.immutable name\n',
        '      | _ => Expr.contractAddress\n'),
    # Reading a constructor-assigned `address(this)` immutable as `Expr.contractAddress` agrees on
    # direct calls and diverges behind a `DELEGATECALL` proxy (killed by proxy A/B/C).
    'import-immutable-self-address-shortcut': (
        'then ImmutableBinding.installed .contractAddress else .argument',
        'then ImmutableBinding.read .contractAddress else .argument'),
})
# Scalar immutables: an installed inline initializer must be evaluated at deployment, a
# constructor argument must be the immutable's own value, and a literal initializer read.
MUTANTS.update({
    'import-immutable-scalar-installed-zero': (
        '    | .installed init => immutables := immutables.push { name, ty, init }',
        '    | .installed _ => immutables := immutables.push { name, ty, init := .literal 0 }'),
    'import-immutable-scalar-argument-shift': (
        'immutables := immutables.push { name, ty, init := .constructorArg ctorParams.size }',
        'immutables := immutables.push { name, ty, init := .constructorArg 0 }'),
    'import-immutable-scalar-initializer-zero': (
        '            | some (value, false) => pure (some (.read value))',
        '            | some (_, false) => pure (some (.read (.literal 0)))'),
    # Declaring every immutable's constructor parameter `uint256` drops the compiled
    # constructor's ABI validation; the run's reverting-constructor-word control deploys
    # dirty narrow words, which then no longer revert on the compiled route.
    'import-immutable-scalar-argument-uncleaned': (
        '        ctorParams := ctorParams.push { name, ty }',
        '        ctorParams := ctorParams.push { name, ty := .uint256 }'),
    # Not counting `++`/`--` as writes reads `X = 1; X++` as 1 and `X--` from 0 as 0.
    'import-immutable-scalar-increment-unwritten': (
        'if ["delete", "++", "--"].contains ((optStr j "operator").getD "") then',
        'if ["delete"].contains ((optStr j "operator").getD "") then'),
    # Scanning only constructors misses `SEEDED`, written by another immutable's initializer.
    'import-immutable-scalar-initializer-write-missed': (
        '    out := out ++ (env.contractNodes.find? cid |>.getD #[])',
        '    out := out ++ ((env.contractNodes.find? cid |>.getD #[]).filter '
        '(optStr · "kind" == some "constructor"))'),
})
# Namespaced storage struct members: a member outside the slice keeps the slot solc
# assigns it, and a two-key mapping member's inner mapping is at keccak256(key . slot).
MUTANTS.update({
    'import-namespaced-opaque-slot': (
        '      currWord := currWord + 1\n      opaqueMemberNames := opaqueMemberNames.push mName',
        '      opaqueMemberNames := opaqueMemberNames.push mName'),
    'import-namespaced-inner-mapping-order': (
        'Stmt.mstore (.literal 0) key.expr,\n'
        '              Stmt.mstore (.literal 32) memberSlot,',
        'Stmt.mstore (.literal 32) key.expr,\n'
        '              Stmt.mstore (.literal 0) memberSlot,'),
    'import-namespaced-inner-mapping-member': (
        '| .rawSlot _ baseSlot => pure (#[], rawStructMemberSlot baseSlot mapInfo.wordOffset)',
        '| .rawSlot _ baseSlot => pure (#[], rawStructMemberSlot baseSlot (mapInfo.wordOffset + 1))')})
# Array-valued mapping members of a raw-slot (ERC-7201) struct: the last key selects the array
# at keccak256(key . (base + offset)) (NamespacedMappingArraySequence).
MUTANTS.update({
    'import-namespaced-array-mapping-key-order': (
        'Stmt.mstore (.literal 0) key.expr,\n'
        '              Stmt.mstore (.literal 32) (rawStructMemberSlot baseSlot mapInfo.wordOffset),\n'
        '              Stmt.letVar leafSlot',
        'Stmt.mstore (.literal 32) key.expr,\n'
        '              Stmt.mstore (.literal 0) (rawStructMemberSlot baseSlot mapInfo.wordOffset),\n'
        '              Stmt.letVar leafSlot'),
    'import-namespaced-array-mapping-level-dropped': (
        '(.rawSlot 0 (.localVar leafSlot)) dynInfo',
        '(.rawSlot 0 (rawStructMemberSlot baseSlot mapInfo.wordOffset)) dynInfo'),
    'import-namespaced-array-mapping-neighbour-member': (
        'Stmt.mstore (.literal 32) (rawStructMemberSlot baseSlot mapInfo.wordOffset),\n'
        '              Stmt.letVar leafSlot',
        'Stmt.mstore (.literal 32) (rawStructMemberSlot baseSlot (mapInfo.wordOffset + 1)),\n'
        '              Stmt.letVar leafSlot')})
# Mapping members of a raw-slot (ERC-7201) struct behind three and four keys: the first two levels
# swapped (when their key types agree), the first level dropped, and the member after it
# (NamespacedMappingKeysSequence, whose keys are permutations of each other). `bytes`/`string`
# values: tail slots kept by a shorter value or by `delete`, and a storage copy in the wrong
# direction (NamespacedMappingBytesSequence).
MUTANTS.update({
    'import-namespaced-mapping-keys-swapped': (
        '      let base ← lowerRef baseExpression\n'
        '      let indexExpression ← mField j "indexExpression"\n'
        '      let baseTy ← mType baseExpression\n',
        '      let ownIndex ← mField j "indexExpression"\n'
        '      let outerIndex := (field? baseExpression "indexExpression").getD .null\n'
        '      let sameKeyType := outerIndex != .null &&\n'
        '        (← try some <$> mType outerIndex catch _ => pure none) == some (← mType ownIndex)\n'
        '      let swap := sameKeyType && (← mType j).startsWith "mapping(" &&\n'
        '        optStr baseExpression "nodeType" == some "IndexAccess" &&\n'
        '        (field? baseExpression "baseExpression").bind (optStr · "nodeType") == some "MemberAccess"\n'
        '      let indexExpression ← if swap then mField baseExpression "indexExpression" else pure ownIndex\n'
        '      let base ← lowerRef (if swap then baseExpression.setObjVal! "indexExpression" ownIndex\n'
        '        else baseExpression)\n'
        '      let baseTy ← mType baseExpression\n'),
    'import-namespaced-mapping-keys-level-dropped': (
        'Stmt.letVar innerBase (.keccak256 (.literal 0) (.literal 64))]',
        'Stmt.letVar innerBase (if innerKeyTypes.isEmpty then .keccak256 (.literal 0) (.literal 64) else memberSlot)]'),
    'import-namespaced-mapping-keys-neighbour-member': (
        '| .rawSlot _ baseSlot => pure (#[], rawStructMemberSlot baseSlot mapInfo.wordOffset)',
        '| .rawSlot _ baseSlot => pure (#[], rawStructMemberSlot baseSlot\n'
        '                  (mapInfo.wordOffset + if innerKeyTypes.isEmpty then 0 else 1))'),
    'import-namespaced-mapping-bytes-write-tail': (
        '            .letVar clearCount (.sub (.localVar oldSlotCount) (.localVar newSlotCount)),',
        '            .letVar clearCount (.literal 0),'),
    'import-namespaced-mapping-bytes-delete-tail': (
        '    .forEach clearIdx (.localVar oldSlotCount) [',
        '    .forEach clearIdx (.literal 0) ['),
    'import-namespaced-mapping-bytes-copy-direction': (
        'return srcPre ++ pre ++ (← lowerStorageBytesCopyFromStorage slotExpr srcSlot)',
        'return srcPre ++ pre ++ (← lowerStorageBytesCopyFromStorage srcSlot slotExpr)')})
# A partly modelled `T[]` member of a raw-slot (ERC-7201) struct counted as no slot or as two, the
# member packed behind an external function pointer moved (NamespacedStructArrayMemberSequence), and
# `delete` of a whole `T[]` whose struct has a `string`, which would leave its data slots.
MUTANTS.update({
    'import-namespaced-struct-array-member-zero-slots': (
        '      currWord := currWord + 1\n      dynamicArrays := dynamicArrays.push {',
        '      currWord := currWord + (if lengthOnly then 0 else 1)\n      dynamicArrays := dynamicArrays.push {'),
    'import-namespaced-struct-array-member-two-slots': (
        '      currWord := currWord + 1\n      dynamicArrays := dynamicArrays.push {',
        '      currWord := currWord + (if lengthOnly then 2 else 1)\n      dynamicArrays := dynamicArrays.push {'),
    'import-namespaced-struct-array-member-neighbour-shift': (
        'optStr typeNode "visibility" == some "external" then some 24',
        'optStr typeNode "visibility" == some "external" then some 20'),
    # Only the two outermost dimensions of an array counted.
    'import-namespaced-struct-array-member-dimension-count': (
        '(dim.toNat? :: dims)', '(if dims.length < 2 then dim.toNat? :: dims else dims)'),
    'import-namespaced-struct-array-member-delete-guard': (
        '            if dynInfo.lengthOnly then failAt target dynInfo.lengthOnlyReason\n            if deleting then',
        '            if deleting then'),
    # A struct copied to memory whose `bytes` word points at the data, not at the length.
    'import-storage-text-struct-local-member-header': (
        '        modify fun e => { e with suppressHeaderedBytes := false }\n        let headered',
        '        let headered'),
    'import-storage-text-struct-return-enum-range': (
        'atom (← storageEnumRead mNode (← memberRead #[] path mName right))',
        'atom (← memberRead #[] path mName right)'),
    'import-storage-text-struct-tuple-guard': (
        '                  if isStorageTyped cTy then\n', '                  if false then\n'),
    'import-storage-text-struct-assembly-guard': (
        'vars.all (fun v => ((optStr v "name").getD "").endsWith ".slot")', 'true')})
# A storage `bytes`/`string` value copied to memory before a later helper argument (via-IR) or a
# later component of a returned tuple has run (StorageBytesConversionOrderSequence).
MUTANTS.update({
    'import-storage-bytes-conversion-argument': (
        '    | (.storageBytes _ _, i) => args.size > 1 && !(receiverFirst && i == 0) &&\n',
        '    | (.storageBytes _ _, i) => args.size > 1 && false && !(receiverFirst && i == 0) &&\n'),
    # The arguments behind an attached receiver are converted where they stand.
    'import-storage-bytes-conversion-behind-receiver': (
        '    | (.storageBytes _ _, i) => args.size > 1 && !(receiverFirst && i == 0) &&\n',
        '    | (.storageBytes _ _, i) => args.size > 1 && !receiverFirst &&\n'),
    # Under via-IR the receiver of an attached call is converted late, like the other arguments.
    'import-storage-bytes-conversion-receiver': (
        '  let receiverFirst := (← get).viaIR && attached\n', '  let receiverFirst := false\n'),
    'import-storage-bytes-conversion-tuple': (
        '                    pre := pre ++ refPre\n'
        '                    copies := copies.push (ptrSnap, sizeSnap, rty == "bytes", name, slot, c)\n',
        '                    let rawBuf ← lowerStorageBytesRead #[] name slot c\n'
        '                    let buf ← if rty == "bytes" then ensureHeaderedBytes rawBuf else pure rawBuf\n'
        '                    pre := pre ++ refPre ++ buf.pre ++\n'
        '                      #[.letVar ptrSnap buf.pointer, .letVar sizeSnap buf.size]\n')})
# Fixed-size array members of a raw-slot (ERC-7201) struct: each takes ceil(N / perWord)
# words from a fresh slot, its elements sit at a computed word and lane, and an index >= N
# raises Panic(0x32) (StructFixedArrayMemberSequence).
MUTANTS.update({
    'import-raw-fixed-array-words': (
        '          currWord := currWord + (length + perWord - 1) / perWord\n',
        '          currWord := currWord + length / perWord\n'),
    'import-raw-fixed-array-bound': (
        '  .ite (.lt indexExpr (.literal arrInfo.length)) [] [.panicCode (.literal 0x32)]',
        '  .ite (.lt indexExpr (.literal (arrInfo.length + 1))) [] [.panicCode (.literal 0x32)]'),
    'import-raw-fixed-array-lane': (
        '    else Expr.shr (.mul (.mod indexExpr (.literal perWord)) (.literal bits)) rawWord\n'
        '  let masked := if bits < 256',
        '    else Expr.shr (.mul (.div indexExpr (.literal perWord)) (.literal bits)) rawWord\n'
        '  let masked := if bits < 256'),
    'import-raw-fixed-array-member-slot': (
        '          readRawFixedArrayElement pre (rawStructMemberSlot baseSlot arrInfo.wordOffset) arrInfo index',
        '          readRawFixedArrayElement pre (rawStructMemberSlot baseSlot (arrInfo.wordOffset + 1)) arrInfo index'),
    'import-raw-fixed-array-write-slot': (
        '        (rawStructMemberSlot baseSlot arrInfo.wordOffset) arrInfo index value.expr deleting',
        '        (rawStructMemberSlot baseSlot (arrInfo.wordOffset + 1)) arrInfo index value.expr deleting')})
# A `while` loop whose only progress divides its unsigned local by a constant >= 2 runs as
# `bits` guarded iterations.
MUTANTS.update({
    'import-dividing-while-bound': (
        'return some #[.forEach loopVar (.literal bits) [.ite condVal.expr bodyOut.toList []]]',
        'return some #[.forEach loopVar (.literal (bits / 4)) [.ite condVal.expr bodyOut.toList []]]'),
    'import-dividing-while-guard': (
        'return some #[.forEach loopVar (.literal bits) [.ite condVal.expr bodyOut.toList []]]',
        'return some #[.forEach loopVar (.literal bits) bodyOut.toList]')})
# Corrupt positional bindings, or admit a permutation with two distinct panic paths.
MUTANTS.update({
    'import-named-arguments-binding': (
        'call.setObjVal! "arguments" (.arr sorted)',
        'call.setObjVal! "arguments" (.arr (if args.size == 2 then args else sorted))'),
    'import-named-arguments-order-guard': (
        '(summaries.filter (!·.2)).size ≤ 1',
        '(summaries.filter (!·.2)).size ≤ operands.size')})
# A reverting `string` / `bytes` helper beside a calldata `abi.encode` argument, which is
# validated only while encoding, stays rejected.
MUTANTS.update({
    'import-abi-encode-string-helper-calldata-guard': (
        'if otherIdx != argIdx && (← mType args[otherIdx]!).contains "calldata" then',
        'if false then'),
    'import-abi-encode-string-helper-concat-guard': (
        'if revertingConcatIn (← get) [] arg then',
        'if false then'),
    'import-abi-encode-string-helper-storage-guard': (
        'if otherIdx != argIdx && (← mType args[otherIdx]!).contains " storage" then',
        'if false then'),
    # A string literal against a declared `bytesN` component (`hex"0f"` as the `bytes1` of
    # an `eip712Domain()` return tuple) encoded as a dynamic `string` instead of its static
    # head word: the fixture's `read()` returns a different tuple.
    'import-abi-encode-string-helper-literal-fixed-bytes': (
        'return (← mType args[argIdx]!).startsWith "literal_string " &&',
        'return false &&'),
    # Event data is encoded by the arguments' own types: a string literal for a `bytesN`
    # parameter stays rejected.
    'import-abi-encode-string-helper-event-literal-guard': (
        'if (← mType argument).startsWith "literal_string " && (fixedBytesWidth? ty).isSome then',
        'if false then')})
# `x++` / `--m[k]` / `x = v` as call and `abi.encode` arguments: each sibling is bound at its
# own position (both solc pipelines evaluate the arguments left to right), and a hashed
# assignment encoding stays rejected where its siblings are walked out of order.
MUTANTS.update({
    'import-assignment-argument-encode-snapshot': (
        '      if ordered && !(word matches .literal _) then',
        '      if false then'),
    'import-assignment-argument-call-capture': (
        '      if sequence then\n        -- Even a bare local must capture',
        '      if false then\n        -- Even a bare local must capture'),
    'import-assignment-argument-concat-guard': (
        'if statefulAbiEncodeIn arg env || (!sourceOrder && assignmentAbiEncodeIn arg) then',
        'if statefulAbiEncodeIn arg env then'),
    'import-assignment-argument-hash-guard': (
        'if !ordered && (statefulAbiEncodeIn j (← get) || assignmentAbiEncodeIn j) then',
        'if !ordered && statefulAbiEncodeIn j (← get) then')})
# `assert(c)` reverts with Panic(0x01), and a discarded expression statement is still
# evaluated: its checks (`10 / y;`, an enum conversion `Mode(y);`) keep their panics.
MUTANTS.update({
    'import-assert-panic-code': (
        'return condition.pre.push (.ite condition.expr [] [.panicCode (.literal 0x01)])',
        'return condition.pre.push (.ite condition.expr [] [.revertEmpty])'),
    'import-discarded-value-evaluate': (
        '      return (← atom (← lowerExpr expression)).pre\n  | "FunctionCall" =>',
        '      return #[]\n  | "FunctionCall" =>'),
    'import-discarded-conversion-evaluate': (
        '      return (← atom (← lowerExpr expression)).pre\n  | _ => failAt expression',
        '      return #[]\n  | _ => failAt expression')})
# A storage array push panics with 0x41 once the length reaches 2^64, as solc's does, for
# value and struct elements; and not one element earlier or later.
MUTANTS.update({
    'import-push-length-guard-value': (
        '    pushLengthGuard lenVal.expr,\n    .letVar newLen (.add lenVal.expr (.literal 1)),\n'
        '    writeLenStmt,\n    .mstore (.literal 0) slotExpr,\n'
        '    .letVar baseDataSlot (.keccak256 (.literal 0) (.literal 32))\n  ] ++ writeStmts',
        '    .letVar newLen (.add lenVal.expr (.literal 1)),\n'
        '    writeLenStmt,\n    .mstore (.literal 0) slotExpr,\n'
        '    .letVar baseDataSlot (.keccak256 (.literal 0) (.literal 32))\n  ] ++ writeStmts'),
    'import-push-length-guard-struct': (
        '  let mut stmts : Array Stmt := #[\n    pushLengthGuard lenVal.expr,\n',
        '  let mut stmts : Array Stmt := #[\n'),
    'import-push-length-bound': (
        '.ite (.lt oldLen (.literal (2 ^ 64))) [] [.panicCode (.literal 0x41)]',
        '.ite (.lt oldLen (.literal (2 ^ 64 + 1))) [] [.panicCode (.literal 0x41)]')})
# A one-key mapping state variable of structs passed to a `mapping(K => S) storage` helper
# parameter is that variable: `m[k]` in the helper is `entries[k]` (StoragePointerMappingHelperSequence).
# The slot mutant binds the parameter one slot off, through the raw-slot route; the guard mutants
# drop the value-type gate and the Yul-name erasure, so their exact negative controls import.
MUTANTS.update({
    'import-storage-pointer-mapping-helper-slot': (
        '          vals := vals.push (.storagePath 0 (.zero name) pre)\n',
        '          let some decl := (← get).stateVars.find? (← refInt arg).toNat\n'
        '            | failAt arg "mapping state variable declaration"\n'
        '          let valSid := (← refInt (← mField (← mField decl "typeName") "valueType")).toNat\n'
        '          vals := vals.push (.storagePath valSid (.rawSlot valSid (.literal (info.slot + 1))) pre)\n'),
    'import-storage-pointer-mapping-helper-value-guard': (
        '          unless info.keyCount == 1 && (info.scalarMapping || valueTy.startsWith "struct ") &&\n'
        '              !info.bytesStorage && info.fixedArrayLength.isNone &&\n'
        '              info.dynamicArrayElemType.isNone && info.dynamicArrayStructId.isNone &&\n'
        '              info.thirdKeyMapping.isNone && !valueTy.contains "[" && !valueTy.contains "mapping(" do\n',
        '          unless true do\n'),
    'import-scalar-mapping-helper-nested-guard': (
        '          unless info.keyCount == 1 && (info.scalarMapping || valueTy.startsWith "struct ") &&\n'
        '              !info.bytesStorage && info.fixedArrayLength.isNone &&\n'
        '              info.dynamicArrayElemType.isNone && info.dynamicArrayStructId.isNone &&\n'
        '              info.thirdKeyMapping.isNone && !valueTy.contains "[" && !valueTy.contains "mapping(" do\n',
        '          unless true do\n'),
    'import-scalar-mapping-helper-slot': (
        '          vals := vals.push (.storagePath 0 (.zero name) pre)\n',
        '          vals := vals.push (.storagePath 0 (if info.scalarMapping then .rawSlot 0 (.literal (info.slot + 1)) else .zero name) pre)\n'),
    'import-storage-pointer-mapping-helper-yul-slot-guard': (
        '              yul := yul.erase pname |>.erase s!"{pname}.slot"\n',
        '              yul := yul.erase pname\n'),
    'import-struct-fixed-array-slot': (
        '    if rawInfo.wordCount == 1 then idxExpr else Expr.mul idxExpr (.literal rawInfo.wordCount)',
        '    if rawInfo.wordCount == 1 then idxExpr else idxExpr'),
    'import-struct-fixed-array-base-slot': (
        '  let slotExpr := if baseSlot == 0 then wordOff else Expr.add (.literal baseSlot) wordOff',
        '  let slotExpr := if baseSlot == 0 then wordOff else wordOff'),
    'import-struct-fixed-array-bound': (
        '    .ite (.lt idxExpr (.literal length)) [] [oobStmt],',
        '    .ite (.lt idxExpr (.literal (length + 1))) [] [oobStmt],'),
    'import-struct-fixed-array-tuple-order': (
        'deferredTargetWrites := deferredTargetWrites ++ writeStmts.reverse',
        'assigns := assigns ++ writeStmts'),
    'import-struct-fixed-array-elem-storage-guard': (
        '        if ← isStructFixedArrayElementExpr init then\n          failAt d "storage pointer to a struct fixed storage array element is outside this slice"',
        '        if false then\n          failAt d "storage pointer to a struct fixed storage array element is outside this slice"'),
    'import-struct-fixed-array-member-kind-guard': (
        '            rawInfo.subStructs.isEmpty && rawInfo.bytesMembers.isEmpty &&',
        '            true && rawInfo.bytesMembers.isEmpty &&')})
# `string` / `bytes memory` among several helper results (#2844): one mutant per binding
# site (helper result slots, the initial empty buffer, the return capture, the tuple
# declaration and the tuple assignment); MultiReturnBufferSequence observes each.
MUTANTS.update({
    'import-multi-return-buffer-result-slot': (
        'results := results.push (ptr, rty, rname != "") |>.push (len, "uint256", rname != "")',
        'results := results.push (ptr, rty, rname != "") |>.push (ptr, "uint256", rname != "")'),
    'import-multi-return-buffer-initial-size': (
        '      pre := pre ++ #[.letVar ptr (.literal 96), .letVar len (.literal 0)]\n      if rname != "" then\n        -- A named result is a rebindable buffer',
        '      pre := pre ++ #[.letVar ptr (.literal 96), .letVar len (.literal 1)]\n      if rname != "" then\n        -- A named result is a rebindable buffer'),
    'import-multi-return-buffer-return-size': (
        'pre := pre ++ buf.pre ++ #[.letVar ptrSnap buf.pointer, .letVar sizeSnap buf.size]',
        'pre := pre ++ buf.pre ++ #[.letVar ptrSnap buf.pointer, .letVar sizeSnap (.literal 0)]'),
    'import-multi-return-buffer-declaration-size': (
        'out := out ++ #[.letVar pointer retExpr, .letVar size sizeExpr]',
        'out := out ++ #[.letVar pointer retExpr, .letVar size retExpr]'),
    'import-multi-return-buffer-assignment-size': (
        'assigns := assigns ++ #[.assignVar ptrBinding ptrExpr, .assignVar sizeBinding sizeExpr]',
        'assigns := assigns ++ #[.assignVar ptrBinding ptrExpr]'),
})
# Assignment evaluates and captures the right-hand side before the target's keys and index
# (solc, legacy and via-IR). Each mutant puts one site's key prelude back first.
MUTANTS.update({
    'import-assign-order-dynamic-array': (
        'writeStorageDynamicArrayElement (value.pre ++ pre) fieldName slotExpr elemTy index value.expr deleting',
        'writeStorageDynamicArrayElement (pre ++ value.pre) fieldName slotExpr elemTy index value.expr deleting'),
    'import-assign-order-mapping': (
        '    return (value.pre ++ pre).push (write expr)',
        '    return (pre ++ value.pre).push (write expr)'),
    'import-assign-order-mapping-compound': (
        '\n    return (rhsVal.pre ++ pre).push (.letVar lhsVar read)',
        '\n    return (pre ++ rhsVal.pre).push (.letVar lhsVar read)'),
    'import-assign-order-struct-dynamic-array': (
        'writeStorageDynamicArrayElement (value.pre ++ pre ++ slotPre)',
        'writeStorageDynamicArrayElement (pre ++ value.pre ++ slotPre)'),
    'import-assign-order-struct-mapping': (
        'writeStructMappingElement (value.pre ++ pre) path mapInfo key value.expr deleting target',
        'writeStructMappingElement (pre ++ value.pre) path mapInfo key value.expr deleting target'),
    # These sites already emit the right-hand side first; the mutants drop its capture, so a
    # bare local right-hand side is read after `i++` in the index.
    'import-assign-order-dynamic-array-compound': (
        '      let rhsVal ← captureAssignedValue (← lowerRhs ty)\n      let lhsVal ← readStorageDynamicArrayElement pre fieldName',
        '      let rhsVal ← lowerRhs ty\n      let lhsVal ← readStorageDynamicArrayElement pre fieldName'),
    'import-assign-order-struct-dynamic-array-compound': (
        '      let rhsVal ← captureAssignedValue (← lowerRhs ty)\n      let (slotPre, arrSlot) ← resolveStructDynamicSlot',
        '      let rhsVal ← lowerRhs ty\n      let (slotPre, arrSlot) ← resolveStructDynamicSlot'),
    'import-assign-order-raw-struct': (
        'let value ← captureAssignedValue (← atom (← lowerConverted mInfo.ty right))',
        'let value ← atom (← lowerConverted mInfo.ty right)'),
    'import-assign-order-raw-struct-compound': (
        '          let rhsVal ← captureAssignedValue (← lowerRhs ty)\n          let lhsVal ← readRawStructScalar pre baseSlot mInfo',
        '          let rhsVal ← lowerRhs ty\n          let lhsVal ← readRawStructScalar pre baseSlot mInfo'),
    'import-assign-order-struct-mapping-compound': (
        '      let rhsVal ← captureAssignedValue (← lowerRhs ty)\n      let lhsVal ← readStructMappingElement pre path',
        '      let rhsVal ← lowerRhs ty\n      let lhsVal ← readStructMappingElement pre path'),
    'import-assign-order-whole-struct': (
        '  let mut out := if valueFirst then valuePre ++ pre else pre ++ valuePre\n',
        '  let mut out := pre ++ valuePre\n'),
    # A storage struct source is read at the copy, after the target's keys.
    'import-assign-order-whole-struct-reference': (
        '  let valueFirst := !pre.isEmpty && isValue\n',
        '  let valueFirst := !pre.isEmpty\n'),
    # A helper returning a storage struct pointer is a reference, not a value.
    'import-assign-order-whole-struct-storage-pointer': (
        '  | "FunctionCall" => return !(← isStorageTyped j)\n',
        '  | "FunctionCall" => return true\n'),
    # A storage branch of a memory-typed conditional is copied when the conditional runs.
    'import-assign-order-whole-struct-storage-branch': (
        '        if ← isStorageTyped b then return true\n',
        '        if ← isStorageTyped b then return false\n')})
# `string` values and storage struct sources (StructCopyWriteOrderSequence): a `string` value is
# built before the target's keys; a storage struct source's slot (and keys) before them and its
# members after them. Each mutant restores one site's previous order.
MUTANTS.update({
    'import-copy-order-string-value': (
        '  return buf.pre ++ capture ++ pre ++ stmts\n',
        '  return pre ++ buf.pre ++ capture ++ stmts\n'),
    'import-copy-order-raw-struct-source': (
        '    let mut out := if source?.isSome then slotPre ++ pre ++ rhsPre else rhsPre ++ pre\n',
        '    let mut out := if source?.isSome then slotPre ++ rhsPre ++ pre else rhsPre ++ pre\n'),
    'import-copy-order-struct-source-slot': (
        '  out := slotPre ++ out\n',
        '  out := if source?.isSome then pre ++ slotPre ++ valuePre else out\n'),
    'import-copy-order-struct-source-key-capture': (
        '        pure (#[.letVar name e], .localVar name)\n',
        '        pure (#[], e)\n'),
    # Located rejections: a reference conditional and a keyed storage `string` source beside
    # a target key prelude.
    'import-copy-order-struct-conditional-guard': (
        '  if (← mKind stripped) == "Conditional" && !(← isStructValueSource stripped) &&\n      (← keyOrderObservable pre target stripped rightFirst) then\n',
        '  if false then\n'),
    'import-copy-order-storage-bytes-source-guard': (
        '  if ((← mType right).splitOn " storage").length > 1 && (← mKind right) != "Identifier" &&\n      (← keyOrderObservable pre target right) then\n',
        '  if false then\n'),
    # Without effects in the target's keys, the order is still observable when both the keys
    # and the right-hand side can revert.
    'import-copy-order-reverting-source-guard': (
        '  return !(← orderInert right)\n',
        '  return false\n')})
# Narrow `T[] calldata` arrays copied to memory (CalldataNarrowArrayCopy*Sequence): legacy codegen
# cleans each element of the copy, via-IR validates it. `-legacy` mutants run on the solc 0.8.10
# (legacy) fixture, `-viair` ones on the 0.8.34 (via-IR) fixture; `clean-*` drop one cleanup.
MUTANTS.update({
    'import-narrow-copy-helper-legacy': (
        '            (legacyClean := !(← get).viaIR)\n',
        '            (legacyClean := false)\n'),
    'import-narrow-copy-helper-viair': (
        '            (legacyClean := !(← get).viaIR)\n',
        '            (legacyClean := true)\n'),
    'import-narrow-copy-return-legacy': (
        '          let legacyCopy := memoryCopy && !arr.inMemory && !(← get).viaIR\n',
        '          let legacyCopy := false\n'),
    'import-narrow-copy-return-viair': (
        '          let legacyCopy := memoryCopy && !arr.inMemory && !(← get).viaIR\n',
        '          let legacyCopy := memoryCopy && !arr.inMemory\n'),
    'import-narrow-copy-clean-bool': (
        '    | .bool => .logicalNot (.logicalNot value)\n',
        '    | .bool => value\n'),
    'import-narrow-copy-clean-mask': (
        '        if bound < 2^256 then .bitAnd value (.literal (bound - 1)) else value\n',
        '        if bound < 2^256 then value else value\n'),
    'import-narrow-copy-clean-pad': (
        '  if rightPadMask != 0 then .bitAnd value (.literal (2^256 - 1 - rightPadMask))\n',
        '  if rightPadMask != 0 then value\n'),
    # Legacy ABI coder v1 copies the words raw: located rejections at both sites.
    'import-narrow-copy-v1-helper-guard': (
        '          if !(← get).viaIR && (← get).abiCoderV1 &&\n              AbiLowering.legacyCleanNarrows descriptor.abiKind padMask then\n',
        '          if false then\n'),
    'import-narrow-copy-v1-return-guard': (
        '        if memoryCopy && !(← get).viaIR && (← get).abiCoderV1 then\n',
        '        if false then\n')})
# Encoding arguments (EncodingArgumentOrderSequence): the concat builtins evaluate their
# arguments left to right, and a storage `bytes` / `string` argument of a multi-argument
# encoding is read after every argument has run, at the slot its keys had at its position.
# Each mutant restores one site's previous behaviour or drops a guard.
MUTANTS.update({
    'import-encoding-order-concat-source-order': (
        '  for idx in List.range args.size do\n    let arg := args[idx]!\n',
        '  for idx in (if sourceOrder then List.range args.size else (List.range args.size).reverse) do\n'
        '    let arg := args[idx]!\n'),
    'import-encoding-order-packed-storage-deferral': (
        '    if args.size > 1 then\n      if let some (refPre, name, slot) ← deferredStorageBytesArgument? args idx then\n',
        '    if false then\n      if let some (refPre, name, slot) ← deferredStorageBytesArgument? args idx then\n'),
    'import-encoding-order-abi-encode-storage-deferral': (
        '        if args.size > 1 then\n          if let some (refPre, name, slot) ← deferredStorageBytesArgument? args argIdx then\n',
        '        if false then\n          if let some (refPre, name, slot) ← deferredStorageBytesArgument? args argIdx then\n'),
    # The reference (keys, index checks) stays at the argument's position; the mutant lowers
    # the whole argument again at the read, so its keys see a later argument's writes.
    'import-encoding-order-storage-key-position': (
        '    let buffer ← lowerStorageBytesRead #[] name slot arg\n',
        '    let _ := (name, slot)\n    let buffer ← lowerEncodedBytes arg\n'),
    # Located rejections: a storage conditional before a sibling that can revert, and a calldata
    # array before a deferred storage read.
    'import-encoding-order-storage-conditional-guard': (
        '        unless ← orderInert later do\n          failAt arg "storage bytes/string encoding argument',
        '        unless true do\n          failAt arg "storage bytes/string encoding argument'),
    'import-encoding-order-calldata-array-guard': (
        '            if otherIdx != argIdx && otherTy.contains "calldata" &&\n                ((scalarArrayElement? otherTy).isSome || otherTy.startsWith "struct ") then\n',
        '            if false then\n')})
# Modifiers whose `_;` sits in a branch or appears more than once are lowered by substitution
# (#2846): ModifierPlaceholderSequence (via-IR), ModifierPlaceholderLegacySequence (legacy).
MUTANTS.update({
    # The #2882 bug: the body runs whether or not the modifier's condition holds.
    'import-modifier-placeholder-skip-condition': (
        "            pure ([Stmt.ite c yes' no'], ny + nn)\n",
        "            pure (yes' ++ [Stmt.ite c [] no'], ny + nn)\n"),
    # Only the first `_;` of a modifier runs the body (`_; _;` runs it once).
    'import-modifier-placeholder-body-once': (
        '        modify fun e => { e with placeholderMarkers := e.placeholderMarkers + 1 }\n'
        '        let tailStmts ← kRest\n'
        '        pure (#[Stmt.letVar marker (.literal 0)] ++ tailStmts)\n',
        '        let first := env.placeholderMarkers == 0\n'
        '        modify fun e => { e with placeholderMarkers := 1 }\n'
        '        let tailStmts ← kRest\n'
        '        pure ((if first then #[Stmt.letVar marker (.literal 0)] else #[]) ++ tailStmts)\n'),
    # via-IR return variables keep the previous copy's value.
    'import-modifier-placeholder-ir-reset': (
        '    let resets := if (← get).viaIR then retBindings.map fun (b, _) => Stmt.assignVar b (.literal 0) else #[]\n',
        '    let resets : Array Stmt := #[]\n'),
    # Legacy return variables restart at zero at each `_;`.
    'import-modifier-placeholder-legacy-shared': (
        '    let resets := if (← get).viaIR then retBindings.map fun (b, _) => Stmt.assignVar b (.literal 0) else #[]\n',
        '    let resets := retBindings.map fun (b, _) => Stmt.assignVar b (.literal 0)\n'),
    # The body's tail `return` no longer assigns the return variables.
    'import-modifier-placeholder-tail-return': (
        '  | .returnValues values => assign values\n',
        '  | .returnValues _ => pure init\n'),
    # A single-`_;` modifier inside a substituted chain runs its post-statements first.
    'import-modifier-placeholder-simple-order': (
        '        pure (pre ++ inner ++ post)\n',
        '        pure (pre ++ post ++ inner)\n'),
    # Located rejections: a body that assigns a parameter (legacy shares it across the copies,
    # via-IR does not) and a body with inline assembly.
    'import-modifier-placeholder-parameter-write-guard': (
        '      if assigned.contains p.id then\n        failAt fn s!"assigning parameter',
        '      if false then\n        failAt fn s!"assigning parameter'),
    'import-modifier-placeholder-assembly-guard': (
        '    if containsNodeKind "InlineAssembly" body then\n      failAt fn "inline assembly in a function whose modifier',
        '    if false then\n      failAt fn "inline assembly in a function whose modifier'),
})
# Modifiers on roots and helpers in a forwarded `(bool, bytes memory)` tuple call tree (#2803):
# `ForwardedTupleModifiersSequence` observes pre/post ordering and via-IR substituted resets.
MUTANTS.update({
    # Run the root modifier's post-`_;` epilogue before the forwarded helper call.
    'import-forwarded-tuple-modifier-post-before-call': (
        '  return pre ++ post ++ ret\n',
        '  return post ++ pre ++ ret\n'),
    # Omit via-IR return-variable resets across substituted `_;` copies on a forwarded tuple.
    'import-forwarded-tuple-substituted-ir-reset': (
        '      let tupleResets := if (← get).viaIR then\n'
        '          #[Stmt.assignVar scalarBinding (.literal 0), Stmt.assignVar ptrBinding (.literal 0),\n'
        '            Stmt.assignVar sizeBinding (.literal 0)]\n'
        '        else #[]\n',
        '      let tupleResets : Array Stmt := #[]\n'),
})
# An empty storage array push() writes nothing, as solc's does: the new element keeps what
# its slot held and `x = a.push()` reads it; push(v) keeps a struct's padding bits.
MUTANTS.update({
    'import-empty-push-zero-fill-value': (
        '  let mut writeStmts : Array Stmt := #[]\n',
        '  let mut writeStmts : Array Stmt ←\n'
        '    writeStorageDynamicArrayElementAtUnchecked baseDataSlot elemTy lenVal.expr (.literal 0) true\n'),
    'import-empty-push-read-zero': (
        '    elemVal := .localVar dest\n',
        '    elemVal := .literal 0\n'),
    'import-empty-push-zero-fill-struct': (
        "  -- No zero fill: solc's empty `push()` writes nothing, and `push(v)` writes each member into\n",
        '  for w in [:rawInfo.wordCount] do\n'
        '    stmts := stmts.push (.setStorageArrayElement rawStorageFieldName '
        '(rawStructMemberSlot (.localVar elemSlot) w) (.literal 0))\n'),
    'import-empty-push-zero-fill-struct-value': (
        "  -- No zero fill: solc's empty `push()` writes nothing, and `push(v)` writes each member into\n",
        '  if memberVals?.isSome then\n'
        '    for w in [:rawInfo.wordCount] do\n'
        '      stmts := stmts.push (.setStorageArrayElement rawStorageFieldName '
        '(rawStructMemberSlot (.localVar elemSlot) w) (.literal 0))\n')})
# Signed event parameters keep their declared type in the event signature, and the
# observed ABI word is sign-extended.
MUTANTS.update({
    'import-signed-event-type': (
        "    let some modelType := paramType ty | failAt parameter s!\"unsupported event parameter type {ty}\"\n",
        "    let some modelType := (paramType ty).map (fun t => match t with\n"
        "      | .int256 | .intN _ => .uint256 | other => other) | failAt parameter s!\"unsupported event parameter type {ty}\"\n"),
    'observe-event-signed-narrow': (
        '      pure (if low < 2^(bits - 1) then low else low + (2^256 - 2^bits))',
        '      pure low')})
MUTANTS.update({'import-numeric-separators': ('let raw := raw.replace "_" ""', 'let raw := raw.replace "_" "0"'),
 'import-numeric-leading-dot': ('if whole.isEmpty then some 0 else whole.toNat?', 'if whole.isEmpty then some 1 else whole.toNat?'),
 'import-numeric-decimal-scale': ('let scale := 10 ^ fraction.length',
                                  'let scale := 10 ^ (fraction.length + 1)'),
 'import-numeric-positive-exponent': ('numerator * 10 ^ exponent, denominator',
                                      'numerator * 10 ^ (exponent + 1), denominator'),
 'import-numeric-negative-exponent': ('denominator * 10 ^ exponent',
                                      'denominator * 10 ^ (exponent - 1)'),
 'import-numeric-hex-value': ('then return (n, 1)', 'then return (n + 1, 1)'),
 'import-numeric-integral-value': ('let n := scaled / denominator',
                                   'let n := scaled / denominator + 1'),
 'import-numeric-unit-minutes': ('| "minutes" => some 60', '| "minutes" => some (60 + 1)'),
 'import-numeric-unit-hours': ('| "hours" => some 3600', '| "hours" => some (3600 + 2)'),
 'import-numeric-unit-days': ('| "days" => some 86400', '| "days" => some (86400 + 4)'),
 'import-numeric-unit-weeks': ('| "weeks" => some 604800', '| "weeks" => some (604800 + 1)'),
 'import-numeric-unit-gwei': ('| "gwei" => some (10 ^ 9)', '| "gwei" => some ((10 ^ 9) + 1)'),
 'import-numeric-unit-ether': ('| "ether" => some (10 ^ 18)', '| "ether" => some ((10 ^ 18) + 1000)'),
 'import-numeric-unit-one': ('| "seconds" | "wei" => some 1', '| "seconds" | "wei" => some 2')})

MUTANTS.update({'import-numeric-constant-product': ('let product := a * b', 'let product := a * b + 1')})

MUTANTS.update({'import-numeric-constant-sum': ('let sum := a + b', 'let sum := a + b + 1')})

MUTANTS.update({'import-numeric-constant-value': ('pure (.expr value)',
                                   'pure (.expr { value with expr := .literal 0 })')})

MUTANTS.update({
    'import-constant-array-element': ('constants := constants.push n', 'constants := constants.push (n + 1)'),
    'import-constant-array-selection': ('(.eq key.expr (.literal index))', '(.eq key.expr (.literal (index + 1)))'),
    'import-constant-array-bound': ('(.lt key.expr (.literal constants.size))', '(.lt key.expr (.literal (constants.size + 1)))'),
})


MUTANTS.update({
    'import-modulo-value': ('Stmt.assignVar dest (.mod a.expr b.expr)', 'Stmt.assignVar dest (.div a.expr b.expr)'),
    'import-modulo-zero': ('iteStmt (.eq b.expr (.literal 0)) divPanic moduloResult', 'iteStmt (.eq b.expr (.literal 1)) divPanic moduloResult'),
})


MUTANTS.update({
    'import-signed-modulo-value': ('Stmt.assignVar dest (.smod a.expr b.expr)', 'Stmt.assignVar dest (.mod a.expr b.expr)'),
    'import-signed-modulo-zero': ('let check := iteStmt (.eq b.expr (.literal 0)) divPanic ok', 'let check := iteStmt (.eq b.expr (.literal 1)) divPanic ok'),
    'import-signed-modulo-dispatch': ('        signedModulo left right', '        checkedModulo left right'),
    'import-signed-compound-operator': (
        '      else Expr.sub (extend lhs) (extend rhs)',
        '      else Expr.add (extend lhs) (extend rhs)'),
    'import-signed-compound-extend': (
        '    let raw := if operator == "+=" then Expr.add (extend lhs) (extend rhs)',
        '    let raw := if operator == "+=" then Expr.add lhs rhs'),
    'import-signed-compound-overflow': (
        '      let check := iteStmt (.eq (.localVar rawVar) (extend (.localVar rawVar)))',
        '      let check := iteStmt (.eq (.localVar rawVar) (.localVar rawVar))'),
    'import-signed-compound-unchecked': (
        '      pure { pre := #[], expr := extend raw }',
        '      pure { pre := #[], expr := raw }'),
    'import-yul-empty-revert-drop': ('            out := out ++ offVal.pre |>.push .revertEmpty\n',
                                     '            out := out ++ offVal.pre\n'),
    # Drops the `default` arm: every unmatched selector silently takes the empty else.
    'import-yul-switch-drop-default': (
        '        let mut chain : Array Stmt := defaultArm\n',
        '        let mut chain : Array Stmt := #[]\n'),
    # Swaps the loop body with the post block: the body reads the counter before the post
    # block moves it, so a counted loop returns 1 + … + n instead of 0 + … + n - 1.
    'import-yul-for-loop-swap-body-post': (
        '          (bodyOut.toList ++ postOut.toList))\n',
        '          (postOut.toList ++ bodyOut.toList))\n'),
    # Fences the `post`-and-retest tail of a loop that may `continue` on `flag == 0`, so a
    # `continue` (`1`) skips the post block and the condition re-test that Yul still runs: the
    # accumulating post update in `YulContinueSequence.change` is lost on every continuing
    # iteration.
    'import-yul-continue-skip-post': (
        '.lt (.localVar loopFlag) (.literal 2)',
        '.eq (.localVar loopFlag) (.literal 0)'),
    # Drops the `leave` flag assignment: `leave` becomes a no-op, so `YulLeaveSequence.change`
    # keeps running the statements after it — the post block of the loop and the `sstore` the
    # `0`-return helper skips.
    'import-yul-leave-no-op': (
        '        let some flag := (\u2190 get).yulFnsGet.leaveFlag\n'
        '          | failAt stmt "Yul leave outside a Yul function"\n'
        '        out := out.push (.assignVar flag (.literal 1))\n',
        '        let some flag := (\u2190 get).yulFnsGet.leaveFlag\n'
        '          | failAt stmt "Yul leave outside a Yul function"\n'
        '        out := out.push (.assignVar flag (.literal 0))\n'),
    # Removes the leave-flag condition from the `post` fence of a loop that may `leave`: the post
    # block and the condition re-test still run after a `leave`, so the accumulator the post block
    # moves grows on the leaving iteration too.
    'import-yul-leave-run-post': (
        '              let leaveOpen : Expr := .eq (.localVar leaveFlag) (.literal 0)\n',
        '              let leaveOpen : Expr := .eq (.localVar leaveFlag) (.localVar leaveFlag)\n'),
    # Reads the live word instead of the snapshot: wrong when a copy rewrites word 0 and then
    # needs its old bytes for word 0x20 (overlap).
    'import-yul-mcopy-snapshot': (
        '              | some binding => .localVar binding\n',
        '              | some _ => .mload (.literal w)\n'),
    'import-yul-mcopy-keep': (
        '  some (.bitOr (.bitAnd (word w) (.literal (2 ^ 256 - 1 - mask))) (.bitAnd copied (.literal mask)))',
        '  some (.bitOr (.bitAnd (word w) (.literal 0)) (.bitAnd copied (.literal mask)))'),
    'import-yul-mcopy-direction': (
        '      if d < 32 then some (Expr.shr (.literal (8 * d)) (word s)) else none',
        '      if d < 32 then some (Expr.shl (.literal (8 * d)) (word s)) else none'),
    # Copies forward even when dstStart > srcStart: wrong on forward-overlapping buffer slices.
    'import-yul-buffer-mcopy-direction': (
        '    , .ite (.le (.localVar temps.dstStart) (.localVar temps.srcStart))\n',
        '    , .ite (.literal 1)\n'),
    'import-yul-revert-memory-empty': (
        '            out := out.push (.revertMemory (.literal off) (.literal size))\n',
        '            out := out.push .revertEmpty\n'),
    'import-yul-revert-memory-offset': (
        '            out := out.push (.revertMemory (.literal off) (.literal size))\n',
        '            out := out.push (.revertMemory (.literal 0) (.literal size))\n'),
    'import-signed-mapping-read': (
        '  | some (_, width) => Expr.signextend (.literal (width / 8 - 1)) word',
        '  | some (_, _) => word'),
    'import-signed-mapping-read-width': (
        '  | some (_, width) => Expr.signextend (.literal (width / 8 - 1)) word',
        '  | some (_, width) => Expr.signextend (.literal (width / 8)) word'),
    'import-signed-mapping-incdec-read': (
        '    markField name\n    let read := signExtendScalarMapping info read\n    let oldVar ← fresh',
        '    markField name\n    let read := read\n    let oldVar ← fresh'),
    'import-signed-mapping-mul-overflow': (
        '      let prodGuard := Stmt.ite (.eq product.expr (extend product.expr)) [] [overflowPanic]',
        '      let prodGuard := Stmt.ite (.literal 1) [] [overflowPanic]'),
    'import-signed-mapping-mul-wide': (
        '      let product ← checkedSignedMul lhsExt rhsExt',
        '      let product : Val := { pre := #[], expr := .mul lhsExt.expr rhsExt.expr }'),
    'import-signed-mapping-mul-unchecked': (
        '      if isUnchecked then\n        return { pre := #[], expr := extend (.mul lhsExt.expr rhsExt.expr) }',
        '      if false then\n        return { pre := #[], expr := extend (.mul lhsExt.expr rhsExt.expr) }'),
    'import-signed-struct-member-raw-read': ('      | some bits => if bits < 256 then Expr.signextend (.literal (bits / 8 - 1)) masked else masked',
                                             '      | some bits => if bits < 256 then masked else masked'),
    'import-signed-struct-member-layout-read': ('      | some (_, bits) => Expr.signextend (.literal (bits / 8 - 1)) read',
                                                '      | some (_, bits) => read'),
    # Extending from one byte too low changes the member's own bits (for int16 and wider); the
    # fixture's bit-65 calls store values that use each member's top byte.
    'import-signed-struct-member-raw-read-width': (
        '      | some bits => if bits < 256 then Expr.signextend (.literal (bits / 8 - 1)) masked else masked',
        '      | some bits => if bits < 256 then Expr.signextend (.literal (bits / 8 - 2)) masked else masked'),
    'import-signed-struct-member-layout-read-width': (
        '      | some (_, bits) => Expr.signextend (.literal (bits / 8 - 1)) read',
        '      | some (_, bits) => Expr.signextend (.literal (bits / 8 - 2)) read'),
    'import-packed-signed-width': ('    let bits := (bitsOf ty).getD ((signedBitsOf ty).getD 256)',
                                   '    let bits := (bitsOf ty).getD 256'),
    'import-bytes-named-slice-default': ('let initPre : Array Stmt := #[.letVar ptrBinding (.literal 96), .letVar sizeBinding (.literal 0)]', 'let initPre : Array Stmt := #[.letVar ptrBinding (.literal 96), .letVar sizeBinding (.literal 1)]'),
    'import-bytes-named-slice-end': ('    AbiLowering.guard (.le (.localVar endVar) baseLen),', '    AbiLowering.guard (.lt (.localVar endVar) baseLen),'),
    'import-bytes-named-slice-start': ('    | _ => Expr.add baseOff (.localVar startVar)', '    | _ => Expr.add baseOff (.add (.localVar startVar) (.literal 1))'),
    'import-bytes-named-slice-member-order': ('pre := pre.push (.mstore (.add (.localVar ptr) (.literal (32 * mIdx))) word)', 'pre := pre.push (.mstore (.add (.localVar ptr) (.literal (32 * (members.size - 1 - mIdx)))) word)'),
    'import-bytes-named-slice-return-size': ('pure (buf.pre ++ #[.assignVar ptrBinding buf.pointer, .assignVar sizeBinding buf.size],', 'pure (buf.pre ++ #[.assignVar ptrBinding buf.pointer],'),
    'import-bytes-named-slice-param-size': ('pointer := .localVar pointer, size := .localVar size } : EncodedBytes)', 'pointer := .localVar pointer, size := .localVar descriptor.lengthBinding } : EncodedBytes)'),
    'import-bytes-named-slice-param-copy': ('(.calldataload (.add (.localVar descriptor.dataBinding) (.mul (.localVar copyIdx) (.literal 32))))]', '(.calldataload (.add (.add (.localVar descriptor.dataBinding) (.literal 1)) (.mul (.localVar copyIdx) (.literal 32))))]'),
    'import-bytes-named-slice-reassign-size': ('let rebind : Array Stmt := #[.assignVar ptrBinding rhsBuf.pointer, .assignVar sizeBinding rhsBuf.size]', 'let rebind : Array Stmt := #[.assignVar ptrBinding rhsBuf.pointer]'),
})


MUTANTS.update({
    # Copy-vs-reference: the helper parameter gets a private copy, so its
    # writes are no longer visible to the caller.
    'import-fixed-memory-array-reference': (
        'pre := pre ++ effects |>.push (.letVar binding (.localVar arr.pointer))',
        'pre := pre ++ effects ++ fixedMemAllocate binding (binding ++ "_copy_end") arr.length ++ '
        '((List.range arr.length).map fun i => Stmt.mstore (.add (.localVar binding) (.literal (32 * i))) '
        '(.mload (.add (.localVar arr.pointer) (.literal (32 * i))))).toArray'),
    'import-fixed-memory-array-offset': (
        '  | _ => .add (.localVar arr.pointer) (.mul index (.literal 32))',
        '  | _ => .add (.localVar arr.pointer) (.mul (.add index (.literal 1)) (.literal 32))'),
    'import-fixed-memory-array-bound': (
        '  | _ => #[.ite (.lt index (.literal arr.length)) [] [.panicCode (.literal 0x32)]]',
        '  | _ => #[.ite (.lt index (.literal (arr.length + 2))) [] [.panicCode (.literal 0x32)]]'),
    'import-fixed-memory-array-return': (
        'pure ((valPre.push (.assignVar result.pointer (.localVar value.pointer))) ++ (← get).helperPost)',
        'pure (valPre ++ (← get).helperPost)'),
    # Fresh arrays are zeroed, not left holding the allocator's previous words.
    'import-fixed-memory-array-zero': (
        '[.mstore (fixedMemElementAddr arr (.localVar index)) (.literal 0)]',
        '[.mstore (fixedMemElementAddr arr (.localVar index)) (.literal 1)]'),
    # Allocation bumps the free pointer, so two live arrays never overlap.
    'import-fixed-memory-array-free-pointer': (
        '  .mstore (.literal 64) (.localVar next)]',
        '  .mstore (.literal 64) (.localVar ptr)]'),
    # `x[x[1]] = f(x)` evaluates `f(x)` before the index.
    'import-fixed-memory-array-write-order': (
        'return (value.pre ++ key.pre ++ fixedMemBoundsGuard arr key.expr).push',
        'return (key.pre ++ value.pre ++ fixedMemBoundsGuard arr key.expr).push'),
})


MUTANTS.update({
    'import-inline-array-literal-order': (
        '    let slot := fixedMemElementAddr arr (.literal index)',
        '    let slot := fixedMemElementAddr arr (.literal (arr.length - 1 - index))'),
    'import-inline-array-literal-allocation': (
        '  let mut pre := fixedMemAllocate arr.pointer next arr.length',
        '  let mut pre := fixedMemAllocate arr.pointer next (arr.length - 1)'),
})


MUTANTS.update({
    'import-struct-memory-array-member-write': (
        '(.mstore (.add ptr.expr (.literal (32 * i))) (.localVar snap))',
        '(.mstore (.add ptr.expr (.literal (32 * i))) (.literal 0))'),
    'import-struct-memory-array-zeroed-elements': (
        '            | none => zeroedStructAlloc elemPtr elemEnd fields.length\n',
        '            | none => zeroedStructAlloc elemPtr elemEnd 0\n'),
    'import-dynamic-memory-array-result': (
        '            pure (valPre ++ #[.assignVar result.memoryPointer (.localVar value.memoryPointer),',
        '            pure (valPre ++ #[.assignVar result.memoryPointer (.literal 96),'),
    'import-dynamic-memory-array-reassign': (
        '        return valPre ++ #[.assignVar arr.memoryPointer (.localVar value.memoryPointer),\n          .assignVar arr.lengthBinding (.localVar value.lengthBinding)]',
        '        return valPre ++ #[.assignVar arr.memoryPointer (.localVar value.memoryPointer),\n          .assignVar arr.lengthBinding (.literal 0)]'),
    'import-dynamic-memory-array-multi': (
        'pure ({ pre := arrPre.push (.letVar snap (.localVar arr.memoryPointer)), expr := .localVar snap } : Val)',
        'pure ({ pre := arrPre, expr := .literal 96 } : Val)'),
    'import-dynamic-memory-array-nested-zero': (
        '(.mul (.localVar index) (.literal 32))) (.literal 96)]],',
        '(.mul (.localVar index) (.literal 32))) (.literal 64)]],'),
})


MUTANTS.update({
    # A named `T[]` root result no longer starts as the zero-length array.
    'import-dynamic-root-return-zero-array': (
        '    let (ownPre, owned) ← ownDynArray rname template (.literal 96)\n    modify fun e =>',
        '    let (ownPre, owned) ← ownDynArray rname template (.literal 64)\n    modify fun e =>'),
    # The returned tuple buffer loses its last word.
    'import-dynamic-root-return-size': (
        '    #[.ecm Compiler.ECM.SolidityReturnMemory.module [pointer.expr, size.expr], .revertEmpty]',
        '    #[.ecm Compiler.ECM.SolidityReturnMemory.module [pointer.expr, .sub size.expr (.literal 32)], .revertEmpty]'),
})


# Review follow-up (#2622): helper parameter ownership and the element `op=` bound.
MUTANTS.update({
    'import-dynamic-memory-array-param-snapshot': (
        '            boundDesc := { boundDesc with memoryPointer := ptr, lengthBinding := len, reassignable := false }',
        '            boundDesc := boundDesc'),
    'import-dynamic-memory-array-param-owner': (
        '          let (ownPre, owned) ← ownDynArray pname descriptor (.localVar descriptor.memoryPointer)',
        '          let (ownPre, owned) ← ownDynArray pname descriptor (.literal 96)'),
    'import-dynamic-memory-array-compound-bound': (
        '            return (rhsVal.pre ++ key.pre).push (.ite (.lt key.expr (.localVar arr.lengthBinding))\n              [] [.panicCode (.literal 0x32)]) ++ combined.pre',
        '            return (rhsVal.pre ++ key.pre).push (.ite (.le key.expr (.localVar arr.lengthBinding))\n              [] [.panicCode (.literal 0x32)]) ++ combined.pre'),
})


MUTANTS.update({'import-local-write-value': ('return value.pre.push (.assignVar binding value.expr)', 'return value.pre.push (.assignVar binding (.literal 0))')})

MUTANTS.update({'import-default-local-zero': ('return #[.letVar binding (.literal 0)]', 'return #[.letVar binding (.literal 1)]')})

MUTANTS.update({'import-modulo-quote': ('| .mod a b => do `(Compiler.CompilationModel.Expr.mod $(← quoteExpr a) $(← quoteExpr b))', '| .mod a b => do `(Compiler.CompilationModel.Expr.div $(← quoteExpr a) $(← quoteExpr b))')})

MUTANTS.update({"import-local-write-delete": ('          failAt target s!"unsupported scalar local assignment type {ty}"\n        let value ← if deleting then pure ({ pre := #[], expr := .literal 0 } : Val) else do\n          let right ← mField expression "rightHandSide"\n          atom (← lowerConverted ty right)\n        return value.pre.push (.assignVar binding value.expr)', '          failAt target s!"unsupported scalar local assignment type {ty}"\n        let value ← if deleting then pure ({ pre := #[], expr := .literal 1 } : Val) else do\n          let right ← mField expression "rightHandSide"\n          atom (← lowerConverted ty right)\n        return value.pre.push (.assignVar binding value.expr)')})

MUTANTS.update({'import-invariant-for-bound':
    ('out := out.push (.forEach binding limit bodyOut.toList)',
     'out := out.push (.forEach binding (.add limit (.literal 1)) bodyOut.toList)')})

MUTANTS.update({'import-invariant-for-counter':
    ('{ e with values := e.values.insert counter (.localVar binding),',
     '{ e with values := e.values.insert counter (.literal 0),')})

MUTANTS.update({
    'import-helper-loop-block': ('out := out ++ (← lowerHelperLoopBody statement)', 'out := out ++ #[]'),
    'import-helper-loop-branch': ('let yesOut ← lowerHelperLoopBody (← mField statement "trueBody")', 'let yesOut : Array Stmt := #[]'),
    'import-helper-loop-nested': ('| "ForStatement" | "WhileStatement" => out := out ++ (← lowerHelperLoop statement lowerHelperLoopBody)', '| "ForStatement" => pure ()\n    | "WhileStatement" => out := out ++ (← lowerHelperLoop statement lowerHelperLoopBody)'),
    'import-helper-loop-drop': ('else\n          let pre ← lowerHelperLoop s lowerHelperLoopBody', 'else\n          let pre : Array Stmt := #[]'),
    'import-helper-loop-effect': ('| "ExpressionStatement" => out := out ++ (← lowerEffect statement)', '| "ExpressionStatement" => pure ()'),
    'import-helper-loop-emit': ('| "EmitStatement" => out := out ++ (← lowerEmit statement)', '| "EmitStatement" => pure ()'),
})

MUTANTS.update({
    'import-helper-effect-binary-guard': ('if statefulCallIn leftNode env ||\n        statefulCallIn rightNode env then', 'if false then'),
    'import-helper-effect-argument-guard': ('if !singleEffect && statefulCallIn arg (← get) then', 'if false then'),
    'import-helper-effect-classifier': ('| some fn => ![some "pure", some "view"].contains (optStr fn "stateMutability")', '| some _ => false'),
    'import-helper-effect-drop': ('-- Use the same exact assignment/delete and require rules as root bodies.\n        -- The helper continuation still resumes only after these effects.\n        let pre ← lowerEffect s', '-- Use the same exact assignment/delete and require rules as root bodies.\n        -- The helper continuation still resumes only after these effects.\n        let pre : Array Stmt := #[]'),
    'import-packed-member-delete': ('        markField name\n        let value ← if deleting then pure ({ pre := #[], expr := .literal 0 } : Val) else do\n          let right ← mField expression "rightHandSide"\n          let captured ← captureAssignedValue (← atom (← lowerConverted ty right))\n          validateStoredEnumValue target right captured\n        return (value.pre ++ pre).push (write value.expr)', '        markField name\n        let value ← if deleting then pure ({ pre := #[], expr := .literal 1 } : Val) else do\n          let right ← mField expression "rightHandSide"\n          let captured ← captureAssignedValue (← atom (← lowerConverted ty right))\n          validateStoredEnumValue target right captured\n        return (value.pre ++ pre).push (write value.expr)'),
    'import-packed-member-value': ('return (value.pre ++ pre).push (write value.expr)', 'return (value.pre ++ pre).push (write (.literal 0))'),
    'import-packed-member-target': ('\n              pure (rawField, 1, fun (value : Expr) => Stmt.setStructMember field key qualMember value)', '\n              pure (rawField, 1, fun (value : Expr) => Stmt.setStructMember field key "middle" value)'),
    'import-packed-member-two-keys': ('\n              pure (rawField, 2, fun (value : Expr) => Stmt.setStructMember2 field key1 key2 qualMember value)', '\n              pure (rawField, 2, fun (value : Expr) => Stmt.setStructMember2 field key2 key1 qualMember value)'),
    'import-packed-member-capture': ('\n          pure (#[.letVar binding key], .localVar binding)', '\n          pure (#[], key)'),
})

MUTANTS.update({'import-fixed-array-word': ('let member : StructMember := { name := s!"__solidity_element_{index}", ty := .uint256, wordOffset := index / perWord, packed }', 'let member : StructMember := { name := s!"__solidity_element_{index}", ty := .uint256, wordOffset := (index / perWord) * 2, packed }'), 'import-fixed-array-bit': ('\n      let offset := (index % perWord) * width', '\n      let offset := ((index % perWord + 1) % perWord) * width'), 'import-fixed-array-capture': ('pure (.fixedElement ((pre ++ key.pre).push (.letVar captured key.expr))', 'pure (.fixedElement ((pre ++ key.pre).push (.letVar captured (.literal 0)))'), 'import-fixed-array-read': ('[.assignVar dest (read s!"__solidity_element_{i}")]', '[.assignVar dest (read "__solidity_element_0")]'), 'import-fixed-array-bound': ('(valuePre ++ pre).push (.ite (.lt index (.literal length))', '(valuePre ++ pre).push (.ite (.lt index (.literal (length + 1)))'), 'import-fixed-array-write': ('[write s!"__solidity_element_{i}" (.localVar capturedValue)]', '[write s!"__solidity_element_{i}" (.literal 0)]'), 'import-fixed-array-two-keys': ('        | .two name key1 key2 => pure (name, 2, fun member value => Stmt.setStructMember2 name key1 key2 member value)\n        | .outer _ _ => failAt target "fixed array write requires both mapping keys"\n        | .rawSlot _ _ | .bytesSlot _ _ => failAt target "fixed array write on raw-slot struct is outside this slice"\n      let info ← resolveField name target\n      let some length := info.fixedArrayLength | failAt target "missing fixed array layout"', '        | .two name key1 key2 => pure (name, 2, fun member value => Stmt.setStructMember2 name key2 key1 member value)\n        | .outer _ _ => failAt target "fixed array write requires both mapping keys"\n        | .rawSlot _ _ | .bytesSlot _ _ => failAt target "fixed array write on raw-slot struct is outside this slice"\n      let info ← resolveField name target\n      let some length := info.fixedArrayLength | failAt target "missing fixed array layout"'), 'import-fixed-array-snapshot': ('          result := result.push (.letVar binding (read s!"__solidity_element_{i}"))\n          elements := elements.push (.localVar binding)', '          result := result.push (.letVar binding (read s!"__solidity_element_{i}"))\n          elements := elements.push (read s!"__solidity_element_{i}")'), 'import-fixed-array-delete': ('      let some length := info.fixedArrayLength | failAt target "missing fixed array layout"\n      unless info.keyCount == count do failAt target "fixed array mapping key count differs"\n      let value ← if deleting then pure ({ pre := #[], expr := (.literal 0 : Expr) } : Val) else do\n        let right ← mField expression "rightHandSide"', '      let some length := info.fixedArrayLength | failAt target "missing fixed array layout"\n      unless info.keyCount == count do failAt target "fixed array mapping key count differs"\n      let value ← if deleting then pure ({ pre := #[], expr := (.literal 1 : Expr) } : Val) else do\n        let right ← mField expression "rightHandSide"')})


MUTANTS.update({'import-fixed-array-snapshot-read': ('[.assignVar dest element] [])', '[.assignVar dest (.literal 0)] [])'), 'import-fixed-array-read-bound': ('let mut pre := pre.push (.ite (.lt index (.literal length))', 'let mut pre := pre.push (.ite (.lt index (.literal 0))'), 'import-fixed-array-snapshot-bound': ('let mut pre := key.pre.push (.ite (.lt key.expr (.literal elements.size))', 'let mut pre := key.pre.push (.ite (.lt key.expr (.literal 0))')})


MUTANTS.update({
    'import-array-write-order': ('      let mut result := (valuePre ++ pre).push (.ite (.lt index (.literal length))', '      let mut result := (pre ++ valuePre).push (.ite (.lt index (.literal length))'),
    'import-array-write-capture': ('      let valuePre := value.pre.push (.letVar capturedValue value.expr)\n      let mut result := (valuePre ++ pre).push (.ite (.lt index (.literal length))', '      let valuePre := value.pre.push (.letVar capturedValue (.literal 0))\n      let mut result := (valuePre ++ pre).push (.ite (.lt index (.literal length))'),
})

MUTANTS.update({
    'import-discarded-helper-emit': ('let emitted ← lowerEmit s', 'let emitted : Array Stmt := #[]'),
    'import-discarded-helper-drop': ('let result ← atom (← lowerCall expression)\n        return result.pre', 'let _ ← atom (← lowerCall expression)\n        return #[]'),
})

MUTANTS.update({
    'import-byte-local-pointer': ('      { pre := #[], pointer := .localVar pointer, size := .localVar size }\n    modify fun e =>\n      { e with byteBuffers := e.byteBuffers.insert id retained,', '      { pre := #[], pointer := .literal 0, size := .localVar size }\n    modify fun e =>\n      { e with byteBuffers := e.byteBuffers.insert id retained,'),
    'import-byte-local-length': ('      { pre := #[], pointer := .localVar pointer, size := .localVar size }\n    modify fun e =>\n      { e with byteBuffers := e.byteBuffers.insert id retained,', '      { pre := #[], pointer := .localVar pointer, size := .literal 0 }\n    modify fun e =>\n      { e with byteBuffers := e.byteBuffers.insert id retained,'),
    'import-byte-local-initialize': ('    let effects := buffer.pre ++ #[.letVar pointer buffer.pointer, .letVar size buffer.size]\n    let retained : EncodedBytes :=\n      { pre := #[], pointer := .localVar pointer, size := .localVar size }\n    modify fun e =>\n      { e with byteBuffers := e.byteBuffers.insert id retained,', '    let effects := buffer.pre ++ #[.mstore buffer.pointer (.literal 0), .letVar pointer buffer.pointer, .letVar size buffer.size]\n    let retained : EncodedBytes :=\n      { pre := #[], pointer := .localVar pointer, size := .localVar size }\n    modify fun e =>\n      { e with byteBuffers := e.byteBuffers.insert id retained,'),
})

MUTANTS.update({
    'import-named-helper-default': ('let some scalar := localParamType ty\n      | failAt declaration s!"unsupported named helper result type {ty}"\n    let binding ← freshFor retName\n    let expr := Expr.localVar binding\n    pre := pre.push (.letVar binding (.literal 0))', 'let some scalar := localParamType ty\n      | failAt declaration s!"unsupported named helper result type {ty}"\n    let binding ← freshFor retName\n    let expr := Expr.localVar binding\n    pre := pre.push (.letVar binding (.literal 1))'),
    'import-named-helper-fallthrough': ('(← get).helperResult.map fun (binding, _) => Expr.localVar binding', '(← get).helperResult.map fun (_binding, _) => Expr.literal 0'),
    'import-named-helper-assembly': ('pure ((extPre ++ v.pre).push (.assignVar binding v.expr) ++ tail, result)', 'pure ((extPre ++ v.pre).push (.assignVar binding (.literal 0)) ++ tail, result)'),
    'import-named-helper-width': ('                  | .literal n => .literal (n % 2 ^ width)\n                  | _ => Expr.bitAnd v.expr (.literal (2^width-1))', '                  | _ => v.expr'),
    'import-named-helper-bool': ('    | .literal n => .literal (if n == 0 then 0 else 1)\n    | _ => Expr.logicalNot (.logicalNot v.expr)', '    | _ => v.expr'),
    'import-named-helper-frame': ('helperResult := saved.helperResult, helperReturnId := saved.helperReturnId, multiHelperResults := saved.multiHelperResults, flatStructHelperResult := saved.flatStructHelperResult, fixedArrayHelperResult := saved.fixedArrayHelperResult, nestedArrayHelperResult := saved.nestedArrayHelperResult, helperPost := saved.helperPost, scalarTy := saved.scalarTy }\n  pure finalResult', 'helperResult := e.helperResult, helperReturnId := saved.helperReturnId, multiHelperResults := saved.multiHelperResults, flatStructHelperResult := saved.flatStructHelperResult, fixedArrayHelperResult := saved.fixedArrayHelperResult, nestedArrayHelperResult := saved.nestedArrayHelperResult, helperPost := saved.helperPost, scalarTy := saved.scalarTy }\n  pure finalResult'),
    'import-named-helper-branch': ('| "InlineAssembly" => pure (← get).helperResult.isNone', '| "InlineAssembly" => pure true'),
})

MUTANTS.update({
    'import-yul-numeric-literal': ('      pure { pre := #[], expr := .literal value }\n  | "YulIdentifier" =>', '      pure { pre := #[], expr := .bitXor (.literal value) (.literal 1) }\n  | "YulIdentifier" =>'),
    'import-yul-numeric-add': ('| "add", #[a, b] => pure { pre, expr := .add a b }', '| "add", #[a, b] => pure { pre, expr := .sub a b }'),
    'import-yul-result-scope': ('{ e with values := e.values.insert id expr, scalarTy := e.scalarTy.insert id scalarType,\n               yulNames := e.yulNames.insert name expr,', '{ e with values := e.values.insert id expr, scalarTy := e.scalarTy.insert id scalarType,\n               yulNames := e.yulNames,'),
    'import-yul-result-id-guard': ('unless (← get).helperReturnId == some targetId do', 'unless true do'),
    'import-solc-viair-guard': ('if profile.viaIR && !release.supportsViaIR then', 'if false then'),
    'import-solc-transient-codegen-guard': ('unless release.generatesTransientStateVars do',
                                            'unless true do'),
    'import-solc-legacy-require-error-guard': (
        'if !profile.viaIR && !release.legacyRequireCustomError then', 'if false then'),
    'import-legacy-struct-scalar-member-guard': ('guard (isLegacyScalarMember member)', 'guard true'),
    'import-legacy-struct-mapping-key-guard': ('guard (isLegacyMappingKeyNode keyType)', 'guard true'),
    'import-legacy-struct-public-member-guard': ('guard (!members.isEmpty && members.all isLegacyScalarMember)', 'guard (!members.isEmpty)'),
    'import-legacy-struct-write-target-guard': ('if inWriteTarget then none else legacyScalarStorageMemberIndexes? node env', 'legacyScalarStorageMemberIndexes? node env'),
    'import-legacy-asm-yul-fn-guard': ('"YulIf", "YulSwitch", "YulCase", "YulForLoop", "YulBreak", "YulContinue"', '"YulIf", "YulSwitch", "YulCase", "YulForLoop", "YulBreak", "YulContinue", "YulFunctionDefinition"'),
    'import-legacy-asm-const-ref-guard': ('for id in referencedDecls decl ++ inlineAssemblyDeclRefs decl do', 'for id in referencedDecls decl do'),
    'import-legacy-asm-opt-keccak-guard': ('if fname == "keccak256" && (← get).optimizerEnabled then', 'if false then'),
    'import-legacy-mem-struct-scalar-member-guard': ('guard (members.all isLegacyScalarMember)', 'guard true'),
    'import-legacy-mem-struct-abi-param-guard': ('if pTy.startsWith "struct " then', 'if false && pTy.startsWith "struct " then'),
    'import-legacy-mem-struct-abi-return-guard': ('if rTy.startsWith "struct " then', 'if false && rTy.startsWith "struct " then'),
    'import-legacy-mem-struct-delete-guard': ('optStr node "operator" == some "delete" &&\n          isLegacyStructDeleteTarget node then', 'optStr node "operator" == some "delete" && false &&\n          isLegacyStructDeleteTarget node then'),
    'import-solc-uncollected-source-guard': ('unless sources.contains logical do', 'unless true do'),
    'import-inheritance-virtual-dispatch': ('              if env.linearizedBases.contains cid then\n                match resolveInContracts env env.linearizedBases.toList id.toNat with', '              if false then\n                match resolveInContracts env env.linearizedBases.toList id.toNat with'),
    'import-inheritance-super-c3': ('          let some resolvedId := resolveInContracts env superBases id.toNat\n            | failAt callee s!"unresolved super function {id.toNat}"', '          let some resolvedId := some id.toNat\n            | failAt callee s!"unresolved super function {id.toNat}"'),
    'import-inheritance-duplicate-storage-guard': ('        if optStr decl "mutability" == some "immutable" then\n          failAt j s!"immutable state variable {name} is outside this slice"\n        if env.duplicateLayoutLabels.contains name then', '        if optStr decl "mutability" == some "immutable" then\n          failAt j s!"immutable state variable {name} is outside this slice"\n        if false then'),
    'import-void-helper-continuation': ('let effStmts ← lowerEffect s\n        let tailStmts ← kRest\n        pure (effStmts ++ tailStmts)', 'let effStmts ← lowerEffect s\n        pure effStmts'),
    'import-void-helper-nested-return-branch': ('let yesStmts ← lowerVoidHelperFrom yes.toList (if yesAll then pure #[] else kBranch)', 'let yesStmts ← lowerVoidHelperFrom yes.toList (pure #[])'),
    'import-void-helper-revert-condition': ('return pre.push (.requireError (.literal 0) name values)', 'return pre.push (.requireError (.literal 1) name values)'),
    'import-void-helper-unary-not': ('pure { pre := v.pre, expr := .logicalNot v.expr }', 'pure { pre := v.pre, expr := v.expr }'),
    'import-void-helper-root-named-fallthrough': ('else if !(← get).rootReturns.isEmpty then\n      out := out ++ #[.returnValues (← get).rootReturns.toList]', 'else if !(← get).rootReturns.isEmpty then\n      out := out ++ #[.returnValues ((← get).rootReturns.toList.map fun _ => .literal 0)]'),
    'import-modifier-unchecked-modifier-drop': ('let mut out := rootInit ++ modStmts ++ bodyOut', 'let mut out := rootInit ++ bodyOut'),
    'import-modifier-unchecked-sub-checked': ('        let wrapped := if bits < 256 then Expr.bitAnd (.sub lhs rhs) (.literal (2 ^ bits - 1)) else .sub lhs rhs\n        pure { pre := #[], expr := wrapped }', '        checkedSub { pre := #[], expr := lhs } { pre := #[], expr := rhs }'),
    'import-modifier-unchecked-compound-op': ('checkedAdd bits { pre := #[], expr := lhs } { pre := #[], expr := rhs }', 'checkedSub { pre := #[], expr := lhs } { pre := #[], expr := rhs }'),
    'import-modifier-unchecked-assignment-expr-write': ('return { pre := (pre ++ value.pre).push (.letVar resultVar value.expr) |>.push (.setStorage name stored),', 'let _ := stored\n  return { pre := (pre ++ value.pre).push (.letVar resultVar value.expr),'),
    'import-modifier-unchecked-constant-power': ('let power := a ^ b', 'let power := a * b'),
    'import-modifier-unchecked-sibling-guard': ('if (lhsAssign && (rhsAssign || !preservesAssignmentSibling left.pre.toList right)) ||\n        (rhsAssign && !preservesAssignmentSibling right.pre.toList left) then', 'if false then'),
    'import-assignment-sibling-self-write-guard': ('| .letVar name _ | .assignVar name _ => !keys.contains name', '| .letVar _ _ | .assignVar _ _ => true'),
    'import-assignment-sibling-comparison-guard': ('protectedScalarWord pre a && protectedScalarWord pre b', 'true'),
    'import-assignment-sibling-prelude-guard': ('if !sibling.pre.isEmpty then false', 'if false then false'),
    'import-tuple-helper-return-swap': ('for i in [:results.size] do\n              let (binding, _, _) := results[i]!\n              pre := pre.push (.assignVar binding (vals.getD i (.literal 0)))', 'for i in [:results.size] do\n              let (binding, _, _) := results[i]!\n              pre := pre.push (.assignVar binding (vals.getD (results.size - 1 - i) (.literal 0)))'),
    'import-tuple-helper-local-drop': ('out := out ++ converted.pre |>.push (.letVar binding converted.expr)\n      let isZero := converted.pre.isEmpty', 'out := out ++ converted.pre |>.push (.letVar binding (.literal 0))\n      let isZero := converted.pre.isEmpty'),
    'import-tuple-helper-assign-storage-drop': ('assigns := assigns ++ pre ++ converted.pre |>.push (.setStorage name storedExpr)', 'assigns := assigns ++ pre ++ converted.pre'),
    'import-tuple-helper-param-compound-init-zero': ('if (bodyCompoundAssignedIds body).contains pid || (bodyDirectAssignedIds body).contains pid then\n          let some scalar := paramType pty\n            | failAt p s!"unsupported writable helper parameter type {pty}"\n          let binding ← freshFor (if pname == "" then "param" else pname)\n          let expr := Expr.localVar binding\n          pre := pre ++ converted.pre |>.push (.letVar binding converted.expr)', 'if (bodyCompoundAssignedIds body).contains pid || (bodyDirectAssignedIds body).contains pid then\n          let some scalar := paramType pty\n            | failAt p s!"unsupported writable helper parameter type {pty}"\n          let binding ← freshFor (if pname == "" then "param" else pname)\n          let expr := Expr.localVar binding\n          pre := pre ++ converted.pre |>.push (.letVar binding (.literal 0))'),
    'import-tuple-helper-duplicate-target-guard': ('unless cid ≥ 0 && !seenIds.contains cid.toNat do', 'unless cid ≥ 0 do'),
    'import-int256-contract-unary-neg': ('              let ok := Stmt.assignVar dest negExpr\n              let ite := iteStmt (.eq a.expr (.literal minVal)) overflowPanic ok', '              let ok := Stmt.assignVar dest a.expr\n              let ite := iteStmt (.eq a.expr (.literal minVal)) overflowPanic ok'),
    'import-int256-contract-sdiv': ('let ok := Stmt.assignVar dest (.sdiv a.expr b.expr)', 'let ok := Stmt.assignVar dest (.div a.expr b.expr)'),
    'import-int256-contract-slt': ('if isSigned then cmp .slt left right else cmp .lt left right', 'if isSigned then cmp .lt left right else cmp .lt left right'),
    'import-int256-contract-type-bounds': ('if let some bits := signedBitsOf tname then\n    let bound := if member == "max" then 2 ^ (bits - 1) - 1 else 2 ^ 256 - 2 ^ (bits - 1)', 'if let some bits := signedBitsOf tname then\n    let bound := if member == "max" then 0 else 2 ^ 256 - 2 ^ (bits - 1)'),
    'import-int256-contract-checked-add-overflow': ('let nonNegB := iteStmt (.slt sum a.expr) overflowPanic ok\n  let negB := iteStmt (.sgt sum a.expr) overflowPanic ok', 'let nonNegB := ok\n  let negB := ok'),
    'import-fnptr-struct-delete-modifier-branch-swap': ('pure (pre, .branch (.localVar condBinding) trueFnId falseFnId)', 'pure (pre, .branch (.localVar condBinding) falseFnId trueFnId)'),
    'import-fnptr-struct-delete-modifier-delete-nonzero': ('    for member in info.memberNames do\n      out := out.push (writeMember member (.literal 0))', '    for member in info.memberNames do\n      out := out.push (writeMember member (.literal 1))'),
    'import-fnptr-struct-delete-modifier-post-drop': ('out := ((out ++ v.pre).push (.letVar captured v.expr) ++ env.rootPost).push (.returnValues [.localVar captured])', 'out := ((out ++ v.pre).push (.letVar captured v.expr)).push (.returnValues [.localVar captured])'),
    'import-fnptr-struct-delete-modifier-opaque-delete-guard': ('    unless info.opaqueNames.isEmpty do\n      failAt target "cannot delete mapping struct with opaque members"', '    unless true do\n      failAt target "cannot delete mapping struct with opaque members"'),
    'import-empty-array-bytes-calldata-length-zero': ('let some cb := (← get).calldataBytes.find? id | failAt j "unknown calldata bytes parameter"\n            pure (.expr { pre, expr := .localVar cb.lengthBinding })', 'let some _cb := (← get).calldataBytes.find? id | failAt j "unknown calldata bytes parameter"\n            pure (.expr { pre, expr := .literal 0 })'),
    'import-empty-array-bytes-calldata-empty-return-len': ('else if emptyBodyArrayRet?.isSome then\n      out := out ++ #[.returnValues [.literal 32, .literal 0]]', 'else if emptyBodyArrayRet?.isSome then\n      out := out ++ #[.returnValues [.literal 0]]'),
    'import-empty-array-bytes-calldata-tail-bound': ('guard (.le (.add (.localVar dataBinding) (.localVar lengthBinding)) .calldatasize) ]', 'guard (.le (.localVar dataBinding) .calldatasize) ]'),
    'import-empty-array-bytes-calldata-nonempty-body-guard': ('unless fnStmts.isEmpty && fnMods.isEmpty do return none', 'unless true do return none'),
    'import-overload-const-error-cond-tuple-tload-branch-swap': ('return (pre.push (.ite cond.expr thenB.toList elseB.toList), outRets)', 'return (pre.push (.ite cond.expr elseB.toList thenB.toList), outRets)'),
    'import-overload-const-error-cond-tuple-tload-tload-one': ('| "tload", #[a] => pure { pre, expr := .tload a }', '| "tload", #[_a] => pure { pre, expr := .literal 1 }'),
    'import-overload-const-error-cond-tuple-tload-const-arg-one': ('let bound ← atom cleaned', 'let bound ← atom { pre := #[], expr := .literal 1 }'),
    'import-overload-const-error-cond-tuple-tload-error-arg-snapshot': ('let errMutates := arguments.any fun arg => assignmentIn arg || statefulCallIn arg errEnv', 'let errMutates := false'),
    'import-struct-fixed-array-read-zero': ('[.assignVar dest (read s!"__solidity_struct_array_{arrInfo.member}_{i}")] [])', '[.assignVar dest (.literal 0)] [])'),
    'import-struct-fixed-array-write-bounds': ('let mut result := (valuePre ++ pre).push (.ite (.lt index (.literal arrInfo.length))\n        [] [.panicCode (.literal 0x32)])', 'let mut result := (valuePre ++ pre)'),
    'import-struct-fixed-array-return-zero': ('out := out.push (.returnValues elements.toList)', 'out := out.push (.returnValues (elements.toList.map fun _ => .literal 0))'),
    'import-struct-fixed-array-delete-guard': ('    unless info.structFixedArrays.isEmpty do\n      failAt target "cannot delete mapping struct with fixed-array members"', '    unless true do\n      failAt target "cannot delete mapping struct with fixed-array members"'),
    'import-msg-data-and-enum-calldata-guard': ('          let limit := if !strictAbi then none else match env.enumBounds.find? p.id with\n            | some enumMax => some enumMax', '          let limit := if !strictAbi then none else match env.enumBounds.find? p.id with\n            | some _enumMax => some (2^8)'),
    'import-msg-data-and-enum-cast-panic': ('    let check := Stmt.ite (.lt a.expr (.literal members.size))\n      [.assignVar dest a.expr] [.panicCode (.literal 0x21)]', '    let check := Stmt.ite (.literal 1)\n      [.assignVar dest a.expr] [.panicCode (.literal 0x21)]'),
    'import-msg-data-and-enum-length-zero': ('          let pre ← lowerMsgDataExpr base\n          pure (.expr { pre, expr := .calldatasize })', '          let pre ← lowerMsgDataExpr base\n          pure (.expr { pre, expr := .literal 0 })'),
    'import-msg-data-and-enum-encoding-cast-guard': ('        if (← mType j).startsWith "enum " then\n          unless args.size == 1 do\n            failAt j "fallible enum conversion in ABI encoding argument is unsupported"\n          unless (← mType args[0]!) == (← mType j) do\n            failAt j "fallible enum conversion in ABI encoding argument is unsupported"', '        if (← mType j).startsWith "enum " then\n          unless true do\n            failAt j "fallible enum conversion in ABI encoding argument is unsupported"\n          unless true do\n            failAt j "fallible enum conversion in ABI encoding argument is unsupported"'),
    'import-exp-and-bitwise-shift-exp-guard': ('        let maxExp := maxSafeExponent baseVal bits\n        let ok := Stmt.assignVar dest (.externalCall builtinExpName [.literal baseVal, b.expr])\n        let ite := iteStmt (.lt (.literal maxExp) b.expr) overflowPanic ok', '        let _maxExp := maxSafeExponent baseVal bits\n        let ok := Stmt.assignVar dest (.externalCall builtinExpName [.literal baseVal, b.expr])\n        let ite := ok'),
    'import-exp-and-bitwise-shift-shl-order': ('        let some bits := bitsOf common | failAt j s!"unsupported shift type {common}"\n        let shifted := if bits < 256 then Expr.bitAnd (.shl b.expr a.expr) (.literal (2 ^ bits - 1)) else .shl b.expr a.expr', '        let some bits := bitsOf common | failAt j s!"unsupported shift type {common}"\n        let shifted := if bits < 256 then Expr.bitAnd (.shl a.expr b.expr) (.literal (2 ^ bits - 1)) else .shl a.expr b.expr'),
    'import-exp-and-bitwise-shift-bitnot-mask': ('          if (signedBitsOf jTy).isSome || jTy.startsWith "uint" || jTy == "bytes4" then\n            let inverted := { a with expr := Expr.bitNot a.expr }\n            return if (← get).viaIR then { inverted with expr := cleanHelperResultExpr jTy inverted }\n              else inverted', '          if (signedBitsOf jTy).isSome || jTy.startsWith "uint" || jTy == "bytes4" then\n            return { a with expr := Expr.bitNot a.expr }'),
    'import-exp-and-bitwise-shift-sar-unsigned': ('    else if operator == ">>=" then\n      pure { pre := #[], expr := .sar rhs lhs }', '    else if operator == ">>=" then\n      pure { pre := #[], expr := .shr rhs lhs }'),
    'import-exp-and-bitwise-shift-dynamic-exp-guard': ('  unless isConstLiteralVal left || isConstLiteralVal right do\n    failAt at_ "checked exponentiation with dynamic base and exponent is outside this slice"', '  unless true do\n    failAt at_ "checked exponentiation with dynamic base and exponent is outside this slice"'),
    'import-while-clz-struct-loc-clz-zero': ('            .ite (.eq (.localVar inputBinding) (.literal 0))\n              [.assignVar countBinding (.literal 256)]\n              searchStmts', '            .ite (.eq (.localVar inputBinding) (.literal 0))\n              [.assignVar countBinding (.literal 0)]\n              searchStmts'),
    'import-while-clz-struct-loc-while-bound-one': ('  pure #[.forEach loopVar (.literal bits) [.ite condVal.expr bodyOut.toList []]]', '  pure #[.forEach loopVar (.literal 1) [.ite condVal.expr bodyOut.toList []]]'),
    'import-while-clz-struct-loc-mem-elem-zero': ('            let offset := Expr.add pointer (.literal (32*i))\n            let value := if !inMemory then Expr.calldataload offset else Expr.mload offset', '            let offset := Expr.add pointer (.literal (32*i))\n            let value := if !inMemory then Expr.calldataload offset else .literal 0'),
    'import-while-clz-struct-loc-nondecreasing-guard': ('  unless rightShiftOk || clearLowestOk || clearMsbOk do\n    failAt stepExpr "while loop update is not a recognized bounded bit-clearing or right-shift step"', '  unless true do\n    failAt stepExpr "while loop update is not a recognized bounded bit-clearing or right-shift step"'),
    'import-yul-builtins-encode-selector-smod-div': ('| "smod", #[a, b] => pure { pre, expr := .smod a b }', '| "smod", #[a, b] => pure { pre, expr := .sdiv a b }'),
    'import-yul-builtins-encode-selector-byte-zero': ('| "byte", #[a, b] => pure { pre, expr := .byte a b }', '| "byte", #[_a, _b] => pure { pre, expr := .literal 0 }'),
    'import-yul-builtins-encode-selector-signextend-id': ('| "signextend", #[a, b] => pure { pre, expr := .signextend a b }', '| "signextend", #[_a, b] => pure { pre, expr := b }'),
    'import-yul-builtins-encode-selector-selector-pad': ('      | failAt fnExpr "invalid functionSelector hex digit"\n    word := word * 16 + digit\n  let padded := word * 16 ^ 56', '      | failAt fnExpr "invalid functionSelector hex digit"\n    word := word * 16 + digit\n  let padded := word'),
    'import-yul-builtins-encode-selector-pure-receiver-guard': ('  unless ← isPureSelectorReceiver receiver do\n    failAt receiver "selector receiver must be a contract/interface type, this, or a local/parameter"', '  unless true do\n    failAt receiver "selector receiver must be a contract/interface type, this, or a local/parameter"'),
    'import-array-string-params-context-scalar-array-read-zero': ('            let value := Expr.calldataload (.add (.localVar arr.dataBinding) (.mul key.expr (.literal 32)))', '            let value := Expr.literal 0'),
    'import-array-string-params-context-scalar-array-length-zero': ('            let some arr := (← get).scalarArrays.find? id | failAt j "unknown scalar array parameter"\n            pure (.expr { pre, expr := .localVar arr.lengthBinding })', '            let some _arr := (← get).scalarArrays.find? id | failAt j "unknown scalar array parameter"\n            pure (.expr { pre, expr := .literal 0 })'),
    'import-array-string-params-context-selfbalance-one': ('        if ← isThisAddressConv base then\n          pure (.expr { pre := #[], expr := .selfBalance })', '        if ← isThisAddressConv base then\n          pure (.expr { pre := #[], expr := .literal 1 })'),
    'import-array-string-params-context-txorigin-zero': ('        let expression ← match member with\n          | "origin" => pure Expr.txOrigin', '        let expression ← match member with\n          | "origin" => pure (.literal 0)'),
    'import-array-string-params-context-external-balance-guard': ('        if ← isThisAddressConv base then\n          pure (.expr { pre := #[], expr := .selfBalance })\n        else\n          failAt j "external account balance reads are outside this slice"', '        if true then\n          pure (.expr { pre := #[], expr := .selfBalance })\n        else\n          failAt j "external account balance reads are outside this slice"'),
    'import-bytes-memory-encode-call-byte-buffer-length-zero': ('        let some buf ← isByteBufferIdent base\n          | failAt base "internal error: missing byte buffer"\n        pure (.expr { pre := buf.pre, expr := buf.size })', '        let some buf ← isByteBufferIdent base\n          | failAt base "internal error: missing byte buffer"\n        pure (.expr { pre := buf.pre, expr := .literal 0 })'),
    'import-bytes-memory-encode-call-signature-selector-zero': ('    let selWord := Expr.bitAnd (.keccak256 sigBuf.pointer sigBuf.size) (.literal (0xffffffff * 16 ^ 56))', '    let _ := sigBuf\n    let selWord := Expr.literal 0'),
    'import-bytes-memory-encode-call-selector-words-size': ('  pre := pre.push (.letVar sizeName (.literal (4 + 32 * words.length)))', '  pre := pre.push (.letVar sizeName (.literal (32 * words.length)))'),
    'import-bytes-memory-encode-call-bytes-concat-truncate': ('            failAt arg s!"unsupported bytes.concat argument type {argTy}"\n        return ← lowerPacked args', '            failAt arg s!"unsupported bytes.concat argument type {argTy}"\n        return ← lowerPacked (args.extract 0 1)'),
    'import-bytes-memory-encode-call-param-type-guard': ('        unless (paramType pty).isSome do\n          failAt p s!"unsupported ABI encoding argument type {pty}"\n        checkEncodingScalar arg', '        unless (paramType pty).isSome do\n          failAt p s!"unsupported ABI encoding argument type {pty}"\n        pure ()'),
    'import-dynamic-bytes-string-return-length-zero': ('let bindStmts := #[Stmt.letVar dataBinding buf.pointer, Stmt.letVar lenBinding buf.size]', 'let bindStmts := #[Stmt.letVar dataBinding buf.pointer, Stmt.letVar lenBinding (.literal 0)]'),
    'import-dynamic-bytes-string-return-pointer-zero': ('let bindStmts := #[Stmt.letVar dataBinding buf.pointer, Stmt.letVar lenBinding buf.size]', 'let bindStmts := #[Stmt.letVar dataBinding (.literal 0), Stmt.letVar lenBinding buf.size]'),
    'import-dynamic-bytes-string-return-post-drop': ('out := (out ++ buf.pre ++ bindStmts ++ env.rootPost).push (.returnBytes memStem)', 'out := (out ++ buf.pre ++ bindStmts).push (.returnBytes memStem)'),
    'import-dynamic-bytes-string-return-string-concat-truncate': ('            failAt arg s!"unsupported string.concat argument type {argTy}"\n        return ← lowerPacked args', '            failAt arg s!"unsupported string.concat argument type {argTy}"\n        return ← lowerPacked (args.extract 0 1)'),
    'import-dynamic-bytes-string-return-memret-param-guard': ('    if rawName.startsWith "_verity_memret_" then\n      failAt p s!"parameter name {rawName} uses reserved _verity_memret_ prefix"', '    if false then\n      failAt p s!"parameter name {rawName} uses reserved _verity_memret_ prefix"'),
    'import-bytes-string-storage-length-zero': ('  return { pre := pre ++ stmts, expr := .localVar len }', '  return { pre := pre ++ stmts, expr := .literal 0 }'),
    'import-bytes-string-storage-short-read-zero': ('          [.mstore (.localVar pointer) shortWord]', '          [.mstore (.localVar pointer) (.literal 0)]'),
    'import-bytes-string-storage-long-tag-zero': ('    .setStorage name (.add (.mul (.localVar newLen) (.literal 2)) (.literal 1))', '    .setStorage name (.mul (.localVar newLen) (.literal 2))'),
    'import-bytes-string-storage-cleanup-skip': ('            .letVar clearCount (.sub (.localVar oldSlotCount) (.localVar newSlotCount)),', '            .letVar clearCount (.literal 0),'),
    'import-bytes-string-storage-shadowed-read-guard': ('    if env.duplicateLayoutLabels.contains name then\n      failAt j s!"shadowed storage declaration {name} is outside this slice"\n    if let some item := env.layoutItems.find? name then\n      unless (← mNat (← mField item "astId")) == id.toNat do\n        failAt j s!"shadowed storage declaration {name} is outside this slice"\n    let info ← resolveField name j\n    if info.bytesStorage then', '    if false then\n      failAt j s!"shadowed storage declaration {name} is outside this slice"\n    if let some item := env.layoutItems.find? name then\n      unless (← mNat (← mField item "astId")) == id.toNat do\n        failAt j s!"shadowed storage declaration {name} is outside this slice"\n    let info ← resolveField name j\n    if info.bytesStorage then'),
    'import-yul-block-mulmod-tstore-let-zero': ('        yulLocals := yulLocals.insert vname binding\n        out := out ++ v.pre |>.push (.letVar binding v.expr)', '        yulLocals := yulLocals.insert vname binding\n        out := out ++ v.pre |>.push (.letVar binding (.literal 0))'),
    'import-yul-block-mulmod-tstore-drop': ('          out := out ++ slotVal.pre ++ valVal.pre |>.push (.tstore slotVal.expr valVal.expr)', '          out := out ++ slotVal.pre ++ valVal.pre'),
    'import-yul-block-mulmod-tstore-mulmod-zero': ('  pure { pre := stmts, expr := .localVar accBinding }', '  pure { pre := stmts, expr := .literal 0 }'),
    'import-yul-block-mulmod-tstore-compound-mul-add': ('        checkedMul bits { pre := #[], expr := lhs } { pre := #[], expr := rhs }', '        checkedAdd bits { pre := #[], expr := lhs } { pre := #[], expr := rhs }'),
    'import-yul-block-mulmod-tstore-narrow-local-guard': ('    if marked.contains binding then\n      failAt node "Yul read of a narrow local assigned a possibly dirty word in Yul is unsupported"', '    if false then\n      failAt node "Yul read of a narrow local assigned a possibly dirty word in Yul is unsupported"'),
    'import-merkle-and-nonces-scratch-keccak-zero': ('          pure { pre, expr := .keccak256 (.literal off) (.literal size) }', '          pure { pre, expr := .literal 0 }'),
    'import-merkle-and-nonces-mstore-drop': ('          out := out ++ valVal.pre |>.push (.mstore (.literal off) valVal.expr)', '          out := out ++ valVal.pre'),
    'import-merkle-and-nonces-incdec-op-flip': ('  let compoundOp := if operator == "++" then "+=" else "-="', '  let compoundOp := if operator == "++" then "-=" else "+="'),
    'import-merkle-and-nonces-incdec-prefix-flip': ('unless isSupportedIncDecTy ty do\n          failAt target s!"unsupported scalar local increment/decrement type {ty}"\n        let oldVar ← fresh\n        let combined ← combineStackCompound compoundOp ty (.localVar oldVar) (.literal 1) j\n        let stmts := #[Stmt.letVar oldVar (.localVar binding)] ++ combined.pre |>.push (.assignVar binding combined.expr)\n        return { pre := stmts, expr := if isPrefix then .localVar binding else .localVar oldVar }', 'unless isSupportedIncDecTy ty do\n          failAt target s!"unsupported scalar local increment/decrement type {ty}"\n        let oldVar ← fresh\n        let combined ← combineStackCompound compoundOp ty (.localVar oldVar) (.literal 1) j\n        let stmts := #[Stmt.letVar oldVar (.localVar binding)] ++ combined.pre |>.push (.assignVar binding combined.expr)\n        return { pre := stmts, expr := if isPrefix then .localVar oldVar else .localVar binding }'),
    'import-merkle-and-nonces-unwritten-scratch-guard': ('          unless validScratch do\n            failAt j "keccak256 requires scratch-space words 0x00..0x3f to be written in the same Yul block"', '          unless true do\n            failAt j "keccak256 requires scratch-space words 0x00..0x3f to be written in the same Yul block"'),
    'import-multiproof-verifiers-alloc-length-zero': ('      .letVar lenBinding lenVal.expr,', '      .letVar lenBinding (.literal 0),'),
    'import-multiproof-verifiers-array-write-zero': ('            (.mstore (.add (.add (.localVar arr.memoryPointer) (.literal 32)) (.mul key.expr (.literal 32))) stored)', '            (.mstore (.add (.add (.localVar arr.memoryPointer) (.literal 32)) (.mul key.expr (.literal 32))) (.literal 0))'),
    'import-multiproof-verifiers-bool-member-read-invert': ('let expr := if info.booleanMembers.contains qualMember then Expr.logicalNot (.logicalNot read)\n    else if let some shift', 'let expr := if info.booleanMembers.contains qualMember then Expr.logicalNot read\n    else if let some shift'),
    'import-multiproof-verifiers-root-named-ret-uncleaned': ('rootRetExprs := rootRetExprs.push (cleanHelperResultExpr rty { pre := #[], expr := rexpr })', 'rootRetExprs := rootRetExprs.push rexpr'),
    'import-multiproof-verifiers-stateful-array-index-guard': ('          if !key.pre.isEmpty && (statefulCallIn indexExpression (← get) || !pre.isEmpty) then', '          if false then'),
    'import-udvt-param-struct-hash-udvt-zero': ('            let conv ← convert uTy (← mType arg) (← lowerExpr arg) arg\n            return if (← get).viaIR then { conv with expr := cleanHelperResultExpr uTy conv } else conv', '            let conv ← convert uTy (← mType arg) (← lowerExpr arg) arg\n            return { conv with expr := .literal 0 }'),
    'import-udvt-param-struct-hash-root-param-init-zero': ('        let pbinding ← freshFor (if p.name == "" then "param" else p.name)\n        let pexpr := Expr.localVar pbinding\n        rootInit := rootInit.push (.letVar pbinding initExpr)', '        let pbinding ← freshFor (if p.name == "" then "param" else p.name)\n        let pexpr := Expr.localVar pbinding\n        let _ := initExpr\n        rootInit := rootInit.push (.letVar pbinding (.literal 0))'),
    'import-udvt-param-struct-hash-array-keccak-zero': ('  return some (.add (.localVar arrayPtr) (.literal 32), .mul (.mload (.localVar arrayPtr)) (.literal 32))', '  return some (.add (.localVar arrayPtr) (.literal 32), .literal 0)'),
    'import-udvt-param-struct-hash-chained-multi-ret-zero': ('            for i in [:results.size] do\n              let (binding, _, _) := results[i]!\n              let (valExpr, _) := retExprs.getD i (.literal 0, "")\n              pre := pre.push (.assignVar binding valExpr)', '            for i in [:results.size] do\n              let (binding, _, _) := results[i]!\n              let (_valExpr, _) := retExprs.getD i (.literal 0, "")\n              pre := pre.push (.assignVar binding (.literal 0))'),
    'import-udvt-param-struct-hash-mismatched-keccak-guard': ('  unless arrFromSize? == some arrName do return none', '  unless arrFromSize?.isSome do return none'),
    'import-struct-mapping-bytes4-interfaceid-leaf-slot-zero': ('  return (baseStmts ++ leafStmts, .localVar leafSlot)', '  return (baseStmts ++ leafStmts, .literal 0)'),
    'import-struct-mapping-bytes4-interfaceid-xor-zero': ('      acc := Nat.xor acc word', '      let _ := word\n      acc := 0'),
    'import-struct-mapping-bytes4-interfaceid-uint32-shift-drop': ('    let shifted := Stmt.letVar dest (.shr (.literal 224) a.expr)', '    let shifted := Stmt.letVar dest a.expr'),
    'import-struct-mapping-bytes4-interfaceid-calldata-guard-drop': ('        if env.bytes4Params.contains p.id then', '        if false && env.bytes4Params.contains p.id then'),
    'import-struct-mapping-bytes4-interfaceid-int-const-cmp-guard': ('      unless op == "==" || op == "!=" do\n        failAt j "implicit constant conversion to bytes4 is outside this slice"', '      unless true do\n        failAt j "implicit constant conversion to bytes4 is outside this slice"'),
    'import-erc2981-holders-arrays-msghash-whole-struct-write-zero': ('    let stored := fieldMemberLaneValue info mName mExpr\n    out := out.push (writeMember mName stored)', '    let _ := mExpr\n    out := out.push (writeMember mName (.literal 0))'),
    'import-erc2981-holders-arrays-msghash-selector-zero': ('      word := word * 16 + digit\n    return .expr { pre := #[], expr := .literal (word * 16 ^ 56) }', '      word := word * 16 + digit\n    let _ := word\n    return .expr { pre := #[], expr := .literal 0 }'),
    'import-erc2981-holders-arrays-msghash-yul-array-load-index-zero': ('  return some {\n    pre := posVal.pre,\n    expr := .mload (.add (.add (.localVar arrayPtr) (.literal 32)) (.mul posVal.expr (.literal 32)))\n  }', '  return some {\n    pre := posVal.pre,\n    expr := .mload (.add (.localVar arrayPtr) (.literal 32))\n  }'),
    'import-erc2981-holders-arrays-msghash-prefix-keccak-zero': ('    let keccakExpr := Expr.keccak256 (.literal 0) (.literal (prefixLen + 32))\n    let assignStmt ← lowerYulDirectAssignmentTarget j stmts[2]! varNode refs retName { pre := #[], expr := keccakExpr }', '    let _ := prefixLen\n    let assignStmt ← lowerYulDirectAssignmentTarget j stmts[2]! varNode refs retName { pre := #[], expr := .literal 0 }'),
    'import-erc2981-holders-arrays-msghash-flat-struct-aliasing-guard': ('  | .flatStruct srcId =>\n      unless allowFlatLocalSource do\n        failAt j "memory struct local aliasing is outside this slice"', '  | .flatStruct srcId =>\n      unless true || allowFlatLocalSource do\n        failAt j "memory struct local aliasing is outside this slice"'),
    'import-storage-struct-params-deque-shortstrings-flat-member-zero': ('        for (mName, mTy, mExpr) in memberVals do\n          let binding ← freshFor s!"{if pname == "" then "struct_param" else pname}_{mName}"\n          pre := pre.push (.letVar binding mExpr)', '        for (mName, mTy, _mExpr) in memberVals do\n          let binding ← freshFor s!"{if pname == "" then "struct_param" else pname}_{mName}"\n          pre := pre.push (.letVar binding (.literal 0))'),
    'import-storage-struct-params-deque-shortstrings-storage-to-mem-zero': ('let readVal ← atom (← memberRead #[] path mName p)\n              let binding ← freshFor s!"{if pname == "" then "struct_param" else pname}_{mName}"\n              pre := pre ++ readVal.pre |>.push (.letVar binding readVal.expr)', 'let readVal ← atom (← memberRead #[] path mName p)\n              let binding ← freshFor s!"{if pname == "" then "struct_param" else pname}_{mName}"\n              pre := pre ++ readVal.pre |>.push (.letVar binding (.literal 0))'),
    'import-storage-struct-params-deque-shortstrings-bytes-to-fixed-zero': ('    .letVar word (.bitAnd (.mload (.localVar ptr)) (.literal fullMask)),', '    .letVar word (.literal 0),'),
    'import-storage-struct-params-deque-shortstrings-compound-mapping-rhs-zero': ('      let lhsVal ← readStructMappingElement pre path mapInfo key target\n      let combined ← combineCompound operator ty lhsVal.expr rhsVal.expr expression\n      let writeStmts ← writeStructMappingElement #[] path mapInfo key combined.expr false target', '      let lhsVal ← readStructMappingElement pre path mapInfo key target\n      let combined ← combineCompound operator ty lhsVal.expr rhsVal.expr expression\n      let _ := combined.expr\n      let writeStmts ← writeStructMappingElement #[] path mapInfo key (.literal 0) false target'),
    'import-storage-struct-params-deque-shortstrings-reassigned-storage-param-guard': ('        if location == "storage" then\n          if (bodyAssignedIds body).contains pid then\n            failAt p "reassigned storage struct parameters are outside this slice"', '        if location == "storage" then\n          if false then\n            failAt p "reassigned storage struct parameters are outside this slice"'),
    'import-storage-slot-short-strings-time-raw-packed-read-shift-zero': ('  let shifted := if mInfo.byteOffset == 0 then rawWord else Expr.shr (.literal (mInfo.byteOffset * 8)) rawWord', '  let shifted := if true || mInfo.byteOffset == 0 then rawWord else Expr.shr (.literal (mInfo.byteOffset * 8)) rawWord'),
    'import-storage-slot-short-strings-time-raw-scalar-write-zero': ('  if mInfo.bitWidth == 256 && mInfo.byteOffset == 0 then\n    return pre.push (.setStorageArrayElement rawStorageFieldName wordSlot cleanVal)', '  if mInfo.bitWidth == 256 && mInfo.byteOffset == 0 then\n    let _ := cleanVal\n    return pre.push (.setStorageArrayElement rawStorageFieldName wordSlot (.literal 0))'),
    'import-storage-slot-short-strings-time-raw-mapping-slot-zero': ('    let raw := Expr.storageArrayElement rawStorageFieldName (.localVar leafSlot)', '    let raw := Expr.storageArrayElement rawStorageFieldName (.literal 0)'),
    'import-storage-slot-short-strings-time-short-string-word-zero': ('  ] ++ allocStmts.toArray ++ #[\n    .mstore (.localVar ptr) (.localVar wordBinding)\n  ]', '  ] ++ allocStmts.toArray ++ #[\n    .mstore (.localVar ptr) (.literal 0)\n  ]'),
    'import-storage-slot-short-strings-time-bytes-slot-wrapper-guard': ('                  unless sMembers.size == 1 do\n                    failAt r "StorageSlot bytes/string wrapper struct must have a single value member"', '                  unless true do\n                    failAt r "StorageSlot bytes/string wrapper struct must have a single value member"'),
    'import-enumerable-set-map-storage-arrays-push-len-no-inc': ('  let stmts : Array Stmt := #[\n    pushLengthGuard lenVal.expr,\n    .letVar newLen (.add lenVal.expr (.literal 1)),', '  let stmts : Array Stmt := #[\n    pushLengthGuard lenVal.expr,\n    .letVar newLen lenVal.expr,'),
    'import-enumerable-set-map-storage-arrays-pop-clear-skip': ('    | none =>\n        writeStorageDynamicArrayElementAtUnchecked baseDataSlot elemTy (.localVar newLen) (.literal 0) true', '    | none =>\n        pure #[]'),
    'import-enumerable-set-map-storage-arrays-read-elem-zero': ('    .letVar dest cleaned\n  ]\n  pure { pre := lenVal.pre ++ stmts, expr := .localVar dest }', '    .letVar dest cleaned\n  ]\n  pure { pre := lenVal.pre ++ stmts, expr := .literal 0 }'),
    'import-enumerable-set-map-storage-arrays-copy-to-mem-elem-zero': ('  let elemVal := if isBool then Expr.logicalNot (.logicalNot masked) else masked', '  let _ := isBool\n  let _ := masked\n  let elemVal := Expr.literal 0'),
    'import-enumerable-set-map-storage-arrays-reassigned-param-guard': ('    unless info.structDynamicArrays.isEmpty do\n      failAt target "cannot delete mapping struct with dynamic-array members"', '    unless true do\n      failAt target "cannot delete mapping struct with dynamic-array members"'),
    'import-checkpoints-and-struct-arrays-struct-push-len-no-inc': ('  let wordOff := if rawInfo.wordCount == 1 then lenVal.expr else Expr.mul lenVal.expr (.literal rawInfo.wordCount)\n  let mut stmts : Array Stmt := #[\n    pushLengthGuard lenVal.expr,\n    .letVar newLen (.add lenVal.expr (.literal 1)),', '  let wordOff := if rawInfo.wordCount == 1 then lenVal.expr else Expr.mul lenVal.expr (.literal rawInfo.wordCount)\n  let mut stmts : Array Stmt := #[\n    pushLengthGuard lenVal.expr,\n    .letVar newLen lenVal.expr,'),
    'import-checkpoints-and-struct-arrays-named-ctor-zero': ('        evaluatedByName := evaluatedByName.push (argName, mTy, .localVar snap)', '        let _ := snap\n        evaluatedByName := evaluatedByName.push (argName, mTy, .literal 0)'),
    'import-checkpoints-and-struct-arrays-bsearch-iters-zero': ('            return #[.forEach loopVar (.literal bits) [.ite condVal.expr bodyOut.toList []]]', '            let _ := bits\n            return #[.forEach loopVar (.literal 0) [.ite condVal.expr bodyOut.toList []]]'),
    'import-checkpoints-and-struct-arrays-unsafe-access-prefix-skip': ('          let prefixPre ← lowerYulStmtSlice s prefixYstmts refs ""\n          let slotVal ← lowerYul rhs', '          let _ ← lowerYulStmtSlice s prefixYstmts refs ""\n          let prefixPre : Array Stmt := #[]\n          let slotVal ← lowerYul rhs'),
    'import-checkpoints-and-struct-arrays-named-ctor-stateful-guard': ('        if statefulCallIn arg (← get) || assignmentIn arg then\n          failAt j "named struct constructor with stateful or assignment argument is outside this slice"', '        if false then\n          failAt j "named struct constructor with stateful or assignment argument is outside this slice"'),
    'import-wad-exp-and-three-key-mapping-signflip-result-zero': ('  let result ← lowerHelper falseStmts retName\n  let finalResult : Val := { pre := pre ++ result.pre, expr := result.expr }', '  let result ← lowerHelper falseStmts retName\n  let finalResult : Val := { pre := pre ++ result.pre, expr := .literal 0 }'),
    'import-wad-exp-and-three-key-mapping-top-fixed-write-zero': ('      let (name, count, write) ← match path with\n        | .zero name => pure (name, 0, fun member value => Stmt.setStorage (topStructMemberFieldName (splitSPathField name).1 member) value)', '      let (name, count, write) ← match path with\n        | .zero name => pure (name, 0, fun (member : String) (_value : Expr) => Stmt.setStorage (topStructMemberFieldName (splitSPathField name).1 member) (.literal 0))'),
    'import-wad-exp-and-three-key-mapping-top-fixed-copy-zero': ('        let (field, count, read) ← match path with\n          | .zero field => pure (field, 0, fun member => Expr.storage (topStructMemberFieldName (splitSPathField field).1 member))', '        let (field, count, read) ← match path with\n          | .zero field => pure (field, 0, fun (_member : String) => Expr.literal 0)'),
    'import-wad-exp-and-three-key-mapping-top-fixed-delete-skip': ('      let mut out := pre\n      for i in [:length] do\n        out := out.push (writeMember s!"__solidity_element_{i}" (.literal 0))\n      return out', '      let _ := length\n      let out := pre\n      return out'),
    'import-wad-exp-and-three-key-mapping-while-neq-zero-low-guard': ('            if condOp == "!=" && !env.zeroInitLocals.contains lowId then\n              failAt cond "binary-search while (low != high) requires low to be zero at loop entry"', '            if false then\n              failAt cond "binary-search while (low != high) requires low to be zero at loop entry"'),
    'import-struct-hash-domain-sep-uninit-bytes-size': ('      let effects : Array Stmt := #[.letVar pointer (.literal 96), .letVar size (.literal 0)]', '      let effects : Array Stmt := #[.letVar pointer (.literal 96), .letVar size (.literal 32)]'),
    'import-struct-hash-domain-sep-bytes-concat-reassign-size-zero': ('            if let (.localVar ptrBinding, .localVar sizeBinding) := (buf.pointer, buf.size) then\n              let rhsBuf ← lowerEncodedBytes right\n              return rhsBuf.pre ++ #[.assignVar ptrBinding rhsBuf.pointer, .assignVar sizeBinding rhsBuf.size]', '            if let (.localVar ptrBinding, .localVar sizeBinding) := (buf.pointer, buf.size) then\n              let rhsBuf ← lowerEncodedBytes right\n              return rhsBuf.pre ++ #[.assignVar ptrBinding rhsBuf.pointer, .assignVar sizeBinding (.literal 0)]'),
    'import-struct-hash-domain-sep-mem-bytes-field-len-zero': ('          let loadStmts : Array Stmt := #[\n            .letVar bytesPtr (mem.memoryMemberWord memberIndex),\n            .letVar length (.mload (.localVar bytesPtr))\n          ]', '          let loadStmts : Array Stmt := #[\n            .letVar bytesPtr (mem.memoryMemberWord memberIndex),\n            .letVar length (.literal 0)\n          ]'),
    'import-struct-hash-domain-sep-cd-bytes-field-len-zero': ('            if mem.calldataLocation then\n              let header ← fresh\n              let length ← fresh\n              let data ← fresh\n              let checks := AbiLowering.calldataBytesFieldHead\n                (.localVar (mem.abiStem ++ "_calldata")) memberIndex header length data\n              return .expr { pre := pre ++ checks.toArray, expr := .localVar length }', '            if mem.calldataLocation then\n              let header ← fresh\n              let length ← fresh\n              let data ← fresh\n              let checks := AbiLowering.calldataBytesFieldHead\n                (.localVar (mem.abiStem ++ "_calldata")) memberIndex header length data\n              return .expr { pre := pre ++ checks.toArray, expr := .literal 0 }'),
    'import-struct-hash-domain-sep-encoding-custom-revert-guard': ('            if fnHasCustomRevert env targetId && !internalHelper then\n              failAt j "effectful ABI encoding argument is unsupported"', '            if false && fnHasCustomRevert env targetId && !internalHelper then\n              failAt j "effectful ABI encoding argument is unsupported"'),
    'import-abi-decode-verifier-bool-guard-skip': ('  else if ty == "bool" then\n    some (AbiLowering.guard (.lt word (.literal 2)))', '  else if ty == "bool" then\n    none'),
    'import-abi-decode-verifier-struct-member-offset-zero': ('        for mIdx in [:members.size] do\n          let (mName, mTy, enumBound?) := members[mIdx]!\n          let wordVar ← fresh\n          let off := headCursor + 32 * mIdx', '        for mIdx in [:members.size] do\n          let (mName, mTy, enumBound?) := members[mIdx]!\n          let wordVar ← fresh\n          let off := headCursor'),
    'import-abi-decode-verifier-array-copy-skip': ('        let loopBody : List Stmt :=\n          [ .letVar elemVal (readAbiDecodeWord fromCalldata elemAddr) ] ++\n          elemChecks ++\n          [ .mstore (.add (.add (.localVar arrPtr) (.literal 32)) (.mul (.localVar copyIdx) (.literal 32))) (.localVar elemVal) ]\n        pre := pre.push (.forEach copyIdx (.localVar arrLen) loopBody)', '        let loopBody : List Stmt :=\n          [ .letVar elemVal (readAbiDecodeWord fromCalldata elemAddr) ] ++\n          elemChecks ++\n          [ .mstore (.add (.add (.localVar arrPtr) (.literal 32)) (.mul (.localVar copyIdx) (.literal 32))) (.localVar elemVal) ]\n        let _ := (copyIdx, loopBody)'),
    'import-abi-decode-verifier-dynamic-bytes-len-zero': ('        let buf : EncodedBytes := {\n          pre := #[]\n          pointer := .add (.localVar bytesPointer) (.literal 32)\n          size := .localVar byteLen\n        }', '        let buf : EncodedBytes := {\n          pre := #[]\n          pointer := .add (.localVar bytesPointer) (.literal 32)\n          size := .literal 0\n        }'),
    'import-abi-decode-enum-struct-member-bound': ('          if let some g := abiDecodeScalarGuard? mTy enumBound? (.localVar wordVar) then', '          if let some g := abiDecodeScalarGuard? mTy none (.localVar wordVar) then'),
    'import-enum-flat-struct-cast-bound-drop': ('    let check := Stmt.ite (.lt a.expr (.literal members.size))\n      [.assignVar dest a.expr] [.panicCode (.literal 0x21)]', '    let check := Stmt.ite (.literal 1)\n      [.assignVar dest a.expr] [.panicCode (.literal 0x21)]'),
    'import-enum-flat-struct-multi-return-zero': ('        results := results.push (binding, mTy, rname != "")\n        retExprs := retExprs.push (.localVar binding, mTy)\n        memberBindings := memberBindings.push (mName, mTy, binding)', '        results := results.push (binding, mTy, rname != "")\n        retExprs := retExprs.push (if mTy.startsWith "enum " then .literal 0 else .localVar binding, mTy)\n        memberBindings := memberBindings.push (mName, mTy, binding)'),
    'import-bytes-member-struct-delete-in-place': ('          if deleting then\n            let (allocPre, zeroDesc) ← zeroedBytesStructAlloc mem.structId target\n            return allocPre.push (.assignVar (mem.abiStem ++ "_memory") (.localVar (zeroDesc.abiStem ++ "_memory")))', '          if deleting then\n            let _ ← zeroedBytesStructAlloc mem.structId target\n            return #[.mstore (.localVar (mem.abiStem ++ "_memory")) (.literal 0)]'),
    'import-bytes-member-struct-copy-instead-of-share': ('private partial def ensureHeaderedBytes (buf : EncodedBytes) : M EncodedBytes := do\n  if buf.hasHeader then return buf', 'private partial def ensureHeaderedBytes (buf : EncodedBytes) : M EncodedBytes := do\n  if false && buf.hasHeader then return buf'),
    'import-votes-checkpoints-arrays-bitmaps-fnptr-param-branch-invert': ('        modify fun e =>\n          { e with fnPtrs := e.fnPtrs.insert pid ptr }', '        let collapsed := match ptr with | .branch _ t _ => FnPtr.direct t | p => p\n        modify fun e =>\n          { e with fnPtrs := e.fnPtrs.insert pid collapsed }'),
    'import-votes-checkpoints-arrays-bitmaps-discarded-fnptr-skip': ('        else if arity > 1 then\n          let (multiPre, _) ← lowerMultiCall expression\n          return multiPre\n        else\n          let result ← atom (← lowerCall expression)\n          return result.pre', '        else if arity > 1 then\n          let (multiPre, _) ← lowerMultiCall expression\n          return multiPre\n        else\n          let _ ← atom (← lowerCall expression)\n          return #[]'),
    'import-votes-checkpoints-arrays-bitmaps-root-struct-return-zero': ('              for (_, _, valExpr) in memberVals do\n                if env.rootPost.isEmpty then\n                  exprs := exprs.push valExpr', '              for (_, _, valExpr) in memberVals do\n                if env.rootPost.isEmpty then\n                  exprs := exprs.push (.literal 0)'),
    'import-votes-checkpoints-arrays-bitmaps-reassigned-fnptr-param-guard': ('    else if let some (_, _, _, _, memberSpecs) := flatStructRet? then\n      if stmts.isEmpty then', '    else if let some (_, _, _, _, memberSpecs) := flatStructRet? then\n      if true || stmts.isEmpty then'),
    'import-public-getters-and-builtins-revert-reason-empty': ('  let value ← extractStringLiteralOrConstant args[0]! true\n  return #[.require (.literal 0) value]', '  let _ ← extractStringLiteralOrConstant args[0]! true\n  return #[.revertReturndata]'),
    'import-public-getters-and-builtins-fixed-array-getter-oob-skip': ('      discard (validateEnumTypeIfNeeded leafTypeNode resolvedElemTy)\n      let dest ← fresh\n      let mut pre : Array Stmt := #[\n        .ite (.lt k0 (.literal length)) [] [.revertEmpty],\n        .letVar dest (.literal 0)\n      ]', '      discard (validateEnumTypeIfNeeded leafTypeNode resolvedElemTy)\n      let dest ← fresh\n      let mut pre : Array Stmt := #[\n        .ite (.lt k0 (.literal length)) [] [],\n        .letVar dest (.literal 0)\n      ]'),
    'import-public-getters-and-builtins-const-string-getter-empty': ('                 publicVarGetterReturns := #[if declared == "string" then .string else .bytes] }\n      let getterBindStmts := #[Stmt.letVar dataBinding buf.pointer, Stmt.letVar lenBinding buf.size]\n      return ((buf.pre ++ getterBindStmts).push (.returnBytes memStem), #[])', '                 publicVarGetterReturns := #[if declared == "string" then .string else .bytes] }\n      let _ := buf.size\n      let getterBindStmts := #[Stmt.letVar dataBinding buf.pointer, Stmt.letVar lenBinding (.literal 0)]\n      return ((buf.pre ++ getterBindStmts).push (.returnBytes memStem), #[])'),
    'import-public-getters-and-builtins-string-helper-always-reverts-guard': ('      | "ExpressionStatement" =>\n          if ← stmtAlwaysReverts [] s then\n            let effStmts ← lowerEffect s\n            return { pre := effStmts, pointer := .literal 0, size := .literal 0 }\n          else\n            failAt s "string helper must end with a return statement"', '      | "ExpressionStatement" =>\n          if true || (← stmtAlwaysReverts [] s) then\n            let effStmts ← lowerEffect s\n            return { pre := effStmts, pointer := .literal 0, size := .literal 0 }\n          else\n            failAt s "string helper must end with a return statement"'),
    'import-ecrecover-authorizer-arrays-map-static-struct-encode-zero': ('  let (_, _, sPre, memberVals) ← lowerFlatStructValue arg (some sid) true\n  let mut pre : Array Stmt := sPre\n  let mut words : List Expr := []\n  for (_, _, expr) in memberVals do\n    let v ← atom { pre := #[], expr }\n    pre := pre ++ v.pre\n    words := words ++ [v.expr]\n  return (pre, words)', '  let (_, _, sPre, memberVals) ← lowerFlatStructValue arg (some sid) true\n  let mut pre : Array Stmt := sPre\n  let mut words : List Expr := []\n  for (_, _, expr) in memberVals do\n    let v ← atom { pre := #[], expr }\n    let _ := v.expr\n    pre := pre ++ v.pre\n    words := words ++ [.literal 0]\n  return (pre, words)'),
    'import-ecrecover-authorizer-arrays-map-statevar-slot-offset-one': ('              if allowAllStateVarSlots || info.dynamicArrayElemType.isSome then\n                markField ident\n                modify fun e =>\n                  { e with yulNames := e.yulNames.insert slotName (.literal info.slot),\n                           usedRawStorage := e.usedRawStorage || info.dynamicArrayElemType.isSome }', '              if allowAllStateVarSlots || info.dynamicArrayElemType.isSome then\n                markField ident\n                modify fun e =>\n                  { e with yulNames := e.yulNames.insert slotName (.literal (info.slot + 1)),\n                           usedRawStorage := e.usedRawStorage || info.dynamicArrayElemType.isSome }'),
    'import-ecrecover-authorizer-arrays-map-storage-ptr-statevar-slot-guard': ('          let extPre ← bindYulExternalConstants s false\n          let refs ← mArr (← mField s "externalReferences")\n          let prefixPre ← lowerYulStmtSlice s prefixYstmts refs ""', '          let extPre ← bindYulExternalConstants s true\n          let refs ← mArr (← mField s "externalReferences")\n          let prefixPre ← lowerYulStmtSlice s prefixYstmts refs ""'),
    'import-struct-params-and-balances-struct-keccak-zero': ('  modify fun e => { e with encodingMemory := true }\n  let alloc := (AbiEncoding.staticWords pointer finish words).toArray\n  return some { pre := pre ++ alloc, expr := .keccak256 (.localVar pointer) (.literal byteLen) }', '  modify fun e => { e with encodingMemory := true }\n  let alloc := (AbiEncoding.staticWords pointer finish words).toArray\n  return some { pre := pre ++ alloc, expr := .literal 0 }'),
    'import-struct-params-and-balances-flat-struct-compound-skip': ('        unless isSupportedCompoundTy mTy do\n          failAt target s!"unsupported struct member compound assignment type {mTy}"\n        let rhsVal ← lowerRhs mTy\n        let combined ← combineCompound operator mTy (.localVar binding) rhsVal.expr expression\n        return rhsVal.pre ++ combined.pre |>.push (.assignVar binding combined.expr)', '        unless isSupportedCompoundTy mTy do\n          failAt target s!"unsupported struct member compound assignment type {mTy}"\n        let rhsVal ← lowerRhs mTy\n        let combined ← combineCompound operator mTy (.localVar binding) rhsVal.expr expression\n        return rhsVal.pre ++ combined.pre'),
    'import-struct-params-and-balances-flat-struct-incdec-skip': ('        unless isSupportedIncDecTy mTy do\n          failAt target s!"unsupported struct member increment/decrement type {mTy}"\n        let oldVar ← fresh\n        let combined ← combineCompound compoundOp mTy (.localVar oldVar) (.literal 1) j\n        let stmts := #[Stmt.letVar oldVar (.localVar binding)] ++ combined.pre |>.push (.assignVar binding combined.expr)\n        return { pre := stmts, expr := if isPrefix then .localVar binding else .localVar oldVar }', '        unless isSupportedIncDecTy mTy do\n          failAt target s!"unsupported struct member increment/decrement type {mTy}"\n        let oldVar ← fresh\n        let combined ← combineCompound compoundOp mTy (.localVar oldVar) (.literal 1) j\n        let stmts := #[Stmt.letVar oldVar (.localVar binding)] ++ combined.pre\n        return { pre := stmts, expr := if isPrefix then .localVar binding else .localVar oldVar }'),
    'import-struct-params-and-balances-struct-keccak-len-guard': ('  unless sizeVal.pre.isEmpty && byteLen == 32 * words.length do\n    failAt sizeNode s!"Yul struct keccak256 byte length {byteLen} does not match struct size {32 * words.length}"', '  unless true || (sizeVal.pre.isEmpty && byteLen == 32 * words.length) do\n    failAt sizeNode s!"Yul struct keccak256 byte length {byteLen} does not match struct size {32 * words.length}"'),
    'import-packed-struct-mapping-ternary-tuple-two-key-struct-getter-zero': ('        let (pre, retExprs, retTypes) ← readPublicStructGetterMembers (.two name k0 k1) #[] true\n        modify fun e => { e with publicVarGetterReturns := retTypes }\n        return (pre.push (.returnValues retExprs.toList), srcParams)', '        let (pre, retExprs, retTypes) ← readPublicStructGetterMembers (.two name k0 k1) #[] true\n        modify fun e => { e with publicVarGetterReturns := retTypes }\n        return (pre.push (.returnValues (retExprs.map (fun _ => Expr.literal 1)).toList), srcParams)'),
    'import-packed-struct-mapping-ternary-tuple-member-compound-key-pre-zero': ('        let rhsVal ← captureAssignedValue (← lowerRhs ty)\n        let lhsVar ← fresh\n        let combined ← combineCompound operator ty (.localVar lhsVar) rhsVal.expr expression\n        return (rhsVal.pre ++ pre).push (.letVar lhsVar read) ++ combined.pre |>.push (write combined.expr)', '        let rhsVal ← captureAssignedValue (← lowerRhs ty)\n        let lhsVar ← fresh\n        let combined ← combineCompound operator ty (.localVar lhsVar) rhsVal.expr expression\n        return (rhsVal.pre ++ pre).push (.letVar lhsVar (if pre.isEmpty then read else .literal 0)) ++ combined.pre |>.push (write combined.expr)'),
    'import-packed-struct-mapping-ternary-tuple-member-incdec-key-pre-zero': ('        let oldVar ← fresh\n        let newVar ← fresh\n        let combined ← combineCompound compoundOp ty (.localVar oldVar) (.literal 1) j\n        let stmts := (pre.push (.letVar oldVar read)) ++ combined.pre |>.push (.letVar newVar combined.expr) |>.push (write (.localVar newVar))\n        return { pre := stmts, expr := storageResult ty oldVar newVar }', '        let oldVar ← fresh\n        let newVar ← fresh\n        let combined ← combineCompound compoundOp ty (.localVar oldVar) (.literal 1) j\n        let stmts := (pre.push (.letVar oldVar (if pre.isEmpty then read else .literal 0))) ++ combined.pre |>.push (.letVar newVar combined.expr) |>.push (write (.localVar newVar))\n        return { pre := stmts, expr := storageResult ty oldVar newVar }'),
    'import-packed-struct-mapping-ternary-tuple-member-key-stateful-rhs-guard': ('        let hasInvalidKeyPrelude ← if pre.isEmpty then pure false\n          else if assignmentIn target || statefulCallIn target (← get) ||\n              memoryWriteIn target (← get) || !isSafeMemberWriteKeyPrelude pre then pure true\n          else if deleting then pure false\n          else do\n            let right ← mField expression "rightHandSide"\n            pure (assignmentIn right || statefulCallIn right (← get))', '        let hasInvalidKeyPrelude ← if pre.isEmpty then pure false\n          else if assignmentIn target || statefulCallIn target (← get) ||\n              memoryWriteIn target (← get) || !isSafeMemberWriteKeyPrelude pre then pure true\n          else if deleting then pure false\n          else pure false'),
    'import-timelock-and-bytes4-cast-literal-zero': ('      unless v.pre.isEmpty && n < 2 ^ 32 &&\n          (n == 0 || (raw.startsWith "0x" && hexDigits.length == 8)) do\n        failAt j s!"unsupported cast source {src} for bytes4"\n      return { pre := #[], expr := .literal (n * 16 ^ 56) }', '      unless v.pre.isEmpty && n < 2 ^ 32 &&\n          (n == 0 || (raw.startsWith "0x" && hexDigits.length == 8)) do\n        failAt j s!"unsupported cast source {src} for bytes4"\n      return { pre := #[], expr := .literal 0 }'),
    'import-timelock-and-bytes4-cast-abi-encode-tail-len-zero': ('          pre := pre ++ #[\n            .mstore (.add base (.literal (32 * headIdx))) (.sub (.localVar tailPtr) base),\n            .mstore (.localVar tailPtr) bufSize\n          ]', '          pre := pre ++ #[\n            .mstore (.add base (.literal (32 * headIdx))) (.sub (.localVar tailPtr) base),\n            .mstore (.localVar tailPtr) (.literal 0)\n          ]'),
    'import-timelock-and-bytes4-cast-const-error-eval-zero': ('      match evalConstVal? { rawConverted with expr := cleanHelperResultExpr ty rawConverted } with\n      | some n => { pre := #[], expr := .literal n }\n      | none => rawConverted', '      match evalConstVal? { rawConverted with expr := cleanHelperResultExpr ty rawConverted } with\n      | some _ => { pre := #[], expr := .literal 0 }\n      | none => rawConverted'),
    'import-timelock-and-bytes4-cast-encode-stateful-bytes-guard': ('      if ← isDynamicArg argIdx then\n        if args.size > 1 && (assignmentIn arg || statefulCallIn arg (← get)) then\n          failAt arg "effectful ABI encoding argument is unsupported"', '      if ← isDynamicArg argIdx then\n        if false then\n          failAt arg "effectful ABI encoding argument is unsupported"'),
    'import-string-bytes-mappings-uri-storage-strings-mstore8-zero': ('          let cleared := Expr.bitAnd (.mload wordAddr) (.bitNot byteMask)\n          let newByte := Expr.shl shift (.bitAnd valVal.expr (.literal 0xff))\n          out := out ++ addrVal.pre ++ valVal.pre |>.push (.mstore wordAddr (.bitOr cleared newByte))', '          let cleared := Expr.bitAnd (.mload wordAddr) (.bitNot byteMask)\n          let _ := valVal.expr\n          let newByte := Expr.shl shift (.literal 0)\n          out := out ++ addrVal.pre ++ valVal.pre |>.push (.mstore wordAddr (.bitOr cleared newByte))'),
    'import-string-bytes-mappings-uri-storage-strings-mapping-slot-zero': ('              if info.bytesStorage && info.keyCount == count then\n                markField name\n                let (slotStmts, slotExpr) ← computeSPathBaseSlot path info 0 j\n                return some (pre ++ slotStmts, "", slotExpr, info.stringStorage)', '              if info.bytesStorage && info.keyCount == count then\n                markField name\n                let (slotStmts, _) ← computeSPathBaseSlot path info 0 j\n                return some (pre ++ slotStmts, "", .literal 0, info.stringStorage)'),
    'import-string-bytes-mappings-uri-storage-strings-while-true-break-immediately': ('    let iterStmts := bodyOut.toList ++ [Stmt.ite breakCondVal.expr [.assignVar doneVar (.literal 1)] []]\n    return #[\n      .letVar doneVar (.literal 0),\n      .forEach loopVar (.literal bits) [.ite (.eq (.localVar doneVar) (.literal 0)) iterStmts []]\n    ]', '    let _ := breakCondVal.expr\n    let iterStmts := bodyOut.toList ++ [Stmt.assignVar doneVar (.literal 1)]\n    return #[\n      .letVar doneVar (.literal 0),\n      .forEach loopVar (.literal bits) [.ite (.eq (.localVar doneVar) (.literal 0)) iterStmts []]\n    ]'),
    'import-string-bytes-mappings-uri-storage-strings-mapping-write-stateful-rhs-guard': ('      let right ← mField expression "rightHandSide"\n      if !pre.isEmpty && (assignmentIn right || statefulCallIn right (← get)) then\n        failAt target "mapping bytes/string write key prelude with stateful RHS is unsupported"\n      return ← lowerStorageBytesWrite "" (pre ++ slotStmts) target right slotExpr (some info.stringStorage)', '      let right ← mField expression "rightHandSide"\n      if false then\n        failAt target "mapping bytes/string write key prelude with stateful RHS is unsupported"\n      return ← lowerStorageBytesWrite "" (pre ++ slotStmts) target right slotExpr (some info.stringStorage)'),
    'import-strings-hex-arrays-bitmaps-fixed-bytes-index-zero': ('                let bAtom ← atom baseVal\n                let pre := bAtom.pre ++ key.pre ++ #[.ite (.lt key.expr (.literal byteW)) [] [.panicCode (.literal 0x32)]]\n                return .expr { pre, expr := .shl (.literal 248) (.byte key.expr bAtom.expr) }', '                let bAtom ← atom baseVal\n                let pre := bAtom.pre ++ key.pre ++ #[.ite (.lt key.expr (.literal byteW)) [] [.panicCode (.literal 0x32)]]\n                return .expr { pre, expr := .literal 0 }'),
    'import-strings-hex-arrays-bitmaps-byte-buf-write-zero': ('            let clearedWord := Expr.bitAnd (.mload wordAddr) (.bitNot byteMask)\n            let updatedWord := if deleting then clearedWord else Expr.bitOr clearedWord (.shl shiftBits topByte)', '            let clearedWord := Expr.bitAnd (.mload wordAddr) (.bitNot byteMask)\n            let _ := (shiftBits, topByte)\n            let updatedWord := if deleting then clearedWord else clearedWord'),
    'import-strings-hex-arrays-bitmaps-dec-for-count-zero': ('[.assignVar countBinding (.sub cleanStart.expr lowerVal.expr)] []', '[.assignVar countBinding (.literal 0)] []'),
    'import-strings-hex-arrays-bitmaps-stateful-fixed-bytes-index-guard': ('                if statefulCallIn baseExpression (← get) || statefulCallIn indexExpression (← get) ||\n                   assignmentIn baseExpression || assignmentIn indexExpression then\n                  failAt j "stateful or assignment fixed-bytes index is unsupported"', '                if false then\n                  failAt j "stateful or assignment fixed-bytes index is unsupported"'),
    'import-ecdsa-merkle-checkpoints-storage-slot-yul-byte-buf-len-zero': ('  if let some buf ← yulByteBufferByName? addrNode then\n    return some { pre := buf.pre, expr := buf.size }', '  if let some buf ← yulByteBufferByName? addrNode then\n    return some { pre := buf.pre, expr := .literal 0 }'),
    'import-ecdsa-merkle-checkpoints-storage-slot-yul-byte-buf-word-zero': ('  let some (buf, off) := matched? | return none\n  return some {\n    pre := buf.pre,\n    expr := .mload (.add buf.pointer (.literal (off - 32)))\n  }', '  let some (buf, _off) := matched? | return none\n  return some {\n    pre := buf.pre,\n    expr := .literal 0\n  }'),
    'import-ecdsa-merkle-checkpoints-storage-slot-raw-bytes-slot-zero': ('          if let some isString := rawBytesString? then\n            let slotBinding ← freshFor "raw_slot"\n            pre := pre ++ extPre ++ prefixPre ++ slotVal.pre |>.push (.letVar slotBinding slotVal.expr)\n            let bpath := SPath.bytesSlot ("", .localVar slotBinding) isString', '          if let some isString := rawBytesString? then\n            let slotBinding ← freshFor "raw_slot"\n            pre := pre ++ extPre ++ prefixPre ++ slotVal.pre |>.push (.letVar slotBinding slotVal.expr)\n            let bpath := SPath.bytesSlot ("", .literal 0) isString'),
    'import-ecdsa-merkle-checkpoints-storage-slot-unaligned-byte-mload-guard': ('  unless value ≥ 32 && value < 2^256 && value % 32 == 0 do return none', '  unless value ≥ 16 && value < 2^256 do return none'),
    'import-create2-clones-msgdata-deque-create2-word0-zero': ('    let word0 := Expr.bitOr (.literal prefixWord) (.bitOr (.shl (.literal 88) deployerMasked) (.shr (.literal 168) saltVal.expr))\n    let word1 := Expr.bitOr (.shl (.literal 88) saltVal.expr) (.shr (.literal 168) bytecodeHashVal.expr)', '    let _ := (prefixWord, deployerMasked)\n    let word0 := Expr.literal 0\n    let word1 := Expr.bitOr (.shl (.literal 88) saltVal.expr) (.shr (.literal 168) bytecodeHashVal.expr)'),
    'import-create2-clones-msgdata-deque-clones-init-hash-zero': ('      .mstore (.localVar ptrBinding) initWord0,\n      .mstore (.add (.localVar ptrBinding) (.literal 32)) initWord1,\n      .letVar initHashBinding (.keccak256 (.localVar ptrBinding) (.literal 55)),', '      .mstore (.localVar ptrBinding) initWord0,\n      .mstore (.add (.localVar ptrBinding) (.literal 32)) initWord1,\n      .letVar initHashBinding (.literal 0),'),
    'import-create2-clones-msgdata-deque-pop-loop-done-immediately': ('      let iterPre := if popLeft then popVal.pre ++ targetVal.pre else targetVal.pre ++ popVal.pre\n      let iterStmts := iterPre.toList ++ [Stmt.ite (.eq popVal.expr targetVal.expr) [.assignVar doneVar (.literal 1)] []]', '      let iterPre := if popLeft then popVal.pre ++ targetVal.pre else targetVal.pre ++ popVal.pre\n      let _ := (popVal.expr, targetVal.expr)\n      let iterStmts := iterPre.toList ++ [Stmt.assignVar doneVar (.literal 1)]'),
    'import-create2-clones-msgdata-deque-nonempty-pop-loop-body-guard': ('      unless bodyStmts.isEmpty do\n        failAt body "deque pop while loop body must be empty"', '      if false then\n        failAt body "deque pop while loop body must be empty"'),
    'import-governor-slice-proposer-delay-calldata-slice-fixed-zero': ('    let stmts : Array Stmt := slicePre ++ loadRaw ++ #[\n      .letVar word (.bitAnd (.localVar rawWord) (.literal fullMask)),', '    let stmts : Array Stmt := slicePre ++ loadRaw ++ #[\n      .letVar word (.literal 0),'),
    'import-governor-slice-proposer-delay-tail-mload-zero': ('    let wordExpr := Expr.bitOr\n      (.shl (.localVar shiftVar) (.mload (.localVar alignedVar)))\n      (.shr (.sub (.literal 256) (.localVar shiftVar)) (.mload (.add (.localVar alignedVar) (.literal 32))))\n    return some { pre, expr := wordExpr }', '    let wordExpr := Expr.bitOr\n      (.shl (.localVar shiftVar) (.mload (.localVar alignedVar)))\n      (.shr (.sub (.literal 256) (.localVar shiftVar)) (.mload (.add (.localVar alignedVar) (.literal 32))))\n    let _ := wordExpr\n    return some { pre, expr := .literal 0 }'),
    'import-governor-slice-proposer-delay-tuple-member-write-skip': ('              markField name\n              lvalPre := lvalPre ++ pre ++ keyPre ++ converted.pre ++ enumPre |>.push (.letVar valSnap checkedExpr)\n              deferredTargetWrites := deferredTargetWrites.push (write (.localVar valSnap))', '              let _ := write\n              markField name\n              lvalPre := lvalPre ++ pre ++ keyPre ++ converted.pre ++ enumPre |>.push (.letVar valSnap checkedExpr)'),
    'import-governor-slice-proposer-delay-unaligned-tail-offset-guard': ('    let some k := Compiler.Hex.parseHexNat? raw <|> raw.toNat? | return none\n    unless 1 ≤ k && k ≤ 32 do return none', '    let some k := Compiler.Hex.parseHexNat? raw <|> raw.toNat? | return none\n    unless 1 ≤ k && k ≤ 64 do return none'),
    'import-access-manager-target-role-calldata-helper-slice-size-zero': ('      else if let some buf := (← get).byteBuffers.find? id.toNat then\n        if (← mType base) == "bytes calldata" then\n          pure (some (buf.pre, buf.pointer, buf.size, false, false))\n        else\n          pure none', '      else if let some buf := (← get).byteBuffers.find? id.toNat then\n        if (← mType base) == "bytes calldata" then\n          pure (some (buf.pre, buf.pointer, .literal 0, false, false))\n        else\n          pure none'),
    'import-access-manager-target-role-packed-bytes1-pad-shift': ('    let padded := if ty == "bytes4" || ty == "bytes1" then cleaned else Expr.mul cleaned (.literal (2^(8*(32-size))))', '    let padded := if ty == "bytes4" then cleaned else Expr.mul cleaned (.literal (2^(8*(32-size))))'),
    'import-access-manager-target-role-mapping-bytes4-key-zero': ('      let convKey ← if baseTy.startsWith "mapping(bytes4 =>" then\n        convert "bytes4" (← mType indexExpression) rawKey indexExpression\n      else\n        pure rawKey', '      let convKey ← if baseTy.startsWith "mapping(bytes4 =>" then\n        pure { pre := rawKey.pre, expr := .literal 0 }\n      else\n        pure rawKey'),
    'import-access-manager-target-role-narrow-bytes-event-guard': ('          match modelType with\n          | .uintN _ | .bytesN _ => failAt argument "event direct parameter type differs from its declaration"', '          match modelType with\n          | .uintN _ => failAt argument "event direct parameter type differs from its declaration"'),
})

# `unchecked` wrapping and lexical scope, observed through UncheckedSequence.
MUTANTS.update({
    'import-unchecked-block-add-wrap': ('let wrapped := if bits < 256 then Expr.bitAnd (.add a.expr b.expr) (.literal (2 ^ bits - 1)) else .add a.expr b.expr',
                                        'let wrapped := Expr.add a.expr b.expr'),
    'import-unchecked-block-sub-wrap': ('let wrapped := if bits < 256 then Expr.bitAnd (.sub a.expr b.expr) (.literal (2 ^ bits - 1)) else .sub a.expr b.expr',
                                        'let wrapped := Expr.sub a.expr b.expr'),
    'import-unchecked-block-root': ('modify fun e => { e with unchecked := true }\n          let (uncheckedNested, uncheckedReturned) ← lowerRootStatements',
                                    'let (uncheckedNested, uncheckedReturned) ← lowerRootStatements'),
    'import-unchecked-block-helper-reset': ('private partial def inlineFn (fnId : Nat) (args : Array CallArg) (at_ : Json) : M Val := do\n  if (← get).stack.contains fnId then\n    if let some v ← trySignFlipSelfCall? fnId args at_ then\n      return v\n    failAt at_ s!"recursive call {fnId}"\n  let some fn := (← get).funs.find? fnId | failAt at_ s!"unresolved function {fnId}"\n  -- External library calls (DELEGATECALL) are rejected at the call site unless\n  -- `admitLinkedLibraryCall` admits them (value, storage or copied `bytes memory`\n  -- arguments), so a root calldata descriptor only reaches helpers in this frame.\n  let saved := ← get\n  let savedYul := saved.yulNames\n  let savedFile := (← get).currentFile\n  let frameFile := (← get).nodeFile.find? fnId |>.getD (← get).currentFile\n  let frame := fnId :: (← get).stack\n  let implemented := (field? fn "implemented").bind (fun v => v.getBool?.toOption) |>.getD true\n  let some body := (field? fn "body").filter (!·.isNull)\n    | failNoBody fn at_\n  unless implemented do failNoBody fn at_\n  modify fun e => { e with stack := frame, currentFile := frameFile, unchecked := e.legacyWrapping, bodyAssigned := bodyAssignedIds body, zeroInitLocals := #[] }',
                                            'private partial def inlineFn (fnId : Nat) (args : Array CallArg) (at_ : Json) : M Val := do\n  if (← get).stack.contains fnId then\n    if let some v ← trySignFlipSelfCall? fnId args at_ then\n      return v\n    failAt at_ s!"recursive call {fnId}"\n  let some fn := (← get).funs.find? fnId | failAt at_ s!"unresolved function {fnId}"\n  -- External library calls (DELEGATECALL) are rejected at the call site unless\n  -- `admitLinkedLibraryCall` admits them (value, storage or copied `bytes memory`\n  -- arguments), so a root calldata descriptor only reaches helpers in this frame.\n  let saved := ← get\n  let savedYul := saved.yulNames\n  let savedFile := (← get).currentFile\n  let frameFile := (← get).nodeFile.find? fnId |>.getD (← get).currentFile\n  let frame := fnId :: (← get).stack\n  let implemented := (field? fn "implemented").bind (fun v => v.getBool?.toOption) |>.getD true\n  let some body := (field? fn "body").filter (!·.isNull)\n    | failNoBody fn at_\n  unless implemented do failNoBody fn at_\n  modify fun e => { e with stack := frame, currentFile := frameFile, unchecked := e.unchecked, bodyAssigned := bodyAssignedIds body, zeroInitLocals := #[] }'),
})

MUTANTS.update({
    'import-unchecked-block-end': ('modify fun e => { e with unchecked := e.legacyWrapping, yulNames, yulMemoryArrays, yulMemoryStructs }',
                                   'modify fun e => { e with yulNames, yulMemoryArrays, yulMemoryStructs }'),
    'import-unchecked-block-if-restore': ('yulMemoryStructs := saved.yulMemoryStructs,\n                   unchecked := saved.unchecked }\n        let restReturns',
                                          'yulMemoryStructs := saved.yulMemoryStructs }\n        let restReturns'),
})

# Literal tuple initializers and skipped declaration components, observed through TupleSequence.
MUTANTS.update({
    'import-tuple-destructuring-component-order': ('pre := pre ++ val.pre', 'pre := val.pre ++ pre'),
    'import-tuple-destructuring-skip': ('        | failAt d s!"unsupported tuple local type {ty}"\n      let (retExpr, retTy) := retExprs.getD off (.literal 0, "")',
                                        '        | failAt d s!"unsupported tuple local type {ty}"\n      let (retExpr, retTy) := retExprs.getD (decls.size - 1 - off) (.literal 0, "")'),
})

MUTANTS.update({
    'import-msg-sig-mask': ('| "sig" => pure (Expr.bitAnd (.calldataload (.literal 0)) (.literal ((2 ^ 32 - 1) * 2 ^ 224)))',
        '| "sig" => pure (Expr.bitAnd (.calldataload (.literal 0)) (.literal (2 ^ 32 - 1)))'),
    'import-msg-sig-offset': ('| "sig" => pure (Expr.bitAnd (.calldataload (.literal 0)) (.literal ((2 ^ 32 - 1) * 2 ^ 224)))',
        '| "sig" => pure (Expr.bitAnd (.calldataload (.literal 4)) (.literal ((2 ^ 32 - 1) * 2 ^ 224)))'),
    # Denote reads `calldataload(0)` as the selector word alone, so only the
    # solc-vs-compiled comparison sees the argument bytes a dropped mask leaks.
    'import-msg-sig-unmasked': ('| "sig" => pure (Expr.bitAnd (.calldataload (.literal 0)) (.literal ((2 ^ 32 - 1) * 2 ^ 224)))',
        '| "sig" => pure (.calldataload (.literal 0))'),
    # A mask one byte short clears the selector's last byte.
    'import-msg-sig-mask-width': ('| "sig" => pure (Expr.bitAnd (.calldataload (.literal 0)) (.literal ((2 ^ 32 - 1) * 2 ^ 224)))',
        '| "sig" => pure (Expr.bitAnd (.calldataload (.literal 0)) (.literal ((2 ^ 24 - 1) * 2 ^ 232)))'),
})


MUTANTS.update({
    'import-fixed-bytes-literal-align': ('return some { pre := #[], expr := .literal (word * 16 ^ (64 - hex.length)) }',
        'return some { pre := #[], expr := .literal word }'),
    'import-fixed-bytes-widen': ('      if aw ≤ pw then return v\n',
        '      if aw ≤ pw then return { v with expr := .shr (.literal 8) v.expr }\n'),
})


MUTANTS.update({
    # #2832: the dirty-padding ABI guard for bytes2..bytes31 parameters, the narrowing
    # mask of `bytesN(bytesM)` and the alignment shift of `bytesN(uint{8N})`.
    'import-fixed-bytes-width-guard': ('            if 0 < byteW && byteW < 32 && byteW != 4 then\n',
        '            if 0 < byteW && byteW < 2 then\n'),
    'import-fixed-bytes-width-narrow': ('        if sw ≤ tw then return v\n',
        '        if true then return v\n'),
    'import-fixed-bytes-width-shift': ('(.shl (.literal (8 * (32 - tw)))',
        '(.shl (.literal (8 * (31 - tw)))'),
})


MUTANTS.update({
    'import-narrow-for-panic': ('out := out.push (.ite (.lt limit cap) [] [.panicCode (.literal 0x11)])',
        'out := out.push (.ite (.lt limit cap) [] [])'),
    'import-narrow-for-cap': ('let cap := Expr.literal (2 ^ counterBits)',
        'let cap := Expr.literal (2 ^ counterBits - 1)'),
    'import-narrow-for-literal-bound': ('if let .literal n := bound.expr then return n ≥ 2 ^ counterBits',
        'if let .literal n := bound.expr then return n > 2 ^ counterBits'),
    'import-narrow-for-typed-bound': ('| some bits => pure (bits > counterBits)',
        '| some bits => pure (bits > counterBits + 8)'),
})


# Loop forms (#2712, #2726, #2710): the exit store of a pre-declared counter, the
# once-read storage length, and `break` versus `continue` in helper loops.
MUTANTS.update({
    'import-predeclared-for-exit-store': ('out := out.push (.assignVar dest limit)',
        'out := out.push (.assignVar dest (.literal 0))'),
    'import-storage-array-length-bound-skip': ('    out := out.push (.forEach binding limit bodyOut.toList)',
        '    out := out.push (.forEach binding (if storageLength then .literal 0 else limit) bodyOut.toList)'),
    'import-helper-loop-break-as-continue': ('let code := if kind == "Break" then 2 else 1',
        'let code := if kind == "Break" then 1 else 1'),
    'import-helper-loop-return-ignored': ('pure (v.pre ++ #[.assignVar retVal v.expr, .assignVar retFlag (.literal 1)])',
        'pure (v.pre ++ #[.assignVar retVal v.expr, .assignVar retFlag (.literal 0)])'),
    'import-helper-loop-return-keep-iterating': ('    out := out.push (.forEachWhile binding limit guard bodyOut.toList)',
        '    out := out.push (.forEach binding limit bodyOut.toList)'),
    'import-for-stride-panic': (
        '    else [.ite (.gt (.localVar counterBinding) (.literal maxBeforeStep))\n'
        '            [.panicCode (.literal 0x11)] []]',
        '    else []'),
    'import-for-stride-trip-count': (
        '  let tripExpr : Expr :=\n'
        '    .add (.div (.sub diffExpr (.literal 1)) (.literal kStep)) (.literal 1)',
        '  let tripExpr : Expr :=\n'
        '    .add (.div diffExpr (.literal kStep)) (.literal 1)'),
    'import-for-stride-early-exit-panic': (
        '  let postStepStmts : List Stmt := match earlyExitGuard with\n'
        '    | some guard => if postStepCore.isEmpty then [] else [.ite guard postStepCore []]\n'
        '    | none => postStepCore',
        '  let postStepStmts : List Stmt := postStepCore'),
    'import-for-stride-counter-scale': (
        '    | .literal 0 => .mul (.localVar iterIdx) (.literal kStep)',
        '    | .literal 0 => .localVar iterIdx'),
    'import-general-while-sentinel-underflow-cap': (
        '        if checked then\n'
        '          #[.letVar countBinding (.add v0 (.literal 1)),\n'
        '            .ite (.ge v0 s0) [.assignVar countBinding (.sub v0 s0)] []]',
        '        if checked then\n'
        '          #[.letVar countBinding (.literal 0),\n'
        '            .ite (.ge v0 s0) [.assignVar countBinding (.sub v0 s0)] []]'),
    'import-general-while-nonpure-cond-recheck': (
        '    let recheckStmts : List Stmt :=\n'
        '      [.assignVar keepGoing (.literal 0)] ++ condNext.pre.toList ++\n'
        '      [.ite condNextClean [.assignVar keepGoing (.literal 1)] []]',
        '    let recheckStmts : List Stmt :=\n'
        '      [.assignVar keepGoing (.literal 0)] ++ condNext.pre.toList'),
    'import-struct-string-copy-tail-cleanup': (
        '    cleanupStmts ++\n'
        '    [ .ite (.gt (.localVar newLen) (.literal 31))\n'
        '        writeLongStmts\n'
        '        writeShortStmts ]',
        '    [ .ite (.gt (.localVar newLen) (.literal 31))\n'
        '        writeLongStmts\n'
        '        writeShortStmts ]'),
    'import-struct-string-delete-skip-bytes': (
        '      for bInfo in info.structBytesMembers do\n'
        '        out := out ++ (← lowerStorageBytesDelete #[] "" (rawStructMemberSlot baseSlot bInfo.wordOffset))',
        '      for _bInfo in info.structBytesMembers do\n'
        '        pure ()'),
    'import-struct-string-viair-delete-padding': (
        '        for w in scalarWords do\n'
        '          out := out.push (.setStorageArrayElement rawStorageFieldName (rawStructMemberSlot baseSlot w) (.literal 0))',
        '        for _w in scalarWords do\n'
        '          pure ()'),
})
# `bytesN` (N < 32) storage struct members (#3105): the value's `N` high bytes move between the
# left-aligned word and the right-aligned lane. Dropping either shift stores or loads the wrong
# bytes; the first raw-slot / top-level write and read-back of `check_struct_bytesn_member` kill each.
MUTANTS.update({
    'import-struct-bytesn-raw-store-lane': (
        'else if let some shift := fixedBytesLaneShift? mInfo.ty then Expr.shr (.literal shift) valExpr',
        'else if let some _ := fixedBytesLaneShift? mInfo.ty then valExpr'),
    'import-struct-bytesn-field-load-lane': (
        '      Expr.shl (.literal shift) read',
        '      read'),
    'import-struct-bytesn-field-store-lane': (
        '  | some shift => Expr.shr (.literal shift) value',
        '  | some _ => value'),
    # Whole-struct `delete` of a top-level / mapping struct under via-IR zeroes every struct word
    # (padding included) for every packed scalar struct, not only those with string/bytes members.
    'import-struct-viair-delete-whole-words': (
        '    let zeroWords := (← get).viaIR\n',
        '    let zeroWords := (← get).viaIR && !info.structBytesMembers.isEmpty\n'),
    # Computed-key member writes (#2839): solc evaluates RHS before mapping keys; flipping
    # `(value.pre ++ pre)` to `(pre ++ value.pre)` makes `assignDualOrder(d, 0, 0)` raise
    # `Panic(0x11)` instead of `Panic(0x12)` and is killed by `check_computed_key_member_write`.
    'import-computed-key-member-write-rhs-order': (
        '        return (value.pre ++ pre).push (write value.expr)\n',
        '        return (pre ++ value.pre).push (write value.expr)\n'),
})


# Root ABI parameters (#2711, #2708, #2701): byte buffers of `string` struct
# members, from memory (payload pointer) and from calldata (member word); the
# root argument tuple pointer, the `bytes[]` element bound, the calldata tail
# base, the base of the eager memory copy of each element, and the struct a
# root memory array must not allocate (it moves every `Panic(0x41)` boundary).
MUTANTS.update({
    'import-root-param-string-member-pointer': ('pointer := .add (.localVar bytesPtr) (.literal 32),',
                                                'pointer := .add (.localVar bytesPtr) (.literal 0),'),
    'import-root-param-string-calldata-member': (
        '            (.localVar (mem.abiStem ++ "_calldata")) memberIndex header length data\n          let pointer ← fresh',
        '            (.localVar (mem.abiStem ++ "_calldata")) (memberIndex + 1) header length data\n          let pointer ← fresh'),
    'import-root-param-lowering-tuple': ('let tuple := Stmt.letVar calldataPointer (.literal 4)',
                                         'let tuple := Stmt.letVar calldataPointer (.literal 36)'),
    'import-root-param-lowering-bytes-copy': ('memoryBytesAt (.localVar data) slot element',
                                              'memoryBytesAt (.localVar header) slot element'),
    'import-root-param-bytes-element-bound': ('[] [.panicCode (.literal 0x32)]] ++ tail.toArray',
                                              '[] []] ++ tail.toArray'),
    'import-root-param-bytes-element-base': ('let tail := AbiLowering.calldataBytesTailAt (.localVar data)',
                                             'let tail := AbiLowering.calldataBytesTailAt (.localVar header)'),
    'import-root-param-lowering-memory-wrapper': (
        'materializeFromCalldata calldataPointer stem schema (wrapper := false)',
        'materializeFromCalldata calldataPointer stem schema (wrapper := true)'),
})
# Signed-tail calldata `bytes` converted to memory: via-IR's
# `add(data, len) <= calldatasize()` check emitted for the wrong pipeline, and a
# `bytes[]` element not marked as signed-tail. Each is killed by the first
# wrapped-offset call (`elementHash` with offset 2^255, the fourth call), well
# inside the 200-transaction budget.
MUTANTS.update({
    'import-calldata-bytes-conversion-pipeline': (
        'if convert && (← get).viaIR then',
        'if convert && !(← get).viaIR then'),
    'import-calldata-bytes-element-signed-tail': (
        'lengthBinding := elemLength, dataBinding := elemData, signedTail := true }',
        'lengthBinding := elemLength, dataBinding := elemData, signedTail := false }'),
})
# Arrays of dynamic structs (#2841): the calldata element tail relative to the
# array data (not its length word), the element head-size bound of
# `access_calldata_tail`, and the 64-bit element offset bound of the eager
# memory copy (a backwards offset must revert there).
MUTANTS.update({
    'import-root-param-dynamic-struct-element-base': (
        '.letVar element (.add (.localVar data) relative)]',
        '.letVar element (.add (.localVar header) relative)]'),
    'import-root-param-dynamic-struct-tail-bound': (
        '(.literal (32*fields.length - 1))',
        '(.literal 31)'),
    'import-root-param-lowering-dynamic-struct-offset-bound': (
        '[guard (.le relative (.literal (2^64-1))),\n        .letVar source',
        '[guard (.le relative (.literal (2^256-1))),\n        .letVar source'),
    # A `bytes` field of a dynamic struct-array element not marked signed-tail:
    # via-IR's conversion check is lost for `keccak256(xs[i].f)`.
    'import-root-param-dynamic-struct-field-signed-tail': (
        'let desc := { fieldDesc with signedTail := true }',
        'let desc := { fieldDesc with signedTail := false }'),
    'import-abi-scalar-validation-signed': (
        '      if width.val < 31 then\n'
        '        [guard (.eq value (.signextend (.literal width.val) value))]\n'
        '      else []',
        '      if width.val < 31 then [] else []'),
    'import-abi-scalar-validation-fixed-bytes': (
        '      let lowMask := 2 ^ (8 * (31 - width.val)) - 1\n'
        '      [guard (.eq (.bitAnd value (.literal lowMask)) (.literal 0))]',
        '      []'),
    'import-root-param-lowering-static-struct-inline': (
        '    if schema.any AbiSchema.isDynamicMember then\n'
        '      tupleHead calldataPointer rootHeadWords parameterHeadWord schema.length',
        '    if true then\n'
        '      tupleHead calldataPointer rootHeadWords parameterHeadWord schema.length'),
})
# Synthetic construct fixtures: a one-slot footprint for static-array struct members and the
# nested struct mapping's member slot one word off each diverge on A/B/C. Storing the dirty
# Yul word into a `bool` / `address` local instead of its cleanup is an equivalent mutant under
# via-IR (every Solidity-level consumer cleans it again: branches, comparisons, `!`,
# conversions, storage, events, mapping keys, `abi.encode` / `abi.encodePacked`); the observable
# case, a raw Yul read, is covered by `import-yul-block-mulmod-tstore-narrow-local-guard`.
MUTANTS.update({
    'import-synthetic-gap-footprint': ('          currWord := currWord + words',
                                       '          currWord := currWord + 1'),
    'import-synthetic-nested-mapping-member-slot': (
        'computeSPathBaseSlot path info mapInfo.wordOffset j',
        'computeSPathBaseSlot path info (mapInfo.wordOffset + 1) j'),
    'import-yul-array-length-shrink-ignore': (
        '        return #[\n'
        '          .letVar newLenBinding lenExpr,\n'
        '          .mstore (.localVar arr.memoryPointer) (.localVar newLenBinding),\n'
        '          .assignVar arr.lengthBinding (.localVar newLenBinding)\n'
        '        ]',
        '        return #[\n'
        '          .letVar newLenBinding lenExpr\n'
        '        ]'),
    'import-yul-array-length-shrink-off-by-one': (
        '        let newLenBinding ← fresh\n'
        '        return #[\n'
        '          .letVar newLenBinding lenExpr,',
        '        let newLenBinding ← fresh\n'
        '        return #[\n'
        '          .letVar newLenBinding (.add lenExpr (.literal 1)),'),
    'import-yul-array-length-shrink-bound-guard': (
        '            if knownLe st lhs capLen then (st, some .proved)',
        '            if true then (st, some .proved)'),
    'import-mutable-nested-memory-structs-copy-param': (
        '                (.flatStruct flat.structId flat.structName memberVals #[] true (some flat.members))',
        '                (.flatStruct flat.structId flat.structName memberVals #[] false none)'),
    'import-mutable-nested-memory-structs-tuple-no-flat-snapshot': (
        'private def isMutableLocalBinding (env : Env) (name : String) : Bool :=\n'
        '  env.writableLocals.toList.any (fun (_, b) => b == name) ||\n'
        '    env.flatStructs.toList.any (fun (_, f) => f.members.any (fun (_, _, b) => b == name))',
        'private def isMutableLocalBinding (env : Env) (name : String) : Bool :=\n'
        '  env.writableLocals.toList.any (fun (_, b) => b == name)'),
    # `S[] memory` with `string`/`bytes` members (#3030): each guard rejects an exact control.
    'import-struct-array-return-delete-guard': (
        '              if deleting then\n'
        '                failAt target ("delete of an element of a memory struct array whose struct has " ++\n'
        '                  "string or bytes members is outside this slice")',
        '              if deleting then\n'
        '                return #[]'),
    'import-struct-array-return-stateful-source-guard': (
        '  if statefulCallIn right (← get) || assignmentIn right then\n'
        '    failAt right "stateful or assignment storage struct source is unsupported"',
        '  if false then\n'
        '    failAt right "stateful or assignment storage struct source is unsupported"'),
    'import-struct-array-return-new-only-guard': (
        '      unless optStr j "kind" == some "functionCall" &&\n'
        '          (← mKind (← mField j "expression")) == "NewExpression" do\n'
        '        failAt j unsupported\n'
        '      allocateNewScalarArray "" j (structMemArrayTag sid)',
        '      unless optStr j "kind" == some "functionCall" &&\n'
        '          true do\n'
        '        failAt j unsupported\n'
        '      allocateNewScalarArray "" j (structMemArrayTag sid)'),
    'import-struct-array-return-member-kind-guard': (
        'private def structArrayReturnScalarKind : SolidityAbi.ScalarKind → Bool\n'
        '  | .uint _ | .address | .bool | .bytes32 => true\n'
        '  | _ => false',
        'private def structArrayReturnScalarKind : SolidityAbi.ScalarKind → Bool\n'
        '  | _ => true'),
    'import-nested-memory-array-return-offset': (
        '    [ .mstore (.add (.localVar heads) (.mul (.localVar idx) (.literal 32)))\n'
        '        (.sub (.localVar rowDst) (.localVar heads))',
        '    [ .mstore (.add (.localVar heads) (.mul (.localVar idx) (.literal 32)))\n'
        '        (.sub (.localVar rowDst) (.localVar base))'),
    'import-nested-memory-array-helper-result': (
        '            pure (valPre ++ #[.assignVar result.pointer (.localVar value.pointer),\n'
        '              .assignVar result.lengthBinding (.localVar value.lengthBinding)] ++ (← get).helperPost)',
        '            pure (valPre ++ #[.assignVar result.pointer (.literal 96),\n'
        '              .assignVar result.lengthBinding (.literal 0)] ++ (← get).helperPost)'),
    'import-while-prefix-exit-guard': (
        '      unless stmtsTargetWritesOnlyBeforeExitGo 64 envPrefix\n'
        '          (fun x => (bodyAssignedIds x).contains varId)\n'
        '          (fun x => (bodyAssignedIds x).contains varId) (preStmt :: restPrefix) do\n'
        '        failAt preStmt "a while loop variable may only be updated in the final loop statement"',
        '      unless true do\n'
        '        failAt preStmt "a while loop variable may only be updated in the final loop statement"'),
})
MUTANTS.update({
    'import-calldata-slice-selector-arg-end-bound': (
        '    AbiLowering.guard (.le (.localVar endVar) baseLen),\n'
        '    .letVar offVar offExpr,\n',
        '    .letVar offVar offExpr,\n'),
    'import-calldata-slice-selector-arg-short-mask': (
        '    let stmts : Array Stmt := slicePre ++ loadRaw ++ #[\n'
        '      .letVar word (.bitAnd (.localVar rawWord) (.literal fullMask)),\n'
        '      .ite (.lt lenExpr (.literal byteWidth))\n',
        '    let stmts : Array Stmt := slicePre ++ loadRaw ++ #[\n'
        '      .letVar word (.bitAnd (.localVar rawWord) (.literal fullMask)),\n'
        '      .ite (.lt lenExpr (.literal 0))\n'),
    'import-calldata-slice-selector-arg-unordered-guard': (
        '  unless ordered do\n'
        '    failAt j "effectful ABI encoding argument is unsupported"\n'
        '  let base ← unwrapBytesConversion (← mField j "baseExpression")\n',
        '  let base ← unwrapBytesConversion (← mField j "baseExpression")\n'),
})
MUTANTS.update({
    'import-root-loop-jump-flag-reset': (
        '            let loopStmts ← lowerFor s (earlyExitGuard := guard) fun body => do\n'
        '              modify fun e => { e with loopExit := some flag }\n'
        '              let statements ← if (← mKind body) == "Block" then mArr (← mField body "statements") else pure #[body]\n'
        '              let (lowered, _) ← lowerRootStatements statements false\n'
        '              modify fun e => { e with loopExit := outer }\n'
        '              pure #[.ite (.lt (.localVar flag) (.literal 2))\n'
        '                (.assignVar flag (.literal 0) :: lowered.toList) []]\n',
        '            let loopStmts ← lowerFor s (earlyExitGuard := guard) fun body => do\n'
        '              modify fun e => { e with loopExit := some flag }\n'
        '              let statements ← if (← mKind body) == "Block" then mArr (← mField body "statements") else pure #[body]\n'
        '              let (lowered, _) ← lowerRootStatements statements false\n'
        '              modify fun e => { e with loopExit := outer }\n'
        '              pure #[.ite (.lt (.localVar flag) (.literal 2))\n'
        '                lowered.toList []]\n'),
    'import-root-loop-jump-nested-flag': (
        '            let loopStmts ← lowerFor s (earlyExitGuard := guard) fun body => do\n'
        '              modify fun e => { e with loopExit := some flag }\n'
        '              let statements ← if (← mKind body) == "Block" then mArr (← mField body "statements") else pure #[body]\n'
        '              let (lowered, _) ← lowerRootStatements statements false\n'
        '              modify fun e => { e with loopExit := outer }\n',
        '            let loopStmts ← lowerFor s (earlyExitGuard := guard) fun body => do\n'
        '              modify fun e => { e with loopExit := some flag }\n'
        '              let statements ← if (← mKind body) == "Block" then mArr (← mField body "statements") else pure #[body]\n'
        '              let (lowered, _) ← lowerRootStatements statements false\n'
        '              modify fun e => { e with loopExit := some flag }\n'),
    'import-root-loop-jump-break-code': (
        '          out := out.push (.assignVar flag (.literal (if kind == "Continue" then 1 else 2)))\n',
        '          out := out.push (.assignVar flag (.literal (if kind == "Continue" then 1 else 1)))\n'),
    'import-root-loop-jump-rest-guard': (
        '            out := out.push (.ite (.eq (.localVar flag) (.literal 0)) restOut.toList [])\n'
        '            return (out, false)\n',
        '            out := out ++ restOut\n'
        '            return (out, false)\n'),
    'import-root-loop-jump-predeclared-break-guard': (
        '  if ← stmtContainsLoopJump "Break" (← mField s "body") then\n'
        '    failAt s "a for loop over a pre-declared counter must not break"\n',
        ''),
    'import-interval-search-iter-bound-le': (
        '      let bNonExit := bits + (if finalS.sawLowMid && finalS.sawNonStrictGap then 1 else 0) +\n'
        '        (if finalS.sawNonEmptyOnly then 1 else 0)',
        '      let bNonExit := bits + (if finalS.sawLowMid && finalS.sawNonStrictGap then 1 else 0)'),
    'import-interval-search-iter-bound-mixed': (
        '      let bNonExit := bits + (if finalS.sawLowMid && finalS.sawNonStrictGap then 1 else 0) +\n'
        '        (if finalS.sawNonEmptyOnly then 1 else 0)',
        '      let bNonExit := bits + (if finalS.sawNonEmptyOnly then 1 else 0)'),
    'import-interval-search-iter-bound-exit': (
        '      let maxIters := bNonExit + (if isWhileTrue || needsInnerExit then 1 else 0)',
        '      let maxIters := bNonExit'),
    'import-interval-search-iter-bound-inner-exit': (
        '      let maxIters := bNonExit + (if isWhileTrue || needsInnerExit then 1 else 0)',
        '      let maxIters := bNonExit + (if isWhileTrue then 1 else 0)'),
    'import-interval-search-unguarded-guard': (
        'private def checkIntervalUpdateGuardOut (g : Nat) (upd : IntervalUpdate) (stepUnchk : Bool) : Option (Bool × Bool × Bool) :=\n  if g == 0 then none',
        'private def checkIntervalUpdateGuardOut (g : Nat) (upd : IntervalUpdate) (stepUnchk : Bool) : Option (Bool × Bool × Bool) :=\n  if false then none'),
    'import-interval-search-unchecked-mid-guard': (
        '  let directSumHalf := !inUnchk && (unwrapHalfOut? env boundTy rhs).any (symBin "+")',
        '  let directSumHalf := (unwrapHalfOut? env boundTy rhs).any (symBin "+")'),
    'import-interval-search-low-mid-guard': (
        '  | .lowMid => if g ≥ 3 then some (true, false, false) else none',
        '  | .lowMid => if g ≥ 2 then some (true, false, false) else none'),
})
MUTANTS.update({
    'import-interface-string-return-end-bound': (
        '      .ite (.gt (.add (.add (.localVar offset) (.literal 32)) (.localVar length)) (.localVar size))\n'
        '        [.revertEmpty] [],\n',
        '      .ite (.ge (.add (.add (.localVar offset) (.literal 32)) (.localVar length)) (.localVar size))\n'
        '        [.revertEmpty] [],\n'),
    'import-interface-string-return-forward-revert': (
        '      .ite (.eq (.localVar success) (.literal 0)) [.revertReturndata] [],\n'
        '      .letVar size .returndataSize] ++\n',
        '      .letVar size .returndataSize] ++\n'),
    'import-interface-string-return-panic-code': (
        '      .ite (.gt (.localVar length) (.literal (2 ^ 64 - 1))) [.panicCode (.literal 0x41)] []] ++\n',
        '      .ite (.gt (.localVar length) (.literal (2 ^ 64 - 1))) [.panicCode (.literal 0x42)] []] ++\n'),
    'import-interface-string-return-argument-order': (
        '  for idx in List.range args.size do\n'
        '    let arg := args[idx]!\n'
        '    if args.size > 1 then\n'
        '      if let some (refPre, name, slot) ← deferredStorageBytesArgument? args idx then\n',
        '  for idx in (List.range args.size).reverse do\n'
        '    let arg := args[idx]!\n'
        '    if args.size > 1 then\n'
        '      if let some (refPre, name, slot) ← deferredStorageBytesArgument? args idx then\n'),
    'import-interface-string-return-view-guard': (
        '  unless optStr decl "stateMutability" == some "view" || optStr decl "stateMutability" == some "pure" do\n'
        '    return none\n'
        '  let rs ← mArr (← mField (← mField decl "returnParameters") "parameters")\n'
        '  let #[r] := rs | return none\n',
        '  let rs ← mArr (← mField (← mField decl "returnParameters") "parameters")\n'
        '  let #[r] := rs | return none\n'),
})
MUTANTS.update({
    'import-value-call-options-named-source-order': (
        '            else if namedArgumentsInDeclaredOrder params written then j.setObjVal! "names" (.arr #[])\n',
        '            else if true then j.setObjVal! "names" (.arr #[])\n'),
    'import-value-call-options-value-dropped': (
        '  return some (← lowerInterfaceVoidCall stripped decl (some valueNode))\n',
        '  return some (← lowerInterfaceVoidCall stripped decl none)\n'),
    'import-value-call-options-assignment-value-dropped': (
        '      [target.expr, value.expr, payloadPtr.expr, payloadSize.expr, .literal 0, .literal 0])\n'
        '  if let some (ptrBinding, sizeBinding) := dataBindings then\n',
        '      [target.expr, .literal 0, payloadPtr.expr, payloadSize.expr, .literal 0, .literal 0])\n'
        '  if let some (ptrBinding, sizeBinding) := dataBindings then\n'),
    'import-bool-bytes-call-value-dropped': (
        '    (value?.map (·.expr))\n',
        '    none\n'),
    'import-bool-bytes-call-flag-binding': (
        '    out := out ++ (← bindScalarLocal flagDecl (retExprs.getD 0 (.literal 0, "")).1)\n',
        '    out := out ++ (← bindScalarLocal flagDecl (.literal 1))\n'),
    'import-value-call-options-named-guard': (
        '  rejectNamedCallArguments j\n'
        '  let valueNode ← singleValueOption options\n',
        '  let valueNode ← singleValueOption options\n'),
    'import-value-call-options-option-guard': (
        '  let names ← mArr (← mField options "names")\n'
        '  let values ← mArr (← mField options "options")\n'
        '  unless names == #[Json.str "value"] && values.size == 1 do\n'
        '    failAt options "external call options other than a single `value` are outside this slice"\n'
        '  let valueNode := values[0]!\n',
        '  let values ← mArr (← mField options "options")\n'
        '  let valueNode := values[0]!\n'),
    'import-value-call-options-event-builtin-guard': (
        '    let callee ← mField node "expression"\n'
        '    unless (← mKind callee) == "Identifier" && (← refInt callee) == -8 do return false\n'
        '    return ← isRemoteCalldataBytes (← stripParens args[0]!)\n',
        '    return ← isRemoteCalldataBytes (← stripParens args[0]!)\n'),
    'import-bool-bytes-call-named-guard': (
        '  let names ← mArr (← mField j "names")\n'
        '  unless names.isEmpty do\n'
        '    failAt j "named arguments in typed external (scalar, bytes memory) call are outside this slice"\n',
        ''),
    'import-bool-bytes-call-operand-guard': (
        '  for operand in #[receiver] ++ valueNode?.toArray ++ args do\n'
        '    if statefulCallIn operand (← get) || assignmentIn operand || memoryWriteIn operand (← get) then\n'
        '      failAt operand "effectful operands in a typed external (bool, bytes memory) call are outside this slice"\n',
        ''),
})
MUTANTS.update({
    'import-batch-calldata-array-tail-offset': (
        '(.sub (.localVar elemTail) offsets),\n',
        '(.sub (.localVar elemTail) (.localVar arrTail)),\n'),
    'import-batch-calldata-array-padding-clear': (
        '    clear.toList\n  return checks.toArray ++',
        '    []\n  return checks.toArray ++'),
    'import-batch-calldata-array-length-bound': (
        '    .ite (.lt second (.localVar bound)) [.assignVar bound second] []]',
        '    .ite (.gt second (.localVar bound)) [.assignVar bound second] []]'),
    'import-batch-calldata-array-storage-sibling-guard': (
        '        for otherIdx in [:args.size] do\n'
        '          let otherTy ← mType args[otherIdx]!\n'
        '          if otherIdx != argIdx && otherTy.contains " storage" then\n'
        '            failAt args[otherIdx]! "storage ABI encoding argument beside a calldata bytes[] argument is unsupported"\n',
        ''),
    'import-batch-calldata-array-calldata-bound-guard': (
        '    unless baseTy.endsWith "[] calldata" do return none\n',
        ''),
    'import-batch-calldata-array-event-effect-guard': (
        '    data.all (fun a => !statefulCallIn a env && !assignmentIn a)\n',
        '    data.all (fun _ => true)\n'),
})
MUTANTS.update({
    'import-struct-array-bytes-arg-memory-offset-bound': (
        '    , guard (.le inner (.literal (2^64-1)))\n',
        ''),
    'import-struct-array-bytes-arg-memory-head-fit': (
        '.slt (.sub dataEnd source) (.literal (32*fields.length))',
        '.slt (.sub dataEnd source) (.literal 0)'),
    'import-struct-array-bytes-arg-element-offsets': (
        '      (.sub (.localVar elemTuple) offsets)]\n',
        '      (.sub (.localVar elemTuple) (.localVar arrTail))]\n'),
    'import-struct-array-bytes-arg-calldata-element-signed': (
        '      AbiLowering.guard (.slt (.localVar relative)\n'
        '        (.sub (.sub .calldatasize (.localVar data)) (.literal (elementHeadBytes - 1)))),\n',
        '      AbiLowering.guard (.lt (.localVar relative)\n'
        '        (.sub (.sub .calldatasize (.localVar data)) (.literal (elementHeadBytes - 1)))),\n'),
    'import-struct-array-bytes-arg-index-guard': (
        '            unless mem.rootArrayWord == some memberIndex do\n'
        '              failAt j "indexing an array of structs with bytes members inside a struct is outside this slice"\n',
        ''),
    'import-struct-array-bytes-arg-memory-param-guard': (
        '      if loc == "memory" && (schema.map AbiSchema.hasDynamicStructArrayMember).getD false then\n'
        '        failAt p ("memory struct parameters with arrays of structs with bytes members are " ++\n'
        '          "outside this slice")\n',
        ''),
    'import-struct-array-bytes-arg-sibling-guard': (
        '        if let some other := args.find? fun a => assignmentIn a || statefulCallIn a env then\n'
        '          failAt other ("state-changing ABI encoding argument beside an array of structs " ++\n'
        '            "with bytes members is unsupported")\n',
        ''),
    'import-struct-array-bytes-arg-storage-sibling-guard': (
        '        for otherIdx in [:args.size] do\n'
        '          let otherTy ← mType args[otherIdx]!\n'
        '          if otherIdx != argIdx && otherTy.contains " storage" then\n'
        '            failAt args[otherIdx]! ("storage ABI encoding argument beside an array of structs " ++\n'
        '              "with bytes members is unsupported")\n',
        ''),
    'import-struct-array-bytes-arg-copy-guard': (
        '    if descriptor.rootArrayWord.isNone && AbiSchema.hasDynamicStructArrayMember schema then\n'
        '      failAt at_ "memory copies of structs with arrays of structs with bytes members are outside this slice"\n',
        ''),
    'import-struct-array-bytes-arg-memory-write-guard': (
        '        if !mem.calldataLocation &&\n'
        '            (args.extract (argIdx + 1) args.size).any (memoryWriteIn · (← get)) then\n'
        '          failAt arg ("memory array of structs with bytes members ABI encoding argument before " ++\n'
        '            "a memory-writing sibling is unsupported")\n',
        ''),
    'import-struct-array-bytes-arg-string-guard': (
        '      if let .dynamicStructArray _ fields := element then\n'
        '        if fields.any (fun f => match f with | .bytesField _ true => true | _ => false) then\n'
        '          fail ty "ABI schema: string fields in arrays of structs inside a struct are unsupported"\n',
        ''),
})
MUTANTS.update({
    # S-1: the call's value is credited at frame entry, and a revert gives it back.
    'payable-dispatch-credit-dropped': (
        '  { world with\n'
        '    selfBalance := world.selfBalance + world.msgValue\n'
        '    accountWorld := Verity.Core.AccountWorld.write world.accountWorld world.thisAddress\n'
        '      { account with balance := account.balance + world.msgValue } }\n',
        '  world\n'),
    'payable-dispatch-rollback-keeps-credit': (
        '  let initial := beginTransaction world\n'
        '  let traced ← traceStraightLine oracle fields\n',
        '  let initial := enterFrame world\n'
        '  let traced ← traceStraightLine oracle fields\n'),
    # S-2: a value sent to a function that is not payable reverts; `receive` runs on empty
    # calldata only, and `fallback` also on empty calldata when there is no `receive`.
    'payable-dispatch-callvalue-check-dropped': (
        '      | some fn => value != 0 && !fn.isPayable\n',
        '      | some _ => false\n'),
    'payable-dispatch-receive-any-calldata': (
        '    else fallbacks.head?\n',
        '    else receives.head?.orElse fun _ => fallbacks.head?\n'),
    'payable-dispatch-empty-fallback': (
        'if emptyCalldata then receives.head?.orElse fun _ => fallbacks.head?\n',
        'if emptyCalldata then receives.head?\n'),
})
MUTANTS.update({
    # I-2: an imported root's `isPayable` is solc's `stateMutability == "payable"`. The mutant is main's
    # silent bug: every payable root but `receive` compiles nonpayable. (`receive` stays payable: the
    # Verity compiler refuses a nonpayable `receive`, which would be a tool failure and no detection.)
    'import-payable-root-flag-dropped': (
        '          returns := returns.toList, isView, isPayable, body := body.toList,\n',
        '          returns := returns.toList, isView, isPayable := functionName == "receive",\n'
        '          body := body.toList,\n'),
    'import-payable-root-flag-widened': (
        '      let isPayable := optStr fn "stateMutability" == some "payable"\n',
        '      let isPayable := optStr fn "stateMutability" != some "view" &&\n'
        '        optStr fn "stateMutability" != some "pure"\n'),
    # `receive()` is the model function named `receive`; one named `fallback` answers every call
    # that selects no function.
    'import-payable-root-receive-as-fallback': (
        '        { name := functionName, params := modelParams.toList, returnType := none,\n'
        '          returns := returns.toList, isView, isPayable, body := body.toList,\n',
        '        { name := (if functionName == "receive" then "fallback" else functionName),\n'
        '          params := modelParams.toList, returnType := none,\n'
        '          returns := returns.toList, isView, isPayable, body := body.toList,\n'),
    # A payable self-delegatecall caller stays rejected.
    'import-payable-root-self-delegatecall-guard': (
        '      if optStr fn "stateMutability" == some "payable" &&\n'
        '          body.toList.any stmtContainsClosedSelfDelegateCall then\n'
        '        (failAt fn "payable self-delegatecall is outside this slice").run\' env\n',
        ''),
    'import-yul-scratch-calldatacopy-drop': ('out := out.push (.calldatacopy addrExpr (.localVar cb.dataBinding) (.localVar cb.lengthBinding))',
                                             'out := out.push (.calldatacopy addrExpr (.localVar cb.dataBinding) (.literal 0))'),
    'import-yul-scratch-calldatacopy-offset': ('                let addrExpr :=\n                  if off == 0 then Expr.localVar sb.binding\n                  else .add (.localVar sb.binding) (.literal off)',
                                               '                let addrExpr := Expr.localVar sb.binding'),
    'import-yul-scratch-calldatacopy-param-guard': ('unless yulScratchCalldataLengthBinding? envNow args[2]! == some cb.lengthBinding do',
                                                    'unless (yulScratchCalldataLengthBinding? envNow args[2]!).isSome do'),
    'import-yul-scratch-calldatacopy-slice-guard': ('unless sb.copiedSlices.contains (off, lenB) do',
                                                    'unless off ≤ yulScratchBaseMaxBytes do'),
    'import-yul-scratch-calldatacopy-bound-guard': ('                unless off ≤ yulScratchBaseMaxBytes do\n                  failAt expr s!"Yul scratch calldatacopy offset {off} exceeds static bound {yulScratchBaseMaxBytes}"',
                                                    '                unless true do\n                  failAt expr s!"Yul scratch calldatacopy offset {off} exceeds static bound {yulScratchBaseMaxBytes}"'),
})
MUTANTS.update({
    # A non-payable fallback reached by a raw payload keeps solc's value guard: the mutant hands
    # raw mode a fallback marked payable, so a value-carrying call would run the body.
    'raw-fallback-value-guard-dropped': (
        '  return { entries := entries, fallback := modelFallback }\n',
        '  return { entries := entries,'
        ' fallback := modelFallback.map (fun fn => { fn with isPayable := true }) }\n'),
})
MUTANTS.update({
    # Static struct parameters beside dynamic ones (`check_mixed_struct_params`).
    # A static struct counted as one head word: the parameters behind it are read too early.
    'import-mixed-struct-params-one-head-word': (
        '            let headWord := (modelParams.toList.take i).foldl (fun n p => n + paramHeadSize p.ty) 0 / 32\n',
        '            let headWord := mem.rootArrayWord.getD i\n'),
    # The static struct's checks run after every dynamic parameter's: the wrong parameter
    # rejects first (an empty revert against `Panic(0x41)`).
    'import-mixed-struct-params-static-checks-last': (
        '      for p in srcParams do\n'
        '        if let some mem := env.mems.find? p.id then\n'
        '          if let some schema := mem.schema then\n'
        '            let some i :=',
        '      let isStatic := fun (p : SrcParam) => (env.mems.find? p.id).any (·.staticTypes.isSome)\n'
        '      for p in srcParams.filter (fun p => !isStatic p) ++ srcParams.filter isStatic do\n'
        '        if let some mem := env.mems.find? p.id then\n'
        '          if let some schema := mem.schema then\n'
        '            let some i :='),
    # The static `memory` struct is not allocated: a later length at the allocation bound passes.
    'import-mixed-struct-params-free-pointer': (
        '            if env.explicitAbi && !mem.calldataLocation then\n',
        '            if false && !mem.calldataLocation then\n'),
    # `calldata` members validated at entry instead of at their reads.
    'import-mixed-struct-params-calldata-eager': (
        '            unless mem.calldataLocation do\n'
        '              for (ty, j) in types.zipIdx do\n',
        '            unless false do\n'
        '              for (ty, j) in types.zipIdx do\n'),
})
MUTANTS.update({
    # Several results with static structs (`check_static_struct_tuple_return`).
    # The results of an explicit `return` are encoded last to first: two structs swap.
    'import-static-struct-tuple-return-return-order': (
        'out := (out ++ assigned).push (.returnValues env.rootReturns.toList)',
        'out := (out ++ assigned).push (.returnValues env.rootReturns.toList.reverse)'),
    # `return (b, a)` assigns `a` before it reads it for `b`: one result takes the other's words.
    'import-static-struct-tuple-return-return-snapshot': (
        '                          if isMutableLocalBinding (← get) name then\n'
        '                            let snap ← fresh\n'
        '                            pre := pre.push (.letVar snap (.localVar name))\n'
        '                            pure (.localVar snap)\n'
        '                          else\n'
        '                            pure mExpr\n'
        '                      | _ => pure mExpr\n'
        '                    vals := vals.push finalExpr\n',
        '                          pure (.localVar name)\n'
        '                      | _ => pure mExpr\n'
        '                    vals := vals.push finalExpr\n'),
    # A helper that fills a struct result through its parameter writes to a copy.
    'import-static-struct-tuple-return-helper-alias': (
        'if let some refMembers := byRefBindings then\n',
        'if let some shared := byRefBindings then\n'
        '          let refMembers ← shared.mapM fun (name, ty, binding) => do\n'
        '            return (name, ty, ← freshFor binding)\n'
        '          pre := pre ++ (refMembers.zip shared).map fun (copy, original) =>\n'
        '            .letVar copy.2.2 (.localVar original.2.2)\n'),
    # `(s, s.m) = f()` rebinds `s` first, so the member write reaches the new struct.
    'import-static-struct-tuple-return-rebind-first': (
        'return callPre ++ lvalPre ++ assigns ++ deferredTargetWrites.reverse ++ structRebinds',
        'return callPre ++ lvalPre ++ assigns ++ structRebinds ++ deferredTargetWrites.reverse'),
    # The code after `_;` does not run on an explicit `return`.
    'import-static-struct-tuple-return-modifier-post': (
        'multiHelperResults := some results, helperPost := env.rootPost }',
        'multiHelperResults := some results, helperPost := #[] }'),
    # The struct results are not allocated: a later length at the allocation bound passes.
    'import-static-struct-tuple-return-free-pointer': (
        '    if words > 0 && ((← get).explicitAbi',
        '    if words > 1000000 && ((← get).explicitAbi'),
    # The pointer word of a nested struct is not allocated.
    'import-static-struct-tuple-return-nested-pointer-word': (
        'return leaves.size + nested.size',
        'return leaves.size'),
    # `S[] calldata` bound to an `S[] memory` parameter (`check_struct_array_memory_copy`).
    # The end of the payload is not compared with `calldatasize`: an array member whose tail starts
    # past the end is copied as empty where via-IR's conversion reverts.
    'import-struct-array-memory-copy-payload-bound': (
        '       guard (.le (.add data (.mul (.literal (32*elementWords)) length)) .calldatasize)]\n',
        '       guard (.literal 1)]\n'),
    # Static elements never advance the free pointer: all of them share the first allocation.
    'import-struct-array-memory-copy-shared-element': (
        '      , .mstore (.literal 64) (.localVar next)\n'
        '      , .mstore (.add (.add arrayPointer (.literal 32))\n',
        '      , .mstore (.add (.add arrayPointer (.literal 32))\n'),
    # Under via-IR the copy runs at the argument's position instead of after every argument.
    'import-struct-array-memory-copy-position': (
        '        desc.calldataLocation && desc.rootArrayStructId.isSome &&\n'
        '        (params[i]?.bind',
        '        false && desc.rootArrayStructId.isSome &&\n'
        '        (params[i]?.bind'),
})
SYNTHETIC_MUTANT_FIXTURES = {
    'import-synthetic-gap-footprint': 'SyntheticGapStorageSequence',
    'import-synthetic-nested-mapping-member-slot': 'SyntheticNestedMappingSequence',
}
ROOT_PARAM_MUTANT_FIXTURES = {
    'import-root-param-string-member-pointer': 'StructStringMemberParamSequence',
    'import-root-param-string-calldata-member': 'StructStringMemberParamSequence',
    'import-root-param-lowering-tuple': 'StructArrayParamSequence',
    'import-root-param-lowering-bytes-copy': 'BytesArrayParamSequence',
    'import-root-param-bytes-element-bound': 'BytesArrayParamSequence',
    'import-root-param-bytes-element-base': 'BytesArrayParamSequence',
    'import-root-param-lowering-memory-wrapper': 'StructArrayParamSequence',
    'import-calldata-bytes-conversion-pipeline': 'CalldataBytesWrappedOffsetSequence',
    'import-calldata-bytes-element-signed-tail': 'CalldataBytesWrappedOffsetSequence',
    'import-root-param-dynamic-struct-element-base': 'StructBytesArrayParamSequence',
    'import-root-param-dynamic-struct-tail-bound': 'StructBytesArrayParamSequence',
    'import-root-param-lowering-dynamic-struct-offset-bound': 'StructBytesArrayParamSequence',
    'import-root-param-dynamic-struct-field-signed-tail': 'StructBytesArrayParamSequence',
    'import-abi-scalar-validation-signed': 'StructParamFieldsSequence',
    'import-abi-scalar-validation-fixed-bytes': 'StructParamFieldsSequence',
    'import-root-param-lowering-static-struct-inline': 'StructParamFieldsSequence',
}


# Feature campaigns on the shared A/B/C skeleton (`two_route_campaign.py`): mutant name prefix ->
# (campaign module, transactions, seed). A mutant runs the campaign's default pipeline.
TWO_ROUTE_MUTANT_CAMPAIGNS = {
    'import-calldata-slice-selector-arg-': ('check_calldata_slice_selector_arg', 130, 2449),
    'import-root-loop-jump-': ('check_root_loop_jump', 190, 2449),
    'import-interval-search-': ('check_interval_search', 56, 2449),
    'import-interface-string-return-': ('check_interface_string_return', 316, 2449),
    'import-value-call-options-': ('check_value_call_options', 192, 2449),
    'import-bool-bytes-call-': ('check_bool_bytes_call', 271, 2449),
    'import-batch-calldata-array-': ('check_batch_calldata_array', 395, 2449),
    'import-struct-array-bytes-arg-': ('check_struct_array_bytes_arg', 480, 2449),
    'import-mixed-struct-params-': ('check_mixed_struct_params', 1397, 2449),
    'import-static-struct-tuple-return-': (
        'check_static_struct_tuple_return', 595, 2449),
    'import-struct-array-memory-copy-': ('check_struct_array_memory_copy', 426, 2449),
    'payable-dispatch-': ('check_payable_dispatch', 200, 2449),
    'import-payable-root-': ('check_payable_root', 260, 2449),
    'import-yul-scratch-calldatacopy-': ('check_yul_scratch_calldatacopy', 80, 3401),
    'import-storage-text-struct-return-': ('check_storage_text_struct_return', 350, 3265),
    'import-storage-text-struct-': ('check_storage_text_struct_local', 388, 3265),
}


def run_two_route_campaign(directory, output, name, module, transactions, seed):
    argv = [sys.executable, '-m', f'solidity_differential.{module}',
            '--transactions', str(transactions), '--seed', str(seed), '--shrink-attempts', '60',
            '--output', str(output)]
    environment = dict(os.environ)
    environment['PYTHONPATH'] = str(directory / 'scripts') + os.pathsep + environment.get('PYTHONPATH', '')
    result = subprocess.run(argv, cwd=directory, env=environment,
                            text=True, capture_output=True, timeout=MUTANT_BUILD_TIMEOUT)
    output.with_suffix('.log').write_text(result.stdout + result.stderr)
    report_path = output / 'campaign.json'
    if not report_path.exists():
        raise HarnessError(f'{name}: no differential report; tool failure is not mutation detection; see {output.with_suffix(".log")}')
    return result.returncode, json.loads(report_path.read_text())


def run(directory, output, name):
    for prefix, (module, transactions, seed) in TWO_ROUTE_MUTANT_CAMPAIGNS.items():
        if name.startswith(prefix):
            return run_two_route_campaign(directory, output, name, module, transactions, seed)
    if name.startswith('raw-fallback-'):
        argv = [sys.executable, '-m', 'solidity_differential.check_nonpayable_fallback',
                '--fixture', 'NonpayableFallback', '--pipeline', 'via-ir',
                '--output', str(output)]
        environment = dict(os.environ)
        environment['PYTHONPATH'] = str(directory / 'scripts') + os.pathsep + environment.get('PYTHONPATH', '')
        result = subprocess.run(argv, cwd=directory, env=environment,
                                text=True, capture_output=True, timeout=MUTANT_BUILD_TIMEOUT)
        output.with_suffix('.log').write_text(result.stdout + result.stderr)
        report_path = output / 'campaign.json'
        if not report_path.exists():
            raise HarnessError(f'{name}: no differential report; tool failure is not mutation detection; see {output.with_suffix(".log")}')
        return result.returncode, json.loads(report_path.read_text())
    if name == 'import-immutable-self-address-shortcut':
        argv = [sys.executable, '-m', 'solidity_differential.check_immutable_self_address_proxy',
                '--output', str(output)]
        environment = dict(os.environ)
        environment['PYTHONPATH'] = str(directory / 'scripts') + os.pathsep + environment.get('PYTHONPATH', '')
        result = subprocess.run(argv, cwd=directory, env=environment,
                                text=True, capture_output=True, timeout=MUTANT_BUILD_TIMEOUT)
        output.with_suffix('.log').write_text(result.stdout + result.stderr)
        report_path = output / 'campaign.json'
        if not report_path.exists():
            raise HarnessError(f'{name}: no differential report; tool failure is not mutation detection; see {output.with_suffix(".log")}')
        return result.returncode, json.loads(report_path.read_text())
    if name.startswith('import-struct-string-'):
        argv = [sys.executable, '-m', 'solidity_differential.check_struct_string_copy_delete',
                '--transactions', '74', '--seed', '3028', '--shrink-attempts', '60',
                '--output', str(output)]
        environment = dict(os.environ)
        environment['PYTHONPATH'] = str(directory / 'scripts') + os.pathsep + environment.get('PYTHONPATH', '')
        result = subprocess.run(argv, cwd=directory, env=environment,
                                text=True, capture_output=True, timeout=MUTANT_BUILD_TIMEOUT)
        output.with_suffix('.log').write_text(result.stdout + result.stderr)
        report_path = output / 'campaign.json'
        if not report_path.exists():
            raise HarnessError(f'{name}: no differential report; tool failure is not mutation detection; see {output.with_suffix(".log")}')
        return result.returncode, json.loads(report_path.read_text())
    if name.startswith('import-struct-bytesn-') or name == 'import-struct-viair-delete-whole-words':
        argv = [sys.executable, '-m', 'solidity_differential.check_struct_bytesn_member',
                '--transactions', '160', '--seed', '3105', '--shrink-attempts', '60',
                '--output', str(output)]
        environment = dict(os.environ)
        environment['PYTHONPATH'] = str(directory / 'scripts') + os.pathsep + environment.get('PYTHONPATH', '')
        result = subprocess.run(argv, cwd=directory, env=environment,
                                text=True, capture_output=True, timeout=MUTANT_BUILD_TIMEOUT)
        output.with_suffix('.log').write_text(result.stdout + result.stderr)
        report_path = output / 'campaign.json'
        if not report_path.exists():
            raise HarnessError(f'{name}: no differential report; tool failure is not mutation detection; see {output.with_suffix(".log")}')
        return result.returncode, json.loads(report_path.read_text())
    if name.startswith('import-computed-key-member-write-'):
        argv = [sys.executable, '-m', 'solidity_differential.check_computed_key_member_write',
                '--transactions', '120', '--seed', '2839', '--shrink-attempts', '60',
                '--output', str(output)]
        environment = dict(os.environ)
        environment['PYTHONPATH'] = str(directory / 'scripts') + os.pathsep + environment.get('PYTHONPATH', '')
        result = subprocess.run(argv, cwd=directory, env=environment,
                                text=True, capture_output=True, timeout=MUTANT_BUILD_TIMEOUT)
        output.with_suffix('.log').write_text(result.stdout + result.stderr)
        report_path = output / 'campaign.json'
        if not report_path.exists():
            raise HarnessError(f'{name}: no differential report; tool failure is not mutation detection; see {output.with_suffix(".log")}')
        return result.returncode, json.loads(report_path.read_text())
    if name.startswith('import-general-while-'):
        argv = [sys.executable, '-m', 'solidity_differential.check_general_while_and_helper_continue',
                '--transactions', '45', '--seed', '2449', '--shrink-attempts', '60',
                '--output', str(output)]
        environment = dict(os.environ)
        environment['PYTHONPATH'] = str(directory / 'scripts') + os.pathsep + environment.get('PYTHONPATH', '')
        result = subprocess.run(argv, cwd=directory, env=environment,
                                text=True, capture_output=True, timeout=MUTANT_BUILD_TIMEOUT)
        output.with_suffix('.log').write_text(result.stdout + result.stderr)
        report_path = output / 'campaign.json'
        if not report_path.exists():
            raise HarnessError(f'{name}: no differential report; tool failure is not mutation detection; see {output.with_suffix(".log")}')
        return result.returncode, json.loads(report_path.read_text())
    if name.startswith('import-struct-array-return-'):
        argv = [sys.executable, '-m', 'solidity_differential.check_struct_array_return',
                '--transactions', '96', '--seed', '3030', '--shrink-attempts', '60',
                '--output', str(output)]
        environment = dict(os.environ)
        environment['PYTHONPATH'] = str(directory / 'scripts') + os.pathsep + environment.get('PYTHONPATH', '')
        result = subprocess.run(argv, cwd=directory, env=environment,
                                text=True, capture_output=True, timeout=MUTANT_BUILD_TIMEOUT)
        output.with_suffix('.log').write_text(result.stdout + result.stderr)
        report_path = output / 'campaign.json'
        if not report_path.exists():
            raise HarnessError(f'{name}: no differential report; tool failure is not mutation detection; see {output.with_suffix(".log")}')
        return result.returncode, json.loads(report_path.read_text())
    if name.startswith('import-nested-memory-array-'):
        argv = [sys.executable, '-m', 'solidity_differential.check_nested_memory_arrays',
                '--transactions', '64', '--seed', '2622', '--shrink-attempts', '60',
                '--output', str(output)]
        environment = dict(os.environ)
        environment['PYTHONPATH'] = str(directory / 'scripts') + os.pathsep + environment.get('PYTHONPATH', '')
        result = subprocess.run(argv, cwd=directory, env=environment,
                                text=True, capture_output=True, timeout=MUTANT_BUILD_TIMEOUT)
        output.with_suffix('.log').write_text(result.stdout + result.stderr)
        report_path = output / 'campaign.json'
        if not report_path.exists():
            raise HarnessError(f'{name}: no differential report; tool failure is not mutation detection; see {output.with_suffix(".log")}')
        return result.returncode, json.loads(report_path.read_text())
    if name.startswith('import-yul-array-length-shrink-'):
        argv = [sys.executable, '-m', 'solidity_differential.check_yul_array_length_shrink',
                '--profile', '0834-osaka-viair', '--transactions', '36', '--seed', '2620',
                '--shrink-attempts', '60', '--output', str(output)]
        environment = dict(os.environ)
        environment['PYTHONPATH'] = str(directory / 'scripts') + os.pathsep + environment.get('PYTHONPATH', '')
        result = subprocess.run(argv, cwd=directory, env=environment,
                                text=True, capture_output=True, timeout=MUTANT_BUILD_TIMEOUT)
        output.with_suffix('.log').write_text(result.stdout + result.stderr)
        report_path = output / 'campaign.json'
        if not report_path.exists():
            raise HarnessError(f'{name}: no differential report; tool failure is not mutation detection; see {output.with_suffix(".log")}')
        return result.returncode, json.loads(report_path.read_text())
    if name.startswith('import-mutable-nested-memory-structs-'):
        from solidity_differential.check_mutable_nested_memory_structs import MINIMUM_TRANSACTIONS
        argv = [sys.executable, '-m', 'solidity_differential.check_mutable_nested_memory_structs',
                '--transactions', str(max(48, MINIMUM_TRANSACTIONS)), '--seed', '2449',
                '--shrink-attempts', '60', '--output', str(output)]
        environment = dict(os.environ)
        environment['PYTHONPATH'] = str(directory / 'scripts') + os.pathsep + environment.get('PYTHONPATH', '')
        result = subprocess.run(argv, cwd=directory, env=environment,
                                text=True, capture_output=True, timeout=MUTANT_BUILD_TIMEOUT)
        output.with_suffix('.log').write_text(result.stdout + result.stderr)
        report_path = output / 'campaign.json'
        if not report_path.exists():
            raise HarnessError(f'{name}: no differential report; tool failure is not mutation detection; see {output.with_suffix(".log")}')
        return result.returncode, json.loads(report_path.read_text())
    fixture = "StorageVoidSequence" if name == "import-void-fallthrough" else "StorageSequence"
    if name.startswith("import-access-manager-target-role-"):
        fixture = "AccessManagerTargetRoleSequence"
    if name == 'import-bare-empty-revert':
        fixture = 'EmptyRevertSequence'
    if name == 'import-event-scratch-competing-guard':
        fixture = 'EventNestedMappingReadSequence'
    if name.startswith('import-dynamic-revert-string-'):
        fixture = 'DynamicRevertStringSequence'
    if name.startswith('denote-custom-error-fixed-bytes-'):
        fixture = 'CustomErrorFixedBytesSequence'
    if name.startswith('denote-custom-error-signed-'):
        fixture = 'SignedCustomErrorSequence'
    if name.startswith('import-string-event-'):
        fixture = 'StringEventParamSequence'
    if name.startswith("import-governor-slice-proposer-delay-"):
        fixture = "GovernorSliceProposerDelaySequence"
    if name.startswith("import-create2-clones-msgdata-deque-"):
        fixture = "Create2ClonesMsgDataDequeSequence"
    if name.startswith("import-ecdsa-merkle-checkpoints-storage-slot-"):
        fixture = "EcdsaMerkleCheckpointsStorageSlotSequence"
    if name.startswith("import-strings-hex-arrays-bitmaps-"):
        fixture = "StringsHexArraysBitmapsSequence"
    if name.startswith("import-string-bytes-mappings-uri-storage-strings-"):
        fixture = "StringBytesMappingsUriStorageStringsSequence"
    if name.startswith("import-timelock-and-bytes4-cast-"):
        fixture = "TimelockAndBytes4CastSequence"
    if name.startswith("import-packed-struct-mapping-ternary-tuple-"):
        fixture = "PackedStructMappingAndTernaryTupleSequence"
    if name.startswith("import-struct-params-and-balances-"):
        fixture = "StructParamsAndBalancesSequence"
    if name.startswith("import-ecrecover-authorizer-arrays-map-"):
        fixture = "EcrecoverAuthorizerArraysMapSequence"
    if name.startswith("import-public-getters-and-builtins-"):
        fixture = "PublicGettersAndBuiltinsSequence"
    if name.startswith("import-votes-checkpoints-arrays-bitmaps-"):
        fixture = "VotesCheckpointsArraysBitMapsSequence"
    if name.startswith("import-abi-decode-verifier-"):
        fixture = "AbiDecodeAndVerifierSequence"
    if name.startswith("import-abi-decode-enum-struct-"):
        fixture = "AbiDecodeEnumStructSequence"
    if name.startswith("import-enum-flat-struct-"):
        fixture = "EnumFlatStructSequence"
    if name.startswith("import-bytes-member-struct-"):
        fixture = "BytesMemberStructSequence"
    if name.startswith("import-struct-hash-domain-sep-"):
        fixture = "StructHashAndDomainSeparatorSequence"
    if name.startswith("import-wad-exp-and-three-key-mapping-"):
        fixture = "WadExpAndThreeKeyMappingSequence"
    if name.startswith("import-checkpoints-and-struct-arrays-"):
        fixture = "CheckpointsAndStructArraysSequence"
    if name.startswith("import-enumerable-set-map-storage-arrays-"):
        fixture = "EnumerableSetMapSequence"
    if name.startswith("import-storage-slot-short-strings-time-"):
        fixture = "StorageSlotShortStringsTimeSequence"
    if name.startswith("import-storage-struct-params-deque-shortstrings-"):
        fixture = "StorageStructParamsDequeShortStringsSequence"
    if name.startswith("import-erc2981-holders-arrays-msghash-"):
        fixture = "ERC2981HoldersArraysMsgHashSequence"
    if name.startswith("import-struct-mapping-bytes4-interfaceid-"):
        fixture = "StructMappingAndBytes4InterfaceSequence"
    if name.startswith("import-udvt-param-struct-hash-"):
        fixture = "UdvtParamAssignStructHashSequence"
    if name.startswith("import-multiproof-verifiers-"):
        fixture = "MultiProofMappingKeysVerifiersSequence"
    if name.startswith("import-merkle-and-nonces-"):
        fixture = "MerkleAndNoncesSequence"
    if name.startswith("import-yul-block-mulmod-tstore-"):
        fixture = "YulBlockMulmodTstoreSequence"
    if name.startswith("import-bytes-string-storage-"):
        fixture = "BytesAndStringStorageSequence"
    if name.startswith("import-dynamic-bytes-string-return-"):
        fixture = "DynamicBytesAndStringReturnSequence"
    if name.startswith("import-bytes-memory-encode-call-"):
        fixture = "BytesMemoryAndAbiEncodeCallSequence"
    if name.startswith("import-array-string-params-context-"):
        fixture = "ArrayStringParamsAndContextSequence"
    if name.startswith("import-yul-builtins-encode-selector-"):
        fixture = "YulBuiltinsAndEncodeSelectorSequence"
    if name.startswith("import-while-clz-struct-loc-"):
        fixture = "WhileClzAndStructLocSequence"
    if name.startswith("import-exp-and-bitwise-shift-"):
        fixture = "ExpAndBitwiseShiftSequence"
    if name.startswith("import-msg-sig-"):
        fixture = "MsgSigSequence"
    if name.startswith("import-fixed-bytes-"):
        fixture = "FixedBytesConversionSequence"
    if name.startswith("import-fixed-bytes-width-"):
        fixture = "FixedBytesWidthSequence"
    if name.startswith("import-narrow-for-"):
        fixture = "NarrowForCounterSequence"
    if name.startswith("import-predeclared-for-"):
        fixture = "PredeclaredForCounterSequence"
    if name.startswith("import-storage-array-length-bound-"):
        fixture = "StorageArrayLengthBoundSequence"
    if name.startswith("import-msg-data-and-enum-"):
        fixture = "MsgDataAndEnumSequence"
    if name.startswith("import-struct-fixed-array-"):
        fixture = "StructFixedArrayAndFixedReturnSequence"
    if name.startswith("import-overload-const-error-cond-tuple-tload-"):
        fixture = "OverloadConstErrorCondTupleTloadSequence"
    if name.startswith("import-empty-array-bytes-calldata-"):
        fixture = "EmptyArrayReturnBytesCalldataSequence"
    if name.startswith("import-fnptr-struct-delete-modifier-"):
        fixture = "FnPtrStructDeleteModifierSequence"
    if name.startswith("import-int256-contract-"):
        fixture = "Int256ContractTypeSequence"
    if name.startswith("import-tuple-helper-"):
        fixture = "TupleHelperSequence"
    if name.startswith("import-tuple-destructuring-"):
        fixture = "TupleSequence"
    if name.startswith("import-unchecked-block-"):
        fixture = "UncheckedSequence"
    if name.startswith("import-modifier-unchecked-"):
        fixture = "ModifierUncheckedCompoundSequence"
    if name.startswith("import-void-helper-"):
        fixture = "VoidHelperGuardSequence"
    if name.startswith("import-inheritance-"):
        fixture = "InheritanceSequence"
    if name.startswith("import-solc-"):
        fixture = "Solc0810Sequence"
    if name.startswith("import-yul-numeric-"):
        fixture = "YulNumericSequence"
    if name.startswith(("import-named-helper-", "import-yul-result-")):
        fixture = "NamedHelperReturnSequence"
    if name.startswith("import-byte-local-"):
        fixture = "EncodedByteLocalSequence"
    if name.startswith("import-discarded-helper-"):
        fixture = "DiscardedHelperSequence"
    if name.startswith("import-array-write-"):
        fixture = "FixedArrayWriteOrderSequence"
    if name.startswith("import-fixed-array-"):
        fixture = "MappingFixedArraySequence"
    if name.startswith("import-helper-effect-"):
        fixture = "HelperEffectSequence"
    if name.startswith("import-packed-member-"):
        fixture = "PackedMemberWriteSequence"
    if name.startswith("import-helper-loop-"):
        fixture = "HelperLoopSequence"
    if name.startswith("import-helper-loop-break-"):
        fixture = "HelperLoopBreakSequence"
    if name.startswith("import-helper-loop-return-"):
        fixture = "HelperLoopReturnSequence"
    if name.startswith("import-for-stride-"):
        fixture = "ForLoopStrideSequence"
    if name.startswith("import-invariant-for-"):
        fixture = "InvariantForSequence"
    if name.startswith("import-local-write-"):
        fixture = "LocalWriteSequence"
    if name.startswith("import-default-local-"):
        fixture = "DefaultLocalSequence"
    if name.startswith("import-modulo-"):
        fixture = "ModuloSequence"
    if name.startswith("import-fixed-memory-array-"):
        fixture = "FixedMemoryArraySequence"
    if name.startswith("import-inline-array-literal-"):
        fixture = "InlineArrayLiteralSequence"
    if name.startswith("import-struct-memory-array-"):
        fixture = "StructMemoryArrayHelperSequence"
    if name.startswith("import-dynamic-memory-array-"):
        fixture = "DynamicMemoryArraySequence"
    if name.startswith("import-dynamic-root-return-"):
        fixture = "DynamicArrayRootReturnStatelessSequence"
    if name.startswith("import-yul-empty-revert-"):
        fixture = "YulEmptyRevertSequence"
    if name.startswith("import-yul-switch-"):
        fixture = "YulSwitchSequence"
    if name.startswith("import-yul-for-loop-"):
        fixture = "YulForLoopSequence"
    if name.startswith("import-yul-continue-"):
        fixture = "YulContinueSequence"
    if name.startswith("import-yul-leave-"):
        fixture = "YulLeaveSequence"
    if name.startswith("import-yul-mcopy-"):
        fixture = "YulMcopySequence"
    if name.startswith("import-yul-buffer-mcopy-"):
        fixture = "YulBufferMcopySequence"
    if name.startswith("import-yul-revert-memory-"):
        fixture = "YulRevertMemorySequence"
    if name.startswith("import-signed-compound-"):
        fixture = "SignedCompoundAssignmentSequence"
    if name.startswith("import-signed-modulo-"):
        fixture = "SignedModuloSequence"
    if name.startswith("import-signed-mapping-"):
        fixture = "SignedMappingValuesSequence"
    if name.startswith("import-signed-struct-member-"):
        fixture = "SignedStructMemberReadSequence"
    if name.startswith("import-packed-signed-"):
        fixture = "PackedSignedIntSequence"
    if name.startswith("import-bytes-named-slice-"):
        fixture = "BytesNamedReturnSliceStructSequence"
    if name.startswith("import-narrow-copy-"):
        fixture = ("CalldataNarrowArrayCopySequence" if name.endswith("-viair")
                   else "CalldataNarrowArrayCopySolc0810Sequence")
    if name in ROOT_PARAM_MUTANT_FIXTURES:
        fixture = ROOT_PARAM_MUTANT_FIXTURES[name]
    if name in SYNTHETIC_MUTANT_FIXTURES:
        fixture = SYNTHETIC_MUTANT_FIXTURES[name]
    if name.startswith("import-immutable-"):
        fixture = "ImmutableAddressSequence"
    if name.startswith("import-immutable-scalar-"):
        fixture = "ImmutableScalarSequence"
    if name.startswith("import-namespaced-"):
        fixture = "NamespacedStructMembersSequence"
    if name.startswith("import-namespaced-array-mapping-"):
        fixture = "NamespacedMappingArraySequence"
    if name.startswith("import-namespaced-mapping-keys-"):
        fixture = "NamespacedMappingKeysSequence"
    if name.startswith("import-namespaced-mapping-bytes-"):
        fixture = "NamespacedMappingBytesSequence"
    if name.startswith("import-namespaced-struct-array-member-"):
        fixture = "NamespacedStructArrayMemberSequence"
    if name.startswith("import-storage-bytes-conversion-"):
        fixture = "StorageBytesConversionOrderSequence"
    if name.startswith("import-raw-fixed-array-"):
        fixture = "StructFixedArrayMemberSequence"
    if name.startswith("import-dividing-while-"):
        fixture = "DividingWhileSequence"
    if name.startswith("import-assignment-argument-") and not name.endswith("-guard"):
        fixture = "AssignmentArgumentSequence"
    if name.startswith(("import-assert-", "import-discarded-")):
        fixture = "AssertStatementSequence"
    if name.startswith("import-named-arguments-"):
        fixture = "NamedArgumentsSequence"
    if name.startswith("import-storage-struct-param-slot-"):
        fixture = "StorageStructParamSlotSequence"
    if name == "import-encoding-arg-super-revert-guard":
        fixture = "EncodingArgSuperOverrideSequence"
    if name.startswith("import-push-length-"):
        fixture = "PushLengthBoundSequence"
    if name.startswith("import-empty-push-"):
        fixture = "EmptyPushSequence"
    if name.startswith("import-assign-order-"):
        fixture = "MappingWriteOrderSequence"
    if name.startswith("import-modifier-placeholder-"):
        fixture = ("ModifierPlaceholderLegacySequence" if name == "import-modifier-placeholder-legacy-shared"
                   else "ModifierPlaceholderSequence")
    if name.startswith("import-forwarded-tuple-"):
        fixture = "ForwardedTupleModifiersSequence"
    if name == "import-abi-encode-string-helper-literal-fixed-bytes":
        fixture = "AbiEncodeStringHelperSequence"
    if name.startswith("import-storage-pointer-mapping-helper-"):
        fixture = "StoragePointerMappingHelperSequence"
    if name.startswith("import-scalar-mapping-helper-"):
        fixture = "ScalarMappingHelperSequence"
    if name.startswith("import-struct-fixed-array-"):
        fixture = "StructFixedStorageArraySequence"
    if name.startswith("import-copy-order-") and not name.endswith("-guard"):
        fixture = "StructCopyWriteOrderSequence"
    if name.startswith("import-encoding-order-") and not name.endswith("-guard"):
        fixture = "EncodingArgumentOrderSequence"
    if name.startswith("import-multi-return-buffer-"):
        fixture = "MultiReturnBufferSequence"
    if name in ("import-signed-event-type", "observe-event-signed-narrow"):
        fixture = "SignedEventSequence"
    if name.startswith("import-constant-array-"):
        fixture = "ConstantArraySequence"
    if name.startswith("import-yul-arena-"):
        fixture = "YulMemoryArenaSequence"
    if name.startswith("import-numeric-"):
        fixture = "NumericLiteralSequence"
    if name.startswith("import-mapping-"):
        fixture = "MappingSequence"
    if name.startswith("import-logical-"):
        fixture = "ShortCircuitSequence"
    if name.startswith(("import-stateful-binary-", "import-stateful-call-args-")):
        fixture = "StatefulBinaryCallArgsSequence"
    if name.startswith('import-if-'):
        fixture = 'IfElseSequence'
    if name.startswith(('import-event-', 'observe-event-')) and name != 'observe-event-signed-narrow':
        fixture = 'NarrowEventSequence' if name == 'observe-event-narrow' else 'ImportedEventSequence'
    argv = [sys.executable, '-m', 'solidity_differential.check_stateful',
            '--model-driver', f'Contracts/SolidityImportSmoke/{fixture}Model.lean',
            '--source-fixture', f'Contracts/SolidityImportSmoke/{fixture}.sol',
            '--argument-bits', '128' if fixture == 'NarrowEventSequence' else '256',
            '--transactions', '64' if fixture in {'MappingFixedArraySequence', 'FixedArrayWriteOrderSequence', 'DiscardedHelperSequence', 'EncodedByteLocalSequence', 'NamedHelperReturnSequence', 'YulNumericSequence', 'Solc0810Sequence', 'InheritanceSequence', 'VoidHelperGuardSequence', 'ModifierUncheckedCompoundSequence', 'TupleHelperSequence', 'Int256ContractTypeSequence', 'FnPtrStructDeleteModifierSequence', 'EmptyArrayReturnBytesCalldataSequence', 'OverloadConstErrorCondTupleTloadSequence', 'StructFixedArrayAndFixedReturnSequence', 'MsgDataAndEnumSequence', 'ExpAndBitwiseShiftSequence', 'WhileClzAndStructLocSequence', 'YulBuiltinsAndEncodeSelectorSequence', 'ArrayStringParamsAndContextSequence', 'BytesMemoryAndAbiEncodeCallSequence', 'DynamicBytesAndStringReturnSequence', 'BytesAndStringStorageSequence', 'YulBlockMulmodTstoreSequence', 'MerkleAndNoncesSequence', 'MultiProofMappingKeysVerifiersSequence', 'UdvtParamAssignStructHashSequence', 'StructMappingAndBytes4InterfaceSequence', 'ERC2981HoldersArraysMsgHashSequence', 'StorageStructParamsDequeShortStringsSequence', 'StorageSlotShortStringsTimeSequence', 'EnumerableSetMapSequence', 'CheckpointsAndStructArraysSequence', 'WadExpAndThreeKeyMappingSequence', 'StructHashAndDomainSeparatorSequence', 'AbiDecodeAndVerifierSequence', 'VotesCheckpointsArraysBitMapsSequence', 'PublicGettersAndBuiltinsSequence', 'EcrecoverAuthorizerArraysMapSequence', 'StructParamsAndBalancesSequence', 'PackedStructMappingAndTernaryTupleSequence', 'TimelockAndBytes4CastSequence', 'StringBytesMappingsUriStorageStringsSequence', 'StringsHexArraysBitmapsSequence', 'EcdsaMerkleCheckpointsStorageSlotSequence', 'Create2ClonesMsgDataDequeSequence', 'GovernorSliceProposerDelaySequence', 'AccessManagerTargetRoleSequence', 'DynamicRevertStringSequence', 'CustomErrorFixedBytesSequence'} else '3',
            '--seed', '2490' if fixture in {'MappingFixedArraySequence', 'FixedArrayWriteOrderSequence', 'DiscardedHelperSequence', 'EncodedByteLocalSequence', 'NamedHelperReturnSequence', 'YulNumericSequence', 'Solc0810Sequence', 'InheritanceSequence', 'VoidHelperGuardSequence', 'ModifierUncheckedCompoundSequence', 'TupleHelperSequence', 'Int256ContractTypeSequence', 'FnPtrStructDeleteModifierSequence', 'EmptyArrayReturnBytesCalldataSequence', 'OverloadConstErrorCondTupleTloadSequence', 'StructFixedArrayAndFixedReturnSequence', 'MsgDataAndEnumSequence', 'ExpAndBitwiseShiftSequence', 'WhileClzAndStructLocSequence', 'YulBuiltinsAndEncodeSelectorSequence', 'ArrayStringParamsAndContextSequence', 'BytesMemoryAndAbiEncodeCallSequence', 'DynamicBytesAndStringReturnSequence', 'BytesAndStringStorageSequence', 'YulBlockMulmodTstoreSequence', 'MerkleAndNoncesSequence', 'MultiProofMappingKeysVerifiersSequence', 'UdvtParamAssignStructHashSequence', 'StructMappingAndBytes4InterfaceSequence', 'ERC2981HoldersArraysMsgHashSequence', 'StorageStructParamsDequeShortStringsSequence', 'StorageSlotShortStringsTimeSequence', 'EnumerableSetMapSequence', 'CheckpointsAndStructArraysSequence', 'WadExpAndThreeKeyMappingSequence', 'StructHashAndDomainSeparatorSequence', 'AbiDecodeAndVerifierSequence', 'VotesCheckpointsArraysBitMapsSequence', 'PublicGettersAndBuiltinsSequence', 'EcrecoverAuthorizerArraysMapSequence', 'StructParamsAndBalancesSequence', 'PackedStructMappingAndTernaryTupleSequence', 'TimelockAndBytes4CastSequence', 'StringBytesMappingsUriStorageStringsSequence', 'StringsHexArraysBitmapsSequence', 'EcdsaMerkleCheckpointsStorageSlotSequence', 'Create2ClonesMsgDataDequeSequence', 'GovernorSliceProposerDelaySequence', 'AccessManagerTargetRoleSequence'} else '2453', '--shrink-attempts', '100' if fixture in {'MappingFixedArraySequence', 'FixedArrayWriteOrderSequence', 'DiscardedHelperSequence', 'EncodedByteLocalSequence', 'NamedHelperReturnSequence', 'YulNumericSequence', 'Solc0810Sequence', 'InheritanceSequence', 'VoidHelperGuardSequence', 'ModifierUncheckedCompoundSequence', 'TupleHelperSequence', 'Int256ContractTypeSequence', 'FnPtrStructDeleteModifierSequence', 'EmptyArrayReturnBytesCalldataSequence', 'OverloadConstErrorCondTupleTloadSequence', 'StructFixedArrayAndFixedReturnSequence', 'MsgDataAndEnumSequence', 'ExpAndBitwiseShiftSequence', 'WhileClzAndStructLocSequence', 'YulBuiltinsAndEncodeSelectorSequence', 'ArrayStringParamsAndContextSequence', 'BytesMemoryAndAbiEncodeCallSequence', 'DynamicBytesAndStringReturnSequence', 'BytesAndStringStorageSequence', 'YulBlockMulmodTstoreSequence', 'MerkleAndNoncesSequence', 'MultiProofMappingKeysVerifiersSequence', 'UdvtParamAssignStructHashSequence', 'StructMappingAndBytes4InterfaceSequence', 'ERC2981HoldersArraysMsgHashSequence', 'StorageStructParamsDequeShortStringsSequence', 'StorageSlotShortStringsTimeSequence', 'EnumerableSetMapSequence', 'CheckpointsAndStructArraysSequence', 'WadExpAndThreeKeyMappingSequence', 'StructHashAndDomainSeparatorSequence', 'AbiDecodeAndVerifierSequence', 'VotesCheckpointsArraysBitMapsSequence', 'PublicGettersAndBuiltinsSequence', 'EcrecoverAuthorizerArraysMapSequence', 'StructParamsAndBalancesSequence', 'PackedStructMappingAndTernaryTupleSequence', 'TimelockAndBytes4CastSequence', 'StringBytesMappingsUriStorageStringsSequence', 'StringsHexArraysBitmapsSequence', 'EcdsaMerkleCheckpointsStorageSlotSequence', 'Create2ClonesMsgDataDequeSequence', 'GovernorSliceProposerDelaySequence', 'AccessManagerTargetRoleSequence'} else '30',
            '--output', str(output)]
    if fixture in {'MappingFixedArraySequence', 'FixedArrayWriteOrderSequence', 'DiscardedHelperSequence', 'EncodedByteLocalSequence', 'NamedHelperReturnSequence', 'YulNumericSequence', 'Solc0810Sequence', 'InheritanceSequence', 'VoidHelperGuardSequence', 'ModifierUncheckedCompoundSequence', 'TupleHelperSequence', 'Int256ContractTypeSequence', 'FnPtrStructDeleteModifierSequence', 'EmptyArrayReturnBytesCalldataSequence', 'OverloadConstErrorCondTupleTloadSequence', 'StructFixedArrayAndFixedReturnSequence', 'MsgDataAndEnumSequence', 'ExpAndBitwiseShiftSequence', 'WhileClzAndStructLocSequence', 'YulBuiltinsAndEncodeSelectorSequence', 'ArrayStringParamsAndContextSequence', 'BytesMemoryAndAbiEncodeCallSequence', 'DynamicBytesAndStringReturnSequence', 'BytesAndStringStorageSequence', 'YulBlockMulmodTstoreSequence', 'MerkleAndNoncesSequence', 'MultiProofMappingKeysVerifiersSequence', 'UdvtParamAssignStructHashSequence', 'StructMappingAndBytes4InterfaceSequence', 'ERC2981HoldersArraysMsgHashSequence', 'StorageStructParamsDequeShortStringsSequence', 'StorageSlotShortStringsTimeSequence', 'EnumerableSetMapSequence', 'CheckpointsAndStructArraysSequence', 'WadExpAndThreeKeyMappingSequence', 'StructHashAndDomainSeparatorSequence', 'AbiDecodeAndVerifierSequence', 'VotesCheckpointsArraysBitMapsSequence', 'PublicGettersAndBuiltinsSequence', 'EcrecoverAuthorizerArraysMapSequence', 'StructParamsAndBalancesSequence', 'PackedStructMappingAndTernaryTupleSequence', 'TimelockAndBytes4CastSequence', 'StringBytesMappingsUriStorageStringsSequence', 'StringsHexArraysBitmapsSequence', 'EcdsaMerkleCheckpointsStorageSlotSequence', 'Create2ClonesMsgDataDequeSequence', 'GovernorSliceProposerDelaySequence', 'AccessManagerTargetRoleSequence'}:
        argv.extend(['--change-prefix', *map(str, list(range(9)) + ([19, 20, 21, 25, 30, 40] if fixture in {'FixedArrayWriteOrderSequence', 'DiscardedHelperSequence', 'EncodedByteLocalSequence', 'NamedHelperReturnSequence', 'YulNumericSequence', 'Solc0810Sequence', 'InheritanceSequence', 'VoidHelperGuardSequence', 'ModifierUncheckedCompoundSequence', 'TupleHelperSequence', 'Int256ContractTypeSequence', 'FnPtrStructDeleteModifierSequence', 'EmptyArrayReturnBytesCalldataSequence', 'OverloadConstErrorCondTupleTloadSequence', 'StructFixedArrayAndFixedReturnSequence', 'MsgDataAndEnumSequence', 'ExpAndBitwiseShiftSequence', 'WhileClzAndStructLocSequence', 'YulBuiltinsAndEncodeSelectorSequence', 'ArrayStringParamsAndContextSequence', 'BytesMemoryAndAbiEncodeCallSequence', 'DynamicBytesAndStringReturnSequence', 'BytesAndStringStorageSequence', 'YulBlockMulmodTstoreSequence', 'MerkleAndNoncesSequence', 'MultiProofMappingKeysVerifiersSequence', 'UdvtParamAssignStructHashSequence', 'StructMappingAndBytes4InterfaceSequence', 'ERC2981HoldersArraysMsgHashSequence', 'StorageStructParamsDequeShortStringsSequence', 'StorageSlotShortStringsTimeSequence', 'EnumerableSetMapSequence', 'CheckpointsAndStructArraysSequence', 'WadExpAndThreeKeyMappingSequence', 'StructHashAndDomainSeparatorSequence', 'AbiDecodeAndVerifierSequence', 'VotesCheckpointsArraysBitMapsSequence', 'PublicGettersAndBuiltinsSequence', 'EcrecoverAuthorizerArraysMapSequence', 'StructParamsAndBalancesSequence', 'PackedStructMappingAndTernaryTupleSequence', 'TimelockAndBytes4CastSequence', 'StringBytesMappingsUriStorageStringsSequence', 'StringsHexArraysBitmapsSequence', 'EcdsaMerkleCheckpointsStorageSlotSequence', 'Create2ClonesMsgDataDequeSequence', 'GovernorSliceProposerDelaySequence', 'AccessManagerTargetRoleSequence'} else [65535, 65536]) + [(1 << 256) - 1])])
    if fixture == 'DynamicRevertStringSequence':
        # Every `next % 5` arm and a holding condition whose message helper reverts.
        argv.extend(['--change-prefix', *map(str, [0, 1, 2, 3, 4, 5, 1000, 65535, 70000])])
    if fixture == 'YulMemoryArenaSequence':
        # Mode 0 (`x % 4 == 0`, dirty-arena reuse + zero-fill) kills `import-yul-arena-zero-fill-skip`
        # and mode 1 (`x % 4 == 1`, multi-word bump allocation) kills `import-yul-arena-free-ptr-update-drop`.
        argv[argv.index('--transactions') + 1] = '12'
        argv[argv.index('--seed') + 1] = '2490'
        argv.extend(['--change-prefix', *map(str, [0, 1, 2, 3, 4, 5])])
    if fixture == 'CustomErrorFixedBytesSequence':
        # Each `next % 4` arm with nonzero `bytesN` contents, and `next * 3` overflow.
        argv.extend(['--change-prefix', *map(str, [0, 1, 2, 3, 4, 0xdeadbeef * 2 ** 224 + 1, 0x0123456789abcdef * 2 ** 192 + 0x7e, 2 ** 200 + 3, 2 ** 256 - 1, 2 ** 256 - 4])])
    if fixture == 'SignedCustomErrorSequence':
        # In-range and overflowing int104 downcasts of both signs, and int8 / int104 / int24
        # truncations at both ends (check_storage's SIGNED_CUSTOM_ERROR_PREFIX).
        argv[argv.index('--transactions') + 1] = '24'
        argv.extend(['--change-prefix', *map(str, [2**256 - 2**103 - 3, 2**103 + 1, 2**256 - 3, 0x82,
                                                   (2**103 << 8) | 0x7e, (0x800000 << 112) | 2, 2**256 - 1])])
    if fixture == 'ImmutableAddressSequence':
        # Long enough to reach calls from the guard and the payee, which tell the
        # constructor-argument immutables apart from the contract's own address.
        argv[argv.index('--transactions') + 1] = '16'
        argv[argv.index('--seed') + 1] = '2490'
        argv.extend(['--senders', '3', '--immutable-sender', 'GUARD=1', '--immutable-sender', 'PAYEE=2',
                     '--immutable', 'SELF=self', '--change-prefix', '0', '1', '2', '15', '16'])
    if fixture == 'ImmutableScalarSequence':
        # Constructor arguments in the model's immutable order (DECIMALS <= 18, so the
        # conditional write keeps it), then the two values inline initializers install.
        argv[argv.index('--transactions') + 1] = '16'
        argv[argv.index('--seed') + 1] = '2490'
        argv.extend(['--senders', '2', '--immutable', f'START=word:{10**9}',
                     '--immutable', 'DURATION=word:31536000', '--immutable', 'DECIMALS=word:6',
                     '--immutable', 'ENABLED=word:1', '--immutable', f'SALT=word:{0xabc << 200}',
                     '--immutable', 'asset=sender:1', '--immutable', f'OFFSET=word:{2**256 - 7}',
                     '--immutable', f'TAG=word:{0xa1b2c3d4 << 224}', '--immutable', 'PAYEE=sender:0',
                     '--immutable', 'deployer=deployer', '--immutable', 'CHAIN=chainid',
                     '--immutable', 'BUMPED=model:2', '--immutable', f'WRAPPED=model:{2**256 - 1}',
                     '--immutable', 'SEEDED=model:9',
                     # Every route deploys with the clean words. Dirty high bits in a narrow
                     # word (DURATION uint64, DECIMALS uint8, ENABLED bool, OFFSET int16 not
                     # sign-extended, TAG bytes4 with low bytes, PAYEE address) are not a valid
                     # ABI encoding: solc's constructor reverts (#2831, since 0a5950cc5 the
                     # compiled constructor too), so each one alone must revert on both.
                     '--reverting-constructor-word', f'1={(0x77 << 200) | 31536000}',
                     '--reverting-constructor-word', f'2={(0xab << 8) | 6}',
                     '--reverting-constructor-word', '3=2',
                     '--reverting-constructor-word', f'6={(0x1234 << 16) | (2**16 - 7)}',
                     '--reverting-constructor-word', f'7={(0xa1b2c3d4 << 224) | 0x55}',
                     '--reverting-constructor-word', f'8=SENDER0|{0x99 << 200}',
                     '--change-prefix', '0', '1', '15', '16', str((1 << 256) - 1)])
    if fixture == 'SignedEventSequence':
        # Values below and above 500 give negative and positive signed arguments.
        argv[argv.index('--transactions') + 1] = '16'
        argv[argv.index('--seed') + 1] = '2490'
        argv.extend(['--change-prefix', *map(str, [0, 1, 499, 500, 501, 999, 1000, 1499, (1 << 256) - 1])])
    if fixture == 'StatefulBinaryCallArgsSequence':
        # Modes 0..5 deterministic prefix: mode 0 (`stored * _stepAdd(10)`) kills both
        # `import-stateful-binary-swap-order` and `import-stateful-binary-drop-hoist`, and
        # mode 4 (`_combine(stored, _stepAdd(5))`) kills `import-stateful-call-args-swap-order`.
        argv[argv.index('--transactions') + 1] = '16'
        argv[argv.index('--seed') + 1] = '2490'
        argv.extend(['--change-prefix', *map(str, [0, 1, 2, 3, 4, 5, 6, 10])])
    if fixture == 'PushLengthBoundSequence':
        # Raise the three lengths to 2^64 - 2, then two pushes succeed and the next ones
        # panic, for values (x % 4 == 1), struct pairs (2) and empty structs (3). A witness
        # keeps the raise and both successful pushes, so proving it deletion-minimal from 24
        # transactions takes more than the default 30 shrink attempts.
        argv[argv.index('--transactions') + 1] = '24'
        argv[argv.index('--seed') + 1] = '2490'
        argv[argv.index('--shrink-attempts') + 1] = '200'
        argv.extend(['--change-prefix', *map(str, [0, 1, 5, 9, 13, 2, 6, 10, 0, 3, 7, 11, 4, 1])])
    if fixture == 'StructCopyWriteOrderSequence':
        # x = 8 * y + c selects case c; y = 0 makes key and right-hand side revert.
        argv[argv.index('--transactions') + 1] = '40'
        argv[argv.index('--seed') + 1] = '2490'
        argv[argv.index('--shrink-attempts') + 1] = '200'
        argv.extend(['--change-prefix', *map(str, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 2 ** 256 - 1])])
    if fixture == 'EncodingArgumentOrderSequence':
        # x = 8 * y + c selects case c; y = 0 makes two arguments revert, an even y corrupts the
        # storage argument (the suite's `encoding-argument-order` prefix).
        argv[argv.index('--transactions') + 1] = '32'
        argv[argv.index('--seed') + 1] = '2490'
        argv[argv.index('--shrink-attempts') + 1] = '200'
        argv.extend(['--change-prefix', *map(str, [0, 8, 24, 1, 9, 2, 10, 18, 3, 11, 4, 12, 20, 5, 13, 21, 6, 14,
            22, 46, 54, 7, 15, 2 ** 256 - 1])])
    if fixture in ('ModifierPlaceholderSequence', 'ModifierPlaceholderLegacySequence'):
        # The `stateful_campaign` prefix (`modifier-placeholder`, `modifier-placeholder-legacy`).
        argv[argv.index('--transactions') + 1] = '32'
        argv[argv.index('--seed') + 1] = '2490'
        argv[argv.index('--shrink-attempts') + 1] = '200'
        if fixture == 'ModifierPlaceholderLegacySequence':
            argv.extend(['--solc-version', '0.8.10'])
        argv.extend(['--change-prefix', *map(str, [0, 2, 5, 3, 3, 9, 20, 14, 1, 8, 8, 4, 6, 11, 31, 2 ** 256 - 1])])
    if fixture == 'ForwardedTupleModifiersSequence':
        argv[argv.index('--transactions') + 1] = '44'
        argv[argv.index('--seed') + 1] = '2490'
        argv[argv.index('--shrink-attempts') + 1] = '200'
        argv.extend(['--change-prefix', *map(str, [0, 1, 0x12342, 0x56783, 0x9abc4, 11, 12, 13, 14, 15])])
    if fixture == 'MappingWriteOrderSequence':
        # x = 16 * y + c selects assignment c; y = 0 makes key and right-hand side revert.
        argv[argv.index('--transactions') + 1] = '32'
        argv[argv.index('--seed') + 1] = '2490'
        argv[argv.index('--shrink-attempts') + 1] = '200'
        argv.extend(['--change-prefix', *map(str, [0, 2, 5, 8, 10, 11, 13, 14, 15, 17, 19, 20, 22, 23, 25, 28, 29, 30, 31, 47, 49, 50, 60, 75, 62, 144, 2 ** 256 - 1])])
    if fixture == 'StoragePointerMappingHelperSequence':
        # The `stateful_campaign` prefix (`storage-pointer-mapping-helper`): list keys 1-3, run
        # every case on a listed key and on the never-listed key 0.
        argv[argv.index('--transactions') + 1] = '40'
        argv[argv.index('--seed') + 1] = '2490'
        argv[argv.index('--shrink-attempts') + 1] = '200'
        argv.extend(['--change-prefix', *map(str, [8, 16, 24, 1, 23612620949129, 10, 2, 171, 19, 251, 3, 12, 20, 4,
                     14, 6, 16367, 1375, 7, 35184372088817, 18, 13, 105, 10, 12, 14, 303, 8, 2473, 12, 2 ** 256 - 1])])
    if fixture == 'ScalarMappingHelperSequence':
        argv[argv.index('--transactions') + 1] = '40'
        argv[argv.index('--seed') + 1] = '2490'
        argv[argv.index('--shrink-attempts') + 1] = '200'
        argv.extend(['--change-prefix', *map(str, [0, 10, 20, 40, 120, 140, 41, 122, 43, 4, 24, 84, 5, 40005, 6, 6,
                     47, 57, 48, 9, 19, 160, 170, 2 ** 256 - 1])])
    if fixture == 'MultiReturnBufferSequence':
        # The `stateful_campaign` prefix (`multi-return-buffers`): x = 8 * n + c.
        argv[argv.index('--transactions') + 1] = '32'
        argv[argv.index('--seed') + 1] = '2490'
        argv[argv.index('--shrink-attempts') + 1] = '200'
        argv.extend(['--change-prefix', *map(str, [0, 248, 256, 264, 320, 328, 1, 2, 10, 3, 251, 331, 4, 260, 332, 5, 6, 5, 7, 263, 335, 2 ** 256 - 1])])
    if fixture == 'EmptyPushSequence':
        # Push three elements onto each array (x % 4 == 1), lower every length to 0 (x = 0),
        # push() (2), read stale elements into `last` and `lastWord` (3), lower to 1 (4, 16) and
        # push() over the written elements again (6, 2), fill the first struct element's padding
        # while lowering to 0 (12) and push(v) over it (1), then random calls.
        argv[argv.index('--transactions') + 1] = '24'
        argv[argv.index('--seed') + 1] = '2490'
        argv[argv.index('--shrink-attempts') + 1] = '200'
        argv.extend(['--change-prefix', *map(str, [1, 5, 9, 0, 2, 3, 2, 4, 6, 3, 12, 1, 13, 16, 2, 3])])
    if fixture == 'AssignmentArgumentSequence':
        # The `abi-encode`/call orders of `stateful_campaign` (`assignment-arguments`).
        argv[argv.index('--transactions') + 1] = '16'
        argv[argv.index('--seed') + 1] = '2490'
        argv.extend(['--change-prefix', *map(str, [2, 0, 3, 0, 1, 7, 4, 1, 25, 10, 5, 11])])
    if fixture == 'AssertStatementSequence':
        # The holding/failing asserts and discarded-value panics of `assert-statement`.
        argv[argv.index('--transactions') + 1] = '24'
        argv[argv.index('--seed') + 1] = '2490'
        argv.extend(['--change-prefix', *map(str, [0, 8, 1, 9, 17, 2, 26, 10, 4, 12, 6, 30, 7, 111])])
    if fixture == 'NamedArgumentsSequence':
        argv[argv.index('--transactions') + 1] = '16'
        argv[argv.index('--seed') + 1] = '2490'
        argv.extend(['--change-prefix', *map(str, [0, 1, 2, 7, 12, (1 << 128) - 1, 1 << 128])])
    if fixture == 'StorageStructParamSlotSequence':
        argv[argv.index('--transactions') + 1] = '16'
        argv[argv.index('--seed') + 1] = '2490'
        argv.extend(['--change-prefix', *map(str, [0, 1, 2, 3, (1 << 130) + 5, (1 << 256) - 1])])
    if fixture == 'EncodingArgSuperOverrideSequence':
        argv[argv.index('--transactions') + 1] = '16'
        argv[argv.index('--seed') + 1] = '2490'
        argv.extend(['--change-prefix', *map(str, [0, 1, 2, 3, (1 << 256) - 1])])
    if fixture == 'DividingWhileSequence':
        # Zero, short, revert-on-remainder, 73-iteration and full-width inputs.
        argv[argv.index('--transactions') + 1] = '20'
        argv[argv.index('--seed') + 1] = '2490'
        argv.extend(['--change-prefix', *map(str, [0, 1, 1000, 1001, 4095, 4096, 40950, 2 ** 24 - 1,
                     4095 * 10 ** 73, 10 ** 76, 123456789 * 10 ** 60, (1 << 256) - 1])])
    if fixture == 'StructFixedArrayMemberSequence':
        # x = 8 * y + c selects case c; y = (value << 8) | index. Lanes 0, 31, 32, 39 of the
        # uint8[40] (both words) and the out-of-range 40 and 43; a lane incremented past 255;
        # flags 0, 2 and the out-of-range 3; bitmap words 0, 7 and the out-of-range 8; the
        # large array's element 599999999, then 600000000 and an index above 2^252; the
        # mapped struct's members around its reserved array.
        argv[argv.index('--transactions') + 1] = '40'
        argv[argv.index('--seed') + 1] = '2490'
        cases = [(0, (0xab << 8) | 0), (0, (0xcd << 8) | 31), (0, (0xef << 8) | 32), (0, (0x11 << 8) | 39),
                 (0, 40), (0, 43), (1, (1 << 8) | 31), (1, (0xff << 8) | 31), (1, (5 << 16) | (2 << 8) | 39),
                 (2, (1 << 8) | 0), (2, (1 << 8) | 2), (2, 3), (2, 0), (3, (0xdead << 8) | 1), (3, (0xbeef << 8) | 0),
                 (4, 3), (4, (7 << 8) | 0xff), (4, (8 << 8) | 1), (5, 3),
                 (6, 599999999), (6, 0), (6, 600000000), (6, (1 << 252) + 5), (7, (0x77 << 8) | 1)]
        argv.extend(['--change-prefix', *(str(8 * y + c) for c, y in cases), str((1 << 256) - 1)])
    if fixture == 'NamespacedMappingArraySequence':
        from solidity_differential.suite import NAMESPACED_MAPPING_ARRAY_PREFIX
        argv[argv.index('--transactions') + 1] = '110'
        argv[argv.index('--seed') + 1] = '2490'
        argv.extend(['--senders', '2', '--change-prefix', *map(str, NAMESPACED_MAPPING_ARRAY_PREFIX)])
    if fixture == 'NamespacedMappingKeysSequence':
        from solidity_differential.suite import NAMESPACED_MAPPING_KEYS_PREFIX
        # The start of the campaign prefix, after three seed calls and before a few reads.
        argv[argv.index('--transactions') + 1] = '60'
        argv[argv.index('--seed') + 1] = '2490'
        argv.extend(['--senders', '2', '--change-prefix', *map(str, NAMESPACED_MAPPING_KEYS_PREFIX[:48])])
    if fixture == 'NamespacedMappingBytesSequence':
        # Few transactions, since the reducer replays them: 100 bytes then 33 at key 0, 100 bytes
        # deleted, the same for a `string`, then the value of key 1 copied over that of key 0.
        argv[argv.index('--transactions') + 1] = '12'
        argv[argv.index('--seed') + 1] = '2490'
        argv.extend(['--senders', '2', '--change-prefix', *map(str, [
            30 * 7, 30 * 4, 30 * 7, 2, 1 + 30 * 7, 2 + 30, 10 + 30 * 7, 5 + 30 * 10])])
    if fixture == 'NamespacedStructArrayMemberSequence':
        from solidity_differential.suite import NAMESPACED_STRUCT_ARRAY_MEMBER_PREFIX
        # Lengths, then the scalars and the nested members around the arrays, and the lengths again.
        argv[argv.index('--transactions') + 1] = '14'
        argv[argv.index('--seed') + 1] = '2490'
        argv.extend(['--senders', '2', '--change-prefix',
                     *map(str, NAMESPACED_STRUCT_ARRAY_MEMBER_PREFIX[:9]), '6', '0'])
    if fixture == 'StorageBytesConversionOrderSequence':
        # Every case with an invalid header, dividing by zero: `Panic(0x12)`, but `Panic(0x22)`
        # where a receiver has the invalid header.
        argv[argv.index('--transactions') + 1] = '19'
        argv[argv.index('--seed') + 1] = '2490'
        argv.extend(['--senders', '2', '--change-prefix', *map(str, range(30, 45))])
    if fixture == 'StructFixedStorageArraySequence':
        argv[argv.index('--transactions') + 1] = '44'
        argv[argv.index('--seed') + 1] = '2490'
        argv.extend(['--change-prefix', *map(str, [0, 10, 20, 1, 11, 21, 2, 12, 22, 3, 13, 4, 14, 24,
                     5, 35, 65, 6, 16, 7, 17, 27, 37, 47, 57, 8, 18, 28, 38, 48, 58, 9, 19, (1 << 256) - 1])])
    if fixture == 'NamespacedStructMembersSequence':
        # The two-key prefix (approvals, reads, spends) needs several senders and room.
        argv[argv.index('--transactions') + 1] = '40'
        argv[argv.index('--seed') + 1] = '2490'
        argv.extend(['--senders', '3', '--change-prefix', '0', '1', '2', '15', '16'])
    if fixture.startswith('CalldataNarrowArrayCopy'):
        # check_stateful's NARROW_COPY_CALLS prefix (19 calls and `read()`) and a few `change` calls.
        argv[argv.index('--transactions') + 1] = '32'
        argv[argv.index('--seed') + 1] = '2490'
        if fixture == 'CalldataNarrowArrayCopySolc0810Sequence':
            argv.extend(['--solc-version', '0.8.10'])
        argv.extend(['--change-prefix', '0', '1', '999', str((1 << 256) - 1)])
    if fixture == 'Solc0810Sequence':
        argv = argv[:argv.index('--change-prefix')] + ['--solc-version', '0.8.10', '--change-prefix', *map(str, [0, 1, 2, 3, 19, 20, 21, 100, 1000, 50000, 100000, 999999, (1 << 256) - 1])]
    if fixture == 'NarrowForCounterSequence':
        # The same boundaries as `check_storage --fixture narrow-for-counters`:
        # x % 300 == 255 is the last bound a uint8 counter reaches without the
        # checked-increment panic, 256 the first that panics; 999 hits the
        # literal 256 bound and 255000 / 256000 the uint16 bound w = 255 / 256.
        argv[argv.index('--transactions') + 1] = '20'
        argv.extend(['--change-prefix', *map(str, [0, 1, 2, 19, 20, 255, 256, 257, 299, 300, 555, 556, 999, 255000, 256000, (1 << 256) - 1])])
    if fixture == 'PredeclaredForCounterSequence':
        argv[argv.index('--transactions') + 1] = '20'
        argv.extend(['--change-prefix', *map(str, [0, 1, 2, 17, 19, 39, 40, 41, 255, 256, 257, 299, 300, 555, 556, (1 << 256) - 1])])
    if fixture == 'StorageArrayLengthBoundSequence':
        argv[argv.index('--transactions') + 1] = '20'
        argv.extend(['--change-prefix', *map(str, [1, 5, 10, 0, 2, 3, 4, 6, 7, 999, 1000, (1 << 256) - 1])])
    if fixture == 'HelperLoopBreakSequence':
        argv[argv.index('--transactions') + 1] = '20'
        argv.extend(['--change-prefix', *map(str, [0, 1, 2, 3, 7, 8, 12, 49, 256, 257, 299, 300, 4095, 4096, 12345, (1 << 256) - 1])])
    if fixture == 'HelperLoopReturnSequence':
        argv[argv.index('--transactions') + 1] = '24'
        argv.extend(['--change-prefix', *map(str, [
            0, 1, 7, 3355393,
            (300 << 24) | (0 << 40),
            (300 << 24) | (150 << 40),
            (300 << 24) | (299 << 40),
            (300 << 24) | (300 << 40) | (5 << 56),
            (260 << 64) | (10 << 16) | 7,
            115339776388732929035197660848497720713218148788040405586178471965091600352261,
            5427754182999196660479889922282245680622030531201901439497581965808238696711,
            5427754182999196660479889922282245680622030531201901439349574250392419434499,
            3618502788666131106986593281521497120414687020801267626344091381866793796871,
            1356938545749799165119972480570561420155507632800475359837920554324574865158,
            (1 << 256) - 1,
        ])])
    if fixture == 'ForLoopStrideSequence':
        max_u256 = (1 << 256) - 1
        argv[argv.index('--transactions') + 1] = '24'
        argv.extend(['--change-prefix', *map(str, [
            0, 1, 31, 32, 33, 63, 64, 65, 96,
            32 | (3 << 7),
            33 | (4 << 7) | (1 << 11),
            64 | (7 << 7) | (7 << 11),
            max_u256 - 7, max_u256 - 6, max_u256 - 5, max_u256 - 4,
            max_u256 - 3, max_u256 - 2, max_u256 - 1, max_u256,
        ])])
    if fixture == 'FixedBytesWidthSequence':
        # The same boundaries as `check_storage --fixture fixed-bytes-widths`, then every
        # clean and dirty `bytes1` / `bytes19` / `bytes31` / `bytes16` root call: 3 seed calls,
        # 7 prefix calls, 24 root calls and the final read() are 35 transactions, plus one
        # random call (#2831).
        argv[argv.index('--transactions') + 1] = '36'
        argv[argv.index('--seed') + 1] = '2490'
        argv.extend(['--change-prefix', *map(str, [0, 7, 255, 256, (1 << 160) - 1, 1 << 255, (1 << 256) - 1])])
    if fixture == 'MsgSigSequence':
        # The same boundaries as `check_storage --fixture msg-sig`: change(2^256 - 1)
        # fills the 28 argument bytes of calldata word 0 that the msg.sig mask clears.
        argv[argv.index('--transactions') + 1] = '16'
        argv.extend(['--change-prefix', *map(str, [0, 1, 2, 3, 4, 10, 17, 999, 1000, (1 << 256) - 1])])
    if fixture == 'YulLeaveSequence':
        # Every `x % 4` arm: the nested block leaves at `x = 0`, the loop at `x = 0..2`, the inner
        # loop at `0..3` and the `0`-return helper at `x = 0`, so a `leave` that does nothing (or
        # that still runs the loop's `post` block) diverges on the first calls.
        argv[argv.index('--transactions') + 1] = '24'
        argv[argv.index('--seed') + 1] = '2490'
        argv.extend(['--change-prefix', *map(str, [0, 1, 2, 3, 4, 5, 6, 7, (1 << 256) - 1])])
    if fixture == 'YulNumericSequence':
        argv = argv[:argv.index('--change-prefix')] + ['--change-prefix', *map(str, [0, 1, 2, 3, 19, 20, 21, 30, 31, 32, 33, 255, 256, (1 << 255) - 1, 1 << 255, (1 << 256) - 2, (1 << 256) - 1])]
    if fixture == 'NamedHelperReturnSequence':
        prefix = argv.index('--change-prefix')
        argv = argv[:prefix] + ['--change-prefix', *map(str, [0, 1, 2, 3, 19, 20, 21, 30, 31, 40, 50, 60, 70, 255, 256, 257, (1 << 160) - 1, 1 << 160, (1 << 160) + 1, (1 << 256) - 1])]
    if fixture in {'VoidHelperGuardSequence', 'ModifierUncheckedCompoundSequence', 'TupleHelperSequence', 'Int256ContractTypeSequence', 'FnPtrStructDeleteModifierSequence', 'OverloadConstErrorCondTupleTloadSequence', 'StructFixedArrayAndFixedReturnSequence', 'MsgDataAndEnumSequence', 'ExpAndBitwiseShiftSequence', 'WhileClzAndStructLocSequence', 'YulBuiltinsAndEncodeSelectorSequence', 'ArrayStringParamsAndContextSequence', 'BytesMemoryAndAbiEncodeCallSequence', 'DynamicBytesAndStringReturnSequence', 'BytesAndStringStorageSequence', 'YulBlockMulmodTstoreSequence', 'MerkleAndNoncesSequence', 'MultiProofMappingKeysVerifiersSequence', 'UdvtParamAssignStructHashSequence', 'StructMappingAndBytes4InterfaceSequence', 'ERC2981HoldersArraysMsgHashSequence', 'StorageStructParamsDequeShortStringsSequence', 'StorageSlotShortStringsTimeSequence', 'EnumerableSetMapSequence', 'CheckpointsAndStructArraysSequence', 'WadExpAndThreeKeyMappingSequence', 'StructHashAndDomainSeparatorSequence', 'AbiDecodeAndVerifierSequence', 'VotesCheckpointsArraysBitMapsSequence', 'PublicGettersAndBuiltinsSequence', 'EcrecoverAuthorizerArraysMapSequence', 'StructParamsAndBalancesSequence', 'PackedStructMappingAndTernaryTupleSequence', 'TimelockAndBytes4CastSequence', 'StringBytesMappingsUriStorageStringsSequence', 'StringsHexArraysBitmapsSequence', 'EcdsaMerkleCheckpointsStorageSlotSequence', 'Create2ClonesMsgDataDequeSequence', 'GovernorSliceProposerDelaySequence', 'AccessManagerTargetRoleSequence'}:
        prefix = argv.index('--change-prefix')
        argv = argv[:prefix] + ['--change-prefix', *map(str, [19, 0, 1, 2, 3, 20, 21, 96, 97, 98, 99999, 100000, (1 << 256) - 1])]
    if fixture == 'PackedStructMappingAndTernaryTupleSequence':
        tx_idx = argv.index('--transactions')
        argv[tx_idx + 1] = '18'
        prefix = argv.index('--change-prefix')
        argv = argv[:prefix] + ['--change-prefix', *map(str, [0, 1, 20, 21])]
    if fixture == 'TimelockAndBytes4CastSequence':
        tx_idx = argv.index('--transactions')
        argv[tx_idx + 1] = '18'
        prefix = argv.index('--change-prefix')
        argv = argv[:prefix] + ['--change-prefix', *map(str, [0, 1, 20, 21, 22])]
    if fixture == 'StringBytesMappingsUriStorageStringsSequence':
        tx_idx = argv.index('--transactions')
        argv[tx_idx + 1] = '18'
        prefix = argv.index('--change-prefix')
        argv = argv[:prefix] + ['--change-prefix', *map(str, [0, 1, 2, 4, 8, 20, 21])]
    if fixture == 'StringsHexArraysBitmapsSequence':
        tx_idx = argv.index('--transactions')
        argv[tx_idx + 1] = '18'
        prefix = argv.index('--change-prefix')
        argv = argv[:prefix] + ['--change-prefix', *map(str, [0, 1, 2, 4, 15, 20, 21])]
    if fixture == 'EcdsaMerkleCheckpointsStorageSlotSequence':
        tx_idx = argv.index('--transactions')
        argv[tx_idx + 1] = '24'
        prefix = argv.index('--change-prefix')
        argv = argv[:prefix] + ['--change-prefix', *map(str, [0, 1, 2, 3, 4, 5, 6, 20])]
    if fixture == 'Create2ClonesMsgDataDequeSequence':
        tx_idx = argv.index('--transactions')
        argv[tx_idx + 1] = '24'
        prefix = argv.index('--change-prefix')
        argv = argv[:prefix] + ['--change-prefix', *map(str, [0, 1, 2, 3, 4, 5, 20])]
    if fixture == 'GovernorSliceProposerDelaySequence':
        tx_idx = argv.index('--transactions')
        argv[tx_idx + 1] = '24'
        prefix = argv.index('--change-prefix')
        argv = argv[:prefix] + ['--change-prefix', *map(str, [0, 1, 2, 3, 4, 5, 6, 20])]
    if fixture == 'AccessManagerTargetRoleSequence':
        tx_idx = argv.index('--transactions')
        argv[tx_idx + 1] = '24'
        prefix = argv.index('--change-prefix')
        argv = argv[:prefix] + ['--change-prefix', *map(str, [0, 1, 2, 3, 4, 5, 6, 20])]
    if fixture == 'UncheckedSequence':
        tx_idx = argv.index('--transactions')
        argv[tx_idx + 1] = '48'
        argv.extend(['--change-prefix', *map(str, [0, 1, 2, 3, 4, 5, 6, 9, 10, 100, 101, 129, 130, 255, 256, 262, 263, (1 << 256) - 1])])
    if fixture == 'TupleSequence':
        tx_idx = argv.index('--transactions')
        argv[tx_idx + 1] = '48'
        argv.extend(['--change-prefix', *map(str, [0, 1, 2, 3, 15, 31, 86399, 86400, 86401, 604799, 604800, 691199])])
    if fixture == 'BytesNamedReturnSliceStructSequence':
        # The byte-buffer calls follow this prefix (`check_stateful`), so the
        # budget covers every slice bound and struct payload.
        tx_idx = argv.index('--transactions')
        argv[tx_idx + 1] = '96'
        argv.extend(['--change-prefix', *map(str, [0, 1, 2, 3, 4, 5, 255, 256, 257, (1 << 256) - 1])])
    if fixture == 'EmptyArrayReturnBytesCalldataSequence':
        prefix = argv.index('--change-prefix')
        argv = argv[:prefix] + ['--change-prefix', *map(str, [0, 1, 2, 3, 16, 17, 18, (1 << 256) - 1])]
    if fixture == 'DynamicMemoryArraySequence':
        from solidity_differential.check_storage import DYNAMIC_MEMORY_ARRAY_PREFIX
        argv[argv.index('--transactions') + 1] = '24'
        argv.extend(['--change-prefix', *map(str, DYNAMIC_MEMORY_ARRAY_PREFIX)])
    if fixture == 'DynamicArrayRootReturnStatelessSequence':
        # Every `x % 5` arm: the unassigned named result (0, 5) and the size.
        argv[argv.index('--transactions') + 1] = '16'
        argv.extend(['--change-prefix', *map(str, [0, 1, 2, 3, 4, 5])])
    if fixture == 'InlineArrayLiteralSequence':
        from solidity_differential.check_storage import INLINE_ARRAY_LITERAL_PREFIX
        argv[argv.index('--transactions') + 1] = '24'
        argv.extend(['--change-prefix', *map(str, INLINE_ARRAY_LITERAL_PREFIX)])
    if fixture in {'SignedCompoundAssignmentSequence', 'SignedStructCompoundSequence'}:
        from solidity_differential.check_storage import SIGNED_COMPOUND_PREFIX, SIGNED_STRUCT_COMPOUND_PREFIX
        argv[argv.index('--transactions') + 1] = '24'
        argv.extend(['--change-prefix', *map(str, SIGNED_COMPOUND_PREFIX if fixture == 'SignedCompoundAssignmentSequence'
                                                   else SIGNED_STRUCT_COMPOUND_PREFIX)])
    if fixture == 'YulMcopySequence':
        # Every copy shape (x % 8 in 0..5) and calls that only store, as
        # `check_storage --fixture yul-mcopy` runs them.
        from solidity_differential.check_storage import YUL_MCOPY_PREFIX
        argv[argv.index('--transactions') + 1] = '24'
        argv.extend(['--change-prefix', *map(str, YUL_MCOPY_PREFIX)])
    if fixture == 'YulBufferMcopySequence':
        from solidity_differential.check_storage import YUL_BUFFER_MCOPY_PREFIX
        argv[argv.index('--transactions') + 1] = '24'
        argv.extend(['--evm-version', 'cancun', '--change-prefix', *map(str, YUL_BUFFER_MCOPY_PREFIX)])
    if fixture == 'SignedMappingValuesSequence':
        from solidity_differential.check_storage import SIGNED_MAPPING_VALUES_PREFIX
        argv[argv.index('--transactions') + 1] = '24'
        argv.extend(['--change-prefix', *map(str, SIGNED_MAPPING_VALUES_PREFIX)])
    if fixture == 'SignedStructMemberReadSequence':
        from solidity_differential.check_storage import SIGNED_STRUCT_MEMBER_READ_PREFIX
        argv[argv.index('--transactions') + 1] = '24'
        argv.extend(['--change-prefix', *map(str, SIGNED_STRUCT_MEMBER_READ_PREFIX)])
    if fixture == 'PackedSignedIntSequence':
        from solidity_differential.check_storage import PACKED_SIGNED_INT_PREFIX
        argv[argv.index('--transactions') + 1] = '24'
        argv.extend(['--change-prefix', *map(str, PACKED_SIGNED_INT_PREFIX)])
    if fixture == 'AbiDecodeEnumStructSequence':
        # The out-of-range enum words of `suite.py`'s `abi-decode-enum-struct` check.
        from solidity_differential.check_storage import ABI_DECODE_ENUM_STRUCT_PREFIX
        argv[argv.index('--transactions') + 1] = '48'
        argv.extend(['--change-prefix', *map(str, ABI_DECODE_ENUM_STRUCT_PREFIX)])
    if fixture == 'EnumFlatStructSequence':
        from solidity_differential.check_storage import ENUM_FLAT_STRUCT_PREFIX
        argv[argv.index('--transactions') + 1] = '64'
        argv.extend(['--change-prefix', *map(str, ENUM_FLAT_STRUCT_PREFIX)])
    if fixture == 'BytesMemberStructSequence':
        from solidity_differential.check_storage import _bytes_member_struct_word
        argv[argv.index('--transactions') + 1] = '8'
        argv[argv.index('--shrink-attempts') + 1] = '200'
        argv.extend(['--change-prefix', *map(str, [
            _bytes_member_struct_word(1, 3 | (5 << 0) | (1 << 14)),
            _bytes_member_struct_word(2, 3 | (11 << 8) | (1 << 16)),
            _bytes_member_struct_word(0, 1 | (2 << 3) | (3 << 5) | (9 << 17) | (1 << 25)),
            _bytes_member_struct_word(3, 3 | (2 << 8) | (1 << 10) | (1 << 21)),
            _bytes_member_struct_word(4, 0),
        ])])
    if fixture == 'FixedMemoryArraySequence':
        from solidity_differential.check_storage import FIXED_MEMORY_ARRAY_PREFIX
        argv[argv.index('--transactions') + 1] = '24'
        argv.extend(['--change-prefix', *map(str, FIXED_MEMORY_ARRAY_PREFIX)])
    if name in SYNTHETIC_MUTANT_FIXTURES:
        # The storage campaign's deterministic boundary words, then random calls.
        from solidity_differential.check_storage import SYNTHETIC_STORAGE_PREFIX
        argv[argv.index('--transactions') + 1] = '32'
        argv.extend(['--change-prefix', *map(str, SYNTHETIC_STORAGE_PREFIX)])
    if name in ROOT_PARAM_MUTANT_FIXTURES:
        # The deterministic root-parameter call list (`check_stateful.ROOT_PARAM_CALLS`)
        # runs first. For StructBytesArrayParamSequence the 200 transactions (the
        # `change`/`fail`/`read` prefix, then call-list position k at transaction
        # k + 3) hold every registered mutant's killing input, deterministically:
        # ...-dynamic-struct-element-base at call 11 (`digestAll`, one element),
        # ...-dynamic-struct-field-signed-tail at call 63 (wrapped `bytes` field
        # offset under `nodeAt`), ...-lowering-dynamic-struct-offset-bound at
        # call 64 (element offset 2^256 - 64 under `countMemory`) and
        # ...-dynamic-struct-tail-bound at call 128 (truncated element head under
        # `digestAll`).
        # Shrinking a longer sequence exceeds MUTANT_BUILD_TIMEOUT.
        argv[argv.index('--transactions') + 1] = '200'
    if name in ('sequence-overloaded-first-candidate', 'import-overloaded-inheritance-override-dedup'):
        argv = [sys.executable, '-m', 'solidity_differential.check_overloaded_roots',
                '--transactions', '36', '--seed', '2449', '--shrink-attempts', '60',
                '--output', str(output)]
    environment = dict(os.environ)
    environment['PYTHONPATH'] = str(directory / 'scripts') + os.pathsep + environment.get('PYTHONPATH', '')
    # Compiles the model against the (possibly mutated) importer, then replays up
    # to --shrink-attempts candidate sequences, each through a fresh `lean --run`.
    result = subprocess.run(argv, cwd=directory, env=environment,
                            text=True, capture_output=True, timeout=MUTANT_BUILD_TIMEOUT)
    output.with_suffix('.log').write_text(result.stdout + result.stderr)
    report_path = output / 'campaign.json'
    if not report_path.exists():
        raise HarnessError(f'{name}: no differential report; tool failure is not mutation detection; see {output.with_suffix(".log")}')
    report = json.loads(report_path.read_text())
    return result.returncode, report


def helper_order_control(directory, name, mutated):
    """A guard mutant must admit exactly the source that the baseline rejects."""
    target = directory / '.lake/helper-order-control'
    target.mkdir(exist_ok=True)
    using_clause = '{ evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }'
    require_located = True
    signature = 'checked(uint256)'
    if name == 'import-yul-result-id-guard':
        diagnostic = 'Yul assigns result, not the return declaration result'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 function h(uint256 n) internal pure returns (uint256 result) {
  result = 7;
  if (n == 0) {
   uint256 result = n;
   assembly { result := xor(n, n) }
  }
  return result;
 }
 function checked(uint256 x) external pure returns (uint256) { return h(x); }
}
''')
    elif name == 'import-solc-viair-guard':
        diagnostic = 'viaIR is not supported for solc 0.8.10+commit.fc410830'
        using_clause = '{ solc := "0.8.10+commit.fc410830", evmVersion := "london", viaIR := true, optimizerRuns := some 1, bytecodeHash := "none" }'
        require_located = False
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.10;
contract C {
 function checked(uint256 x) external pure returns (uint256) { return x; }
}
''')
    elif name == 'import-solc-transient-codegen-guard':
        diagnostic = ('solc 0.8.27+commit.40a35a09 generates no code for transient state variable '
                      'lock (solc 0.8.28 and later do)')
        using_clause = '{ solc := "0.8.27+commit.40a35a09", evmVersion := "cancun", viaIR := false, optimizerRuns := some 800, bytecodeHash := "none" }'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.27;
contract C {
 uint256 transient lock;
 function checked(uint256 x) external pure returns (uint256) { return x; }
}
''')
    elif name == 'import-solc-legacy-require-error-guard':
        diagnostic = ('solc 0.8.26+commit.8a97fa7a compiles require(bool, Error) only via-IR '
                      '(its legacy code generator does not; solc 0.8.27 and later do)')
        using_clause = '{ solc := "0.8.26+commit.8a97fa7a", evmVersion := "cancun", viaIR := false, optimizerRuns := some 200, bytecodeHash := "none" }'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.26;
contract C {
 error TooSmall(uint256 got);
 function checked(uint256 x) external pure returns (uint256) { require(x > 1, TooSmall(x)); return x; }
}
''')
    elif name in ('import-legacy-struct-scalar-member-guard', 'import-legacy-struct-mapping-key-guard', 'import-legacy-struct-public-member-guard', 'import-legacy-struct-write-target-guard'):
        diagnostic = 'Solidity 0.7.6 scalar slice does not support type struct C.S'
        using_clause = '{ solc := "0.7.6+commit.7338295f", evmVersion := "istanbul", viaIR := false, optimizerRuns := none, bytecodeHash := "none" }'
        body = ('struct S { I peer; } S private s; function checked() external view returns (I) { return s.peer; }'
                if name.endswith('scalar-member-guard') else
                'struct S { uint8 a; } mapping(I => S) private m; function checked(I k) external view returns (uint8) { return m[k].a; }'
                if name.endswith('mapping-key-guard') else
                'struct S { uint8 a; } S private s; function checked(uint8 x) external { s.a = x; }'
                if name.endswith('write-target-guard') else 'struct S { uint8 a; I peer; } S public checked;')
        signature = ('checked(I)' if name.endswith('mapping-key-guard') else
                     'checked(uint8)' if name.endswith('write-target-guard') else 'checked()')
        (target / 'Fixture.sol').write_text(f'pragma solidity 0.7.6;\ninterface I {{ function f() external view returns (uint256); }}\ncontract C {{ {body} }}\n')
    elif name in ('import-legacy-asm-yul-fn-guard', 'import-legacy-asm-const-ref-guard', 'import-legacy-asm-opt-keccak-guard'):
        opt = 'some 200' if name == 'import-legacy-asm-opt-keccak-guard' else 'none'
        using_clause = f'{{ solc := "0.7.6+commit.7338295f", evmVersion := "istanbul", viaIR := false, optimizerRuns := {opt}, bytecodeHash := "ipfs" }}'
        if name == 'import-legacy-asm-yul-fn-guard':
            diagnostic = 'Solidity 0.7.6 inline assembly does not support YulFunctionDefinition'
            body = 'function checked(uint256 x) external pure returns (uint256 r) { assembly { function tload(z) -> y { y := add(z, 1) } r := x } }'
        elif name == 'import-legacy-asm-opt-keccak-guard':
            diagnostic = 'Solidity 0.7.6 optimized inline assembly does not support keccak256'
            body = 'function checked(uint256 a) external pure returns (uint256 x, uint256 y) { assembly { let p := mload(0x40) mstore(p, a) mstore(add(p, 0x20), a) x := keccak256(p, 0x40) y := keccak256(p, 0x21) } }'
        else:
            diagnostic = 'Solidity 0.7.6 scalar slice does not support type int256'
            body = 'int256 private constant C_BAD = -1; function checked(uint256) external pure returns (uint256 r) { assembly { r := C_BAD } }'
        (target / 'Fixture.sol').write_text(f'// SPDX-License-Identifier: MIT\npragma solidity 0.7.6;\ncontract C {{ {body} }}\n')
    elif name.startswith('import-legacy-mem-struct-') and name.endswith('-guard'):
        diagnostic = ('Solidity 0.7.6 memory struct delete is outside this slice' if name.endswith('-delete-guard')
                      else 'Solidity 0.7.6 scalar slice does not support type struct C.S')
        using_clause = '{ solc := "0.7.6+commit.7338295f", evmVersion := "istanbul", viaIR := false, optimizerRuns := none, bytecodeHash := "none" }'
        hdr = 'pragma experimental ABIEncoderV2;\n' if '-abi-' in name else 'interface I { function f() external view returns (uint256); }\n'
        body = {'scalar-member': 'struct S { I peer; } function checked() external pure returns (I) { S memory r; return r.peer; }',
                'abi-param': 'struct S { uint8 a; } function checked(S memory r) external pure returns (uint8) { return r.a; }',
                'abi-return': 'struct S { uint8 a; } function checked() external pure returns (S memory) { return S(1); }',
                'delete': 'struct S { uint8 a; } function checked() external pure returns (uint8) { S memory r = S(1); delete r; return r.a; }'
                }[name[len('import-legacy-mem-struct-'):-len('-guard')]]
        signature = 'checked(S)' if name.endswith('-abi-param-guard') else 'checked()'
        (target / 'Fixture.sol').write_text(f'pragma solidity 0.7.6;\n{hdr}contract C {{ {body} }}\n')
    elif name == 'import-solc-uncollected-source-guard':
        # solc takes `u/Uncollected.sol` to the source unit `./Uncollected.sol` (a remapping's
        # result is not normalized) and, with no `--no-import-callback` in 0.8.10, reads it from
        # the working directory; the importer collected the normalized `Uncollected.sol`.
        diagnostic = 'solc loaded uncollected source ./Uncollected.sol'
        using_clause = '{ solc := "0.8.10+commit.fc410830", evmVersion := "london", viaIR := false, optimizerRuns := some 1, bytecodeHash := "none" }'
        require_located = False
        for where in (directory, target):
            (where / 'Uncollected.sol').write_text('''pragma solidity 0.8.10;
library Uncollected { uint256 internal constant UNUSED = 1; }
''')
        (target / 'remappings.txt').write_text('u/=./\n')
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.10;
import "u/Uncollected.sol";
contract C {
 function checked(uint256 x) external pure returns (uint256) { return x; }
}
''')
    elif name == 'import-inheritance-duplicate-storage-guard':
        diagnostic = 'shadowed storage declaration dup is outside this slice'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
abstract contract Base { uint256 private dup; }
contract C is Base {
 uint256 private dup;
 function checked(uint256 x) external returns (uint256) { dup = x; return dup; }
}
''')
    elif name == 'import-modifier-unchecked-sibling-guard':
        diagnostic = 'assignment operand with non-atomic sibling requires explicit evaluation-order support'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 uint256 private v;
 function checked(uint256 x) external returns (uint256) { return (v = x) + v; }
}
''')
    elif name == 'import-assignment-sibling-self-write-guard':
        diagnostic = 'assignment operand with non-atomic sibling requires explicit evaluation-order support'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 function checked(uint256 x) external pure returns (uint256) { uint256 y = 1; require((x = x + y) >= x); return x; }
}
''')
    elif name == 'import-assignment-sibling-comparison-guard':
        diagnostic = 'assignment operand with non-atomic sibling requires explicit evaluation-order support'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 function checked(uint256 x) external pure returns (uint256 z) { uint256 a = x; require(((z = a + 1) >= a) == (z >= 0)); }
}
''')
    elif name == 'import-assignment-sibling-prelude-guard':
        diagnostic = 'assignment operand with non-atomic sibling requires explicit evaluation-order support'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 function checked(uint256 x) external pure returns (uint256 z) { require((z = x + 1) >= (1 / x)); }
}
''')
    elif name == 'import-tuple-helper-duplicate-target-guard':
        diagnostic = 'duplicate or invalid target in tuple assignment'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 function _pair(uint256 y) internal pure returns (uint256, uint256) { return (y, y + 1); }
 function checked(uint256 x) external pure returns (uint256) {
  uint256 a = 0;
  (a, a) = _pair(x);
  return a;
 }
}
''')
    elif name == 'import-fnptr-struct-delete-modifier-opaque-delete-guard':
        diagnostic = 'cannot delete mapping struct with opaque members'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 struct S { uint256 a; int128[] dyn; }
 mapping(uint256 => S) private m;
 function checked(uint256 x) external returns (uint256) {
  delete m[x];
  return m[x].a;
 }
}
''')
    elif name == 'import-empty-array-bytes-calldata-nonempty-body-guard':
        diagnostic = 'an explicit root return is required'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 uint256 private v;
 function checked(uint256 x) external returns (uint256[] memory) {
  v = x;
 }
}
''')
    elif name == 'import-namespaced-struct-array-member-delete-guard':
        diagnostic = 'storage struct member items : struct C.I[] is outside this slice except for .length'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 struct I { uint256 id; string name; }
 struct S { I[] items; uint256 n; }
 function _s() private pure returns (S storage $) { assembly { $.slot := 0x1000 } }
 function checked(uint256 x) external returns (uint256) {
  delete _s().items;
  return x;
 }
}
''')
    elif name == 'import-struct-fixed-array-delete-guard':
        diagnostic = 'cannot delete mapping struct with fixed-array members'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 struct S { uint256 a; uint128[4] arr; }
 mapping(uint256 => S) private m;
 function checked(uint256 x) external returns (uint256) {
  delete m[x];
  return m[x].a;
 }
}
''')
    elif name == 'import-msg-data-and-enum-encoding-cast-guard':
        diagnostic = 'fallible enum conversion in ABI encoding argument is unsupported'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 enum Mode { A, B }
 function checked(uint256 x) external pure returns (bytes32) {
  return keccak256(abi.encode(Mode(x)));
 }
}
''')
    elif name == 'import-exp-and-bitwise-shift-dynamic-exp-guard':
        diagnostic = 'checked exponentiation with dynamic base and exponent is outside this slice'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 function checked(uint256 x) external pure returns (uint256) {
  return x ** x;
 }
}
''')
    elif name == 'import-while-clz-struct-loc-nondecreasing-guard':
        diagnostic = 'while loop update is not a recognized bounded bit-clearing or right-shift step'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 function checked(uint256 x) external pure returns (uint256) {
  uint256 v = x;
  while (v != 0) {
   v += 1;
  }
  return v;
 }
}
''')
    elif name == 'import-yul-builtins-encode-selector-pure-receiver-guard':
        diagnostic = 'selector receiver must be a contract/interface type, this, or a local/parameter'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
interface IERC20 { function transfer(address to, uint256 amount) external returns (bool); }
contract C {
 IERC20 public token;
 function checked(uint256 x) external view returns (bytes32) {
  return keccak256(abi.encodeWithSelector(token.transfer.selector, address(0), x));
 }
}
''')
    elif name == 'import-array-string-params-context-external-balance-guard':
        diagnostic = 'external account balance reads are outside this slice'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 function checked(uint256 x) external view returns (uint256) {
  return address(uint160(x)).balance;
 }
}
''')
    elif name == 'import-bytes-memory-encode-call-param-type-guard':
        diagnostic = 'effectful ABI encoding argument is unsupported'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
interface IBad { function f(uint256 a) external; }
contract C {
 error Bad();
 function _bad(uint256 x) internal pure returns (uint256) {
  if (x == 0) revert Bad();
  return x;
 }
 function checked(uint256 x) external pure returns (bytes32) {
  return keccak256(abi.encodeCall(IBad.f, (_bad(x))));
 }
}
''')
    elif name == 'import-dynamic-bytes-string-return-memret-param-guard':
        diagnostic = 'parameter name _verity_memret_x uses reserved _verity_memret_ prefix'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 function checked(uint256 _verity_memret_x) external pure returns (uint256) {
  return _verity_memret_x;
 }
}
''')
    elif name == 'import-bytes-string-storage-shadowed-read-guard':
        diagnostic = 'shadowed storage declaration dup is outside this slice'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
abstract contract Base { string private dup; }
contract C is Base {
 string private dup;
 function checked(uint256) external view returns (bytes32) {
  return keccak256(bytes(dup));
 }
}
''')
    elif name == 'import-yul-block-mulmod-tstore-narrow-local-guard':
        # A cleaned `address` local read back raw in a later Yul block: solc observes the dirty
        # word, the model the cleaned one, so the read must be rejected.
        diagnostic = 'Yul read of a narrow local assigned a possibly dirty word in Yul is unsupported'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 function checked(uint256 x) external pure returns (uint256 r) {
  address narrow;
  assembly { narrow := x }
  assembly { r := narrow }
 }
}
''')
    elif name == 'import-merkle-and-nonces-unwritten-scratch-guard':
        diagnostic = 'keccak256 requires scratch-space words 0x00..0x3f to be written in the same Yul block'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 function checked(uint256 x) external pure returns (uint256) {
  uint256 out = 0;
  assembly {
   mstore(0x00, x)
   out := keccak256(0x00, 0x40)
  }
  return out;
 }
}
''')
    elif name == 'import-multiproof-verifiers-stateful-array-index-guard':
        diagnostic = 'stateful or assignment array index is unsupported'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 uint256 private s;
 function bump(uint256 x) internal returns (uint256) { s = x + 1; return 0; }
 function checked(uint256 x) external returns (uint256) {
  uint256[] memory a = new uint256[](1);
  return a[bump(x)];
 }
}
''')
    elif name == 'import-udvt-param-struct-hash-mismatched-keccak-guard':
        diagnostic = 'unbound Yul identifier a'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 function checked(uint256 x) external pure returns (bytes32 h) {
  uint256[] memory a = new uint256[](1);
  uint256[] memory b = new uint256[](1);
  a[0] = x;
  b[0] = x;
  assembly ("memory-safe") {
   h := keccak256(add(a, 0x20), mul(mload(b), 0x20))
  }
 }
}
''')
    elif name == 'import-struct-mapping-bytes4-interfaceid-int-const-cmp-guard':
        diagnostic = 'implicit constant conversion to bytes4 is outside this slice'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 function checked(uint256 x) external pure returns (uint256) {
  bytes4 sel = bytes4(uint32(x));
  return (sel ^ 0x01ffc9a7) != bytes4(0) ? 1 : 0;
 }
}
''')
    elif name == 'import-erc2981-holders-arrays-msghash-flat-struct-aliasing-guard':
        diagnostic = 'memory struct local aliasing is outside this slice'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 struct Box { uint128 a; uint128 b; }
 function checked(uint256 x) external pure returns (uint256) {
  Box memory b1 = Box(uint128(x), 2);
  Box memory b2 = Box(3, 4);
  b2 = b1;
  return uint256(b2.a);
 }
}
''')
    elif name == 'import-storage-struct-params-deque-shortstrings-reassigned-storage-param-guard':
        diagnostic = 'reassigned storage struct parameters are outside this slice'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 struct Box { uint128 a; uint128 b; }
 Box private _box;
 function _bad(Box storage b) internal returns (uint256) {
  b = _box;
  return uint256(b.a);
 }
 function checked(uint256) external returns (uint256) {
  return _bad(_box);
 }
}
''')
    elif name == 'import-storage-slot-short-strings-time-bytes-slot-wrapper-guard':
        diagnostic = 'StorageSlot bytes/string wrapper struct must have a single value member'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 struct BadSlot { string value; uint256 extra; }
 string private _s;
 function _slot(string storage store) internal pure returns (BadSlot storage r) {
  assembly ("memory-safe") { r.slot := store.slot }
 }
 function checked(uint256) external view returns (uint256) {
  return bytes(_slot(_s).value).length;
 }
}
''')
    elif name == 'import-enumerable-set-map-storage-arrays-reassigned-param-guard':
        diagnostic = 'cannot delete mapping struct with dynamic-array members'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 struct S { uint256 a; uint256[] dyn; }
 mapping(uint256 => S) private m;
 function checked(uint256 x) external returns (uint256) {
  delete m[x];
  return m[x].a;
 }
}
''')
    elif name == 'import-checkpoints-and-struct-arrays-named-ctor-stateful-guard':
        diagnostic = 'named struct constructor with stateful or assignment argument is outside this slice'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 struct Box { uint128 a; uint128 b; }
 function checked(uint256 x) external pure returns (uint256) {
  Box memory b1 = Box({b: 2, a: uint128(x = x + 1)});
  return uint256(b1.a);
 }
}
''')
    elif name == 'import-wad-exp-and-three-key-mapping-while-neq-zero-low-guard':
        diagnostic = 'binary-search while (low != high) requires low to be zero at loop entry'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 function checked(uint256 target) external pure returns (uint256) {
  uint256 low = 1;
  uint256 high = 16;
  while (low != high) {
   uint256 mid = (low + high) >> 1;
   if (mid > target) {
    high = mid;
   } else {
    low = mid + 1;
   }
  }
  return low;
 }
}
''')
    elif name == 'import-struct-hash-domain-sep-encoding-custom-revert-guard':
        diagnostic = 'effectful ABI encoding argument is unsupported'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 error Bad();
 function _mayRevert(uint256 x) internal pure returns (uint256) {
  if (x == 99) revert Bad();
  return x;
 }
 function checked(uint256 x) external pure returns (uint256) {
  return uint256(keccak256(abi.encode(_mayRevert(x))));
 }
}
''')
    elif name == 'import-encoding-arg-super-revert-guard':
        diagnostic = 'effectful ABI encoding argument is unsupported'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract Root {
 function sep(uint256 x) internal virtual pure returns (uint256) { return x ^ 1; }
}
contract Left is Root {
 error Blocked();
 function sep(uint256 x) internal virtual override pure returns (uint256) {
  if (x == 0) revert Blocked();
  return x;
 }
}
contract Right is Root {
 function sep(uint256 x) internal virtual override pure returns (uint256) {
  return super.sep(x);
 }
}
contract C is Left, Right {
 function sep(uint256 x) internal override(Left, Right) pure returns (uint256) {
  return super.sep(x);
 }
 function checked(uint256 x) external pure returns (uint256) {
  return uint256(keccak256(abi.encodePacked("\\x19\\x01", sep(x))));
 }
}
''')
    elif name == 'import-votes-checkpoints-arrays-bitmaps-reassigned-fnptr-param-guard':
        diagnostic = 'an explicit root return is required'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 struct S { uint256 a; uint256 b; }
 uint256 private v;
 function checked(uint256 x) external returns (S memory) {
  v = x;
 }
}
''')
    elif name == 'import-public-getters-and-builtins-string-helper-always-reverts-guard':
        diagnostic = 'string helper must end with a return statement'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 uint256 private v;
 function _bad(uint256 x) internal returns (string memory) {
  v = x;
 }
 function checked(uint256 x) external returns (uint256) {
  return bytes(_bad(x)).length;
 }
}
''')
    elif name == 'import-ecrecover-authorizer-arrays-map-storage-ptr-statevar-slot-guard':
        diagnostic = 'unbound Yul identifier v.slot'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 struct S { uint256 a; }
 uint256 private v;
 function _ptr() internal view returns (S storage r) {
  assembly { r.slot := v.slot }
 }
 function checked(uint256 x) external view returns (uint256) {
  return _ptr().a + x;
 }
}
''')
    elif name == 'import-struct-params-and-balances-struct-keccak-len-guard':
        diagnostic = 'Yul struct keccak256 byte length 32 does not match struct size 64'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 struct S { uint256 a; uint256 b; }
 function checked(uint256 x) external pure returns (uint256 r) {
  S memory s = S({a: x, b: x + 1});
  assembly {
   r := keccak256(s, 32)
  }
 }
}
''')
    elif name == 'import-packed-struct-mapping-ternary-tuple-member-key-stateful-rhs-guard':
        diagnostic = 'member write key prelude is unsupported'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 struct Box { uint256 low; }
 address public feeRecipient;
 uint256 private nonce;
 mapping(address => Box) private boxes;
 function _bump() internal returns (uint256) { nonce += 1; return nonce; }
 function checked(uint256) external returns (uint256) {
  boxes[feeRecipient].low = _bump();
  return boxes[feeRecipient].low;
 }
}
''')
    elif name == 'import-timelock-and-bytes4-cast-encode-stateful-bytes-guard':
        diagnostic = 'effectful ABI encoding argument is unsupported'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 uint256 private nonce;
 function _nextBytes() internal returns (bytes memory) {
  nonce += 1;
  return abi.encode(nonce);
 }
 function checked(uint256 x) external returns (uint256) {
  return uint256(keccak256(abi.encode(x, _nextBytes())));
 }
}
''')
    elif name in ('import-narrow-copy-v1-helper-guard', 'import-narrow-copy-v1-return-guard'):
        # Legacy ABI coder v1 copies `[1, 256]` raw (`return xs` gives `[1, 256]`), so the
        # v2 cleanup the model applies would be wrong.
        diagnostic = 'narrow calldata array copied to memory under ABI coder v1 is outside this slice'
        using_clause = '{ evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }'
        signature = 'checked(«uint8[]»)'
        body = ('return h(xs);' if name == 'import-narrow-copy-v1-helper-guard' else 'return xs;')
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
pragma abicoder v1;
contract C {
 function h(uint8[] memory a) internal pure returns (uint8[] memory) { return a; }
 function checked(uint8[] calldata xs) external pure returns (uint8[] memory) { ''' + body + ''' }
}
''')
    elif name == 'import-copy-order-struct-conditional-guard':
        diagnostic = 'struct conditional with a reference branch beside a target key prelude is unsupported'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 struct Pair { uint256 a; uint256 b; }
 mapping(uint256 => Pair) private held;
 bool private flag;
 function flip(uint256 v) internal returns (uint256) { flag = !flag; return v; }
 function checked(uint256 x) external returns (uint256) {
  held[flip(x)] = flag ? held[0] : held[1];
  return held[x].a;
 }
}
''')
    elif name == 'import-modifier-placeholder-parameter-write-guard':
        diagnostic = 'assigning parameter x of a function whose modifier has _; in a branch or repeated is outside this slice'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 uint256 private total;
 modifier twice() { _; _; }
 function checked(uint256 x) external twice returns (uint256) { x += 1; total += x; return x; }
}
''')
    elif name == 'import-modifier-placeholder-assembly-guard':
        diagnostic = 'inline assembly in a function whose modifier has _; in a branch or repeated is outside this slice'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 uint256 private total;
 modifier twice() { _; _; }
 function checked(uint256 x) external twice returns (uint256 r) { total += x; assembly { r := add(x, 1) } }
}
''')
    elif name == 'import-copy-order-reverting-source-guard':
        diagnostic = 'keyed storage bytes/string source beside a target key prelude is unsupported'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 mapping(uint256 => string) private labels;
 function checked(uint256 x) external returns (uint256) {
  labels[x - 1] = labels[10 / x];
  return bytes(labels[x - 1]).length;
 }
}
''')
    elif name == 'import-encoding-order-storage-conditional-guard':
        diagnostic = 'storage bytes/string encoding argument before a sibling that can revert or write is unsupported'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 bytes private a;
 bytes private b;
 bool private flag;
 function checked(uint256 x) external view returns (uint256) {
  return bytes.concat(flag ? a : b, abi.encodePacked(10 / x)).length;
 }
}
''')
    elif name == 'import-encoding-order-calldata-array-guard':
        diagnostic = 'calldata array or struct ABI encoding argument beside a storage bytes/string argument is unsupported'
        signature = 'checked(«uint8[]»)'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 string private label;
 function checked(uint8[] calldata xs) external view returns (bytes32) {
  return keccak256(abi.encode(xs, label));
 }
}
''')
    elif name == 'import-copy-order-storage-bytes-source-guard':
        diagnostic = 'keyed storage bytes/string source beside a target key prelude is unsupported'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 uint256 private stamp;
 mapping(uint256 => string) private labels;
 function bump(uint256 v) internal returns (uint256) { stamp += 1; return v; }
 function checked(uint256 x) external returns (uint256) {
  labels[bump(x)] = labels[stamp];
  return bytes(labels[x]).length;
 }
}
''')
    elif name == 'import-string-bytes-mappings-uri-storage-strings-mapping-write-stateful-rhs-guard':
        diagnostic = 'mapping bytes/string write key prelude with stateful RHS is unsupported'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 uint256 private nonce;
 mapping(uint256 => string) private uris;
 function _nextStr() internal returns (string memory) {
  nonce += 1;
  return "item";
 }
 function checked(uint256 x) external returns (uint256) {
  uris[nonce] = _nextStr();
  return bytes(uris[x]).length;
 }
}
''')
    elif name == 'import-strings-hex-arrays-bitmaps-stateful-fixed-bytes-index-guard':
        diagnostic = 'stateful or assignment fixed-bytes index is unsupported'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 bytes16 private constant HEX_DIGITS = "0123456789abcdef";
 function checked(uint256 x) external pure returns (uint256) {
  uint256 y = x;
  return uint256(uint8(HEX_DIGITS[y = 1]));
 }
}
''')
    elif name == 'import-ecdsa-merkle-checkpoints-storage-slot-unaligned-byte-mload-guard':
        diagnostic = 'unsupported Yul builtin mload'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 function checked(uint256 x) external pure returns (uint256 r) {
  bytes memory sig = abi.encode(x);
  assembly {
   r := mload(add(sig, 0x10))
  }
 }
}
''')
    elif name == 'import-create2-clones-msgdata-deque-nonempty-pop-loop-body-guard':
        diagnostic = 'deque pop while loop body must be empty'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
library DoubleEndedQueue {
 error QueueEmpty();
 struct Bytes32Deque {
  uint128 _begin;
  uint128 _end;
  mapping(uint128 index => bytes32) _data;
 }
 function popFront(Bytes32Deque storage deque) internal returns (bytes32 value) {
  unchecked {
   uint128 frontIndex = deque._begin;
   if (frontIndex == deque._end) revert QueueEmpty();
   value = deque._data[frontIndex];
   delete deque._data[frontIndex];
   deque._begin = frontIndex + 1;
  }
 }
}
contract C {
 using DoubleEndedQueue for DoubleEndedQueue.Bytes32Deque;
 DoubleEndedQueue.Bytes32Deque private _q;
 function checked(uint256 x) external returns (uint256) {
  uint256 steps = 0;
   while (_q.popFront() != bytes32(x)) {
    steps += 1;
   }
   return steps;
  }
 }
''')
    elif name == 'import-governor-slice-proposer-delay-unaligned-tail-offset-guard':
        diagnostic = 'unsupported Yul builtin mload'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 function checked(uint256 x) external pure returns (uint256 r) {
  bytes memory buf = abi.encode(x, x);
  uint256 len = buf.length;
  assembly {
   r := mload(add(buf, sub(len, 33)))
  }
 }
}
''')
    elif name == 'import-event-scratch-competing-guard':
        # Two event arguments that can revert differently: via-IR and legacy codegen
        # evaluate event arguments in different orders.
        diagnostic = 'event arguments with competing revert paths require explicit evaluation-order support'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 struct S { mapping(uint256 => uint256) inner; uint256 total; }
 mapping(uint256 => S) m;
 event E(uint256 a, uint256 indexed b);
 function checked(uint256 x) external {
  uint256[3] memory arr = [uint256(1), 2, 3];
  emit E(arr[x], m[arr[x]].inner[x]);
 }
}
''')
    elif name == 'import-string-event-data-before-indexed-guard':
        # solc evaluates event arguments left to right; the importer lowers topics first.
        diagnostic = 'event data arguments before an indexed argument must be variables or literals'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 event Before(string note, uint256 indexed value);
 function tag(uint256 n) internal pure returns (string memory) { require(n != 7, "seven"); return "t"; }
 function checked(uint256 n) external { emit Before(tag(n), n); }
}
''')
    elif name == 'import-abi-encode-string-helper-calldata-guard':
        diagnostic = 'calldata ABI encoding argument beside a reverting helper is unsupported'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 error EmptyName();
 string private label;
 function _name() internal view returns (string memory) {
  if (bytes(label).length == 0) revert EmptyName();
  return label;
 }
 function checked(uint256) external view returns (uint256) {
  return uint256(keccak256(abi.encode(msg.data, _name())));
 }
}
''')
    elif name == 'import-abi-encode-string-helper-concat-guard':
        diagnostic = 'reverting concat ABI encoding argument beside other arguments is unsupported'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 error EmptyName();
 string private label;
 function _name() internal view returns (string memory) {
  if (bytes(label).length == 0) revert EmptyName();
  return label;
 }
 function checked(uint256 x) external view returns (uint256) {
  return uint256(keccak256(abi.encode(x, string.concat(_name(), _name()))));
 }
}
''')
    elif name == 'import-abi-encode-string-helper-event-literal-guard':
        diagnostic = 'string literal event data argument for a bytes1 parameter is unsupported'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 event Tagged(bytes1 fields, string note);
 function checked(uint256 x) external returns (uint256) {
  emit Tagged(hex"0f", "note");
  return x;
 }
}
''')
    elif name == 'import-abi-encode-string-helper-storage-guard':
        diagnostic = 'storage ABI encoding argument beside a reverting helper is unsupported'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 error EmptyName();
 string private label;
 function _name() internal view returns (string memory) {
  if (bytes(label).length == 0) revert EmptyName();
  return label;
 }
 function checked(uint256 x) external view returns (uint256) {
  return uint256(keccak256(abi.encode(label, x, _name())));
 }
}
''')
    elif name == 'import-assignment-argument-concat-guard':
        diagnostic = 'effectful ABI encoding argument is unsupported'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 uint256 n;
 uint256 other;
 function checked(uint256) external returns (uint256) {
  return uint256(keccak256(bytes.concat(abi.encode(n++), abi.encode(n))));
 }
}
''')
    elif name == 'import-assignment-argument-hash-guard':
        diagnostic = 'effectful ABI encoding argument is unsupported'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 uint256 n;
 uint256 other;
 function checked(uint256) external returns (uint256) {
  return uint256(keccak256(abi.encode("ab", n, keccak256(abi.encode(n++)))));
 }
}
''')
    elif name == 'import-named-arguments-order-guard':
        diagnostic = 'named call arguments are outside this slice'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 function diff(uint256 a, uint256 b) internal pure returns (uint256) { return a - b; }
 function checked(uint256 x) external pure returns (uint256) { return diff({b: 1 / x, a: x - 1}); }
}
''')
    elif name == 'import-storage-pointer-mapping-helper-value-guard':
        # A string-valued mapping state variable as a helper argument stays rejected.
        diagnostic = 'only one-key struct or scalar mapping storage arguments are supported'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 mapping(uint256 => string) internal names;
 function len(mapping(uint256 => string) storage m, uint256 k) internal view returns (uint256) {
  return bytes(m[k]).length;
 }
 function checked(uint256 x) external view returns (uint256) {
  return len(names, x);
 }
}
''')
    elif name == 'import-scalar-mapping-helper-nested-guard':
        # A two-key scalar mapping state variable as a helper argument stays rejected.
        diagnostic = 'only one-key struct or scalar mapping storage arguments are supported'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 mapping(uint256 => mapping(uint256 => uint256)) internal grid;
 function get(mapping(uint256 => mapping(uint256 => uint256)) storage m, uint256 k) internal view returns (uint256) {
  return m[k][k];
 }
 function checked(uint256 x) external view returns (uint256) {
  return get(grid, x);
 }
}
''')
    elif name == 'import-struct-fixed-array-elem-storage-guard':
        diagnostic = 'storage pointer to a struct fixed storage array element is outside this slice'
        (target / 'Fixture.sol').write_text('pragma solidity 0.8.34;\ncontract C { struct S { uint32 a; } S[3] private a; function checked(uint256 x) external returns (uint256) { S storage p = a[x % 3]; p.a = 1; return p.a; } }\n')
    elif name == 'import-struct-fixed-array-member-kind-guard':
        diagnostic = 'unsupported fixed storage array struct element: struct C.S[3]'
        (target / 'Fixture.sol').write_text('pragma solidity 0.8.34;\ncontract C { struct I { uint64 x; } struct S { I i; uint32 a; } S[3] private a; function checked(uint256 x) external view returns (uint256) { return a[x % 3].a; } }\n')
    elif name == 'import-storage-pointer-mapping-helper-yul-slot-guard':
        # The helper's `m.slot` must not resolve to the caller's storage local `m`.
        diagnostic = 'unbound Yul identifier m.slot'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
struct E { address owner; uint256 v; }
library L {
 function at(mapping(uint256 => E) storage m, uint256 k) internal pure returns (E storage r) {
  assembly { r.slot := add(m.slot, k) }
 }
}
contract C {
 using L for mapping(uint256 => E);
 mapping(uint256 => E) internal es;
 uint256 internal stamp;
 function slotOf(uint256 s) internal pure returns (E storage r) {
  assembly { r.slot := s }
 }
 function checked(uint256 x) external returns (uint256) {
  E storage m = slotOf(x);
  stamp = m.v;
  return es.at(x).v;
 }
}
''')
    elif name == 'import-access-manager-target-role-narrow-bytes-event-guard':
        diagnostic = 'event direct parameter type differs from its declaration'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 event E(bytes4 sel);
 function checked(bytes1 x) external returns (uint256) {
  emit E(bytes4(x));
  return uint256(uint8(x));
 }
}
''')
    elif name == 'import-struct-array-return-delete-guard':
        diagnostic = ('delete of an element of a memory struct array whose struct has string or bytes '
                      'members is outside this slice')
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 struct N { address a; string t; }
 function checked(uint256 x) external pure returns (uint256) {
  N[] memory r = new N[](1);
  delete r[0];
  return r.length + x;
 }
}
''')
    elif name == 'import-struct-array-return-stateful-source-guard':
        diagnostic = 'stateful or assignment storage struct source is unsupported'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 struct N { address a; string t; }
 mapping(uint256 => N) internal ns;
 uint256 internal counter;
 function bump() internal returns (uint256) { counter += 1; return counter; }
 function checked(uint256 x) external returns (uint256) {
  N[] memory r = new N[](1);
  r[0] = ns[bump()];
  return r.length + x;
 }
}
''')
    elif name == 'import-struct-array-return-new-only-guard':
        diagnostic = ('a memory struct array whose struct has string or bytes members must be '
                      'new S[](length) or a local or named result of that array type')
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 struct N { address a; string t; }
 function make(uint256 n) internal pure returns (N[] memory r) { r = new N[](n); }
 function checked(uint256 x) external pure returns (uint256) {
  N[] memory r = make(x);
  return r.length;
 }
}
''')
    elif name == 'import-struct-array-return-member-kind-guard':
        diagnostic = 'unsupported named root return type struct C.N[]'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 struct N { int64 v; string t; }
 mapping(uint256 => N) internal ns;
 function checked(uint256 x) external view returns (N[] memory r) {
  r = new N[](1);
  r[0] = ns[x];
 }
}
''')
    elif name == 'import-payable-root-self-delegatecall-guard':
        diagnostic = 'payable self-delegatecall is outside this slice'
        signature = 'checked(bytes[])'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 function checked(bytes[] calldata data) external payable returns (uint256 executed) {
  for (uint256 i = 0; i < data.length; i++) {
   (bool success, bytes memory result) = address(this).delegatecall(data[i]);
   if (!success) {
    assembly {
     revert(add(result, 0x20), mload(result))
    }
   }
   executed += 1;
  }
 }
}
''')
    elif name == 'import-root-loop-jump-predeclared-break-guard':
        diagnostic = 'a for loop over a pre-declared counter must not break'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 uint256 private hits;
 function checked(uint256 n) external returns (uint256) {
  uint256 i;
  for (i = 0; i < n; ++i) {
   if (i == 2) break;
  }
  hits = i;
  return hits;
 }
}
''')
    elif name in {'import-interval-search-unguarded-guard', 'import-interval-search-unchecked-mid-guard', 'import-interval-search-low-mid-guard'}:
        diagnostic = 'a while (true) loop must end with `if (v == 0) break;`'
        bodies = {
            'import-interval-search-unguarded-guard': 'uint8 lo; uint8 hi = uint8(x); uint8 m; while (true) { m = (lo + hi) / 2; if (m == uint8(x)) break; if (m > uint8(x)) hi = m - 1; else lo = m + 1; } return m;',
            'import-interval-search-unchecked-mid-guard': 'uint8 lo; uint8 hi = uint8(x); uint8 m; while (true) { if (lo > hi) break; unchecked { m = (lo + hi) / 2; } if (m == uint8(x)) break; if (m > uint8(x)) hi = m - 1; else lo = m + 1; } return m;',
            'import-interval-search-low-mid-guard': 'uint8 lo; uint8 hi = uint8(x); uint8 m; while (true) { if (lo >= hi) break; m = (lo + hi) / 2; if (m == uint8(x)) break; if (m > uint8(x)) hi = m; else lo = m; } return m;',
        }
        (target / 'Fixture.sol').write_text(f'pragma solidity 0.8.34;\ncontract C {{ function checked(uint256 x) external pure returns (uint256) {{ {bodies[name]} }} }}\n')
    elif name == 'import-interface-string-return-view-guard':
        diagnostic = 'external contract calls are outside this slice'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
interface IMutator { function rename() external returns (string memory); }
contract C {
 address private source;
 string private label;
 function checked(uint256 x) external returns (uint256) {
  label = string.concat("x", IMutator(source).rename());
  return x;
 }
}
''')
    elif name == 'import-value-call-options-named-guard':
        diagnostic = 'named call arguments are outside this slice'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
interface IVault { function put(uint256 a, uint256 b, uint256 c) external payable; }
contract C {
 address private vault;
 function checked(uint256 x) external {
  IVault(vault).put{value: 1}({c: x + 1, a: x + 2, b: 3});
 }
}
''')
    elif name == 'import-value-call-options-option-guard':
        diagnostic = 'external call options other than a single `value` are outside this slice'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
interface IVault { function put(uint256 a) external payable; }
contract C {
 address private vault;
 function checked(uint256 x) external {
  IVault(vault).put{value: 1, gas: 50000}(x);
 }
}
''')
    elif name == 'import-value-call-options-event-builtin-guard':
        diagnostic = 'event arguments currently require total scalar expressions'
        signature = 'checked(uint256,bytes)'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 event E(uint256 a, uint256 b);
 uint256 private counter;
 function bump(bytes calldata d) internal returns (uint256) {
  counter += d.length;
  return counter;
 }
 function checked(uint256 x, bytes calldata d) external {
  emit E(bump(d), x);
 }
}
''')
    elif name == 'import-bool-bytes-call-named-guard':
        diagnostic = 'named arguments in typed external (scalar, bytes memory) call are outside this slice'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
interface IRelay {
 function relay(uint256 a, uint256 b) external payable returns (bool success, bytes memory returnData);
}
contract C {
 address private hop;
 function checked(uint256 x) external returns (uint256) {
  (bool ok, bytes memory data) = IRelay(hop).relay{value: 1}({b: x + 1, a: x + 2});
  ok;
  return data.length;
 }
}
''')
    elif name == 'import-bool-bytes-call-operand-guard':
        diagnostic = 'effectful operands in a typed external (bool, bytes memory) call are outside this slice'
        signature = 'checked(address,bytes)'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
interface IRelay {
 function relay(address target, bytes calldata callData)
  external payable returns (bool success, bytes memory returnData);
}
contract C {
 uint256 private counter;
 function bump() internal returns (uint256) { counter += 1; return counter; }
 function checked(address relay, bytes calldata callData) external returns (uint256) {
  (bool ok, bytes memory data) = IRelay(relay).relay(address(uint160(bump())), callData);
  ok;
  return data.length;
 }
}
''')
    elif name == 'import-batch-calldata-array-storage-sibling-guard':
        diagnostic = 'storage ABI encoding argument beside a calldata bytes[] argument is unsupported'
        signature = 'checked(bytes[])'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 string private label;
 function checked(bytes[] calldata payloads) external view returns (bytes32) {
  return keccak256(abi.encode(payloads, label));
 }
}
''')
    elif name == 'import-batch-calldata-array-calldata-bound-guard':
        diagnostic = 'a for loop condition must be counter < bound'
        signature = 'checked(uint256[],uint256[])'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 function checked(uint256[] memory a, uint256[] memory b) external pure returns (uint256 n) {
  for (uint256 i = 0; i < a.length && i < b.length; ++i) {
   n += a[i] + b[i];
  }
 }
}
''')
    elif name == 'import-batch-calldata-array-event-effect-guard':
        diagnostic = 'effectful ABI encoding argument is unsupported'
        signature = 'checked(bytes[],uint256)'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 event E(uint256 indexed index, uint256 count, bytes data);
 uint256 private counter;
 function bump() internal returns (uint256) {
  counter += 1;
  return counter;
 }
 function checked(bytes[] calldata payloads, uint256 i) external {
  emit E(i, bump(), payloads[i]);
 }
}
''')
    elif name.startswith('import-struct-array-bytes-arg-') and name.endswith('-guard'):
        prelude = '''pragma solidity 0.8.34;
struct Entry {
 address account;
 uint96 amount;
 bytes data;
}
struct Batch {
 uint256 nonce;
 Entry[] entries;
}
'''
        signature = 'checked(Batch)'
        if name.endswith('-index-guard'):
            diagnostic = 'indexing an array of structs with bytes members inside a struct is outside this slice'
            body = '''contract C {
 function checked(Batch calldata batch) external pure returns (uint256) {
  return batch.entries[0].amount;
 }
}
'''
        elif name.endswith('-memory-param-guard'):
            diagnostic = 'memory struct parameters with arrays of structs with bytes members are outside this slice'
            body = '''contract C {
 function checked(Batch memory batch) external pure returns (uint256) {
  return batch.nonce;
 }
}
'''
        elif name.endswith('-storage-sibling-guard'):
            # A calldata array beside a storage `string` is rejected earlier (the storage read and the
            # element checks have no common order); the memory array is the shape only this guard stops.
            diagnostic = 'storage ABI encoding argument beside an array of structs with bytes members is unsupported'
            body = '''contract C {
 string private label;
 function checked(bytes memory payload) external view returns (bytes memory) {
  Batch memory batch = abi.decode(payload, (Batch));
  return abi.encode(batch.entries, label);
 }
}
'''
            signature = 'checked(bytes)'
        elif name.endswith('-sibling-guard'):
            # `abi.encode` rejects a state-changing sibling beside any dynamic argument already, and a
            # state-changing helper beside a calldata array is rejected as a reverting helper; a typed
            # external call orders its arguments and admits an increment, so there this guard is the only one.
            diagnostic = 'state-changing ABI encoding argument beside an array of structs with bytes members is unsupported'
            body = '''interface ISink {
 function take(Entry[] calldata entries, uint256 extra) external;
}
contract C {
 ISink private sink;
 uint256 private counter;
 function checked(Batch calldata batch) external {
  sink.take(batch.entries, counter++);
 }
}
'''
        elif name.endswith('-memory-write-guard'):
            diagnostic = 'memory array of structs with bytes members ABI encoding argument before a memory-writing sibling is unsupported'
            body = '''contract C {
 function touch(Batch memory batch) internal pure returns (uint256) {
  batch.nonce += 1;
  return batch.nonce;
 }
 function checked(bytes memory payload) external pure returns (bytes memory) {
  Batch memory batch = abi.decode(payload, (Batch));
  return abi.encode(batch.entries, touch(batch));
 }
}
'''
            signature = 'checked(bytes)'
        elif name.endswith('-string-guard'):
            diagnostic = 'string fields in arrays of structs inside a struct are unsupported'
            body = '''struct Named {
 address account;
 string label;
}
struct Roster {
 uint256 nonce;
 Named[] names;
}
contract C {
 function checked(Roster calldata roster) external pure returns (bytes memory) {
  return abi.encode(roster.names);
 }
}
'''
            signature = 'checked(Roster)'
        else:
            diagnostic = 'memory copies of structs with arrays of structs with bytes members are outside this slice'
            body = '''contract C {
 function copy(Batch memory batch) internal pure returns (uint256) {
  return batch.nonce;
 }
 function checked(Batch calldata batch) external pure returns (uint256) {
  return copy(batch);
 }
}
'''
        (target / 'Fixture.sol').write_text(prelude + body)
    elif name == 'import-calldata-slice-selector-arg-unordered-guard':
        diagnostic = 'effectful ABI encoding argument is unsupported'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 function checked(uint256 start) external pure returns (bytes memory) {
  return abi.encodePacked(bytes4(msg.data[start:]));
 }
}
''')
    elif name == 'import-while-prefix-exit-guard':
        diagnostic = 'a while loop variable may only be updated in the final loop statement'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 function checked(uint256 x) external pure returns (uint256) {
  uint256 v = x;
  while (v != 0) {
   if (v == 3) {
    v = 0;
   }
   v >>= 1;
  }
  return v;
 }
}
''')
    elif name == 'import-yul-array-length-shrink-bound-guard':
        diagnostic = 'Yul memory array length mstore requires a length provably at most the allocated array length'
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
contract C {
 function checked(uint256 n) external pure returns (uint256[] memory xs) {
  xs = new uint256[](3);
  assembly { mstore(xs, n) }
 }
}
''')
    elif name.startswith('import-storage-text-struct-'):
        diagnostic, body = {
            'import-storage-text-struct-tuple-guard': (
                'a storage struct with bytes members as a component of a returned tuple is outside this slice',
                '(S memory s, uint256 q) = two(x); return s.data.length + q;'),
            'import-storage-text-struct-assembly-guard': (
                'inline assembly in a closure that uses a bytes-member memory struct is outside this slice',
                'S memory s = one; uint256 y; assembly { y := x } return s.data.length + y;'),
        }[name]
        (target / 'Fixture.sol').write_text(
            'pragma solidity 0.8.34;\ncontract C {\n struct S { address who; bytes data; }\n S one;\n'
            ' function two(uint256 n) internal view returns (S memory, uint256) { return (one, 1 / n); }\n'
            f' function checked(uint256 x) external returns (uint256) {{ {body} }}\n}}\n')
    elif name.startswith('import-yul-scratch-calldatacopy-'):
        signature = 'checked(bytes,bytes)'
        diagnostic, body = {
            'import-yul-scratch-calldatacopy-param-guard': ("Yul scratch calldatacopy length must match the copied calldata parameter's .length", 'calldatacopy(p, a.offset, b.length) h := keccak256(p, a.length)'),
            'import-yul-scratch-calldatacopy-slice-guard': ('Yul scratch keccak256 dynamic slice at offset 0 was not copied from matching calldata above mload(0x40)', 'h := keccak256(p, a.length)'),
            'import-yul-scratch-calldatacopy-bound-guard': ('Yul scratch calldatacopy offset 4097 exceeds static bound 4096', 'calldatacopy(add(p, 4097), a.offset, a.length) h := keccak256(add(p, 4097), a.length)'),
        }[name]
        (target / 'Fixture.sol').write_text(
            'pragma solidity 0.8.34;\ncontract C { function checked(bytes calldata a, bytes calldata b) '
            f'external pure returns (bytes32 h) {{ assembly {{ let p := mload(64) {body} }} }} }}\n')
    else:
        argument = name.endswith('argument-guard')
        expression = 'bump().add(bump())' if argument else 'bump() | bump()'
        diagnostic = ('stateful helper call arguments require explicit evaluation-order support'
                      if argument else 'stateful helper operands require explicit evaluation-order support')
        (target / 'Fixture.sol').write_text('''pragma solidity 0.8.34;
library L {
 function add(uint256 a, uint256 b) internal pure returns (uint256) { return a + b; }
}
contract C {
 using L for uint256;
 uint256 value;
 function bump() internal returns (uint256) { value = value + 1; return value; }
 function checked(uint256) external returns (uint256) { return ''' + expression + '''; }
}
''')
    driver = target / 'Check.lean'
    driver.write_text(f'''import Compiler.SolidityImport.Import
solidity_import tested from "{target}" entry "Fixture.sol"
  using {using_clause}
  contract C
  function {signature}
''')
    artifact = target / ('mutated.olean' if mutated else 'baseline.olean')
    result = subprocess.run(['lake', 'env', 'lean', str(driver), '-o', str(artifact)],
                            cwd=directory, text=True, capture_output=True, timeout=120)
    log = result.stdout + result.stderr
    log_path = target / ('mutated.log' if mutated else 'baseline.log')
    log_path.write_text(log)
    if mutated:
        if result.returncode or not artifact.exists():
            raise HarnessError(f'{name}: removed guard did not admit the exact negative control; see {log_path}')
    elif (result.returncode == 0 or artifact.exists() or diagnostic not in log
          or (require_located and not re.search(r'Fixture\.sol:\d+:\d+:', log))):
        raise HarnessError(f'{name}: baseline did not precisely reject the order control; see {log_path}')
    return diagnostic, str(log_path)


def mutation_source(directory, name):
    return directory / ('Compiler/SolidityImport/SequenceRunner.lean' if name.startswith(('observe-event-', 'sequence-overloaded-', 'raw-fallback-'))
                                  else 'Compiler/SolidityImport/Transactions.lean' if name == 'payable-dispatch-credit-dropped'
                                  else 'Compiler/SolidityImport/TransactionAccess.lean' if name == 'payable-dispatch-rollback-keeps-credit'
                                  else 'Compiler/SolidityImport/SequenceRunner.lean' if name.startswith('payable-dispatch-')
                                  else 'Compiler/SolidityImport/Quote.lean' if name == 'import-modulo-quote'
                                  else 'Compiler/SolidityImport/AbiLowering.lean' if name == 'import-empty-array-bytes-calldata-tail-bound'
                                  else 'Compiler/SolidityImport/AbiLowering.lean' if name.startswith(('import-narrow-copy-clean-', 'import-abi-scalar-validation-'))
                                  else 'Compiler/SolidityImport/AbiLowering.lean' if name == 'import-struct-array-memory-copy-shared-element'
                                  else 'Compiler/SolidityImport/AbiRootLowering.lean' if name == 'import-struct-array-memory-copy-payload-bound'
                                  else 'Compiler/SolidityImport/AbiRootLowering.lean' if name.startswith('import-root-param-lowering-')
                                  else 'Verity/Core/Model/Denote.lean' if name.startswith('denote-')
                                  else 'Compiler/SolidityImport/StorageLayout.lean' if name in ('import-namespaced-opaque-slot',
                                                                                                'import-namespaced-struct-array-member-zero-slots',
                                                                                                'import-namespaced-struct-array-member-two-slots',
                                                                                                'import-namespaced-struct-array-member-neighbour-shift',
                                                                                                'import-namespaced-struct-array-member-dimension-count',
                                                                                                'import-raw-fixed-array-words',
                                                                                                'import-synthetic-gap-footprint',
                                                                                                'import-struct-string-copy-tail-cleanup')
                                  else 'Compiler/SolidityImport/ExprHelpers.lean' if name in ('import-encoding-arg-super-revert-guard',
                                                                                              'import-yul-block-mulmod-tstore-narrow-local-guard',
                                                                                              'import-struct-array-bytes-arg-copy-guard')
                                  else 'Compiler/SolidityImport/AbiMemoryDecode.lean' if name in ('import-struct-array-bytes-arg-memory-offset-bound',
                                                                                                  'import-struct-array-bytes-arg-memory-head-fit')
                                  else 'Compiler/SolidityImport/AbiSchema.lean' if name == 'import-struct-array-bytes-arg-string-guard'
                                  else 'Compiler/SolidityImport/Lowering/EvalOrderHazards.lean' if name in ('import-helper-effect-classifier',
                                                                                                             'import-assignment-sibling-self-write-guard',
                                                                                                             'import-assignment-sibling-comparison-guard',
                                                                                                             'import-assignment-sibling-prelude-guard')
                                  else 'Compiler/SolidityImport/YulBufferMcopy.lean' if name.startswith('import-yul-buffer-mcopy-')
                                  else 'Compiler/SolidityImport/Lowering/ArrayLengthShrink.lean' if name == 'import-yul-array-length-shrink-bound-guard'
                                  else 'Compiler/SolidityImport/Legacy.lean' if name.startswith(('import-legacy-struct-', 'import-legacy-asm-', 'import-legacy-mem-struct-'))
                                  else 'Compiler/SolidityImport/Import.lean')

def preflight_mutation_anchors(directory, selected=None):
    """Reject stale/ambiguous mutations before expensive positive controls."""
    for name in selected or MUTANTS:
        before, _ = MUTANTS[name]
        source = mutation_source(directory, name)
        if source.read_text().count(before) != 1:
            raise HarnessError(f'{name}: mutation anchor must occur exactly once in {source}')


def mutation_campaign(output, selected=None):
    preflight_mutation_anchors(Path.cwd(), selected)
    output = Path(output).resolve()
    output.mkdir(parents=True, exist_ok=True)
    reports = []
    for name in selected or MUTANTS:
        before, after = MUTANTS[name]
        directory = output / name
        snapshot(directory)
        try:
            baseline_code, baseline = run(directory, directory / '.lake/baseline', name)
            if baseline_code or not baseline['transactions'] or baseline['divergences']:
                raise HarnessError(f'{name}: unmodified positive control failed')
            order_guard = name in {'import-helper-effect-binary-guard',
                                  'import-storage-pointer-mapping-helper-value-guard',
                                  'import-scalar-mapping-helper-nested-guard',
                                  'import-storage-pointer-mapping-helper-yul-slot-guard',
                                  'import-helper-effect-argument-guard',
                                  'import-helper-effect-classifier',
                                  'import-yul-result-id-guard',
                                  'import-solc-viair-guard',
                                  'import-solc-transient-codegen-guard',
                                  'import-solc-legacy-require-error-guard',
                                  'import-legacy-struct-scalar-member-guard',
                                  'import-legacy-struct-mapping-key-guard',
                                  'import-legacy-struct-public-member-guard',
                                  'import-legacy-struct-write-target-guard',
                                  'import-legacy-mem-struct-scalar-member-guard', 'import-legacy-mem-struct-abi-param-guard',
                                  'import-legacy-mem-struct-abi-return-guard', 'import-legacy-mem-struct-delete-guard',
                                  'import-solc-uncollected-source-guard',
                                  'import-inheritance-duplicate-storage-guard',
                                  'import-modifier-unchecked-sibling-guard',
                                  'import-assignment-sibling-self-write-guard',
                                  'import-assignment-sibling-comparison-guard',
                                  'import-assignment-sibling-prelude-guard',
                                  'import-tuple-helper-duplicate-target-guard',
                                  'import-fnptr-struct-delete-modifier-opaque-delete-guard',
                                  'import-empty-array-bytes-calldata-nonempty-body-guard',
                                  'import-struct-fixed-array-delete-guard',
                                  'import-namespaced-struct-array-member-delete-guard',
                                  'import-storage-text-struct-tuple-guard',
                                  'import-storage-text-struct-assembly-guard',
                                  'import-msg-data-and-enum-encoding-cast-guard',
                                  'import-exp-and-bitwise-shift-dynamic-exp-guard',
                                  'import-while-clz-struct-loc-nondecreasing-guard',
                                  'import-yul-builtins-encode-selector-pure-receiver-guard',
                                  'import-array-string-params-context-external-balance-guard',
                                  'import-bytes-memory-encode-call-param-type-guard',
                                  'import-dynamic-bytes-string-return-memret-param-guard',
                                  'import-bytes-string-storage-shadowed-read-guard',
                                  'import-yul-block-mulmod-tstore-narrow-local-guard',
                                  'import-merkle-and-nonces-unwritten-scratch-guard',
                                  'import-multiproof-verifiers-stateful-array-index-guard',
                                  'import-udvt-param-struct-hash-mismatched-keccak-guard',
                                  'import-struct-mapping-bytes4-interfaceid-int-const-cmp-guard',
                                  'import-erc2981-holders-arrays-msghash-flat-struct-aliasing-guard',
                                  'import-storage-struct-params-deque-shortstrings-reassigned-storage-param-guard',
                                  'import-storage-slot-short-strings-time-bytes-slot-wrapper-guard',
                                  'import-enumerable-set-map-storage-arrays-reassigned-param-guard',
                                  'import-checkpoints-and-struct-arrays-named-ctor-stateful-guard',
                                  'import-wad-exp-and-three-key-mapping-while-neq-zero-low-guard',
                                  'import-struct-hash-domain-sep-encoding-custom-revert-guard',
                                  'import-votes-checkpoints-arrays-bitmaps-reassigned-fnptr-param-guard',
                                  'import-public-getters-and-builtins-string-helper-always-reverts-guard',
                                  'import-ecrecover-authorizer-arrays-map-storage-ptr-statevar-slot-guard',
                                  'import-struct-params-and-balances-struct-keccak-len-guard',
                                  'import-packed-struct-mapping-ternary-tuple-member-key-stateful-rhs-guard',
                                  'import-timelock-and-bytes4-cast-encode-stateful-bytes-guard',
                                  'import-string-bytes-mappings-uri-storage-strings-mapping-write-stateful-rhs-guard',
                                  'import-strings-hex-arrays-bitmaps-stateful-fixed-bytes-index-guard',
                                  'import-ecdsa-merkle-checkpoints-storage-slot-unaligned-byte-mload-guard',
                                  'import-create2-clones-msgdata-deque-nonempty-pop-loop-body-guard',
                                  'import-governor-slice-proposer-delay-unaligned-tail-offset-guard',
                                  'import-access-manager-target-role-narrow-bytes-event-guard',
                                  'import-event-scratch-competing-guard',
                                  'import-string-event-data-before-indexed-guard',
                                  'import-encoding-arg-super-revert-guard',
                                  'import-named-arguments-order-guard',
                                  'import-abi-encode-string-helper-calldata-guard',
                                  'import-abi-encode-string-helper-concat-guard',
                                  'import-abi-encode-string-helper-storage-guard',
                                  'import-abi-encode-string-helper-event-literal-guard',
                                  'import-assignment-argument-concat-guard',
                                  'import-copy-order-struct-conditional-guard',
                                  'import-copy-order-storage-bytes-source-guard',
                                  'import-copy-order-reverting-source-guard',
                                  'import-narrow-copy-v1-helper-guard',
                                  'import-narrow-copy-v1-return-guard',
                                  'import-encoding-order-storage-conditional-guard',
                                  'import-encoding-order-calldata-array-guard',
                                  'import-modifier-placeholder-parameter-write-guard',
                                  'import-modifier-placeholder-assembly-guard',
                                  'import-assignment-argument-hash-guard',
                                  'import-yul-array-length-shrink-bound-guard',
                                  'import-struct-array-return-delete-guard',
                                  'import-struct-array-return-stateful-source-guard',
                                  'import-struct-array-return-new-only-guard',
                                  'import-struct-array-return-member-kind-guard',
                                  'import-while-prefix-exit-guard',
                                  'import-calldata-slice-selector-arg-unordered-guard',
                                  'import-root-loop-jump-predeclared-break-guard',
                                  'import-interface-string-return-view-guard',
                                  'import-value-call-options-named-guard',
                                  'import-value-call-options-option-guard',
                                  'import-value-call-options-event-builtin-guard',
                                  'import-bool-bytes-call-named-guard',
                                  'import-bool-bytes-call-operand-guard',
                                  'import-batch-calldata-array-storage-sibling-guard',
                                  'import-batch-calldata-array-calldata-bound-guard',
                                  'import-batch-calldata-array-event-effect-guard',
                                  'import-struct-array-bytes-arg-index-guard',
                                  'import-struct-array-bytes-arg-memory-param-guard',
                                  'import-struct-array-bytes-arg-sibling-guard',
                                  'import-struct-array-bytes-arg-storage-sibling-guard',
                                  'import-struct-array-bytes-arg-copy-guard',
                                  'import-struct-array-bytes-arg-memory-write-guard',
                                  'import-struct-array-bytes-arg-string-guard',
                                  'import-payable-root-self-delegatecall-guard',
                                  'import-legacy-asm-yul-fn-guard',
                                  'import-legacy-asm-const-ref-guard',
                                  'import-legacy-asm-opt-keccak-guard',
                                  'import-yul-scratch-calldatacopy-param-guard',
                                  'import-yul-scratch-calldatacopy-slice-guard',
                                  'import-yul-scratch-calldatacopy-bound-guard',
                                  'import-interval-search-unguarded-guard',
                                  'import-interval-search-unchecked-mid-guard',
                                  'import-interval-search-low-mid-guard',
                                  'import-struct-fixed-array-elem-storage-guard',
                                  'import-struct-fixed-array-member-kind-guard'}
            if order_guard:
                helper_order_control(directory, name, False)
            source = mutation_source(directory, name)
            text = source.read_text()
            if text.count(before) != 1:
                raise HarnessError(f'{name}: nonunique mutation anchor')
            source.write_text(text.replace(before, after))
            command(['lake', 'build', 'Compiler.SolidityImport.Import', 'Compiler.SolidityImport.SequenceRunner'], cwd=directory,
                    timeout=MUTANT_BUILD_TIMEOUT, log=directory / 'build.log')
            if order_guard:
                diagnostic, log_path = helper_order_control(directory, name, True)
                reports.append({'mutant': name, 'status': 'detected', 'detected': True,
                                'baselinePassed': True, 'kind': 'unsupported-order-admission',
                                'diagnostic': diagnostic, 'log': log_path})
                write_json(output / 'mutation-results.json', reports)
                print(f'{name}: exact rejection guard removal detected', flush=True)
                continue
            if name == 'import-modulo-quote':
                # Quotation is independently checked against the original model.
                # This mutation must fail that exact invariant, before execution.
                artifact = directory / '.lake/quote-mutated.olean'
                result = subprocess.run(['lake', 'env', 'lean', '-j1',
                    'Contracts/SolidityImportSmoke/ModuloSequenceModel.lean', '-o', str(artifact)],
                    cwd=directory, text=True, capture_output=True, timeout=600)
                diagnostic = 'internal: the elaborated model differs from the imported value'
                log = result.stdout + result.stderr
                log_path = directory / 'quote-integrity.log'
                log_path.write_text(log)
                if result.returncode == 0 or artifact.exists() or diagnostic not in log:
                    raise HarnessError('quote mutation did not trigger the exact model-integrity check')
                reports.append({'mutant': name, 'status': 'detected', 'detected': True,
                    'baselinePassed': True, 'kind': 'model-integrity-rejection',
                    'diagnostic': diagnostic, 'log': str(log_path)})
                write_json(output / 'mutation-results.json', reports)
                print(f'{name}: rejected by exact model-integrity check', flush=True)
                continue
            campaign = directory / '.lake/mutated'
            code, result = run(directory, campaign, name)
            if code == 0 or not result['divergences']:
                raise HarnessError(f'{name}: mutation survived')
            reduced = json.loads((campaign / 'reduced.json').read_text())
            if not reduced['deletion_minimal'] or not reduced['transactions'] or not reduced['signature']:
                raise HarnessError(f'{name}: unexpected or unreproduced minimal witness: {reduced}')
        finally:
            release(directory)
        reports.append({'mutant': name, 'status': 'detected', 'detected': True, 'baselinePassed': True,
                        'witness': reduced, 'campaign': str(campaign)})
        write_json(output / 'mutation-results.json', reports)
        print(f'{name}: detected and reduced', flush=True)
    return {'mutants': reports, 'divergences': []}


def main():
    selected = None
    if len(sys.argv) == 3 and sys.argv[1] == '--only':
        pattern = sys.argv[2]
        selected = [name for name in MUTANTS if pattern in name]
        if not selected:
            raise HarnessError(f'no mutants matched --only {pattern}')
    elif len(sys.argv) != 1:
        raise HarnessError(f'unexpected arguments: {sys.argv[1:]}')
    output = Path(tempfile.mkdtemp(prefix='storage-mutations-', dir='.lake')).resolve()
    mutation_campaign(output, selected=selected)
    print(output)


if __name__ == '__main__':
    main()
