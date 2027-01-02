"""Located near-miss rejections and positive controls for typed-interface staticcalls
and for external `try` of interface functions without return values, including the
post-CALL rule: storage reads, storage writes and logs after a closed CALL are admitted
(the model runs them against the world the callee committed).

Each case is imported on its own. A positive control must elaborate and leave
an olean; a near miss must fail with the exact `Fixture.sol:line:column`
position of the named node, its construct and message, and leave no olean.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

ORACLE = 'interface IPriceOracle {\n    function price() external view returns (uint256);\n}\n'
MESSAGES = {
    'key-order': 'typed interface staticcall in an assignment to a mapping value is unsupported: '
                 'solc evaluates the right-hand side first, and this call is in the assignment target',
    'helper-key-order': 'internal call that makes a typed interface call in an assignment to a mapping '
                        'value is unsupported: solc evaluates the right-hand side first, and this call is '
                        'in the assignment target',
    'tuple-order': 'typed interface staticcall in an assignment to a tuple is unsupported: solc '
                   'evaluates the right-hand side first, and tuple assignments are outside this slice',
    'non-view': 'typed interface calls to non-view functions are outside this slice',
    'return': 'typed interface staticcall must return exactly one uint256, uint8..uint248, int256, int8..int248, bytes1..bytes32, bool, enum or address',
    'tuple-return': 'typed interface staticcall tuple return elements must be uint256, uint8..uint248, int256, int8..int248, bytes1..bytes32, bool, enum or address',
    'tuple-narrow': 'typed interface tuple return elements int8..int248, bytes1..bytes31 and enum require a view callee under ABI coder v2',
    'coder-v1-word': 'typed interface call returns other than uint256, int256 and bytes32 are '
                     'unsupported under ABI coder v1: legacy code cleans the word instead of reverting',
    'receiver': 'typed interface call receiver must be an explicit interface conversion of an address',
    'external': 'external contract calls are outside this slice',
    'try-returns': 'external try/catch of a function with several return values is unsupported',
    'try-return-type': 'external try/catch of a function returning int8 is unsupported',
    'try-return-enum': 'external try/catch of a function returning enum IPriceOracle.Kind is unsupported',
    'try-reason-reassigned': 'reassigned catch Error reason locals are outside this slice',
    'try-returndata-reassigned': 'reassigned call return data locals are outside this slice',
    'try-shape': 'unsupported statement TryStatement',
    'try-named': 'named arguments in an external try call are unsupported',
    'try-self': 'try/catch of an external self-call `this.f(...)` requires call semantics and is outside this slice',
}
HOOK = 'interface IHook {\n    function hook() external;\n}\n'
NARROW_HOOK = ('interface IHook {\n    function hook(uint256 a, uint8 b) external returns (uint256);\n}\n')
STRUCT_HOOK = ('interface IHook {\n    struct P { uint8 x; }\n'
               '    function hook(uint256 a, P calldata b) external returns (uint256);\n}\n')
PERMIT = ('interface IERC20Permit {\n    function permit(address owner, address spender, uint256 value, '
          'uint256 deadline, uint8 v, bytes32 r, bytes32 s) external;\n}\n')

# name, interface/contract declarations, contract members, body, expected
# expected: None (positive control) or (marker, occurrence, construct, message key)
CASES = [
    ('selector-comparison', ORACLE.replace('uint256', 'bytes4'), '',
     'return IPriceOracle(oracle).price() == IPriceOracle.price.selector;', None, 'bool'),
    ('declaration', ORACLE, '', 'uint256 v = IPriceOracle(oracle).price(); return v;', None),
    ('assignment', ORACLE, '', 'uint256 v; v = IPriceOracle(oracle).price(); return v;', None),
    ('discarded', ORACLE, '', 'IPriceOracle(oracle).price(); return 1;', None),
    ('storage-assignment', ORACLE, 'uint256 s;', 's = IPriceOracle(oracle).price(); return s;', None),
    ('this-address', ORACLE, '', 'uint256 v = IPriceOracle(address(this)).price(); return v;', None),
    ('helper-statement', ORACLE,
     'function q(address o) internal view returns (uint256) { uint256 v = IPriceOracle(o).price(); return v; }',
     'return q(oracle) + q(oracle);', None),
    # A `nonpayable` callee in this stateless contract takes the CALL route since #2842
    # (`check_nonview_typed_call.py --case stateless`, `statelessReturn`).
    ('non-view',
     'interface IPriceOracle {\n    function price() external returns (uint256);\n}\n', '',
     'uint256 v = IPriceOracle(oracle).price(); return v;', None),
    ('pure',
     'interface IPriceOracle {\n    function price() external pure returns (uint256);\n}\n', '',
     'uint256 v = IPriceOracle(oracle).price(); return v;',
     ('IPriceOracle(oracle).price', 0, 'MemberAccess', 'non-view')),
    ('argument',
     'interface IPriceOracle {\n    function price(uint256) external view returns (uint256);\n}\n', '',
     'uint256 v = IPriceOracle(oracle).price(1); return v;', None),
    ('bool-return',
     'interface IPriceOracle {\n    function price() external view returns (bool);\n}\n', '',
     'bool b = IPriceOracle(oracle).price(); return b ? 1 : 0;', None),
    # One narrow unsigned word (#2914): solc's decoder reverts with no data on a word >= 2^N.
    ('uint16-return',
     'interface IPriceOracle {\n    function price() external view returns (uint16);\n}\n', '',
     'uint16 v = IPriceOracle(oracle).price(); return v;', None),
    ('uint128-return',
     'interface IPriceOracle {\n    function price() external view returns (uint128);\n}\n', '',
     'uint128 v = IPriceOracle(oracle).price(); return v;', None),
    ('uint248-discarded',
     'interface IPriceOracle {\n    function price() external view returns (uint248);\n}\n', '',
     'IPriceOracle(oracle).price(); return 1;', None),
    # One narrow signed word (#2914): under ABI coder v2 solc reverts with no data unless
    # the word is sign-extended from N bits, also when discarded.
    ('narrow-return',
     'interface IPriceOracle {\n    function price() external view returns (int128);\n}\n', '',
     'int128 v = IPriceOracle(oracle).price(); return uint256(int256(v));', None),
    ('int8-discarded',
     'interface IPriceOracle {\n    function price() external view returns (int8);\n}\n', '',
     'IPriceOracle(oracle).price(); return 1;', None),
    ('int128-coder-v1',
     'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (int128);\n}\n', '',
     'int128 v = IPriceOracle(oracle).price(); return uint256(int256(v));',
     ('IPriceOracle(oracle).price', 0, 'MemberAccess', 'return')),
    # One fixed-bytes `bytes1`..`bytes31` or `enum` word (#2914): under ABI coder v2 solc
    # reverts with no data on nonzero low bytes or an ordinal at or above the member count,
    # also when discarded. Under ABI coder v1 legacy masks the bytes and panics on an enum
    # only when the value is used, so both keep the located rejection there.
    ('bytes2-return',
     'interface IPriceOracle {\n    function price() external view returns (bytes2);\n}\n', '',
     'bytes2 v = IPriceOracle(oracle).price(); return uint256(uint16(v));', None),
    ('bytes1-return',
     'interface IPriceOracle {\n    function price() external view returns (bytes1);\n}\n', '',
     'return uint256(bytes32(IPriceOracle(oracle).price()));', None),
    ('bytes31-discarded',
     'interface IPriceOracle {\n    function price() external view returns (bytes31);\n}\n', '',
     'IPriceOracle(oracle).price(); return 1;', None),
    ('enum-return',
     'interface IPriceOracle {\n    enum Kind { A, B }\n    function price() external view returns (Kind);\n}\n',
     '', 'return uint256(IPriceOracle(oracle).price());', None),
    ('enum-discarded',
     'interface IPriceOracle {\n    enum Kind { A, B }\n    function price() external view returns (Kind);\n}\n',
     '', 'IPriceOracle(oracle).price(); return 1;', None),
    ('bytes2-coder-v1',
     'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (bytes2);\n}\n', '',
     'bytes2 v = IPriceOracle(oracle).price(); return uint256(uint16(v));',
     ('IPriceOracle(oracle).price', 0, 'MemberAccess', 'return')),
    ('enum-coder-v1',
     'pragma abicoder v1;\ninterface IPriceOracle {\n    enum Kind { A, B }\n    function price() external view returns (Kind);\n}\n',
     '', 'return uint256(IPriceOracle(oracle).price());',
     ('IPriceOracle(oracle).price', 0, 'MemberAccess', 'return')),
    ('enum-discarded-coder-v1',
     'pragma abicoder v1;\ninterface IPriceOracle {\n    enum Kind { A, B }\n    function price() external view returns (Kind);\n}\n',
     '', 'IPriceOracle(oracle).price(); return 1;',
     ('IPriceOracle(oracle).price', 0, 'MemberAccess', 'return')),
    # A public `bytes2` getter decodes like a `bytes2` function return.
    ('bytes2-getter',
     'contract Store {\n    bytes2 public tag;\n}\n', '',
     'return uint256(uint16(Store(oracle).tag()));', None),
    # A public getter's `enum` leaf has no member count on this route.
    ('enum-getter',
     'contract Store {\n    enum Kind { A, B }\n    Kind public kind;\n}\n', '',
     'return uint256(Store(oracle).kind());',
     ('Store(oracle).kind', 0, 'MemberAccess', 'return')),
    # Tuples with `int8`..`int248`, `bytes1`..`bytes31` or `enum` elements: `view` callees under
    # ABI coder v2 only (#2914); legacy under coder v1 cleans the word or panics only on use.
    ('bytes2-tuple-return',
     'interface IPriceOracle {\n    function price() external view returns (bytes2, bool);\n}\n', '',
     '(bytes2 a, bool b) = IPriceOracle(oracle).price(); return b ? uint256(uint16(a)) : 0;',
     None),
    ('bytes31-tuple-discarded',
     'interface IPriceOracle {\n    function price() external view returns (uint256, bytes31);\n}\n', '',
     'IPriceOracle(oracle).price(); return 1;', None),
    ('int248-tuple-elided',
     'interface IPriceOracle {\n    function price() external view returns (int248, bool);\n}\n', '',
     '(, bool b) = IPriceOracle(oracle).price(); return b ? 1 : 0;', None),
    ('enum-tuple-return',
     'interface IPriceOracle {\n    enum Kind { A, B }\n    function price() external view returns (uint256, Kind);\n}\n',
     '', '(uint256 a, IPriceOracle.Kind k) = IPriceOracle(oracle).price(); return a + uint256(k);', None),
    ('enum-tuple-elided',
     'interface IPriceOracle {\n    enum Kind { A, B }\n    function price() external view returns (Kind, bool);\n}\n',
     '', '(, bool b) = IPriceOracle(oracle).price(); return b ? 1 : 0;', None),
    ('int16-tuple-coder-v1',
     'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (int16, bool);\n}\n', '',
     '(int16 a, bool b) = IPriceOracle(oracle).price(); return b ? uint256(int256(a)) : 0;',
     ('IPriceOracle(oracle).price', 0, 'MemberAccess', 'tuple-narrow')),
    ('bytes2-tuple-coder-v1',
     'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (uint256, bytes2);\n}\n', '',
     '(uint256 a, bytes2 b) = IPriceOracle(oracle).price(); return a + uint256(uint16(b));',
     ('IPriceOracle(oracle).price', 0, 'MemberAccess', 'tuple-narrow')),
    ('enum-tuple-coder-v1',
     'pragma abicoder v1;\ninterface IPriceOracle {\n    enum Kind { A, B }\n    function price() external view returns (uint256, Kind);\n}\n',
     '', '(uint256 a, IPriceOracle.Kind k) = IPriceOracle(oracle).price(); return a + uint256(k);',
     ('IPriceOracle(oracle).price', 0, 'MemberAccess', 'tuple-narrow')),
    ('enum-tuple-discarded-coder-v1',
     'pragma abicoder v1;\ninterface IPriceOracle {\n    enum Kind { A, B }\n    function price() external view returns (Kind, bool);\n}\n',
     '', 'IPriceOracle(oracle).price(); return 1;',
     ('IPriceOracle(oracle).price', 0, 'MemberAccess', 'tuple-narrow')),
    # Under `pragma abicoder v1` solc 0.8.34's legacy pipeline cleans every return word that needs
    # a check (`uint8`..`uint248`, `address`, contract, `bool`, `bytes1`..`bytes31`) instead of
    # reverting, used or discarded, on the view, getter, tuple and `try` routes (#3095); only
    # `uint256`, `int256` and `bytes32` keep these routes. Via-IR under a v1 pragma checks the
    # word as ABI coder v2 does but takes the same restriction; `-legacy` cases import with
    # `viaIR := false`.
    ('uint16-coder-v1', 'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (uint16);\n}\n', '',
     'uint16 v = IPriceOracle(oracle).price(); return v;',
     ('IPriceOracle(oracle).price', 0, 'MemberAccess', 'coder-v1-word')),
    ('uint16-coder-v1-legacy', 'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (uint16);\n}\n', '',
     'uint16 v = IPriceOracle(oracle).price(); return v;',
     ('IPriceOracle(oracle).price', 0, 'MemberAccess', 'coder-v1-word')),
    ('uint248-discarded-coder-v1', 'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (uint248);\n}\n', '',
     'IPriceOracle(oracle).price(); return 1;',
     ('IPriceOracle(oracle).price', 0, 'MemberAccess', 'coder-v1-word')),
    ('address-coder-v1', 'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (address);\n}\n', '',
     'address a = IPriceOracle(oracle).price(); return uint256(uint160(a));',
     ('IPriceOracle(oracle).price', 0, 'MemberAccess', 'coder-v1-word')),
    ('contract-coder-v1', 'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (IPriceOracle);\n}\n', '',
     'return uint256(uint160(address(IPriceOracle(oracle).price())));',
     ('IPriceOracle(oracle).price', 0, 'MemberAccess', 'coder-v1-word')),
    ('bool-coder-v1', 'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (bool);\n}\n', '',
     'bool b = IPriceOracle(oracle).price(); return b ? 1 : 0;',
     ('IPriceOracle(oracle).price', 0, 'MemberAccess', 'coder-v1-word')),
    ('bool-discarded-coder-v1-legacy', 'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (bool);\n}\n', '',
     'IPriceOracle(oracle).price(); return 1;',
     ('IPriceOracle(oracle).price', 0, 'MemberAccess', 'coder-v1-word')),
    ('bytes4-coder-v1', 'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (bytes4);\n}\n', '',
     'return uint256(uint32(IPriceOracle(oracle).price()));',
     ('IPriceOracle(oracle).price', 0, 'MemberAccess', 'coder-v1-word')),
    ('uint16-getter-coder-v1', 'pragma abicoder v1;\ncontract Store {\n    uint16 public level;\n}\n', '',
     'return Store(oracle).level();',
     ('Store(oracle).level', 0, 'MemberAccess', 'coder-v1-word')),
    ('address-getter-coder-v1', 'pragma abicoder v1;\ncontract Store {\n    address public owner;\n}\n', '',
     'return uint256(uint160(Store(oracle).owner()));',
     ('Store(oracle).owner', 0, 'MemberAccess', 'coder-v1-word')),
    ('narrow-tuple-coder-v1', 'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (uint16, bool);\n}\n', '',
     '(uint16 a, bool b) = IPriceOracle(oracle).price(); return b ? a : 0;',
     ('IPriceOracle(oracle).price', 0, 'MemberAccess', 'coder-v1-word')),
    ('narrow-tuple-coder-v1-legacy', 'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (uint16, bool);\n}\n', '',
     '(uint16 a, bool b) = IPriceOracle(oracle).price(); return b ? a : 0;',
     ('IPriceOracle(oracle).price', 0, 'MemberAccess', 'coder-v1-word')),
    ('address-tuple-coder-v1', 'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (uint256, address);\n}\n', '',
     '(uint256 a, address b) = IPriceOracle(oracle).price(); return a + uint160(b);',
     ('IPriceOracle(oracle).price', 0, 'MemberAccess', 'coder-v1-word')),
    ('bool-tuple-elided-coder-v1', 'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (uint256, bool);\n}\n', '',
     '(uint256 a, ) = IPriceOracle(oracle).price(); return a;',
     ('IPriceOracle(oracle).price', 0, 'MemberAccess', 'coder-v1-word')),
    ('bytes4-tuple-discarded-coder-v1', 'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (bytes4, uint256);\n}\n', '',
     'IPriceOracle(oracle).price(); return 1;',
     ('IPriceOracle(oracle).price', 0, 'MemberAccess', 'coder-v1-word')),
    ('try-catch-uint16-coder-v1', 'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (uint16);\n}\n', '',
     'try IPriceOracle(oracle).price() returns (uint16 v) { return v; } catch { return 0; }',
     ('try', 0, 'TryStatement', 'coder-v1-word')),
    ('try-catch-uint16-coder-v1-legacy', 'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (uint16);\n}\n', '',
     'try IPriceOracle(oracle).price() returns (uint16 v) { return v; } catch { return 0; }',
     ('try', 0, 'TryStatement', 'coder-v1-word')),
    ('try-catch-bool-unnamed-coder-v1', 'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (bool);\n}\n', '',
     'try IPriceOracle(oracle).price() { return 1; } catch { return 0; }',
     ('try', 0, 'TryStatement', 'coder-v1-word')),
    ('try-catch-contract-coder-v1', 'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (IPriceOracle);\n}\n', '',
     'try IPriceOracle(oracle).price() returns (IPriceOracle v) { return uint256(uint160(address(v))); } '
     'catch { return 0; }',
     ('try', 0, 'TryStatement', 'coder-v1-word')),
    ('try-catch-nonpayable-bytes4-coder-v1', 'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external returns (bytes4);\n}\n', '',
     'try IPriceOracle(oracle).price() returns (bytes4 v) { return uint256(uint32(v)); } '
     'catch { return 0; }',
     ('try', 0, 'TryStatement', 'coder-v1-word')),
    # Words that need no check decode the same under both coders, short return data included.
    ('uint256-coder-v1', 'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (uint256);\n}\n', '',
     'uint256 v = IPriceOracle(oracle).price(); return v;', None),
    ('uint256-coder-v1-legacy', 'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (uint256);\n}\n', '',
     'uint256 v = IPriceOracle(oracle).price(); return v;', None),
    ('int256-discarded-coder-v1', 'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (int256);\n}\n', '',
     'IPriceOracle(oracle).price(); return 1;', None),
    ('bytes32-coder-v1', 'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (bytes32);\n}\n', '',
     'return uint256(IPriceOracle(oracle).price());', None),
    ('uint256-getter-coder-v1', 'pragma abicoder v1;\ncontract Store {\n    uint256 public level;\n}\n', '',
     'return Store(oracle).level();', None),
    ('word-tuple-coder-v1', 'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (uint256, bytes32);\n}\n', '',
     '(uint256 a, bytes32 b) = IPriceOracle(oracle).price(); return a + uint256(b);', None),
    ('word-tuple-coder-v1-legacy', 'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (int256, uint256);\n}\n', '',
     'IPriceOracle(oracle).price(); return 1;', None),
    ('try-catch-uint256-coder-v1', 'pragma abicoder v1;\ninterface IPriceOracle {\n    function price() external view returns (uint256);\n}\n', '',
     'try IPriceOracle(oracle).price() returns (uint256 v) { return v; } catch { return 0; }', None),
    # The same guarded shapes under ABI coder v2 keep their routes.
    ('contract-return',
     'interface IPriceOracle {\n    function price() external view returns (IPriceOracle);\n}\n', '',
     'return uint256(uint160(address(IPriceOracle(oracle).price())));', None),
    ('uint16-getter', 'contract Store {\n    uint16 public level;\n}\n', '',
     'return Store(oracle).level();', None),
    ('address-tuple-return',
     'interface IPriceOracle {\n    function price() external view returns (uint256, address);\n}\n', '',
     '(uint256 a, address b) = IPriceOracle(oracle).price(); return a + uint160(b);', None),
    ('try-catch-bool',
     'interface IPriceOracle {\n    function price() external view returns (bool);\n}\n', '',
     'try IPriceOracle(oracle).price() returns (bool v) { return v ? 1 : 0; } catch { return 0; }',
     None),
    ('int16-tuple-nonpayable',
     'interface IPriceOracle {\n    function price() external returns (int16, bool);\n}\n', '',
     '(int16 a, bool b) = IPriceOracle(oracle).price(); return b ? uint256(int256(a)) : 0;',
     ('IPriceOracle(oracle).price', 0, 'MemberAccess', 'tuple-narrow')),
    ('narrow-tuple-return',
     'interface IPriceOracle {\n    function price() external view returns (uint16, bool);\n}\n', '',
     '(uint16 a, bool b) = IPriceOracle(oracle).price(); return b ? a : 0;',
     None),
    ('two-returns',
     'interface IPriceOracle {\n    function price() external view returns (uint256, uint256);\n}\n', '',
     '(uint256 a, uint256 b) = IPriceOracle(oracle).price(); return a + b;',
     None),
    ('int128-tuple-return',
     'interface IPriceOracle {\n    function price() external view returns (int128, bool);\n}\n', '',
     '(int128 a, bool b) = IPriceOracle(oracle).price(); return b ? uint256(int256(a)) : 0;',
     None),
    ('unsupported-tuple-return',
     'interface IPriceOracle {\n    function price() external view returns (string memory, bool);\n}\n', '',
     '(, bool b) = IPriceOracle(oracle).price(); return b ? 1 : 0;',
     ('IPriceOracle(oracle).price', 0, 'MemberAccess', 'tuple-return')),
    # Any expression position, in every contract (#2830, `InterfaceStaticCallStateCountChecks`).
    ('return-placement', ORACLE, '', 'return IPriceOracle(oracle).price();', None),
    ('binary-placement', ORACLE, '', 'uint256 v = IPriceOracle(oracle).price() + 1; return v;', None),
    ('compound-assignment', ORACLE, '', 'uint256 v = 1; v += IPriceOracle(oracle).price(); return v;',
     None),
    ('indexed-target', ORACLE, 'mapping(uint256 => uint256) m;',
     'm[1] = IPriceOracle(oracle).price(); return m[1];', None),
    ('conditional', ORACLE, '', 'uint256 v = oracle == address(0) ? 0 : IPriceOracle(oracle).price(); return v;',
     None),
    ('nested-receiver', ORACLE, '',
     'uint256 v = IPriceOracle(address(uint160(IPriceOracle(oracle).price()))).price(); return v;', None),
    ('helper-return', ORACLE,
     'function q(address o) internal view returns (uint256) { return IPriceOracle(o).price(); }',
     'uint256 v = q(oracle); return v;', None),
    ('typed-local-receiver', ORACLE, '',
     'IPriceOracle feed = IPriceOracle(oracle); uint256 v = feed.price(); return v;', None),
    # solc evaluates the right-hand side before the target's keys and bounds checks; the importer
    # binds a scalar right-hand side first (#3265), so a call there is admitted beside any target.
    ('computed-key-target', ORACLE, 'mapping(uint256 => uint256) m;',
     'm[uint256(uint160(oracle)) + 1] = IPriceOracle(oracle).price(); return 1;',
     None),
    ('computed-key-compound', ORACLE, 'mapping(uint256 => uint256) m;',
     'm[uint256(uint160(oracle)) + 1] += IPriceOracle(oracle).price(); return 1;',
     None),
    ('call-key-target', ORACLE, 'mapping(uint256 => uint256) m;',
     'm[IPriceOracle(oracle).price()] = 1; return 1;',
     ('IPriceOracle(oracle).price()', 0, 'FunctionCall', 'key-order')),
    ('helper-call-key-target', ORACLE,
     'mapping(uint256 => uint256) m;\n'
     '    function q(address o) internal view returns (uint256) { return IPriceOracle(o).price(); }',
     'm[q(oracle)] = 1; return 1;',
     ('q(oracle)', 0, 'Identifier', 'helper-key-order')),
    # The walk that finds a call through helpers, modifiers, `super` and function values still
    # decides where the call is: in the key, each of these stays rejected.
    ('modifier-key-target', ORACLE,
     'mapping(uint256 => uint256) m;\n'
     '    modifier priced(address o) { require(IPriceOracle(o).price() == 7); _; }\n'
     '    function q(address o) internal view priced(o) returns (uint256) { return 1; }',
     'm[q(oracle)] = 1; return 1;',
     ('q(oracle)', 0, 'Identifier', 'helper-key-order')),
    ('modifier-argument-key-target', ORACLE,
     'mapping(uint256 => uint256) m;\n'
     '    modifier atLeast(uint256 v) { require(v > 0); _; }\n'
     '    function q(address o) internal view atLeast(IPriceOracle(o).price()) returns (uint256) '
     '{ return 1; }',
     'm[q(oracle)] = 1; return 1;',
     ('q(oracle)', 0, 'Identifier', 'helper-key-order')),
    ('super-key-target', ORACLE +
     'abstract contract Base {\n'
     '    function f(address o) internal view virtual returns (uint256) { return IPriceOracle(o).price(); }\n'
     '}\n'
     'abstract contract Middle is Base {\n'
     '    function f(address o) internal view virtual override returns (uint256) { return super.f(o); }\n'
     '}\n',
     'mapping(uint256 => uint256) m;',
     'm[f(oracle)] = 1; return 1;',
     ('f(oracle)', 0, 'Identifier', 'helper-key-order'), 'uint256', ' is Middle'),
    ('pointer-argument-key-target', ORACLE,
     'mapping(uint256 => uint256) m;\n'
     '    function g(address o) internal view returns (uint256) { return IPriceOracle(o).price(); }\n'
     '    function callPtr(function (address) internal view returns (uint256) p, address o)\n'
     '        internal view returns (uint256) { return p(o); }',
     'm[callPtr(g, oracle)] = 1; return 1;',
     ('g, oracle)', 0, 'Identifier', 'helper-key-order')),
    ('tuple-element-target', ORACLE, 'uint256[] a;',
     'uint256 w; (a[0], w) = (IPriceOracle(oracle).price(), 1); return w;',
     ('IPriceOracle(oracle).price()', 0, 'FunctionCall', 'tuple-order')),
    ('helper-computed-key-target', ORACLE,
     'mapping(uint256 => uint256) m;\n'
     '    function q(address o) internal view returns (uint256) { return IPriceOracle(o).price(); }',
     'm[uint256(uint160(oracle)) + 1] = q(oracle); return 1;',
     None),
    ('modifier-computed-key-target', ORACLE,
     'mapping(uint256 => uint256) m;\n'
     '    modifier priced(address o) { require(IPriceOracle(o).price() == 7); _; }\n'
     '    function q(address o) internal view priced(o) returns (uint256) { return 1; }',
     'm[uint256(uint160(oracle)) + 1] = q(oracle); return 1;',
     None),
    ('modifier-argument-computed-key-target', ORACLE,
     'mapping(uint256 => uint256) m;\n'
     '    modifier atLeast(uint256 v) { require(v > 0); _; }\n'
     '    function q(address o) internal view atLeast(IPriceOracle(o).price()) returns (uint256) '
     '{ return 1; }',
     'm[uint256(uint160(oracle)) + 1] = q(oracle); return 1;',
     None),
    # `super` resolves from the callee being inspected, not the root frame.
    ('super-computed-key-target', ORACLE +
     'abstract contract Base {\n'
     '    function f(address o) internal view virtual returns (uint256) { return IPriceOracle(o).price(); }\n'
     '}\n'
     'abstract contract Middle is Base {\n'
     '    function f(address o) internal view virtual override returns (uint256) { return super.f(o); }\n'
     '}\n',
     'mapping(uint256 => uint256) m;',
     'm[uint256(uint160(oracle)) + 1] = f(oracle); return 1;',
     None, 'uint256', ' is Middle'),
    # A function value passed to a callee is followed; an unresolved pointer counts as a call.
    ('pointer-argument-computed-key-target', ORACLE,
     'mapping(uint256 => uint256) m;\n'
     '    function g(address o) internal view returns (uint256) { return IPriceOracle(o).price(); }\n'
     '    function callPtr(function (address) internal view returns (uint256) p, address o)\n'
     '        internal view returns (uint256) { return p(o); }',
     'm[uint256(uint160(oracle)) + 1] = callPtr(g, oracle); return 1;',
     None),
    ('tuple-target', ORACLE, '',
     'uint256 v; uint256 w; (v, w) = (IPriceOracle(oracle).price(), 1); return v + w;', None),
    ('array-target', ORACLE, 'uint256[] a;',
     'a[0] = IPriceOracle(oracle).price(); return 1;',
     None),
    ('try-catch', ORACLE, '',
     'try IPriceOracle(oracle).price() returns (uint256 v) { return v; } catch { return 0; }', None),
    ('try-catch-unnamed-result', ORACLE, '',
     'try IPriceOracle(oracle).price() { return 1; } catch (bytes memory reason) '
     '{ return reason.length; }', None),
    ('try-catch-two-returns',
     'interface IPriceOracle {\n    function price() external view returns (uint256, uint256);\n}\n',
     '', 'try IPriceOracle(oracle).price() returns (uint256 v, uint256) { return v; } '
     'catch { return 0; }',
     ('try', 0, 'TryStatement', 'try-returns')),
    ('try-catch-narrow-signed',
     'interface IPriceOracle {\n    function price() external view returns (int8);\n}\n',
     '', 'try IPriceOracle(oracle).price() returns (int8) { return 1; } catch { return 0; }',
     ('try', 0, 'TryStatement', 'try-return-type')),
    ('try-catch-enum',
     'interface IPriceOracle {\n    enum Kind { A, B }\n    function price() external view returns (Kind);\n}\n',
     '', 'try IPriceOracle(oracle).price() returns (IPriceOracle.Kind k) { return uint256(k); } '
     'catch { return 0; }',
     ('try', 0, 'TryStatement', 'try-return-enum')),
    ('try-void', HOOK, '', 'try IHook(oracle).hook() { return 1; } catch { return 0; }', None),
    # The callee may re-enter. State written before the call is trailing; storage reads,
    # writes and logs after it (clauses or continuation) run against the committed world.
    ('try-void-empty-clauses', HOOK, 'uint256 s;',
     's = 1; try IHook(oracle).hook() {} catch {} return 1;', None),
    ('void-call-after-write', HOOK, 'uint256 s;', 's = 1; IHook(oracle).hook(); return 1;', None),
    ('try-void-statement-shape', HOOK, 'uint256 s;',
     's += 1; try IHook(oracle).hook() { s = 2; } catch { s += 1000; } s += 1; return s;', None),
    ('try-void-success-write', HOOK, 'uint256 s;',
     'try IHook(oracle).hook() { s = 1; } catch {} return 1;', None),
    ('try-void-failure-write', HOOK, 'uint256 s;',
     'try IHook(oracle).hook() {} catch { s = 1; } return 1;', None),
    ('try-void-continuation-read', HOOK, 'uint256 s;',
     'try IHook(oracle).hook() {} catch {} return s;', None),
    ('try-void-checked-arithmetic', HOOK, 'uint256 s;',
     's = 1; uint256 n = 1; try IHook(oracle).hook() { n = n + 1; } catch { return 0; } '
     'return n * 3;', None),
    # The self-call form rejects at the `try` in every contract, whatever its state count
    # (here two state variables; `try-self` below has none).
    ('try-self-success-write', HOOK, 'uint256 s;\n    uint256 t;\n    function hook() external {}',
     'try this.hook() { s = 1; } catch {} return 1;',
     ('try', 0, 'TryStatement', 'try-self')),
    ('void-call-then-write', HOOK, 'uint256 s;', 'IHook(oracle).hook(); s = 1; return 1;', None),
    ('void-call-then-read', HOOK, 'uint256 s;', 'IHook(oracle).hook(); return s;', None),
    ('void-call-then-log', HOOK, 'event Called();',
     'IHook(oracle).hook(); emit Called(); return 1;', None),
    # Typed catch clauses dispatch on the revert data as solc does (`check_try_catch_clauses.py`
    # runs them A/B/C): `Error(string)`, `Panic(uint256)`, with or without a fallback clause.
    ('try-void-error-clause', HOOK, '',
     'try IHook(oracle).hook() { return 1; } catch Error(string memory) { return 2; } '
     'catch { return 0; }', None),
    ('try-void-error-only', HOOK, '',
     'try IHook(oracle).hook() { return 1; } catch Error(string memory reason) '
     '{ return bytes(reason).length; }', None),
    ('try-error-panic-bytes',
     'interface IPriceOracle {\n    function price() external returns (uint256);\n}\n', '',
     'try IPriceOracle(oracle).price() returns (uint256 v) { return v; } '
     'catch Error(string memory reason) { return bytes(reason).length; } '
     'catch Panic(uint256 code) { return code; } catch (bytes memory data) { return data.length; }',
     None),
    ('try-void-error-reason-reassigned', HOOK, '',
     'try IHook(oracle).hook() { return 1; } catch Error(string memory reason) '
     '{ reason = "x"; return bytes(reason).length; } catch { return 0; }',
     ('string memory reason', 0, 'VariableDeclaration', 'try-reason-reassigned')),
    ('try-void-error-bytes-reassigned', HOOK, '',
     'try IHook(oracle).hook() { return 1; } catch Error(string memory) { return 2; } '
     'catch (bytes memory data) { data = ""; return data.length; }',
     ('bytes memory data', 0, 'VariableDeclaration', 'try-returndata-reassigned')),
    ('try-void-bytes-clause', HOOK, '',
     'try IHook(oracle).hook() { return 1; } catch (bytes memory) { return 0; }', None),
    ('try-void-panic-clause', HOOK, '',
     'try IHook(oracle).hook() { return 1; } catch Panic(uint256) { return 2; }', None),
    ('try-void-named-arguments',
     'interface IHook {\n    function hook(uint256 amount) external;\n}\n', '',
     'try IHook(oracle).hook({amount: 1}) { return 1; } catch { return 0; }',
     None),
    ('try-void-named-competing-panics',
     'interface IHook {\n    function hook(uint256 a, uint256 b) external;\n}\n', '',
     'uint256 x = uint256(uint160(oracle)); try IHook(oracle).hook({b: 1 / x, a: x - 1}) { return 1; } catch { return 0; }',
     ('IHook(oracle).hook({b: 1 / x, a: x - 1})', 0, 'FunctionCall', 'try-named')),
    # Out of declaration order, solc evaluates named arguments as written under via-IR and
    # in declaration order under legacy (`check_try_named_args.py`): an observable order
    # rejects at the call, an unobservable one is encoded in declaration order.
    ('try-named-two-effectful-calls',
     'interface IHook {\n    function hook(uint256 a, uint256 b) external;\n}\n',
     'uint256 s;\n    function bump() internal returns (uint256) { s += 1; return s; }',
     'try IHook(oracle).hook({b: bump(), a: bump()}) { return 1; } catch { return 0; }',
     ('IHook(oracle).hook({b: bump(), a: bump()})', 0, 'FunctionCall', 'try-named')),
    ('try-named-in-order-effectful-calls',
     'interface IHook {\n    function hook(uint256 a, uint256 b) external;\n}\n',
     'uint256 s;\n    function bump() internal returns (uint256) { s += 1; return s; }',
     'try IHook(oracle).hook({a: bump(), b: bump()}) { return 1; } catch { return 0; }', None),
    ('try-named-out-of-order-returns',
     'interface IHook {\n    function hook(uint256 a, uint256 b) external returns (uint256);\n}\n',
     '', 'uint256 x = uint256(uint160(oracle)); '
     'try IHook(oracle).hook({b: x, a: 100 / x}) returns (uint256 v) { return v; } '
     'catch Error(string memory) { return 2; } catch { return 0; }', None),
    # #2700's filed snippets: the positional and the named `permit` form, then the named form
    # out of declaration order (read-only arguments: the encoded order is the declared one).
    # A calldata member is validated where it is read (a dirty `uint8` reverts with no data),
    # so beside a panicking argument the order is observable: via-IR reads `p.x` first.
    ('try-named-calldata-member-panic', NARROW_HOOK, 'struct P { uint8 x; }',
     'try IHook(oracle).hook({b: p.x, a: 100 / y}) returns (uint256 v) { return v; } '
     'catch { return 7; }',
     ('IHook(oracle).hook({b: p.x, a: 100 / y})', 0, 'FunctionCall', 'try-named'),
     'uint256', '', 'address oracle, P calldata p, uint256 y', 'address,C.P,uint256'),
    ('try-named-calldata-member', NARROW_HOOK, 'struct P { uint8 x; }',
     'try IHook(oracle).hook({b: p.x, a: y}) returns (uint256 v) { return v; } '
     'catch { return 7; }', None,
     'uint256', '', 'address oracle, P calldata p, uint256 y', 'address,C.P,uint256'),
    ('try-named-calldata-struct-panic', STRUCT_HOOK, '',
     'try IHook(oracle).hook({b: p, a: 100 / y}) returns (uint256 v) { return v; } '
     'catch { return 7; }',
     ('IHook(oracle).hook({b: p, a: 100 / y})', 0, 'FunctionCall', 'try-named'),
     'uint256', '', 'address oracle, IHook.P calldata p, uint256 y', 'address,IHook.P,uint256'),
    ('try-permit-positional', PERMIT, '',
     'uint256 v = 1; uint256 deadline = 2; uint8 w = 27; bytes32 r = bytes32(uint256(3)); bytes32 s = bytes32(uint256(4)); '
     'try IERC20Permit(oracle).permit(msg.sender, address(this), v, deadline, w, r, s) {} '
     'catch {} return 1;', None),
    ('try-permit-named', PERMIT, '',
     'uint256 v = 1; uint256 deadline = 2; uint8 w = 27; bytes32 r = bytes32(uint256(3)); bytes32 s = bytes32(uint256(4)); '
     'try IERC20Permit(oracle).permit({owner: msg.sender, spender: address(this), value: v, '
     'deadline: deadline, v: w, r: r, s: s}) {} catch {} return 1;', None),
    ('try-permit-named-out-of-order', PERMIT, '',
     'uint256 v = 1; uint256 deadline = 2; uint8 w = 27; bytes32 r = bytes32(uint256(3)); bytes32 s = bytes32(uint256(4)); '
     'try IERC20Permit(oracle).permit({s: s, deadline: deadline, owner: msg.sender, r: r, '
     'value: v, v: w, spender: address(this)}) {} catch {} return 1;', None),
    ('try-void-call-options', HOOK, '',
     'try IHook(oracle).hook{gas: 50000}() { return 1; } catch { return 0; }',
     ('try', 0, 'TryStatement', 'try-shape')),
    ('try-self', HOOK, 'function hook() external {}',
     'try this.hook() { return 1; } catch { return 0; }',
     ('try', 0, 'TryStatement', 'try-self')),
    ('void-return',
     'interface IPriceOracle {\n    function price() external view;\n}\n', '',
     'IPriceOracle(oracle).price(); return 1;',
     ('IPriceOracle(oracle).price', 0, 'MemberAccess', 'return')),
    ('payable-receiver', ORACLE, '', 'uint256 v = IPriceOracle(payable(oracle)).price(); return v;',
     ('IPriceOracle(payable(oracle))', 0, 'FunctionCall', 'receiver')),
    ('call-options', ORACLE, '', 'uint256 v = IPriceOracle(oracle).price{gas: 50000}(); return v;',
     ('IPriceOracle(oracle).price{gas: 50000}', 0, 'FunctionCallOptions', 'external')),
    ('contract-receiver',
     'contract PriceOracle {\n    function price() external view returns (uint256) { return 1; }\n}\n', '',
     'uint256 v = PriceOracle(oracle).price(); return v;',
     ('PriceOracle(oracle).price', 0, 'MemberAccess', 'external')),
    ('low-level-staticcall', ORACLE, '',
     '(bool ok, bytes memory data) = oracle.staticcall(abi.encodeCall(IPriceOracle.price, ())); '
     'return ok ? data.length : 0;',
     None),
]


def source(declarations, members, body, result_type='uint256', bases='', params='address oracle',
           signature='address'):
    del signature
    return (f'// SPDX-License-Identifier: MIT\npragma solidity 0.8.34;\n\n{declarations}\n'
            f'contract C{bases} {{\n    {members}\n    function checked({params}) external returns ({result_type}) {{\n'
            f'        {body}\n    }}\n}}\n')


def location(text, marker, occurrence):
    start = -1
    for _ in range(occurrence + 1):
        start = text.index(marker, start + 1)
    before = text.encode()[:len(text[:start].encode())]
    line = before.count(b'\n') + 1
    column = len(before) - (before.rfind(b'\n') + 1) + 1
    return line, column


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    root = Path.cwd()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='interface-static-call-rejections-', dir=root / '.lake')))
    output.mkdir(parents=True, exist_ok=True)
    results = []
    for name, declarations, members, body, expected, *result_type in CASES:
        if args.only and args.only not in name:
            continue
        directory = output / name
        directory.mkdir()
        text = source(declarations, members, body, *result_type)
        signature = result_type[3] if len(result_type) > 3 else 'address'
        (directory / 'Fixture.sol').write_text(text)
        driver = directory / 'Check.lean'
        via_ir = 'false' if name.endswith('-legacy') else 'true'
        driver.write_text(f'''import Compiler.SolidityImport.Import
solidity_import tested from "{directory}" entry "Fixture.sol"
  using {{ evmVersion := "osaka", viaIR := {via_ir}, optimizerRuns := some 466, bytecodeHash := "none" }}
  contract C
  function checked({signature})
''')
        artifact = directory / 'Check.olean'
        result = subprocess.run(['lake', 'env', 'lean', str(driver), '-o', str(artifact)],
                                cwd=root, text=True, capture_output=True, timeout=300)
        log = result.stdout + result.stderr
        (directory / 'check.log').write_text(log)
        if expected is None:
            if result.returncode or not artifact.exists():
                raise SystemExit(f'{name}: positive control failed\n{log}')
            diagnostic = None
        else:
            marker, occurrence, construct, key = expected
            line, column = location(text, marker, occurrence)
            diagnostic = (f'Fixture.sol:{line}:{column}: {construct}: '
                          f'[solidity-import:unsupported] {MESSAGES[key]}')
            if result.returncode == 0 or artifact.exists() or diagnostic not in log:
                raise SystemExit(f'{name}: expected exact located rejection {diagnostic!r}\n{log}')
        results.append({'case': name, 'diagnostic': diagnostic,
                        'sourceSha256': hashlib.sha256(text.encode()).hexdigest()})
        (output / 'results.json').write_text(json.dumps(results, indent=2) + '\n')
        print(f'pass interface-static-call-{name}', flush=True)
    print(f'interface staticcall rejections passed: {output}')


if __name__ == '__main__':
    main()
