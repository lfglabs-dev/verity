"""Lowering checks for immutables.

Each case is imported on its own and the model is printed. An address immutable whose only write
in the deployment code is a top-level `NAME = address(this)` in a constructor body that always
runs must read as `Expr.immutable NAME`, be declared in `model.immutables`, and be installed by
the synthesized constructor from `Expr.contractAddress` (never read as `Expr.contractAddress`).
Any other immutable written in deployment code must read as `Expr.immutable NAME`, be declared in
`model.immutables`, and be installed by the synthesized constructor from an argument of its type,
in declaration order. One never written
whose inline initializer reads the deployment environment must be installed from that
initializer; one never written whose value the source fixes (no initializer, or a literal
one) must read as that value, and the check compares the literal. Writes count wherever
solc accepts them: `++`, `--` and `delete` too, in state-variable initializers and in
inheritance-specifier arguments. An initializer that reads an immutable runs before the
constructors, so it is rejected. A case passes only if the printed model matches exactly these
expectations; other inline initializers and enum-typed immutables keep a located rejection.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

HEADER = '// SPDX-License-Identifier: MIT\npragma solidity 0.8.34;\n\n'
PROFILE = 'using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }'
HEADER_076 = '// SPDX-License-Identifier: MIT\npragma solidity 0.7.6;\n\n'
PROFILE_076 = (
    'using { solc := "0.7.6+commit.7338295f", evmVersion := "istanbul", '
    'viaIR := false, optimizerRuns := none, bytecodeHash := "ipfs" }'
)
ADDR_MASK = (1 << 160) - 1

# name, source, roots, expected
# expected: ('model', argument immutables in declaration order, immutables not read as
#            `Expr.contractAddress`[, installed (name, initializer) pairs[, argument types
#            [, (immutable, literal word) pairs the source fixes, read as that literal]]]])
#        or ('reject', marker, construct, message)
CASES = [
    ('constructor-argument',
     'contract C {\n    address private immutable GUARD;\n'
     '    constructor(address guard_) { GUARD = guard_; }\n'
     '    function f() external view returns (bool) { return msg.sender == GUARD; }\n}\n',
     ['f()'], ('model', ['GUARD'], [])),
    ('self-top-level',
     'contract C {\n    address private immutable SELF;\n'
     '    constructor(uint256 x) { require(x != 0, "zero"); SELF = address(this); }\n'
     '    function f() external view returns (bool) { return address(this) == SELF; }\n}\n',
     ['f()'], ('model', [], [], [('SELF', 'Expr.contractAddress')])),
    ('self-inherited-base',
     'abstract contract Base {\n    address internal immutable SELF;\n'
     '    constructor() { SELF = address(this); }\n}\n'
     'contract C is Base {\n    function f() external view returns (address) { return SELF; }\n}\n',
     ['f()'], ('model', [], [], [('SELF', 'Expr.contractAddress')])),
    ('self-public-getter',
     'contract C {\n    address public immutable SELF;\n'
     '    constructor() { SELF = address(this); }\n}\n',
     ['SELF()'], ('model', [], [], [('SELF', 'Expr.contractAddress')])),
    ('self-inline-then-ctor',
     'contract C {\n    address private immutable SELF = address(1);\n'
     '    constructor() { SELF = address(this); }\n'
     '    function f() external view returns (address) { return SELF; }\n}\n',
     ['f()'], ('model', [], [], [('SELF', 'Expr.contractAddress')])),
    ('self-inline-payable',
     'contract C {\n    address payable private immutable SELF = payable(address(this));\n'
     '    function f() external view returns (address) { return SELF; }\n}\n',
     ['f()'], ('model', [], [],
               [('SELF', f'Expr.bitAnd (Expr.contractAddress) (Expr.literal {ADDR_MASK})')])),
    ('self-ctor-payable',
     'contract C {\n    address payable private immutable SELF;\n'
     '    constructor() { SELF = payable(address(this)); }\n'
     '    function f() external view returns (address) { return SELF; }\n}\n',
     ['f()'], ('model', ['SELF'], [], [], ['address'])),
    ('self-top-level-076',
     'contract C {\n    address private immutable SELF;\n'
     '    constructor() { SELF = address(this); }\n'
     '    function f() external view returns (address) { return SELF; }\n}\n',
     ['f()'], ('model', [], [], [('SELF', 'Expr.contractAddress')]),
     (HEADER_076, PROFILE_076)),
    ('self-conditional',
     'contract C {\n    address private immutable SELF;\n'
     '    constructor(bool flag_, address other_) {\n'
     '        if (flag_) { SELF = address(this); } else { SELF = other_; }\n    }\n'
     '    function f() external view returns (bool) { return address(this) == SELF; }\n}\n',
     ['f()'], ('model', ['SELF'], [])),
    ('self-assigned-twice',
     'contract C {\n    address private immutable SELF;\n'
     '    constructor(address other_) { SELF = other_; SELF = address(this); }\n'
     '    function f() external view returns (bool) { return address(this) == SELF; }\n}\n',
     ['f()'], ('model', ['SELF'], [])),
    # Writes other than a plain assignment count too: solc >= 0.8.21 accepts each of these.
    ('self-tuple-rewrite',
     'contract C {\n    address private immutable SELF;\n    uint256 private y;\n'
     '    constructor(address other_) { SELF = address(this); (SELF, y) = (other_, 1); }\n'
     '    function f() external view returns (bool) { return address(this) == SELF; }\n}\n',
     ['f()'], ('model', ['SELF'], [])),
    ('self-delete',
     'contract C {\n    address private immutable SELF;\n'
     '    constructor() { SELF = address(this); delete SELF; }\n'
     '    function f() external view returns (bool) { return address(this) == SELF; }\n}\n',
     ['f()'], ('model', ['SELF'], [])),
    # The assignment must run on every deployment: an early return or a modifier that skips
    # the body leaves the immutable zero.
    ('self-after-early-return',
     'contract C {\n    address private immutable SELF;\n'
     '    constructor(bool skip_) { if (skip_) return; SELF = address(this); }\n'
     '    function f() external view returns (bool) { return address(this) == SELF; }\n}\n',
     ['f()'], ('model', ['SELF'], [])),
    ('self-under-skipping-modifier',
     'contract C {\n    address private immutable SELF;\n'
     '    modifier unless(bool skip_) { if (!skip_) { _; } }\n'
     '    constructor(bool skip_) unless(skip_) { SELF = address(this); }\n'
     '    function f() external view returns (bool) { return address(this) == SELF; }\n}\n',
     ['f()'], ('model', ['SELF'], [])),
    ('self-through-local',
     'contract C {\n    address private immutable SELF;\n'
     '    constructor() { address me = address(this); SELF = me; }\n'
     '    function f() external view returns (bool) { return address(this) == SELF; }\n}\n',
     ['f()'], ('model', ['SELF'], [])),
    ('inherited-and-ordered',
     'abstract contract Base {\n    address internal immutable FIRST;\n'
     '    constructor(address first_) { FIRST = first_; }\n}\n'
     'contract C is Base {\n    address private immutable SECOND;\n    address private immutable SELF;\n'
     '    constructor(address first_, address second_) Base(first_) {\n'
     '        SECOND = second_;\n        SELF = address(this);\n    }\n'
     '    function f() external view returns (bool) {\n'
     '        return msg.sender == FIRST || msg.sender == SECOND || address(this) == SELF;\n    }\n}\n',
     ['f()'], ('model', ['FIRST', 'SECOND'], [], [('SELF', 'Expr.contractAddress')])),
    ('custom-error-guard',
     'contract C {\n    address private immutable GUARD;\n    uint256 private value;\n'
     '    error NotGuard(address caller);\n'
     '    constructor(address guard_) { GUARD = guard_; }\n'
     '    function set(uint256 x) external { require(msg.sender == GUARD, NotGuard(msg.sender)); value = x; }\n}\n',
     ['set(uint256)'], ('model', ['GUARD'], [])),
    # An inline `address(this)` initializer is evaluated by the synthesized constructor; the
    # read stays `Expr.immutable`, so no self-address assumption is made for it.
    ('inline-initializer',
     'contract C {\n    address private immutable SELF = address(this);\n'
     '    function f() external view returns (bool) { return address(this) == SELF; }\n}\n',
     ['f()'], ('model', [], [], [('SELF', 'Expr.contractAddress')])),
    # Scalar and contract-typed immutables written by a constructor are arguments of their type.
    ('scalar-arguments',
     'interface IT { function totalSupply() external view returns (uint256); }\n'
     'contract C {\n    uint256 private immutable A;\n    uint64 private immutable B;\n'
     '    uint8 private immutable D;\n    bool private immutable E;\n    bytes32 private immutable F;\n'
     '    int16 private immutable G;\n    IT private immutable H;\n    address payable private immutable P;\n'
     '    bytes4 private immutable Q;\n'
     '    constructor(uint256 a, uint64 b, uint8 d, bool e, bytes32 f, int16 g, IT h, address payable p,\n'
     '        bytes4 q) {\n'
     '        A = a; B = b; D = d; E = e; F = f; G = g; H = h; P = p; Q = q;\n    }\n'
     '    function f() external view returns (uint256, uint64, uint8, bool, bytes32, int16, address,\n'
     '        address, bytes4) {\n'
     '        return (A, B, D, E, F, G, address(H), P, Q);\n    }\n}\n',
     ['f()'], ('model', ['A', 'B', 'D', 'E', 'F', 'G', 'H', 'P', 'Q'], [], [],
               ['uint256', 'uintN 64', 'uintN 8', 'bool', 'bytes32', 'intN 16', 'address', 'address',
                'bytesN 4'])),
    # Any constructor write makes an argument: conditional, repeated, over an inline initializer.
    ('scalar-conditional-write',
     'contract C {\n    uint8 private immutable D;\n'
     '    constructor(uint8 d) { if (d > 18) { D = 18; } else { D = d; } }\n'
     '    function f() external view returns (uint8) { return D; }\n}\n',
     ['f()'], ('model', ['D'], [])),
    ('initializer-then-written',
     'contract C {\n    uint256 private immutable X = 1;\n'
     '    constructor(uint256 a) { X = a; X = X + 1; }\n'
     '    function f() external view returns (uint256) { return X; }\n}\n',
     ['f()'], ('model', ['X'], [])),
    ('initializer-environment',
     'contract C {\n    address private immutable OWNER = msg.sender;\n'
     '    uint256 private immutable CHAIN = block.chainid;\n'
     '    function f() external view returns (bool) { return msg.sender == OWNER && block.chainid == CHAIN; }\n}\n',
     ['f()'], ('model', [], [], [('OWNER', 'Expr.caller'), ('CHAIN', 'Expr.chainid')])),
    # Each root returns only the fixed immutable, so the literal in its body is that value.
    ('initializer-literal',
     'contract C {\n    uint256 private immutable SCALE = 1e6;\n'
     '    function f() external view returns (uint256) { return SCALE; }\n}\n',
     ['f()'], ('model', [], [], [], None, [('SCALE', 10**6)])),
    ('initializer-literal-bool',
     'contract C {\n    bool private immutable ON = true;\n'
     '    function f() external view returns (bool) { return ON; }\n}\n',
     ['f()'], ('model', [], [], [], None, [('ON', 1)])),
    ('initializer-literal-int',
     'contract C {\n    int16 private immutable NEG = -7;\n'
     '    function f() external view returns (int16) { return NEG; }\n}\n',
     ['f()'], ('model', [], [], [], None, [('NEG', 2**256 - 7)])),
    ('initializer-literal-bytes',
     'contract C {\n    bytes4 private immutable TAG = 0x12345678;\n'
     '    function f() external view returns (bytes4) { return TAG; }\n}\n',
     ['f()'], ('model', [], [], [], None, [('TAG', 0x12345678 << 224)])),
    ('never-written',
     'contract C {\n    uint256 private immutable UNSET;\n'
     '    function f() external view returns (uint256) { return UNSET; }\n}\n',
     ['f()'], ('model', [], [], [], None, [('UNSET', 0)])),
    # `++` and `--` are writes: deployed, `X = 1; X++` is 2 and an unchecked `--X` from 0 is
    # 2^256 - 1, neither the value the source alone fixes.
    ('increment-after-initializer',
     'contract C {\n    uint256 private immutable X = 1;\n'
     '    constructor() { X++; }\n'
     '    function f() external view returns (uint256) { return X; }\n}\n',
     ['f()'], ('model', ['X'], [])),
    ('decrement-unchecked',
     'contract C {\n    uint256 private immutable X;\n'
     '    constructor() { unchecked { --X; } }\n'
     '    function f() external view returns (uint256) { return X; }\n}\n',
     ['f()'], ('model', ['X'], [])),
    # A state variable's initializer may write an immutable (solc >= 0.8.21), and so may an
    # immutable's own initializer and an inheritance specifier's arguments.
    ('state-variable-initializer-write',
     'contract C {\n    uint256 private immutable A;\n    uint256 public x = (A = 5);\n'
     '    function f() external view returns (uint256) { return A; }\n}\n',
     ['f()'], ('model', ['A'], [])),
    ('state-variable-initializer-write-address',
     'contract C {\n    address private immutable A;\n'
     '    bool private set = (A = msg.sender) != address(0);\n'
     '    function f() external view returns (bool) { return msg.sender == A; }\n}\n',
     ['f()'], ('model', ['A'], [])),
    ('immutable-initializer-write',
     'contract C {\n    uint256 private immutable A;\n    uint256 private immutable B = (A = 5);\n'
     '    function f() external view returns (uint256) { return A; }\n}\n',
     ['f()'], ('model', ['A'], [])),
    ('inheritance-specifier-write',
     'abstract contract Base {\n    uint256 internal immutable X;\n}\n'
     'contract Arg {\n    constructor(uint256) {}\n}\n'
     'contract C is Base, Arg(Base.X = 5) {\n'
     '    function f() external view returns (uint256) { return X; }\n}\n',
     ['f()'], ('model', ['X'], [])),
    ('public-getter',
     'contract C {\n    uint64 public immutable START;\n'
     '    constructor(uint64 s) { START = s; }\n}\n',
     ['START()'], ('model', ['START'], [], [], ['uintN 64'])),
    # Initializers that read storage or need statements are not modeled: the read rejects.
    ('initializer-storage-rejected',
     'contract C {\n    uint256 private y = 5;\n    uint256 private immutable X = y;\n'
     '    function f() external view returns (uint256) { return X; }\n}\n',
     ['f()'], ('reject', 'X; }', 'Identifier', 'immutable state variable X is outside this slice')),
    ('initializer-hash-rejected',
     'contract C {\n    bytes32 private immutable H = keccak256(abi.encode(msg.sender));\n'
     '    function f() external view returns (bytes32) { return H; }\n}\n',
     ['f()'], ('reject', 'H; }', 'Identifier', 'immutable state variable H is outside this slice')),
    # Initializers run before the constructors: deployed, `B = A` is 0 here, not address(this).
    ('initializer-reads-immutable-rejected',
     'contract C {\n    address private immutable A;\n    address private immutable B = A;\n'
     '    constructor() { A = address(this); }\n'
     '    function f() external view returns (address) { return B; }\n}\n',
     ['f()'], ('reject', 'B; }', 'Identifier', 'immutable state variable B is outside this slice')),
    ('initializer-reads-immutable-through-helper-rejected',
     'contract C {\n    uint256 private immutable A = 4;\n    uint256 private immutable B = g();\n'
     '    function g() internal view returns (uint256) { return A; }\n'
     '    function f() external view returns (uint256) { return B; }\n}\n',
     ['f()'], ('reject', 'B; }', 'Identifier', 'immutable state variable B is outside this slice')),
    ('enum-rejected',
     'contract C {\n    enum K { A, B }\n    K private immutable KIND;\n'
     '    constructor(K k) { KIND = k; }\n'
     '    function f() external view returns (uint256) { return uint256(KIND); }\n}\n',
     ['f()'], ('reject', 'KIND); }', 'Identifier', 'immutable state variable KIND is outside this slice')),
    # solc 0.7.6 allows a constructor parameter named `this` (referencedDeclaration != -28 -> .argument).
    ('self-param-named-this-076',
     'contract C { address private immutable SELF; constructor(C this) { SELF = address(this); }\n'
     '    function f() external view returns (address) { return SELF; } }\n',
     ['f()'], ('model', ['SELF'], []), (HEADER_076, PROFILE_076)),
    # Code reads of self-address-installed immutables reject; shadowed parameter still passes.
    ('ctor-self-code-length-rejected',
     'contract C { address private immutable SELF; constructor() { SELF = address(this); }\n'
     '    function f() external view returns (uint256) { return SELF.code.length; } }\n',
     ['f()'], ('reject', 'SELF.code', 'MemberAccess', 'code length of an account that may be the executing contract is unsupported')),
    ('inline-self-code-length-rejected',
     'contract C { address private immutable SELF = address(this);\n'
     '    function f() external view returns (uint256) { return SELF.code.length; } }\n',
     ['f()'], ('reject', 'SELF.code', 'MemberAccess', 'code length of an account that may be the executing contract is unsupported')),
    ('ctor-self-codehash-rejected',
     'contract C { address private immutable SELF; constructor() { SELF = address(this); }\n'
     '    function f() external view returns (bytes32) { return SELF.codehash; } }\n',
     ['f()'], ('reject', 'SELF.codehash', 'MemberAccess', 'code hash of an account that may be the executing contract is unsupported')),
    ('inline-self-codehash-rejected',
     'contract C { address private immutable SELF = address(this);\n'
     '    function f() external view returns (bytes32) { return SELF.codehash; } }\n',
     ['f()'], ('reject', 'SELF.codehash', 'MemberAccess', 'code hash of an account that may be the executing contract is unsupported')),
    ('ctor-self-code-rejected',
     'contract C { address private immutable SELF; constructor() { SELF = address(this); }\n'
     '    function f() external view returns (uint256) { bytes memory b = SELF.code; return b.length; } }\n',
     ['f()'], ('reject', 'SELF.code', 'MemberAccess', 'code of an account that may be the executing contract is unsupported')),
    ('inline-payable-self-alias-code-length-rejected',
     'contract C { address payable private immutable P = payable(address(this));\n'
     '    function f() external view returns (uint256) { address a = P; return a.code.length; } }\n',
     ['f()'], ('reject', 'a.code', 'MemberAccess', 'code length of an account that may be the executing contract is unsupported')),
    ('shadowed-param-self-code-length',
     'contract C { address private immutable SELF = address(this);\n'
     '    function f(address SELF) external view returns (uint256) { return SELF.code.length; }\n'
     '    function g() external view returns (address) { return SELF; } }\n',
     ['f(address)', 'g()'], ('model', [], [], [('SELF', 'Expr.contractAddress')])),
    ('same-name-private-self-and-arg',
     'abstract contract Q { address private immutable A; constructor() { A = address(this); }\n'
     '    function q() public view returns (address) { return A; } }\n'
     'contract C is Q { address private immutable A; constructor(address a) { A = a; }\n'
     '    function c() external view returns (address) { return A; }\n'
     '    function clen() external view returns (uint256) { return A.code.length; } }\n',
     ['q()', 'c()', 'clen()'], ('model', ['A__1'], [], [('A', 'Expr.contractAddress')])),
    ('same-name-private-both-self',
     'abstract contract Q { address private immutable A; constructor() { A = address(this); }\n'
     '    function q() public view returns (address) { return A; } }\n'
     'contract C is Q { address private immutable A; constructor() { A = address(this); }\n'
     '    function c() external view returns (address) { return A; } }\n',
     ['q()', 'c()'], ('model', [], [], [('A', 'Expr.contractAddress'), ('A__1', 'Expr.contractAddress')])),
    ('same-name-private-base-self-code-length-rejected',
     'abstract contract Q { address private immutable A; constructor() { A = address(this); }\n'
     '    function qlen() public view returns (uint256) { return A.code.length; } }\n'
     'contract C is Q { address private immutable A; constructor(address a) { A = a; }\n'
     '    function c() external view returns (address) { return A; } }\n',
     ['qlen()', 'c()'], ('reject', 'A.code', 'MemberAccess', 'code length of an account that may be the executing contract is unsupported')),
    ('ctor-payable-self-code-length-rejected',
     'contract C { address payable immutable A; constructor() { A = payable(address(this)); }\n'
     '    function f() external view returns (uint256) { return A.code.length; } }\n',
     ['f()'], ('reject', 'A.code', 'MemberAccess', 'code length of an account that may be the executing contract is unsupported')),
    ('ctor-contract-this-code-length-rejected',
     'contract C { C immutable ME; constructor() { ME = this; }\n'
     '    function f() external view returns (uint256) { return address(ME).code.length; } }\n',
     ['f()'], ('reject', 'address(ME).code', 'MemberAccess', 'code length of an account that may be the executing contract is unsupported')),
    ('inline-self-conditional-overwrite-code-length-rejected',
     'contract C { address immutable A = address(this); constructor(bool b, address a) { if (b) A = a; }\n'
     '    function f() external view returns (uint256) { return A.code.length; } }\n',
     ['f()'], ('reject', 'A.code', 'MemberAccess', 'code length of an account that may be the executing contract is unsupported')),
]


def location(text, marker):
    start = text.index(marker)
    before = text.encode()[:len(text[:start].encode())]
    line = before.count(b'\n') + 1
    column = len(before) - (before.rfind(b'\n') + 1) + 1
    return line, column


def expected_lines(unknown, selves, installed=(), types=None, fixed=()):
    lines = [f'immutable {name} {i}' for i, name in enumerate(unknown)]
    lines += [f'installed {name} {init}' for name, init in installed]
    lines += [f'argument-type {name} {ty}' for name, ty in zip(unknown, types or [])]
    lines.append(f'constructor {"some" if unknown or installed else "none"}')
    lines += [f'reads-immutable {name}' for name in unknown]
    lines += [f'reads-immutable {name}' for name, _ in installed]
    lines += [f'not-read-as-immutable {name}' for name in list(selves) + [n for n, _ in fixed]]
    lines += [f'fixed-value {name} {value} true' for name, value in fixed]
    lines.append(f'reads-contract-address {"true" if selves else "any"}')
    return lines


def driver(directory, roots, unknown, selves, installed=(), types=None, fixed=(),
           profile=PROFILE):
    names = json.dumps(unknown + [name for name, _ in installed] + selves + [n for n, _ in fixed])
    fixed_values = '\n'.join(
        f'  IO.println s!"fixed-value {name} {value} '
        f'{{if (body.splitOn "Expr.literal {value}").length > 1 then "true" else "false"}}"'
        for name, value in fixed)
    installed_names = json.dumps([name for name, _ in installed])
    typed = 'true' if types else 'false'
    functions = '\n'.join(f'  function {root}' for root in roots)
    return f'''import Compiler.SolidityImport.Import
open Compiler.CompilationModel
solidity_import tested from "{directory}" entry "Fixture.sol"
  {profile}
  contract C
{functions}
#eval show IO Unit from do
  let m := tested.model
  let params := (m.constructor.map (·.params)).getD []
  let mut i := 0
  for imm in m.immutables do
    if ({installed_names} : List String).contains imm.name then
      IO.println s!"installed {{imm.name}} {{(repr imm.init).pretty 1000000}}"
      continue
    unless (repr imm.init).pretty == (repr (Expr.constructorArg i)).pretty do
      throw (IO.userError s!"immutable {{imm.name}} is not installed from argument {{i}}")
    let some p := params[i]? | throw (IO.userError s!"no constructor parameter {{i}}")
    unless p.name == imm.name && (repr p.ty).pretty == (repr imm.ty).pretty do
      throw (IO.userError s!"constructor parameter {{i}} is not immutable {{imm.name}}")
    IO.println s!"immutable {{imm.name}} {{i}}"
    i := i + 1
  for imm in m.immutables do
    unless ({installed_names} : List String).contains imm.name do
      if {typed} then
        IO.println s!"argument-type {{imm.name}} {{(repr imm.ty).pretty}}"
  unless params.length == i do throw (IO.userError "constructor takes extra arguments")
  IO.println s!"constructor {{if m.constructor.isSome then "some" else "none"}}"
  -- One line: a wrapped `Expr.literal` and its value would not match the searches below.
  let body := (repr (m.functions.map (·.body))).pretty 1000000
  for name in ({names} : List String) do
    if (body.splitOn s!"Expr.immutable \\"{{name}}\\"").length > 1 then
      IO.println s!"reads-immutable {{name}}"
    else
      IO.println s!"not-read-as-immutable {{name}}"
  IO.println s!"reads-contract-address {{if (body.splitOn "Expr.contractAddress").length > 1 then "true" else "false"}}"
{fixed_values}
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    root = Path.cwd()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='immutable-lowering-', dir=root / '.lake')))
    output.mkdir(parents=True, exist_ok=True)
    results = []
    for entry in CASES:
        name, body, roots, expected = entry[:4]
        header, profile = entry[4] if len(entry) > 4 else (HEADER, PROFILE)
        if args.only and args.only != name:
            continue
        directory = output / name
        directory.mkdir()
        text = header + body
        (directory / 'Fixture.sol').write_text(text)
        unknown, selves = (expected[1], expected[2]) if expected[0] == 'model' else ([], [])
        installed = expected[3] if expected[0] == 'model' and len(expected) > 3 else []
        types = expected[4] if expected[0] == 'model' and len(expected) > 4 else None
        fixed = expected[5] if expected[0] == 'model' and len(expected) > 5 else []
        (directory / 'Check.lean').write_text(
            driver(directory, roots, unknown, selves, installed, types, fixed, profile))
        result = subprocess.run(['lake', 'env', 'lean', str(directory / 'Check.lean')],
                                cwd=root, text=True, capture_output=True, timeout=600)
        log = result.stdout + result.stderr
        (directory / 'check.log').write_text(log)
        if expected[0] == 'model':
            if result.returncode:
                raise SystemExit(f'{name}: import failed\n{log}')
            seen = [line for line in log.splitlines() if line.split(' ')[0] in (
                'immutable', 'installed', 'argument-type', 'constructor', 'reads-immutable',
                'not-read-as-immutable', 'reads-contract-address', 'fixed-value')]
            want = expected_lines(unknown, selves, installed, types, fixed)
            got = [line.replace('Compiler.CompilationModel.', '').replace('ParamType.', '')
                   for line in seen if not (line.startswith('reads-contract-address') and
                                            want[-1].endswith('any'))]
            want = [line for line in want if not line.endswith(' any')]
            # Argument indices fix the order; the model lists every immutable in one order.
            if sorted(got) != sorted(want):
                raise SystemExit(f'{name}: lowering differs\n  want {want}\n  got  {got}\n{log}')
            diagnostic = None
        else:
            _, marker, construct, message = expected
            line, column = location(text, marker)
            diagnostic = f'Fixture.sol:{line}:{column}: {construct}: [solidity-import:unsupported] {message}'
            if result.returncode == 0 or diagnostic not in log:
                raise SystemExit(f'{name}: expected exact located rejection {diagnostic!r}\n{log}')
        results.append({'case': name, 'diagnostic': diagnostic,
                        'sourceSha256': hashlib.sha256(text.encode()).hexdigest()})
        (output / 'results.json').write_text(json.dumps(results, indent=2) + '\n')
        print(f'pass immutable-lowering-{name}', flush=True)
    print(f'immutable lowering checks passed: {output}')


if __name__ == '__main__':
    main()
