"""Small typed source programs; solc/EVM supplies the expected behavior."""
from concurrent.futures import ThreadPoolExecutor
import copy
import json
from pathlib import Path
import random
import re

from .engine import campaign, write_json


def initcode_execution_programs(seed=2500, random_cases=16):
    """Two bytecode variants returning the same payload on the real EVM.

    The pinned variant uses PUSH0 and an eleven-byte prefix; the expanded
    variant uses PUSH1 0 and a thirteen-byte prefix, with offsets adjusted.
    This tests initcode execution, not importer or whole-deployment support.
    """
    rng = random.Random(seed)
    lengths = [0, 1, 31, 32, 33, 63, 64, 65, 255, 256, 257, 512]
    lengths += [rng.randrange(513) for _ in range(random_cases)]
    prefixes = [('midnight', bytes.fromhex('600b380380600b5f395ff3')),
                ('push1-zero', bytes.fromhex('600d380380600d6000396000f3'))]
    programs = []
    for index, length in enumerate(lengths):
        # Avoid EIP-3541 failure when checking execution's returned bytes by
        # observing deployed code. Deposit failures are a separate world rule.
        payload = bytes([0] + [rng.randrange(256) for _ in range(length - 1)]) if length else b''
        for variant, prefix in prefixes:
            assert prefix[1] == len(prefix)
            programs.append({'id': f'{index}-{variant}', 'group': index, 'variant': variant,
                             'fuel': 16, 'code': list(prefix + payload), 'payload': list(payload)})
    return programs


def expression(rng, depth, bits):
    if depth == 0 or rng.randrange(4) == 0:
        return {"kind": rng.choice(["x", "y", "literal"]), "value": rng.choice([0, 1, 2, (1 << bits) - 1])}
    return {"kind": "binary", "op": rng.choice(["+", "-", "*", "/"]),
            "left": expression(rng, depth - 1, bits), "right": expression(rng, depth - 1, bits)}


def render_expr(node, bits, x="x", y="y"):
    ty = f"uint{bits}"
    if node["kind"] == "binary":
        return f'({render_expr(node["left"], bits, x, y)} {node["op"]} {render_expr(node["right"], bits, x, y)})'
    if node["kind"] == "literal":
        return f'{ty}({node["value"]})'
    return f'{ty}({x if node["kind"] == "x" else y})'


def source(spec):
    bits = spec["bits"]
    x = "_verity_slice_tmp_0" if spec["renamed"] else "x"
    member = "tmp_0" if spec.get("projection_collision") else "maturity"
    market = "_verity_slice" if spec.get("projection_collision") else "m"
    expr = render_expr(spec["expression"], bits, x)
    guard = ""
    error_declaration = ""
    def guard_call(left, right):
        if "require_error" in spec:
            name = spec["require_error"]
            arguments = f"{left}, {right}" if spec["error_arguments"] else ""
            return f'require({left} > {right}, {name}({arguments}));'
        message = json.dumps(spec["require_message"], ensure_ascii=False)
        return f'require({left} > {right}, unicode{message});'
    has_guard = spec.get("require_message") is not None or "require_error" in spec
    if "require_error" in spec:
        parameters = "uint256 left, uint256 right" if spec["error_arguments"] else ""
        error_declaration = f'error {spec["require_error"]}({parameters});'
    if has_guard:
        guard = guard_call(x, "y")
    helper = ""
    if spec["helper"]:
        guard_helper = ""
        if has_guard:
            guard_helper = f'''function check(uint256 x, uint256 y) internal pure returns (uint256) {{
        {guard_call("x", "y")}
        return x;
    }}'''
            guard = f'uint256 checked = L.check({x}, y);'
        helper = f'''library L {{
    {guard_helper}
    function work(uint{bits} x, uint{bits} y) internal pure returns (uint{bits}) {{
        return {render_expr(spec['expression'], bits)};
    }}
}}'''
        expr = f"L.work(uint{bits}({x}), uint{bits}(y))"
    return f'''// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;
struct Mkt {{ uint256 ignored; uint128[] ignoredArray; uint256 {member}; }}
{error_declaration}
{helper}
contract C {{
    function f(Mkt memory {market}, uint256 {x}, uint256 y) external pure returns (uint256, uint256, uint256) {{
        {guard}
        uint256 stamp = {market}.{member};
        uint{bits} a = {expr};
        uint{bits} b = stamp < {x} ? a : uint{bits}(y);
        return (uint256(a), uint256(b), stamp);
    }}
}}
'''


def write_program(directory, spec):
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "Slice.sol").write_text(source(spec))
    write_json(directory / "program.json", spec)
    config = {"project": ".", "entry": "Slice.sol", "contract": "C", "function": "f",
              "param_types": ["struct Mkt", "uint256", "uint256"],
              "variables": {"x": 256, "y": 256, "maturity": 256},
              "arguments": {"_verity_slice.tmp_0" if spec.get("projection_collision") else "m.maturity": "maturity", "_verity_slice_tmp_0" if spec["renamed"] else "x": "x", "y": "y"},
              "storage": [], "corpus": "corpus.json"}
    write_json(directory / "fixture.json", config)
    write_json(directory / "corpus.json", [{"name": "zero", "x": "0", "y": "0", "maturity": "0"},
               {"name": "small", "x": "3", "y": "2", "maturity": "7"},
               {"name": "wrap-product", "x": str(1 << 128), "y": str(1 << 128), "maturity": "1"}])
    return directory / "fixture.json"


def smaller_expressions(node):
    if node["kind"] == "binary":
        yield node["left"]
        yield node["right"]
        for field in ("left", "right"):
            for replacement in smaller_expressions(node[field]):
                result = copy.deepcopy(node)
                result[field] = replacement
                yield result
    if node != {"kind": "literal", "value": 0}:
        yield {"kind": "literal", "value": 0}


def generated_program(output, count, cases, seed, i, tree, bits):
    """Run the three equivalent forms of program i; stop at its first divergence."""
    reports = []
    reference = None
    for variant in (0, 1, 2):
        spec = {"bits": bits, "expression": tree, "renamed": variant == 1, "helper": variant != 0, "projection_collision": variant == 2}
        if count <= i < 2 * count:
            spec["require_message"] = ["", "échec", "x" * 33][(i - count) % 3]
        elif i >= 2 * count:
            kind = (i - 2 * count) % 3
            spec["require_error"] = ["EmptyFailure", "Failure", "AnErrorWhoseSignatureCrossesAThirtyTwoByteWordBoundary"][kind]
            spec["error_arguments"] = kind != 0
        directory = output / f"program-{i}-{variant}"
        fixture = write_program(directory, spec)
        report = campaign(fixture, directory / "run", cases, seed + i)
        reports.append({"program": i, "variant": variant, **{k: v for k, v in report.items() if k != "divergences"}})
        if report["divergences"]:
            return reports, report["divergences"]
        # Renaming + helper extraction must preserve the observed behavior.
        rows = (directory / "run/out/source.txt").read_text()
        if reference is not None and reference != rows:
            divergence = {"metamorphic": str(directory), "reference": str(reference_dir),
                          "rows": [{"line": k, "reference": a, "variant": b} for k, (a, b)
                                   in enumerate(zip(reference.splitlines(), rows.splitlines())) if a != b]}
            return reports, [divergence]
        reference, reference_dir = rows, directory
    return reports, []


def generated_campaign(output, count, cases, seed, jobs=1):
    output = Path(output).resolve()
    output.mkdir(parents=True, exist_ok=True)
    rng = random.Random(seed)
    # Draw every program first so the generated corpus does not depend on --jobs.
    programs = []
    # Preserve every original arithmetic program, then add guarded programs.
    # Each guarded program retains all three equivalent extraction/name forms.
    for i in range(3 * count):
        bits = [8, 16, 128, 248, 256][i % 5]
        tree = expression(rng, 2, bits)
        # First five explicitly exercise each checked width, especially uint248.
        if i < 5:
            tree = {"kind": "binary", "op": "*", "left": {"kind": "x"}, "right": {"kind": "y"}}
        programs.append((i, tree, bits))
    # Programs are independent; each one's metamorphic variants stay sequential.
    reports = []
    with ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        futures = [pool.submit(generated_program, output, count, cases, seed, i, tree, bits)
                   for i, tree, bits in programs]
        try:
            for future in futures:
                program_reports, divergences = future.result()
                reports.extend(program_reports)
                write_json(output / "program-results.json", reports)
                if divergences:
                    # Only the reported (first in program order) divergence is archived;
                    # concurrent workers never share this file.
                    if "metamorphic" in divergences[0]:
                        write_json(output / "metamorphic-divergence.json", divergences[0])
                    return {"programs": len(reports), "divergences": divergences}
        finally:
            for future in futures:
                future.cancel()
    return {"programs": len(reports), "cases": sum(r["cases"] for r in reports), "divergences": []}


def stateful_scalar_source(original, variant):
    """Equivalent source forms for the handwritten scalar sequence instrument.

    These are not accepted-import claims. Each form is compiled by solc and
    compared to the same model on identical generated transaction sequences.
    """
    if variant == 'baseline':
        return original
    event_line = '        emit Changed(old, value);\n'
    if event_line in original:
        if original.count(event_line) != 1:
            raise ValueError('nonunique event source anchor')
        plain = original.replace(event_line, '')
        return stateful_scalar_source(plain, variant).replace(
            'return old;', 'emit Changed(old, value); return old;')
    before = '''        old = stored;
        stored = value;
        return old;'''
    replacements = {
        'scoped': '''        { uint256 previous = stored; old = previous; }
        { uint256 next = value; stored = next; }
        return old;''',
        'early-return': '''        old = stored;
        if (value == 0) { stored = 0; return old; }
        stored = value;
        return old;''',
    }
    if variant not in replacements or original.count(before) != 1:
        raise ValueError('unknown stateful variant or nonunique source anchor')
    return original.replace(before, replacements[variant])


def stateful_environment_source(original, variant):
    """Equivalent context reads, each imported from its own generated source."""
    if variant == 'baseline':
        return original
    before = 'return (msg.sender, address(this), block.timestamp, block.number, block.chainid);'
    if original.count(before) != 1:
        raise ValueError('nonunique environment return anchor')
    if variant == 'bindings':
        return original.replace(before, '''address sender = msg.sender;
        address self = address(this);
        uint256 timestamp = block.timestamp;
        uint256 number = block.number;
        uint256 chain = block.chainid;
        return (sender, self, timestamp, number, chain);''')
    if variant == 'helpers':
        library = '''library EnvironmentContext {
    function sender() internal view returns (address) { return msg.sender; }
    function self() internal view returns (address) { return address(this); }
    function timestamp() internal view returns (uint256) { return block.timestamp; }
    function number() internal view returns (uint256) { return block.number; }
    function chain() internal view returns (uint256) { return block.chainid; }
}
'''
        return original.replace('contract SequenceFixture {', library + 'contract SequenceFixture {').replace(
            before, 'return (EnvironmentContext.sender(), EnvironmentContext.self(), EnvironmentContext.timestamp(), EnvironmentContext.number(), EnvironmentContext.chain());')
    raise ValueError('unknown environment variant: ' + variant)


def stateful_empty_revert_source(original, variant):
    """Equivalent bare-revert programs, including persisted/rolled-back writes."""
    if variant == 'baseline':
        return original
    if variant == 'renamed':
        return original.replace('next', 'replacement').replace('saved', 'stored')
    if variant == 'expression':
        old = 'if (next % 2 != 0) revert();'
        if original.count(old) != 1:
            raise ValueError('nonunique empty-revert variant anchor')
        return original.replace(old, 'if ((next & 1) == 1) revert();')
    raise ValueError('unknown empty-revert program variant')


def stateful_event_nested_mapping_read_source(original, variant):
    """Equivalent event programs over nested struct-mapping reads; event names are kept."""
    if variant == 'baseline':
        return original
    if variant == 'renamed':
        renamed = original
        for old, new in (('next', 'replacement'), ('saved', 'stored'), ('owner', 'holder'),
                         ('key', 'peer'), ('groups', 'pools'), ('entries', 'items')):
            renamed = re.sub(rf'\b{old}\b', new, renamed)
        return renamed
    if variant == 'expanded':
        replacements = [
            ('emit Updated(owner, key, groups[owner].entries[key].rate);',
             'uint88 rate = groups[owner].entries[key].rate;\n'
             '        emit Updated(owner, key, rate);'),
            ('uint256 pick = next % 4;', 'uint256 pick = next & 3;'),
        ]
        expanded = original
        for old, new in replacements:
            if expanded.count(old) != 1:
                raise ValueError(f'nonunique event nested mapping variant anchor: {old}')
            expanded = expanded.replace(old, new)
        return expanded
    raise ValueError('unknown event nested mapping program variant')


def stateful_dynamic_revert_string_source(original, variant):
    """Equivalent computed `Error(string)` programs: renamed bindings, and the
    messages spelled through `string memory` locals and `string.concat`."""
    if variant == 'baseline':
        return original
    if variant == 'renamed':
        # Rename identifiers only: string literals are part of the observable payload.
        names = {'next': 'replacement', 'saved': 'stored', 'reason': 'why',
                 'toHexString': 'hexOf', 'buffer': 'digits'}
        token = r'//[^\n]*|"(?:\\.|[^"\\])*"|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: names.get(m.group(0), m.group(0)), original)
    if variant == 'expanded':
        replacements = {
            'revert(string(abi.encodePacked("one mod five: ", bytes32(next))));':
            'string memory oneMessage = string(abi.encodePacked("one mod five: ", bytes32(next)));\n'
            '            revert(oneMessage);',
            'string.concat("two mod five ", "rejected")': 'string(abi.encodePacked("two mod five rejected"))',
            'revert(string(abi.encodePacked("fail ", saved)));':
            'string memory failMessage = string(abi.encodePacked("fail ", saved));\n'
            '        revert(failMessage);',
        }
        expanded = original
        for old, new in replacements.items():
            if expanded.count(old) != 1:
                raise ValueError('nonunique dynamic-revert-string variant anchor')
            expanded = expanded.replace(old, new)
        return expanded
    raise ValueError('unknown dynamic-revert-string program variant')


def stateful_custom_error_fixed_bytes_source(original, variant):
    """Equivalent `bytesN` custom-error programs; error names (selectors) are kept."""
    if variant == 'baseline':
        return original
    if variant == 'renamed':
        renamed = original
        for old, new in (('next', 'replacement'), ('saved', 'stored'), ('selector', 'sel'),
                         ('tag', 'marker'), ('prefix', 'lead'), ('head', 'top'),
                         ('tail', 'rest')):
            renamed = re.sub(rf'\b{old}\b', new, renamed)
        return renamed
    if variant == 'expanded':
        replacements = [
            ('bytes4 selector = bytes4(bytes32(next));',
             'bytes4 selector = bytes4(uint32(next >> 224));'),
            ('bytes1 tag = bytes1(bytes32(next << 248));', 'bytes1 tag = bytes1(uint8(next));'),
            ('if (next % 4 == 1) {', 'if (next & 3 == 1) {'),
            ('revert LockedSelector(bytes4(0xdeadbeef));',
             'bytes4 locked = bytes4(0xdeadbeef);\n        revert LockedSelector(locked);'),
            ('saved = saved + 1;', 'saved += 1;'),
        ]
        expanded = original
        for old, new in replacements:
            if expanded.count(old) != 1:
                raise ValueError(f'nonunique custom-error fixed-bytes variant anchor: {old}')
            expanded = expanded.replace(old, new)
        return expanded
    raise ValueError('unknown custom-error fixed-bytes program variant')


def stateful_string_event_param_source(original, variant):
    """Equivalent non-indexed `string` event programs; event names (topics) are kept."""
    if variant == 'baseline':
        return original
    if variant == 'renamed':
        renamed = original
        for old, new in (('next', 'replacement'), ('saved', 'stored'), ('text', 'message'),
                         ('id', 'key')):
            renamed = re.sub(rf'\b{old}\b', new, renamed)
        return renamed
    if variant == 'expanded':
        replacements = [
            ('emit Labeled(uint64(next), "a literal label longer than one thirty-two byte word");',
             'string memory longLabel = "a literal label longer than one thirty-two byte word";\n'
             '        uint64 narrowed = uint64(next);\n'
             '        emit Labeled(narrowed, longLabel);'),
            ('emit Pair(string.concat("<", text, ">"), amount, text);',
             'string memory wrapped = string(abi.encodePacked("<", text, ">"));\n'
             '        emit Pair(wrapped, amount, text);'),
            ('emit Noted(text, saved, string.concat(text, text));',
             'string memory doubled = string(abi.encodePacked(text, text));\n'
             '        emit Noted(text, saved, doubled);'),
        ]
        expanded = original
        for old, new in replacements:
            if expanded.count(old) != 1:
                raise ValueError(f'nonunique string event variant anchor: {old}')
            expanded = expanded.replace(old, new)
        return expanded
    raise ValueError('unknown string event program variant')


def stateful_signed_custom_error_source(original, variant):
    """Equivalent signed custom-error programs; error names (selectors) are kept."""
    if variant == 'baseline':
        return original
    if variant == 'renamed':
        renamed = original
        for old, new in (('next', 'replacement'), ('saved', 'stored'), ('wide', 'word'),
                         ('cast', 'narrowed'), ('low', 'bottom'), ('mid', 'middle'),
                         ('odd', 'third'), ('downcasted', 'result'), ('toInt104', 'narrowTo104')):
            renamed = re.sub(rf'\b{old}\b', new, renamed)
        return renamed
    if variant == 'expanded':
        replacements = [
            ('int8 low = int8(wide);', 'int8 low = int8(int256(next));'),
            ('int104 mid = int104(wide >> 8);', 'int256 shifted = wide >> 8;\n        int104 mid = int104(shifted);'),
            ('if (next % 4 == 2) {', 'if (next & 3 == 2) {'),
            ('revert Bounds(type(int256).min, -1);',
             'int256 lo = type(int256).min;\n            int64 hi = -1;\n            revert Bounds(lo, hi);'),
            ('revert Narrow(type(int8).min, type(int104).max, -8388608);',
             'int8 a = type(int8).min;\n        int104 b = type(int104).max;\n        int24 c = type(int24).min;\n        revert Narrow(a, b, c);'),
        ]
        expanded = original
        for old, new in replacements:
            if expanded.count(old) != 1:
                raise ValueError(f'nonunique signed custom-error variant anchor: {old}')
            expanded = expanded.replace(old, new)
        return expanded
    raise ValueError('unknown signed custom-error program variant')


def stateful_interface_static_call_source(original, variant):
    """Equivalent typed-interface staticcall programs over the same call sequence."""
    if variant == 'baseline':
        return original
    if variant == 'renamed':
        renamed = original
        for old, new in (('IPriceOracle', 'IQuoteSource'), ('oracle', 'feed'), ('value', 'answer'),
                         ('saved', 'stash'), ('observed', 'latest'), ('quote', 'fetch'),
                         ('first', 'left'), ('second', 'right')):
            renamed = re.sub(rf'\b{old}\b', new, renamed)
        return renamed
    if variant == 'expanded':
        replacements = [
            ("""        uint256 value = IPriceOracle(oracle).price();
        return value;
    }

    function record""", """        address target = oracle;
        uint256 value;
        value = IPriceOracle(target).price();
        uint256 result = value;
        return result;
    }

    function record"""),
            ("""        saved = next;
        uint256 value = IPriceOracle(oracle).price();
        observed = value;""", """        saved = next;
        uint256 value = IPriceOracle(oracle).price();
        observed = value + 0;"""),
            ("if (reject % 2 != 0) revert();", "if ((reject & 1) == 1) { revert(); }"),
            ("return quote(first) + quote(second);", """uint256 head = quote(first);
        uint256 tail = quote(second);
        return head + tail;"""),
        ]
        expanded = original
        for old, new in replacements:
            if expanded.count(old) != 1:
                raise ValueError('nonunique interface staticcall variant anchor')
            expanded = expanded.replace(old, new)
        return expanded
    raise ValueError('unknown interface staticcall program variant')


def stateful_interface_word_static_call_source(original, variant):
    """Equivalent typed-interface word staticcall programs over one call sequence.

    Observable names stay fixed: root functions and the custom error. The
    expanded variant moves each call between whole-statement, short-circuit and
    `require`-condition placements without changing Solidity's evaluation order.
    """
    if variant == 'baseline':
        return original
    if variant == 'renamed':
        renamed = original
        for old, new in (('IWordOracle', 'IWordSource'), ('oracle', 'feed'), ('value', 'answer'),
                         ('saved', 'stash'), ('label', 'mark'), ('ok', 'pass'),
                         ('pick', 'choose'), ('first', 'left'), ('second', 'right'),
                         ('account', 'who'), ('next', 'given'), ('flag', 'toggle'),
                         ('Mode', 'Kind'), ('mode', 'kind'), ('raw', 'ordinal')):
            renamed = re.sub(rf'\b{old}\b', new, renamed)
        return renamed
    if variant == 'expanded':
        replacements = [
            ("""        bytes4 value = IWordOracle(oracle).prefix();
        return value;""", """        address target = oracle;
        bytes4 value;
        value = IWordOracle(target).prefix();
        return value;"""),
            ("""        int256 value = IWordOracle(oracle).signedWord();
        return value;""", """        address target = oracle;
        int256 value;
        value = IWordOracle(target).signedWord();
        return value;"""),
            ("""        bool ok = IWordOracle(oracle).allowed(account);
        return ok;""", """        address target = oracle;
        bool ok;
        ok = IWordOracle(target).allowed(account);
        return ok;"""),
            ("require(oracle == address(0) || IWordOracle(oracle).allowed(msg.sender), Gated(next));",
             """if (oracle != address(0)) {
            require(IWordOracle(oracle).allowed(msg.sender), Gated(next));
        }"""),
            ("bool ok = next % 2 == 0 && IWordOracle(oracle).allowed(account);", """bool ok = false;
        if (next % 2 == 0) {
            ok = IWordOracle(oracle).allowed(account);
        }"""),
            ("        IWordOracle(oracle).quote(7, tag);", "        uint256 ignored = IWordOracle(oracle).quote(7, tag);"),
            ("IWordOracle(oracle).tagOf(account, flag);", "IWordOracle(oracle).tagOf(account, flag == true);"),
            ("saved = IWordOracle(oracle).quoteMode(amount, IWordOracle.Mode.High);",
             """IWordOracle.Mode constantMode = IWordOracle.Mode.High;
        uint256 pinned = IWordOracle(oracle).quoteMode(amount, constantMode);
        saved = pinned;"""),
            ("bool ok = IWordOracle(first).allowed(second) || IWordOracle(second).allowed(first);",
             """bool ok = IWordOracle(first).allowed(second);
        if (!ok) {
            ok = IWordOracle(second).allowed(first);
        }"""),
        ]
        expanded = original
        for old, new in replacements:
            if expanded.count(old) != 1:
                raise ValueError('nonunique interface word staticcall variant anchor')
            expanded = expanded.replace(old, new)
        return expanded
    raise ValueError('unknown interface word staticcall program variant')


def stateful_create2_struct_emit_source(original, variant):
    """Equivalent CREATE2 code-storage and struct-event programs over one sequence.

    Observable names stay fixed: root functions, events, the custom error, and
    the struct types named by the model driver's signatures.
    """
    if variant == 'baseline':
        return original
    if variant == 'renamed':
        renamed = original
        for old, new in (('CodeStore', 'PointerStore'), ('PREFIX', 'HEADER'), ('store', 'persist'),
                         ('created', 'seen'), ('deployed', 'created'), ('code', 'initcode'),
                         ('total', 'tally'), ('pointer', 'target'), ('spec', 'config'),
                         ('leg', 'part'), ('salt', 'seed'), ('index', 'position'), ('id', 'key'),
                         ('tag', 'label'), ('owner', 'holder'), ('legs', 'parts'),
                         ('token', 'asset'), ('weight', 'amount'), ('deadline', 'expiry')):
            renamed = re.sub(rf'\b{old}\b', new, renamed)
        return renamed
    if variant == 'expanded':
        replacements = [
            ("bytes memory code = abi.encodePacked(PREFIX, abi.encode(spec));",
             """bytes memory payload = abi.encode(spec);
        bytes memory code = bytes.concat(PREFIX, payload);"""),
            ("deployed := create2(0, add(code, 0x20), mload(code), salt)",
             "deployed := create2(0, add(0x20, code), mload(code), salt)"),
            ("require(deployed != address(0), DeploymentFailed());",
             "if (deployed == address(0)) revert DeploymentFailed();"),
            ("id = keccak256(abi.encode(spec));", """bytes32 digest = keccak256(abi.encode(spec));
        id = digest;"""),
            ("total += 1;", "total = total + 1;"),
            ("emit LegStored(pointer, leg, index);", """uint256 position = index;
        emit LegStored(pointer, leg, position);"""),
        ]
        expanded = original
        for old, new in replacements:
            if expanded.count(old) != 1:
                raise ValueError('nonunique CREATE2/struct-event variant anchor')
            expanded = expanded.replace(old, new)
        return expanded
    raise ValueError('unknown CREATE2/struct-event program variant')


def stateful_extcodehash_source(original, variant):
    """Equivalent `<address>.codehash` programs over one sequence.

    Observable names stay fixed: root functions and the custom error (its
    selector is the revert payload).
    """
    if variant == 'baseline':
        return original
    if variant == 'renamed':
        renamed = original
        for old, new in (('requireBound', 'checkBound'), ('BOUND_CODEHASH', 'EXPECTED_HASH'),
                         ('EMPTY_CODEHASH', 'NO_CODE_HASH'), ('account', 'target'),
                         ('found', 'observed'), ('left', 'first'), ('right', 'second'),
                         ('checks', 'count'), ('last', 'latest'), ('seen', 'hashes')):
            renamed = re.sub(rf'\b{old}\b', new, renamed)
        return renamed
    if variant == 'expanded':
        replacements = [
            ('if (account.codehash != BOUND_CODEHASH) revert UnboundCode();',
             """bytes32 actual = account.codehash;
        if (!(actual == BOUND_CODEHASH)) revert UnboundCode();""", 2),
            ('return left.codehash == right.codehash;',
             """bytes32 leftHash = left.codehash;
        bytes32 rightHash = right.codehash;
        return !(leftHash != rightHash);""", 1),
            ('if (found == bytes32(0)) return 0;', 'if (!(found != bytes32(0))) return 0;', 1),
            ('seen[account] = account.codehash;\n        last = seen[account];',
             """bytes32 observed = account.codehash;
        seen[account] = observed;
        last = observed;""", 1),
        ]
        expanded = original
        for old, new, count in replacements:
            if expanded.count(old) != count:
                raise ValueError('nonunique code-hash variant anchor')
            expanded = expanded.replace(old, new)
        return expanded
    raise ValueError('unknown code-hash program variant')


def stateful_external_code_and_low_level_call_source(original, variant):
    """Equivalent code-length and optional-bool low-level call programs over one sequence.

    Observable names stay fixed: root functions, the event, the custom errors
    (their selectors are revert payloads) and the called interface functions.
    """
    if variant == 'baseline':
        return original
    if variant == 'renamed':
        renamed = original
        for old, new in (('SafeCallLib', 'TokenCalls'), ('safeTransferFrom', 'pullFrom'),
                         ('safeTransfer', 'push'), ('success', 'ok'), ('returndata', 'result'),
                         ('token', 'asset'), ('amount', 'units'), ('reserve', 'pool'),
                         ('payments', 'count'), ('credit', 'owed'), ('account', 'holder')):
            renamed = re.sub(rf'\b{old}\b', new, renamed)
        return renamed
    if variant == 'expanded':
        replacements = [
            ("require(token.code.length > 0, NoCode());",
             "if (token.code.length == 0) revert NoCode();", 2),
            ("revert(add(returndata, 0x20), mload(returndata))",
             "revert(add(0x20, returndata), mload(returndata))", 3),
            ("return account.code.length > 0;",
             """uint256 size = account.code.length;
        return size != 0;""", 1),
            ("credit[msg.sender] += amount;",
             "credit[msg.sender] = credit[msg.sender] + amount;", 1),
            ("payments += 1;\n        (bool success, bytes memory returndata) = token.call(abi.encodeCall(IToken.transfer, (to, amount)));\n        if (!success) {",
             """payments = payments + 1;
        address recipient = to;
        (bool success, bytes memory returndata) = token.call(abi.encodeCall(IToken.transfer, (recipient, amount)));
        if (!(success)) {""", 1),
        ]
        expanded = original
        for old, new, count in replacements:
            if expanded.count(old) != count:
                raise ValueError('nonunique code-length/low-level call variant anchor')
            expanded = expanded.replace(old, new)
        return expanded
    raise ValueError('unknown code-length/low-level call program variant')


def stateful_extcodecopy_struct_decode_source(original, variant):
    """Equivalent `<address>.code` / dynamic-struct `abi.decode` programs over one sequence.

    Observable names stay fixed: root functions, the custom errors, and the
    struct types named by the model driver's signatures. The `.code` member is
    never renamed.
    """
    if variant == 'baseline':
        return original
    if variant == 'renamed':
        renamed = original
        for old, new in (('CodeStore', 'PointerStore'), ('PREFIX', 'HEADER'), ('write', 'persist'),
                         ('ids', 'registry'), ('total', 'tally'), ('key', 'digest'), ('id', 'handle'),
                         ('payload', 'blob'), ('salt', 'seed'), ('pointer', 'target'),
                         ('spec', 'config'), ('tag', 'label'), ('owner', 'holder'), ('legs', 'parts'),
                         ('marks', 'stamps'), ('deadline', 'expiry'), ('token', 'asset'),
                         ('weight', 'amount'), ('active', 'enabled')):
            renamed = re.sub(rf'\b{old}\b', new, renamed)
        return renamed
    if variant == 'expanded':
        replacements = [
            ("""        address pointer = address(uint160(uint256(id)));
        return abi.decode(pointer.code, (Spec));""",
             """        address pointer = address(uint160(uint256(id)));
        bytes memory data = pointer.code;
        Spec memory decoded = abi.decode(data, (Spec));
        return decoded;"""),
            ("""        return (spec.owner, spec.legs.length, spec.marks.length);""",
             """        uint256 legCount = spec.legs.length;
        return (spec.owner, legCount, spec.marks.length);"""),
            ("""    function echo(Spec memory spec) external pure returns (Spec memory) {
        return spec;""",
             """    function echo(Spec memory spec) external pure returns (Spec memory) {
        Spec memory copy = spec;
        return copy;"""),
            ("total += 1;", "total = total + 1;"),
            ('bytes memory code = bytes.concat(hex"600b380380600b5f395ff3", payload);',
             'bytes memory code = abi.encodePacked(hex"600b380380600b5f395ff3", payload);'),
        ]
        expanded = original
        for old, new in replacements:
            if expanded.count(old) != 1:
                raise ValueError('nonunique code-decoding variant anchor')
            expanded = expanded.replace(old, new)
        return expanded
    raise ValueError('unknown code-decoding program variant')


def stateful_storage_source(original, variant):
    """Equivalent packed scalar writes/deletes, imported independently per variant."""
    if variant == 'baseline':
        return original
    writes = """low = uint128(value);
        high = uint128(value / 2);
        owner = msg.sender;
        tag = uint96(value);
        stored = value;"""
    deletes = """delete low;
        delete stored;"""
    if original.count(writes) != 1 or original.count(deletes) != 1:
        raise ValueError('nonunique storage source anchors')
    if variant == 'bindings':
        return original.replace(writes, """uint128 nextLow = uint128(value);
        uint128 nextHigh = uint128(value / 2);
        address nextOwner = msg.sender;
        uint96 nextTag = uint96(value);
        low = nextLow;
        high = nextHigh;
        owner = nextOwner;
        tag = nextTag;
        stored = value;""")
    if variant == 'reordered':
        # Disjoint fields, including siblings sharing a physical word: reordering
        # must preserve exactly the same resulting bytes and observations.
        return original.replace(writes, """stored = value;
        tag = uint96(value);
        owner = msg.sender;
        high = uint128(value / 2);
        low = uint128(value);""").replace(deletes, """delete stored;
        delete low;""")
    raise ValueError('unknown storage variant: ' + variant)


def stateful_storage_word_source(original, variant, kind):
    """Equivalent void/bytes32 assignments, preserving each fixture's ABI."""
    if kind not in ('void', 'bytes'):
        raise ValueError('unknown storage word fixture: ' + kind)
    if variant == 'baseline':
        return original
    expression = 'value' if kind == 'void' else 'bytes32(value)'
    before = 'stored = ' + expression + ';'
    if original.count(before) != 1:
        raise ValueError('nonunique storage word assignment anchor')
    if variant == 'bindings':
        ty = 'uint256' if kind == 'void' else 'bytes32'
        after = ty + ' next = ' + expression + ';\n        stored = next;'
    elif variant == 'expression':
        after = 'stored = ' + ('value + 0' if kind == 'void' else 'bytes32(value + 0)') + ';'
    else:
        raise ValueError('unknown storage word variant: ' + variant)
    return original.replace(before, after)


def stateful_mapping_source(original, variant):
    """Equivalent mapping assignments with separately imported source variants."""
    if variant == 'baseline':
        return original
    writes = """balances[msg.sender] = uint128(value);
        authorized[msg.sender][address(this)] = true;
        consumed[msg.sender][bytes32(value)] = uint128(value);
        words[value] = bytes32(value);"""
    if original.count(writes) != 1:
        raise ValueError('nonunique mapping assignment anchor')
    if variant == 'bindings':
        replacement = """address sender = msg.sender;
        address self = address(this);
        uint128 narrow = uint128(value);
        bytes32 word = bytes32(value);
        bool allowed = true;
        balances[sender] = narrow;
        authorized[sender][self] = allowed;
        consumed[sender][word] = narrow;
        words[value] = word;"""
    elif variant == 'reordered':
        replacement = """words[value] = bytes32(value);
        consumed[msg.sender][bytes32(value)] = uint128(value);
        authorized[msg.sender][address(this)] = true;
        balances[msg.sender] = uint128(value);"""
    else:
        raise ValueError('unknown mapping variant: ' + variant)
    return original.replace(writes, replacement)


def stateful_short_circuit_source(original, variant):
    """Same Solidity evaluations expressed with lazy conditionals or De Morgan laws."""
    if variant == 'baseline':
        return original
    replacements = {
        'conditional': {
            'value == 0 || 100 / value > 1': 'value == 0 ? true : 100 / value > 1',
            'value != 0 && 100 / value > 1': 'value != 0 ? 100 / value > 1 : false',
            'value == 7 || guarded(value)': 'value == 7 ? true : guarded(value)',
            '(value == 0 || accepted[msg.sender]) && (value == 7 ? true : guarded(value))':
                '(value == 0 ? true : accepted[msg.sender]) ? (value == 7 ? true : guarded(value)) : false',
            'false || 100 / divisor > 1': 'false ? true : 100 / divisor > 1',
            'true || 100 / divisor > 1': 'true ? true : 100 / divisor > 1',
            'false && accepted[msg.sender]': 'false ? accepted[msg.sender] : false',
        },
        'de-morgan': {
            'value == 0 || 100 / value > 1': '(((value == 0) == false) && ((100 / value > 1) == false)) == false',
            'value != 0 && 100 / value > 1': '(((value != 0) == false) || ((100 / value > 1) == false)) == false',
            'value == 7 || guarded(value)': '(((value == 7) == false) && (guarded(value) == false)) == false',
            'value == 0 || accepted[msg.sender]': '(((value == 0) == false) && (accepted[msg.sender] == false)) == false',
            'false || 100 / divisor > 1': '((false == false) && ((100 / divisor > 1) == false)) == false',
            'true || 100 / divisor > 1': '((true == false) && ((100 / divisor > 1) == false)) == false',
            'false && accepted[msg.sender]': '((false == false) || (accepted[msg.sender] == false)) == false',
        },
    }
    if variant not in replacements:
        raise ValueError(variant)
    for before, after in replacements[variant].items():
        if before not in original:
            raise ValueError(f'missing short-circuit source anchor: {before}')
        original = original.replace(before, after)
    return original


def scalar_abi_source(source, variant):
    """Equivalent scalar ABI programs, retaining selectors and parameter types."""
    if variant == 'baseline':
        return source
    if variant == 'renamed':
        import re
        for old, new in [('value', 'argument'), ('full', 'whole'),
                         ('narrow', 'small'), ('account', 'owner'), ('flag', 'enabled')]:
            source = re.sub(r'\b' + old + r'\b', new, source)
        return source
    if variant == 'bindings':
        import re
        source, count = re.subn(r'returns \((uint[0-9]+|address|bool)\) \{ return value; \}',
            lambda m: f'returns ({m[1]}) {{ {m[1]} copy = value; return copy; }}', source)
        if count != 7:
            raise ValueError('ABI binding variant requires seven echo roots')
        return source.replace('return (full, narrow, account, flag);',
            'uint256 copy = full; return (copy, narrow, account, flag);')
    raise ValueError(f'unknown scalar ABI variant: {variant}')


def static_struct_abi_source(source, variant):
    """Equivalent programs preserving eager-memory/lazy-calldata read order."""
    if variant == 'baseline':
        return source
    if variant == 'renamed':
        import re
        for old, new in [('pair', 'input'), ('pad', 'prefix'),
                         ('small', 'leaf'), ('flag', 'enabled')]:
            source = re.sub(r'\b' + old + r'\b', new, source)
        return source
    if variant == 'bindings':
        anchor = 'return pair.small;'
        if source.count(anchor) != 2:
            raise ValueError('static struct binding variant requires two reads')
        return source.replace(anchor, 'uint8 copy = pair.small; return copy;')
    raise ValueError(f'unknown static struct ABI variant: {variant}')


def stateful_imported_event_source(original, variant, narrow=False):
    if variant == 'baseline':
        return original
    if variant == 'renamed':
        return original.replace('stored', 'amount').replace('value', 'quantity')
    if narrow and variant == 'reordered':
        before = 'stored = value;\n        emit Narrow(value, value);'
        after = 'emit Narrow(value, value);\n        stored = value;'
        if original.count(before) != 1:
            raise ValueError('missing narrow event order anchor')
        return original.replace(before, after)
    if not narrow and variant == 'bindings':
        original = original.replace('emit Notices.Changed(msg.sender,',
            'address emitter = msg.sender;\n        emit Notices.Changed(emitter,')
        before = 'emit Detail(low, middle, value, address(this), accepted, bytes32(value));'
        if original.count(before) != 1:
            raise ValueError('missing event binding anchor')
        return original.replace(before, 'address owner = address(this);\n        emit Detail(low, middle, value, owner, accepted, bytes32(value));')
    raise ValueError(variant)


def scalar_array_abi_source(source, variant):
    """Equivalent full-ABI programs; preserve selectors and validation order."""
    if variant == 'baseline':
        return source
    if variant == 'renamed':
        import re
        if len(re.findall(r'\bvalues\b', source)) != 7:
            raise ValueError('scalar-array rename requires one field and six reads')
        return re.sub(r'\bvalues\b', 'payload', source)
    if variant == 'bindings':
        import re
        source, count = re.subn(r'return (box\.values(?:\[[01]\]|\.length));',
            lambda m: 'uint256 copied = ' + m[1] + '; return copied;', source)
        if count != 6:
            raise ValueError('scalar-array bindings require six reads')
        return source
    raise ValueError(f'unknown scalar-array ABI variant: {variant}')


def nested_dynamic_struct_abi_source(source, variant):
    """Equivalent nested dynamic struct wrappers, retaining imported types verbatim."""
    if variant == 'baseline':
        return source
    if variant == 'condition':
        anchor = 'require(flag != 0, "first");'
        if source.count(anchor) != 12:
            raise ValueError('nested struct variant requires all twelve source guards')
        return source.replace(anchor, 'require(0 != flag, "first");')
    if variant == 'collision':
        anchor = 'require(flag != 0, "first");'
        if source.count(anchor) != 12:
            raise ValueError('nested struct collision variant requires twelve source guards')
        return source.replace(anchor,
            'uint256 _verity_slice_tmp_0_memory = flag; '
            'require(_verity_slice_tmp_0_memory != 0, "first");')
    if variant == 'bindings':
        anchors = [('record.origin', 'address'), ('record.deadline', 'uint256'),
                   ('record.items[0].token', 'address'),
                   ('record.items[1].token', 'address'), ('record.items.length', 'uint256')]
        for expression, ty in anchors:
            anchor = 'return ' + expression + ';'
            if source.count(anchor) != 2:
                raise ValueError('nested struct binding variant requires two roots per expression')
            source = source.replace(anchor, ty + ' copied = ' + expression + '; return copied;')
        return source
    raise ValueError(f'unknown nested dynamic struct ABI variant: {variant}')


def multiple_dynamic_abi_source(source, variant):
    """Equivalent programs with two independent ABI roots."""
    if variant == 'baseline':
        return source
    if variant == 'members':
        return source.replace('values', 'payload').replace('tag', 'marker')
    if variant == 'bindings':
        for side in ('left', 'right'):
            anchor = f'return {side}.values[0];'
            if source.count(anchor) != 2:
                raise ValueError('multiple-root binding anchor must occur in both locations')
            source = source.replace(anchor, f'uint256 result = {side}.values[0]; return result;')
        return source
    if variant == 'condition':
        anchor = 'require(flag != 0, "first");'
        if source.count(anchor) != 4:
            raise ValueError('four multiple-root guards required')
        return source.replace(anchor, 'require(0 != flag, "first");')
    raise ValueError(f'unknown multiple-root variant: {variant}')


def abi_event_variants(original):
    """Equivalent ABI, lexical-scope and event compositions for real A/B/C tests."""
    renamed = original.replace('uint256 tag =', 'uint256 decodedTag =').replace(
        'uint256 value =', 'uint256 decodedValue =').replace('stored = value;',
        'stored = decodedValue;').replace('tag, value);', 'decodedTag, decodedValue);').replace(
        'return value;', 'return decodedValue;')
    scoped = original.replace('        stored = value;', '        { stored = value; }').replace(
        '        emit Decoded(msg.sender, tag, value);',
        '        { emit Decoded(msg.sender, tag, value); }')
    lexical = original.replace('        stored = value;',
        '        { uint256 value = box.values[0]; { stored = value; } }').replace(
        '        return value;', '        { { return value; } }')
    return [('baseline', original), ('renamed', renamed), ('scoped', scoped), ('lexical', lexical)]


def reference_argument_variants(original):
    """Equivalent internal reference calls, preserving the external ABI."""
    import re
    renamed = original
    for old, new in [('box', 'argument'), ('nested', 'relay'),
                     ('readCalldata', 'borrowedRead'), ('readStatic', 'fixedRead')]:
        renamed = re.sub(r'\b' + old + r'\b', new, renamed)
    anchor = 'return box.first();'
    if original.count(anchor) != 1:
        raise ValueError('reference receiver anchor must be unique')
    explicit = original.replace(anchor, 'return ReferenceReaders.first(box);')
    guard = 'require(flag != 0, "first");'
    if original.count(guard) != 1:
        raise ValueError('reference guard anchor must be unique')
    guarded = original.replace(guard, 'require(0 != flag, "first");')
    return [('baseline', original), ('renamed', renamed),
            ('explicit', explicit), ('guarded', guarded)]


def abi_hashing_variants(original):
    """Equivalent ABI hashing sources; imported library sources remain unchanged."""
    import re
    renamed = original
    for old, new in [('record', 'inputRecord'), ('value', 'inputValue'),
                     ('left', 'first'), ('right', 'second')]:
        renamed = re.sub(r'\b' + old + r'\b', new, renamed)
    call = 'return RecordHashLib.toKey(record);'
    if original.count(call) != 1:
        raise ValueError('library call anchor must be unique')
    receiver = original.replace('contract AbiHashing {',
        'contract AbiHashing {\n    using RecordHashLib for NestedRecord;').replace(
        call, 'return record.toKey();')
    bound, count = re.subn(r'return (keccak256\([^\n]+\));',
        r'bytes32 digest = \1; return digest;', original)
    if count < 10:
        raise ValueError('hash binding variant omitted source expressions')
    return [('baseline', original), ('renamed', renamed), ('receiver', receiver), ('bound', bound)]


def stateful_if_else_source(original, variant):
    """Same control flow with inverted conditions and swapped branches, or ternaries."""
    if variant == 'baseline':
        return original
    replacements = {
        'inverted': {
            'if (top >= 192) return 3;': 'if ((top >= 192) == false) {} else return 3;',
            'if (low / 2 * 2 != low) {\n'
            '            require(low > 1, "small odd");\n'
            '        } else {\n'
            '            require(low > 7 || low == 0, "small even");\n'
            '        }':
            'if (low / 2 * 2 == low) {\n'
            '            require(low > 7 || low == 0, "small even");\n'
            '        } else {\n'
            '            require(low > 1, "small odd");\n'
            '        }',
            'if (top >= 128) {\n'
            '            credit[msg.sender] = credit[msg.sender] + top;\n'
            '        } else {\n'
            '            credit[msg.sender] = top;\n'
            '            counter = counter + 1;\n'
            '        }':
            'if (top < 128) {\n'
            '            credit[msg.sender] = top;\n'
            '            counter = counter + 1;\n'
            '        } else {\n'
            '            credit[msg.sender] = credit[msg.sender] + top;\n'
            '        }',
            'if (counter > last) {': 'if ((counter <= last) == false) {',
            'if (counter > 3) return (counter, last, credit[msg.sender]);\n'
            '        return (last, counter, 0);':
            'if (counter <= 3) return (last, counter, 0);\n'
            '        return (counter, last, credit[msg.sender]);',
        },
        'ternary': {
            'if (half > 50) {\n'
            '            uint256 capped = half - 50;\n'
            '            return capped;\n'
            '        }\n'
            '        return half;': 'return half > 50 ? half - 50 : half;',
            'last = tier(top);': 'last = top >= 192 ? 3 : top >= 64 ? 2 : top == 0 ? 0 : 1;',
        },
    }
    if variant not in replacements:
        raise ValueError(variant)
    for before, after in replacements[variant].items():
        if before not in original:
            raise ValueError(f'missing if/else source anchor: {before}')
        original = original.replace(before, after)
    return original


def stateful_numeric_literal_source(fixture: str, variant: str) -> str:
    """Keep exact unit/rational values while varying their source spellings."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        source = re.sub(r'\bx\b', 'amount', fixture)
        for old, new in [('WAD', 'UNIT'), ('DAY', 'DAY_UNIT'), ('DOUBLE_DAY', 'PAIR_DAYS')]:
            source = re.sub(r'\b' + old + r'\b', new, source)
        return source
    if variant == 'normalized':
        replacements = {
            '1 seconds': '1', '2 minutes': '120', '3 hours': '10800',
            '4 days': '345600', '5 weeks': '3024000', '0.5 hours': '1800',
            '.5 hours': '1800', '1.25 days': '108000', '7 wei': '7', '8 gwei': '8000000000',
            '9 ether': '9000000000000000000', '0.01e18': '10000000000000000',
            '0.000014e18': '14000000000000', '1e-3 ether': '1000000000000000',
            '2E3': '2000', '0x20': '32', '1_000': '1000', '0x2_0': '32', '1 weeks': '604800',
            '100 * 365 days': '3153600000',
            '1 days': '86400', '1e18': '1000000000000000000',
        }
        source = fixture
        for old, new in replacements.items():
            if old not in source:
                raise RuntimeError(f'missing numeric fixture anchor: {old}')
            source = source.replace(old, new)
        return source
    raise ValueError(f'unknown numeric literal variant: {variant}')


def stateful_constant_array_source(fixture: str, variant: str) -> str:
    """Preserve array constants, index and panic while varying source spelling."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        for old, new in [('FIRST', 'START'), ('LAST', 'END'), ('x', 'index')]:
            fixture = re.sub(r'\b' + old + r'\b', new, fixture)
        return fixture
    if variant == 'normalized':
        replacements = {'uint256 constant FIRST = 1;': 'uint256 constant FIRST = 0x1;',
                        'uint256 constant LAST = 8;': 'uint256 constant LAST = 0x8;',
                        '[FIRST, 2, 3, 4, 5, 6, 7, LAST]': '[FIRST, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, LAST]'}
        for before, after in replacements.items():
            if before not in fixture:
                raise ValueError(f'missing constant-array anchor: {before}')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown constant array variant: {variant}')


def stateful_modulo_source(fixture: str, variant: str) -> str:
    """Compare unsigned remainder with its exact quotient identity."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        return re.sub(r'\bx\b', 'amount', fixture)
    if variant == 'quotient':
        # Preserve the zero-divisor probe verbatim: solc can retain different
        # SLOADs for the expanded quotient despite identical revert bytes.
        # Metamorphic equivalence includes touched slots, not just results.
        if fixture.count('7 % (value - value)') != 1:
            raise ValueError('missing exact modulo zero-divisor probe')
        replacements = {
            'x % 10': '(x - (x / 10) * 10)',
            'uint8(x) % uint8(7)': '(uint8(x) - (uint8(x) / uint8(7)) * uint8(7))',
        }
        for before, after in replacements.items():
            if before not in fixture:
                raise ValueError(f'missing modulo fixture anchor: {before}')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown modulo variant: {variant}')


def stateful_yul_empty_revert_source(fixture: str, variant: str) -> str:
    """Yul `revert(offset, 0)` reverts with no data whatever the offset: renamed identifiers
    and other offsets agree."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        if len(re.findall(r'\btotal\b', fixture)) < 2:
            raise ValueError('missing yul-empty-revert anchor total')
        return re.sub(r'\btotal\b', 'sum', fixture)
    if variant == 'offsets':
        out = fixture
        for old, new in (('revert(0, 0)', 'revert(0x20, 0)'), ('revert(0x80, 0)', 'revert(0, 0)'),
                         ('revert(0x40, 0)', 'revert(0xffff, 0)')):
            if out.count(old) != 1:
                raise ValueError(f'missing yul-empty-revert anchor {old}')
            out = out.replace(old, new)
        return out
    raise ValueError(f'unknown yul-empty-revert variant: {variant}')


def call_arg_source(fixture: str, variant: str) -> str:
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        return re.sub(r'\b(locate|pack|store|counter|cells)\b', r'\1Renamed', fixture)
    if variant == 'explicit':
        return fixture.replace('pack(y, y++, y = 9)', 'pack(y, y, 9)').replace(
            'uint256 afterWrite = pack(counter++, y, counter);',
            'y = 9; uint256 prior = counter++; uint256 afterWrite = pack(prior, y, counter);')
    raise ValueError(f'unknown call-arg variant: {variant}')


def storage_struct_param_slot_source(fixture: str, variant: str) -> str:
    """`<param>.slot` of storage struct helper parameters: renamed helpers, state
    variables and the `self` parameter, and library calls written without `using for`."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        return re.sub(r'\b(_slotOf|_rawWord|_rawStore|_fill|top|cells|grid|lock|locks|self|tget|tset)\b',
                      r'\1Renamed', fixture)
    if variant == 'direct-library-calls':
        out = re.sub(r'\b(lock|locks\[[^\]]+\])\.(tget|tset)\(\)', r'TransientWordAccess.\2(\1)', fixture)
        out = re.sub(r'\b(lock|locks\[[^\]]+\])\.(tget|tset)\(', r'TransientWordAccess.\2(\1, ', out)
        if out.count('TransientWordAccess.t') != 6:
            raise ValueError('struct-param-slot library call anchors changed')
        return out
    raise ValueError(f'unknown struct-param-slot variant: {variant}')


def stateful_yul_revert_memory_source(fixture: str, variant: str) -> str:
    """Yul `revert(offset, size)` over scratch words written in the same block: renamed
    identifiers and the two-word revert with its `mstore`s in the other order agree."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        if len(re.findall(r'\btotal\b', fixture)) < 2:
            raise ValueError('missing yul-revert-memory anchor total')
        return re.sub(r'\btotal\b', 'sum', fixture)
    if variant == 'reordered':
        old = ('                mstore(0x00, x)\n'
               '                mstore(0x20, add(x, 1))\n')
        new = ('                mstore(0x20, add(x, 1))\n'
               '                mstore(0x00, x)\n')
        if fixture.count(old) != 1:
            raise ValueError('missing yul-revert-memory anchor two-word mstore')
        return fixture.replace(old, new)
    raise ValueError(f'unknown yul-revert-memory variant: {variant}')


def stateful_yul_mcopy_source(fixture: str, variant: str) -> str:
    """Yul `mcopy` inside the scratch words: renamed identifiers, and the overlapping forward
    copy with its two source `mstore`s in the other order, agree."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        if len(re.findall(r'\btotal\b', fixture)) < 2:
            raise ValueError('missing yul-mcopy anchor total')
        return re.sub(r'\b(total|y)\b', r'\1Renamed', fixture)
    if variant == 'reordered':
        old = ('                mstore(0x00, x)\n'
               '                mstore(0x20, not(x))\n')
        new = ('                mstore(0x20, not(x))\n'
               '                mstore(0x00, x)\n')
        if fixture.count(old) != 1:
            raise ValueError('missing yul-mcopy anchor two-word mstore')
        return fixture.replace(old, new)
    raise ValueError(f'unknown yul-mcopy variant: {variant}')


def stateful_yul_switch_source(fixture: str, variant: str) -> str:
    """Yul `switch`: renamed state variables, and the same selector written as a computed
    expression instead of a local."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        out = fixture
        for old, new in (('total', 'totalRenamed'), ('last', 'lastRenamed')):
            if len(re.findall(rf'\b{old}\b', out)) < 2:
                raise ValueError(f'missing yul-switch anchor {old}')
            out = re.sub(rf'\b{old}\b', new, out)
        return out
    if variant == 'computed':
        if fixture.count('switch v\n') < 1:
            raise ValueError('missing yul-switch anchor switch v')
        return fixture.replace('switch v\n', 'switch mod(x, 8)\n', 1)
    raise ValueError(f'unknown yul-switch variant: {variant}')


def stateful_yul_for_loop_source(fixture: str, variant: str) -> str:
    """Bounded Yul `for` loops: renamed state variables, and the shrinking loop's shift written as
    the division it equals. Both variants keep every loop inside the supported counter families
    and preserve the observable behavior."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        out = fixture
        for old, new in (('total', 'totalRenamed'), ('last', 'lastRenamed')):
            if len(re.findall(rf'\b{old}\b', out)) < 2:
                raise ValueError(f'missing yul-for-loop anchor {old}')
            out = re.sub(rf'\b{old}\b', new, out)
        return out
    if variant == 'division':
        # `div(t, 2)` halves the counter exactly like `shr(1, t)`: a different counter family
        # with the same trip count.
        if fixture.count('t := shr(1, t)') < 1:
            raise ValueError('missing yul-for-loop anchor t := shr(1, t)')
        return fixture.replace('t := shr(1, t)', 't := div(t, 2)', 1)
    raise ValueError(f'unknown yul-for-loop variant: {variant}')


def stateful_yul_continue_source(fixture: str, variant: str) -> str:
    """Yul `continue` loops: renamed state variables, and the accumulators' post updates written
    with the operands in the other order. Both preserve the observable behaviour, so the skipped
    body tail and the running post block must still be visible in `total`."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        out = fixture
        for old, new in (('total', 'totalRenamed'), ('last', 'lastRenamed')):
            if len(re.findall(rf'\b{old}\b', out)) < 2:
                raise ValueError(f'missing yul-continue anchor {old}')
            out = re.sub(rf'\b{old}\b', new, out)
        return out
    if variant == 'commuted-add':
        out = fixture
        for old, new in (('r := add(r, 10)', 'r := add(10, r)'),
                         ('s := add(s, 10)', 's := add(10, s)')):
            if fixture.count(old) < 1:
                raise ValueError(f'missing yul-continue anchor {old}')
            out = out.replace(old, new, 1)
        return out
    raise ValueError(f'unknown yul-continue variant: {variant}')


def stateful_yul_leave_source(fixture: str, variant: str) -> str:
    """Yul `leave` in a nested block, a loop, a nested loop and a `0`-return helper: renamed state
    variables, and the accumulator updates written with the operands in the other order. Both
    preserve the observable behaviour, so a `leave` that skipped the wrong statements — the post
    block it must skip, the caller's statement after the call it must not — still has to agree."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        out = fixture
        for old, new_name in (('total', 'totalRenamed'), ('last', 'lastRenamed')):
            if len(re.findall(rf'\b{old}\b', out)) < 2:
                raise ValueError(f'missing yul-leave anchor {old}')
            out = re.sub(rf'\b{old}\b', new_name, out)
        return out
    if variant == 'commuted-add':
        out = fixture
        for old, new_text in (('out := add(out, 10)', 'out := add(10, out)'),
                              ('out := add(out, 1000)', 'out := add(1000, out)'),
                              ('a := add(block(n), 100)', 'a := add(100, block(n))')):
            if old not in out:
                raise ValueError(f'missing yul-leave anchor {old}')
            out = out.replace(old, new_text, 1)
        return out
    raise ValueError(f'unknown yul-leave variant: {variant}')


def stateful_yul_buffer_mcopy_source(fixture: str, variant: str) -> str:
    """Yul `mcopy` between modelled byte buffers: renamed identifiers, and commuted `add(...)`
    operand order on cursor and payload offsets, agree."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        out = fixture
        for old, new in (('total', 'totalRenamed'), ('segA', 'partARenamed'),
                         ('segB', 'partBRenamed'), ('cursorA', 'curARenamed'),
                         ('cursorB', 'curBRenamed')):
            if len(re.findall(rf'\b{old}\b', out)) < 2:
                raise ValueError(f'missing yul-buffer-mcopy anchor {old}')
            out = re.sub(rf'\b{old}\b', new, out)
        return out
    if variant == 'commuted-add':
        out = fixture
        replacements = (
            ('add(add(buf, 0x20), bodyOffA)', 'add(bodyOffA, add(0x20, buf))'),
            ('add(cursorA, 2)', 'add(2, cursorA)'),
            ('add(add(buf, 0x20), bodyOffB)', 'add(bodyOffB, add(0x20, buf))'),
            ('add(cursorB, 2)', 'add(2, cursorB)'),
            ('add(segA, 0x20)', 'add(0x20, segA)'),
            ('add(segB, 0x20)', 'add(0x20, segB)'),
        )
        for old, new in replacements:
            if out.count(old) != 1:
                raise ValueError(f'missing yul-buffer-mcopy anchor {old}')
            out = out.replace(old, new)
        return out
    raise ValueError(f'unknown yul-buffer-mcopy variant: {variant}')


def stateful_signed_mapping_values_source(fixture: str, variant: str) -> str:
    """Narrow and full-width signed scalar mapping values agree with renamed non-ABI
    identifiers and with reads bound to typed locals first."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        out = fixture
        for old, new in (('hiddenSigned', 'privateSigned'), ('deltaSigned', 'wrappedSigned'),
                         ('SignedDelta', 'DeltaTag'), ('row', 'innerMap'), ('mode', 'branch'),
                         ('k8', 'key8'), ('k16', 'key16'), ('k24', 'key24'), ('acc', 'total')):
            if len(re.findall(rf'\b{old}\b', out)) < 2:
                raise ValueError(f'missing signed-mapping-values anchor {old}')
            out = re.sub(rf'\b{old}\b', new, out)
        return out
    if variant == 'local-reads':
        out = fixture
        for old, new in (
                ('            if (tinySigned[k8] < 0) {\n',
                 '            int8 curTiny = tinySigned[k8];\n            if (curTiny < 0) {\n'),
                ('            acc = int256(tinySigned[1]) * 17 + int256(mediumSigned[5]) +\n',
                 '            int8 t1 = tinySigned[1];\n            int24 m5 = mediumSigned[5];\n'
                 '            acc = int256(t1) * 17 + int256(m5) +\n'),
                ('            if (mediumSigned[6] < 0) {\n',
                 '            int24 m6 = mediumSigned[6];\n            if (m6 < 0) {\n')):
            if out.count(old) != 1:
                raise ValueError(f'missing signed-mapping-values anchor {old!r}')
            out = out.replace(old, new)
        return out
    raise ValueError(f'unknown signed-mapping-values variant: {variant}')


def stateful_signed_struct_member_read_source(fixture: str, variant: str) -> str:
    """Reads of negative narrow signed packed struct members (storage array, mapping, state
    variable, storage reference, memory copy) agree with renamed identifiers and with the same
    reads bound to typed locals first."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        out = fixture
        for old, new in (('cells', 'slots'), ('byKey', 'keyed'), ('top', 'single'), ('Cell', 'Slot'),
                         ('m', 'copy'), ('r', 'ref'), ('acc', 'total'), ('k', 'key')):
            if len(re.findall(rf'\b{old}\b', out)) < 2:
                raise ValueError(f'missing signed-struct-member-read anchor {old}')
            out = re.sub(rf'\b{old}\b', new, out)
        return out
    if variant == 'local-reads':
        out = fixture
        for old, new in (
                ('        int256 acc = int256(cells[k].t);\n',
                 '        int24 firstT = cells[k].t;\n        int256 acc = int256(firstT);\n'),
                ('        if (byKey[k].w < 0) {\n',
                 '        int128 keyedW = byKey[k].w;\n        if (keyedW < 0) {\n'),
                ('        acc = acc * 13 + int256(top.t) - int256(top.u);\n',
                 '        int24 topT = top.t;\n        int16 topU = top.u;\n'
                 '        acc = acc * 13 + int256(topT) - int256(topU);\n'),
                ('        int24 v = c.t - 1;\n', '        int24 old = c.t;\n        int24 v = old - 1;\n')):
            if out.count(old) != 1:
                raise ValueError(f'missing signed-struct-member-read anchor {old!r}')
            out = out.replace(old, new)
        return out
    raise ValueError(f'unknown signed-struct-member-read variant: {variant}')


def stateful_storage_string_member_source(fixture: str, variant: str) -> str:
    """Scalar siblings of an untouched `string` / `bytes` struct member agree with renamed
    identifiers (struct, members, mappings, locals) and with the storage reference replaced by
    direct mapping member accesses."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        out = fixture
        for old, new in (('categories', 'groups'), ('blobs', 'records'), ('top', 'single'),
                         ('Category', 'Group'), ('Blob', 'Record'), ('label', 'title'),
                         ('data', 'payload'), ('bitmap', 'mask'), ('tail', 'counter'),
                         ('c', 'ref'), ('acc', 'total'), ('id', 'key'), ('other', 'second'),
                         ('outer', 'bucket'), ('last', 'previous')):
            if not re.search(rf'\b{old}\b', out):
                raise ValueError(f'missing storage-string-members anchor {old}')
            out = re.sub(rf'\b{old}\b', new, out)
        return out
    if variant == 'direct-members':
        out = fixture
        for old, new in (
                ('        Category storage c = categories[other];\n', ''),
                ('        c.tail = uint64(x >> 136);\n',
                 '        categories[other].tail = uint64(x >> 136);\n'),
                ('        c.active = (x & 1) == 1;\n',
                 '        categories[other].active = (x & 1) == 1;\n'),
                ('uint256(categories[id].bitmap) + uint256(c.tail);',
                 'uint256(categories[id].bitmap) + uint256(categories[other].tail);')):
            if out.count(old) != 1:
                raise ValueError(f'missing storage-string-members anchor {old!r}')
            out = out.replace(old, new)
        return out
    raise ValueError(f'unknown storage-string-members variant: {variant}')


def stateful_signed_compound_assignment_source(fixture: str, variant: str) -> str:
    """Narrow signed `+=` / `-=` / `*=` / `++` / `--` agree with renamed variables and the explicit
    binary form (`x = x + y` is checked exactly like `x += y`)."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        out = fixture
        for old, new in (('acc', 'total'), ('wrapped', 'ring'), ('small', 'tiny'), ('a', 'sum'), ('w', 'wrap')):
            if len(re.findall(rf'\b{old}\b', out)) < 3:
                raise ValueError(f'missing signed-compound-assignment anchor {old}')
            out = re.sub(rf'\b{old}\b', new, out)
        return out
    if variant == 'explicit':
        out = fixture
        for old, new, n in (('a += d;', 'a = a + d;', 1),
                            ('w += d;', 'w = w + d;', 1),
                            ('w -= int24(int256(x >> 248));', 'w = w - int24(int256(x >> 248));', 1),
                            ('w++;', 'w = w + 1;', 1),
                            ('small--;', 'small = small - 1;', 1),
                            ('small += 1;', 'small = small + 1;', 1),
                            ('a++;', 'a = a + 1;', 2),
                            ('a *= int24(int256((x >> 43) & 0xfff) - 0x800);',
                             'a = a * int24(int256((x >> 43) & 0xfff) - 0x800);', 1),
                            ('w *= d;', 'w = w * d;', 1)):
            # `dirty += 1` stays compound: the binary `+` does not yet clean a Yul-assigned
            # narrow signed local (a separate gap), so the explicit form is not equivalent here.
            if out.count(old) != n:
                raise ValueError(f'missing signed-compound-assignment anchor {old}')
            out = out.replace(old, new)
        return out
    raise ValueError(f'unknown signed-compound-assignment variant: {variant}')


def stateful_signed_struct_compound_source(fixture: str, variant: str) -> str:
    """Narrow signed compound assignment and postfix increment on packed storage struct
    members agree with renamed identifiers and with the explicit binary form."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        out = fixture
        for old, new in (('cells', 'slots'), ('Cell', 'Slot'), ('m', 'copy'), ('c', 'ref'),
                         ('d', 'delta'), ('k', 'key'), ('old', 'before')):
            if len(re.findall(rf'\b{old}\b', out)) < 2:
                raise ValueError(f'missing signed-struct-compound anchor {old}')
            out = re.sub(rf'\b{old}\b', new, out)
        return out
    if variant == 'explicit':
        out = fixture
        for old, new in (
                ('            cells[k].t *= d;\n', '            cells[k].t = cells[k].t * d;\n'),
                ('            cells[k].t *= cells[k].s;\n',
                 '            cells[k].t = cells[k].t * cells[k].s;\n'),
                ('            r.u *= int16(-3);\n', '            r.u = r.u * int16(-3);\n'),
                ('            n.u *= 2;\n', '            n.u = n.u * 2;\n'),
                ('        cells[k].t += d;\n', '        cells[k].t = cells[k].t + d;\n'),
                ('        int24 old = cells[k].t++;\n',
                 '        int24 old = cells[k].t;\n        cells[k].t = cells[k].t + 1;\n'),
                ('        cells[k].t += cells[k].s;\n', '        cells[k].t = cells[k].t + cells[k].s;\n'),
                ('        cells[k].u -= int16(int256((x >> 24) & 0x7f));\n',
                 '        cells[k].u = cells[k].u - int16(int256((x >> 24) & 0x7f));\n'),
                ('        cells[k].u--;\n', '        cells[k].u = cells[k].u - 1;\n'),
                ('        c.t -= d;\n', '        c.t = c.t - d;\n'),
                ('        c.u++;\n', '        c.u = c.u + 1;\n'),
                ('        m.t -= 1;\n', '        m.t = m.t - 1;\n'),
                ('        int24 pre = ++m.t;\n', '        m.t = m.t + 1;\n        int24 pre = m.t;\n'),
                ('        int24 copyOld = m.t--;\n', '        int24 copyOld = m.t;\n        m.t = m.t - 1;\n'),
                ('        m.u += 2;\n', '        m.u = m.u + 2;\n')):
            if out.count(old) != 1:
                raise ValueError(f'missing signed-struct-compound anchor {old!r}')
            out = out.replace(old, new)
        return out
    raise ValueError(f'unknown signed-struct-compound variant: {variant}')


def stateful_packed_signed_int_source(fixture: str, variant: str) -> str:
    """`abi.encodePacked` of narrow signed integers agrees with renamed identifiers and with
    the same bytes built as two packed buffers joined by `bytes.concat`."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        out = fixture
        for old, new in (('s', 'narrow'), ('t', 'mid'), ('w', 'wide'), ('who', 'account'),
                         ('buffer', 'packed'), ('total', 'sum')):
            if len(re.findall(rf'\b{old}\b', out)) < 2:
                raise ValueError(f'missing packed-signed-int anchor {old}')
            out = re.sub(rf'\b{old}\b', new, out)
        return out
    if variant == 'split-buffer':
        old = '        bytes memory buffer = abi.encodePacked(t, s, w);\n'
        new = ('        bytes memory head = abi.encodePacked(t, s);\n'
               '        bytes memory buffer = bytes.concat(head, abi.encodePacked(w));\n')
        if fixture.count(old) != 1:
            raise ValueError('missing packed-signed-int buffer anchor')
        return fixture.replace(old, new)
    raise ValueError(f'unknown packed-signed-int variant: {variant}')


def stateful_signed_narrow_value_source(fixture: str, variant: str) -> str:
    """Narrow signed truncations, bounds, signed struct members and signed mapping keys agree
    with renamed identifiers and with the same values bound to typed locals first."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        out = fixture
        for old, new in (('boxes', 'cells'), ('byWide', 'wideKeyed'), ('byNarrow', 'narrowKeyed'),
                         ('Box', 'Cell'), ('low', 'signedPart'), ('high', 'unsignedPart'),
                         ('w', 'wide'), ('n', 'narrow'), ('k', 'key'), ('a', 'first'),
                         ('b', 'second'), ('edges', 'flags'), ('total', 'sum')):
            if len(re.findall(rf'\b{old}\b', out)) < 2:
                raise ValueError(f'missing signed-narrow-values anchor {old}')
            out = re.sub(rf'\b{old}\b', new, out)
        return out
    if variant == 'locals':
        out = fixture
        for old, new in (
                ('        byWide[w] = byWide[w] + 1;\n',
                 '        uint256 seen = byWide[w];\n        byWide[w] = seen + 1;\n'),
                ('        uint256 edges = (w == type(int128).max ? 1 : 0) + (w == type(int128).min ? 2 : 0) +\n',
                 '        int128 upper = type(int128).max;\n        int128 lower = type(int128).min;\n'
                 '        uint256 edges = (w == upper ? 1 : 0) + (w == lower ? 2 : 0) +\n'),
                ('        (a, b) = (b, a);\n',
                 '        uint256 swapped = a;\n        a = b;\n        b = swapped;\n')):
            if out.count(old) != 1:
                raise ValueError(f'missing signed-narrow-values anchor {old!r}')
            out = out.replace(old, new)
        return out
    raise ValueError(f'unknown signed-narrow-values variant: {variant}')


def stateful_signed_modulo_source(fixture: str, variant: str) -> str:
    """Compare signed remainder with its truncated-quotient identity."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {'x', 'r', 'r0', 'r1', 'high', 'low', 'negative', 'negativeDivisor',
                 'narrow', 'minimum', 'folded', 'wrapped'}
        return re.sub(r'\b[A-Za-z_][A-Za-z0-9_]*\b',
                      lambda m: m.group(0) + 'Renamed' if m.group(0) in names else m.group(0),
                      fixture)
    if variant == 'truncated-quotient':
        # Solidity signed `/` truncates toward zero, so `a % b == a - (a / b) * b`
        # for every nonzero divisor except `type(int256).min % -1`, whose
        # quotient overflows: that line and the zero-divisor probe stay verbatim.
        for kept in ('% -1;', 'value % (value - value)'):
            if fixture.count(kept) != 1:
                raise ValueError(f'missing verbatim signed modulo anchor: {kept}')
        replacements = {
            'r0 = r % ALPHA;': 'r0 = r - (r / ALPHA) * ALPHA;',
            '-int256(x % 1000) % 7;': '-int256(x % 1000) - (-int256(x % 1000) / 7) * 7;',
            'int256(x % 1000) % -7;': 'int256(x % 1000) - (int256(x % 1000) / -7) * -7;',
            'int8(int256(x % 256) - 128) % int8(-5);':
                'int8(int256(x % 256) - 128) - (int8(int256(x % 256) - 128) / int8(-5)) * int8(-5);',
            'folded %= 5;': 'folded = folded - (folded / 5) * 5;',
            '(int256(x % 89) - 44) % 9;': '(int256(x % 89) - 44) - ((int256(x % 89) - 44) / 9) * 9;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError(f'missing signed modulo fixture anchor: {before}')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown signed-modulo variant: {variant}')


def stateful_msg_sig_source(fixture: str, variant: str) -> str:
    """Compare msg.sig with renamed locals and with the selectors it equals in each root."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = set(['_count', '_selector', 'callDigest', 'calls', 'counted', 'failing', 'key', 'lastSig', 'perCaller', 'rejected', 's', 'total', 'tracked', 'x'])
        return re.sub(r'\b[A-Za-z_][A-Za-z0-9_]*\b',
                      lambda m: m.group(0) + 'Renamed' if m.group(0) in names else m.group(0),
                      fixture)
    if variant == 'selector-constants':
        replacements = {
            'bytes4 s = _selector();':
            'bytes4 s = this.change.selector;',
            'bytes32 failing = bytes32(_selector());':
            'bytes32 failing = bytes32(this.fail.selector);',
            'return (msg.sig, lastSig,':
            'return (this.read.selector, lastSig,',
            'uint256 counted = _count(msg.sig, x);':
            'uint256 counted = _count(this.change.selector, x);',
            '(msg.sender, address(this), msg.sig)':
            '(msg.sender, address(this), this.change.selector)',
            'emit Called(msg.sig, msg.sig, x);':
            'emit Called(this.change.selector, this.change.selector, x);',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError(f'missing msg-sig fixture anchor: {before}')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown msg-sig variant: {variant}')


def stateful_fixed_bytes_conversions_source(fixture: str, variant: str) -> str:
    """Compare implicit bytesN widening and string-literal bytesN values with hex literals and explicit casts."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = set(['acc', 'c', 'code', 'failed', 'flags', 'known', 'sameSel', 'sel', 'v', 'wide', 'widened', 'word', 'x'])
        return re.sub(r'\b[A-Za-z_][A-Za-z0-9_]*\b',
                      lambda m: m.group(0) + 'Renamed' if m.group(0) in names else m.group(0),
                      fixture)
    if variant == 'hex-literals':
        replacements = {
            'bytes5 c = "GS001";':
            'bytes5 c = hex"4753303031";',
            'c = "GS013";':
            'c = hex"4753303133";',
            'code = "GS025";':
            'code = hex"4753303235";',
            'bool known = c == "GS001";':
            'bool known = c == hex"4753303031";',
            '_widen(sel) ^':
            '_widen(bytes32(sel)) ^',
            '_code("GS010")':
            '_code(hex"4753303130")',
            'return "GS0";':
            'return hex"475330";',
            'return "GS01";':
            'return hex"47533031";',
            'bytes32 failed = "FAIL";':
            'bytes32 failed = bytes32(hex"4641494c");',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError(f'missing fixed-bytes-conversions fixture anchor: {before}')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown fixed-bytes-conversions variant: {variant}')


def stateful_fixed_bytes_widths_source(fixture: str, variant: str) -> str:
    """Compare bytes1 / bytes19 / bytes31 casts (#2832) with the same values computed on
    whole words: left alignment as shifts and narrowing as masks of the high bytes."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = set(['a', 'acc', 'b', 'c', 'ch', 'f', 'g', 'm', 'p', 'q', 'r', 'rawS', 'rawT', 's', 'same', 'seen', 't', 'u', 'v', 'w', 'x'])
        return re.sub(r'\b[A-Za-z_][A-Za-z0-9_]*\b',
                      lambda m: m.group(0) + 'Renamed' if m.group(0) in names else m.group(0),
                      fixture)
    if variant == 'word-arithmetic':
        high = lambda n: f'(((1 << {8 * n}) - 1) << {8 * (32 - n)})'
        replacements = {
            'return bytes19(uint152(uint160(x) >> 8));':
            f'return bytes19(bytes32((uint256(uint160(x)) >> 8) << 104));',
            'bytes31 r = bytes31(p);':
            'bytes31 r = bytes31(bytes32(p));',
            'bytes19 s = bytes19(bytes32(x));':
            f'bytes19 s = bytes19(bytes32(x & {high(19)}));',
            'bytes7 t = bytes7(r);':
            f'bytes7 t = bytes7(bytes32(uint256(bytes32(r)) & {high(7)}));',
            'uint152 u = uint152(p);':
            'uint152 u = uint152(uint256(bytes32(p)) >> 104);',
            'uint248 w = uint248(bytes31(bytes32(x)));':
            'uint248 w = uint248(x >> 8);',
            'return (a, bytes19(c), bytes31(b));':
            f'return (a, bytes19(bytes32(uint256(bytes32(c)) & {high(19)})), bytes31(bytes32(b)));',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError(f'missing fixed-bytes-widths fixture anchor: {before}')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown fixed-bytes-widths variant: {variant}')


def stateful_narrow_for_counters_source(fixture: str, variant: str) -> str:
    """Compare narrow uintN for loop counters with a uint256 counter whose last iteration performs the checked uint8 increment."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = set(['acc', 'half', 'i', 'j', 'k', 'm', 'n', 'runs', 'start', 't', 'total', 'u', 'v', 'w', 'x'])
        return re.sub(r'\b[A-Za-z_][A-Za-z0-9_]*\b',
                      lambda m: m.group(0) + 'Renamed' if m.group(0) in names else m.group(0),
                      fixture)
    if variant == 'checked-increment':
        replacements = {
            'for (uint8 i = 0; i < n; i++) {\n            acc += uint256(i) * 3 + 1;\n        }':
            'for (uint256 i = 0; i < n; i++) {\n            acc += i * 3 + 1;\n            if (i == 255) {\n                uint8 w = 255;\n                w++;\n            }\n        }',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError(f'missing narrow-for-counters fixture anchor: {before}')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown narrow-for-counters variant: {variant}')


def _rename_identifiers(fixture: str, names) -> str:
    import re
    return re.sub(r'\b[A-Za-z_][A-Za-z0-9_]*\b',
                  lambda m: m.group(0) + 'Renamed' if m.group(0) in names else m.group(0),
                  fixture)


def _replace_anchors(fixture: str, replacements, label: str) -> str:
    for before, after in replacements:
        if fixture.count(before) != 1:
            raise ValueError(f'missing {label} fixture anchor: {before}')
        fixture = fixture.replace(before, after)
    return fixture


def stateful_predeclared_for_counters_source(fixture: str, variant: str) -> str:
    """Compare `for (i = 0; ...)` over a pre-declared counter with a loop-scoped counter
    followed by the explicit store of the exit value."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        return _rename_identifiers(fixture, {'acc', 'bound', 'dirty', 'i', 'j', 'k', 'last', 'mixed', 'n', 's', 'signedByte', 'total', 'widened', 'x'})
    if variant == 'declared':
        return _replace_anchors(fixture, [
            ('for (k = 0; k < mixed; ++k) {\n                total += 1;\n            }\n',
             'for (uint256 c = 0; c < mixed; ++c) {\n                total += 1;\n            }\n            k = mixed;\n'),
            ('for (k = 0; k < bound; ++k) { total += 1; }\n',
             'for (uint256 c = 0; c < bound; ++c) { total += 1; }\n            k = bound;\n'),
            ('for (x = 0; x < 3; ++x) {\n                total += x;\n            }\n',
             'for (uint256 c = 0; c < 3; ++c) {\n                total += c;\n            }\n            x = 3;\n'),
            ('for (result = 0; result < result; result++) {\n                total += 1;\n            }',
             'result = 0;'),
            ('for (j = 0; j < n; j++) {\n            acc += uint256(j) * 3 + 1;\n        }\n',
             'for (uint8 c = 0; c < n; c++) {\n            acc += uint256(c) * 3 + 1;\n        }\n'
             '        j = uint8(n);\n'),
            ('for (k = 0; k < n; ++k) {\n            if (k % 3 == 2) {\n                continue;\n'
             '            }\n            acc += k;\n        }\n',
             'for (uint256 c = 0; c < n; ++c) {\n            if (c % 3 == 2) {\n                continue;\n'
             '            }\n            acc += c;\n        }\n        k = n;\n'),
            ('for (i = 0; i < n; ++i) {\n            s += i * i;\n        }\n',
             'for (uint256 c = 0; c < n; ++c) {\n            s += c * c;\n        }\n        i = n;\n'),
            ('for (i = 0; i < 4; i++) {\n                s += i;\n            }\n',
             'for (uint256 c = 0; c < 4; c++) {\n                s += c;\n            }\n            i = 4;\n'),
        ], 'predeclared-for-counters')
    raise ValueError(f'unknown predeclared-for-counters variant: {variant}')


def stateful_storage_array_length_bound_source(fixture: str, variant: str) -> str:
    """Compare `i < values.length` loop bounds with the length cached in a local first."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        return _rename_identifiers(fixture, {'acc', 'i', 'sum', 'seen', 'total', 'values', 'v', 'x'})
    if variant == 'cached':
        return _replace_anchors(fixture, [
            ('        for (uint256 i = 0; i < values.length; i++) {\n            acc +=',
             '        uint256 len = values.length;\n'
             '        for (uint256 i = 0; i < len; i++) {\n            acc +='),
            ('        for (uint256 i = 0; i < values.length; ++i) {\n',
             '        uint256 len = values.length;\n'
             '        for (uint256 i = 0; i < len; ++i) {\n'),
            ('        for (uint256 i = 0; i < values.length; i++) {\n            total +=',
             '        uint256 len = values.length;\n'
             '        for (uint256 i = 0; i < len; i++) {\n            total +='),
        ], 'storage-array-length-bound')
    raise ValueError(f'unknown storage-array-length-bound variant: {variant}')


HELPER_LOOP_BREAK_GRID = (
    '        for (uint256 i = 0; i < n; i++) {\n'
    '            if (i % 4 == 1) {\n'
    '                continue;\n'
    '            }\n'
    '            for (uint256 j = 0; j < 10; j++) {\n'
    '                if (j > i) {\n'
    '                    break;\n'
    '                }\n'
    '                if (j % 2 == 0) {\n'
    '                    continue;\n'
    '                }\n'
    '                acc += i * j;\n'
    '            }\n'
    '            if (acc > 500) {\n'
    '                break;\n'
    '            }\n'
    '            acc += 1;\n'
    '        }\n')

HELPER_LOOP_BREAK_GRID_STRUCTURED = (
    '        uint256 stopped;\n'
    '        for (uint256 i = 0; i < n; i++) {\n'
    '            if (stopped == 0 && i % 4 != 1) {\n'
    '                for (uint256 j = 0; j < 10; j++) {\n'
    '                    if (j <= i && j % 2 == 1) {\n'
    '                        acc += i * j;\n'
    '                    }\n'
    '                }\n'
    '                if (acc > 500) {\n'
    '                    stopped = 1;\n'
    '                } else {\n'
    '                    acc += 1;\n'
    '                }\n'
    '            }\n'
    '        }\n')


def stateful_helper_loop_break_source(fixture: str, variant: str) -> str:
    """Compare `break` / `continue` in inlined helper loops with structured guards."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        return _rename_identifiers(fixture, {'acc', 'cap', 'count', 'd', 'hits', 'i', 'j', 'n', 'start', 'total', 'v', 'x'})
    if variant == 'structured':
        return _replace_anchors(fixture, [
            ('            acc++;\n            if (i == 2) break;\n',
             '            if (i < 3) {\n                acc++;\n            }\n'),
            ('            if (d == 2) continue;\n            acc += d * 10;\n',
             '            if (d != 2) {\n                acc += d * 10;\n            }\n'),
            ('            acc += i;\n            if (acc >= cap) {\n                break;\n            }\n',
             '            if (acc < cap || i == 0) {\n                acc += i;\n            }\n'),
            (HELPER_LOOP_BREAK_GRID, HELPER_LOOP_BREAK_GRID_STRUCTURED),
            ('            if (i == 6) {\n                break;\n            }\n            hits += 1;\n',
             '            if (i < 6) {\n                hits += 1;\n            }\n'),
        ], 'helper-loop-break')
    raise ValueError(f'unknown helper-loop-break variant: {variant}')


def stateful_helper_loop_return_source(fixture: str, variant: str) -> str:
    """Compare early `return` in inlined helper `for` loops with flag-guarded loops."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        return _rename_identifiers(
            fixture,
            {'acc', 'c', 'cap', 'cb', 'count', 'found', 'hits', 'i', 'id', 'largeBound',
             'limit', 'n', 'needle', 'ok', 'packed', 'r', 'span', 'stopAt',
             'target', 'total', 'v', 'word', 'x'},
        )
    if variant == 'structured':
        return _replace_anchors(fixture, [
            ('        for (uint256 i = 0; i < n; ++i) {\n'
             '            if (_at(packed, i) == id) return true;\n'
             '        }\n'
             '        return false;\n',
             '        bool seen;\n'
             '        for (uint256 i = 0; i < n; ++i) {\n'
             '            if (!seen && _at(packed, i) == id) {\n'
             '                seen = true;\n'
             '            }\n'
             '        }\n'
             '        return seen;\n'),
            ('        for (uint256 i = 0; i < n; ++i) {\n'
             '            hits += 1;\n'
             '            if (_at(packed, i) == id) return true;\n'
             '        }\n'
             '        return false;\n',
             '        bool seen;\n'
             '        for (uint256 i = 0; i < n; ++i) {\n'
             '            if (!seen) {\n'
             '                hits += 1;\n'
             '                seen = _at(packed, i) == id;\n'
             '            }\n'
             '        }\n'
             '        return seen;\n'),
            ('        for (uint256 i = 0; i < n; i++) {\n'
             '            if (_byteAt(word, i) == needle) {\n'
             '                return i + 1;\n'
             '            }\n'
             '        }\n'
             '        return 0;\n',
             '        uint256 index;\n'
             '        for (uint256 i = 0; i < n; i++) {\n'
             '            if (index == 0 && _byteAt(word, i) == needle) {\n'
             '                index = i + 1;\n'
             '            }\n'
             '        }\n'
             '        return index;\n'),
            ('        for (uint256 i = 0; i < n; ++i) {\n'
             '            hits += 1;\n'
             '            if (_byteAt(word, i) == needle) return true;\n'
             '        }\n'
             '        return false;\n',
             '        bool seen;\n'
             '        for (uint256 i = 0; i < n; ++i) {\n'
             '            if (!seen) {\n'
             '                hits += 1;\n'
             '                seen = _byteAt(word, i) == needle;\n'
             '            }\n'
             '        }\n'
             '        return seen;\n'),
            ('        uint256 i;\n'
             '        for (i = 0; i < n; i++) {\n'
             '            hits += 1;\n'
             '            if (i == target) {\n'
             '                return i + 1;\n'
             '            }\n'
             '        }\n'
             '        return i + 100000;\n',
             '        uint256 foundStep;\n'
             '        for (uint256 i = 0; i < n; i++) {\n'
             '            if (foundStep == 0) {\n'
             '                hits += 1;\n'
             '                if (i == target) {\n'
             '                    foundStep = i + 1;\n'
             '                }\n'
             '            }\n'
             '        }\n'
             '        return foundStep == 0 ? n + 100000 : foundStep;\n'),
            ('        for (uint256 i = 0; i < n; ++i) {\n'
             '            if (i == stopAt) {\n'
             '                break;\n'
             '            }\n'
             '            hits += 1;\n'
             '            count += 1;\n'
             '        }\n',
             '        for (uint256 i = 0; i < n; ++i) {\n'
             '            if (i < stopAt) {\n'
             '                hits += 1;\n'
             '                count += 1;\n'
             '            }\n'
             '        }\n'),
            ('        for (uint256 i = 0; i < 4; i++) {\n'
             '            uint256 v = _byteAt(word, i);\n'
             '            if (v > limit) {\n'
             '                return v + found;\n'
             '            }\n'
             '        }\n'
             '        found += 1;\n',
             '        uint256 above;\n'
             '        for (uint256 i = 0; i < 4; i++) {\n'
             '            uint256 v = _byteAt(word, i);\n'
             '            if (above == 0 && v > limit) {\n'
             '                above = v + found;\n'
             '            }\n'
             '        }\n'
             '        found = above == 0 ? found + 1 : above;\n'),
            ('        for (uint256 i = 0; i < n; i++) {\n'
             '            if (i == 9) {\n'
             '                break;\n'
             '            }\n'
             '            acc += i * i;\n'
             '            unchecked {\n'
             '                if (acc > cap) {\n'
             '                    return acc - cap;\n'
             '                }\n'
             '            }\n'
             '        }\n'
             '        acc += 1000;\n',
             '        bool done;\n'
             '        for (uint256 i = 0; i < n; i++) {\n'
             '            if (!done && i < 9) {\n'
             '                acc += i * i;\n'
             '                if (acc > cap) {\n'
             '                    done = true;\n'
             '                    acc -= cap;\n'
             '                }\n'
             '            }\n'
             '        }\n'
             '        if (!done) {\n'
             '            acc += 1000;\n'
             '        }\n'),
        ], 'helper-loop-return')
    raise ValueError(f'unknown helper-loop-return variant: {variant}')


def stateful_for_loop_stride_source(fixture: str, variant: str) -> str:
    """Compare constant-stride `for` loops (#2975) with unit-stride loops that scale the index
    and perform the checked post-step explicitly."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        return _rename_identifiers(
            fixture,
            {'acc', 'b', 'bound', 'count', 'i', 'j', 'mode', 'n', 'n3', 'n32', 'p',
             'retVal', 's3', 'shouldBreak', 'skipVal', 'start', 'steps', 'stopVal',
             'total', 'u', 'v', 'x'},
        )
    if variant == 'unit-stride':
        return _replace_anchors(fixture, [
            ('        for (uint256 i; i < n; i += 32) {\n'
             '            acc += i + 1;\n'
             '        }\n',
             '        uint256 count = n == 0 ? 0 : ((n - 1) / 32) + 1;\n'
             '        for (uint256 c = 0; c < count; ++c) {\n'
             '            uint256 i = c * 32;\n'
             '            acc += i + 1;\n'
             '        }\n'),
            ('        for (uint256 i = start; i < bound; i = i + 3) {\n'
             '            acc += i * 2 + 1;\n'
             '        }\n'
             '        for (uint256 j = start; j < bound; j = 3 + j) {\n'
             '            acc += j + 5;\n'
             '        }\n',
             '        uint256 count = start < bound ? ((bound - start - 1) / 3) + 1 : 0;\n'
             '        for (uint256 c = 0; c < count; ++c) {\n'
             '            uint256 i = start + c * 3;\n'
             '            acc += i * 2 + 1;\n'
             '        }\n'
             '        for (uint256 d = 0; d < count; ++d) {\n'
             '            uint256 j = start + d * 3;\n'
             '            acc += j + 5;\n'
             '        }\n'),
            ('        for (uint256 i = 0; i < n; i += 3) {\n'
             '            steps += 1;\n'
             '            if (i == skipVal) {\n'
             '                continue;\n'
             '            }\n'
             '            if (i == stopVal) {\n'
             '                break;\n'
             '            }\n'
             '            if (i == retVal) {\n'
             '                return acc + i + 1000;\n'
             '            }\n'
             '            acc += i + 2;\n'
             '        }\n',
             '        uint256 count = n == 0 ? 0 : ((n - 1) / 3) + 1;\n'
             '        for (uint256 c = 0; c < count; ++c) {\n'
             '            uint256 i = c * 3;\n'
             '            steps += 1;\n'
             '            if (i == skipVal) {\n'
             '                continue;\n'
             '            }\n'
             '            if (i == stopVal) {\n'
             '                break;\n'
             '            }\n'
             '            if (i == retVal) {\n'
             '                return acc + i + 1000;\n'
             '            }\n'
             '            acc += i + 2;\n'
             '        }\n'),
            ('        uint256 start = type(uint256).max - 63;\n'
             '        for (uint256 i = start; i < type(uint256).max; i += 32) {\n'
             '            steps += 1;\n'
             '            if (i > type(uint256).max - 32) {\n'
             '                if (mode == 1) {\n'
             '                    return 77;\n'
             '                }\n'
             '                if (mode == 2) {\n'
             '                    continue;\n'
             '                }\n'
             '            }\n'
             '        }\n',
             '        uint256 start = type(uint256).max - 63;\n'
             '        for (uint256 c = 0; c < 2; ++c) {\n'
             '            uint256 i = start + c * 32;\n'
             '            steps += 1;\n'
             '            if (i > type(uint256).max - 32) {\n'
             '                if (mode == 1) {\n'
             '                    return 77;\n'
             '                }\n'
             '                if (mode == 2) {\n'
             '                    uint256 ovf = i + 32;\n'
             '                    steps += ovf;\n'
             '                    continue;\n'
             '                }\n'
             '            }\n'
             '            uint256 next = i + 32;\n'
             '            if (next == 0) {\n'
             '                revert();\n'
             '            }\n'
             '        }\n'),
            ('        uint256 start = type(uint256).max - 63;\n'
             '        for (uint256 i = start; i < type(uint256).max; i += 32) {\n'
             '            steps += 1;\n'
             '            count += 1;\n'
             '            if (shouldBreak == 1 && i > type(uint256).max - 32) {\n'
             '                break;\n'
             '            }\n'
             '        }\n',
             '        uint256 start = type(uint256).max - 63;\n'
             '        for (uint256 c = 0; c < 2; ++c) {\n'
             '            uint256 i = start + c * 32;\n'
             '            steps += 1;\n'
             '            count += 1;\n'
             '            if (shouldBreak == 1 && i > type(uint256).max - 32) {\n'
             '                break;\n'
             '            }\n'
             '            uint256 next = i + 32;\n'
             '            if (next == 0) {\n'
             '                revert();\n'
             '            }\n'
             '        }\n'),
            ('        uint256 p = 9;\n'
             '        for (p = 1; p < n3; p += 3) {\n'
             '            acc += p;\n'
             '        }\n'
             '        acc += p * 10;\n',
             '        uint256 pCount = 1 < n3 ? ((n3 - 2) / 3) + 1 : 0;\n'
             '        for (uint256 pc = 0; pc < pCount; ++pc) {\n'
             '            acc += 1 + pc * 3;\n'
             '        }\n'
             '        uint256 p = 1 + pCount * 3;\n'
             '        acc += p * 10;\n'),
            ('        for (uint256 b = 0; b < n3; ) {\n'
             '            acc += b + 1;\n'
             '            b += 3;\n'
             '        }\n',
             '        uint256 bCount = n3 == 0 ? 0 : ((n3 - 1) / 3) + 1;\n'
             '        for (uint256 bc = 0; bc < bCount; ++bc) {\n'
             '            acc += bc * 3 + 1;\n'
             '        }\n'),
            ('        unchecked {\n'
             '            for (uint256 u = 0; u < 10; u += 3) {\n'
             '                acc += u;\n'
             '            }\n'
             '        }\n',
             '        for (uint256 uc = 0; uc < 4; ++uc) {\n'
             '            acc += uc * 3;\n'
             '        }\n'),
        ], 'for-loop-stride')
    raise ValueError(f'unknown for-loop-stride variant: {variant}')


def stateful_byte_constant_conversions_source(fixture: str, variant: str) -> str:
    """Compare bytes(...) / string(...) byte-constant initializers with their literal forms."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = set(['HEX_BYTES', 'NAME', 'NAME_BYTES', 'REVISION', 'ROUND_TRIP', 'h', 'last', 'total', 'x'])
        return re.sub(r'\b[A-Za-z_][A-Za-z0-9_]*\b',
                      lambda m: m.group(0) + 'Renamed' if m.group(0) in names else m.group(0),
                      fixture)
    if variant == 'literal-initializers':
        replacements = {
            '= bytes("1");':
            '= "1";',
            '= bytes(NAME);':
            '= "Verity";',
            '= bytes(hex"0102ff");':
            '= hex"0102ff";',
            '= string(bytes("ab"));':
            '= "ab";',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError(f'missing byte-constant-conversions fixture anchor: {before}')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown byte-constant-conversions variant: {variant}')


def stateful_bytes_named_return_slice_struct_source(fixture: str, variant: str) -> str:
    """Compare named `bytes memory` returns, calldata-slice helper arguments and
    a bytes-member memory struct with the unnamed-return, inline-slice dialect.
    The inline slices keep solc's range-check order: `data[start:end]` is
    checked before `data.length - start`, and `data[0:4]` before `data.length - 4`."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {'x', 'encoded', 'tagged', 'data', 'mode', 'start', 'end', 'a', 'b', 'c',
                 'pair', 'input', 'domain', 'out', 'part', 'head', 'tail',
                 'p', 'g', 'buf', 'source', 'result', 't', 'n', 'flag'}
        token = r'//[^\n]*|"(?:\\.|[^"\\])*"|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + 'Renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'unnamed-returns':
        replacements = {
            """returns (bytes memory out) {
        out = abi.encodePacked(domain, keccak256(input));
    }""": """returns (bytes memory) {
        return abi.encodePacked(domain, keccak256(input));
    }""",
            """returns (bytes memory out) {
        if (x % 3 == 0) return out;
        if (x % 3 == 1) {
            out = abi.encodePacked(uint32(x));
        }
    }""": """returns (bytes memory) {
        if (x % 3 == 1) {
            return abi.encodePacked(uint32(x));
        }
        return "";
    }""",
            """returns (bytes memory out) {
        out = part;
    }""": """returns (bytes memory) {
        return part;
    }""",
            """returns (bytes memory out) {
        out = data;
    }""": """returns (bytes memory) {
        return data;
    }""",
            """returns (bytes memory out) {
        if (mode == 0) return out;
        out = abi.encodePacked(data, uint8(mode));
        if (mode == 1) return out;
        if (mode == 2) {
            out = copied(data[1:]);
            return out;
        }
        out = taggedDigest(out, uint8(mode));
    }""": """returns (bytes memory) {
        if (mode == 0) return "";
        if (mode == 1) return abi.encodePacked(data, uint8(mode));
        if (mode == 2) return copied(data[1:]);
        return taggedDigest(abi.encodePacked(data, uint8(mode)), uint8(mode));
    }""",
            """        bytes32 a = calldataDigest(data[start:end]);
        bytes32 b = memoryDigest(data[start:]);
        bytes32 c = calldataDigest(data[:end]);""": """        bytes32 a = keccak256(data[start:end]);
        bytes32 b = keccak256(abi.encodePacked(data[start:], uint8(data.length - start)));
        bytes32 c = keccak256(data[:end]);""",
            """        BytePair memory pair = splitPair(data);
        lastLength = pair.tail.length;
        lastDigest = keccak256(abi.encodePacked(keccak256(splitPair(data).head), pair.tail)) ^ memoryDigest(pair.head);""": """        lastDigest = keccak256(abi.encodePacked(keccak256(data[0:4]), data[4:data.length])) ^
            keccak256(abi.encodePacked(data[0:4], uint8(4)));
        lastLength = data.length - 4;""",
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError(f'missing bytes-named-return-slice-struct anchor: {before.splitlines()[0]}')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown bytes-named-return-slice-struct variant: {variant}')


def stateful_bytes_named_return_stateless_source(fixture: str, variant: str) -> str:
    """Compare the stateless named-return / slice / struct shape of #2623 with
    renamed identifiers and with unnamed `bytes memory` returns. The named
    `bytes calldata` root result stays named: an unnamed one returning a slice
    (`return data[start:]`) is outside the importer's slice."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {'x', 'data', 'start', 'out', 'part', 'head', 'tail', 'input', 'domain',
                 'ctx', 'm', 'sig', 'mPrime', 'h'}
        token = r'//[^\n]*|"(?:\\.|[^"\\])*"|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda match: match.group(0) + 'Renamed'
                      if match.group(0) in names else match.group(0), fixture)
    if variant == 'unnamed-returns':
        replacements = {
            """returns (bytes memory out) {
        out = abi.encodePacked(domain, keccak256(input));
    }""": """returns (bytes memory) {
        return abi.encodePacked(domain, keccak256(input));
    }""",
            """returns (bytes memory out) {
        out = data;
    }""": """returns (bytes memory) {
        return data;
    }""",
            """returns (bytes memory out) {
        if (x % 2 == 0) return out;
        out = tag(abi.encodePacked(x), uint8(x));
    }""": """returns (bytes memory) {
        if (x % 2 == 0) return "";
        return tag(abi.encodePacked(x), uint8(x));
    }""",
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError(f'missing bytes-named-return-stateless anchor: {before.splitlines()[0]}')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown bytes-named-return-stateless variant: {variant}')


def stateful_named_string_return_source(fixture: str, variant: str) -> str:
    """Compare named `string memory` root results (#2737) with renamed
    identifiers and with unnamed results returned explicitly."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {'x', 'name', 'label', 'current'}
        token = r'//[^\n]*|"(?:\\.|[^"\\])*"|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda match: match.group(0) + 'Renamed'
                      if match.group(0) in names else match.group(0), fixture)
    if variant == 'unnamed-returns':
        replacements = {
            """returns (string memory name) {
        if (x % 5 == 0) return name;
        if (x % 5 == 1) {
            name = "SequenceFixture";
        } else if (x % 5 == 2) {
            name = label;
        } else if (x % 5 == 3) {
            return "early";
        } else {
            name = string(abi.encodePacked("v", bytes32(x)));
            label = name;
        }
    }""": """returns (string memory) {
        if (x % 5 == 0) return "";
        if (x % 5 == 1) return "SequenceFixture";
        if (x % 5 == 2) return label;
        if (x % 5 == 3) return "early";
        label = string(abi.encodePacked("v", bytes32(x)));
        return label;
    }""",
            """returns (string memory current) {
        current = label;
    }""": """returns (string memory) {
        return label;
    }""",
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError(f'missing named-string-return anchor: {before.splitlines()[0]}')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown named-string-return variant: {variant}')


DYNAMIC_ARRAY_ROOT_RETURN_UNNAMED = {
    'dynamic-array-root-returns': {
        'function passBytes(': 'function callHook(',
        'mid = passBytes(': 'mid = callHook(',
        'library LocalGuard {': 'library CurrencyLibrary {',
        'function validate(': 'function transfer(',
        'LocalGuard.validate(': 'CurrencyLibrary.transfer(',
        'library LocalBitmap {': 'library TickBitmap {',
        'function mark(': 'function flipTick(',
        'LocalBitmap.mark(': 'TickBitmap.flipTick(',
        'function checkLocal(': 'function _callOptionalReturn(',
        '        checkLocal(': '        _callOptionalReturn(',
        'function run(uint256 v) external returns (bool ok, bytes memory data) {':
            'function run(uint256 v) external returns (bool, bytes memory) {',
        """returns (bool ok, bytes memory data) {
        ok = true;
        data = abi.encodePacked(uint16(0xdead));
        return _run(v);""": """returns (bool, bytes memory) {
        return _run(v);""",
        """returns (bool ok, bytes memory data) {
        if (v % 2 == 0) {
            return _run(v);
        }
        data = abi.encodePacked(uint8(v));""": """returns (bool, bytes memory) {
        if (v % 2 == 0) {
            return _run(v);
        }
        return (false, abi.encodePacked(uint8(v)));""",
        """returns (address[] memory added, uint256[] memory amounts) {
        uint256 n = x % 4;
        added = new address[](n);
        amounts = new uint256[](n);""": """returns (address[] memory, uint256[] memory) {
        uint256 n = x % 4;
        address[] memory added = new address[](n);
        uint256[] memory amounts = new uint256[](n);""",
        """        if (x % 7 == 6) return (members, amounts);
    }""": """        if (x % 7 == 6) return (members, amounts);
        return (added, amounts);
    }""",
        """returns (uint256 count, address[] memory all, uint256 sum) {
        count = members.length;
        return (count, members, total);""": """returns (uint256, address[] memory, uint256) {
        return (members.length, members, total);""",
        """returns (address[] memory head) {
        uint256 n = members.length < 2 ? members.length : 2;
        head = new address[](n);
        for (uint256 i = 0; i < n; ++i) {
            head[i] = members[i];
        }
    }""": """returns (address[] memory) {
        uint256 n = members.length < 2 ? members.length : 2;
        address[] memory head = new address[](n);
        for (uint256 i = 0; i < n; ++i) {
            head[i] = members[i];
        }
        return head;
    }""",
    },
    'dynamic-array-root-returns-stateless': {
        """returns (uint256[] memory items, uint256 next) {
        next = x % 5;
        if (next == 0) return (items, next);
        items = window(x);""": """returns (uint256[] memory, uint256) {
        uint256 next = x % 5;
        uint256[] memory items;
        if (next == 0) return (items, next);
        items = window(x);""",
        """        if (next == 4) return (new uint256[](next), low);
    }""": """        if (next == 4) return (new uint256[](next), low);
        return (items, next);
    }""",
        """returns (string memory name, bool[] memory flags, bytes memory tag) {
        name = "flags";
        flags = new bool[](2);
        flags[1] = true;
        tag = abi.encodePacked(uint16(0xbeef));
    }""": """returns (string memory, bool[] memory, bytes memory) {
        bool[] memory flags = new bool[](2);
        flags[1] = true;
        return ("flags", flags, abi.encodePacked(uint16(0xbeef)));
    }""",
    },
}


def stateful_dynamic_array_root_return_source(fixture: str, variant: str, name: str) -> str:
    """Compare dynamic root return tuples (#2707, #2723) with renamed
    identifiers and with unnamed results returned explicitly."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {'x', 'n', 'i', 'added', 'amounts', 'member', 'members', 'total', 'count', 'all',
                 'sum', 'head', 'w', 'items', 'next', 'narrow', 'low', 'name', 'flags', 'tag',
                 'xs'}
        token = r'//[^\n]*|"(?:\\.|[^"\\])*"|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda match: match.group(0) + 'Renamed'
                      if match.group(0) in names else match.group(0), fixture)
    if variant == 'unnamed-returns':
        for before, after in DYNAMIC_ARRAY_ROOT_RETURN_UNNAMED[name].items():
            if fixture.count(before) != 1:
                raise ValueError(f'missing {name} anchor: {before.splitlines()[0]}')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown {name} variant: {variant}')


def stateful_fixed_memory_array_source(fixture: str, variant: str) -> str:
    """Compare T[N] memory reference semantics with renamed and unrolled forms."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {'st', 't', 'i', 'k', 'x', 'words', 'shifted', 'picked', 'narrow', 'probe',
                 'bump', 'rotate', 'spread', 'pick'}
        return re.sub(r'\b[A-Za-z_][A-Za-z0-9_]*\b',
                      lambda m: m.group(0) + 'Renamed' if m.group(0) in names else m.group(0),
                      fixture)
    if variant == 'unrolled':
        # Unrolled loops, a loop-based rotation, and expanded compound
        # assignments write the same words through the same shared pointers.
        replacements = {
            '        for (uint256 i = 0; i < 4; i++) {\n'
            '            st[i] = st[i] ^ (i + 1);\n'
            '        }':
            '        st[0] = st[0] ^ 1;\n'
            '        st[1] = st[1] ^ 2;\n'
            '        st[2] ^= 3;\n'
            '        st[3] ^= 4;',
            '        st[0] = st[1];\n'
            '        st[1] = st[2];\n'
            '        st[2] = st[3];':
            '        for (uint256 i = 0; i < 3; i++) {\n'
            '            st[i] = st[i + 1];\n'
            '        }',
            'picked[x % 4] += 7;': 'picked[x % 4] = picked[x % 4] + 7;',
            'narrow[2] ^= 0x5a;': 'narrow[2] = narrow[2] ^ 0x5a;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError(f'missing fixed memory array fixture anchor: {before}')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown fixed-memory-arrays variant: {variant}')


def stateful_inline_array_literal_source(fixture: str, variant: str) -> str:
    """Compare inline array literals with zeroed arrays filled element by element."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {'t', 'k', 'x', 'table', 'acc', 'mixed', 'small', 'probe', 'field'}
        return re.sub(r'\b[A-Za-z_][A-Za-z0-9_]*\b',
                      lambda m: m.group(0) + 'Renamed' if m.group(0) in names else m.group(0),
                      fixture)
    if variant == 'element-writes':
        # A literal bound to a local is the same memory array as a zeroed
        # local written element by element in the same order.
        replacements = {
            'uint256[4] memory table = [uint256(0x0000000100000002), 0x0000000300000004, 0x0000000500000006, 0x0000000700000008];':
            'uint256[4] memory table;\n        table[0] = 0x0000000100000002;\n        table[1] = 0x0000000300000004;\n'
            '        table[2] = 0x0000000500000006;\n        table[3] = 0x0000000700000008;',
            'uint256[3] memory mixed = [x & 0xffff, x >> 240, uint256(7)];':
            'uint256[3] memory mixed;\n        mixed[0] = x & 0xffff;\n        mixed[1] = x >> 240;\n        mixed[2] = 7;',
            'uint8[3] memory small = [1, 2, 3];':
            'uint8[3] memory small;\n        small[0] = 1;\n        small[1] = 2;\n        small[2] = 3;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError(f'missing inline array literal fixture anchor: {before}')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown inline-array-literals variant: {variant}')


def stateful_helper_name_independence_source(fixture: str, variant: str) -> str:
    """An internal helper is modeled by its body: renaming or inlining it is unobservable."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        if fixture.count('calculatePositionKey') != 2:
            raise ValueError('missing helper-name-independence helper anchor')
        return fixture.replace('calculatePositionKey', 'combineWords')
    if variant == 'inlined':
        call = ('key = calculatePositionKey(address(uint160(x >> 96)), lower, upper, '
                'bytes32(x << 200));')
        body = ('key = bytes32((uint256(uint160(address(uint160(x >> 96)))) << 48) | '
                '((uint256(uint24(upper)) << 24) | uint256(uint24(lower)))) ^ bytes32(x << 200);')
        if fixture.count(call) != 1:
            raise ValueError('missing helper-name-independence call anchor')
        return fixture.replace(call, body)
    raise ValueError(f'unknown helper-name-independence variant: {variant}')


def stateful_dynamic_memory_array_source(fixture: str, variant: str) -> str:
    """Compare T[] / T[][] memory reference semantics with renamed and explicit forms."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {'a', 'b', 'c', 'd', 'i', 'j', 'n', 's', 'v', 'x', 'out', 'head', 'total', 'row',
                 'probe', 'add', 'scaled', 'split', 'bumpAll', 'vecSum', 'window', 'w', 'k', 'win', 'weight'}
        return re.sub(r'\b[A-Za-z_][A-Za-z0-9_]*\b',
                      lambda m: m.group(0) + 'Renamed' if m.group(0) in names else m.group(0),
                      fixture)
    if variant == 'explicit':
        # A named result becomes an unnamed return of a local, compound updates
        # are expanded, and the conditional alias gets an explicit else branch.
        replacements = {
            '    function add(uint256[] memory a, uint256[] memory b) internal pure returns (uint256[] memory c) {\n'
            '        c = new uint256[](a.length);\n':
            '    function add(uint256[] memory a, uint256[] memory b) internal pure returns (uint256[] memory) {\n'
            '        uint256[] memory c = new uint256[](a.length);\n',
            '            c[i] = addmod(a[i], b[i], Q);\n        }\n    }':
            '            c[i] = addmod(a[i], b[i], Q);\n        }\n        return c;\n    }',
            'a[i] += 1;': 'a[i] = a[i] + 1;',
            '        if (x % 2 == 1) {\n            d = c;\n        }':
            '        if (x % 2 == 1) {\n            d = c;\n        } else {\n            delete d;\n        }',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError(f'missing dynamic memory array fixture anchor: {before}')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown dynamic-memory-arrays variant: {variant}')


def stateful_default_local_source(fixture: str, variant: str) -> str:
    """Compare implicit scalar defaults to explicit defaults and renamed locals."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        for old in ('initial', 'small', 'previousCollateralToken', 'enabled', 'digest'):
            fixture = re.sub(r'\b' + old + r'\b', old + '_renamed', fixture)
        return fixture
    if variant == 'explicit':
        for declaration, count, value in (
            ('uint256 initial;', 1, '0'), ('uint8 small;', 1, '0'),
            ('address previousCollateralToken;', 2, 'address(0)'),
            ('bool enabled;', 1, 'false'), ('bytes32 digest;', 1, 'bytes32(0)')):
            if fixture.count(declaration) != count:
                raise ValueError(f'default-local anchor count changed: {declaration}')
            fixture = fixture.replace(declaration, declaration[:-1] + ' = ' + value + ';')
        return fixture
    raise ValueError(f'unknown default-local variant: {variant}')


def stateful_local_write_source(fixture: str, variant: str) -> str:
    """Keep local assignment, shadowing and deletion semantics unchanged."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = ('current', 'small', 'previousCollateralToken', 'enabled', 'digest', 'local')
        # Preserve strings (especially revert bytes) and comments verbatim.
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda match: match.group(0) + '_renamed'
                      if match.group(0) in names else match.group(0), fixture)
    if variant == 'explicit-zero':
        anchor = 'delete current;'
        if fixture.count(anchor) != 1:
            raise ValueError('local delete anchor changed')
        return fixture.replace(anchor, 'current = 0;')
    raise ValueError(f'unknown local-write variant: {variant}')


def stateful_invariant_for_source(fixture: str, variant: str) -> str:
    """Preserve loop bounds, checked increments and early-return behavior."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = ('total', 'bound', 'i', 'j')
        # Preserve strings (especially revert bytes) and comments verbatim.
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda match: match.group(0) + '_renamed'
                      if match.group(0) in names else match.group(0), fixture)
    if variant == 'assignment-step':
        for old, new in (('i++)', 'i += 1)'), ('j++)', 'j += 1)')):
            if fixture.count(old) != 1:
                raise ValueError(f'loop step anchor changed: {old}')
            fixture = fixture.replace(old, new)
        return fixture
    raise ValueError(f'unknown invariant-for variant: {variant}')


def abi_length_for_source(source: str, variant: str) -> str:
    """Equivalent ABI-length loops with the complete original malformed matrix."""
    if variant == 'baseline':
        return source
    if variant == 'renamed':
        import re
        for name in ('box', 'total', 'index'):
            source = re.sub(r'\b' + name + r'\b', name + '_renamed', source)
        return source
    if variant == 'assignment-step':
        anchor = 'index++)'
        if source.count(anchor) != 2:
            raise ValueError('ABI-length loop requires both location steps')
        return source.replace(anchor, 'index += 1)')
    raise ValueError(f'unknown ABI-length for variant: {variant}')


def stateful_helper_loop_source(fixture: str, variant: str) -> str:
    """Keep helper returns, caller continuation and exact revert bytes unchanged."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        return _rename_helper_loop(fixture)
    if variant == 'assignment-step':
        if fixture.count('i++)') != 2 or fixture.count('j++)') != 1:
            raise ValueError('helper loop step anchors changed')
        return fixture.replace('i++)', 'i += 1)').replace('j++)', 'j += 1)')
    raise ValueError(f'unknown helper-loop variant: {variant}')


def _rename_helper_loop(fixture: str) -> str:
    import re
    names = ('bound', 'total', 'i', 'j', 'term', 'result')
    token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|[A-Za-z_$][A-Za-z0-9_$]*'
    return re.sub(token, lambda m: m.group(0) + '_renamed'
                  if m.group(0) in names else m.group(0), fixture)


def stateful_packed_member_write_source(fixture: str, variant: str) -> str:
    """Preserve packed sibling words, captured alias keys and rollback behavior."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = ('key', 'selected', 'left', 'right', 'pair', 'outer', 'row')
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'explicit-delete':
        for name in ('selected', 'pair'):
            anchor = f'delete {name}.middle;'
            if fixture.count(anchor) != 1:
                raise ValueError('packed member delete anchor changed')
            fixture = fixture.replace(anchor, f'{name}.middle = 0;')
        return fixture
    raise ValueError(f'unknown packed-member variant: {variant}')


def stateful_helper_effect_source(fixture: str, variant: str) -> str:
    """Keep helper effects, caller continuation and exact revert strings intact."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = ('scratch', 'selected', 'result', 'update')
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'explicit-delete':
        for target in ('selected.low', 'entries[1]'):
            anchor = f'delete {target};'
            if fixture.count(anchor) != 1:
                raise ValueError('helper effect delete anchor changed')
            fixture = fixture.replace(anchor, f'{target} = 0;')
        return fixture
    raise ValueError(f'unknown helper-effect variant: {variant}')


def stateful_fixed_array_source(fixture: str, variant: str) -> str:
    """Preserve fixed-array packing, snapshots, bounds and rollback bytes."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = ('index', 'beforeWrite', 'observed', 'narrow', 'crossing', 'words')
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'explicit-delete':
        anchor = 'delete crossing[msg.sender][10];'
        if fixture.count(anchor) != 1:
            raise ValueError('fixed array delete anchor changed')
        return fixture.replace(anchor, 'crossing[msg.sender][10] = 0;')
    raise ValueError(f'unknown fixed-array variant: {variant}')


def stateful_array_write_order_source(fixture: str, variant: str) -> str:
    """Keep RHS/key/index effects, revert priority and capture exactly equal."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = ('stamp', 'matrix', 'fees', 'first', 'second', 'right', 'trace', 'selected', 'fee')
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'captured-rhs':
        anchor = 'matrix[first(x)][second(x)] = right(x);'
        if fixture.count(anchor) != 1:
            raise ValueError('write-order RHS anchor changed')
        return fixture.replace(anchor, 'uint256 rhs = right(x); matrix[first(x)][second(x)] = rhs;')
    raise ValueError(f'unknown array write-order variant: {variant}')


def stateful_discarded_helper_source(fixture: str, variant: str) -> str:
    """Preserve ignored-result effects, helper returns, events and reverts."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = ('value', 'input', 'bump', 'checked', 'DiscardedHelperLib')
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'explicit-result':
        anchor = '        bump(input);'
        if fixture.count(anchor) != 1:
            raise ValueError('discarded helper anchor changed')
        return fixture.replace(anchor, '        uint256 ignored = bump(input);')
    raise ValueError(f'unknown discarded-helper variant: {variant}')


def stateful_encoded_byte_local_source(fixture: str, variant: str) -> str:
    """Equivalent retained byte buffers, alias reads and branch scopes."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {'value', 'input', 'digest', 'encoded', 'prefixed', 'aliasBuffer',
                 'first', 'second', 'other', 'rootBytes', 'branchBytes', 'result'}
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'copy-alias':
        anchor = 'bytes memory aliasBuffer = prefixed;'
        if fixture.count(anchor) != 1:
            raise ValueError('encoded byte alias anchor changed')
        return fixture.replace(anchor, 'bytes memory aliasBuffer = abi.encodePacked(prefixed, hex"");')
    raise ValueError(f'unknown encoded-byte-local variant: {variant}')


def stateful_named_helper_return_source(fixture: str, variant: str) -> str:
    """Equivalent named result defaults, writes, scopes and assembly continuations."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {'value', 'input', 'result', 'seed', 'defaultResult', 'early',
                 'continuedAssembly', 'narrowAssembly', 'nested', 'booleanAssembly',
                 'addressAssembly', 'branchAssembly', 'branchValue', 'shadowedAssembly',
                 'shadowedValue', 'zero', 'first', 'second', 'third', 'narrow',
                 'flag', 'who', 'addressValue', 'booleanValue'}
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'explicit-fallthrough':
        anchors = {
            'function defaultResult() internal pure returns (uint256 result) { }':
            'function defaultResult() internal pure returns (uint256 result) { return result; }',
            '        result = result + 3;\n    }':
            '        result = result + 3;\n        return result;\n    }',
            '        result = result + 1;\n    }':
            '        result = result + 1;\n        return result;\n    }',
            '        result = result + 6;\n    }':
            '        result = result + 6;\n        return result;\n    }',
            '        result = result + zero;\n    }':
            '        result = result + zero;\n        return result;\n    }',
        }
        for before, after in anchors.items():
            if fixture.count(before) != 1:
                raise ValueError('named helper fallthrough anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown named-helper-return variant: {variant}')


def stateful_yul_numeric_source(fixture: str, variant: str) -> str:
    """Equivalent Yul word literals and pure wrapping addition."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {'value', 'input', 'result', 'literal', 'boundary', 'decimal',
                 'hexadecimal', 'wordEdge', 'wrapping', 'combined', 'left', 'middle', 'right'}
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'normalized':
        replacements = {
            'xor(input, 31)': 'xor(input, 0x1f)',
            'xor(input, 0x20)': 'xor(input, 32)',
            '0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff': str((1 << 256) - 1),
            'add(input, 1)': 'add(1, input)',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('Yul numeric normalization anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown Yul numeric variant: {variant}')


def stateful_solc_0810_source(fixture: str, variant: str) -> str:
    """Equivalent solc 0.8.10 sources with single- and double-quoted imports."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {'value', 'managementFee', 'feeSplit', 'input', 'tvl', 'fee', 'receiver'}
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'double-quoted':
        replacements = {
            "import './Solc0810Imported.sol';": 'import "./Solc0810Imported.sol";',
            'uint256 tvl = (input % 1000000) * 365 days + 365 days;':
            'uint256 tvl = ((input % 1000000) + 1) * 365 days;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('solc 0.8.10 double-quoted anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown solc 0.8.10 variant: {variant}')


def stateful_inheritance_source(fixture: str, variant: str) -> str:
    """Equivalent C3 inheritance sources with local renaming and explicit base qualification."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {'input', 'seed', 'direct', 'chained', 'bonus', 'x'}
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'qualified-super':
        replacements = {
            'return super.step(x);': 'return InheritanceRight.step(x);',
            'uint256 bonus = viaVirtual(seed);': 'uint256 bonus = InheritanceRoot.viaVirtual(seed);',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('inheritance qualified-super anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown inheritance variant: {variant}')


def stateful_void_helper_guard_source(fixture: str, variant: str) -> str:
    """Equivalent void-helper and guard sources with local renaming and explicit fallthrough."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {'input', 'seed', 'currentEpoch', 'hookZero', 'out', 'snapshot'}
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'explicit-else-and-return':
        replacements = {
            'require(input != 20, "void helper guard rollback");':
            'require(input != 20, "void helper guard rollback");\n        return out;',
            'function _emptyHook(uint256) internal pure returns (uint256) {}':
            'function _emptyHook(uint256) internal pure returns (uint256 zero) { return zero; }',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('void-helper-guards variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown void-helper-guards variant: {variant}')


def stateful_modifier_unchecked_compound_source(fixture: str, variant: str) -> str:
    """Equivalent modifier, unchecked, and compound-assignment sources with local renaming and expanded assignments."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {'input', 'seed', 'slot', 'localAcc', 'assigned', 'wrapMul', 'rawHelper', 'helperOut', 'localMirror', 'echoed', 'raw', 'delta'}
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-compound':
        replacements = {
            'localAcc += 17;': 'localAcc = localAcc + 17;',
            'localAcc -= 5;': 'localAcc = localAcc - 5;',
            '10 ** 3': '1000',
            '2 ** 8': '256',
            'uint256 echoed = (localMirror = seed + 11) + 6;':
            'localMirror = seed + 11;\n        uint256 echoed = localMirror + 6;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('modifier-unchecked-compound variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown modifier-unchecked-compound variant: {variant}')


def stateful_tuple_helper_source(fixture: str, variant: str) -> str:
    """Equivalent multi-return helper, parameter compound-assignment, and narrow literal event sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'input', 'seed', 'slot', 'gain', 'mgmtFee', 'netGain', 'baseClaim',
            'rate', 'interest', 'claimBasis', 'burnAmount', 'seedBonus',
            'gross', 'fee', 'boosted', 'clearedBasis', 'clearedBurn',
            'splitNet', 'localSecondary', 'feeAdjusted',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'explicit-return-and-literal':
        replacements = {
            'burnAmount = baseClaim;': 'burnAmount = baseClaim;\n        return (claimBasis, burnAmount);',
            'emit NarrowInitialized(type(uint8).max);': 'emit NarrowInitialized(255);',
            '(uint256 splitNet, ) = _splitWithParamCompound(seed + 30, (seed % 9) + 4);':
            '(uint256 splitNet, uint256 unusedBoost) = _splitWithParamCompound(seed + 30, (seed % 9) + 4);',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('tuple-helper variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown tuple-helper variant: {variant}')


def stateful_int256_contract_type_source(fixture: str, variant: str) -> str:
    """Equivalent int256 arithmetic/storage/mapping and contract-type sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'input', 'seed', 'slot', 'candidate', 'fallbackPeer', 'preferCandidate',
            'baseDelta', 'step', 'flipped', 'scaled', 'boundTag', 'wrapProbe',
            'maxEdge', 'minEdge', 'negMin', 'defaultPeer', 'chosen', 'rawSigned',
            'adjusted', 'peerWord', 'one', 'negOne',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-signed-and-cast':
        replacements = {
            'scaled += 4;':
            'scaled = scaled + 4;',
            'scaled -= 2;':
            'scaled = scaled - 2;',
            'IPeer defaultPeer;':
            'IPeer defaultPeer = IPeer(address(0));',
            'signedDeltaBySlot[slot] += adjusted;':
            'signedDeltaBySlot[slot] = signedDeltaBySlot[slot] + adjusted;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('int256-contract-types variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown int256-contract-types variant: {variant}')


def stateful_fn_ptr_struct_delete_modifier_source(fixture: str, variant: str) -> str:
    """Equivalent function-pointer, mapping-struct delete, and post-placeholder modifier sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'input', 'seed', 'slot', 'subKey', 'pickFirst', 'tag',
            'calcFn', 'recordFn', 'pairFn', 'computed', 'p0', 'p1',
            'ord', 'ordSum', 'nestedSum', 'a', 'b', 'val', 'x', 'y',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-delete-and-modifier':
        replacements = {
            'preCounter += tag + 1;':
            'preCounter = preCounter + tag + 1;',
            'postCounter += tag + 2;':
            'postCounter = postCounter + tag + 2;',
            'delete orders[slot];':
            'orders[slot].amount = 0;\n            orders[slot].fee = 0;\n            orders[slot].epoch = 0;',
            'delete nestedOrders[slot][subKey];':
            'nestedOrders[slot][subKey].amount = 0;\n            nestedOrders[slot][subKey].fee = 0;\n            nestedOrders[slot][subKey].epoch = 0;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('fn-ptr-struct-delete-modifier variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown fn-ptr-struct-delete-modifier variant: {variant}')


def stateful_empty_array_bytes_calldata_source(fixture: str, variant: str) -> str:
    """Equivalent empty-body dynamic array return and bytes calldata root parameter sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        renamed = fixture.replace(
            'function getRewardTokens() external view returns (address[] memory) {}',
            'function getRewardTokens() external view returns (address[] memory rewardTokens) {}',
        ).replace(
            'function redeemRewards(bytes calldata) external returns (uint256[] memory) {}',
            'function redeemRewards(bytes calldata ignoredData) external returns (uint256[] memory amounts) {}',
        )
        if renamed == fixture:
            raise ValueError('empty-array-bytes-calldata renamed anchor changed')
        names = {'payload', 'tag', 'len', 'out', 'value'}
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), renamed)
    if variant == 'expanded-length-and-accum':
        replacements = {
            'emptyFlag = (payload.length == 0);':
            'emptyFlag = (len == 0);',
            'totalSeen += len + 1;':
            'totalSeen = totalSeen + len + 1;',
            'lengthByTag[tag] += lastLength + 1;':
            'lengthByTag[tag] = lengthByTag[tag] + lastLength + 1;',
            'totalSeen += lengthByTag[tag];':
            'totalSeen = totalSeen + lengthByTag[tag];',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('empty-array-bytes-calldata variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown empty-array-bytes-calldata variant: {variant}')


def stateful_overload_const_error_cond_tuple_tload_source(fixture: str, variant: str) -> str:
    """Equivalent same-contract overload, constant custom-error arg, conditional tuple, and tload sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'input', 'seed', 'owner', 'spender', 'maturity',
            'start', 'end', 'feeLower', 'feeUpper', 'locked',
            'interpolated', 'baseSlot', 'key1', 'key2', 'slot',
            'value', 'emitEvent', 'ZERO_WORD', 'CBP_SCALE', 'LOCK_BASE_SLOT',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-error-and-accum':
        replacements = {
            'require(input != 19, BoundError(address(0), type(uint8).max, ZERO_WORD));':
            'require(input != 19, BoundError(address(0), 255, 0));',
            'revert BoundError(address(0), type(uint8).max, ZERO_WORD);':
            'revert BoundError(address(0), 255, 0);',
            'approvalCount += 1;':
            'approvalCount = approvalCount + 1;',
            'feeAccumulator += interpolated + (locked ? 1000 : 1) + allowances[owner][spender];':
            'feeAccumulator = feeAccumulator + interpolated + (locked ? 1000 : 1) + allowances[owner][spender];',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('overload-const-error-cond-tuple-tload variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown overload-const-error-cond-tuple-tload variant: {variant}')


def stateful_struct_fixed_array_and_fixed_return_source(fixture: str, variant: str) -> str:
    """Equivalent struct fixed-size array member and root fixed-size array return sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'input', 'id', 'seed', 'writeIdx', 'readIdx', 'snap', 'fees',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-array-and-return':
        replacements = {
            'position[id][msg.sender].credit += uint128(seed);':
            'position[id][msg.sender].credit = position[id][msg.sender].credit + uint128(seed);',
            'delete position[id][msg.sender].fees[1];':
            'position[id][msg.sender].fees[1] = 0;',
            'pool[id].total += seed;':
            'pool[id].total = pool[id].total + seed;',
            'uint16[3] memory fees = settlementFeeCbps[id];\n        return fees;':
            'return [settlementFeeCbps[id][0], settlementFeeCbps[id][1], settlementFeeCbps[id][2]];',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('struct-fixed-array-and-fixed-return variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown struct-fixed-array-and-fixed-return variant: {variant}')


def stateful_msg_data_and_enum_source(fixture: str, variant: str) -> str:
    """Equivalent msg.data / _msgData() and enum support sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'raw', 'mode', 'value', 'r', 'nextR', 'adj', 'msgLen',
            'input', 'rawMode', 'm', 'span', 'current', 'x', 'next', 'adjusted',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-enum-and-msgdata':
        replacements = {
            'return _msgData();':
            'return msg.data;',
            'uint256 msgLen = _msgData().length + msg.data.length;':
            'uint256 msgLen = msg.data.length + _msgData().length;',
            'totalScore += adj + uint256(uint8(nextR)) + msgLen;':
            'totalScore = totalScore + adj + uint256(uint8(nextR)) + msgLen;',
            'totalScore += adj + uint256(uint8(nextR)) + span;':
            'totalScore = totalScore + adj + uint256(uint8(nextR)) + span;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('msg-data-and-enum variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown msg-data-and-enum variant: {variant}')


def stateful_exp_and_bitwise_shift_source(fixture: str, variant: str) -> str:
    """Equivalent exponentiation, bitwise, shift, and compound assignment sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'x', 'y', 'z', 'bitmap', 'bit', 'a', 'b', 'value', 'result', 'candidate',
            'input', 'exp', 'scale', 'sq', 'wrappedPow', 'bitIdx', 'nextMap', 'upper', 'metric', 's',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-exp-and-bitwise':
        replacements = {
            'nextMap |= uint128(1 << (input % 16));':
            'nextMap = nextMap | uint128(1 << (input % 16));',
            'nextMap &= uint128(0x7fffffffffffffffffffffffffffffff);':
            'nextMap = nextMap & uint128(0x7fffffffffffffffffffffffffffffff);',
            'nextMap ^= ~uint128(input & 0xff);':
            'nextMap = nextMap ^ ~uint128(input & 0xff);',
            'nextMap >>= uint8((input % 2) + 1);':
            'nextMap = nextMap >> uint8((input % 2) + 1);',
            'nextMap <<= uint8(input % 3);':
            'nextMap = nextMap << uint8(input % 3);',
            'metric /= ((input % 3) + 1);':
            'metric = metric / ((input % 3) + 1);',
            'metric %= 1000000007;':
            'metric = metric % 1000000007;',
            's >>= uint8((input % 3) + 1);':
            's = s >> uint8((input % 3) + 1);',
            's <<= 1;':
            's = s << 1;',
            's /= int256(2);':
            's = s / int256(2);',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('exp-and-bitwise-shifts variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown exp-and-bitwise-shifts variant: {variant}')


def stateful_while_clz_and_struct_loc_source(fixture: str, variant: str) -> str:
    """Equivalent bounded while-loop, Yul clz, and struct location/local sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'x', 'r', 'z', 'bitmap', 'value', 'result', 'v', 'bit', 'count',
            'pending', 'acc', 'cfg', 'b', 'idx', 'aliasB', 's', 'cdAlias',
            'memCopy', 'bundle', 'pivot', 'n', 'lastIdx', 'cdLast', 'memFirst',
            'helperScore', 'digest', 'clzMetric', 'halvingMetric', 'popMetric',
            'msbSumMetric', 'metrics', 'input', 'z0', 'nonzero', 'l2a', 'l2b',
            'pc', 'sb', 'delta', 'z1',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-while-and-struct-loc':
        replacements = {
            'bit >>= 1;':
            'bit = bit >> 1;',
            'v &= (v - 1);':
            'v = v & (v - 1);',
            'pending = _clearBit(pending, i);':
            'pending &= ~(1 << i);',
            'Step memory memFirst = bundle.steps[lastIdx - lastIdx];':
            'Step memory memFirst = bundle.steps[0];',
            'totalScore += acc + helperScore;':
            'totalScore = totalScore + acc + helperScore;',
            'totalScore += delta;':
            'totalScore = totalScore + delta;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('while-clz-and-struct-loc variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown while-clz-and-struct-loc variant: {variant}')


def stateful_yul_builtins_and_encode_selector_source(fixture: str, variant: str) -> str:
    """Equivalent Yul arithmetic/bitwise/context builtins and abi.encodeWithSelector sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'result', 'a', 'b', 'base', 'exponent', 'idx', 'word', 'byteIdx',
            'input', 'token', 'recipient', 'amount', 'transferCall', 'aliasCall',
            'd1', 'd2', 'd3', 'd4', 'digest', 'signedA', 'signedB', 'q', 'r',
            'cmpBits', 'powVal', 'pickedByte', 'ext0', 'extWide', 'ctxMix',
            'yulMetric', 'd',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-selector-and-yul':
        replacements = {
            'bytes memory aliasCall = transferCall;\n        bytes32 d1 = keccak256(aliasCall);':
            'bytes32 d1 = keccak256(transferCall);',
            'totalScore += (uint256(digest) & 0xffffffff) + (yulMetric & 0xffffffff);':
            'totalScore = totalScore + (uint256(digest) & 0xffffffff) + (yulMetric & 0xffffffff);',
            'totalScore += 999;':
            'totalScore = totalScore + 999;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('yul-builtins-and-encode-selector variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown yul-builtins-and-encode-selector variant: {variant}')


def stateful_array_string_params_and_context_source(fixture: str, variant: str) -> str:
    """Equivalent dynamic scalar-array/string parameter, string local, selfbalance, and tx.origin sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'result', 'a', 'b', 's', 'vals', 'addrs', 'acc', 'caps', 'input',
            'balA', 'balB', 'balYul', 'origSol', 'origYul', 'baseTag', 'rightTag',
            'combined', 'wrapped', 'strMetric', 'digest', 'ctxMetric', 'amounts',
            'recipients', 'label', 'tag', 'rolling', 'cdSum', 'memSum', 'fullLabel',
            'labelMetric', 'finalDigest', 'metric', 'scale', 'direct', 'memTotal',
            'reasonTag', 'd', 'recipient', 'amount', 'balSum', 'amountsLen',
            'recipientsLen', 'orig',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-array-string-context':
        replacements = {
            'totalScore += (uint256(digest) & 0xffffffff) + ctxMetric;':
            'totalScore = totalScore + (uint256(digest) & 0xffffffff) + ctxMetric;',
            'totalScore += (uint256(finalDigest) & 0xffffffff) + metric;':
            'totalScore = totalScore + (uint256(finalDigest) & 0xffffffff) + metric;',
            'totalScore += metric;':
            'totalScore = totalScore + metric;',
            'totalScore += 999;':
            'totalScore = totalScore + 999;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('array-string-params-and-context variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown array-string-params-and-context variant: {variant}')


def stateful_bytes_memory_and_abi_encode_call_source(fixture: str, variant: str) -> str:
    """Equivalent bytes memory parameter/helper/local, .length, bytes.concat/string.concat, abi.encodeWithSignature, and abi.encodeCall sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'payload', 'salt', 'recipient', 'amount', 'delta', 'tag', 'pingData',
            'notifyData', 'settleData', 'sigData', 'buf', 'weight', 'a', 'b',
            'input', 'tagWord', 'batch', 'envelope', 'label', 'fullLabel',
            'inlineCallLen', 'inlineSigLen', 'concatLen', 'totalLen', 'bufMetric',
            'digest', 'lengthMetric', 'memPayload', 'cdPayload', 'wrappedMem',
            'copiedCd', 'memMetric', 'cdMetric', 'joined', 'lenSum', 'callData', 'innerHash', 'combined',
            'metric', 'errBuf', 'd', 'errLen', 'account',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-bytes-memory-encode-call':
        replacements = {
            'return string.concat(a, ":", b);':
            'return string(abi.encodePacked(a, ":", b));',
            'totalScore += (uint256(digest) & 0xffffffff) + lengthMetric;':
            'totalScore = totalScore + (uint256(digest) & 0xffffffff) + lengthMetric;',
            'totalScore += (uint256(digest) & 0xffffffff) + metric;':
            'totalScore = totalScore + (uint256(digest) & 0xffffffff) + metric;',
            'totalScore += 999;':
            'totalScore = totalScore + 999;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('bytes-memory-and-abi-encode-call variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown bytes-memory-and-abi-encode-call variant: {variant}')


def stateful_dynamic_bytes_and_string_return_source(fixture: str, variant: str) -> str:
    """Equivalent dynamic bytes/string root return, _concat(string,string), and modifier post-statement sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'caller', 'amount', 'delta', '_a', '_b', 'payload', 'salt', 'input',
            'label', 'saltWord', 'packed', 'combinedLen', 'digest', 'metric',
            'a', 'b', 'mode', 'lenSum', 'kind', 'memPart', 'cdPart', 'modeTag',
            'signedDelta', 'errLabel', 'd', 'errLen',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-dynamic-return':
        replacements = {
            'return string.concat(a, "-", b);':
            'return string(abi.encodePacked(a, "-", b));',
            'returnCount += 1;':
            'returnCount = returnCount + 1;',
            'totalScore += (delta & 0xffff) + returnCount;':
            'totalScore = totalScore + (delta & 0xffff) + returnCount;',
            'totalScore += (uint256(digest) & 0xffffffff) + metric;':
            'totalScore = totalScore + (uint256(digest) & 0xffffffff) + metric;',
            'totalScore += 999;':
            'totalScore = totalScore + 999;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1 and before != 'returnCount += 1;':
                raise ValueError('dynamic-bytes-and-string-return variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown dynamic-bytes-and-string-return variant: {variant}')


def stateful_bytes_and_string_storage_source(fixture: str, variant: str) -> str:
    """Equivalent string/bytes storage variable read, write, length, delete, and return sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'delta', 'name_', 'symbol_', 'input', 'branch', 'saltWord', 'nameLen',
            'symLen', 'payLen', 'totalLen', 'digest', 'metric', 'newName',
            'newPayload', 'mode', 'kind', 'combinedLen', 'd', 'errLen', 'lenMetric',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-bytes-string-storage':
        replacements = {
            '_symbol = string.concat(_name, ":tag");':
            '_symbol = string(abi.encodePacked(_name, ":tag"));',
            '_name = string.concat(newName, "-", _symbol);':
            '_name = string(abi.encodePacked(newName, "-", _symbol));',
            'syncCount += 1;':
            'syncCount = syncCount + 1;',
            'totalScore += (delta & 0xffff) + bytes(_name).length + _payload.length;':
            'totalScore = totalScore + (delta & 0xffff) + bytes(_name).length + _payload.length;',
            'totalScore += (uint256(digest) & 0xffffffff) + metric;':
            'totalScore = totalScore + (uint256(digest) & 0xffffffff) + metric;',
            'totalScore += 999;':
            'totalScore = totalScore + 999;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1 and before != 'syncCount += 1;':
                raise ValueError('bytes-and-string-storage variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown bytes-and-string-storage variant: {variant}')


def stateful_yul_block_mulmod_tstore_source(fixture: str, variant: str) -> str:
    """Equivalent multi-statement Yul block, mulmod/addmod, tstore, and *= compound assignment sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'slot', 'nextValue', 'prevValue', 'current', 'x', 'y', 'denominator',
            'result', 'prod0', 'prod1', 'mm', 'remainder', 'twos', 'inverse',
            'a', 'b', 'modVal', 'out', 'localAcc', 'step', 'm', 'input', 'prev',
            'prevA', 'afterA', 'loaded', 'restoredA', 'modBase', 'solMul', 'solAdd',
            'yulZeroMod', 'bigX', 'bigY', 'bigDenom', 'scaled', 'mixed', 'factor',
            'localProd', 'sVal', 'bucketKey', 'combined', 'digest', 'slotKey',
            'weight', 'denom', 'oldVal', 'safeDenom', 'mVal', 'aVal', 'cur',
            'next', 'finalLock', 'currentLock', 'summary', 'slotA', 'slotB', 'pulseScore',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-yul-mulmod-tstore':
        replacements = {
            'localProd *= factor;':
            'localProd = localProd * factor;',
            'packedScale *= uint128(factor);':
            'packedScale = packedScale * uint128(factor);',
            'narrowCounter *= uint64(factor + 0x100000001);':
            'narrowCounter = narrowCounter * uint64(factor + 0x100000001);',
            'sVal *= -3;':
            'sVal = sVal * -3;',
            'signedMetric *= sVal;':
            'signedMetric = signedMetric * sVal;',
            'bucketMul[bucketKey] *= factor;':
            'bucketMul[bucketKey] = bucketMul[bucketKey] * factor;',
            'weight += 2;':
            'weight += 1 + 1;',
            'totalScore += (uint256(digest) & 0xffffffff) + combined;':
            'totalScore = totalScore + (uint256(digest) & 0xffffffff) + combined;',
            'totalScore += 999;':
            'totalScore = totalScore + 999;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('yul-block-mulmod-tstore variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown yul-block-mulmod-tstore variant: {variant}')


def stateful_merkle_and_nonces_source(fixture: str, variant: str) -> str:
    """Equivalent extended scalar constants, scratch-space Yul mstore/keccak256, bytes32 shifts, and ++/-- sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'left', 'right', 'value', 'word', 'a', 'b', 'owner', 'nonce', 'current',
            'leafHash', 'leafIndex', 'p0', 'p1', 'currentHash', 'input', 'expectedNonce',
            'afterFirst', 'beforeDec', 'localCounter', 'postInc', 'preInc', 'postDec',
            'preDec', 'narrowLocal', 'narrowPost', 'narrowPre', 'preStep', 'postStep',
            'sDelta', 'sPost', 'sPre', 'cursorSnap', 'boxKey', 'hitBefore', 'hitAfter',
            'g1', 'g2', 'gridBefore', 'gridAfter', 'leaf', 'sib0', 'sib1', 'shiftedMask',
            'merkleOut', 'score', 'summary',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-merkle-and-nonces':
        replacements = {
            '\n        localCounter++;':
            '\n        localCounter += 1;',
            '\n        --localCounter;':
            '\n        localCounter -= 1;',
            'narrowLocal--;':
            'narrowLocal -= 1;',
            'stepCount--;':
            'stepCount -= 1;',
            'signedCursor++;':
            'signedCursor += 1;',
            'boxes[boxKey].misses++;':
            'boxes[boxKey].misses += 1;',
            '--boxes[boxKey].misses;':
            'boxes[boxKey].misses -= 1;',
            'gridNonce[g1][g2]--;':
            'gridNonce[g1][g2] -= 1;',
            'sib0 <<= (input & 7);':
            'sib0 = sib0 << (input & 7);',
            'sib1 >>= ((input >> 3) & 7);':
            'sib1 = sib1 >> ((input >> 3) & 7);',
            'totalScore += (uint256(merkleOut) & 0xffffffff) + score;':
            'totalScore = totalScore + (uint256(merkleOut) & 0xffffffff) + score;',
            'totalScore += 999;':
            'totalScore = totalScore + 999;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('merkle-and-nonces variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown merkle-and-nonces variant: {variant}')


def stateful_multiproof_mapping_keys_verifiers_source(fixture: str, variant: str) -> str:
    """Equivalent dynamic memory scalar array allocation/write, extended mapping keys/struct members, and root named Yul return sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'left', 'right', 'value', 'a', 'b', 'slot', 'oldValue', 'proof',
            'proofFlags', 'leaves', 'merkleRoot', 'leavesLen', 'proofFlagsLen',
            'hashes', 'leafPos', 'hashPos', 'proofPos', 'input', 'resultAddr',
            'badLeaves', 'badProof', 'badFlags', 'root', 'verifierId', 'feed',
            'maxDiff', 'isEnabled', 'delta', 'user', 'nKey', 'mode', 'tSlot',
            'nextActor', 'prevActor', 'loadedActor', 'score', 'exitSlot',
            'dirtyWord', 'r0', 'summary', 'caller',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-multiproof-verifiers':
        replacements = {
            'narrowKeyScores[nKey] += uint256(maxDiff);':
            'narrowKeyScores[nKey] = narrowKeyScores[nKey] + uint256(maxDiff);',
            'signedKeyScores[delta] += (input & 0x1f) + 1;':
            'signedKeyScores[delta] = signedKeyScores[delta] + (input & 0x1f) + 1;',
            'boolKeyScores[verifiers[verifierId].enabled] += 3;':
            'boolKeyScores[verifiers[verifierId].enabled] = boolKeyScores[verifiers[verifierId].enabled] + 3;',
            'modeKeyScores[mode] += 5;':
            'modeKeyScores[mode] = modeKeyScores[mode] + 5;',
            'feedKeyScores[verifiers[verifierId].oracle] += 7;':
            'feedKeyScores[verifiers[verifierId].oracle] = feedKeyScores[verifiers[verifierId].oracle] + 7;',
            'totalScore += score;':
            'totalScore = totalScore + score;',
            'totalScore += 999;':
            'totalScore = totalScore + 999;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('multiproof-mapping-keys-verifiers variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown multiproof-mapping-keys-verifiers variant: {variant}')


def stateful_udvt_param_assign_struct_hash_source(fixture: str, variant: str) -> str:
    """Equivalent user-defined value types, direct parameter assignment, chained/conditional multi-returns, and dynamic memory array/bundle hashing sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'c', 'delta', 'cap', 'tokens', 'digest', 'words', 'items', 'step',
            'bonus', 'id', 'raw', 'a', 'b', 'pickChained', 'item', 'tok', 'fac',
            'act', 'th', 'bundle', 'clockTag', 'itemHashes', 'cdHash', 'memCopy',
            'memHash', 'itemsDigest', 'cw', 'input', 'callerCopy', 'scrubbed',
            'clk', 'clockWord', 'sid', 'shortTag', 'tokHash', 'wordHash',
            'pairVal', 'pairTag', 'combinedDigest', 'addBonus',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-udvt-param-struct-hash':
        replacements = {
            'step = step * 2 + bonus;':
            'step = (step << 1) + bonus;',
            'raw = raw + delta;':
            'raw += delta;',
            'a = a + 7;':
            'a += 7;',
            'totalScore += (uint256(lastDigest) & 0xffff) + bundle.items.length;':
            'totalScore = totalScore + (uint256(lastDigest) & 0xffff) + bundle.items.length;',
            'totalScore += delta;':
            'totalScore = totalScore + delta;',
            'totalScore += 999;':
            'totalScore = totalScore + 999;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('udvt-param-assign-struct-hash variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown udvt-param-assign-struct-hash variant: {variant}')


def stateful_struct_mapping_and_bytes4_interface_source(fixture: str, variant: str) -> str:
    """Equivalent nested struct mappings, bytes4 scalars/casts/bitwise ops, and type(I).interfaceId sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'role', 'account', 'neededRole', 'previousAdminRole',
            'newAdminRole', 'sel', 'maskVal', 'out',
            'maskBytes', 'combined', 'scopeId', 'weightTag', 'delta', 'scoped',
            'w', 'activeBit', 'tag', 'ok', 'scrubbed', 'word32', 'digest',
            'bonus', 'input', 'caller', 'peer', 'branch', 'weightKey',
            'weightNow', 'scopedMetric', 'probeIface', 'ifaceSupported',
            'scrubbedWord', 'roleBit', '_msgSender', '_checkRole',
            '_setRoleAdmin', '_grantRole', '_revokeRole', '_scrubSelector',
            '_syncScopedRole',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-struct-mapping-bytes4':
        replacements = {
            '_roles[role].grantCount += 1;':
            '_roles[role].grantCount = _roles[role].grantCount + 1;',
            'combined ^= type(IERC165Lite).interfaceId;':
            'combined = combined ^ type(IERC165Lite).interfaceId;',
            'scoped.weights[weightTag] += delta + 3;':
            'scoped.weights[weightTag] = scoped.weights[weightTag] + delta + 3;',
            'scoped.grantCount += 1;':
            'scoped.grantCount = scoped.grantCount + 1;',
            'totalScore += delta;':
            'totalScore = totalScore + delta;',
            'totalScore += 999;':
            'totalScore = totalScore + 999;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('struct-mapping-and-bytes4-interface variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown struct-mapping-and-bytes4-interface variant: {variant}')


def stateful_erc2981_holders_arrays_msghash_source(fixture: str, variant: str) -> str:
    """Equivalent ERC2981 whole-struct storage/memory locals, holder .selector, Arrays.unsafeMemoryAccess, and MessageHashUtils sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'tokenId', 'salePrice', 'royalty', 'feeNumerator', 'denominator',
            'arr', 'pos', 'res', 'messageHash', 'digest', 'validator', 'data',
            'domainSeparator', 'structHash', 'ptr', 's', 'result',
            'sel721', 'sel1155', 'combinedSel', 'ethDigest', 'validatorDigest',
            'typedDigest', 'input', 'candidate', 'fraction', 'mode', 'rcv',
            'amt', 'amounts', 'receivers', 'pickedAmt', 'pickedRcv', 'ss',
            'ssLen', 'sel', 'valDigest', 'delta', 'defFrac',
            '_feeDenominator', '_setDefaultRoyalty', '_deleteDefaultRoyalty',
            '_setTokenRoyalty', '_resetTokenRoyalty', '_unsafeMemoryAccessUint',
            '_unsafeMemoryAccessAddress', '_toEthSignedMessageHash',
            '_toDataWithIntendedValidatorHash', '_toTypedDataHash',
            '_shortStringByteLength',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-erc2981-holders-arrays-msghash':
        replacements = {
            'totalScore += (uint256(typedDigest) & 0xffff) + royaltyAmount + uint256(lastSelectorWord & 0xff);':
            'totalScore = totalScore + (uint256(typedDigest) & 0xffff) + royaltyAmount + uint256(lastSelectorWord & 0xff);',
            'totalScore += delta;':
            'totalScore = totalScore + delta;',
            'totalScore += 777;':
            'totalScore = totalScore + 777;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('erc2981-holders-arrays-msghash variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown erc2981-holders-arrays-msghash variant: {variant}')


def stateful_enumerable_set_map_storage_arrays_source(fixture: str, variant: str) -> str:
    """Equivalent EnumerableSet, EnumerableMap, Arrays.unsafeAccess, and dynamic storage arrays sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'set', 'map', 'arr', 'pos', 'index', 'position', 'valueIndex',
            'lastIndex', 'lastValue', 'len', 'store', 'result', 'atKey',
            'val', 'ok', 'baseRate', 'last', 'input', 'branch',
            'acct1', 'acct2', 'fac', 'bucketId', 'slotRef', 'poppedSlot', 'hasAcct2',
            'lim2', 'exact', 'hasZero', 'zeroLim', 'trancheSnapshot',
            'snapSum', 'mapLen', 'k0', 'v0', 'bLen', 'firstBorrower', 'cLen',
            'lim1', 'tLen', 'summary', 'digest', 'metric', 'mode',
            'impossible', 'bad', 'snap', 'acc', '_getRegistryStorage',
            '_pushAndAdjustRate',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-enumerable-set-map-storage-arrays':
        replacements = {
            'arr[last] += 3;':
            'arr[last] = arr[last] + 3;',
            'totalScore += metric;':
            'totalScore = totalScore + metric;',
            'snapSum += trancheSnapshot[0];':
            'snapSum = snapSum + trancheSnapshot[0];',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('enumerable-set-map-storage-arrays variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown enumerable-set-map-storage-arrays variant: {variant}')


def stateful_checkpoints_and_struct_arrays_source(fixture: str, variant: str) -> str:
    """Equivalent OpenZeppelin Checkpoints, binary-search while loops, named struct constructors, and struct storage arrays sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'a', 'b', 'self', 'key', 'value', 'len', 'pos', 'low', 'high', 'mid',
            'ckpt', 'last', 'result', 'seed', 'input', 'branch', 'voter',
            'stepDelta', 'nextClock', 'nextSupply', 'clock', 'oldVal', 'newVal',
            'pushed', 'lastIdx', 'cur', 'k', 'firstCkpt', 'cLen', 'hasLatest',
            'latestKey', 'latestVal', 'queryKey', 'recentVal',
            'voterVal', 'chosen', 'recSum', 'r0', 'summary',
            'digest', 'metric', 'mode', 'bad', 'up', '_getGovernanceStorage',
            '_makeRecord',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-checkpoints-and-struct-arrays':
        replacements = {
            'trancheRecords[0].assets += 9;':
            'trancheRecords[0].assets = trancheRecords[0].assets + 9;',
            'trancheRecords[0].shares += 2;':
            'trancheRecords[0].shares = trancheRecords[0].shares + 2;',
            'totalScore += metric;':
            'totalScore = totalScore + metric;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('checkpoints-and-struct-arrays variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown checkpoints-and-struct-arrays variant: {variant}')


def stateful_wad_exp_and_three_key_mapping_source(fixture: str, variant: str) -> str:
    """Equivalent WAD exponential library, 3-key scalar/struct mappings, and top-level fixed-size storage arrays sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'x', 'd', 'ln2', 'offset', 'q', 'r', 'secondTerm', 'thirdTerm', 'expR',
            'level', 'ratio', 'spacing', 'low', 'high', 'mid', 'input', 'rawLevel',
            'alignedLevel', 'recoveredLevel', 'idx4', 'idx3', 'snapFees', 'snapCaps',
            'delegate', 'side', 'nAfterInc', 'groupId', 'bucket', 'qSnap',
            'd0', 'd1', 'feeSummary', 'capSummary', 'nonceSummary', 'q0',
            'quotaSummary', 'boundedSpacing', 'recovered',
            'divHalfDownUnchecked', 'wadExp', 'levelToRatio', 'ratioToLevel',
            'LN_LEVEL_BASE', 'MAX_LEVEL', 'RATIO_ROUNDING_STEP',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-wad-exp-and-three-key-mapping':
        replacements = {
            'lastRatio += ratio;':
            'lastRatio = lastRatio + ratio;',
            'lastLevel += recoveredLevel;':
            'lastLevel = lastLevel + recoveredLevel;',
            'nonces[side][msg.sender][delegate] += 1;':
            'nonces[side][msg.sender][delegate] = nonces[side][msg.sender][delegate] + 1;',
            'q.used += uint64(snapFees[idx4]);':
            'q.used = q.used + uint64(snapFees[idx4]);',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('wad-exp-and-three-key-mapping variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown wad-exp-and-three-key-mapping variant: {variant}')


def stateful_struct_hash_and_domain_separator_source(fixture: str, variant: str) -> str:
    """Equivalent nested struct EIP-712 hashing and DOMAIN_SEPARATOR sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'height', 'treeHash', 'priceTreeHash', 'rateTreeHash', 'combinedTree',
            'item', 'itemHash', 'nonce', 'maxExpiry', 'enterStructHash', 'enterDigest',
            'dom', 'rHash', 'pHash', 'mHash', 'digest', 'itemBonus', 'firstItem',
            'payloadBonus', 'flagBonus', 'encodedItems',
            'envelopeTreeTypeHash', 'priceVerifierEnvelopeTreeTypeHash',
            'rateVerifierEnvelopeTreeTypeHash', 'hashNode', 'hashRecordItem',
            'hashRecord', 'hashEnvelope', 'hashPriceVerifierEnvelope', 'hashRateVerifierEnvelope',
            'MAX_HEIGHT', 'RECORD_ITEM_TYPEHASH', 'RECORD_TYPEHASH', 'ENVELOPE_TYPEHASH',
            'PRICE_VERIFIER_ENVELOPE_TYPEHASH', 'RATE_VERIFIER_ENVELOPE_TYPEHASH',
            'EIP712_DOMAIN_TYPEHASH', 'ENTER_TYPEHASH',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-struct-hash-and-domain-separator':
        replacements = {
            'envelopeCounts[combinedTree] += 1;':
            'envelopeCounts[combinedTree] = envelopeCounts[combinedTree] + 1;',
            'envelopeCounts[rHash] += 1;':
            'envelopeCounts[rHash] = envelopeCounts[rHash] + 1;',
            'envelopeCounts[pHash] += 1;':
            'envelopeCounts[pHash] = envelopeCounts[pHash] + 1;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('struct-hash-and-domain-separator variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown struct-hash-and-domain-separator variant: {variant}')


def stateful_abi_decode_and_verifier_source(fixture: str, variant: str) -> str:
    """Equivalent abi.decode (scalars, static structs, dynamic arrays, bytes, strings, struct bytes member) and verifier sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'left', 'right', 'leafHash', 'leafIndex', 'proof', 'hash', 'isRight',
            'input', 'encodedConfig', 'cfg', 'directMinRate', 'tupRate', 'tupActive',
            'tupTag', 'shiftedInput', 'singleBuf', 'singleDecoded', 'arrBuf',
            'arrDecoded', 'inlineElem', 'extraWord', 'rateFloor', 'weights', 'extraBytes', 'label',
            'weightSum', 'extraHash', 'bonus', 'actualRate', 'targetRoot', 'badBool',
            'flag', 'xs', 'hashNode', 'computeRoot', 'isLeaf', '_decodeStoredHeader',
            '_decodeUintArray', '_firstOrZero', 'MAX_HEIGHT', 'verifiedCounts',
            'storedPayload', 'lastVerifiedRoot', 'lastDecodedRate',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-abi-decode-and-verifier':
        replacements = {
            'verifiedCounts[root] += 1;':
            'verifiedCounts[root] = verifiedCounts[root] + 1;',
            'verifiedCounts[extraHash] += 1;':
            'verifiedCounts[extraHash] = verifiedCounts[extraHash] + 1;',
            'verifiedCounts[targetRoot] += 1;':
            'verifiedCounts[targetRoot] = verifiedCounts[targetRoot] + 1;',
            'weightSum += weights[i];':
            'weightSum = weightSum + weights[i];',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('abi-decode-and-verifier variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown abi-decode-and-verifier variant: {variant}')


def stateful_votes_checkpoints_arrays_bitmaps_source(fixture: str, variant: str) -> str:
    """Equivalent OZ Votes / Checkpoints / Arrays / BitMaps / AccessControlDefaultAdminRules sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'store', 'op', 'delta', 'updated', 'from', 'to', 'amount', 'voter',
            'delegatee', 'snapKey', 'curVotes', 'canSub', 'chosenOp', 'ub',
            'firstSigner', 'firstTag', 'firstSnap', 'hasTotal', 'latestKey', 'latestTotal',
            'delLatest', 'pendAdmin', 'pendSched', 'cLen',
            'targetSnap', 'mode', '_add', '_subtract', '_push', '_checkOp', '_applyOp',
            '_moveDelegateVotes', '_transferVotingUnits', '_delegatee', '_delegateCheckpoints',
            '_totalCheckpoints', '_snapshots', '_signers', '_tags', '_claimed',
            '_pendingDefaultAdmin', '_pendingDefaultAdminSchedule',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-votes-checkpoints-arrays-bitmaps':
        replacements = {
            'nonces[true][voter][delegatee] += 1;':
            'nonces[true][voter][delegatee] = nonces[true][voter][delegatee] + 1;',
            'nonces[false][voter][delegatee] += 2;':
            'nonces[false][voter][delegatee] = nonces[false][voter][delegatee] + 2;',
            'totalScore += metric;':
            'totalScore = totalScore + metric;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('votes-checkpoints-arrays-bitmaps variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown votes-checkpoints-arrays-bitmaps variant: {variant}')


def stateful_public_getters_and_builtins_source(fixture: str, variant: str) -> str:
    """Equivalent public state variable getters and builtin revert/require sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'ERR_PAUSED', 'ERR_BLOCKED', 'ERR_ROLLBACK', '_checkedScale',
            'raw', 'mode', 'branch', 'user', 'delegate', 'pos', 'scaled',
            'hLen', 'value', 'totalScore', 'lastDigest',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-public-getters-and-builtins':
        replacements = {
            'nonces[true][user][delegate] += 1;':
            'nonces[true][user][delegate] = nonces[true][user][delegate] + 1;',
            'nonces[false][user][delegate] += 2;':
            'nonces[false][user][delegate] = nonces[false][user][delegate] + 2;',
            'totalScore += metric;':
            'totalScore = totalScore + metric;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('public-getters-and-builtins variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown public-getters-and-builtins variant: {variant}')


def stateful_ecrecover_authorizer_arrays_map_source(fixture: str, variant: str) -> str:
    """Equivalent EcrecoverAuthorizer, Arrays, and EnumerableMap sources."""
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            '_scoreCheckpointSlot', '_scoreCheckpointsSlotWord', '_buildLocalAuthorization',
            'digestScores', 'authorizerCredits', 'scoreCheckpoints', 'lastDigest',
            'totalAuthorizedOps', 'mode', 'curNonce', 'auth', 'sig', 'bundleHash',
            'selHash', 'sigHash', 'callHash', 'scoreVal', 'nextCheckpoint', 'pushed',
            'cpVal', 'tail', 'firstKey', 'firstVal', 'memSum', 'picked', 'ub', 'ubNow',
            'creditNow', 'metric', 'expectedNonce', 'structHash', 'pairHash', 'accSum',
            'ubSum', 'credit', 'topCp',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-ecrecover-authorizer-arrays-map':
        replacements = {
            'nonces[authorizer] += 2;':
            'nonces[authorizer] = nonces[authorizer] + 2;',
            'totalAuthorizedOps += ub + memSum;':
            'totalAuthorizedOps = totalAuthorizedOps + ub + memSum;',
            'accSum += credit + ids[i] + (isAuthorized[accounts[i]][msg.sender] ? 100 : 0);':
            'accSum = accSum + credit + ids[i] + (isAuthorized[accounts[i]][msg.sender] ? 100 : 0);',
            'ubSum += scoreCheckpoints.findUpperBound(ids[i]);':
            'ubSum = ubSum + scoreCheckpoints.findUpperBound(ids[i]);',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('ecrecover-authorizer-arrays-map variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown ecrecover-authorizer-arrays-map variant: {variant}')


def stateful_struct_params_and_balances_source(fixture: str, variant: str) -> str:
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'ASSET_PARAMS_BYTES_LENGTH', 'VIRTUAL_SHARES', 'VIRTUAL_ASSETS',
            'totalScore', 'lastDigest', '_simulatedReserve', 'paramsId',
            'ratePerSecond', 'supplyDelta', 'borrowDelta', 'mintedSupplyShares',
            'mintedBorrowShares', 'stepTag',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-struct-params-and-balances':
        replacements = {
            'm.totalBorrowAssets += interest.toUint128();':
            'm.totalBorrowAssets = m.totalBorrowAssets + interest.toUint128();',
            'm.totalSupplyAssets += interest.toUint128();':
            'm.totalSupplyAssets = m.totalSupplyAssets + interest.toUint128();',
            'm.totalSupplyShares += feeShares.toUint128();':
            'm.totalSupplyShares = m.totalSupplyShares + feeShares.toUint128();',
            '++m.lastUpdate;':
            'm.lastUpdate = m.lastUpdate + 1;',
            'm.totalSupplyAssets += supplyDelta.toUint128();':
            'm.totalSupplyAssets = m.totalSupplyAssets + supplyDelta.toUint128();',
            'm.totalSupplyShares += mintedSupplyShares.toUint128();':
            'm.totalSupplyShares = m.totalSupplyShares + mintedSupplyShares.toUint128();',
            'm.totalBorrowAssets += borrowDelta.toUint128();':
            'm.totalBorrowAssets = m.totalBorrowAssets + borrowDelta.toUint128();',
            'm.totalBorrowShares += mintedBorrowShares.toUint128();':
            'm.totalBorrowShares = m.totalBorrowShares + mintedBorrowShares.toUint128();',
            'uint128 stepTag = m.lastUpdate++;':
            'uint128 stepTag = m.lastUpdate; m.lastUpdate = m.lastUpdate + 1;',
            'pos.supplyShares += mintedSupplyShares;':
            'pos.supplyShares = pos.supplyShares + mintedSupplyShares;',
            'pos.borrowShares += mintedBorrowShares.toUint128();':
            'pos.borrowShares = pos.borrowShares + mintedBorrowShares.toUint128();',
            'pos.collateral += uint128(supplyDelta * 2);':
            'pos.collateral = pos.collateral + uint128(supplyDelta * 2);',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('struct-params-and-balances variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown struct-params-and-balances variant: {variant}')


def stateful_packed_struct_mapping_ternary_tuple_source(fixture: str, variant: str) -> str:
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'totalScore', 'lastDigest',
            'addedBalance', 'addedReserve', 'slotIdx',
            'prevTag', 'nextShareTotal', 'remainingTime', 'rateValue', 'weightSum',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-packed-struct-mapping-ternary-tuple':
        replacements = {
            'entries[id][recipient].balance += accrued + 1;':
            'entries[id][recipient].balance = entries[id][recipient].balance + accrued + 1;',
            'delete entries[id][recipient].reserve;':
            'entries[id][recipient].reserve = 0;',
            'uint64 prevTag = bucketView[activeKey].tag++;':
            'uint64 prevTag = bucketView[activeKey].tag; bucketView[activeKey].tag = prevTag + 1;',
            'uint128 nextShareTotal = ++bucketView[activeKey].shareTotal;':
            'uint128 nextShareTotal = bucketView[activeKey].shareTotal + 1; bucketView[activeKey].shareTotal = nextShareTotal;',
            'summaryCard.totalAdded += newBalance;':
            'summaryCard.totalAdded = summaryCard.totalAdded + newBalance;',
            'summaryCard.activeCount += 1;':
            'summaryCard.activeCount = summaryCard.activeCount + 1;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('packed-struct-mapping-ternary-tuple variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown packed-struct-mapping-ternary-tuple variant: {variant}')


def stateful_timelock_and_bytes4_cast_source(fixture: str, variant: str) -> str:
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'ERC4906_INTERFACE_ID', 'ERC165_INTERFACE_ID', 'ZERO_INTERFACE_ID', '_DONE_TIMESTAMP',
            '_timestamps', '_minDelay', 'totalScore', 'lastOperationId',
            '_encodeStateBitmap', '_hashOperationMemory', '_schedule', '_cancel', '_beforeCall', '_afterCall',
            'payload', 'opId', 'stateBonus', 'is4906', 'isZero', 'interfaceTag', 'summary',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-timelock-and-bytes4-cast':
        replacements = {
            'delete _timestamps[id];':
            '_timestamps[id] = 0;',
            'uint256 delay = (input & 1) == 0 ? 0 : _minDelay + (input & 0x7);':
            'uint256 delay = (input & 1) != 0 ? _minDelay + (input & 0x7) : 0;',
            'totalScore += summary;':
            'totalScore = totalScore + summary;',
            'totalScore += 777;':
            'totalScore = totalScore + 777;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('timelock-and-bytes4-cast variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown timelock-and-bytes4-cast variant: {variant}')


def stateful_string_bytes_mappings_uri_storage_strings_source(fixture: str, variant: str) -> str:
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            '_baseMode', '_tokenURIs', '_fallbackTag', '_fallbackTagStore',
            'totalScore', 'lastUriHash',
            '_setTokenURI', '_clearTokenURI', '_writeScopedPayload', '_storedUriLength',
            'decStr', 'hexStr', 'rawBuf', 'payloadSlot',
            'resolvedUri', 'resolvedTag', 'tagLen', 'storedLen', 'payloadLen',
            'uriDigest', 'tagDigest', 'payloadDigest', 'delta',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-string-bytes-mappings-uri-storage-strings':
        replacements = {
            'delete _tokenURIs[tokenId];':
            '_tokenURIs[tokenId] = "";',
            'delete publicTokenURIs[tokenId];':
            'publicTokenURIs[tokenId] = "";',
            'delete scopedPayloads[msg.sender][tokenId];':
            'scopedPayloads[msg.sender][tokenId] = "";',
            'totalScore += delta;':
            'totalScore = totalScore + delta;',
            'totalScore += 555;':
            'totalScore = totalScore + 555;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('string-bytes-mappings-uri-storage-strings variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown string-bytes-mappings-uri-storage-strings variant: {variant}')


def stateful_strings_hex_arrays_bitmaps_source(fixture: str, variant: str) -> str:
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            '_checkpoints', '_signers', '_bitmap', '_hexLabels',
            'totalDigestScore', 'rollingDigest',
            'step', 'nextCheckpoint', 'lastIdx', 'bitIdx', 'enableBit',
            'queryTarget', 'ub', 'hexAuto', 'hexFixed', 'addrHex',
            'signedVal', 'signedStr', 'combined', 'sameLabel', 'nibXor',
            'digest', 'bitNow', 'delta',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-strings-hex-arrays-bitmaps':
        replacements = {
            'for (uint256 i = 2 * length + 1; i > 1; --i)':
            'for (uint256 i = 2 * length + 1; i > 1; i -= 1)',
            'localValue >>= 4;':
            'localValue = localValue >> 4;',
            'totalDigestScore += delta;':
            'totalDigestScore = totalDigestScore + delta;',
            'totalDigestScore += 999;':
            'totalDigestScore = totalDigestScore + 999;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('strings-hex-arrays-bitmaps variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown strings-hex-arrays-bitmaps variant: {variant}')


def stateful_ecdsa_merkle_checkpoints_storage_slot_source(fixture: str, variant: str) -> str:
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            'RAW_LABEL_SLOT', 'RAW_PAYLOAD_SLOT',
            '_trace', '_fallbackLabel', '_totalWeight', '_lastRecoveredHash',
            '_throwError', '_hashPair', '_insert', '_upperBinaryLookup', '_lowerBinaryLookup', '_unsafeAccess',
            'stepKey', 'stepVal', 'newVal', 'msgHash', 'sig65', 'signer1', 'signer2',
            'badSig', 'badErr', 'badArg', 'labelSlot', 'payloadSlot', 'payloadLen',
            'recentVal', 'lowerVal', 'sibling', 'leaf', 'pairRoot',
            # Wrapper struct, helper, and library names are recognized structurally.
            'StorageSlotSlice40', 'StringSlot', 'BytesSlot', 'getStringSlot', 'getBytesSlot',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        renamed = re.sub(token, lambda m: m.group(0) + '_renamed'
                         if m.group(0) in names else m.group(0), fixture)
        # The single `string`/`bytes` wrapper member need not be called `value`.
        for before, after in {'string value;': 'string contents;',
                              'bytes value;': 'bytes contents;'}.items():
            if renamed.count(before) != 1:
                raise ValueError('ecdsa-merkle-checkpoints-storage-slot variant anchor changed')
            renamed = renamed.replace(before, after)
        member_reads = len(re.findall(r'\.value\b', renamed))
        if member_reads < 10:
            raise ValueError('ecdsa-merkle-checkpoints-storage-slot variant anchor changed')
        return re.sub(r'\.value\b', '.contents', renamed)
    if variant == 'expanded-ecdsa-merkle-checkpoints-storage-slot':
        replacements = {
            'uint8 v = (input & 1) == 0 ? 27 : 28;':
            'uint8 v = (input & 1) != 0 ? 28 : 27;',
            'delete payloadSlot.value;':
            'payloadSlot.value = "";',
            '_totalWeight += 777;':
            '_totalWeight = _totalWeight + 777;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('ecdsa-merkle-checkpoints-storage-slot variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown ecdsa-merkle-checkpoints-storage-slot variant: {variant}')


def stateful_create2_clones_msgdata_deque_source(fixture: str, variant: str) -> str:
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            '_governanceCall', '_backQueue', '_lockedExecutor', '_votingDelay',
            '_totalDerivedScore', '_lastMsgDataHash',
            '_executor', '_checkGovernance',
            'salt', 'initHash', 'deployer', 'impl',
            'c2Custom', 'c2Self', 'cloneCustom', 'cloneSelf',
            'cHash', 'leadNoise', 'tailKeep', 'govActionHash', 'poppedTail',
            'backKeep', 'backTarget', 'backNoise', 'remGov', 'remBack',
            # Bounded-range pop helpers are recognized structurally, not by name.
            'DoubleEndedQueueSlice41', 'Bytes32Deque', '_begin', '_end', '_data',
            'popFront', 'popBack', 'pushFront', 'pushBack', 'frontIndex', 'backIndex',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-create2-clones-msgdata-deque':
        replacements = {
            'while (backTarget != _backQueue.popBack()) {}':
            'while (_backQueue.popBack() != backTarget) {}',
            '_votingDelay += 999;':
            '_votingDelay = _votingDelay + 999;',
            '_totalDerivedScore += 888;':
            '_totalDerivedScore = _totalDerivedScore + 888;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('create2-clones-msgdata-deque variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown create2-clones-msgdata-deque variant: {variant}')


def stateful_governor_slice_proposer_delay_source(fixture: str, variant: str) -> str:
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            '_roles', '_accumulatedScore', '_lastDigest', '_lastEffect',
            '_tryHexToUint', '_isValidDescriptionForProposer',
            'roleId', 'newDelay', 'effect', 'expectedProposer',
            'validTagged', 'shortUntagged', 'matchValid', 'mismatchOther', 'allowShort',
            'bigX', 'bigY', 'denom', 'floorMd', 'ceilMd',
            'calldataLength', 'tailSender', 'tailBytes',
            'tag12', 'tagWord', 'sender20', 'senderWord', 'activeDelay',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-governor-slice-proposer-delay':
        replacements = {
            'recovered = (recovered << 4) | value;':
            'recovered = uint160((recovered << 4) | uint160(value));',
            '_accumulatedScore += 777;':
            '_accumulatedScore = _accumulatedScore + 777;',
            '_lastEffect += 111;':
            '_lastEffect = _lastEffect + 111;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('governor-slice-proposer-delay variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown governor-slice-proposer-delay variant: {variant}')


def stateful_access_manager_target_role_source(fixture: str, variant: str) -> str:
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        import re
        names = {
            '_targets', '_roles', '_selectorExecCount', '_accumulatedScore', '_lastDigest', '_lastRoleId',
            '_checkSelector', '_getAdminRestrictions', '_canCallExtended', '_canCallSelf',
            '_storeTargetFunctionRole', '_setTargetFunctionRole', '_hashSelectors', '_hashCalldataSlice', '_inspectMsgData',
            'assignedRole', 'callDelay', 'msgSel', 'msgArg', 'sliceDigest',
            'selfRestricted', 'selfAdminRole', 'hexChar', 'okHex', 'nib', 'byteDigest',
        }
        token = r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_$][A-Za-z0-9_$]*'
        return re.sub(token, lambda m: m.group(0) + '_renamed'
                      if m.group(0) in names else m.group(0), fixture)
    if variant == 'expanded-access-manager-target-role':
        replacements = {
            '_selectorExecCount[selector] += 1;':
            '_selectorExecCount[selector] = _selectorExecCount[selector] + 1;',
            '_accumulatedScore += 888;':
            '_accumulatedScore = _accumulatedScore + 888;',
            '_lastRoleId += 77;':
            '_lastRoleId = _lastRoleId + 77;',
        }
        for before, after in replacements.items():
            if fixture.count(before) != 1:
                raise ValueError('access-manager-target-role variant anchor changed')
            fixture = fixture.replace(before, after)
        return fixture
    raise ValueError(f'unknown access-manager-target-role variant: {variant}')


def stateful_unchecked_blocks_source(original, variant):
    """Wrapping arithmetic in split blocks or explicit assignments."""
    if variant == 'baseline':
        return original
    replacements = {
        'split': {
            '            total += value;\n': '            total += value;\n        }\n        unchecked {\n',
            '            wrapped = value * 3 - 10;\n': '            wrapped = value * 3 - 10;\n        }\n        unchecked {\n',
        },
        'explicit': {
            'total += value;': 'total = total + value;',
            'small += uint8(value % 256) + 250;': 'small = small + (uint8(value % 256) + 250);',
            'mid -= uint64(value % 5) + 1;': 'mid = mid - (uint64(value % 5) + 1);',
            'credit[msg.sender]--;': 'credit[msg.sender] -= 1;',
            'return x - 10 + 3;': 'uint256 y = x - 10;\n            return y + 3;',
        },
    }
    if variant not in replacements:
        raise ValueError(f'unknown unchecked-blocks variant: {variant}')
    for before, after in replacements[variant].items():
        if original.count(before) != 1:
            raise ValueError(f'missing unchecked source anchor: {before}')
        original = original.replace(before, after)
    return original


def stateful_tuple_destructuring_source(original, variant):
    """Tuple declarations and returns spelled as scalar locals and branches."""
    if variant == 'baseline':
        return original
    replacements = {
        'expanded': {
            '(uint128 a, , uint128 c) = split(value);':
                '(uint128 a, uint128 unused, uint128 c) = split(value);',
            """        (uint256 start, uint256 end, uint256 lo, uint256 hi) =
            t < 1 days ? (0 days, 1 days, uint256(a) * 3, uint256(c)) :
            t < 7 days ? (1 days, 7 days, uint256(c), uint256(a) + (t - 1 days)) :
                         (7 days, 8 days, a, c);
""": """        uint256 start;
        uint256 end;
        uint256 lo;
        uint256 hi;
        if (t < 1 days) {
            end = 1 days;
            lo = uint256(a) * 3;
            hi = c;
        } else if (t < 7 days) {
            start = 1 days;
            end = 7 days;
            lo = c;
            hi = uint256(a) + (t - 1 days);
        } else {
            start = 7 days;
            end = 8 days;
            lo = a;
            hi = c;
        }
""",
        },
        'inline': {
            '(uint256 p, uint256 q) = pair(value % 1000);':
                '(uint256 p, uint256 q) = (value % 1000, value % 1000 + 1);',
            '        return triple(total);\n': """        if (total % 2 == 0) return (total, m[0], m[1]);
        return (m[2], total + 1, m[3]);
""",
        },
    }
    if variant not in replacements:
        raise ValueError(f'unknown tuple-destructuring variant: {variant}')
    for before, after in replacements[variant].items():
        if original.count(before) != 1:
            raise ValueError(f'missing tuple source anchor: {before}')
        original = original.replace(before, after)
    return original


# Root ABI parameter fixtures (#2711, #2708, #2701): identifiers renamed by
# each metamorphic variant. Struct type names stay: the model's function list
# names them. Member names never reach the ABI, so renaming them must not change
# any observation (the importer resolves declarations by id, not by text).
ROOT_PARAM_RENAMES = {
    'struct-string-member-param': (
        {'cfg', 't', 'o', 'x'},
        {'narrow', 'flag', 'label', 'name', 'weight', 'payload', 'stored', 'storedLabel', 'id', 'tag'}),
    'struct-array-param': (
        {'items', 'i', 'total', 'acc', 'xs', 'ys', 'a', 'b', 'c', 'z', 'x', 'k'},
        {'target', 'value', 'amount', 'active', 'tag', 'stored', 'low', 'mid', 'flag', 'owner',
         'kept', 'keptList'}),
    'bytes-array-param': (
        {'data', 'i', 'acc', 'total', 'part', 'a', 'b', 'x'},
        {'digest', 'stored'}),
    'calldata-bytes-wrapped-offset': (
        {'d', 'i', 'm', 'b', 'o', 's', 'part', 'x'},
        {'tag', 'payload', 'label', 'k', 'inner', 'digest', 'size', 'labelSize', 'echo', 'stored',
         'storedBytes'}),
    'struct-bytes-array-param': (
        {'nodes', 'labels', 'i', 'acc', 'total', 'parent', 'tag', 'size', 'h', 'a', 'b', 'x'},
        {'parent', 'kind', 'payload', 'name', 'weight', 'stored', 'storedPayload'}),
    'struct-param-fields': (
        {'c', 'p', 'xs', 'i', 'prefix', 'suffix', 'v', 'x', 'acct', 'd', 't', 'm'},
        {'account', 'fee', 'delta', 'target', 'tag', 'active', 'mode', 'level', 'amount',
         'proof', 'label', 'stored'}),
    'bytes-concat-rebind-encode-call': (
        {'x', 'y', 'n', 'ok', 'r', 'first', 's', 'data', 'who', 'i', 'v'},
        {'a', 'b', 'tag', 'flag', 'stored', 'lastHash', 'lastLen', 'pair', 'packedPair'}),
    'memory-struct-array-signed': (
        {'x', 'y', 'n', 'i', 'w', 'total', 'cells', 'ms', 'm', 'c', 'a8', 'm64', 'w256', 'wipe'},
        {'v', 'lo', 'tag', 'mid', 'wide', 'Cell', 'Mixed', 'kept', 'stored', 'lastSum', '_neg'}),
    # Not root parameters: the same two rename axes for a memory struct fixture.
    'nested-memory-struct-return': (
        {'r', 'x', 'k', 'narrow', 'res', 'box', 'dirty', 'tagCopy', 'rawTag'},
        {'data', 'cfg', 'idx', 'token', 'spare', 'weight', 'Inner', 'Outer',
         'Pair', 'Box', 'pair', 'a', 'b', 'tag', 'value', 'last'}),
    'struct-memory-array-helpers': (
        {'list', 'n', 'i', 's', 'k', 'b', 'x', 'shared', 'zeros', 'first', 'probe', 'dirty',
         'd', 'single', 'users', 'supplied', 'picked', 'view_'},
        {'asset', 'amount', 'total', 'active', 'build', 'zeroed', 'sum', 'bump', 'same', 'touch',
         'Holding', 'held', 'supply', 'fill', 'supplyOf',
         '_holdings', '_countHoldings', 'value', 'last', 'stored'}),
}


def stateful_root_param_source(fixture: str, variant: str, kind: str) -> str:
    """`renamed`: parameters and locals; `members-renamed`: struct members,
    internal helpers and state variables (each fixture's `ROOT_PARAM_RENAMES`)."""
    import re
    if variant == 'baseline':
        return fixture
    locals_, members = ROOT_PARAM_RENAMES[kind]
    if variant == 'renamed':
        names = locals_
    elif variant == 'members-renamed':
        names = members
    else:
        raise ValueError(f'unknown root parameter variant: {variant}')
    token = r'//[^\n]*|"(?:\\.|[^"\\])*"|[A-Za-z_$][A-Za-z0-9_$]*'
    return re.sub(token, lambda match: match.group(0) + 'Renamed'
                  if match.group(0) in names else match.group(0), fixture)


# Source variants of the synthetic storage fixtures: identifiers renamed (`renamed`), and one
# semantics-preserving rewrite each (literal anchor replaced once).
SYNTHETIC_STORAGE_VARIANTS = {
    'yul-narrow-bool-address': (
        # The event name stays: it is part of the observed topic.
        {'ok', 'a', 'total', 'flag', 'owner', 'success', 'w'},
        ('split-assembly',
         '        assembly {\n'
         '            ok := shr(1, x)\n'
         '            a := not(x)\n'
         '        }\n',
         '        assembly { a := not(x) }\n'
         '        assembly { ok := shr(1, x) }\n')),
    'struct-static-array-gaps': (
        {'total', 'tailWord', 'afterWord', 'o', 'head', 'admin', 'paused', 'tail', 'tag', 'after_'},
        ('reordered-writes',
         '        $.admin = address(uint160(x >> 8));\n'
         '        $.paused = x % 2 == 1;\n',
         '        $.paused = x % 2 == 1;\n'
         '        $.admin = address(uint160(x >> 8));\n')),
    'struct-nested-mappings': (
        {'who', 'spender', 'id', 'total', 'single', 'accounts', 'pairs', 'allowance', 'approved',
         'packed', 'nonce'},
        ('reordered-writes',
         '        accounts[who].allowance[spender][id] = x;\n'
         '        single.allowance[spender][id] += 1;\n',
         '        single.allowance[spender][id] += 1;\n'
         '        accounts[who].allowance[spender][id] = x;\n')),
}


def stateful_synthetic_storage_source(fixture: str, variant: str, kind: str) -> str:
    """Synthetic storage fixtures: baseline, every listed identifier renamed, or the one listed
    equivalent rewrite (`SYNTHETIC_STORAGE_VARIANTS`)."""
    names, (rewrite, old, new) = SYNTHETIC_STORAGE_VARIANTS[kind]
    if variant == 'baseline':
        return fixture
    if variant == 'renamed':
        for name in names:
            if not re.search(r'(?<![A-Za-z0-9_$])' + re.escape(name) + r'(?![A-Za-z0-9_$])', fixture):
                raise ValueError(f'missing {kind} rename anchor {name}')
        pattern = r'(?<![A-Za-z0-9_$])(' + '|'.join(map(re.escape, sorted(names))) + r')(?![A-Za-z0-9_$])'
        return re.sub(pattern, r'\1Renamed', fixture)
    if variant == rewrite:
        if fixture.count(old) != 1:
            raise ValueError(f'missing {kind} {rewrite} anchor')
        return fixture.replace(old, new)
    raise ValueError(f'unknown {kind} variant: {variant}')
