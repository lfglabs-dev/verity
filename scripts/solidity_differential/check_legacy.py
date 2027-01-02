"""Actual legacy source/model/compiled-model comparisons and ABI dirty words.

Source compilation is Solidity 0.7.6 / Istanbul. The observation machine is
Foundry's Osaka EVM, as in the existing differential harness; gas is excluded.
No rejection or infrastructure failure counts as an agreeing execution.
"""
import argparse
import copy
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from . import legacy_sequence
from .cases import keccak
from .check_attached_receivers import run as check_attached_receivers
from .check_legacy_conditionals import check_conditionals
from .check_legacy_memory_structs import run as check_memory_structs
from .check_legacy_storage_structs import run as check_storage_structs
from .engine import (BUILD_LOCK, ROOT, SOLC, WORKSPACE, HarnessError, campaign, command,
                     execute, parse_evm, prepare, run_bounded, solc_compile, source_compiler,
                     write_json)

FIXTURES = ("arithmetic", "helper", "wrapThenCheck", "type-bounds", "conditionals", "abi-v1",
            "abi-v2", "abi-v2-directive", "abi-v1-inherits-v2", "abi-v2-inherits-v1",
            "asm-scalars", "asm-words")


def rejection_controls(output):
    """Require source-located rejection, never a timeout or elaborator failure."""
    reports = []
    for name, reason in (("division", "legacy exceptional halt is not modeled"),
                         ("helperDivision", "legacy exceptional halt is not modeled"),
                         ("modulo", "legacy exceptional halt is not modeled"),
                         ("gasLeft", "Solidity 0.7.6 builtin call is outside the scalar slice"),
                         ("payableMutation", "does not admit payable functions"),
                         ("modifierGasLeft", "Solidity 0.7.6 builtin call is outside the scalar slice"),
                         ("modifierDivision", "legacy exceptional halt is not modeled"),
                         ("fixedBytesConversion", "admits only unsigned/address conversions")):
        path = output / f"reject-{name}.lean"
        path.write_text('import Compiler.SolidityImport.Import\n'
            'solidity_import rejected from "Contracts/SolidityImportSmoke" entry "LegacyArithmetic.sol"\n'
            '  using { solc := "0.7.6+commit.7338295f", evmVersion := "istanbul", '
            'viaIR := false, optimizerRuns := none, bytecodeHash := "ipfs" }\n'
            f'  contract LegacyArithmetic\n  function {name}(uint256, uint256)\n')
        proc = subprocess.run(["lake", "env", "lean", str(path)],
            cwd=ROOT, text=True, capture_output=True, timeout=180)
        log = proc.stdout + proc.stderr
        path.with_suffix(".log").write_text(log)
        if proc.returncode == 0 or "[solidity-import:unsupported]" not in log or reason not in log:
            raise HarnessError(f"missing explicit legacy rejection for {name}: {log}")
        reports.append({"function": name, "status": "source-rejected", "reason": reason})
    write_json(output / "rejections.json", reports)
    for name, compiler, evm, via_ir, reason in (
        ("compiler-suffix", "0.7.6", "istanbul", "false", "this importer is pinned to solc"),
        ("via-ir", "0.7.6+commit.7338295f", "istanbul", "true", "viaIR is not supported"),
        ("evm-target", "0.7.6+commit.7338295f", "homestead", "false", "evmVersion homestead is not supported"),
    ):
        path = output / f"reject-profile-{name}.lean"
        path.write_text('import Compiler.SolidityImport.Import\n'
            'solidity_import rejected from "Contracts/SolidityImportSmoke" entry "LegacyArithmetic.sol"\n'
            f'  using {{ solc := "{compiler}", evmVersion := "{evm}", viaIR := {via_ir}, '
            'optimizerRuns := none, bytecodeHash := "ipfs" }\n'
            '  contract LegacyArithmetic\n  function arithmetic(uint256, uint256)\n')
        proc = subprocess.run(["lake", "env", "lean", str(path)],
            cwd=ROOT, text=True, capture_output=True, timeout=180)
        log = proc.stdout + proc.stderr
        path.with_suffix(".log").write_text(log)
        if proc.returncode == 0 or reason not in log:
            raise HarnessError(f"missing explicit legacy profile rejection for {name}: {log}")
        reports.append({"profile": name, "status": "profile-rejected", "reason": reason})
    write_json(output / "rejections.json", reports)


def check_survey(output):
    """Keep supported roots and report the actual call path of a rejected helper."""
    driver = output / "Survey.lean"
    driver.write_text('''import Compiler.SolidityImport.Import
solidity_import surveyed from "Contracts/SolidityImportSmoke" entry "LegacyArithmetic.sol"
  using { solc := "0.7.6+commit.7338295f", evmVersion := "istanbul", viaIR := false,
          optimizerRuns := none, bytecodeHash := "ipfs", collectUnsupported := true }
  contract LegacyArithmetic
  function division(uint256, uint256)
  function helperDivision(uint256, uint256)
  function modifierDivision(uint256, uint256)
  function modifiedMutation(uint256, uint256)
  function arithmetic(uint256, uint256)
#guard surveyed.report.functions.map (fun f => (f.function, f.denoteCovered)) ==
  [("division", false), ("helperDivision", false), ("modifierDivision", false),
   ("modifiedMutation", true), ("arithmetic", true)]
#guard (surveyed.report.functions.flatMap (·.unsupported)).filterMap (fun u =>
  if u.followOn.isEmpty then some (u.kind, u.closure) else none) ==
  [("BinaryOperation", ["LegacyArithmetic.division"]),
   ("BinaryOperation", ["LegacyArithmetic.helperDivision", "LegacyArithmeticHelpers.divide"]),
   ("BinaryOperation", ["LegacyArithmetic.modifierDivision", "LegacyArithmetic.divideBy"])]
''')
    proc = subprocess.run(["lake", "env", "lean", str(driver)], cwd=ROOT, text=True,
                          capture_output=True, timeout=180)
    if proc.returncode:
        raise HarnessError(f"legacy survey failed: {proc.stdout}{proc.stderr}")


SELF_ADDRESS_REJECTIONS = (
    ("otherContract(LegacySelfAddressOther)", "admits only unsigned/address conversions"),
    ("otherInterface(LegacySelfAddressIface)", "admits only unsigned/address conversions"),
    ("toContract(address)", "admits only unsigned/address conversions"),
    ("parenthesized()", "admits only unsigned/address conversions"),
    ("selfBalance()", "does not admit account balance reads"),
)


def self_address_plan(plan, target):
    """Every root, with `address(this)` itself and other accounts as arguments."""
    for account in (target, legacy_sequence.routes.SENDER, "0x" + "00" * 20, "0x" + "ff" * 20,
                    "0x" + target[4:] + "00"):
        plan.add("isSelf(address)", ["address"], [account])
    # ABI coder v1 cleans dirty upper bits on `address` instead of reverting.
    plan.raw("isSelf", legacy_sequence.routes.selector("isSelf(address)")
             + (2 ** 160 + int(target, 16)).to_bytes(32, "big"))
    for mask in (0, 1, 2 ** 160 - 1, 2 ** 256 - 1, int(target, 16)):
        plan.add("selfWord(uint256)", ["uint256"], [mask])
        plan.add("onlySelf(uint256)", ["uint256"], [mask])
    plan.add("self()")
    plan.add("self()", value=1)


def check_self_address(rows, calls):
    """The campaign must return the executing account, compare it both ways, reject an external
    caller of `onlySelf` and reject a value-carrying call of a view root."""
    word = lambda value: "0x" + value.to_bytes(32, "big").hex()
    target = int(calls[0]["target"], 16)
    reason = (bytes.fromhex("08c379a0") + (32).to_bytes(32, "big") + (4).to_bytes(32, "big")
              + b"self".ljust(32, b"\0"))
    expected = {("self", "ok", word(target)), ("isSelf", "ok", word(1)), ("isSelf", "ok", word(0)),
                ("selfWord", "ok", word(target)), ("selfWord", "ok", word(0)),
                ("onlySelf", "revert", "0x" + reason.hex()), ("self", "revert", "0x")}
    seen = {(call["function"], row["status"], row["data"]) for call, row in zip(calls, rows)}
    if not expected <= seen:
        raise HarnessError(f"self-address campaign missed {sorted(expected - seen)}")
    dirty = (calls[5]["args"], rows[5]["status"], rows[5]["data"])
    if dirty != ([2 ** 160 + target], "ok", word(1)):
        raise HarnessError(f"dirty ABI-v1 isSelf did not clean and match: {dirty}")


def check_constant_expressions(output, config_path):
    """Check widened casts and source-located rejections through constant references."""
    config = json.loads(config_path.read_text())
    fixture = config_path.parent
    directory = output / ("constants-" + config["contract"])
    directory.mkdir()
    config.update(project=str(fixture), function="widenedLiterals", param_types=[], arguments={},
                  variables={"time": 8}, timestamp="time")
    config.pop("corpus")
    request = directory / "config.json"
    write_json(request, config)
    result = campaign(request, directory, 1, 7600)
    model, = json.loads((directory / "model-results.json").read_text())
    if result["divergences"] or result["successes"] != 1 or model["words"] != ["0", "255", "42"]:
        raise HarnessError(f"{config['contract']}: wrong widened integer constant")

    def driver(roots, survey=False):
        options = ', collectUnsupported := true' if survey else ''
        return ('import Compiler.SolidityImport.Import\n'
                f'solidity_import tested from "Contracts/SolidityImportSmoke" entry "{config["entry"]}"\n'
                '  using { solc := "0.7.6+commit.7338295f", evmVersion := "istanbul", '
                f'viaIR := false, optimizerRuns := none, bytecodeHash := "ipfs"{options} }}\n'
                f'  contract {config["contract"]}\n'
                + ''.join(f'  function {root}()\n' for root in roots))

    locations = []
    roots = {"localConstant": "LegacyArithmetic.sol",
             "qualifiedConstant": "LegacyConstantInitializers.sol",
             "indirectConstant": "LegacyConstantInitializers.sol"}
    for root, filename in roots.items():
        before, _ = (fixture / filename).read_text().split("uint256(10) /")
        line = before.count("\n") + 1
        column = len(before.rsplit("\n", 1)[-1]) + 1
        locations.append(f'("{root}", false, [("{filename}", {line}, {column}, "BinaryOperation")])')
        path = directory / (root + ".lean")
        path.write_text(driver([root]))
        proc = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                              text=True, capture_output=True, timeout=180)
        log = proc.stdout + proc.stderr
        at = f"{filename}:{line}:{column}: BinaryOperation: [solidity-import:unsupported]"
        if not proc.returncode or at not in log or "legacy exceptional halt is not modeled" not in log:
            raise HarnessError(f"{root}: missing rejection at the initializer: {log}")

    path = directory / "Survey.lean"
    locations.append('("widenedLiterals", true, [])')
    path.write_text(driver([*roots, "widenedLiterals"], survey=True)
        + '#guard tested.report.functions.map (fun f => (f.function, f.denoteCovered,\n'
        + '  f.unsupported.map (fun u => (u.file, u.line, u.column, u.kind)))) ==\n'
        + '  [' + ',\n   '.join(locations) + ']\n')
    proc = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                          text=True, capture_output=True, timeout=180)
    if proc.returncode:
        raise HarnessError(f"wrong constant initializer survey: {proc.stdout}{proc.stderr}")


def check_immutable_initializers(output):
    """Reject signed casts reached through immutables; keep an unsigned view root."""
    directory = output / "immutables"
    directory.mkdir()
    fixture = ROOT / "Contracts/SolidityImportSmoke/LegacyImmutableInitializers.sol"
    source = fixture.read_text()

    def driver(contract, survey=False):
        options = ", collectUnsupported := true" if survey else ""
        return ('import Compiler.SolidityImport.Import\n'
                'solidity_import tested from "Contracts/SolidityImportSmoke" '
                'entry "LegacyImmutableInitializers.sol"\n'
                '  using { solc := "0.7.6+commit.7338295f", evmVersion := "istanbul", '
                f'viaIR := false, optimizerRuns := none, bytecodeHash := "ipfs"{options} }}\n'
                f'  contract {contract}\n  function readI()\n')

    for contract, marker in (
        ("LegacyDirectImmutable", "uint256 internal immutable I = uint256(int8(200));"),
        ("LegacyConstantImmutable", "uint256 internal constant VALUE = uint256(int8(200));"),
    ):
        before = source[:source.index(marker) + marker.index("uint256(int8(200))")]
        line = before.count("\n") + 1
        column = len(before.rsplit("\n", 1)[-1]) + 1
        at = f"{fixture.name}:{line}:{column}: FunctionCall: [solidity-import:unsupported]"
        path = directory / f"{contract}.lean"
        path.write_text(driver(contract))
        proc = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                              text=True, capture_output=True, timeout=180)
        log = proc.stdout + proc.stderr
        if not proc.returncode or at not in log or "admits only unsigned/address conversions" not in log:
            raise HarnessError(f"{contract}: missing signed initializer rejection: {log}")

        path = directory / f"{contract}Survey.lean"
        path.write_text(driver(contract, survey=True)
            + '#guard tested.report.functions.map (fun f => (f.function, f.denoteCovered,\n'
            + '  f.unsupported.map (fun u => (u.file, u.line, u.column, u.kind)))) ==\n'
            + f'  [("readI", false, [("{fixture.name}", {line}, {column}, "FunctionCall")])]\n')
        proc = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                              text=True, capture_output=True, timeout=180)
        if proc.returncode:
            raise HarnessError(f"{contract}: wrong initializer survey: {proc.stdout}{proc.stderr}")

    path = directory / "LegacySupportedImmutable.lean"
    path.write_text(driver("LegacySupportedImmutable")
        + '#guard tested.report.functions.map (fun f => (f.function, f.denoteCovered,\n'
        + '  f.unsupported.isEmpty)) == [("readI", true, true)]\n')
    proc = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                          text=True, capture_output=True, timeout=180)
    if proc.returncode:
        raise HarnessError(f"supported immutable view rejected: {proc.stdout}{proc.stderr}")


def check_mapping_getter(output, config_path, strict):
    """A generated getter must decode its key before reading the mapping slot."""
    directory = output / ("getter-v2" if strict else "getter-v1")
    source = directory / "fixture"
    source.mkdir(parents=True)
    pragma = "pragma experimental ABIEncoderV2;\n" if strict else ""
    (source / "Getter.sol").write_text("// SPDX-License-Identifier: MIT\npragma solidity 0.7.6;\n"
        + pragma + "contract Getter { mapping(address => uint256) public items; }\n")
    profile = json.loads(config_path.read_text())
    write_json(directory / "config.json", {
        "project": str(source), "entry": "Getter.sol", "contract": "Getter", "function": "items",
        "param_types": ["address"], "variables": {"key": 160},
        "solc": profile["solc"], "settings": profile["settings"],
    })
    prepare(directory / "config.json", directory)
    canonical_key = 17
    slot = int.from_bytes(keccak(canonical_key.to_bytes(32, "big") + bytes(32)), "big")
    selector = keccak(b"items(address)")[:4]
    cases, expected = [], []
    for name, words in (("canonical", [canonical_key]), ("dirty", [2**160 + canonical_key]),
                        ("short", [])):
        payload = b"".join(word.to_bytes(32, "big") for word in words)
        cases.append({"id": name, "args": list(map(str, words)), "timestamp": "0",
                      "storage": [[str(slot), "37"]], "observe": [], "storageCount": 1,
                      "observeCount": 0, "sourceCalldata": "0x" + (selector + payload).hex(),
                      "compiledCalldata": "0x12345678" + payload.hex()})
        returns_value = name == "canonical" or (name == "dirty" and not strict)
        expected.append(("ok", "0x" + (37).to_bytes(32, "big").hex()) if returns_value
                        else ("revert", "0x"))
    manifest = json.loads((directory / "manifest.json").read_text())
    manifest["casesSha256"] = hashlib.sha256(json.dumps(cases, sort_keys=True).encode()).hexdigest()
    write_json(directory / "manifest.json", manifest)
    result = execute(directory, cases)
    original = parse_evm(directory / "out/source.txt", cases)
    if result["divergences"] or [(row["status"], row["data"]) for row in original] != expected:
        raise HarnessError(f"{directory.name}: mapping getter disagrees with the expected ABI result")


STATE_WRITE_ROOTS = ("credit(address,uint256)", "debit(address,uint256)", "setSmall(uint8)",
                     "increment()", "decrement()", "stepPostAndPre()", "adjustSmall(uint8,uint8)",
                     "advance(uint64)", "retreat(uint64)", "link(address)", "reset(address)",
                     "failAfterWrite(uint256,uint8)", "balanceOf(address)", "state()")

STATE_WRITE_REJECTIONS = (
    ("emitNarrowBytes()", "does not support type bytes4"),
    ("emitSigned()", "does not support type int8"),
    ("emitText()", "does not support type string"),
    ("emitRaw()", "does not support type bytes"),
    ("divAssign(uint256)", "legacy exceptional halt is not modeled"),
    ("modAssign(uint256)", "legacy exceptional halt is not modeled"),
    ("readGas()", "builtin call is outside the scalar slice"),
    ("helperGas()", "builtin call is outside the scalar slice"),
)


def state_writes_plan(plan, target):
    """Writes that wrap at 256, 64 and 8 bits, packed neighbours, linked mapping updates,
    `delete`, reverts after a write and an event, and a value-carrying nonpayable call."""
    first, second, top = "0x" + "aa" * 20, "0x" + "bb" * 20, 2 ** 256 - 1
    pair = ["address", "uint256"]
    plan.add("credit(address,uint256)", pair, [first, 5])
    plan.add("credit(address,uint256)", pair, [first, top])
    plan.add("debit(address,uint256)", pair, [second, 1])
    plan.add("balanceOf(address)", ["address"], [first])
    plan.add("setSmall(uint8)", ["uint8"], [255])
    plan.add("advance(uint64)", ["uint64"], [2 ** 64 - 1])
    plan.add("increment()")
    plan.add("decrement()")
    plan.add("stepPostAndPre()")
    plan.add("adjustSmall(uint8,uint8)", ["uint8", "uint8"], [3, 5])
    plan.add("retreat(uint64)", ["uint64"], [1])
    plan.add("advance(uint64)", ["uint64"], [3])
    plan.add("retreat(uint64)", ["uint64"], [2])
    # ABI coder v1 cleans a dirty narrow argument word instead of reverting.
    plan.raw("setSmall", legacy_sequence.routes.selector("setSmall(uint8)")
             + (2 ** 8 + 7).to_bytes(32, "big"))
    plan.add("increment()")
    for key in (first, second, second, "0x" + "00" * 20):
        plan.add("link(address)", ["address"], [key])
    plan.add("reset(address)", ["address"], [first])
    plan.add("failAfterWrite(uint256,uint8)", ["uint256", "uint8"], [0, 11])
    plan.add("failAfterWrite(uint256,uint8)", ["uint256", "uint8"], [9, 22])
    plan.add("state()")
    plan.add("credit(address,uint256)", pair, [first, 1], value=1)
    plan.add("balanceOf(address)", ["address"], [first])


def check_state_writes(rows, calls):
    """The campaign must wrap at each width, emit indexed events, and roll back writes and logs."""
    word = lambda *values: "0x" + "".join(v.to_bytes(32, "big").hex() for v in values)
    reason = lambda text: "0x" + (bytes.fromhex("08c379a0") + (32).to_bytes(32, "big")
                                  + len(text).to_bytes(32, "big") + text.ljust(32, b"\0")).hex()
    first = int("aa" * 20, 16)
    expected = {
        ("credit", "ok", word(4)), ("debit", "ok", word(2 ** 256 - 1)),
        ("increment", "ok", word(0)), ("decrement", "ok", word(0)),
        ("stepPostAndPre", "ok", word(255, 255)), ("adjustSmall", "ok", word(253)),
        ("advance", "ok", word(1)), ("retreat", "ok", word(2 ** 64 - 1)),
        ("increment", "ok", word(8)),
        ("link", "revert", reason(b"duplicate")), ("link", "revert", reason(b"key")),
        ("failAfterWrite", "ok", "0x"), ("failAfterWrite", "revert", reason(b"rollback")),
        ("state", "ok", word(0, 11, 2 ** 64 - 1, first)),
        ("credit", "revert", "0x"), ("balanceOf", "ok", word(0)),
    }
    seen = {(call["function"], row["status"], row["data"]) for call, row in zip(calls, rows)}
    if not expected <= seen:
        raise HarnessError(f"state-write campaign missed {sorted(expected - seen)}")
    topics = {len(event["topics"]) for row in rows for event in row["events"]}
    if not {1, 2, 3} <= topics:
        raise HarnessError(f"state-write campaign missed topic counts {sorted({1, 2, 3} - topics)}")
    fail_rows = [(r["status"], len(r["events"])) for c, r in zip(calls, rows)
                 if c["function"] == "failAfterWrite"]
    if fail_rows != [("ok", 1), ("revert", 0)]:
        raise HarnessError(f"unexpected failAfterWrite log outcomes: {fail_rows}")
    slot3 = "0x" + (3).to_bytes(32, "big").hex()
    state_row = next(r for c, r in zip(calls, rows) if c["function"] == "state")
    slot3_val = {s: v for _, s, v in state_row["storage"]}.get(slot3)
    if slot3_val is None or int(slot3_val, 16) >> 232 != 0xab:
        raise HarnessError(f"state-write campaign did not preserve unused packed high bits: {slot3_val}")


MODIFIER_ROOTS = ("baseAdd(uint256)", "branched(bool,uint8)", "callBaseDirect(uint256)",
                  "callGuardedView(uint8)", "callPairAndRollback(uint8,bool)",
                  "guardedView(uint8)", "insert(address,uint256)", "postNamed(uint8)",
                  "postReturn(uint8,bool)", "postRevert(uint8,uint8)", "repeated(uint8)",
                  "selfOnlyRead()", "selfOnlyWrite(uint256)", "setLimit(uint256)",
                  "stacked(uint8,uint8)", "state()", "stepPair(uint8)")

MODIFIER_REJECTIONS = (
    ("postGas()", "builtin call is outside the scalar slice"),
    ("postDiv(uint256)", "legacy exceptional halt is not modeled"),
    ("helperGas()", "builtin call is outside the scalar slice"),
    ("badConstant()", "legacy exceptional halt is not modeled"),
    ("badImmutable()", "admits only unsigned/address conversions"),
    ("emitNarrow()", "does not support type bytes4"),
    ("signedParam()", "does not support type int8"),
    ("bytes4Param()", "does not support type bytes4"),
    ("balanceGuard()", "does not admit account balance reads"),
    ("returnInMod()", "return inside a modifier is outside this slice"),
    ("loopInMod()", "does not support ForStatement"),
    ("callPayable()", "does not admit payable functions"),
    ("callPubDiv(uint256)", "legacy exceptional halt is not modeled"),
    ("callPubTwice()", "only a single top-level _; placeholder is supported in modifiers"),
    ("externalSelfCall()", "external calls are outside the scalar slice"),
)


def modifiers_plan(plan, target):
    """Modifiers (pre-guards, trailing code, stacked/parameterized, branched/repeated `_;`,
    view roots) and internal calls to public mutating/view functions (`super.` and qualified)."""
    outsider = "0x70997970c51812dc3a010c7d01b50e0d17dc79c8"
    first, second = "0x" + "aa" * 20, "0x" + "bb" * 20
    plan.add("selfOnlyWrite(uint256)", ["uint256"], [7])
    plan.add("selfOnlyRead()")
    plan.add("setLimit(uint256)", ["uint256"], [1], sender=outsider)
    plan.add("insert(address,uint256)", ["address", "uint256"], [first, 1], sender=outsider)
    plan.add("insert(address,uint256)", ["address", "uint256"], [target, 1])
    plan.add("insert(address,uint256)", ["address", "uint256"], [first, 2])
    plan.add("insert(address,uint256)", ["address", "uint256"], [first, 1])
    plan.add("insert(address,uint256)", ["address", "uint256"], [second, 0])
    plan.add("insert(address,uint256)", ["address", "uint256"], [second, 1])
    plan.add("insert(address,uint256)", ["address", "uint256"], [second, 2])
    # ABI coder v1 cleans dirty narrow words before wrapping `a + b` into `wrapArg`.
    plan.raw("stacked", legacy_sequence.routes.selector("stacked(uint8,uint8)")
             + (2 ** 8 + 250).to_bytes(32, "big") + (10).to_bytes(32, "big"))
    plan.add("postReturn(uint8,bool)", ["uint8", "bool"], [255, True])
    plan.add("postReturn(uint8,bool)", ["uint8", "bool"], [254, False])
    plan.add("postNamed(uint8)", ["uint8"], [10])
    plan.add("postRevert(uint8,uint8)", ["uint8", "uint8"], [5, 15])
    plan.add("postRevert(uint8,uint8)", ["uint8", "uint8"], [4, 15])
    plan.add("baseAdd(uint256)", ["uint256"], [9])
    plan.add("callBaseDirect(uint256)", ["uint256"], [5])
    plan.add("callPairAndRollback(uint8,bool)", ["uint8", "bool"], [3, True])
    plan.add("callPairAndRollback(uint8,bool)", ["uint8", "bool"], [3, False])
    plan.add("callGuardedView(uint8)", ["uint8"], [0])
    plan.add("callGuardedView(uint8)", ["uint8"], [240])
    plan.add("branched(bool,uint8)", ["bool", "uint8"], [False, 7])
    plan.add("branched(bool,uint8)", ["bool", "uint8"], [True, 1])
    plan.add("repeated(uint8)", ["uint8"], [5])
    plan.add("baseAdd(uint256)", ["uint256"], [1], value=1)
    plan.add("state()")


def check_modifiers(rows, calls):
    """Verify modifier pre/post ordering, wrapping, rollback, and internal public calls."""
    word = lambda *values: "0x" + "".join(v.to_bytes(32, "big").hex() for v in values)
    reason = lambda text: "0x" + (bytes.fromhex("08c379a0") + (32).to_bytes(32, "big")
                                  + len(text).to_bytes(32, "big") + text.ljust(32, b"\0")).hex()
    expected = {
        ("selfOnlyWrite", "revert", reason(b"self")), ("selfOnlyRead", "revert", reason(b"self")),
        ("setLimit", "revert", reason(b"actor")), ("insert", "revert", reason(b"actor")),
        ("insert", "revert", reason(b"key")), ("insert", "revert", reason(b"bound")),
        ("insert", "revert", reason(b"zero")), ("insert", "revert", reason(b"duplicate")),
        ("stacked", "ok", word(5)), ("postReturn", "ok", word(255)),
        ("postNamed", "ok", word(10)), ("postRevert", "revert", reason(b"cap")),
        ("baseAdd", "ok", word(10)), ("callBaseDirect", "ok", word(15)),
        ("callPairAndRollback", "revert", reason(b"late")),
        ("callPairAndRollback", "ok", word(18, 18)),
        ("callGuardedView", "revert", reason(b"zero")), ("callGuardedView", "ok", word(3)),
        ("branched", "ok", word(0)), ("branched", "ok", word(20)),
        ("repeated", "ok", word(67)), ("baseAdd", "revert", "0x"),
        ("state", "ok", word(22, 41, 0, 1, 2, 12589)),
    }
    seen = {(call["function"], row["status"], row["data"]) for call, row in zip(calls, rows)}
    if not expected <= seen:
        raise HarnessError(f"modifiers campaign missed {sorted(expected - seen)}")
    for fn, want in (("postRevert", [("revert", 0), ("ok", 1)]),
                     ("callPairAndRollback", [("revert", 0), ("ok", 2)])):
        got = [(r["status"], len(r["events"])) for c, r in zip(calls, rows) if c["function"] == fn]
        if got != want:
            raise HarnessError(f"unexpected {fn} log outcomes: {got}")
    slot2 = "0x" + (2).to_bytes(32, "big").hex()
    state_row = next(r for c, r in zip(calls, rows) if c["function"] == "state")
    slot2_val = {s: v for _, s, v in state_row["storage"]}.get(slot2)
    if slot2_val is None or int(slot2_val, 16) >> 248 != 0xcd:
        raise HarnessError(f"modifiers campaign did not preserve unused packed high bits: {slot2_val}")


def legacy_using(opt_runs=None, survey=False):
    opt = "none" if opt_runs is None else f"some {opt_runs}"
    extra = ", collectUnsupported := true" if survey else ""
    return f'using {{ solc := "0.7.6+commit.7338295f", evmVersion := "istanbul", viaIR := false, optimizerRuns := {opt}, bytecodeHash := "ipfs"{extra} }}'


def check_assembly_context(output, config_path):
    """Compare 0.7.6 inline-assembly context, constant scoping/aliases, and optimizerRuns."""
    _, ref_solc = source_compiler(json.loads(config_path.read_text()))
    enc = lambda *ws: ("ok", "0x" + "".join(f"{w:064x}" for w in ws))

    def run_abc(tag, src_dir, entry, contract, roots, calls, pins, opt_runs=None, slots=(), etch=None, sources=None):
        (directory := output / tag).joinpath("out").mkdir(parents=True)
        (driver := directory / "Driver.lean").write_text(
            'import Compiler.SolidityImport.Import\nimport Compiler.SolidityImport.SequenceRunner\n'
            'import Compiler.SolidityImport.Differential\nimport Compiler.CompilationModel\n'
            'import Compiler.Codegen\nimport Compiler.Yul.PrettyPrint\nopen Compiler.CompilationModel\n'
            f'solidity_import asm from "{src_dir}" entry "{entry}"\n  {legacy_using(opt_runs)}\n  contract {contract}\n'
            + ''.join(f'  function {imp}\n' for _, _, imp in roots)
            + 'def main (args : List String) : IO UInt32 := match args with\n  | ["compile", s, o] => do\n'
            + '    let xs ← IO.ofExcept ((Lean.Json.parse (← IO.FS.readFile s)) >>= fun j => j.getArr?.bind fun a => a.toList.mapM (·.getNat?))\n'
            + '    let c ← IO.ofExcept (compile asm.model xs .osaka); IO.FS.writeFile o (Compiler.Yul.render (Compiler.emitYulSpilled c)); pure 0\n'
            + '  | _ => SolidityImport.SequenceRunner.run asm.model SolidityImport.Differential.oracle args\n')
        write_json(directory / "sel.json", [int.from_bytes(keccak(s.encode())[:4], "big") for _, s, _ in roots])
        command(["lake", "env", "lean", "--run", driver, "compile", directory / "sel.json", directory / "model.yul"], timeout=300, log=directory / "compile.log")
        src_out = solc_compile({"language": "Solidity", "sources": sources or {entry: {"content": (src_dir / entry).read_text()}},
            "settings": {"evmVersion": "istanbul", "optimizer": {"enabled": opt_runs is not None, "runs": opt_runs or 200},
                "metadata": {"bytecodeHash": "ipfs"}, "outputSelection": {"*": {"*": ["evm.bytecode.object"]}}}}, src_dir, directory / "source", solc=ref_solc)
        (directory / "source.bin").write_bytes(bytes.fromhex(src_out["contracts"][entry][contract]["evm"]["bytecode"]["object"]))
        cmp_out = solc_compile({"language": "Yul", "sources": {"M.yul": {"content": (directory / "model.yul").read_text()}},
            "settings": {"evmVersion": "osaka", "optimizer": {"enabled": True, "runs": 200}, "outputSelection": {"*": {"*": ["evm.bytecode.object"]}}}}, src_dir, directory / "compiled", solc=SOLC)
        (directory / "compiled.bin").write_bytes(bytes.fromhex(list(cmp_out["contracts"]["M.yul"].values())[0]["evm"]["bytecode"]["object"]))
        txs = [{"id": cid, "function": fn, "selector": str(int.from_bytes(keccak(sig.encode())[:4], "big")), "sender": "1", "target": str(0x2222),
                "value": "0", "timestamp": "1", "blockNumber": "2", "observe": [], "args": list(map(str, args))} for cid, fn, sig, args in calls]
        write_json(directory / "seq.json", {"account": str(0x2222), "accountCode": [[str(etch[0]), "0x" + etch[1]]] if etch else [],
            "storage": [[str(k), str(v)] for k, v in slots], "transactions": txs})
        command(["lake", "env", "lean", "--run", driver, directory / "seq.json", directory / "model.json"], timeout=300, log=directory / "model.log")
        model = {r["id"]: (r["status"], r["data"]) for r in json.loads((directory / "model.json").read_text())}
        (directory / "test").mkdir()
        inv = [f'go(s,c,"{i}",hex"{(keccak(g.encode())[:4]+b"".join(a.to_bytes(32,"big") for a in xs)).hex()}");' for i, _, g, xs in calls]
        stores = "".join(f'vm.store(a,bytes32(uint256({k})),bytes32(uint256({v})));' for k, v in slots)
        etch_stmt = f'vm.etch(address({etch[0]}),hex"{etch[1]}");' if etch else ""
        (directory / "test/Ctx.t.sol").write_text(
            '// SPDX-License-Identifier: MIT\npragma solidity 0.8.34;\ninterface Vm{function readFileBinary(string calldata)external view returns(bytes memory);'
            'function writeLine(string calldata,string calldata)external;function writeFile(string calldata,string calldata)external;'
            'function chainId(uint256)external;function etch(address,bytes calldata)external;function store(address,bytes32,bytes32)external;'
            'function toString(bytes calldata)external pure returns(string memory);}\ncontract Ctx{Vm constant vm=Vm(address(uint160(uint256(keccak256("hevm cheat code")))));'
            f'function dep(string memory p)internal returns(address a){{bytes memory b=vm.readFileBinary(p);assembly{{a:=create(0,add(b,32),mload(b))}}require(a!=address(0)&&a.code.length!=0,"deploy");{stores}}}'
            'function go(address s,address c,string memory i,bytes memory d)internal{(bool os,bytes memory rs)=s.staticcall(d);(bool oc,bytes memory rc)=c.staticcall(d);'
            'vm.writeLine("out/s.txt",string.concat(i,os?" ok ":" revert ",vm.toString(rs)));vm.writeLine("out/c.txt",string.concat(i,oc?" ok ":" revert ",vm.toString(rc)));}'
            f'function test_ctx()public{{vm.chainId(31337);{etch_stmt}vm.writeFile("out/s.txt","");vm.writeFile("out/c.txt","");address s=dep("source.bin");address c=dep("compiled.bin");' + "".join(inv) + '}}\n')
        (directory / "foundry.toml").write_text(f'[profile.default]\nsrc="empty"\ntest="test"\nsolc={json.dumps(str(SOLC))}\nevm_version="osaka"\nfs_permissions=[{{access="read-write",path="./"}}]\n')
        command(["forge", "test", "--root", directory, "--match-contract", "Ctx"], cwd=directory, timeout=300, log=directory / "forge.log")
        src = {l.split()[0]: tuple(l.split()[1:]) for l in (directory / "out/s.txt").read_text().splitlines()}
        cmp = {l.split()[0]: tuple(l.split()[1:]) for l in (directory / "out/c.txt").read_text().splitlines()}
        for cid, *_ in calls:
            if not (src[cid] == model[cid] == cmp[cid]) or (cid in pins and src[cid] != pins[cid]):
                raise HarnessError(f"{tag} mismatch on {cid}: {src[cid]} vs {model[cid]} vs {cmp[cid]}")

    fixture_dir = ROOT / "Contracts/SolidityImportSmoke"
    slot_a, val_a, val_b, caddr, code_hex = 0x11223344556677889900aabbccddeeff0011223344556677889900aabbccdde0, (1 << 255) + 0xdeadbeef, (1 << 200) + 0x1234, 0xbeef, "6001600055"
    d1, d2, kb = (1 << 200) + 7, (1 << 160) + 9, (1 << 248) + 2
    base_roots = [("chainIdRead", "chainIdRead()", "chainIdRead()"), ("codeCheck", "codeCheck(address)", "codeCheck(address)"), ("readSlotWord", "readSlotWord()", "readSlotWord()"),
                  ("readSlotAddress", "readSlotAddress()", "readSlotAddress()"), ("readStateSlot", "readStateSlot()", "readStateSlot()"),
                  ("payableAndRaw", "payableAndRaw(address,address)", "payableAndRaw(«address payable», address)"), ("controlFlow", "controlFlow(uint256,uint256)", "controlFlow(uint256,uint256)"),
                  ("shadowParam", "shadowParam(uint256)", "shadowParam(uint256)"), ("shadowLocal", "shadowLocal(uint256)", "shadowLocal(uint256)")]
    keccak_roots = [("wordArithmetic", "wordArithmetic(uint256,uint256,uint256)", "wordArithmetic(uint256,uint256,uint256)"), ("keccakLengths", "keccakLengths(uint256,uint256)", "keccakLengths(uint256,uint256)")]
    base_calls = [("chain", "chainIdRead", "chainIdRead()", []), ("eoa", "codeCheck", "codeCheck(address)", [0x101]), ("code", "codeCheck", "codeCheck(address)", [caddr]),
                  ("code-dirty", "codeCheck", "codeCheck(address)", [(1 << 160) + caddr]), ("slot-a", "readSlotWord", "readSlotWord()", []), ("slot-b", "readSlotAddress", "readSlotAddress()", []),
                  ("state", "readStateSlot", "readStateSlot()", []), ("pay-raw", "payableAndRaw", "payableAndRaw(address,address)", [d1, d2]), ("cf-0", "controlFlow", "controlFlow(uint256,uint256)", [0, 5]),
                  ("cf-1", "controlFlow", "controlFlow(uint256,uint256)", [1, 0]), ("cf-2", "controlFlow", "controlFlow(uint256,uint256)", [2, 0]),
                  ("cf-3", "controlFlow", "controlFlow(uint256,uint256)", [(1 << 256) - 1, 7]), ("sh-param", "shadowParam", "shadowParam(uint256)", [5]), ("sh-local", "shadowLocal", "shadowLocal(uint256)", [9])]
    keccak_calls = [("wa-zero", "wordArithmetic", "wordArithmetic(uint256,uint256,uint256)", [7, 0, 0]), ("wa-wide", "wordArithmetic", "wordArithmetic(uint256,uint256,uint256)", [1 << 200, 1 << 100, 97]),
                    ("kc", "keccakLengths", "keccakLengths(uint256,uint256)", [1, kb])]
    kc_in = (1).to_bytes(32, "big") + kb.to_bytes(32, "big")
    pins = {"chain": enc(31337), "eoa": enc(0, 0), "code": enc(1, 5), "code-dirty": enc(1, 5), "slot-a": enc(val_a), "slot-b": enc(0x1234), "state": enc(0xcafe),
            "pay-raw": enc(7, 9, d1), "sh-param": enc(5, 11), "sh-local": enc(9, 11), "kc": enc(int.from_bytes(keccak(kc_in), "big"), int.from_bytes(keccak(kc_in[:33]), "big"))}
    slots = ((0, 0xcafe), (7, val_b), (slot_a, val_a))
    run_abc("asm-context", fixture_dir, "LegacyInlineAssembly.sol", "LegacyInlineAssembly", base_roots + keccak_roots, base_calls + keccak_calls, pins, None, slots, (caddr, code_hex))
    run_abc("asm-context-opt200", fixture_dir, "LegacyInlineAssembly.sol", "LegacyInlineAssembly", base_roots, base_calls, pins, 200, slots, (caddr, code_hex))
    (alias_src := output / "asm-alias-src").mkdir()
    consts_sol = "// SPDX-License-Identifier: MIT\npragma solidity 0.7.6;\nuint256 constant FC = 11; uint256 constant FD = 22; uint256 constant FE = 33;\n"
    alias_sol = ('// SPDX-License-Identifier: MIT\npragma solidity 0.7.6;\nimport {FC as FD, FD as FC, FE as ALIAS_E} from "./Consts.sol";\n'
                 'contract Alias { function swapped() external pure returns (uint256 a, uint256 b) { assembly { a := FC b := FD } }\n'
                 '  function aliased(uint256 FE) external pure returns (uint256 a, uint256 b) { assembly { a := FE b := ALIAS_E } } }\n')
    (alias_src / "Consts.sol").write_text(consts_sol); (alias_src / "Alias.sol").write_text(alias_sol)
    run_abc("asm-alias", alias_src, "Alias.sol", "Alias", [("swapped", "swapped()", "swapped()"), ("aliased", "aliased(uint256)", "aliased(uint256)")],
            [("swap", "swapped", "swapped()", []), ("alias", "aliased", "aliased(uint256)", [5])], {"swap": enc(22, 11), "alias": enc(5, 33)},
            sources={"Consts.sol": {"content": consts_sol}, "Alias.sol": {"content": alias_sol}})


def check_assembly_v2(output, config_path):
    """ABI coder v2 rejects dirty scalar words read by 0.7.6 inline assembly."""
    (source := (directory := output / "asm-v2") / "fixture").mkdir(parents=True)
    (source / "LegacyInlineAssembly.sol").write_text((ROOT / "Contracts/SolidityImportSmoke/LegacyInlineAssembly.sol").read_text())
    (source / "V2.sol").write_text('// SPDX-License-Identifier: MIT\npragma solidity 0.7.6;\npragma experimental ABIEncoderV2;\nimport "./LegacyInlineAssembly.sol";\ncontract V2 is LegacyInlineAssembly {}\n')
    cfg = {**json.loads(config_path.read_text()), "project": str(source), "entry": "V2.sol", "contract": "V2"}; cfg.pop("corpus")
    write_json(directory / "config.json", cfg); prepare(directory / "config.json", directory)
    sel, rows = keccak(b"scalarReads(uint8,bool,address)")[:4], [("clean", [1, 1, 7], "ok"), ("dirty-u8", [256, 0, 0], "revert"), ("dirty-bool", [0, 2, 0], "revert"), ("dirty-addr", [0, 0, 1 << 160], "revert")]
    cases = [{"id": n, "args": list(map(str, ws)), "timestamp": "0", "storage": [], "observe": [], "storageCount": 0, "observeCount": 0,
              "sourceCalldata": "0x" + (sel + (p := b"".join(w.to_bytes(32, "big") for w in ws))).hex(), "compiledCalldata": "0x12345678" + p.hex()} for n, ws, _ in rows]
    manifest = json.loads((directory / "manifest.json").read_text())
    manifest["casesSha256"] = hashlib.sha256(json.dumps(cases, sort_keys=True).encode()).hexdigest(); write_json(directory / "manifest.json", manifest)
    res = execute(directory, cases)
    if res["divergences"] or [(r["id"], r["status"]) for r in parse_evm(directory / "out/source.txt", cases)] != [(n, s) for n, _, s in rows]:
        raise HarnessError(f"asm-v2 mismatch: {res['divergences']}")


def check_assembly_rejections(output):
    """Reject non-Istanbul/shadowed Yul, invalid assembly constants, and unmodeled shapes."""
    (src_dir := (directory := output / "asm-rejections") / "src").mkdir(parents=True)
    for name, body, sig, needle, opt_runs in (
        ("yul-fn-tload", "function f(uint256 x) external pure returns (uint256 r) { assembly { function tload(z) -> y { y := add(z, 1) } r := tload(x) } }", "f(uint256)", "does not support YulFunctionDefinition", None),
        ("yul-fn-clz", "function f(uint256 x) external pure returns (uint256 r) { assembly { function clz(z) -> y { y := z } r := clz(x) } }", "f(uint256)", "does not support YulFunctionDefinition", None),
        ("yul-difficulty", "function f() external view returns (uint256 r) { assembly { r := difficulty() } }", "f()", "does not support Yul builtin difficulty", None),
        ("yul-mstore8", "function badMstore8(uint256 a) external pure returns (uint256 r) { assembly { mstore8(a, 1) r := 1 } }", "badMstore8(uint256)", "does not support Yul builtin mstore8", None),
        ("opt-keccak256", "function kc(uint256 a, uint256 b) external pure returns (uint256 x, uint256 y) { assembly { let p := mload(0x40) mstore(p, a) mstore(add(p, 0x20), b) x := keccak256(p, 0x40) y := keccak256(p, 0x21) } }", "kc(uint256,uint256)", "Solidity 0.7.6 optimized inline assembly does not support keccak256", 200),
        ("const-div", "uint256 private constant C = 10 / 2; function f() external pure returns (uint256 r) { assembly { r := C } }", "f()", "legacy exceptional halt is not modeled", None),
        ("const-alias", "uint256 private constant A = 10 / 2; uint256 private constant C = A; function f() external pure returns (uint256 r) { assembly { r := C } }", "f()", "legacy exceptional halt is not modeled", None),
        ("const-int", "int256 private constant C = -1; function f() external pure returns (uint256 r) { assembly { r := C } }", "f()", "does not support type int256", None),
        ("const-b4", "bytes4 private constant C = 0x12345678; function f() external pure returns (uint256 r) { assembly { r := C } }", "f()", "does not support type bytes4", None),
        ("extcodesize-self", "function f() external view returns (uint256 r) { assembly { r := extcodesize(address()) } }", "f()", "executing contract is unsupported", None),
        ("mload-unwritten", "function f() external pure returns (uint256 r) { assembly { r := mload(0) } }", "f()", "must read a scratch word", None),
        ("mstore-oob", "function f() external pure returns (uint256 r) { assembly { mstore(0x100, 1) r := 1 } }", "f()", "fixed address below 0x80", None),
        ("narrow-addr-local", "function f(uint256 x) external pure returns (uint256 r) { address a; assembly { a := x } r = 1; }", "f(uint256)", "Yul assignment to narrow local", None),
        ("stateful-sstore", "function f() external { assembly { sstore(0, 1) } }", "f()", "does not support Yul builtin sstore", None),
        ("nonpayable-asm", "function f(uint256 x) external returns (uint256 r) { assembly { r := x } }", "f(uint256)", "inline assembly requires a read-only function", None),
        ("modifier-asm-nonpayable", "modifier m() { uint256 id; assembly { id := chainid() } require(id > 0); _; } function f() external m {}", "f()", "inline assembly requires a read-only function", None),
        ("modifier-asm-view", "modifier m() { uint256 id; assembly { id := chainid() } require(id > 0); _; } function f() external view m returns (uint256) { return 1; }", "f()", "inline assembly requires a read-only function", None),
        ("yul-selfbalance", "function f() external view returns (uint256 r) { assembly { r := selfbalance() } }", "f()", "does not support Yul builtin selfbalance", None),
        ("yul-staticcall", "function f(address t) external view returns (uint256 r) { assembly { r := staticcall(gas(), t, 0, 0, 0, 0) } }", "f(address)", "does not support Yul builtin staticcall", None),
        ("enum-asm", "enum E { A } function f(E e) external pure returns (uint256 r) { assembly { r := e } }", "f(E)", "does not support type enum", None),
    ):
        (src_dir / f"{name}.sol").write_text(f"// SPDX-License-Identifier: MIT\npragma solidity 0.7.6;\ncontract C {{ {body} }}\n")
        (driver := directory / f"{name}.lean").write_text(
            f'import Compiler.SolidityImport.Import\nsolidity_import r from "{src_dir}" entry "{name}.sol"\n'
            f'  {legacy_using(opt_runs)}\n  contract C\n  function {sig}\n')
        proc = run_bounded(["lake", "env", "lean", str(driver)], cwd=ROOT, timeout=180)
        if proc.returncode == 0 or "[solidity-import:unsupported]" not in (log := proc.stdout + proc.stderr) or needle not in log:
            raise HarnessError(f"asm rejection {name} failed: {log}")
    before, _ = (ROOT / "Contracts/SolidityImportSmoke/LegacyInlineAssembly.sol").read_text().split("10 / 2")
    line, col = before.count("\n") + 1, len(before.rsplit("\n", 1)[-1]) + 1
    (survey := directory / "Survey.lean").write_text(
        'import Compiler.SolidityImport.Import\nsolidity_import s from "Contracts/SolidityImportSmoke" '
        f'entry "LegacyInlineAssembly.sol"\n  {legacy_using(survey=True)}\n'
        '  contract LegacyInlineAssembly\n  function readBadDiv()\n  function chainIdRead()\n'
        '#guard s.report.functions.map (fun f => (f.function, f.denoteCovered, f.unsupported.map '
        f'(fun u => (u.file, u.line, u.column, u.kind)))) == [("readBadDiv", false, '
        f'[("LegacyInlineAssembly.sol", {line}, {col}, "BinaryOperation")]), ("chainIdRead", true, [])]\n')
    command(["lake", "env", "lean", str(survey)], cwd=ROOT, timeout=180, log=directory / "survey.log")


_MOD, _REC_TOPIC = 1 << 256, "0x" + keccak(b"Recorded(uint256,uint256)").hex()
_w = lambda v: (v % _MOD).to_bytes(32, "big")
_rev = lambda t: "0x" + (bytes.fromhex("08c379a0") + _w(32) + _w(len(t)) + t.ljust(32, b"\0")).hex()
_V1_DIR_SOL = "// SPDX-License-Identifier: MIT\npragma solidity 0.7.6;\npragma abicoder v1;\ncontract V1Dir { function lengthExt(bytes memory d) external pure returns (uint256) { return d.length; } }\n"
_V2_DIR_SOL = "// SPDX-License-Identifier: MIT\npragma solidity 0.7.6;\npragma abicoder v2;\ncontract V2Dir { function len(bytes memory d) external pure returns (uint256) { return d.length; } }\n"


def _dec_v1(p, arity, bidx):
    if len(p) < 32 * arity: return None
    out = [int.from_bytes(p[32 * i:32 * (i + 1)], "big") for i in range(arity)]
    for i in bidx:
        off = out[i]
        if off > 2**32 or off + 32 > len(p): return None
        sz = int.from_bytes(p[off:off + 32], "big")
        if sz > 2**32 or off + 32 + sz > len(p): return None
        out[i] = p[off + 32:off + 32 + sz]
    return out


def _bytes_v1_rows(ids, slot0):
    from eth_abi import encode
    rows = [(r, "revert", "0x", 0, []) for r in (b"", b"\x01", b"\x01\x02", b"\x01\x02\x03", b"\xde\xad\xbe\xef")]
    def add(sig, p, arity, bidx, fn):
        if sig in ids:
            d, sel = _dec_v1(p, arity, bidx), bytes.fromhex(ids[sig])
            rows.append((sel + p, "revert", "0x", 0, []) if d is None else (sel + p, "ok", "0x" + fn(d).hex(), 0, []))
    for n in (0, 1, 2, 31, 32, 33, 63, 64, 65, 96, 97):
        data = bytes((17 + i * 53) % 256 for i in range(n))
        for sig in ("lengthExt(bytes)", "lengthPub(bytes)", "declaredInV2(bytes)"):
            if sig != "lengthExt(bytes)" and n not in (0, 1, 32, 33): continue
            for p in (encode(["bytes"], [data]), _w(32) + _w(n) + data, _w(32) + _w(n) + data + b"\xff" * 33, *([_w(32) + _w(n) + data[:-1]] if n else [])):
                add(sig, p, 1, (0,), lambda d: _w(len(d[0])))
        # Reads the payload's first word: bytes past the length must be zero, whatever calldata holds there.
        for pad in (b"", b"\xff" * 33):
            memory = _w(n) + data + bytes(96)
            word = lambda k: memory[k:k + 32]
            add("headerLoads(bytes)", _w(32) + _w(n) + data + pad, 1, (0,), lambda d: bytes(30) + word(2)[30:] +
                word(2) + word(31) + word(65) + _w(word(2)[30:] == b"\x11\x46"))
            add("firstWord(bytes)", _w(32) + _w(n) + data + pad, 1, (0,), lambda d: d[0][:32].ljust(32, b"\0"))
    for s in (b"", b"\x00" * 31, _w(32), _w(32) + b"\x00" * 31): add("lengthExt(bytes)", s, 1, (0,), lambda d: _w(len(d[0])))
    for off in (0, 1, 16, 31, 32, 33, 64, 65, 2**32, 2**32 + 1, 2**64 - 1, 2**64, _MOD - 32, _MOD - 4, _MOD - 1):
        for tail in (b"", _w(0), _w(3) + b"abc"): add("lengthExt(bytes)", _w(off) + tail, 1, (0,), lambda d: _w(len(d[0])))
        add("declaredInV2(bytes)", _w(off) + _w(0), 1, (0,), lambda d: _w(len(d[0])))
    for sz in (2**32, 2**32 + 1, 2**64 - 1, 2**64, _MOD - 32, _MOD - 1):
        for sig in ("lengthExt(bytes)", "declaredInV2(bytes)"): add(sig, _w(32) + _w(sz), 1, (0,), lambda d: _w(len(d[0])))
        add("unusedParam(bytes,uint256)", _w(64) + _w(7) + _w(sz), 2, (0,), lambda d: _w(d[1] + 1))
    for p in (encode(["bytes", "uint256"], [b"abc", 9]), _w(64) + _w(5) + _w(1) + b"x", _w(64) + _w(5) + _w(1), _w(_MOD - 32) + _w(5) + _w(0)):
        add("unusedParam(bytes,uint256)", p, 2, (0,), lambda d: _w(d[1] + 1))
    for p in (encode(["bytes", "bytes"], [b"", b"ab"]), encode(["bytes", "bytes"], [b"x" * 33, b"y" * 65]),
              _w(64) + _w(64) + _w(5) + b"hello", _w(101) + _w(64) + _w(5) + b"hello" + _w(2) + b"ok",
              _w(64) + _w(96) + _w(33) + _w(1) + b"\xaa", _w(0) + _w(64) + _w(2) + b"hi",
              _w(64) + _w(97) + _w(1) + b"a" + _w(4) + b"123", _w(2**64) + _w(64) + _w(1) + b"a"):
        add("twoLengths(bytes,bytes)", p, 2, (0, 1), lambda d: _w(len(d[0])) + _w(len(d[1])))
    for pick in (0, 1, 2, _MOD - 1):
        for tail in (b"y" * 35, b"y" * 34):
            p = _w(96) + _w(131) + _w(pick) + _w(3) + b"xxx" + _w(35) + tail
            add("aliasAndRebind(bytes,bytes,bool)", p, 3, (0, 1), lambda d: _w(len(d[1]) if d[2] else len(d[0])) + _w(len(d[0])))
            add("helperForward(bytes,bytes,bool)", p, 3, (0, 1), lambda d: _w(len(d[1]) if d[2] else len(d[0])) + _w(len(d[0]) + len(d[1])) + _w(len(d[0])))
    for tag, acc, flag, dig, n, pad, drop in ((7, 0x42, 0, 123, 0, b"", 0), (0x1ab, 2**160 + 0x42, 2, _MOD - 5, 1, b"\xff" * 31, 0),
                                              (0xffff, _MOD - 1, _MOD - 1, 9, 33, b"", 0), (5, 9, 1, 8, 65, b"\xaa", 0), (5, 9, 1, 8, 33, b"", 1)):
        p = _w(tag) + _w(160) + _w(acc) + _w(flag) + _w(dig) + _w(n) + (bytes(range(n))[:-drop] if drop else bytes(range(n))) + pad
        add("mixed(uint8,bytes,address,bool,bytes32)", p, 5, (1,), lambda d: _w(d[0] & 0xff) + _w(len(d[1])) + _w(d[2] & (2**160 - 1)) + _w(int(d[3] != 0)) + _w(d[4]))
    cur = slot0
    for n, drop in ((0, 0), (1, 0), (33, 0), (33, 1)): add("viewWithStorage(bytes)", _w(32) + _w(n) + b"\x5a" * (n - drop), 1, (0,), lambda d, c=cur: _w(len(d[0]) + c))
    if "recordLen(bytes,bool)" in ids:
        sel, cur = bytes.fromhex(ids["recordLen(bytes,bool)"]), cur + 5
        rows += [(sel + _w(64) + _w(0) + _w(5) + b"abcde", "ok", "0x" + _w(cur).hex(), 0, [(5, cur)]),
                 (sel + _w(64) + _w(1) + _w(7) + b"1234567", "revert", _rev(b"fail"), 0, []),
                 (sel + _w(64) + _w(0) + _w(2**64), "revert", "0x", 0, []), (sel + _w(64) + _w(0) + _w(3) + b"xyz", "revert", "0x", 1, [])]
        for sig, body in (("guardedLen(bytes)", b"abcd"), ("callGuardedLen(bytes)", b"xy")):
            gs = bytes.fromhex(ids[sig])
            rows += [(gs + _w(32) + _w(2**64), "revert", "0x", 0, []), (gs + _w(32) + _w(0), "revert", _rev(b"empty"), 0, []),
                     (gs + _w(32) + _w(len(body)) + body, "ok", "0x" + _w(cur + len(body)).hex(), 0, [])]
            cur += len(body) + 1
        add("viewWithStorage(bytes)", _w(32) + _w(2) + b"ok", 1, (0,), lambda d, c=cur: _w(len(d[0]) + c))
    return rows


def _run_bytes_v1_three_route(d, project, entry, contract, slot0=None, check_layout=False):
    from .anvil import SequenceAdapter as EVM
    from .stateful import replay_three_routes
    d.mkdir(parents=True, exist_ok=False)
    src = solc_compile({"language": "Solidity", "sources": {entry: {"urls": [entry]}}, "settings": {**legacy_sequence.SETTINGS, "outputSelection": {"*": {"*": ["evm.bytecode.object", "evm.methodIdentifiers"]}}}}, project, d / "solc076", solc=WORKSPACE / ".lake/solidity-import/solc-0.7.6")["contracts"][entry][contract]
    drv, s0 = d / "Driver.lean", slot0 or 0
    drv.write_text("import Compiler.SolidityImport.Import\nimport Compiler.SolidityImport.Differential\nimport Compiler.CompilationModel\nimport Compiler.Codegen\nimport Compiler.Yul.PrettyPrint\nimport Compiler.Keccak.Sponge\nimport Compiler.Hex\nopen Compiler.CompilationModel Denote SolidityImport\n"
        f"solidity_import imported from {json.dumps(str(project))} entry {json.dumps(entry)}\n  {legacy_sequence.PROFILE}\n  contract {contract}\n#guard imported.report.functions.all (·.denoteCovered)\n"
        "def toHex (bs : List UInt8) : String := \"0x\" ++ String.ofList (bs.flatMap fun b => [Compiler.Hex.hexDigit (b.toNat / 16), Compiler.Hex.hexDigit (b.toNat % 16)])\n"
        "def fromHex (s : String) : List UInt8 := Id.run do\n  let cs := s.toList.toArray; let mut out := #[]\n  for i in [:cs.size / 2] do out := out.push (UInt8.ofNat ((Compiler.Hex.hexCharToNat? cs[2*i]!).getD 0 * 16 + (Compiler.Hex.hexCharToNat? cs[2*i+1]!).getD 0))\n  return out.toList\n"
        "def runRaw (slot0 val : Nat) (raw : List UInt8) : Except String (String × List UInt8 × Verity.ContractState × List Verity.Event) := do\n"
        "  let world := Verity.defaultState.writePhysicalSlot 0 (Verity.Core.Uint256.ofNat slot0)\n  let st0 := withRawFrame { world := withTransactionContext world { sender := 0, functionSelector := 0, args := [], msgValue := val, blockTimestamp := 0 }, bindings := [], selector := 0, errors := [] } raw\n"
        "  if raw.length < 4 then return (\"revert\", [], world, [])\n  let some fn := imported.model.functions.find? (fun f => (KeccakEngine.keccak256_selector (functionSignature f)).toNat == st0.selector) | return (\"revert\", [], world, [])\n"
        "  if val != 0 && !fn.isPayable then return (\"revert\", [], world, [])\n  match execStmtList Differential.oracle (effectiveFields imported.model) st0 fn.body with\n"
        "  | .stop f => return (\"ok\", f.observedReturnBytes.getD ((f.observedReturnWords.getD []).flatMap wordBytes), f.world, f.world.events)\n  | .return v f => return (\"ok\", wordBytes v, f.world, f.world.events)\n  | .revertWithData bs => return (\"revert\", bs, world, [])\n  | _ => throw \"unexpected Denote outcome\"\n"
        "def main (args : List String) : IO UInt32 := do\n  match args with\n  | [\"compile\"] =>\n    let sels := imported.model.functions.map fun f => (KeccakEngine.keccak256_selector (functionSignature f)).toNat\n"
        f"    IO.FS.writeFile {json.dumps(str(d / 'model.yul'))} (Compiler.Yul.render (Compiler.emitYulSpilled (← IO.ofExcept (compile imported.model sels .osaka)))); return 0\n  | [\"raw\", inp, outp] =>\n    let mut slot0 := {s0}; let mut out := #[]\n"
        "    for line in (← IO.FS.readFile inp).splitOn \"\\n\" |>.filter (!·.isEmpty) do\n      let [vStr, hStr] := line.splitOn \" \" | return 2\n      let (st, bs, w, evs) ← IO.ofExcept (runRaw slot0 vStr.toNat! (if hStr == \"-\" then [] else fromHex hStr)); slot0 := (w.storageWords (.slot 0)).val\n"
        "      let evStr := if evs.isEmpty then \"-\" else String.intercalate \";\" (evs.map fun e => String.intercalate \",\" (e.args.map fun a => toString a.val))\n      out := out.push s!\"{st} {toHex bs} {slot0} {evStr}\"\n    IO.FS.writeFile outp (String.intercalate \"\\n\" out.toList); return 0\n"
        f"  | [\"layout\", sel1, sel2] =>\n    let u256 (n : Nat) := (List.range 32).map fun i => UInt8.ofNat (n / 2^(8*(31-i)) % 256)\n    for n in [0, 1, 31, 32, 33] do\n      let body := (List.range n).map fun i => UInt8.ofNat ((11 + i * 37) % 256)\n      let (_, _, w, _) ← IO.ofExcept (runRaw {s0} 0 (fromHex sel1 ++ u256 32 ++ u256 n ++ body ++ List.replicate 33 0xff))\n"
        "      unless (w.memory 64).val == 160 + ((n + 31) / 32) * 32 && (w.memory 128).val == n && (List.range n).all (fun i => (w.byteMemory.readByte (160 + i)).val == (body[i]!).toNat) && (List.range 32).all (fun i => (w.byteMemory.readByte (160 + n + i)).val == 0) do IO.println s!\"LAYOUT_MISMATCH len={n}\"; return 1\n"
        f"    let b1 := (List.range 33).map fun i => UInt8.ofNat (i + 1); let b2 := [9, 8, 7, 6, 5].map UInt8.ofNat\n    let (_, _, w, _) ← IO.ofExcept (runRaw {s0} 0 (fromHex sel2 ++ u256 64 ++ u256 160 ++ u256 33 ++ b1 ++ List.replicate 31 0xee ++ u256 5 ++ b2 ++ [0xdd]))\n"
        "    unless (w.memory 64).val == 288 && (w.memory 128).val == 33 && (w.memory 224).val == 5 && (List.range 31).all (fun i => (w.byteMemory.readByte (193 + i)).val == 0) && (List.range 5).all (fun i => (w.byteMemory.readByte (256 + i)).val == (b2[i]!).toNat) && (List.range 32).all (fun i => (w.byteMemory.readByte (261 + i)).val == 0) do IO.println \"LAYOUT_MISMATCH two\"; return 1\n    return 0\n  | _ => return 2\n")
    command(["lake", "env", "lean", "--run", drv, "compile"], timeout=600, log=d / "compile.log")
    gen = solc_compile({"language": "Yul", "sources": {"M.yul": {"content": (d / "model.yul").read_text()}}, "settings": {"evmVersion": "osaka", "optimizer": {"enabled": False, "runs": 200}, "outputSelection": {"*": {"*": ["evm.bytecode.object"]}}}}, d, d / "yul", solc=SOLC)["contracts"]["M.yul"]
    rows, caller = _bytes_v1_rows(src["evm"]["methodIdentifiers"], s0), legacy_sequence.address(0)
    init_st = [(caller, "0x" + "00" * 32, "0x" + _w(slot0).hex())] if slot0 is not None else []
    calls = [{"id": str(i), "raw": True, "data": "0x" + raw.hex(), "sender": legacy_sequence.routes.SENDER, "target": caller, "value": hex(val), "timestamp": 1000000100 + i, "blockNumber": 2 + i} for i, (raw, _, _, val, _) in enumerate(rows)]
    def raw_denote(txs, plan):
        inp, outp = d / "raw.in", d / "raw.out"
        inp.write_text("\n".join(f"{int(tx['value'], 16)} {tx['data'][2:] or '-'}" for tx in txs) + "\n")
        command(["lake", "env", "lean", "--run", drv, "raw", inp, outp], timeout=300, log=d / "denote.log")
        return [{"id": tx["id"], "status": st, "data": dt, "touched": [], "events": [] if ev == "-" else [{"address": caller, "topics": [_REC_TOPIC], "data": "0x" + b"".join(_w(int(x)) for x in e.split(",")).hex()} for e in ev.split(";")],
                 "storage": [[a, sl, "0x" + _w(int(sv) if int(sl, 16) == 0 else 0).hex()] for a, sl in slots]}
                for tx, slots, (st, dt, sv, ev) in zip(txs, plan, (line.split() for line in outp.read_text().splitlines()))]
    res = replay_three_routes(calls, {"source": EVM(d / "A", ["0x" + src["evm"]["bytecode"]["object"]], init_st), "model": raw_denote, "compiled": EVM(d / "C", ["0x" + next(iter(gen.values()))["evm"]["bytecode"]["object"]], init_st)})
    divs = list(res["divergences"]) + [{"route": rt, "case": i, "got": (row["status"], row["data"], len(row["events"])), "expected": (st, exp, len(evs))} for rt, obs in res["observations"].items() for i, (row, (_, st, exp, _, evs)) in enumerate(zip(obs, rows)) if row["status"] != st or row["data"].lower() != exp or len(row["events"]) != len(evs)]
    total = len(rows)
    if check_layout:
        ids = src["evm"]["methodIdentifiers"]
        proc = run_bounded(["lake", "env", "lean", "--run", drv, "layout", ids["lengthExt(bytes)"], ids["twoLengths(bytes,bytes)"]], cwd=ROOT, timeout=300)
        log = proc.stdout + proc.stderr
        if proc.returncode == 1 and "LAYOUT_MISMATCH" in log: divs.append({"layout": log.strip()})
        elif proc.returncode: raise HarnessError(f"bytes layout check failed: {log[-2000:]}")
        total += 6
    return divs, total


def _check_bytes_rejections(d):
    d.mkdir(parents=True, exist_ok=False)
    prof = f"  {legacy_sequence.PROFILE[:-1]}"
    exp = [("headerNotLast(bytes, bytes)", "read range is not proved"), ("indexRead(bytes, uint256)", "bytes indexing|type bytes1"), ("indexWrite(bytes, uint256)", "bytes indexing|type bytes1"), ("returnBytes(bytes)", "dynamic bytes returns"), ("helperReturnBytes(bytes)", "byte construction|dynamic bytes returns"), ("calldataParam(bytes)", "does not support type bytes calldata"), ("unusedCalldataParam(bytes)", "bytes memory parameter or local"), ("stringParam(string)", "does not support type string"), ("unusedStringParam(string)", "does not support type string"), ("uninitialized()", "bytes locals require an existing memory buffer"), ("allocateNew(uint256)", "bytes locals require an existing memory buffer"), ("literalHelper()", "bytes helpers require an existing memory buffer"), ("hexLiteralHelper()", "bytes helpers require an existing memory buffer"), ("literalReassign(bytes)", "bytes assignment requires an existing memory buffer"), ("tupleSwap(bytes, bytes)", "bytes assignment requires an existing memory buffer"), ("deleteLocal(bytes)", "delete on bytes memory"), ("storageBytesLen()", "does not support type bytes storage"), ("storedBytes()", "bytes memory parameter or local"), ("constantBytesLen()", "bytes memory parameter or local"), ("mappingKeyRead(bytes)", "bytes mapping keys"), ("byBytes(bytes)", "bytes mapping keys"), ("toBytes(address)", "does not support type bytes"), ("abiDecodeCall(bytes)", "abi.decode is outside"), ("abiEncodeDynamic(bytes)", "byte construction is outside"), ("castBytes(bytes)", "byte construction is outside"), ("linkedLibraryCall(bytes)", "library"), ("rootParamReassign(bytes, bytes)", "encoded byte locals are limited"), ("emitBytes(bytes)", "does not support type bytes"), ("writeStorageBytes(bytes)", "does not support type bytes storage"), ("payableBytes(bytes)", "does not admit payable functions"), ("modBytesParam(bytes)", "unsupported modifier parameter type bytes"), ("modEmitBytesFn()", "does not support type bytes"), ("wb()", "does not support type struct"), ("structBytesField()", "does not support type bytes storage"), ("structBytesLen()", "does not support type bytes storage")]
    srv = d / "RejectSurvey.lean"
    srv.write_text('import Compiler.SolidityImport.Import\nsolidity_import r from "Contracts/SolidityImportSmoke" entry "LegacyBytesMemory.sol"\n'
        f'{prof}, collectUnsupported := true }}\n  contract LegacyBytesMemoryRejections\n' + "".join(f"  function {s}\n" for s, _ in exp)
        + 'def main : IO UInt32 := do\n  for (fn, needle) in ([' + ", ".join(f"({json.dumps(s.split('(')[0])}, {json.dumps(m)})" for s, m in exp) + '] : List (String × String)) do\n'
        '    let some st := r.report.functions.find? (·.function == fn) | IO.println s!"missing {fn}"; return 1\n    let rs := String.intercalate " ; " (st.unsupported.map (·.reason))\n'
        '    if st.denoteCovered || !((needle.splitOn "|").any fun n => (rs.splitOn n).length > 1) then IO.println s!"bad {fn}: {rs}"; return 1\n  return 0\n')
    res = run_bounded(["lake", "env", "lean", "--run", srv], cwd=ROOT, timeout=300)
    if res.returncode: raise HarnessError(f"bytes rejection survey failed: {res.stdout}{res.stderr}")
    v2d = d / "v2d"; v2d.mkdir(); (v2d / "V2Dir.sol").write_text(_V2_DIR_SOL)
    for tag, proj, entry, ctr, sig, extra, msg in (("v2", "Contracts/SolidityImportSmoke", "LegacyBytesMemoryV2.sol", "LegacyBytesMemoryV2", "lengthExt(bytes)", "", "requires ABI coder v1"), ("v2-decl", "Contracts/SolidityImportSmoke", "LegacyBytesMemoryV2.sol", "LegacyBytesMemoryV2", "declaredInV2(bytes)", "", "requires ABI coder v1"), ("v2-dir", str(v2d), "V2Dir.sol", "V2Dir", "len(bytes)", "", "requires ABI coder v1"), ("linked", "Contracts/SolidityImportSmoke", "LegacyBytesMemory.sol", "LegacyBytesMemoryRejections", "linkedLibraryCall(bytes)", ", linkedLibrariesMatchSource := true", "linked library calls with bytes memory")):
        p = d / f"{tag}.lean"; p.write_text(f"import Compiler.SolidityImport.Import\nsolidity_import x from {json.dumps(proj)} entry {json.dumps(entry)}\n{prof}{extra} }}\n  contract {ctr}\n  function {sig}\n")
        r = run_bounded(["lake", "env", "lean", p], cwd=ROOT, timeout=180)
        if r.returncode == 0 or "[solidity-import:unsupported]" not in r.stdout + r.stderr or msg not in r.stdout + r.stderr: raise HarnessError(f"{tag}: missing rejection {msg!r}: {r.stdout}{r.stderr}")
    vs = d / "V2Survey.lean"
    vs.write_text(f'import Compiler.SolidityImport.Import\nsolidity_import s from "Contracts/SolidityImportSmoke" entry "LegacyBytesMemoryV2.sol"\n{prof}, collectUnsupported := true }}\n  contract LegacyBytesMemoryV2\n  function lengthExt(bytes)\n  function scalar(uint256)\n#guard s.report.functions.map (fun f => (f.function, f.denoteCovered)) == [("lengthExt", false), ("scalar", true)]\n')
    r = run_bounded(["lake", "env", "lean", vs], cwd=ROOT, timeout=180)
    if r.returncode: raise HarnessError(f"v2 survey failed: {r.stdout}{r.stderr}")


def check_bytes_memory(output, run_rejections=True):
    """Three-route raw-calldata, layout, and rejection checks for 0.7.6 bytes memory."""
    d, smoke = output / "bytes-memory", ROOT / "Contracts/SolidityImportSmoke"; d.mkdir(parents=True, exist_ok=False)
    with BUILD_LOCK: command(["lake", "build", "Compiler.SolidityImport.Import", "Compiler.SolidityImport.Differential"], timeout=1800, log=d / "build.log")
    divs, total = _run_bytes_v1_three_route(d / "v1", smoke, "LegacyBytesMemory.sol", "LegacyBytesMemory", slot0=99, check_layout=True)
    d2, n2 = _run_bytes_v1_three_route(d / "v1-inh-v2", smoke, "LegacyBytesMemoryV1InheritsV2.sol", "LegacyBytesMemoryV1InheritsV2"); divs += d2; total += n2
    if run_rejections:
        v1d = d / "v1d"; v1d.mkdir(); (v1d / "V1Dir.sol").write_text(_V1_DIR_SOL)
        d3, n3 = _run_bytes_v1_three_route(d / "v1-dir", v1d, "V1Dir.sol", "V1Dir"); divs += d3; total += n3
        _check_bytes_rejections(d / "rejections")
    rep = {"fixture": "bytes-memory", "cases": total, "divergences": divs}
    write_json(d / "results.json", rep); print("bytes-memory", total, "cases", len(divs), "divergences", flush=True)
    return rep


def check_type_bounds(output):
    """Check 0.7.6 unsigned type(uintN).min/max A/B/C execution and rejected meta-types."""
    directory = output / "type-bounds-extra"
    directory.mkdir()
    fixture = ROOT / "Contracts/SolidityImportSmoke"
    base = json.loads((fixture / "differential-legacy-type-bounds.json").read_text())
    m256, m160 = (1 << 256) - 1, (1 << 160) - 1
    def run_zero(name, contract, fn, expected, project=fixture, entry="LegacyTypeBounds.sol"):
        sub = directory / name
        sub.mkdir(exist_ok=True)
        cfg = {k: v for k, v in base.items() if k != "corpus"}
        cfg.update(project=str(project), entry=entry, contract=contract, function=fn,
                   param_types=[], variables={"d": 8}, arguments={})
        write_json(sub / "config.json", cfg)
        res = campaign(sub / "config.json", sub, 1, 7600)
        model, = json.loads((sub / "model-results.json").read_text())
        if res["divergences"] or res["successes"] != 1 or model["words"] != expected:
            raise HarnessError(f"{contract}.{fn}: wrong type-bound result {model['words']}")

    for contract, fn, expected in (
        ("LegacyTypeBounds", "uintAliasBounds", ["0", str(m256)]),
        *[( "LegacyTypeBounds", f"maxWidths{k}",
            [str((1 << b) - 1) for b in range(8 + 64 * (k - 1), 64 * k + 1, 8)])
          for k in range(1, 5)],
        ("LegacyTypeBounds", "allMins", ["0"]),
        ("LegacyTypeBounds", "wrappingAndBitwise",
         ["0", "0", "256", "255", "0", str(m256), "255", str(1 << 255)]),
        ("LegacyTypeBounds", "constantsAndParens",
         [str(m256), str(m256 - 1), "0", str(m256), str(m256), "0"]),
        ("LegacyTypeBounds", "modAndPublic", ["0", str(m160)]),
        ("LegacyTypeBoundsImmutable", "readImmutables", [str(m256), "0"]),
    ):
        run_zero(fn, contract, fn, expected)

    # Parametric helper, mapping lookup at type(uint256).max, and payable(type(uint160).max).
    sub = directory / "helpersAndPayable"
    sub.mkdir()
    cfg = {k: v for k, v in base.items() if k != "corpus"}
    cfg.update(project=str(fixture), function="helpersAndPayable",
               param_types=["uint256"], variables={"x": 256}, arguments={"x": "x"})
    write_json(sub / "config.json", cfg)
    prepare(sub / "config.json", sub)
    slot = int.from_bytes(keccak(m256.to_bytes(32, "big") + bytes(32)), "big")
    sel = keccak(b"helpersAndPayable(uint256)")[:4]
    cases = [{"id": f"x-{x}", "args": [str(x)], "timestamp": "0", "storage": [[str(slot), "55"]],
              "observe": [], "storageCount": 1, "observeCount": 0,
              "sourceCalldata": "0x" + (sel + x.to_bytes(32, "big")).hex(),
              "compiledCalldata": "0x12345678" + x.to_bytes(32, "big").hex()}
             for x in (0, 1, 7, m256)]
    manifest = json.loads((sub / "manifest.json").read_text())
    manifest["casesSha256"] = hashlib.sha256(json.dumps(cases, sort_keys=True).encode()).hexdigest()
    write_json(sub / "manifest.json", manifest)
    res = execute(sub, cases)
    models = json.loads((sub / "model-results.json").read_text())
    want = [[str(m256), "255", str((55 + x) % (1 << 256)), str(m160)] for x in (0, 1, 7, m256)]
    if res["divergences"] or [row["words"] for row in models] != want:
        raise HarnessError("helpersAndPayable: unexpected type-bound result")

    v2_src = directory / "v2-src"
    v2_src.mkdir()
    (v2_src / "V2.sol").write_text(
        "// SPDX-License-Identifier: MIT\npragma solidity 0.7.6;\npragma experimental ABIEncoderV2;\n"
        "contract V2 { function f() external pure returns (uint256, uint8, uint8, address payable) {\n"
        "  return (type(uint256).max, type(uint8).min, type(uint8).max + 1, payable(type(uint160).max));\n} }\n")
    run_zero("v2", "V2", "f", [str(m256), "0", "0", str(m160)], v2_src, "V2.sol")

    source = (fixture / "LegacyTypeBounds.sol").read_text()
    only = ("admits only type(uintN).min and type(uintN).max",)
    builtin = ("builtin call is outside the scalar slice",)
    halt = ("legacy exceptional halt is not modeled",)
    hdr = ('import Compiler.SolidityImport.Import\n'
           'solidity_import r from "Contracts/SolidityImportSmoke" entry "LegacyTypeBounds.sol"\n'
           '  using { solc := "0.7.6+commit.7338295f", evmVersion := "istanbul", viaIR := false, '
           'optimizerRuns := none, bytecodeHash := "ipfs"%s }\n')
    strict = (
        ("LegacyTypeBoundsRejected", "typeInt8MaxCmp()", only, None),
        ("LegacyTypeBoundsRejected", "typeInt8MinCmp()", only, None),
        ("LegacyTypeBoundsRejected", "typeInt256MaxCmp()", only, None),
        ("LegacyTypeBoundsRejected", "typeInterfaceIdCmp()", only, None),
        ("LegacyTypeBoundsRejected", "typeCreationCodeLen()", only, None),
        ("LegacyTypeBoundsRejected", "typeRuntimeCodeLen()", only, None),
        ("LegacyTypeBoundsRejected", "typeParenArg()", only, None),
        ("LegacyTypeBoundsRejected", "typeStandalone()", builtin, None),
        ("LegacyTypeBoundsRejected", "typeParenCallee()", ("max is only supported on type(T)",), None),
        ("LegacyTypeBoundsRejected", "typeDivision()", halt, None),
        ("LegacyTypeBoundsRejected", "addrBalance(address)", ("does not admit account balance reads",), None),
        ("LegacyTypeBoundsRejected", "gasLeft()", builtin, None),
        ("LegacyTypeBoundsRejected", "payableFn()", ("does not admit payable functions",), None),
        ("LegacyTypeBoundsRejected", "msgValue()", ("does not admit payable functions",), None),
        ("LegacyTypeBoundsRejected", "blockHash(uint256)", builtin, None),
        ("LegacyTypeBounds", "badConstDiv()", halt, "constant BAD_DIV ="),
        ("LegacyTypeBounds", "badLibConstDiv()", halt, "constant LIB_BAD_DIV ="),
        ("LegacyTypeBounds", "badConstSigned()", ("Solidity 0.7.6",), None),
        ("LegacyTypeBoundsBadImmutable", "readBad()", halt, "immutable IMM_BAD ="),
        ("LegacyTypeBoundsRejected", "modSignedBound()", only, "modifier mSignedBound()"),
        ("LegacyTypeBoundsRejected", "modArgSignedBound()", only, "function modArgSignedBound()"),
    )
    for contract, sig, reasons, marker in strict:
        path = directory / f"reject-{sig.split('(')[0]}.lean"
        path.write_text(f"{hdr % ''}  contract {contract}\n  function {sig}\n")
        proc = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, text=True,
                              capture_output=True, timeout=180)
        log = proc.stdout + proc.stderr
        if proc.returncode == 0 or "[solidity-import:unsupported]" not in log or \
                "LegacyTypeBounds.sol:" not in log or not any(r in log for r in reasons):
            raise HarnessError(f"missing legacy type-bound rejection for {sig}: {log}")
        if marker and f"LegacyTypeBounds.sol:{source[:source.index(marker)].count(chr(10)) + 1}:" not in log:
            raise HarnessError(f"{sig}: wrong rejection line: {log}")
    survey_roots = ("typeInt8Min()", "typeInt8Max()", "typeInt256Max()", "typeInt8Cast()",
                    "typeCreationCode()", "typeRuntimeCode()", "typeContractName()",
                    "blockCoinbase()", "blockDifficulty()", "blockGaslimit()")
    survey = directory / "RejectedSurvey.lean"
    survey.write_text(f"{hdr % ', collectUnsupported := true'}  contract LegacyTypeBoundsRejected\n"
                      + "".join(f"  function {sig}\n" for sig in survey_roots)
                      + f"#guard r.report.functions.length == {len(survey_roots)} && "
                        "r.report.functions.all (fun f => !f.denoteCovered && !f.unsupported.isEmpty)\n")
    proc = subprocess.run(["lake", "env", "lean", str(survey)], cwd=ROOT, text=True,
                          capture_output=True, timeout=180)
    if proc.returncode:
        raise HarnessError(f"type-bounds rejected survey failed: {proc.stdout}{proc.stderr}")
    print(f"type-bounds-extra {len(strict)} strict + {len(survey_roots)} survey rejections, 0 divergences", flush=True)


def run(output, count=32, fixtures=FIXTURES, controls=True):
    output = Path(output).resolve()
    output.mkdir(parents=True, exist_ok=False)
    fixture = ROOT / "Contracts/SolidityImportSmoke"
    reports = []
    for name in fixtures:
        directory = output / name
        result = campaign(fixture / f"differential-legacy-{name}.json", directory, count, 7600)
        reports.append({"fixture": name, **result})
        if (name.startswith("abi-") or name == "asm-scalars") and not result["divergences"]:
            cases = json.loads((directory / "model-cases.json").read_text())
            template = cases[0]
            for index, word in ((0, 256), (0, 2**256-1), (1, 2), (1, 2**256-1),
                                (2, 2**160), (2, 2**256-1)):
                case = copy.deepcopy(template)
                case["id"] = f"dirty-{index}-{word}"
                case["args"][index] = str(word)
                payload = b"".join(int(value).to_bytes(32, "big") for value in case["args"])
                for key in ("sourceCalldata", "compiledCalldata"):
                    case[key] = case[key][:10] + payload.hex()
                cases.append(case)
            for words in range(3):
                case = copy.deepcopy(template)
                case["id"] = f"truncated-{words}-words"
                case["args"] = case["args"][:words]
                for key in ("sourceCalldata", "compiledCalldata"):
                    case[key] = case[key][:10 + 64 * words]
                cases.append(case)
            manifest_path = directory / "manifest.json"
            manifest = json.loads(manifest_path.read_text())
            manifest["casesSha256"] = hashlib.sha256(json.dumps(cases, sort_keys=True).encode()).hexdigest()
            write_json(manifest_path, manifest)
            result = execute(directory, cases)
            reports[-1] = {"fixture": name, **result}
        write_json(output / "results.json", reports)
        print(name, result["cases"], "cases", len(result["divergences"]), "divergences", flush=True)
    if not controls:
        return reports
    rejection_controls(output)
    check_survey(output)
    reports.append(legacy_sequence.check(output, "self-address", "LegacySelfAddress.sol",
        "LegacySelfAddress", ("isSelf(address)", "onlySelf(uint256)", "self()", "selfWord(uint256)"),
        self_address_plan, check_self_address, ("return address(this);", "return msg.sender;")))
    legacy_sequence.check_rejections(output, "self-address", "LegacySelfAddress.sol",
        "LegacySelfAddressRejected", SELF_ADDRESS_REJECTIONS)
    write_json(output / "results.json", reports)
    for name in ("abi-v1", "abi-v2-inherits-v1"):
        check_constant_expressions(output, fixture / f"differential-legacy-{name}.json")
    check_immutable_initializers(output)
    for strict in (False, True):
        check_mapping_getter(output, fixture / "differential-legacy-abi-v1.json", strict)
    packed_setup = legacy_sequence.routes.Setup(storage=((
        legacy_sequence.address(0),
        "0x" + (3).to_bytes(32, "big").hex(),
        "0x" + (0xab << 232).to_bytes(32, "big").hex(),
    ),))
    reports.append(legacy_sequence.check(output, "state-writes", "LegacyStateWrites.sol",
        "LegacyStateWrites", STATE_WRITE_ROOTS, state_writes_plan, check_state_writes,
        ("uint8 next = ++small;", "small += 2; uint8 next = small;"), setup=packed_setup))
    legacy_sequence.check_rejections(output, "state-writes", "LegacyStateWrites.sol",
        "LegacyStateWritesRejected", STATE_WRITE_REJECTIONS)
    mod_setup = legacy_sequence.routes.Setup(storage=(
        (legacy_sequence.address(0), "0x" + (0).to_bytes(32, "big").hex(),
         "0x" + int(legacy_sequence.routes.SENDER, 16).to_bytes(32, "big").hex()),
        (legacy_sequence.address(0), "0x" + (2).to_bytes(32, "big").hex(),
         "0x" + (0xcd << 248).to_bytes(32, "big").hex()),
    ))
    reports.append(legacy_sequence.check(output, "modifiers", "LegacyModifiers.sol",
        "LegacyModifiers", MODIFIER_ROOTS, modifiers_plan, check_modifiers,
        ("_; ++small;", "++small; _;"), setup=mod_setup))
    legacy_sequence.check_rejections(output, "modifiers", "LegacyModifiers.sol",
        "LegacyModifiersRejected", MODIFIER_REJECTIONS)
    legacy_sequence.check_rejections(output, "modifiers-override", "LegacyModifiers.sol",
        "LegacyModifiersOverrideRejected",
        (("overrideMod()", "virtual modifiers are outside this slice"),))
    reports.append(check_bytes_memory(output))
    reports.extend(check_storage_structs(output))
    write_json(output / "results.json", reports)
    check_assembly_context(output, fixture / "differential-legacy-asm-scalars.json")
    check_assembly_v2(output, fixture / "differential-legacy-asm-scalars.json")
    check_assembly_rejections(output)
    check_memory_structs(output)
    check_type_bounds(output)
    check_conditionals(output)
    check_attached_receivers(output / "attached-receivers", ("0.7.6",))
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--cases", type=int, default=32)
    parser.add_argument("--fixture", choices=FIXTURES, action="append",
                        help="select a fixture for focused iteration; default is all")
    parser.add_argument("--fixtures-only", action="store_true",
                        help="skip standalone rejection and auxiliary checks")
    parser.add_argument("--bytes-only", action="store_true",
                        help="run only the 0.7.6 bytes memory differential campaign")
    parser.add_argument("--skip-rejections", action="store_true",
                        help="skip rejection checks when running --bytes-only")
    args = parser.parse_args()
    if args.cases < 0:
        parser.error("--cases must be nonnegative")
    try:
        if args.bytes_only:
            out = Path(args.output).resolve()
            out.mkdir(parents=True, exist_ok=False)
            report = check_bytes_memory(out, run_rejections=not args.skip_rejections)
            write_json(out / "results.json", report)
            return int(bool(report["divergences"]))
        reports = run(args.output, args.cases, args.fixture or FIXTURES, not args.fixtures_only)
    except (HarnessError, subprocess.TimeoutExpired, ValueError, KeyError, OSError) as error:
        print(f"HARNESS ERROR: {error}", file=sys.stderr)
        return 2
    return int(any(result["divergences"] for result in reports))


if __name__ == "__main__":
    raise SystemExit(main())
