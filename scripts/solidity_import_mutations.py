#!/usr/bin/env python3
"""Mutation checks for the Solidity importer.

Each case copies the smoke project, changes one thing, and elaborates
`solidity_import`. A reached helper, a return-order change, and a layout
change must make the witness check fail. An unreached `for` stays importable.
Reaching that `for` must be rejected with a source position, and the failed
process must not leave an olean.
"""

import argparse
import os
import shutil
import json
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

from solidity_differential.check_interface_static_call_mutations import MUTANTS as INTERFACE_MUTANTS
from solidity_differential.check_interface_word_static_call_mutations import (
    MUTANTS as INTERFACE_WORD_MUTANTS)
from solidity_differential.check_create2_struct_emit_mutations import MUTANTS as CREATE2_STRUCT_EMIT_MUTANTS
from solidity_differential.check_external_code_and_low_level_call_mutations import (
    MUTANTS as LOW_LEVEL_CALL_MUTANTS)
from solidity_differential.check_extcodecopy_struct_decode_mutations import (
    MUTANTS as EXTCODECOPY_STRUCT_DECODE_MUTANTS)
from solidity_differential.check_extcodehash_mutations import MUTANTS as EXTCODEHASH_MUTANTS
from solidity_differential.check_self_code_length_mutations import MUTANTS as SELF_CODE_LENGTH_MUTANTS
from solidity_differential.check_struct_mapping_memory_key_mutations import (
    MUTANTS as STRUCT_MAP_MEMKEY_MUTANTS)
from solidity_differential.check_batch_permit_approval_mutations import MUTANTS as BATCH_PERMIT_APPROVAL_MUTANTS
from solidity_differential.check_legacy_invalid import MUTANTS as LEGACY_INVALID_MUTANTS
from solidity_differential.check_memory_call_mutations import MUTANTS as MEMORY_CALL_MUTANTS
from solidity_differential.check_contract_constant_mutations import MUTANTS as CONTRACT_CONSTANT_MUTANTS
from solidity_differential.check_yul_scratch_call_input_mutations import MUTANTS as YUL_SCRATCH_CALL_INPUT_MUTANTS

ROOT = Path(__file__).resolve().parents[1]
SOLC = ROOT / ".lake/solidity-import/solc-0.8.34"
WORK = ROOT / ".lake/import-mutations"
SMOKE = ROOT / "Contracts/SolidityImportSmoke"
GOLDEN = SMOKE / "model.golden"
# Provisioned by `setup()`; campaign modules import eth_hash/eth_abi from it.
VENV_PYTHON = ROOT / ".lake/slice-testing-venv/bin/python"

HEADER = """
import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Coverage

open Compiler.CompilationModel
open Compiler.CompilationModel.SolidityImport
open Compiler.CompilationModel.Denote

solidity_import imported from "{root}" entry "Slice.sol"
  using {{ evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }}
  contract C
  function f(Mkt, bytes32, address)
"""

WITNESS = r"""
def sliceOracle : DenoteOracle where
  mappingSlot base key := base + key + 1
  keccakMemorySlice _ _ _ := 0

def packHalves (lo hi : Nat) : Nat := lo + hi * 2 ^ 128

def witnessWorld (credit pending lossFactor lastLoss lastAccrual : Nat) : Verity.ContractState :=
  Verity.defaultState.withStorageWords fun key =>
    let word :=
      match key with
      | .slot 5 => packHalves credit pending
      | .slot 6 => packHalves lastLoss lastAccrual
      | .slot 3 => packHalves 0 lossFactor
      | _ => 0
    Verity.Core.Uint256.ofNat word

def witnessCalldata (maturity : Nat) : List Nat :=
  [96, 1, 2, 0, 96, maturity, 0]

def runWitness (world : Verity.ContractState) (timestamp maturity : Nat) : Option (List Nat) :=
  match imported.model.functions with
  | fn :: _ =>
    let result := denoteFunction sliceOracle imported.model fn
      { sender := 0, functionSelector := 0, blockTimestamp := timestamp, args := witnessCalldata maturity } world
    if result.success then some result.returnWords else none
  | [] => none

def body : List Stmt :=
  match imported.model.functions with
  | fn :: _ => fn.body
  | [] => []

#eval IO.println imported.report.sourceDigest

#eval show IO Unit from do
  let success := runWitness (witnessWorld 100 10 0 0 0) 50 100
  unless success == some [95, 5, 5] do
    throw (IO.userError s!"witness changed: {success}")
  let reverted := runWitness (witnessWorld 1 2 0 0 0) 1 1
  unless reverted == none do
    throw (IO.userError s!"revert witness changed: {reverted}")
  IO.println imported.report.sourceDigest
"""


def _workspace_lean_path() -> str | None:
    root_lib = ROOT / ".lake" / "build" / "lib" / "lean"
    if not root_lib.is_dir():
        return None
    dirs = [str(root_lib.resolve())]
    pkgs = ROOT / ".lake" / "packages"
    if pkgs.is_dir():
        for pkg in sorted(pkgs.iterdir()):
            lib = pkg / ".lake" / "build" / "lib" / "lean"
            if lib.is_dir():
                dirs.append(str(lib.resolve()))
    return os.pathsep.join(dirs)


def lean(path: Path) -> subprocess.CompletedProcess[str]:
    lp = _workspace_lean_path()
    if lp and shutil.which("lean"):
        env = dict(os.environ, LEAN_PATH=lp)
        return subprocess.run(
            ["lean", str(path)],
            cwd=ROOT,
            env=env,
            capture_output=True,
            text=True,
        )
    return subprocess.run(
        ["lake", "env", "lean", str(path)],
        cwd=ROOT,
        text=True,
        capture_output=True,
    )


def write_project(name: str, mutate) -> Path:
    dest = WORK / name
    if dest.exists():
        shutil.rmtree(dest)
    dest.mkdir(parents=True)
    shutil.copy(SMOKE / "Slice.sol", dest / "Slice.sol")
    shutil.copy(SMOKE / "Lib.sol", dest / "Lib.sol")
    mutate(dest)
    return dest


def expect_success(name: str, project: Path, witness: bool, extra: str = "") -> str:
    lean_path = project / "Check.lean"
    text = HEADER.format(root=project)
    if witness:
        text += WITNESS
    lean_path.write_text(text + extra)
    result = lean(lean_path)
    if result.returncode != 0:
        sys.stderr.write(result.stdout)
        sys.stderr.write(result.stderr)
        raise SystemExit(f"{name}: expected success")
    print(f"pass {name}")
    return result.stdout


def expect_failure(name: str, project: Path, needle: str) -> str:
    lean_path = project / "Check.lean"
    olean = project / "Check.olean"
    if olean.exists():
        olean.unlink()
    lean_path.write_text(HEADER.format(root=project) + WITNESS)
    result = subprocess.run(
        ["lake", "env", "lean", str(lean_path), "-o", str(olean)],
        cwd=ROOT,
        text=True,
        capture_output=True,
    )
    blob = result.stdout + result.stderr
    if result.returncode == 0 or needle not in blob or olean.exists():
        sys.stderr.write(blob)
        raise SystemExit(f"{name}: expected rejection containing {needle!r}")
    print(f"pass {name}")
    return blob


def unchanged(dest: Path) -> None:
    return None


def uninitialized_local(dest: Path) -> None:
    path = dest / "Slice.sol"
    source = path.read_text()
    old = "uint128 credit = p.credit;"
    assert old in source
    path.write_text(source.replace(old, "uint128 ignored;\n        " + old))


def call_unused_from_loss(dest: Path) -> None:
    lib = (dest / "Lib.sol").read_text()
    assert "i < 3; i++" in lib
    (dest / "Lib.sol").write_text(lib.replace("i < 3; i++", "i < 3; i += s"))
    text = (dest / "Slice.sol").read_text()
    old = "return marketState[market].lossFactor;"
    assert old in text
    (dest / "Slice.sol").write_text(text.replace(old, "uint256 ignored = L.unused();\n        " + old))


def call_supported_unused(dest: Path) -> None:
    text = (dest / "Slice.sol").read_text()
    text = text.replace(
        "uint128 credit = p.credit;",
        "uint256 ignored = L.unused();\n        uint128 credit = p.credit;",
    )
    (dest / "Slice.sol").write_text(text)


def call_unused(dest: Path) -> None:
    lib = (dest / "Lib.sol").read_text()
    assert "i < 3; i++" in lib
    (dest / "Lib.sol").write_text(lib.replace("i < 3; i++", "i < 3; i += s"))
    call_supported_unused(dest)



def swap_returns(dest: Path) -> None:
    text = (dest / "Slice.sol").read_text()
    text = text.replace(
        "return (uint128(post) - fee, uint128(postFee) - fee, fee);",
        "return (fee, uint128(postFee) - fee, uint128(post) - fee);",
    )
    (dest / "Slice.sol").write_text(text)


def change_rounding(dest: Path) -> None:
    # Witness A divides evenly, so floor versus ceil is invisible there.
    # An extra division in the reached helper changes that witness.
    text = (dest / "Lib.sol").read_text()
    text = text.replace("return (x * y) / d;", "return (x * y) / d / 2;")
    (dest / "Lib.sol").write_text(text)


def change_factor(dest: Path) -> None:
    text = (dest / "Slice.sol").read_text()
    text = text.replace(
        "postFee.mulDivDown(end - lastAccrual, m.maturity - lastAccrual)",
        "postFee.mulDivDown(end - lastAccrual + 50, m.maturity - lastAccrual)",
    )
    (dest / "Slice.sol").write_text(text)


def change_field(dest: Path) -> None:
    text = (dest / "Slice.sol").read_text()
    text = text.replace("uint128 credit = p.credit;", "uint128 credit = p.pendingFee;")
    (dest / "Slice.sol").write_text(text)


def swap_layout(dest: Path) -> None:
    text = (dest / "Slice.sol").read_text()
    text = text.replace(
        "uint128 credit;\n    uint128 pendingFee;",
        "uint128 pendingFee;\n    uint128 credit;",
    )
    (dest / "Slice.sol").write_text(text)


def helper_local_collision(dest: Path) -> None:
    # The caller also has `credit`. Inlining must not overwrite that binding.
    path = dest / "Lib.sol"
    path.write_text(path.read_text().replace(
        "return (x * y) / d;", "uint256 credit = x * y; return credit / d;"))


def generated_name_collision(dest: Path) -> None:
    path = dest / "Slice.sol"
    path.write_text(path.read_text().replace("credit = p.credit", "_verity_slice_tmp_0 = p.credit")
                    .replace("credit.mulDivDown", "_verity_slice_tmp_0.mulDivDown")
                    .replace("credit > 0", "_verity_slice_tmp_0 > 0")
                    .replace("credit - post", "_verity_slice_tmp_0 - post")
                    .replace(", credit)", ", _verity_slice_tmp_0)"))


def unrelated_layout(dest: Path) -> None:
    path = dest / "Slice.sol"
    path.write_text(path.read_text().replace(
        "contract C {", "struct Unused { int128 signedValue; }\ncontract C {").replace(
        "public marketState;", "public marketState;\n    mapping(bytes32 => Unused) private unusedState;"))


def named_arguments(dest: Path) -> None:
    path = dest / "Lib.sol"
    path.write_text(path.read_text().replace(
        "return (x * y) / d;", "return named({d: d, y: y, x: x});"))
    with path.open("a") as out:
        out.write("\nfunction named(uint256 x, uint256 y, uint256 d) pure returns (uint256) { return x*y/d; }\n")


def implicit_return(dest: Path) -> None:
    path = dest / "Slice.sol"
    path.write_text(path.read_text().replace(
        "returns (uint128, uint128, uint128)", "returns (uint128 a, uint128 b, uint128)").replace(
        "return (uint128(post) - fee, uint128(postFee) - fee, fee);", ""))


def named_implicit_return(dest: Path) -> None:
    path = dest / "Slice.sol"
    path.write_text(path.read_text().replace(
        "returns (uint128, uint128, uint128)", "returns (uint128 a, uint128 b, uint128 c)").replace(
        "return (uint128(post) - fee, uint128(postFee) - fee, fee);",
        "a = uint128(post) - fee; b = uint128(postFee) - fee; c = fee;"))


def former_projection_name_collision(dest: Path) -> None:
    path = dest / "Slice.sol"
    path.write_text(path.read_text().replace("bytes32 id,", "bytes32 m_maturity,")
                    .replace("[id]", "[m_maturity]"))


def shadow_builtin(dest: Path) -> None:
    path = dest / "Slice.sol"
    path.write_text(path.read_text().replace("uint256 ignored;", "uint256 timestamp;")
                    .replace("Mkt memory m,", "Mkt memory block,")
                    .replace("m.maturity", "block.maturity"))


def narrow_multiply(dest: Path) -> None:
    (dest / "Slice.sol").write_text("""pragma solidity 0.8.34;
struct Mkt { uint256 maturity; }
contract C {
    function f(Mkt memory m, bytes32 id, address user) external pure returns (uint128, uint128, uint128) {
        uint248 x = uint248(m.maturity);
        uint248 product = x * x;
        return (uint128(product), 0, 0);
    }
}
""")


def digest_of(blob: str) -> str:
    lines = [line.strip() for line in blob.splitlines() if len(line.strip()) == 64]
    if not lines:
        raise SystemExit(f"no digest in output:\n{blob}")
    return lines[-1]


def setup() -> None:
    """Serial preparation shared by every task (builds and venvs must not race)."""
    if not SOLC.is_file():
        raise SystemExit(f"missing {SOLC}")
    # The checks import the status driver, which `SolidityImportSmoke` does not build.
    turbo_bin = os.environ.get("TURBO_LEAN") or shutil.which("turbo-lean")
    if turbo_bin:
        subprocess.run(
            [turbo_bin, "build", "Compiler.SolidityImport.Differential", "--trust-domain", "trusted"],
            cwd=ROOT,
            check=True,
        )
    else:
        subprocess.run(["lake", "build", "Compiler.SolidityImport.Differential"], cwd=ROOT, check=True)
    WORK.mkdir(parents=True, exist_ok=True)
    # Provision the differential venv and pinned compilers once, before workers share them.
    subprocess.run(["sh", str(ROOT / "scripts/check_solidity_differential.sh"), "--help"],
                   cwd=ROOT, check=True, stdout=subprocess.DEVNULL)


def prefix_checks(update_golden: bool) -> None:
    subprocess.run([str(VENV_PYTHON), str(ROOT / "scripts/solidity_differential/check_require_rejections.py")],
                   cwd=ROOT, check=True)
    snapshot = WORK / "model.txt"
    snapshot.unlink(missing_ok=True)
    base = expect_success("unreached-for", write_project("base", unchanged), witness=True,
                          extra=f'\n#eval IO.FS.writeFile "{snapshot}" (toString (repr imported.model) ++ "\\n")\n')
    # Refactors of the importer must reproduce the imported model exactly.
    if update_golden:
        shutil.copy(snapshot, GOLDEN)
    elif snapshot.read_text() != GOLDEN.read_text():
        raise SystemExit(f"imported model differs from {GOLDEN}; review, then rerun with --update-golden")
    print("pass golden-model")
    expect_success("helper-local-hygiene", write_project("helper-local", helper_local_collision), witness=True)
    expect_success("generated-name-hygiene", write_project("generated-name", generated_name_collision), witness=True)
    expect_success("unrelated-layout", write_project("unrelated-layout", unrelated_layout), witness=True)
    expect_success("named-arguments", write_project("named-arguments", named_arguments), witness=True)
    expect_failure("implicit-return", write_project("implicit-return", implicit_return), "explicit root return")
    expect_success("named-implicit-return", write_project("named-implicit-return", named_implicit_return), witness=True)
    # Scalar defaults are now supported; retain the original execution witness.
    expect_success("uninitialized-local", write_project("uninitialized-local", uninitialized_local), witness=True)
    def unsupported_default(dest: Path) -> None:
        uninitialized_local(dest)
        path = dest / "Slice.sol"
        source = path.read_text()
        assert source.count("uint128 ignored;") == 1
        path.write_text(source.replace("uint128 ignored;", "int128 ignored;"))
    diagnostic = expect_failure("signed-default-local", write_project("signed-default-local", unsupported_default),
                                "unsupported default local type int128")
    if not re.search(r"Slice\.sol:\d+:\d+: VariableDeclaration:", diagnostic):
        raise SystemExit("unsupported default local lacks a Solidity source diagnostic")
    # The old flattened name is now legal: full tuple parameters must retain their
    # identity and the unchanged execution witness must still hold.
    expect_success("former-projection-name-hygiene",
                   write_project("projection-name", former_projection_name_collision), witness=True,
                   extra=r'''
#eval show IO Unit from do
  let some fn := imported.model.functions.head? | throw (IO.userError "missing imported function")
  let names := fn.params.map (·.name)
  unless names == ["m", "m_maturity", "user"] && imported.report.projections.isEmpty do
    throw (IO.userError "complete tuple signature was replaced by scalar projections")
''')
    namespaced = WORK / "base/Namespaced.lean"
    namespaced.write_text(HEADER.format(root=WORK / "base").replace(
        "solidity_import imported", "namespace Nested\nsolidity_import imported") +
        "\nend Nested\nexample : modelImportCovered Nested.imported.model = true := Nested.imported.covered\n")
    result = lean(namespaced)
    if result.returncode:
        raise SystemExit(result.stdout + result.stderr)
    print("pass namespaced-import")
    expect_success("shadowed-block", write_project("shadowed-block", shadow_builtin), witness=False,
                   extra=WITNESS[:WITNESS.index("#eval")] + r'''
#eval show IO Unit from do
  let some fn := imported.model.functions.head? | throw (IO.userError "missing imported function")
  -- The first tuple member is the shadowing struct's timestamp (50), whereas
  -- the real environment timestamp is 999. Confusing them changes the fee.
  let result := denoteFunction sliceOracle imported.model fn
    { sender := 0, functionSelector := 0, blockTimestamp := 999,
      args := [96, 1, 2, 50, 96, 100, 0] } (witnessWorld 100 10 0 0 0)
  unless result.success && result.returnWords == [95, 5, 5] do
    throw (IO.userError "shadowed block was treated as a builtin")
  unless fn.params.map (·.name) == ["block", "id", "user"] &&
      imported.report.projections.isEmpty do
    throw (IO.userError "shadowed struct lost its complete ABI signature")
''')
    expect_success("narrow-multiply-overflow", write_project("narrow-multiply", narrow_multiply), witness=False,
                   extra=r'''
#eval show IO Unit from do
  let oracle : DenoteOracle := { mappingSlot := fun _ _ => 0, keccakMemorySlice := fun _ _ _ => 0 }
  let some fn := imported.model.functions.head? | throw (IO.userError "missing imported function")
  -- Mkt is a static one-word tuple in this fixture, followed by id and user.
  let run := fun maturity => denoteFunction oracle imported.model fn
    { sender := 0, functionSelector := 0, args := [maturity, 1, 2] } Verity.defaultState
  let small := run 3
  unless small.success && small.returnWords == [9, 0, 0] do
    throw (IO.userError "small uint248 product changed")
  unless !(run (2^128)).success do
    throw (IO.userError "uint248 product overflow was accepted")
''')
    two_roots = WORK / "base/TwoRoots.lean"
    two_roots.write_text("import Compiler.SolidityImport.Differential\n" + HEADER.format(root=WORK / "base") + WITNESS + f'''
solidity_import both from "{WORK / "base"}" entry "Slice.sol"
  using {{ evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }}
  contract C
  function f(Mkt, bytes32, address)
  function lossOf(bytes32)

#eval show IO Unit from do
  -- A second root must not change how the first one is lowered.
  let single := imported.model.functions
  match both.model.functions with
  | [f, loss] =>
      unless toString (repr [f]) == toString (repr single) do
        throw (IO.userError "adding a root changed the first function")
      unless loss.name == "lossOf" && loss.params.map (·.name) == ["market"] do
        throw (IO.userError s!"unexpected second root {{loss.name}}")
  | _ => throw (IO.userError "expected two imported functions")
  unless both.model.fields.map (·.name) == ["position", "marketState"] do
    throw (IO.userError "roots do not share one field list")
  unless both.report.roots == ["f", "lossOf"] do
    throw (IO.userError "report roots changed")
  -- One status per root. Compiler-proof coverage is never claimed.
  unless both.report.functions.map (·.function) == ["f", "lossOf"] &&
      both.report.functions.all (·.denoteCovered) &&
      both.report.functions.all (·.compilerProof == CompilerProofStatus.unavailable noCompilerProofReason) do
    throw (IO.userError s!"unexpected function statuses {{repr both.report.functions}}")
  let status := Differential.statusText both.model both.report
  IO.println status
  unless (status.splitOn "compilable true").length == 3 &&
      (status.splitOn "compilerProofCovered unavailable").length == 3 do
    throw (IO.userError "status table changed")
''')
    result = lean(two_roots)
    if result.returncode:
        raise SystemExit(result.stdout + result.stderr)
    print("pass two-roots")
    for name, extra, needle in [
            ("duplicate-root", "  function f(Mkt, bytes32, address)\n  function f(Mkt, bytes32, address)\n", "imported twice"),
            ("unknown-root", "  function nope(bytes32)\n", "no function C.nope(bytes32)")]:
        bad = WORK / f"base/{name}.lean"
        bad.write_text(HEADER.format(root=WORK / "base").replace("  function f(Mkt, bytes32, address)\n", extra))
        blob = lean(bad)
        if blob.returncode == 0 or needle not in blob.stdout + blob.stderr:
            raise SystemExit(f"{name}: expected rejection containing {needle!r}\n{blob.stdout}{blob.stderr}")
        print(f"pass {name}")
    # Generated typed accessors must not shadow `model`, `report`, ...
    clash = write_project("accessor-collision", lambda d: (d / "Slice.sol").write_text(
        (d / "Slice.sol").read_text().replace("function lossOf(", "function model(")))
    bad = clash / "Clash.lean"
    bad.write_text(HEADER.format(root=clash).replace(
        "  function f(Mkt, bytes32, address)\n", "  function model(bytes32)\n"))
    blob = lean(bad)
    if blob.returncode == 0 or "collides with the generated" not in blob.stdout + blob.stderr:
        raise SystemExit(f"accessor-collision: expected rejection\n{blob.stdout}{blob.stderr}")
    print("pass accessor-collision")
    # An unsupported construct reached from the second root names that root.
    second = write_project("second-root", call_unused_from_loss)
    bad = second / "SecondRoot.lean"
    bad.write_text(HEADER.format(root=second).replace(
        "  function f(Mkt, bytes32, address)\n",
        "  function f(Mkt, bytes32, address)\n  function lossOf(bytes32)\n"))
    blob = lean(bad)
    text = blob.stdout + blob.stderr
    if blob.returncode == 0 or "closure: C.lossOf -> L.unused" not in text:
        raise SystemExit(f"second-root-unsupported: expected the lossOf call path\n{text}")
    print("pass second-root-unsupported")
    repeated = expect_success("deterministic", WORK / "base", witness=True)
    if digest_of(base) != digest_of(repeated):
        raise SystemExit("identical input did not reproduce the digest")
    rounding = expect_failure("rounding-detected", write_project("rounding", change_rounding), "witness changed")
    expect_failure("factor-detected", write_project("factor", change_factor), "witness changed")
    expect_failure("field-detected", write_project("field", change_field), "witness changed")
    expect_failure("return-order", write_project("returns", swap_returns), "witness changed")
    expect_failure("layout", write_project("layout", swap_layout), "witness changed")
    expect_success("reachable-compound-for", write_project("reachable-compound-for", call_supported_unused), witness=True)
    diagnostic = expect_failure("reachable-for", write_project("reachable", call_unused), "unsupported")
    assert "[solidity-import:unsupported]" in diagnostic and "closure:" in diagnostic
    assert "Lib.sol:" in diagnostic and "closure: C.f -> L.unused" in diagnostic, diagnostic
    if digest_of(base) == digest_of(rounding):
        raise SystemExit("helper change did not move the digest")
    print("pass helper-digest")


# Compile and execute actual Denote mutants: a build failure is invalid,
# not a detected semantic mutation. These regressions compare EVM bytes.
DIFFERENTIAL_MUTANTS = ("import-legacy-root-checked", "import-legacy-helper-checked",
                   "import-helper-scalar-mutable-snapshot", "import-helper-scalar-snapshot-super",
                   "import-helper-scalar-snapshot-modifier",
                   "import-legacy-asm-clean-param",
                   "import-legacy-bytes-v1-decoder", "import-legacy-bytes-offset-bound",
                   "import-legacy-bytes-tail-bound", "import-legacy-bytes-padding",
                   "denote-panic-selector", "denote-panic-endian",
                   "import-msg-sender", "import-address-this",
                   "import-msg-sig-mask", "import-msg-sig-offset", "import-msg-sig-unmasked", "import-msg-sig-mask-width",
                   "import-fixed-bytes-literal-align", "import-fixed-bytes-widen",
                   "import-fixed-bytes-width-guard", "import-fixed-bytes-width-narrow",
                   "import-fixed-bytes-width-shift",
                   "import-narrow-for-panic", "import-narrow-for-cap",
                   "import-narrow-for-literal-bound", "import-narrow-for-typed-bound",
                   "import-predeclared-for-exit-store", "import-storage-array-length-bound-skip",
                   "import-helper-loop-break-as-continue", "import-helper-loop-return-ignored",
                   "import-helper-loop-return-keep-iterating",
                   "import-for-stride-panic", "import-for-stride-trip-count",
                   "import-for-stride-early-exit-panic", "import-for-stride-counter-scale",
                   "import-block-number", "import-block-chainid",
                   "import-yul-basefee", "import-yul-gasprice",
                   "import-require-condition", "denote-require-selector",
                   "import-custom-require-condition", "denote-custom-require-selector",
                   "denote-custom-require-argument",
                   "import-scalar-read", "import-scalar-slot", "import-scalar-offset",
                   "import-scalar-write", "import-scalar-delete", "import-void-fallthrough",
                   "denote-scalar-sibling-mask", "import-bare-empty-revert",
                   "import-dynamic-revert-string-selector", "import-dynamic-revert-string-order",
                   "denote-custom-error-fixed-bytes-signature",
                   "denote-custom-error-signed-signature",
                   "import-encoding-arg-super-revert-guard",
                   "import-storage-struct-param-slot-top",
                   "import-storage-struct-param-slot-keyed",
                   "sequence-overloaded-first-candidate",
                   "import-overloaded-inheritance-override-dedup",
                   "import-storage-pointer-mapping-helper-slot",
                   "import-scalar-mapping-helper-slot",
                   "import-struct-fixed-array-slot",
                   "import-struct-fixed-array-base-slot",
                   "import-struct-fixed-array-bound",
                   "import-struct-fixed-array-tuple-order",
                   "import-struct-fixed-array-mapping-target-order",
                   "import-namespaced-array-mapping-key-order",
                   "import-namespaced-array-mapping-level-dropped",
                   "import-namespaced-array-mapping-neighbour-member",
                   "import-namespaced-mapping-keys-swapped",
                   "import-namespaced-mapping-keys-level-dropped",
                   "import-namespaced-mapping-keys-neighbour-member",
                   "import-namespaced-mapping-bytes-write-tail",
                   "import-namespaced-mapping-bytes-delete-tail",
                   "import-namespaced-mapping-bytes-copy-direction",
                   "import-storage-bytes-conversion-argument",
                   "import-storage-bytes-conversion-receiver",
                   "import-storage-bytes-conversion-behind-receiver",
                   "import-storage-bytes-conversion-tuple",
                   'import-mapping-layout',
                   'import-mapping-read-one',
                   'import-mapping-read-two',
                   'import-mapping-write-one',
                   'import-mapping-write-two',
                   'import-mapping-delete',
                   'import-mapping-bool-literal',
                   'import-mapping-bool-read', 'import-logical-and-branch',
                   'import-stateful-binary-swap-order', 'import-stateful-binary-drop-hoist',
                   'import-stateful-call-args-swap-order',
                   'import-logical-or-branch', 'import-logical-initial-value',
                   'import-yul-empty-revert-drop',
                   'import-yul-switch-drop-default',
                   'import-yul-for-loop-swap-body-post',
                   'import-yul-continue-skip-post',
                   'import-yul-leave-no-op', 'import-yul-leave-run-post',
                   'import-yul-revert-memory-empty', 'import-yul-revert-memory-offset',
                   'import-yul-mcopy-snapshot', 'import-yul-mcopy-keep', 'import-yul-mcopy-direction',
                   'import-yul-buffer-mcopy-direction',
                   'import-yul-array-length-shrink-ignore', 'import-yul-array-length-shrink-off-by-one',
                   'import-yul-arena-zero-fill-skip', 'import-yul-arena-free-ptr-update-drop',
                   'import-signed-mapping-read', 'import-signed-mapping-read-width',
                   'import-signed-mapping-incdec-read', 'import-signed-mapping-mul-overflow',
                   'import-signed-mapping-mul-wide', 'import-signed-mapping-mul-unchecked',
                   'import-signed-struct-member-raw-read', 'import-signed-struct-member-layout-read',
                   'import-signed-struct-member-raw-read-width', 'import-signed-struct-member-layout-read-width',
                   'import-signed-compound-operator', 'import-signed-compound-overflow',
                   'import-signed-compound-unchecked', 'import-signed-compound-extend',
                   'import-packed-signed-width',
                   'import-yul-result-scope', 'import-yul-numeric-literal', 'import-yul-numeric-add', 'import-named-helper-default', 'import-named-helper-fallthrough', 'import-named-helper-assembly', 'import-named-helper-width', 'import-named-helper-bool', 'import-named-helper-frame', 'import-named-helper-branch', 'import-byte-local-pointer', 'import-byte-local-length', 'import-byte-local-initialize', 'import-discarded-helper-drop', 'import-discarded-helper-emit', 'import-array-write-order', 'import-array-write-capture', 'import-fixed-array-snapshot-read', 'import-fixed-array-read-bound', 'import-fixed-array-snapshot-bound', 'import-fixed-array-word', 'import-fixed-array-bit', 'import-fixed-array-capture', 'import-fixed-array-read', 'import-fixed-array-bound', 'import-fixed-array-write', 'import-fixed-array-two-keys', 'import-fixed-array-snapshot', 'import-fixed-array-delete', 'import-helper-effect-drop', 'import-packed-member-delete', 'import-packed-member-value', 'import-packed-member-target', 'import-packed-member-two-keys', 'import-packed-member-capture', 'import-helper-loop-block', 'import-helper-loop-branch', 'import-helper-loop-nested', 'import-helper-loop-drop', 'import-helper-loop-effect', 'import-helper-loop-emit', 'import-invariant-for-bound', 'import-invariant-for-counter', 'import-local-write-value', 'import-local-write-delete', 'import-default-local-zero', 'import-modulo-value', 'import-modulo-zero', 'import-bytes-named-slice-default', 'import-bytes-named-slice-end', 'import-bytes-named-slice-start', 'import-bytes-named-slice-member-order', 'import-bytes-named-slice-return-size', 'import-bytes-named-slice-param-size', 'import-bytes-named-slice-param-copy', 'import-bytes-named-slice-reassign-size', 'import-signed-modulo-value', 'import-signed-modulo-zero', 'import-signed-modulo-dispatch', 'import-fixed-memory-array-reference', 'import-fixed-memory-array-offset', 'import-fixed-memory-array-bound', 'import-fixed-memory-array-return', 'import-fixed-memory-array-zero', 'import-fixed-memory-array-free-pointer', 'import-fixed-memory-array-write-order', 'import-inline-array-literal-order', 'import-inline-array-literal-allocation', 'import-struct-memory-array-member-write', 'import-struct-memory-array-zeroed-elements', 'import-dynamic-memory-array-result', 'import-dynamic-memory-array-reassign', 'import-dynamic-memory-array-multi', 'import-dynamic-memory-array-nested-zero', 'import-dynamic-memory-array-param-snapshot', 'import-dynamic-memory-array-param-owner', 'import-dynamic-memory-array-compound-bound', 'import-dynamic-root-return-zero-array', 'import-dynamic-root-return-size', 'import-constant-array-element', 'import-constant-array-selection',
                   'import-constant-array-bound', 'import-numeric-leading-dot', 'import-numeric-separators',
                   'import-numeric-constant-product', 'import-numeric-constant-sum', 'import-numeric-constant-value', 'import-numeric-decimal-scale',
                   'import-numeric-positive-exponent', 'import-numeric-negative-exponent',
                   'import-numeric-hex-value', 'import-numeric-integral-value',
                   'import-numeric-unit-minutes', 'import-numeric-unit-hours',
                   'import-numeric-unit-days', 'import-numeric-unit-weeks',
                   'import-numeric-unit-gwei', 'import-numeric-unit-ether',
                   'import-numeric-unit-one',
                   'import-if-root-swap', 'import-if-root-else-drop',
                   'import-if-helper-swap', 'import-if-helper-guard-swap',
                   'import-immutable-self-address', 'import-immutable-self-address-shortcut',
                   'import-immutable-scalar-installed-zero',
                   'import-immutable-scalar-argument-shift', 'import-immutable-scalar-initializer-zero',
                   'import-immutable-scalar-argument-uncleaned',
                   'import-immutable-scalar-increment-unwritten',
                   'import-immutable-scalar-initializer-write-missed',
                   'import-abi-source-offset', 'import-abi-drop', 'import-abi-offset', 'import-abi-uint-bound',
                   'import-abi-address-bound', 'import-abi-bool-bound',
                   'import-abi-inclusive', 'import-abi-revert',
                   'import-struct-tuple-order',
                   'import-struct-memory-drop',
                   'import-struct-calldata-eager',
                   'import-struct-calldata-drop',
                   'import-struct-member-value',
                   'import-struct-member-offset',
                   'import-struct-head-base',
                   'import-struct-memory-offset',
                   'denote-struct-member-offset',
                   'denote-struct-member-name',
                   'denote-struct-member-value',

                   'import-event-converted-binding', 'import-event-indexed', 'import-event-drop', 'import-event-values',
                   'import-event-signature', 'observe-event-word', 'observe-event-narrow',
                   'observe-event-address', 'observe-event-bool',
                   'import-scalar-array-source-stride',
                   'import-scalar-array-memory-stride',
                   'import-scalar-array-validation',
                   'import-scalar-array-length',
                   'import-abi-length-for-capture', 'import-abi-length-for-zero', 'import-abi-array-length-calldata', 'import-abi-array-length-memory',
                   'import-general-while-sentinel-underflow-cap',
                   'import-general-while-nonpure-cond-recheck',
                   'import-struct-string-copy-tail-cleanup',
                   'import-struct-string-delete-skip-bytes',
                   'import-struct-string-viair-delete-padding',
                   'import-struct-bytesn-raw-store-lane',
                   'import-struct-bytesn-field-load-lane',
                   'import-struct-bytesn-field-store-lane',
                   'import-struct-viair-delete-whole-words',
                   'import-computed-key-member-write-rhs-order',
                   'import-nested-dynamic-struct-root-offset',
                   'import-nested-dynamic-struct-root-size',
                   'import-nested-dynamic-struct-calldata-array-size',
                   'import-nested-dynamic-struct-memory-panic',
                   'import-nested-dynamic-struct-struct-source-stride',
                   'import-nested-dynamic-struct-struct-pointer-stride',
                   'import-nested-dynamic-struct-struct-validation',
                   'import-nested-dynamic-struct-calldata-element-stride',
                   'import-nested-dynamic-struct-memory-element-stride',
                   'import-nested-dynamic-struct-member-validation',
                   'import-nested-dynamic-struct-root-scalar-validation',
                   'import-nested-dynamic-struct-memory-scalar-read',
                   'import-nested-dynamic-struct-calldata-scalar-read',
                   'import-nested-dynamic-struct-calldata-root-validation',
                   'import-nested-dynamic-struct-calldata-index-bounds',
                   'import-dynamic-root-parameter-offset',
                   'import-calldata-bytes-conversion-pipeline',
                   'import-calldata-bytes-element-signed-tail',
                   'import-root-param-dynamic-struct-element-base',
                   'import-root-param-dynamic-struct-tail-bound',
                   'import-root-param-lowering-dynamic-struct-offset-bound',
                   'import-root-param-dynamic-struct-field-signed-tail',
                   'import-abi-scalar-validation-signed',
                   'import-abi-scalar-validation-fixed-bytes',
                   'import-root-param-lowering-static-struct-inline',
                   'import-root-param-string-member-pointer',
                   'import-root-param-string-calldata-member',
                   'import-root-param-lowering-tuple', 'import-root-param-lowering-bytes-copy',
                   'import-root-param-bytes-element-bound', 'import-root-param-bytes-element-base',
                   'import-root-param-lowering-memory-wrapper',
                   'import-bytes-member-struct-delete-in-place',
                   'import-bytes-member-struct-copy-instead-of-share',
                   'import-mutable-nested-memory-structs-copy-param',
                   'import-mutable-nested-memory-structs-tuple-no-flat-snapshot',
                   'import-nested-memory-array-return-offset',
                   'import-nested-memory-array-helper-result',
                   'import-calldata-slice-selector-arg-end-bound',
                   'import-calldata-slice-selector-arg-short-mask',
                   'import-root-loop-jump-flag-reset',
                   'import-root-loop-jump-nested-flag',
                   'import-root-loop-jump-break-code',
                   'import-root-loop-jump-rest-guard',
                   'import-interval-search-iter-bound-le', 'import-interval-search-iter-bound-mixed',
                   'import-interval-search-iter-bound-exit', 'import-interval-search-iter-bound-inner-exit',
                   'import-interface-string-return-end-bound',
                   'import-interface-string-return-forward-revert',
                   'import-interface-string-return-panic-code',
                   'import-interface-string-return-argument-order',
                   'import-value-call-options-named-source-order',
                   'import-value-call-options-value-dropped',
                   'import-value-call-options-assignment-value-dropped',
                   'import-bool-bytes-call-value-dropped',
                   'import-bool-bytes-call-flag-binding',
                   'import-batch-calldata-array-tail-offset',
                   'import-batch-calldata-array-padding-clear',
                   'import-batch-calldata-array-length-bound',
                   'import-struct-array-bytes-arg-memory-offset-bound',
                   'import-struct-array-bytes-arg-memory-head-fit',
                   'import-struct-array-bytes-arg-element-offsets',
                   'import-struct-array-bytes-arg-calldata-element-signed',
                   'import-mixed-struct-params-one-head-word',
                   'import-mixed-struct-params-static-checks-last',
                   'import-mixed-struct-params-free-pointer',
                   'import-mixed-struct-params-calldata-eager',
                   'import-static-struct-tuple-return-return-order',
                   'import-static-struct-tuple-return-return-snapshot',
                   'import-static-struct-tuple-return-helper-alias',
                   'import-static-struct-tuple-return-rebind-first',
                   'import-static-struct-tuple-return-modifier-post',
                   'import-static-struct-tuple-return-free-pointer',
                   'import-static-struct-tuple-return-nested-pointer-word',
                   'import-struct-array-memory-copy-payload-bound',
                   'import-struct-array-memory-copy-shared-element',
                   'import-struct-array-memory-copy-position',
                   'payable-dispatch-credit-dropped',
                   'payable-dispatch-rollback-keeps-credit',
                   'payable-dispatch-callvalue-check-dropped',
                   'payable-dispatch-receive-any-calldata',
                   'payable-dispatch-empty-fallback',
                   'import-payable-root-flag-dropped',
                   'import-payable-root-flag-widened',
                   'import-payable-root-receive-as-fallback',
                   'raw-fallback-value-guard-dropped',
                   'import-yul-scratch-calldatacopy-drop',
                   'import-yul-scratch-calldatacopy-offset',
                   'import-namespaced-opaque-slot', 'import-namespaced-inner-mapping-order',
                   'import-namespaced-inner-mapping-member', 'import-raw-fixed-array-words',
                   'import-raw-fixed-array-bound', 'import-raw-fixed-array-lane',
                   'import-raw-fixed-array-member-slot', 'import-raw-fixed-array-write-slot',
                   'import-dividing-while-bound', 'import-dividing-while-guard',
                   'import-named-arguments-binding',
                   'import-abi-encode-string-helper-literal-fixed-bytes',
                   'import-assignment-argument-encode-snapshot',
                   'import-assignment-argument-call-capture', 'import-assert-panic-code',
                   'import-discarded-value-evaluate', 'import-discarded-conversion-evaluate',
                   'import-push-length-guard-value', 'import-push-length-guard-struct',
                   'import-push-length-bound', 'import-multi-return-buffer-result-slot',
                   'import-multi-return-buffer-initial-size',
                   'import-multi-return-buffer-return-size',
                   'import-multi-return-buffer-declaration-size',
                   'import-multi-return-buffer-assignment-size',
                   'import-assign-order-dynamic-array', 'import-assign-order-mapping',
                   'import-assign-order-mapping-compound',
                   'import-assign-order-struct-dynamic-array',
                   'import-assign-order-struct-mapping',
                   'import-assign-order-dynamic-array-compound',
                   'import-assign-order-struct-dynamic-array-compound',
                   'import-assign-order-raw-struct', 'import-assign-order-raw-struct-compound',
                   'import-assign-order-struct-mapping-compound',
                   'import-assign-order-whole-struct',
                   'import-assign-order-whole-struct-reference',
                   'import-assign-order-whole-struct-storage-pointer',
                   'import-assign-order-whole-struct-storage-branch',
                   'import-copy-order-string-value', 'import-copy-order-raw-struct-source',
                   'import-copy-order-struct-source-slot',
                   'import-copy-order-struct-source-key-capture',
                   'import-narrow-copy-helper-legacy', 'import-narrow-copy-helper-viair',
                   'import-narrow-copy-return-legacy', 'import-narrow-copy-return-viair',
                   'import-narrow-copy-clean-bool', 'import-narrow-copy-clean-mask',
                   'import-narrow-copy-clean-pad', 'import-encoding-order-concat-source-order',
                   'import-encoding-order-packed-storage-deferral',
                   'import-encoding-order-abi-encode-storage-deferral',
                   'import-encoding-order-storage-key-position',
                   'import-modifier-placeholder-skip-condition',
                   'import-modifier-placeholder-body-once', 'import-modifier-placeholder-ir-reset',
                   'import-modifier-placeholder-legacy-shared',
                   'import-modifier-placeholder-tail-return',
                   'import-modifier-placeholder-simple-order',
                   'import-forwarded-tuple-modifier-post-before-call',
                   'import-forwarded-tuple-substituted-ir-reset',
                   'import-empty-push-zero-fill-value', 'import-empty-push-read-zero',
                   'import-empty-push-zero-fill-struct',
                   'import-empty-push-zero-fill-struct-value', 'import-signed-event-type',
                   'observe-event-signed-narrow', 'import-inheritance-virtual-dispatch',
                   'import-inheritance-super-c3', 'import-void-helper-continuation',
                   'import-void-helper-nested-return-branch',
                   'import-void-helper-revert-condition', 'import-void-helper-unary-not',
                   'import-void-helper-root-named-fallthrough',
                   'import-modifier-unchecked-modifier-drop',
                   'import-modifier-unchecked-sub-checked',
                   'import-modifier-unchecked-compound-op',
                   'import-modifier-unchecked-assignment-expr-write',
                   'import-modifier-unchecked-constant-power', 'import-tuple-helper-return-swap',
                   'import-tuple-helper-local-drop', 'import-tuple-helper-assign-storage-drop',
                   'import-tuple-helper-param-compound-init-zero',
                   'import-int256-contract-unary-neg', 'import-int256-contract-sdiv',
                   'import-int256-contract-slt', 'import-int256-contract-type-bounds',
                   'import-int256-contract-checked-add-overflow',
                   'import-fnptr-struct-delete-modifier-branch-swap',
                   'import-fnptr-struct-delete-modifier-delete-nonzero',
                   'import-fnptr-struct-delete-modifier-post-drop',
                   'import-empty-array-bytes-calldata-length-zero',
                   'import-empty-array-bytes-calldata-empty-return-len',
                   'import-empty-array-bytes-calldata-tail-bound',
                   'import-overload-const-error-cond-tuple-tload-branch-swap',
                   'import-overload-const-error-cond-tuple-tload-tload-one',
                   'import-overload-const-error-cond-tuple-tload-const-arg-one',
                   'import-overload-const-error-cond-tuple-tload-error-arg-snapshot',
                   'import-struct-fixed-array-read-zero', 'import-struct-fixed-array-write-bounds',
                   'import-struct-fixed-array-return-zero',
                   'import-msg-data-and-enum-calldata-guard',
                   'import-msg-data-and-enum-cast-panic', 'import-msg-data-and-enum-length-zero',
                   'import-exp-and-bitwise-shift-exp-guard',
                   'import-exp-and-bitwise-shift-shl-order',
                   'import-exp-and-bitwise-shift-bitnot-mask',
                   'import-exp-and-bitwise-shift-sar-unsigned',
                   'import-while-clz-struct-loc-clz-zero',
                   'import-while-clz-struct-loc-while-bound-one',
                   'import-while-clz-struct-loc-mem-elem-zero',
                   'import-yul-builtins-encode-selector-smod-div',
                   'import-yul-builtins-encode-selector-byte-zero',
                   'import-yul-builtins-encode-selector-signextend-id',
                   'import-yul-builtins-encode-selector-selector-pad',
                   'import-array-string-params-context-scalar-array-read-zero',
                   'import-array-string-params-context-scalar-array-length-zero',
                   'import-array-string-params-context-selfbalance-one',
                   'import-array-string-params-context-txorigin-zero',
                   'import-bytes-memory-encode-call-byte-buffer-length-zero',
                   'import-bytes-memory-encode-call-signature-selector-zero',
                   'import-bytes-memory-encode-call-selector-words-size',
                   'import-bytes-memory-encode-call-bytes-concat-truncate',
                   'import-dynamic-bytes-string-return-length-zero',
                   'import-dynamic-bytes-string-return-pointer-zero',
                   'import-dynamic-bytes-string-return-post-drop',
                   'import-dynamic-bytes-string-return-string-concat-truncate',
                   'import-bytes-string-storage-length-zero',
                   'import-bytes-string-storage-short-read-zero',
                   'import-bytes-string-storage-long-tag-zero',
                   'import-bytes-string-storage-cleanup-skip',
                   'import-yul-block-mulmod-tstore-let-zero',
                   'import-yul-block-mulmod-tstore-drop',
                   'import-yul-block-mulmod-tstore-mulmod-zero',
                   'import-yul-block-mulmod-tstore-compound-mul-add',
                   'import-merkle-and-nonces-scratch-keccak-zero',
                   'import-merkle-and-nonces-mstore-drop',
                   'import-merkle-and-nonces-incdec-op-flip',
                   'import-merkle-and-nonces-incdec-prefix-flip',
                   'import-multiproof-verifiers-alloc-length-zero',
                   'import-multiproof-verifiers-array-write-zero',
                   'import-multiproof-verifiers-bool-member-read-invert',
                   'import-multiproof-verifiers-root-named-ret-uncleaned',
                   'import-udvt-param-struct-hash-udvt-zero',
                   'import-udvt-param-struct-hash-root-param-init-zero',
                   'import-udvt-param-struct-hash-array-keccak-zero',
                   'import-udvt-param-struct-hash-chained-multi-ret-zero',
                   'import-struct-mapping-bytes4-interfaceid-leaf-slot-zero',
                   'import-struct-mapping-bytes4-interfaceid-xor-zero',
                   'import-struct-mapping-bytes4-interfaceid-uint32-shift-drop',
                   'import-struct-mapping-bytes4-interfaceid-calldata-guard-drop',
                   'import-erc2981-holders-arrays-msghash-whole-struct-write-zero',
                   'import-erc2981-holders-arrays-msghash-selector-zero',
                   'import-erc2981-holders-arrays-msghash-yul-array-load-index-zero',
                   'import-erc2981-holders-arrays-msghash-prefix-keccak-zero',
                   'import-storage-struct-params-deque-shortstrings-flat-member-zero',
                   'import-storage-struct-params-deque-shortstrings-storage-to-mem-zero',
                   'import-storage-struct-params-deque-shortstrings-bytes-to-fixed-zero',
                   'import-storage-struct-params-deque-shortstrings-compound-mapping-rhs-zero',
                   'import-storage-slot-short-strings-time-raw-packed-read-shift-zero',
                   'import-storage-slot-short-strings-time-raw-scalar-write-zero',
                   'import-storage-slot-short-strings-time-raw-mapping-slot-zero',
                   'import-storage-slot-short-strings-time-short-string-word-zero',
                   'import-enumerable-set-map-storage-arrays-push-len-no-inc',
                   'import-enumerable-set-map-storage-arrays-pop-clear-skip',
                   'import-enumerable-set-map-storage-arrays-read-elem-zero',
                   'import-enumerable-set-map-storage-arrays-copy-to-mem-elem-zero',
                   'import-checkpoints-and-struct-arrays-struct-push-len-no-inc',
                   'import-checkpoints-and-struct-arrays-named-ctor-zero',
                   'import-checkpoints-and-struct-arrays-bsearch-iters-zero',
                   'import-checkpoints-and-struct-arrays-unsafe-access-prefix-skip',
                   'import-wad-exp-and-three-key-mapping-signflip-result-zero',
                   'import-wad-exp-and-three-key-mapping-top-fixed-write-zero',
                   'import-wad-exp-and-three-key-mapping-top-fixed-copy-zero',
                   'import-wad-exp-and-three-key-mapping-top-fixed-delete-skip',
                   'import-struct-hash-domain-sep-uninit-bytes-size',
                   'import-struct-hash-domain-sep-bytes-concat-reassign-size-zero',
                   'import-struct-hash-domain-sep-mem-bytes-field-len-zero',
                   'import-struct-hash-domain-sep-cd-bytes-field-len-zero',
                   'import-abi-decode-verifier-bool-guard-skip',
                   'import-abi-decode-verifier-struct-member-offset-zero',
                   'import-abi-decode-verifier-array-copy-skip',
                   'import-abi-decode-verifier-dynamic-bytes-len-zero',
                   'import-abi-decode-enum-struct-member-bound',
                   'import-enum-flat-struct-cast-bound-drop',
                   'import-enum-flat-struct-multi-return-zero',
                   'import-votes-checkpoints-arrays-bitmaps-fnptr-param-branch-invert',
                   'import-votes-checkpoints-arrays-bitmaps-discarded-fnptr-skip',
                   'import-votes-checkpoints-arrays-bitmaps-root-struct-return-zero',
                   'import-public-getters-and-builtins-revert-reason-empty',
                   'import-public-getters-and-builtins-fixed-array-getter-oob-skip',
                   'import-public-getters-and-builtins-const-string-getter-empty',
                   'import-ecrecover-authorizer-arrays-map-static-struct-encode-zero',
                   'import-ecrecover-authorizer-arrays-map-statevar-slot-offset-one',
                   'import-struct-params-and-balances-struct-keccak-zero',
                   'import-struct-params-and-balances-flat-struct-compound-skip',
                   'import-struct-params-and-balances-flat-struct-incdec-skip',
                   'import-packed-struct-mapping-ternary-tuple-two-key-struct-getter-zero',
                   'import-packed-struct-mapping-ternary-tuple-member-compound-key-pre-zero',
                   'import-packed-struct-mapping-ternary-tuple-member-incdec-key-pre-zero',
                   'import-timelock-and-bytes4-cast-literal-zero',
                   'import-timelock-and-bytes4-cast-abi-encode-tail-len-zero',
                   'import-timelock-and-bytes4-cast-const-error-eval-zero',
                   'import-string-bytes-mappings-uri-storage-strings-mstore8-zero',
                   'import-string-bytes-mappings-uri-storage-strings-mapping-slot-zero',
                   'import-string-bytes-mappings-uri-storage-strings-while-true-break-immediately',
                   'import-strings-hex-arrays-bitmaps-fixed-bytes-index-zero',
                   'import-strings-hex-arrays-bitmaps-byte-buf-write-zero',
                   'import-strings-hex-arrays-bitmaps-dec-for-count-zero',
                   'import-ecdsa-merkle-checkpoints-storage-slot-yul-byte-buf-len-zero',
                   'import-ecdsa-merkle-checkpoints-storage-slot-yul-byte-buf-word-zero',
                   'import-ecdsa-merkle-checkpoints-storage-slot-raw-bytes-slot-zero',
                   'import-create2-clones-msgdata-deque-create2-word0-zero',
                   'import-create2-clones-msgdata-deque-clones-init-hash-zero',
                   'import-create2-clones-msgdata-deque-pop-loop-done-immediately',
                   'import-governor-slice-proposer-delay-calldata-slice-fixed-zero',
                   'import-governor-slice-proposer-delay-tail-mload-zero',
                   'import-governor-slice-proposer-delay-tuple-member-write-skip',
                   'import-access-manager-target-role-calldata-helper-slice-size-zero',
                   'import-access-manager-target-role-packed-bytes1-pad-shift',
                   'import-access-manager-target-role-mapping-bytes4-key-zero',
                   'import-unchecked-block-add-wrap', 'import-unchecked-block-sub-wrap',
                   'import-unchecked-block-root', 'import-unchecked-block-helper-reset',
                   'import-unchecked-block-end', 'import-unchecked-block-if-restore',
                   'import-tuple-destructuring-component-order', 'import-tuple-destructuring-skip',
                   'import-synthetic-gap-footprint', 'import-synthetic-nested-mapping-member-slot')

# Removing an order guard must change a located rejection to admission.
GUARD_MUTANTS = ('import-helper-effect-binary-guard', 'import-string-event-data-before-indexed-guard', 'import-event-scratch-competing-guard', 'import-helper-effect-argument-guard', 'import-helper-effect-classifier', 'import-yul-result-id-guard', 'import-solc-viair-guard', 'import-solc-transient-codegen-guard', 'import-solc-legacy-require-error-guard', 'import-solc-uncollected-source-guard', 'import-storage-pointer-mapping-helper-value-guard', 'import-scalar-mapping-helper-nested-guard', 'import-storage-pointer-mapping-helper-yul-slot-guard', 'import-yul-array-length-shrink-bound-guard',
                 'import-struct-array-return-delete-guard', 'import-struct-array-return-stateful-source-guard',
                 'import-struct-array-return-new-only-guard', 'import-struct-array-return-member-kind-guard',
                 'import-while-prefix-exit-guard',
                 'import-yul-basefee-evm-guard',
                 'import-calldata-slice-selector-arg-unordered-guard',
                 'import-root-loop-jump-predeclared-break-guard',
                 'import-interval-search-unguarded-guard', 'import-interval-search-unchecked-mid-guard', 'import-interval-search-low-mid-guard',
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
                 'import-assignment-sibling-self-write-guard',
                 'import-assignment-sibling-comparison-guard',
                 'import-assignment-sibling-prelude-guard',
                 'import-payable-root-self-delegatecall-guard',
                 'import-legacy-struct-scalar-member-guard',
                 'import-legacy-struct-mapping-key-guard',
                 'import-legacy-struct-public-member-guard',
                 'import-legacy-struct-write-target-guard',
                 'import-legacy-asm-yul-fn-guard',
                 'import-legacy-asm-const-ref-guard',
                 'import-legacy-asm-opt-keccak-guard',
                 'import-yul-scratch-calldatacopy-param-guard',
                 'import-yul-scratch-calldatacopy-slice-guard',
                 'import-yul-scratch-calldatacopy-bound-guard',
                 'import-struct-fixed-array-elem-storage-guard',
                 'import-struct-fixed-array-member-kind-guard',
                 'import-named-arguments-order-guard',
                 'import-abi-encode-string-helper-calldata-guard',
                 'import-abi-encode-string-helper-concat-guard',
                 'import-abi-encode-string-helper-storage-guard',
                 'import-abi-encode-string-helper-event-literal-guard',
                 'import-assignment-argument-concat-guard',
                 'import-assignment-argument-hash-guard',
                 'import-copy-order-struct-conditional-guard',
                 'import-copy-order-storage-bytes-source-guard',
                 'import-copy-order-reverting-source-guard', 'import-narrow-copy-v1-helper-guard',
                 'import-narrow-copy-v1-return-guard',
                 'import-encoding-order-storage-conditional-guard',
                 'import-encoding-order-calldata-array-guard',
                 'import-modifier-placeholder-parameter-write-guard',
                 'import-modifier-placeholder-assembly-guard',
                 'import-inheritance-duplicate-storage-guard',
                 'import-modifier-unchecked-sibling-guard',
                 'import-tuple-helper-duplicate-target-guard',
                 'import-fnptr-struct-delete-modifier-opaque-delete-guard',
                 'import-empty-array-bytes-calldata-nonempty-body-guard',
                 'import-struct-fixed-array-delete-guard',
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
                 'import-legacy-mem-struct-scalar-member-guard', 'import-legacy-mem-struct-abi-param-guard',
                 'import-legacy-mem-struct-abi-return-guard', 'import-legacy-mem-struct-delete-guard')

# Each isolated campaign recompiles `Compiler.SolidityImport.Import` in a private
# snapshot. With one worker per core that build alone takes ~14 minutes, on top of
# the baseline and mutated campaign runs, so 40 minutes was too tight. The nested
# harness steps keep their own timeouts; this one only bounds a whole task.
MUTANT_TIMEOUT = 3600


def run_differential_mutant(mutant: str) -> list:
    output = Path(tempfile.mkdtemp(prefix=f"{mutant}-", dir=WORK))
    subprocess.run(["sh", str(ROOT / "scripts/check_solidity_differential.sh"),
                    "--mutations", "--mutant", mutant, "--output", str(output)],
                   cwd=ROOT, check=True, timeout=MUTANT_TIMEOUT)
    return json.loads((output / "mutation-results.json").read_text())


def differential_mutant(mutant: str) -> None:
    results = run_differential_mutant(mutant)
    if len(results) != 1 or results[0]["mutant"] != mutant or results[0]["status"] != "detected":
        raise SystemExit(f"{mutant}: expected a runtime differential divergence")
    print(f"pass {mutant}", flush=True)


def guard_mutant(mutant: str) -> None:
    results = run_differential_mutant(mutant)
    if (len(results) != 1 or results[0]['mutant'] != mutant
            or not results[0]['detected'] or not results[0]['baselinePassed']
            or results[0]['kind'] != 'unsupported-order-admission'):
        raise SystemExit(f'{mutant}: exact negative control guard mutation escaped detection')
    print(f'pass {mutant} exact rejection guard', flush=True)


def module_campaign(module: str, label: str, timeout: int, *extra: str) -> dict:
    output = module_campaign_output(module, label, timeout, *extra)
    return json.loads((output / "complete.json").read_text())


HASHING_MUTANTS = (
    "hash-word-stride", "hash-root-offset", "hash-root-field", "hash-static-root-field",
    "hash-array-length", "hash-array-destination-stride", "hash-literal-value",
    "hash-literal-length", "hash-packed-address-width", "hash-packed-scalar-value",
    "hash-copy-byte-shift", "hash-copy-zero-fill", "hash-buffer-identity",
    "hash-keccak-length", "hash-hex-number")


def hashing_mutant(mutant: str) -> None:
    hashing = module_campaign("check_hashing_mutations", f"hashing-{mutant}", MUTANT_TIMEOUT,
                              "--mutant", mutant)
    if hashing["exit"] != 0 or [r["mutant"] for r in hashing["results"]] != [mutant]:
        raise SystemExit(f"{mutant}: hashing mutation coverage incomplete")
    if not all(r["detected"] and r["baselinePassed"] and r["witness"]["deletion_minimal"]
               and r["witness"]["transactions"] for r in hashing["results"]):
        raise SystemExit(f"{mutant}: hashing mutants require minimal reproduced runtime witnesses")
    print(f"pass ABI hashing mutation {mutant}", flush=True)


def quote_integrity_check() -> None:
    # Quotation corruption is rejected before an executable model exists.
    quote_results = run_differential_mutant("import-modulo-quote")
    if (len(quote_results) != 1 or quote_results[0]["mutant"] != "import-modulo-quote"
            or not quote_results[0]["baselinePassed"]
            or quote_results[0]["kind"] != "model-integrity-rejection"
            or quote_results[0]["diagnostic"] != "internal: the elaborated model differs from the imported value"):
        raise SystemExit("modulo quotation corruption escaped the exact integrity check")
    print("pass import-modulo-quote integrity rejection", flush=True)


def environment_rejections() -> None:
    subprocess.run([str(VENV_PYTHON), str(ROOT / "scripts/solidity_differential/check_environment_rejections.py")],
                   cwd=ROOT, check=True, timeout=900)
    print("pass environment rejection campaign", flush=True)


# ~420 located rejections, one `lean` elaboration each (~20 min serially on an
# idle host): split into parts so shards can spread them.
STORAGE_REJECTION_PARTS = 4


def storage_rejections(part: int) -> None:
    subprocess.run([str(VENV_PYTHON), str(ROOT / "scripts/solidity_differential/check_storage_rejections.py"),
                    "--part", f"{part}/{STORAGE_REJECTION_PARTS}"],
                   cwd=ROOT, check=True, timeout=MUTANT_TIMEOUT)
    print(f"pass storage rejection campaign part {part}/{STORAGE_REJECTION_PARTS}", flush=True)


def abi_rejections() -> None:
    module_campaign_output("check_scalar_array_abi_rejections", "scalar-array-rejections", 900)
    module_campaign_output("check_nested_dynamic_struct_abi_rejections",
                           "nested-dynamic-struct-rejections", 900)
    print("pass ABI rejection campaigns", flush=True)


def module_campaign_output(module: str, label: str, timeout: int, *extra: str) -> Path:
    output = Path(tempfile.mkdtemp(prefix=label + "-", dir=WORK)) / "cases"
    launcher = ('import runpy,sys; sys.path.insert(0,"scripts"); '
                f'runpy.run_module("solidity_differential.{module}",run_name="__main__")')
    subprocess.run([str(VENV_PYTHON), "-c", launcher, "--output", str(output), *extra],
                   cwd=ROOT, check=True, timeout=timeout)
    return output


def unmodelled_deployment_mutations() -> None:
    results = json.loads((module_campaign_output(
        "check_unmodelled_deployment_mutations", "unmodelled-deployment-mutations",
        2 * MUTANT_TIMEOUT) / "mutation-results.json").read_text())
    names = {"import-deployment-statement-drop", "import-deployment-immutable-write-reported"}
    if ({row["mutant"] for row in results} != names
            or not all(row["detected"] and row["baselinePassed"] for row in results)):
        raise SystemExit("unmodelled-deployment mutants must fail their pinned checks")
    print("pass two unmodelled-deployment report mutations", flush=True)


def deployment_world_mutations() -> None:
    results = json.loads((module_campaign_output("check_deployment_world_mutations", "deployment-world-mutations",
                                                 MUTANT_TIMEOUT) / "mutation-results.json").read_text())
    names = {"denote-create2-drop-nonce", "denote-create2-empty-code", "denote-create2-drop-value",
             "denote-create2-drop-deposit", "denote-create2-ignore-collision"}
    if ({row['mutant'] for row in results} != names
            or not all(row['detected'] and row['baselinePassed'] and row['deletion_minimal']
                       and row['signature'] for row in results)):
        raise SystemExit("deployment-world mutations require actual minimal EVM/Lean witnesses")
    print("pass five deployment-world runtime mutations (A/B foundation; compiled route pending)", flush=True)


def create2_opcode_mutations() -> None:
    results = json.loads((module_campaign_output("check_create2_opcode_mutations", "create2-opcode-mutations",
                                                 MUTANT_TIMEOUT) / "mutation-results.json").read_text())
    names = {"create2-initcode-word-cost", "create2-eip150-divisor", "create2-parent-refund",
             "create2-memory-expansion"}
    if ({row['mutant'] for row in results} != names
            or not all(row['detected'] and row['baselinePassed'] and row['deletion_minimal']
                       and row['signature'] and len(row['witnessCaseIds']) == 1 for row in results)):
        raise SystemExit("CREATE2 opcode mutants require executed minimal EVM/Lean witnesses")
    print("pass four CREATE2 opcode runtime mutations (A/B foundation; compiled route pending)", flush=True)


def account_storage_mutations() -> None:
    results = json.loads((module_campaign_output("check_account_storage_mutations", "account-storage-conformance",
                                                 MUTANT_TIMEOUT) / "mutation-results.json").read_text())
    names = {"denote-physical-slot-account", "denote-physical-batch-account", "denote-physical-modify-account"}
    if ({row['mutant'] for row in results} != names
            or not all(row['detected'] and row['baselinePassed'] and row['implementationCompiles']
                       and row['kind'] == 'kernel-conformance-rejection' for row in results)):
        raise SystemExit("account storage mutations require valid implementations rejected by unchanged kernel assertions")
    print("pass three account storage kernel conformance mutations (not runtime witnesses)", flush=True)


def block_mutation() -> None:
    block_result = module_campaign("check_block_mutations", "block-mutations", MUTANT_TIMEOUT)
    if (block_result["mutant"] != "import-block-drop" or not block_result["detected"]
            or not block_result["baselinePassed"] or not block_result["witness"]["deletion_minimal"]):
        raise SystemExit("block mutation requires detected minimal runtime witness")
    print("pass import-block-drop", flush=True)


def reference_mutation() -> None:
    reference = module_campaign("check_reference_argument_mutations", "reference-mutations", MUTANT_TIMEOUT)
    if (reference["mutant"] != "import-reference-wrong-root" or not reference["detected"]
            or not reference["baselinePassed"] or not reference["witness"]["deletion_minimal"]):
        raise SystemExit("reference mutation requires detected minimal runtime witness")
    print("pass import-reference-wrong-root", flush=True)


def reference_boundary_mutations() -> None:
    result = module_campaign("check_reference_boundary_mutations", "reference-boundary", 2 * MUTANT_TIMEOUT)
    controls = result["results"]
    if result["exit"] != 0 or {c["mutant"] for c in controls} != {"external-library", "yul-shadow"}:
        raise SystemExit("reference boundary mutation coverage incomplete")
    if not all(c["detected"] and c["baselinePassed"] and c["unsupportedInputImported"] for c in controls):
        raise SystemExit("reference boundary mutants require actual unsupported admission")
    print("pass reference-boundary", flush=True)


def reference_location_mutation() -> None:
    result = module_campaign("check_reference_location_mutation", "reference-location", MUTANT_TIMEOUT)
    if (result["mutant"] != "import-reference-location-guard" or not result["detected"]
            or not result["baselinePassed"] or not result["unsupportedCopyImported"]):
        raise SystemExit("reference location mutant requires actual unsupported copy admission")
    print("pass reference-location", flush=True)


def byte_call_mutations() -> None:
    subprocess.run([sys.executable,
                    str(ROOT / "scripts/solidity_differential/check_byte_call_mutations.py")],
                   cwd=ROOT, check=True, timeout=MUTANT_TIMEOUT)
    print("pass canonical byte-call and exact empty-revert mutations", flush=True)


def interface_static_call_rejections() -> None:
    module_campaign_output("check_interface_static_call_rejections",
                           "interface-static-call-rejections", MUTANT_TIMEOUT)
    print("pass interface staticcall located rejections", flush=True)


def library_call_rejections() -> None:
    module_campaign_output("check_library_call_rejections",
                           "library-call-rejections", MUTANT_TIMEOUT)
    print("pass external library call located rejections", flush=True)


def linked_library_call_rejections() -> None:
    module_campaign_output("check_linked_library_call_rejections",
                           "linked-library-call-rejections", MUTANT_TIMEOUT)
    print("pass linked library call located rejections", flush=True)


def linked_library_mutant(mutant: str) -> None:
    result = module_campaign("check_linked_library_call_rejections", f"linked-library-{mutant}",
                             2 * MUTANT_TIMEOUT, "--mutant", mutant)
    if result.get("mutant") != mutant or not result.get("detected"):
        raise SystemExit(f"linked library {mutant} mutant was not detected")
    print(f"pass linked-library-{mutant}", flush=True)


def interface_static_call_mutant(mutant: str) -> None:
    result = module_campaign("check_interface_static_call_mutations", mutant,
                             MUTANT_TIMEOUT, "--only", mutant)
    if (result["exit"] != 0 or result["selected"] != [mutant]
            or [r["mutant"] for r in result["results"]] != [mutant]
            or not all(r["detected"] and r["baselinePassed"] for r in result["results"])):
        raise SystemExit(f"interface staticcall mutant {mutant} was not detected")
    print(f"pass {mutant}", flush=True)


def low_level_staticcall_rejections() -> None:
    module_campaign_output("check_low_level_staticcall_rejections",
                           "low-level-staticcall-rejections", MUTANT_TIMEOUT)
    print("pass low-level staticcall located rejections", flush=True)


def interface_word_static_call_rejections() -> None:
    module_campaign_output("check_interface_word_static_call_rejections",
                           "interface-word-static-call-rejections", MUTANT_TIMEOUT)
    print("pass interface word staticcall located rejections", flush=True)


def interface_word_static_call_mutant(mutant: str) -> None:
    result = module_campaign("check_interface_word_static_call_mutations", mutant,
                             MUTANT_TIMEOUT, "--only", mutant)
    if (result["exit"] != 0 or result["selected"] != [mutant]
            or [r["mutant"] for r in result["results"]] != [mutant]
            or not all(r["detected"] and r["baselinePassed"] for r in result["results"])):
        raise SystemExit(f"interface word staticcall mutant {mutant} was not detected")
    print(f"pass {mutant}", flush=True)


def create2_struct_emit_rejections() -> None:
    module_campaign_output("check_create2_struct_emit_rejections",
                           "create2-struct-emit-rejections", MUTANT_TIMEOUT)
    print("pass CREATE2/struct-event located rejections", flush=True)


def create2_struct_emit_mutant(mutant: str) -> None:
    result = module_campaign("check_create2_struct_emit_mutations", mutant,
                             2 * MUTANT_TIMEOUT, "--only", mutant)
    if (result["exit"] != 0 or result["selected"] != [mutant]
            or [r["mutant"] for r in result["results"]] != [mutant]
            or not all(r["detected"] and r["baselinePassed"] for r in result["results"])):
        raise SystemExit(f"CREATE2/struct-event mutant {mutant} was not detected")
    print(f"pass {mutant}", flush=True)


def low_level_call_rejections() -> None:
    module_campaign_output("check_external_code_and_low_level_call_rejections",
                           "external-code-low-level-call-rejections", MUTANT_TIMEOUT)
    print("pass code-length/low-level call located rejections", flush=True)


def low_level_call_mutant(mutant: str) -> None:
    result = module_campaign("check_external_code_and_low_level_call_mutations", mutant,
                             2 * MUTANT_TIMEOUT, "--only", mutant)
    if (result["exit"] != 0 or result["selected"] != [mutant]
            or [r["mutant"] for r in result["results"]] != [mutant]
            or not all(r["detected"] and r["baselinePassed"] for r in result["results"])):
        raise SystemExit(f"code-length/low-level call mutant {mutant} was not detected")
    print(f"pass {mutant}", flush=True)


def memory_call_mutant(mutant: str) -> None:
    result = module_campaign("check_memory_call_mutations", mutant, 2 * MUTANT_TIMEOUT, "--only", mutant)
    if (result["exit"] != 0 or result["selected"] != [mutant]
            or [r["mutant"] for r in result["results"]] != [mutant]
            or not all(r["detected"] and r["baselinePassed"] for r in result["results"])):
        raise SystemExit(f"memory call mutant {mutant} was not detected")
    print(f"pass {mutant}", flush=True)


def extcodecopy_struct_decode_rejections() -> None:
    module_campaign_output("check_extcodecopy_struct_decode_rejections",
                           "extcodecopy-struct-decode-rejections", MUTANT_TIMEOUT)
    print("pass code-copy/struct-decode located rejections", flush=True)


def extcodecopy_struct_decode_mutant(mutant: str) -> None:
    result = module_campaign("check_extcodecopy_struct_decode_mutations", mutant,
                             2 * MUTANT_TIMEOUT, "--only", mutant)
    if (result["exit"] != 0 or result["selected"] != [mutant]
            or [r["mutant"] for r in result["results"]] != [mutant]
            or not all(r["detected"] and r["baselinePassed"] for r in result["results"])):
        raise SystemExit(f"code-copy/struct-decode mutant {mutant} was not detected")
    print(f"pass {mutant}", flush=True)


def extcodehash_rejections() -> None:
    module_campaign_output("check_extcodehash_rejections", "extcodehash-rejections", MUTANT_TIMEOUT)
    print("pass code-hash located rejections", flush=True)


def extcodehash_mutant(mutant: str) -> None:
    result = module_campaign("check_extcodehash_mutations", mutant,
                             2 * MUTANT_TIMEOUT, "--only", mutant)
    if (result["exit"] != 0 or result["selected"] != [mutant]
            or [r["mutant"] for r in result["results"]] != [mutant]
            or not all(r["detected"] and r["baselinePassed"] for r in result["results"])):
        raise SystemExit(f"code-hash mutant {mutant} was not detected")
    print(f"pass {mutant}", flush=True)


def yul_scratch_call_input_mutant(mutant: str) -> None:
    r = module_campaign("check_yul_scratch_call_input_mutations", mutant, 2 * MUTANT_TIMEOUT, "--only", mutant)
    if r["exit"] != 0 or r["selected"] != [mutant] or [x["mutant"] for x in r["results"]] != [mutant] or not all(x["detected"] and x["baselinePassed"] for x in r["results"]):
        raise SystemExit(f"scratch call-input mutant {mutant} was not detected")
    print(f"pass {mutant}", flush=True)

def self_code_length_rejections() -> None:
    module_campaign_output("check_self_code_length_rejections", "self-code-length-rejections",
                           MUTANT_TIMEOUT)
    print("pass self code-length located rejections", flush=True)


def self_code_length_mutant(mutant: str) -> None:
    result = module_campaign("check_self_code_length_mutations", mutant,
                             2 * MUTANT_TIMEOUT, "--only", mutant)
    if (result["exit"] != 0 or result["selected"] != [mutant]
            or [r["mutant"] for r in result["results"]] != [mutant]
            or not all(r["detected"] and r["baselinePassed"] for r in result["results"])):
        raise SystemExit(f"self code-length mutant {mutant} was not detected")
    print(f"pass {mutant}", flush=True)


def struct_map_memkey_rejections() -> None:
    module_campaign_output("check_struct_mapping_memory_key_mutations",
                           "struct-mapping-memory-key-rejections", MUTANT_TIMEOUT, "--rejections-only")
    print("pass struct-mapping memory-key located rejections", flush=True)


def struct_map_memkey_mutant(mutant: str) -> None:
    result = module_campaign("check_struct_mapping_memory_key_mutations", mutant,
                             2 * MUTANT_TIMEOUT, "--only", mutant)
    if (result["exit"] != 0 or result["selected"] != [mutant]
            or [r["mutant"] for r in result["results"]] != [mutant]
            or not all(r["detected"] and r["baselinePassed"] for r in result["results"])):
        raise SystemExit(f"struct-mapping memory-key mutant {mutant} was not detected")
    print(f"pass {mutant}", flush=True)


def batch_permit_approval_mutant(mutant: str) -> None:
    result = module_campaign("check_batch_permit_approval_mutations", mutant,
                             2 * MUTANT_TIMEOUT, "--only", mutant)
    if (result["exit"] != 0 or result["selected"] != [mutant]
            or [r["mutant"] for r in result["results"]] != [mutant]
            or not all(r["detected"] and r["baselinePassed"] for r in result["results"])):
        raise SystemExit(f"batch permit approval mutant {mutant} was not detected")
    print(f"pass {mutant}", flush=True)


REMAP_SOURCE = ROOT / "Compiler/SolidityImport/FoundryRemappings.lean"
REMAP_TEST = ROOT / "Compiler/SolidityImport/FoundryRemappingsTest.lean"
# One rule of the importer's remapping resolution each (#3265); the named row of
# `FoundryRemappingsTest` must be the one that fails.
REMAP_MUTANTS = {
    # Choose by name length only: a longer context no longer beats a longer name.
    "remap-context-length-ignored": (
        "if c.length > pc || (c.length == pc && r.name.length >= prev.name.length) then some r",
        "if r.name.length >= prev.name.length then some r",
        '"a/:x/y/=A/\\na/b/:x/=B/\\n"'),
    # Match the context against the import path instead of the importing unit.
    "remap-context-against-path": (
        "unless origin.startsWith c && path.startsWith r.name do continue",
        "unless path.startsWith c && path.startsWith r.name do continue",
        '"src:@oz/=x/\\n")] "src/E.sol"'),
    # A remapping without a context wins when its name is longer.
    "remap-context-not-first": (
        "    return .done (match bestContext s.contexts origin path with\n"
        "      | some r => applyContext path r\n"
        "      | none => applyRemapping path (bestExplicit s.explicit path)) none",
        "    return .done (match bestExplicit s.explicit path, bestContext s.contexts origin path with\n"
        "      | some e, _ => applyRemapping path (some e)\n"
        "      | none, some r => applyContext path r\n"
        "      | none, none => applyRemapping path none) none",
        '"src/:@dep/=v2/\\n@dep/x/=b/\\n")] "src/C.sol"'),
    # Ignore written contexts once Foundry infers remappings.
    "remap-context-dropped-with-inference": (
        "  if let some r := bestContext s.contexts origin path then\n    return .done (applyContext path r) none\n",
        "",
        'contextOverInferred "src/C.sol"'),
    # Pass a written remapping with an empty target to solc.
    "remap-empty-target-accepted": (
        "issue := keys.issue <|> emptyIssue }",
        "issue := keys.issue }",
        '"src/:@oz/=\\n")] "src/E.sol" "@oz/A.sol" == none'),
}


def remap_mutants() -> None:
    """Mutate `FoundryRemappings` and elaborate it with `FoundryRemappingsTest`'s rows."""
    source = REMAP_SOURCE.read_text()
    rows = REMAP_TEST.read_text().replace("import Compiler.SolidityImport.FoundryRemappings\n", "", 1)
    work = Path(tempfile.mkdtemp(prefix="remap-mutants-", dir=WORK))
    base = work / "Baseline.lean"
    base.write_text(source + "\n" + rows)
    result = lean(base)
    if result.returncode:
        raise SystemExit(f"remap baseline failed:\n{result.stdout}{result.stderr}")
    for name, (before, after, row) in REMAP_MUTANTS.items():
        if source.count(before) != 1:
            raise SystemExit(f"{name}: mutation site not found exactly once")
        path = work / f"{name}.lean"
        text = source.replace(before, after) + "\n" + rows
        path.write_text(text)
        result = lean(path)
        blob = result.stdout + result.stderr
        lines = text.split("\n")
        failed = {int(m.group(1)) for m in re.finditer(re.escape(path.name) + r":(\d+):\d+: error", blob)}
        hit = any(row in "\n".join(lines[n - 1:n + 2]) for n in failed)
        if result.returncode == 0 or not hit:
            raise SystemExit(f"{name}: survived, or failed elsewhere than the row {row!r}:\n{blob}")
        print(f"pass {name}", flush=True)


def contract_constant_mutant(mutant: str) -> None:
    result = module_campaign("check_contract_constant_mutations", mutant,
                             2 * MUTANT_TIMEOUT, "--only", mutant)
    if (result["exit"] != 0 or result["selected"] != [mutant]
            or [r["mutant"] for r in result["results"]] != [mutant]
            or not all(r["detected"] and r["baselinePassed"] for r in result["results"])):
        raise SystemExit(f"contract constant mutant {mutant} was not detected")
    print(f"pass {mutant}", flush=True)


def legacy_invalid_mutant(mutant: str) -> None:
    result = module_campaign("check_legacy_invalid", mutant,
                             2 * MUTANT_TIMEOUT, "--mutate", "--only", mutant)
    if (result["exit"] != 0 or result["selected"] != [mutant]
            or [r["mutant"] for r in result["results"]] != [mutant]
            or not all(r["detected"] and r["baselinePassed"] for r in result["results"])):
        raise SystemExit(f"legacy invalid mutant {mutant} was not detected")
    print(f"pass {mutant}", flush=True)


def tasks(update_golden: bool) -> list:
    """Independent work items, most expensive first (each runs in its own snapshot).

    Weights count importer rebuilds (~14 minutes each under full parallel load),
    the unit of cost; campaigns without a rebuild are weighted by their runtime.
    """
    items = [("prefix-checks", 2, lambda: prefix_checks(update_golden)),
             ("reference-boundary", 2, reference_boundary_mutations)]
    items += [(f"storage-rejections-{part}", 1, (lambda part=part: storage_rejections(part)))
              for part in range(STORAGE_REJECTION_PARTS)]
    items += [("quote-integrity", 1, quote_integrity_check),
             ("environment-rejections", 1, environment_rejections),
             ("abi-rejections", 1, abi_rejections),
             ("block-drop", 1, block_mutation),
             ("reference-wrong-root", 1, reference_mutation),
             ("reference-location", 1, reference_location_mutation),
             ("byte-call", 1, byte_call_mutations),
             ("deployment-world", 1, deployment_world_mutations),
             ("create2-opcode", 1, create2_opcode_mutations),
             ("account-storage", 1, account_storage_mutations),
             ("interface-static-call-rejections", 1, interface_static_call_rejections),
             ("interface-word-static-call-rejections", 1, interface_word_static_call_rejections),
             ("low-level-staticcall-rejections", 1, low_level_staticcall_rejections),
             ("library-call-rejections", 1, library_call_rejections),
             ("linked-library-call-rejections", 1, linked_library_call_rejections),
             ("linked-library-frame-check", 2, lambda: linked_library_mutant("frame-check")),
             ("linked-library-allowlist-address", 2,
              lambda: linked_library_mutant("allowlist-address")),
             ("linked-library-returndata-check", 2,
              lambda: linked_library_mutant("returndata-check")),
             ("linked-library-alias-copy-in", 2,
              lambda: linked_library_mutant("alias-copy-in")),
             ("linked-library-drop-copy-out", 2,
              lambda: linked_library_mutant("drop-copy-out")),
             ("create2-struct-emit-rejections", 1, create2_struct_emit_rejections),
             ("external-code-low-level-call-rejections", 1, low_level_call_rejections),
             ("extcodecopy-struct-decode-rejections", 1, extcodecopy_struct_decode_rejections),
             ("extcodehash-rejections", 1, extcodehash_rejections),
             ("self-code-length-rejections", 1, self_code_length_rejections),
             ("struct-mapping-memory-key-rejections", 1, struct_map_memkey_rejections),
             ("remap-mutants", 1, remap_mutants),
             ("unmodelled-deployment", 2, unmodelled_deployment_mutations)]
    items += [(m, 1, (lambda m=m: hashing_mutant(m))) for m in HASHING_MUTANTS]
    items += [(m, 1, (lambda m=m: differential_mutant(m))) for m in DIFFERENTIAL_MUTANTS]
    items += [(m, 1, (lambda m=m: guard_mutant(m))) for m in GUARD_MUTANTS]
    items += [(m, 1, (lambda m=m: interface_static_call_mutant(m))) for m in INTERFACE_MUTANTS]
    items += [(m, 1, (lambda m=m: interface_word_static_call_mutant(m)))
              for m in INTERFACE_WORD_MUTANTS]
    items += [(m, 2, (lambda m=m: create2_struct_emit_mutant(m))) for m in CREATE2_STRUCT_EMIT_MUTANTS]
    items += [(m, 2, (lambda m=m: low_level_call_mutant(m))) for m in LOW_LEVEL_CALL_MUTANTS]
    items += [(m, 2, (lambda m=m: extcodecopy_struct_decode_mutant(m)))
              for m in EXTCODECOPY_STRUCT_DECODE_MUTANTS]
    items += [(m, 2, (lambda m=m: extcodehash_mutant(m))) for m in EXTCODEHASH_MUTANTS]
    items += [(m, 2, (lambda m=m: self_code_length_mutant(m))) for m in SELF_CODE_LENGTH_MUTANTS]
    items += [(m, 2, (lambda m=m: struct_map_memkey_mutant(m))) for m in STRUCT_MAP_MEMKEY_MUTANTS]
    items += [(m, 2, (lambda m=m: batch_permit_approval_mutant(m))) for m in BATCH_PERMIT_APPROVAL_MUTANTS]
    items += [(m, 2, (lambda m=m: legacy_invalid_mutant(m))) for m in LEGACY_INVALID_MUTANTS]
    items += [(m, 2, (lambda m=m: memory_call_mutant(m))) for m in MEMORY_CALL_MUTANTS]
    items += [(m, 2, (lambda m=m: contract_constant_mutant(m))) for m in CONTRACT_CONSTANT_MUTANTS]
    items += [(m, 2, (lambda m=m: yul_scratch_call_input_mutant(m))) for m in YUL_SCRATCH_CALL_INPUT_MUTANTS]
    return items


def auto_jobs() -> int:
    """One worker per usable core minus two, bounded by memory.

    Each worker is a single-threaded Lean rebuild of the importer (~2.7 GiB
    peak) plus its campaign; budget 6 GiB per worker so hosts with less memory
    than cores (or a cgroup cap) do not swap. At 4 GiB a 28 GiB CI host ran 6
    workers and nearly every importer rebuild overran its 1800 s budget, while 6
    workers on 64 GiB hosts and 2 on ~12 GiB VMs finished (such VMs now run
    1). Campaigns also run their own
    `lean --run` and anvil processes, so two cores stay free for them: with one
    worker per core, campaign subprocesses overran their time budgets.
    """
    cores = len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else (os.cpu_count() or 1)
    limits = []
    try:
        with open("/proc/meminfo") as meminfo:
            limits += [int(line.split()[1]) * 1024 for line in meminfo if line.startswith("MemAvailable:")]
    except OSError:
        pass
    try:
        cap = Path("/sys/fs/cgroup/memory.max").read_text().strip()
        if cap != "max":
            limits.append(int(cap))
    except (OSError, ValueError):
        pass
    by_memory = min(limits) // (6 << 30) if limits else cores
    return max(1, min(cores - 2, by_memory))


def shard_of(items: list, index: int, count: int) -> list:
    """Deterministic longest-processing-time assignment of tasks to shards."""
    loads = [0] * count
    chosen = []
    for item in items:
        target = min(range(count), key=lambda s: (loads[s], s))
        loads[target] += item[1]
        if target == index:
            chosen.append(item)
    return chosen


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update-golden", action="store_true")
    parser.add_argument("--shard", default="0/1", help="run shard I of N, written I/N")
    parser.add_argument("--jobs", default="1", help="parallel isolated campaigns, or 'auto' to size by cores and memory")
    parser.add_argument("--list", action="store_true", help="print the selected tasks and exit")
    parser.add_argument("--task", action="append", help="run only the named task (repeatable)")
    args = parser.parse_args()
    try:
        index, count = (int(part) for part in args.shard.split("/"))
    except ValueError:
        parser.error("--shard must be I/N with 0 <= I < N")
    if not 0 <= index < count:
        parser.error("--shard must be I/N with 0 <= I < N")
    if args.jobs == "auto":
        jobs = auto_jobs()
    elif args.jobs.isdigit() and int(args.jobs) > 0:
        jobs = int(args.jobs)
    else:
        parser.error("--jobs must be a positive integer or 'auto'")
    selected = shard_of(tasks(args.update_golden), index, count)
    if args.task:
        unknown = set(args.task) - {name for name, _, _ in tasks(args.update_golden)}
        if unknown:
            parser.error(f"unknown task: {', '.join(sorted(unknown))}")
        selected = [item for item in selected if item[0] in args.task]
        if not selected:
            parser.error("--task names no task in this shard; check --list for the right shard")
    if args.list:
        for name, _, _ in selected:
            print(name)
        return
    print(f"import mutation shard {args.shard}: {len(selected)} tasks, {jobs} parallel", flush=True)
    setup()
    failures = []

    def timed(name, run):
        # Durations feed the shard weights in `tasks()`. A failed task runs once
        # more in a fresh snapshot: a surviving mutant fails both attempts, while
        # a campaign that overran a time budget on a loaded host gets a retry.
        start = time.monotonic()
        try:
            try:
                run()
            except (Exception, SystemExit) as error:
                print(f"RETRY {name} after failure: {error}", file=sys.stderr, flush=True)
                run()
        finally:
            print(f"task {name}: {time.monotonic() - start:.0f}s", flush=True)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        futures = {pool.submit(timed, name, run): name for name, _, run in selected}
        for future in as_completed(futures):
            try:
                future.result()
            except KeyboardInterrupt:
                raise
            except (Exception, SystemExit) as error:
                failures.append(futures[future])
                print(f"FAIL {futures[future]}: {error}", file=sys.stderr, flush=True)
    if failures:
        raise SystemExit(f"import mutation shard {args.shard} failed: {', '.join(sorted(failures))}")
    print(f"import mutations passed (shard {args.shard}, {len(selected)} tasks)")


if __name__ == "__main__":
    main()
