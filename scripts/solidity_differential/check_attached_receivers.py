"""Receivers of attached calls (`x.f()` with `using L for T`) whose word has dirty upper bits.

Legacy solc, 0.7.6 and 0.8.34 alike, converts the receiver to its parameter type with a forced
cleanup, also between equal types, and panics on an enum word that names no member. Via-IR does
not, and neither pipeline cleans another argument (#3354). Every function returns the words its
helpers read in assembly and is compared on solc, the imported model and the compiled model in
the cells `0.7.6`, `0.8.34-legacy` and `0.8.34-via-ir`. `PINNED` holds solc's words, so a cell in
which solc itself behaves differently fails as well.

`check_legacy` runs the 0.7.6 cell. `--mutate` runs the mutants of the rule.

Run: PYTHONPATH=scripts python3 -m solidity_differential.check_attached_receivers
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from .engine import MUTANT_BUILD_TIMEOUT, ROOT, HarnessError, campaign, command, write_json
from .mutations import release, snapshot

FIXTURES = ROOT / "Contracts/SolidityImportSmoke"
W = 2**256
ADDRESS = 2**160
LEGACY_PROFILE = {"solc": "0.7.6+commit.7338295f", "settings": {
    "evmVersion": "istanbul", "viaIR": False,
    "optimizer": {"enabled": False, "runs": 200}, "metadata": {"bytecodeHash": "ipfs"}}}
CELLS = {
    "0.7.6": ("LegacyReceivers", LEGACY_PROFILE),
    "0.8.34-legacy": ("AttachedReceivers", {"settings": {"viaIR": False}}),
    "0.8.34-via-ir": ("AttachedReceivers", {"settings": {"viaIR": True}}),
}
BITS = {"bool": 1, "uint8": 8, "uint256": 256, "enum Mode": 1}
# A word whose bits outside every narrow type are set; its low byte is 0x81.
DIRTY = W - 2**200 - 2**240 - 2**12 - 2**17 - 0x7f
LOW = lambda bits, w=DIRTY: w % 2**bits
SIGNED8 = W - 0x7f
TOP4 = DIRTY - DIRTY % 2**224
# function -> (parameters, {row name: arguments})
ROOTS = {
    "LegacyReceivers": {
        "sums": ("f:bool a:uint8 b:uint8", {"wrap": (1, 254, 254), "skip": (0, 254, 254), "fits": (1, 1, 2)}),
        "words": ("w:uint256", {"dirty": (DIRTY,), "zero": (0,), "high": (2**255,), "one": (1,)}),
        "shapes": ("w:uint256 a:uint8 b:uint8", {"dirty": (DIRTY, 254, 254), "small": (1, 1, 2)}),
        "clean": ("a:uint8", {"max": (255,), "zero": (0,)}),
    },
    "AttachedReceivers": {
        "sums": ("f:bool a:uint8 b:uint8", {"wrap": (1, 254, 254), "skip": (0, 254, 254), "fits": (1, 1, 2)}),
        "words": ("w:uint256", {"dirty": (DIRTY,), "zero": (0,), "high": (2**255,), "one": (1,)}),
        "shapes": ("w:uint256 z:uint256", {"dirty": (DIRTY, DIRTY), "small": (1, 2)}),
        "modes": ("read:bool", {"read": (1,), "unread": (0,)}),
        "members": ("m:enum_Mode f:bool", {"on": (1, 0), "auto": (1, 1)}),
    },
}
PANIC_ENUM = "panic 0x21"
# Via-IR accepts a corrupt storage enum read into a local until its use; the importer checks the
# member at the read on both pipelines, so only the legacy cell, where solc panics too, compares it.
LEGACY_ONLY = ("modes",)
# solc's words for the rows that separate the pipelines, per cell.
PINNED = {
    "0.7.6": {
        ("sums", "wrap"): (0xfc, 0xfd, 0xfc, 0xfc, 0x1fc),
        ("words", "dirty"): (LOW(8), LOW(16), 1, LOW(160), LOW(160), LOW(160), DIRTY),
        ("shapes", "dirty"): (0xfc, LOW(160), 0xfc * 2**32 + 254 * 254, 4, 7, 0xfc),
    },
    "0.8.34-legacy": {
        ("sums", "wrap"): (0xfc, 0xfd, 0xfc, 0xfc, 0x1fc),
        ("words", "dirty"): (LOW(8), SIGNED8, 1, LOW(160), LOW(160), TOP4, LOW(8)),
        ("shapes", "dirty"): (LOW(8), LOW(160), (LOW(8) * 2**32 + DIRTY) % W, DIRTY),
        ("modes", "read"): PANIC_ENUM, ("modes", "unread"): PANIC_ENUM,
    },
    "0.8.34-via-ir": {
        ("sums", "wrap"): (0xfc, 0xfd, 0xfc, 0xfc, 0xfc),
        ("words", "dirty"): (DIRTY,) * 7,
        ("shapes", "dirty"): (LOW(8), LOW(160), (DIRTY * 2**32 + DIRTY) % W, DIRTY),
    },
}

IMPORT = "Compiler/SolidityImport/Import.lean"
BRANCH = "        else if i == 0 && !(← get).viaIR && (← isAttachedCall at_) then\n"
# name -> (path, anchor, replacement, cell and function that must diverge)
MUTANTS = {
    "import-attached-receiver-dirty": (IMPORT, BRANCH,
        "        else if i == 0 && false && (← isAttachedCall at_) then\n", "0.7.6", "sums"),
    "import-attached-receiver-clean-arguments": (IMPORT, BRANCH,
        "        else if !(← get).viaIR && (← isAttachedCall at_) then\n", "0.7.6", "shapes"),
    "import-attached-receiver-clean-via-ir": (IMPORT, BRANCH,
        "        else if i == 0 && (← isAttachedCall at_) then\n", "0.8.34-via-ir", "words"),
}


class Divergence(HarnessError):
    """The routes disagree: a finding, not a tool failure."""


def run_root(directory, cell, function, count, seed):
    contract, profile = CELLS[cell]
    spec, rows = ROOTS[contract][function]
    pairs = [(name, ty.replace("_", " ")) for name, ty in (item.split(":") for item in spec.split())]
    directory.mkdir(parents=True, exist_ok=True)
    write_json(directory / "corpus.json", [
        {"name": row, **{name: str(value) for (name, _), value in zip(pairs, values)}}
        for row, values in rows.items()])
    write_json(directory / "config.json", {
        "project": str(FIXTURES), "entry": f"{contract}.sol", "contract": contract, "function": function,
        "param_types": [ty for _, ty in pairs], "variables": {name: BITS[ty] for name, ty in pairs},
        "arguments": {name: name for name, _ in pairs}, "storage": [],
        "corpus": str(directory / "corpus.json"), **profile})
    report = campaign(directory / "config.json", directory, count, seed)
    if report["divergences"]:
        raise Divergence(f"{cell} {contract}.{function}: {len(report['divergences'])} divergences "
                         f"({directory / 'results.json'})")
    observed = {row["id"]: row for row in json.loads((directory / "model-results.json").read_text())}
    for (root, name), expected in PINNED[cell].items():
        if root != function:
            continue
        row = observed[name]
        seen = (PANIC_ENUM if row["status"] == "revert" and
                row["data"] == "0x4e487b71" + format(0x21, "064x") else tuple(map(int, row["words"])))
        if seen != expected:
            raise HarnessError(f"{cell} {contract}.{function} {name}: {seen}, expected {expected}")
    return {"cell": cell, "function": function, "cases": report["cases"], "divergences": []}


def run(output, cells=tuple(CELLS), functions=None, count=24, seed=3354):
    reports = []
    for cell in cells:
        for function in ROOTS[CELLS[cell][0]]:
            if cell == "0.8.34-via-ir" and function in LEGACY_ONLY:
                continue
            if functions is None or function in functions:
                reports.append(run_root(Path(output) / cell / function, cell, function, count, seed))
        print(f"attached-receivers {cell}: {sum(r['cases'] for r in reports if r['cell'] == cell)} "
              "cases, 0 divergences", flush=True)
    write_json(Path(output) / "attached-receivers.json", reports)
    return reports


def _probe(directory, name, cell, function):
    env = {**os.environ, "PYTHONPATH": str(directory / "scripts")}
    proc = subprocess.run([sys.executable, "-m", "solidity_differential.check_attached_receivers",
                           "--cell", cell, "--function", function, "--output", str(directory / ".lake" / name)],
                          cwd=directory, env=env, text=True, capture_output=True, timeout=MUTANT_BUILD_TIMEOUT)
    (directory / f"{name}.log").write_text(proc.stdout + proc.stderr)
    return proc.returncode, directory / ".lake" / name / cell / function / "results.json"


def mutation_campaign(output, selected):
    reports = []
    for name in selected:
        relative, before, after, cell, function = MUTANTS[name]
        directory = output / name
        snapshot(directory)
        try:
            command(["lake", "build", "Compiler.SolidityImport.Import", "Compiler.SolidityImport.Differential"],
                    cwd=directory, timeout=MUTANT_BUILD_TIMEOUT, log=directory / "baseline-build.log")
            code, _ = _probe(directory, "baseline", cell, function)
            if code != 0:
                raise HarnessError(f"{name}: unmodified positive control failed (exit {code})")
            source = directory / relative
            text = source.read_text()
            if text.count(before) != 1:
                raise HarnessError(f"{name}: nonunique anchor in {relative}")
            source.write_text(text.replace(before, after))
            command(["lake", "build", "Compiler.SolidityImport.Import", "Compiler.SolidityImport.Differential"],
                    cwd=directory, timeout=MUTANT_BUILD_TIMEOUT, log=directory / "build.log")
            code, results = _probe(directory, "mutated", cell, function)
            divergences = json.loads(results.read_text())["divergences"] if results.exists() else []
            if code != 1 or not divergences:
                raise HarnessError(f"{name}: mutation survived or errored (exit {code})")
        finally:
            release(directory)
        reports.append({"mutant": name, "status": "detected", "detected": True, "baselinePassed": True,
                        "path": relative, "kind": "runtime-divergence", "divergences": len(divergences)})
        write_json(output / "mutation-results.json", reports)
        print(f"{name}: detected", flush=True)
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--cell", action="append", choices=tuple(CELLS))
    parser.add_argument("--function", action="append")
    parser.add_argument("--cases", type=int, default=24)
    parser.add_argument("--seed", type=int, default=3354)
    parser.add_argument("--mutate", action="store_true")
    parser.add_argument("--only", choices=tuple(MUTANTS))
    args = parser.parse_args()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix="attached-receivers-", dir=".lake")).resolve())
    output.mkdir(parents=True, exist_ok=True)
    try:
        if args.mutate or args.only:
            selected = [args.only] if args.only else list(MUTANTS)
            results = mutation_campaign(output, selected)
            write_json(output / "complete.json", {"exit": 0, "selected": selected, "results": results})
        else:
            run(output, args.cell or tuple(CELLS), args.function, args.cases, args.seed)
        return 0
    except Divergence as error:
        print(f"DIVERGENCE: {error}", file=sys.stderr)
        return 1
    except (HarnessError, subprocess.TimeoutExpired, ValueError, KeyError, OSError) as error:
        print(f"HARNESS ERROR: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
