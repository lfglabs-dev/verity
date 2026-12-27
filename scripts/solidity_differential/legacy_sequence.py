"""Transaction-sequence A/B/C replay of a Solidity 0.7.6 fixture.

Route A is the fixture compiled by solc 0.7.6 with the reference legacy profile (Istanbul,
optimizer disabled, `bytecodeHash: ipfs`); route B is the imported model run by the Lean
sequence runner; route C is the model's Yul compiled by solc 0.8.34 for Osaka, as in the
single-call legacy campaign. All three are deployed at the same account, so `address(this)`,
storage and logs are comparable. Every transaction compares status, return or revert data,
logs and every touched storage slot (`two_route_campaign.replay_triple`); a divergence is
shrunk to a deletion-minimal sequence. Gas is excluded.

The negative control replaces route C with solc 0.7.6's bytecode for the fixture with one
source mutation applied, which must diverge from route A on the same transactions.
"""
from . import two_route_campaign as routes
from .check_selector_responder import address
from .engine import (ROOT, SOLC, HarnessError, command, run_bounded, solc_compile,
                     source_compiler, write_json)

LEGACY_SOLC = "0.7.6+commit.7338295f"
PROFILE = (f'using {{ solc := "{LEGACY_SOLC}", evmVersion := "istanbul", viaIR := false, '
           'optimizerRuns := none, bytecodeHash := "ipfs" }')
SETTINGS = {"evmVersion": "istanbul", "viaIR": False, "optimizer": {"enabled": False, "runs": 200},
            "metadata": {"bytecodeHash": "ipfs"}}
FIXTURES = ROOT / "Contracts/SolidityImportSmoke"


def driver_text(entry, contract, roots):
    """A model driver importing every root, with the `compile` and sequence-runner entries."""
    return ("import Compiler.SolidityImport.Import\n"
            "import Compiler.SolidityImport.SequenceRunner\n"
            "import Compiler.SolidityImport.Differential\n"
            "import Compiler.CompilationModel\nimport Compiler.Codegen\nimport Compiler.Yul.PrettyPrint\n"
            f'solidity_import imported from "{FIXTURES}" entry "{entry}"\n  {PROFILE}\n'
            f"  contract {contract}\n" + "".join(f"  function {root}\n" for root in roots)
            + "def main (args : List String) : IO UInt32 := do\n  match args with\n"
            '  | ["compile", selectorsFile, output] =>\n'
            "      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))\n"
            "      let selectors ← IO.ofExcept do (← parsed.getArr?).toList.mapM fun j => j.getNat?\n"
            "      let compiled ← IO.ofExcept\n"
            "        (Compiler.CompilationModel.compile imported.model selectors .osaka)\n"
            "      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))\n"
            "      return 0\n"
            "  | _ =>\n"
            "      Compiler.CompilationModel.SolidityImport.SequenceRunner.run imported.model\n"
            "        Compiler.CompilationModel.SolidityImport.Differential.oracle args\n")


def build(directory, entry, contract, roots, mutant):
    """Creation code of routes A and C, the route B driver and the negative control's code."""
    driver = directory / "Driver.lean"
    driver.write_text(driver_text(entry, contract, roots))
    _, legacy_solc = source_compiler({"solc": LEGACY_SOLC})
    source = (FIXTURES / entry).read_text()
    codes = []
    for tag, text in (("solc", source), ("mutant-solc", routes.apply_mutant(source, mutant))):
        codes.append(solc_compile({
            "language": "Solidity", "sources": {entry: {"content": text}},
            "settings": {**SETTINGS, "outputSelection": {"*": {"*": [
                "evm.bytecode.object", "evm.methodIdentifiers"]}}}},
            FIXTURES, directory / tag, solc=legacy_solc)["contracts"][entry][contract]["evm"])
    identifiers = codes[0]["methodIdentifiers"]
    if sorted(identifiers) != sorted(roots):
        raise HarnessError(f"{contract}: the driver must import every external function")
    write_json(directory / "selectors.json", [int(identifiers[root], 16) for root in roots])
    command(["lake", "env", "lean", "--run", driver, "compile", directory / "selectors.json",
             directory / "model.yul"], timeout=1800, log=directory / "compile.log")
    compiled = list(solc_compile({
        "language": "Yul", "sources": {"Model.yul": {"content": (directory / "model.yul").read_text()}},
        "settings": {"evmVersion": "osaka", "optimizer": SETTINGS["optimizer"],
                     "outputSelection": {"*": {"*": ["evm.bytecode.object"]}}}},
        FIXTURES, directory / "compiled-solc", solc=SOLC)["contracts"]["Model.yul"].values())
    if len(compiled) != 1:
        raise HarnessError(f"{contract}: expected exactly one compiled model object")
    return {"driver": driver, "helpers": [], "runtimes": [],
            "sourceCode": "0x" + codes[0]["bytecode"]["object"],
            "compiledCode": "0x" + compiled[0]["evm"]["bytecode"]["object"],
            "mutantCode": "0x" + codes[1]["bytecode"]["object"]}


def check(output, name, entry, contract, roots, plan, verify, mutant, setup=routes.Setup()):
    """Replay `plan(builder, target)`'s transactions on routes A/B/C of `contract`.

    `verify(rows, calls)` gets route A's observations and raises `HarnessError` for a run that
    never reached the shapes it claims to exercise. `mutant` is the negative control's
    `(site, replacement)` source edit, which must make route A diverge."""
    directory = output / name
    directory.mkdir()
    built = build(directory, entry, contract, roots, mutant)
    target = address(0)
    builder = routes.Plan(target, 0, True)
    plan(builder, target)
    calls = builder.calls
    if not calls:
        raise HarnessError(f"{name}: empty transaction plan")
    write_json(directory / "transactions.json", calls)
    result, reduced = routes.replay_triple(directory, "aligned", calls, built, target, [], setup, 30)
    if reduced is not None:
        write_json(directory / "reduced.json", reduced)
    else:
        verify(result["observations"]["source"], calls)
    control, _ = routes.replay_pair(directory, "negative", calls,
                                    (built["sourceCode"], built["mutantCode"]), [], setup, 0)
    if not control["divergences"]:
        raise HarnessError(f"{name}: the negative control does not diverge")
    report = {"fixture": name, "cases": len(calls), "divergences": result["divergences"]}
    write_json(directory / "results.json", report)
    print(name, report["cases"], "cases", len(report["divergences"]), "divergences", flush=True)
    return report


def check_rejections(output, tag, entry, contract, cases):
    """Require source-located `[solidity-import:unsupported]` rejection for each `(sig, reason)`."""
    reports = []
    for signature, reason in cases:
        name = signature[:signature.index("(")]
        path = output / f"reject-{tag}-{name}.lean"
        path.write_text("import Compiler.SolidityImport.Import\n"
                        f'solidity_import rejected from "Contracts/SolidityImportSmoke" entry "{entry}"\n'
                        f"  {PROFILE}\n  contract {contract}\n  function {signature}\n")
        proc = run_bounded(["lake", "env", "lean", str(path)], cwd=ROOT, timeout=180)
        log = proc.stdout + proc.stderr
        path.with_suffix(".log").write_text(log)
        if proc.returncode == 0 or "[solidity-import:unsupported]" not in log or reason not in log:
            raise HarnessError(f"missing explicit legacy rejection for {contract}.{signature}: {log}")
        reports.append({"contract": contract, "function": signature, "reason": reason})
    write_json(output / f"rejections-{tag}.json", reports)
    return reports
