"""Solidity 0.7.6 scalar conditional admission and runtime mutations."""
import argparse, json, os, subprocess, sys, tempfile
from pathlib import Path
from solidity_differential.engine import MUTANT_BUILD_TIMEOUT, HarnessError, command, write_json
from solidity_differential.mutations import release, snapshot

LEGACY, IMPORT = "Compiler/SolidityImport/Legacy.lean", "Compiler/SolidityImport/Import.lean"
MUTANTS = {
    "import-legacy-conditional-type-guard": (LEGACY,
        "        unless isLegacyScalarType ty do",
        "        unless true do", "admission", "tupleCond"),
    "import-legacy-conditional-branch": (IMPORT,
        "  let ite := Stmt.ite cond.expr thenB.toList elseB.toList\n"
        "  pure { pre := cond.pre.push (.letVar dest (.literal 0)) |>.push ite, expr := .localVar dest }",
        "  let ite := Stmt.ite cond.expr elseB.toList thenB.toList\n"
        "  pure { pre := cond.pre.push (.letVar dest (.literal 0)) |>.push ite, expr := .localVar dest }",
        "runtime", None),
    "import-legacy-conditional-eager-arm": (IMPORT,
        "  let thenB := yes.pre.push (.assignVar dest yes.expr)\n"
        "  let elseB := no.pre.push (.assignVar dest no.expr)\n"
        "  let ite := Stmt.ite cond.expr thenB.toList elseB.toList\n"
        "  pure { pre := cond.pre.push (.letVar dest (.literal 0)) |>.push ite, expr := .localVar dest }",
        "  let thenB := #[Stmt.assignVar dest yes.expr]\n"
        "  let elseB := no.pre.push (.assignVar dest no.expr)\n"
        "  let ite := Stmt.ite cond.expr thenB.toList elseB.toList\n"
        "  pure { pre := (cond.pre ++ yes.pre).push (.letVar dest (.literal 0)) |>.push ite, expr := .localVar dest }",
        "runtime", None),
    "import-legacy-conditional-widen-clean": (IMPORT,
        '    if ty.startsWith "uint" || (signedBitsOf ty).isSome || (fixedBytesWidth? ty).isSome ||\n'
        '        ty == "address" || ty == "address payable" || ty.startsWith "contract " then\n'
        "      convert ty (← mType node) raw node\n    else pure raw",
        "    pure raw", "runtime", None),
}

def _run(directory, argv, out):
    env = {**os.environ, "PYTHONPATH": str(directory / "scripts") + os.pathsep + os.environ.get("PYTHONPATH", "")}
    proc = subprocess.run(argv, cwd=directory, env=env, text=True, capture_output=True, timeout=MUTANT_BUILD_TIMEOUT)
    out.with_suffix(".log").write_text(proc.stdout + proc.stderr)
    return proc.returncode, proc.stdout + proc.stderr

def mutation_campaign(output, selected=None):
    for name in selected or MUTANTS:
        rel, before, _, _, _ = MUTANTS[name]
        if (Path.cwd() / rel).read_text().count(before) != 1:
            raise HarnessError(f"{name}: nonunique anchor in {rel}")
    output = Path(output).resolve(); output.mkdir(parents=True, exist_ok=True)
    reports = []
    for name in selected or MUTANTS:
        rel, before, after, kind, case = MUTANTS[name]
        d = output / name
        snapshot(d)
        try:
            rt = lambda o: [sys.executable, str(d / "scripts/solidity_import_differential.py"), "--config",
                            str(d / "Contracts/SolidityImportSmoke/differential-legacy-conditionals.json"), "--output", str(o), "--cases", "0"]
            rj = lambda o: [sys.executable, "-m", "solidity_differential.check_legacy_conditionals", "--only-rejection", case, "--output", str(o)]
            if kind == "runtime":
                code, _ = _run(d, rt(d / ".lake/baseline"), d / ".lake/baseline")
                rep = json.loads((d / ".lake/baseline/results.json").read_text()) if (d / ".lake/baseline/results.json").exists() else {}
                if code != 0 or rep.get("divergences") != [] or rep.get("cases", 0) <= 0:
                    raise HarnessError(f"{name}: positive control failed (exit {code})")
            else:
                code, log = _run(d, rj(d / ".lake/base-rej"), d / ".lake/base-rej")
                if code != 0:
                    raise HarnessError(f"{name}: unmodified rejection failed: {log[-2000:]}")
            src = d / rel; src.write_text(src.read_text().replace(before, after, 1))
            if kind == "runtime":
                code, _ = _run(d, rt(d / ".lake/mutated"), d / ".lake/mutated")
                rep = json.loads((d / ".lake/mutated/results.json").read_text()) if (d / ".lake/mutated/results.json").exists() else {}
                if code != 1 or not rep.get("divergences"):
                    raise HarnessError(f"{name}: mutation not detected (exit {code})")
                entry = {"kind": "runtime-divergence", "divergences": len(rep["divergences"])}
            else:
                command(["lake", "build", "Compiler.SolidityImport.Import"], cwd=d, timeout=MUTANT_BUILD_TIMEOUT, log=d / "build.log")
                code, log = _run(d, rj(d / ".lake/mut-rej"), d / ".lake/mut-rej")
                if code == 0 or f"{case}: expected exact located rejection" not in log or "exit 0" not in log:
                    raise HarnessError(f"{name}: guard removal did not admit {case}: {log[-2000:]}")
                entry = {"kind": "unsupported-admission", "case": case}
        finally:
            release(d)
        reports.append({"mutant": name, "status": "detected", "detected": True, "baselinePassed": True, "path": rel, **entry})
        write_json(output / "mutation-results.json", reports)
        print(f"{name}: detected", flush=True)
    return {"mutants": reports, "divergences": []}

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--only"); p.add_argument("--output", type=Path)
    args = p.parse_args()
    if args.only and args.only not in MUTANTS:
        raise HarnessError(f"no mutants matched --only {args.only}")
    out = args.output.resolve() if args.output else Path(tempfile.mkdtemp(prefix="legacy-conditional-mutations-", dir=".lake")).resolve()
    res = mutation_campaign(out, [args.only] if args.only else None)
    write_json(out / "complete.json", {"exit": 0, "selected": [args.only] if args.only else list(MUTANTS), "results": res["mutants"]})

if __name__ == "__main__":
    raise SystemExit(main())
