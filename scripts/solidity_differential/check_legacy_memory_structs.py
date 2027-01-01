"""A/B/C differential and rejection checks for 0.7.6 flat scalar memory structs."""
import hashlib, json, re, sys
from pathlib import Path
from . import legacy_sequence
from .cases import keccak
from .engine import ROOT, HarnessError, execute, parse_evm, prepare, run_bounded, write_json

USING = legacy_sequence.PROFILE.removeprefix("using ")
V1, V2, ALL1 = "LegacyMemoryStructs", "LegacyMemoryStructsV2", (1 << 256) - 1
def _err(msg):
    e = msg.encode()
    return "0x" + (keccak(b"Error(string)")[:4] + (32).to_bytes(32, "big") + len(e).to_bytes(32, "big") + e.ljust(32, b"\0")).hex()
def _run_root(out, tag, ct, fn, params, build_cases):
    d, cfg = (out / tag, out / f"{tag}.json") if tag else (out, out.with_suffix(".json"))
    write_json(cfg, {"project": str(ROOT / "Contracts/SolidityImportSmoke"), "entry": f"{ct}.sol", "contract": ct, "function": fn, "param_types": params, "variables": {"seed": 8}, "solc": legacy_sequence.LEGACY_SOLC, "settings": legacy_sequence.SETTINGS})
    _, _, _, layout, _ = prepare(cfg, d)
    sel, cases, expected = keccak(f"{fn}({','.join(params)})".encode())[:4], [], []
    for cid, args, store, status, data in build_cases({i["label"]: int(i["slot"]) for i in layout["storage"]}):
        payload, obs = b"".join(a.to_bytes(32, "big") for a in args), sorted(store)
        cases.append({"id": cid, "args": list(map(str, args)), "timestamp": "0", "storage": [[str(k), str(store[k])] for k in obs], "observe": list(map(str, obs)), "storageCount": len(obs), "observeCount": len(obs), "sourceCalldata": "0x" + (sel + payload).hex(), "compiledCalldata": "0x12345678" + payload.hex()})
        expected.append((status, "0x" + "".join(f"{w:064x}" for w in data) if isinstance(data, list) else data))
    manifest = json.loads((d / "manifest.json").read_text())
    manifest["casesSha256"] = hashlib.sha256(json.dumps(cases, sort_keys=True).encode()).hexdigest()
    write_json(d / "manifest.json", manifest)
    res = execute(d, cases)
    got = [(r["status"], r["data"]) for r in parse_evm(d / "out/source.txt", cases)]
    if res["divergences"] or got != expected: raise HarnessError(f"{tag}: mismatch got={got} expected={expected} div={len(res['divergences'])}")
    print(f"memory-structs {tag}: {len(cases)} cases 0 divergences", flush=True)
def _lean(path, src):
    path.write_text(src); proc = run_bounded(["lake", "env", "lean", str(path)], cwd=ROOT, timeout=180)
    log = proc.stdout + proc.stderr; path.with_suffix(".log").write_text(log); return proc.returncode, log
def run(output):
    out = output / "memory-structs"; out.mkdir()
    a1, a2, dig, al, wide = (1 << 156) + 0xa1, (2 << 156) + 0xb2, int("1234" * 16, 16), (1 << 247) + 5, (1 << 255) + 9
    rec_p = ["uint8", "address", "address", "bool", "bytes32"]
    for ct, sfx, strict in ((V1, "v1", False), (V2, "v2", True)):
        for fn in ("positional", "named"):
            _run_root(out, f"{fn}-{sfx}", ct, fn, rec_p, lambda _, st=strict: [
                ("ok", [0x5a, a1, a2, 1, dig], {}, "ok", [0x5a, a1, a2, 1, dig]),
                ("zero", [0, 0, 0, 0, 0], {}, "ok", [0, 0, 0, 0, 0]),
                ("d-u8", [0x35a, a1, a2, 1, dig], {}, "revert" if st else "ok", "0x" if st else [0x5a, a1, a2, 1, dig]),
                ("d-addr", [0x5a, (1 << 160) + a1, a2, 1, dig], {}, "revert" if st else "ok", "0x" if st else [0x5a, a1, a2, 1, dig]),
                ("d-pay", [0x5a, a1, (1 << 200) + a2, 1, dig], {}, "revert" if st else "ok", "0x" if st else [0x5a, a1, a2, 1, dig]),
                ("d-bool", [0x5a, a1, a2, 2, dig], {}, "revert" if st else "ok", "0x" if st else [0x5a, a1, a2, 1, dig]),
                ("short", [0x5a, a1], {}, "revert", "0x")])
    for tag, fn, ps, rows in (
        ("widths", "widths", ["uint16", "uint24", "uint128", "uint248", "uint256"], [("dirty", [(1 << 20) + 0x1234, (1 << 30) + 0xabcdef, (1 << 140) + 0xdead, (1 << 250) + al, wide], {}, "ok", [0x1234, 0xabcdef, 0xdead, al, wide])]),
        ("captured", "captured", ["uint8", "address", "bool", "bytes32"], [("ok", [0x77, (1 << 160) + a1, 5, dig], {}, "ok", [0x77, a1, a1, 1, dig])]),
        ("defaults", "defaults", [], [("zero", [], {}, "ok", [0] * 6)]),
        ("ops", "opsAndDirect", ["uint8", "bool", "bytes32"], [("t255", [255, 2, dig], {}, "ok", [0, 0, ALL1 ^ dig, (255 + 1 + 255) & 0xff]), ("f0", [0, 0, 0], {}, "ok", [255, 1, ALL1, 3])]),
        ("updates", "updateFields", ["uint8", "uint8", "bool"], [("wrap-t", [255, 5, 1], {}, "ok", [0, ((254 << 4) & 0xff) | 1, 16, 0]), ("wrap-f", [1, 250, 0], {}, "ok", [2, 1, (250 + 11) & 0xff, 2])]),
        ("helper-updates", "helperUpdates", ["uint8"], [("a255", [255], {}, "ok", [0, 22, 22, 23, 23]), ("a1", [1], {}, "ok", [2, 22, 22, 23, 23])]),
        ("helper-value-snap", "helperValueSnap", ["uint8", "uint8"], [("ok", [3, 7], {}, "ok", [3, 9, 15, 7, 12]), ("dirty", [259, 263], {}, "ok", [3, 9, 15, 7, 12])]),
        ("helper-returns", "helperReturns", ["uint8"], [("a0", [0], {}, "ok", [0, 8, 5, 6, 7]), ("a5", [5], {}, "ok", [5, 4, 5, 6, 12])]),
        ("inherited", "inheritedMem", ["uint16"], [("dirty", [(1 << 20) + 0x4321], {}, "ok", [0x4321])]),
        ("side-pos", "sidePos", ["uint8"], [("k255", [255], {}, "ok", [255, 255, 0]), ("k4", [4], {}, "ok", [4, 4, 5])]),
        ("ordPos", "ordPos", [], [("revA", [], {}, "revert", _err("A"))]),
        ("ordNam", "ordNam", [], [("revA", [], {}, "revert", _err("A"))]),
        ("hash-mem", "hashMem", ["uint8", "uint8"], [("wrap", [255, 7], {}, "ok", [int.from_bytes(keccak((0).to_bytes(32, "big") + (7).to_bytes(32, "big")), "big")])]),
    ):
        _run_root(out, tag, V1, fn, ps, lambda _, r=rows: r)
    _run_root(out, "scopes-view", V1, "scopesAndView", ["address"], lambda s: [("ok", [(1 << 160) + a1], {s["storedTag"]: 9, int.from_bytes(keccak(a1.to_bytes(32, "big") + s["storedBalances"].to_bytes(32, "big")), "big"): wide}, "ok", [18, 1, 110, 56, wide])])
    def _state_plan(p, _target):
        p.raw("record", legacy_sequence.routes.selector("record(uint8,bool)") + (256 + 254).to_bytes(32, "big") + (1).to_bytes(32, "big"))
        p.add("record(uint8,bool)", ["uint8", "bool"], [4, True]); p.add("record(uint8,bool)", ["uint8", "bool"], [9, False])
        p.add("record(uint8,bool)", ["uint8", "bool"], [1, True], value=1); p.add("creditFromStored(uint8)", ["uint8"], [254]); p.add("state()")
    def _state_check(rows, calls):
        w, tgt = lambda *vs: "0x" + "".join(v.to_bytes(32, "big").hex() for v in vs), int(calls[0]["target"], 16)
        got = [(c["function"], r["status"], r["data"], len(r["events"])) for c, r in zip(calls, rows)]
        if got != [("record", "ok", w(tgt, 0, 0), 2), ("record", "ok", w(tgt, 6, 6), 2), ("record", "revert", _err("rb"), 0), ("record", "revert", "0x", 0), ("creditFromStored", "ok", w(1), 0), ("state", "ok", w(6, 16, 13), 0)]:
            raise HarnessError(f"memory-structs-state unexpected: {got}")
    tgt_addr = legacy_sequence.address(0)
    state_setup = legacy_sequence.routes.Setup(storage=((tgt_addr, "0x" + f"{3:064x}", "0x" + f"{(((1 << 88) - 1) << 168) | (3 << 160) | int(tgt_addr, 16):064x}"),))
    if legacy_sequence.check(out, "state", f"{V1}.sol", "LegacyMemoryStructsState", ("record(uint8,bool)", "creditFromStored(uint8)", "state()"), _state_plan, _state_check, ("uint8 b = step(e);", "uint8 b = step(e) + 1;"), setup=state_setup)["divergences"]:
        raise HarnessError("memory-structs-state diverged")
    admitted = ("positional(uint8,address,address,bool,bytes32)", "named(uint8,address,address,bool,bytes32)", "widths(uint16,uint24,uint128,uint248,uint256)", "captured(uint8,address,bool,bytes32)",
                "defaults()", "opsAndDirect(uint8,bool,bytes32)", "updateFields(uint8,uint8,bool)", "helperUpdates(uint8)", "helperValueSnap(uint8,uint8)", "helperReturns(uint8)", "scopesAndView(address)", "inheritedMem(uint16)", "sidePos(uint8)", "ordPos()", "ordNam()", "hashMem(uint8,uint8)")
    for label, entry, hdr, fns, tail in (
        ("Combined.lean", f"{V1}.sol", USING, admitted, "#guard t.report.functions.all (fun f => f.denoteCovered && f.unsupported.isEmpty)\nexample : Compiler.CompilationModel.SolidityImport.modelImportCovered t.model = true := t.covered\nexample : t.model.functions.length = 16 := rfl\n"),
        ("Survey.lean", f"{V1}.sol", f"{USING[:-1]}, collectUnsupported := true }}", ("defaults()", "rejectPeer()", "rejectCtorDiv(uint256, uint256)"), '#guard t.report.functions.map (fun f => (f.function, f.denoteCovered)) == [("defaults", true), ("rejectPeer", false), ("rejectCtorDiv", false)]\n'),
    ):
        rc, log = _lean(out / label, f'import Compiler.SolidityImport.Import\nsolidity_import t from "Contracts/SolidityImportSmoke" entry "{entry}"\n  using {hdr}\n  contract {V1}\n' + "".join(f"  function {f}\n" for f in fns) + tail)
        if rc: raise HarnessError(f"{label} failed:\n{log}")
    s_rej = ("rejectPeer()", "rejectShadowed()", "rejectString()", "rejectBytes()", "rejectDynArr()", "rejectFixArr()", "rejectNested()",
             "rejectMemDynArr()", "rejectMemFixArr()", "rejectRebind()", "rejectStorageCopy()", "rejectStorageCopyArg()", "rejectStorageLocal()", "rejectStorageParam()", "rejectMapStorage()", "rejectStorFieldWrite()")
    v2_rej = ("rejectExtMemParam(Single)", "rejectPubMemParam(Single)", "rejectExtCdParam(Single)", "rejectExtMemRet()", "rejectPubMemRet()", "rejectExtTupRet()", "rejectEventStruct()", "rejectEventStructIdx()")
    rejects = [(V1, s, "does not support type struct") for s in s_rej] + [(V2, s, "does not support type struct") for s in v2_rej] + [
        (V1, "rejectDelete()", "memory struct delete is outside"), (V1, "rejectDeleteField()", "memory struct delete is outside"),
        (V1, "rejectTupRebind()", "whole-struct memory assignment is outside"), (V1, "rejectAlias()", "struct local initializer must be"),
        (V1, "rejectTupAlias()", "memory struct local aliasing is outside"), (V1, "rejectRetAlias()", "returning a memory struct parameter"),
        (V1, "rejectNamedSide(uint8)", "stateful or assignment argument"), (V1, "rejectCtorDiv(uint256, uint256)", "legacy exceptional halt is not modeled"),
        (V1, "rejectModParam()", "unsupported modifier parameter type"), (V1, "rejectAsmMload(uint8)", "unsupported Yul builtin mload")]
    for i, (ct, sig, needle) in enumerate(rejects):
        rc, log = _lean(out / f"rej-{i}.lean", f'import Compiler.SolidityImport.Import\nsolidity_import bad from "Contracts/SolidityImportSmoke" entry "{ct}.sol"\n  using {USING}\n  contract {ct}\n  function {sig}\n')
        if rc == 0 or "[solidity-import:unsupported]" not in log or needle not in log or not re.search(rf"{re.escape(ct)}\.sol:\d+:\d+:", log):
            raise HarnessError(f"rejection {ct}.{sig} missing located {needle!r}:\n{log}")
    print(f"memory-structs rejections: {len(rejects)}/{len(rejects)} located", flush=True)
if __name__ == "__main__":
    _run_root(Path(sys.argv[1]), "", V1, "helperValueSnap", ["uint8", "uint8"], lambda _: [("ok", [3, 7], {}, "ok", [3, 9, 15, 7, 12]), ("dirty", [259, 263], {}, "ok", [3, 9, 15, 7, 12])])
