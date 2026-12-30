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
def _run_root(out, tag, ct, fn, params, build_cases, solc=legacy_sequence.LEGACY_SOLC, settings=legacy_sequence.SETTINGS, proj=ROOT / "Contracts/SolidityImportSmoke"):
    d, cfg = (out / tag, out / f"{tag}.json") if tag else (out, out.with_suffix(".json"))
    spec = {"project": str(Path(proj).resolve()), "entry": f"{ct}.sol", "contract": ct, "function": fn, "param_types": params, "variables": {"seed": 8}, "settings": settings}
    if solc: spec["solc"] = solc
    write_json(cfg, spec)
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
        ("helper-value-snap", "helperValueSnap", ["uint8", "uint8"], [("ok", [3, 7], {}, "ok", [3, 9, 15, 12, 7, 13]), ("dirty", [259, 263], {}, "ok", [3, 9, 15, 12, 7, 13])]),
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
        p.add("record(uint8,bool)", ["uint8", "bool"], [1, True], value=1); p.add("creditFromStored(uint8)", ["uint8"], [254]); p.add("mapKeyId(uint8)", ["uint8"], [4]); p.add("state()")
        p.raw("writeStoredFromMem", legacy_sequence.routes.selector("writeStoredFromMem(uint8)") + (256 + 0x42).to_bytes(32, "big"))
    def _state_check(rows, calls):
        w, tgt = lambda *vs: "0x" + "".join(v.to_bytes(32, "big").hex() for v in vs), int(calls[0]["target"], 16)
        got = [(c["function"], r["status"], r["data"], len(r["events"])) for c, r in zip(calls, rows)]
        if got != [("record", "ok", w(tgt, 0, 0), 2), ("record", "ok", w(tgt, 6, 6), 2), ("record", "revert", _err("rb"), 0), ("record", "revert", "0x", 0), ("creditFromStored", "ok", w(1), 0), ("mapKeyId", "ok", w(1), 0), ("state", "ok", w(6, 16, 13), 0), ("writeStoredFromMem", "ok", w(0x42), 0)]:
            raise HarnessError(f"memory-structs-state unexpected: {got}")
        st = {s: int(v, 16) for _, s, v in rows[-1]["storage"]}
        if st.get("0x" + f"{3:064x}") != (((1 << 88) - 1) << 168) | (0x42 << 160) | tgt:
            raise HarnessError(f"memory-structs-state slot 3 mismatch: {st}")
    tgt_addr = legacy_sequence.address(0)
    state_setup = legacy_sequence.routes.Setup(storage=((tgt_addr, "0x" + f"{3:064x}", "0x" + f"{(((1 << 88) - 1) << 168) | (3 << 160) | int(tgt_addr, 16):064x}"),))
    if legacy_sequence.check(out, "state", f"{V1}.sol", "LegacyMemoryStructsState", ("record(uint8,bool)", "creditFromStored(uint8)", "mapKeyId(uint8)", "writeStoredFromMem(uint8)", "state()"), _state_plan, _state_check, ("uint8 b = step(e);", "uint8 b = step(e) + 1;"), setup=state_setup)["divergences"]:
        raise HarnessError("memory-structs-state diverged")
    _check_0834_snap(out)
    admitted = ("positional(uint8,address,address,bool,bytes32)", "named(uint8,address,address,bool,bytes32)", "widths(uint16,uint24,uint128,uint248,uint256)", "captured(uint8,address,bool,bytes32)",
                "defaults()", "opsAndDirect(uint8,bool,bytes32)", "updateFields(uint8,uint8,bool)", "helperUpdates(uint8)", "helperValueSnap(uint8,uint8)", "helperReturns(uint8)", "scopesAndView(address)", "inheritedMem(uint16)", "sidePos(uint8)", "ordPos()", "ordNam()", "hashMem(uint8,uint8)")
    for label, entry, hdr, fns, tail in (
        ("Combined.lean", f"{V1}.sol", USING, admitted, "#guard t.report.functions.all (fun f => f.denoteCovered && f.unsupported.isEmpty)\nexample : Compiler.CompilationModel.SolidityImport.modelImportCovered t.model = true := t.covered\nexample : t.model.functions.length = 16 := rfl\n"),
        ("Survey.lean", f"{V1}.sol", f"{USING[:-1]}, collectUnsupported := true }}", ("defaults()", "rejectPeer()", "rejectCtorDiv(uint256, uint256)"), '#guard t.report.functions.map (fun f => (f.function, f.denoteCovered)) == [("defaults", true), ("rejectPeer", false), ("rejectCtorDiv", false)]\n'),
    ):
        rc, log = _lean(out / label, f'import Compiler.SolidityImport.Import\nsolidity_import t from "Contracts/SolidityImportSmoke" entry "{entry}"\n  using {hdr}\n  contract {V1}\n' + "".join(f"  function {f}\n" for f in fns) + tail)
        if rc: raise HarnessError(f"{label} failed:\n{log}")
    s_rej = ("rejectPeer()", "rejectShadowed()", "rejectString()", "rejectBytes()", "rejectDynArr()", "rejectFixArr()", "rejectNested()",
             "rejectMemDynArr()", "rejectMemFixArr()", "rejectRebind()", "rejectStorageCopy()", "rejectStorageCopyArg()", "rejectStorageLocal()", "rejectStorageParam()", "rejectMapStorage()", "rejectStorWholeWrite()", "rejectStorTupleWrite()")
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
SNAP_0834 = """// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;
library L { struct P { uint8 x; uint8 y; } function gx(P memory p) internal pure returns (uint8) { return p.x; } function att(uint8 v, P memory p) internal pure returns (uint8) { p.x = 13; return v; } function rec(P memory p, uint8 v) internal pure returns (uint8) { p.x = 14; return v; } }
abstract contract Sup0 { struct T { uint256 x; uint256 y; } function pick(T memory t, uint256 v) internal pure virtual returns (uint256) { t; return v; }
  function sup(L.P memory p, uint8 v) internal pure virtual returns (uint8) { p; return v; } }
abstract contract Sup1 is Sup0 { function sup(L.P memory p, uint8 v) internal pure virtual override returns (uint8) { p.x = 21; return v; } }
contract Snap0834 is Sup1 {
  function same(T memory t, uint256 v) internal pure returns (uint256) { t; return v; }
  function sup(L.P memory p, uint8) internal pure override returns (uint8) { return super.sup(p, p.x); }
  function snapSuper(uint8 a, uint8 b) external pure returns (uint8, uint8) { L.P memory r = L.P(a, b); uint8 s = sup(r, b); return (s, r.x); }
  modifier nop() { _; } modifier arg(uint8 v) { require(v != 99); _; }
  function sameMod(T memory t, uint256 v) internal pure nop returns (uint256) { t; return v; }
  function put(L.P memory p, uint8 v) internal pure returns (uint8) { p.x = v; return v; }
  function modArg(L.P memory p, uint8 v) internal pure arg(put(p, 23)) returns (uint8) { p; return v; }
  function snapMod(uint8 a, uint8 b) external pure returns (uint8, uint8) { L.P memory r = L.P(a, b); uint8 s = modArg(r, r.x); return (s, r.x); }
  function keySame(uint8 x) external returns (uint256) { uint256 k = uint256(x) + 1; T memory t = T(k, 3); mm[same(t, t.x)][6]++; mm[super.pick(t, t.x)][6]++; mm[sameMod(t, t.x)][6]++; function(T memory, uint256) internal pure returns (uint256) fp = same; mm[fp(t, t.x)][6]++; return mm[k][6]; }
  using L for L.P; using L for uint8; struct S { uint256 a; } uint256 private seq; mapping(uint256 => uint256) private mp; mapping(uint256 => mapping(uint256 => uint256)) private mm; mapping(uint256 => S) private ms;
  function id(uint256 a) internal pure returns (uint256) { return a; } function next(uint256 d) internal returns (uint256) { seq += d; return seq; }
  function setK(L.P memory p, uint8 v) internal pure returns (uint8) { p.x = 9; return v; } function keepS(uint8 v, L.P memory p) internal pure returns (uint8) { p.x = 12; return v; }
  function sw(L.P memory p, uint8 a, uint8 b) internal pure returns (uint8, uint8) { p.x = b; p.y = a; return (p.x, p.y); }
  function snap(uint8 a, uint8 b) external pure returns (uint8, uint8, uint8, uint8, uint8, uint8, uint8) { L.P memory r = L.P(a, b); uint8 r1 = setK(r, r.x); uint8 r2 = keepS(r.x, r); r.x = 15; uint8 r3 = keepS(r.gx(), r); uint8 r4 = r.x.att(r); uint8 r5 = r.rec(r.x); (uint8 sx, uint8 sy) = sw(r, r.x, r.y); return (r1, r2, r3, r4, r5, sx, sy); }
  function keyInc(uint8 x) external returns (uint256) { uint256 k = uint256(x) + 1; mm[id(k)][5]++; return mm[k][5]; }
  function keyWrites(uint8 x) external returns (uint256, uint256, uint256, uint256) { uint256 k = uint256(x) + 1; mm[id(k)][5]++; ms[id(k)].a = next(1); ms[id(k)].a += next(1); mp[id(k)] += next(1); mm[id(k)][2] += next(1); return (mm[k][5], ms[k].a, mp[k], mm[k][2]); }
}"""
def _check_0834_snap(out, keys=True):
    src = (out / "src0834").resolve(); src.mkdir(parents=True, exist_ok=True); (src / "Snap0834.sol").write_text(SNAP_0834)
    for tag, cfg in (("viair", {}), ("legacy", {"viaIR": False})):
        _run_root(out, f"snap-0834-{tag}", "Snap0834", "snap", ["uint8", "uint8"], lambda _: [("ok", [3, 7], {}, "ok", [3, 9, 15, 12, 13, 7, 14])], solc=None, settings=cfg, proj=src)
        for fn, last in (("snapSuper", 21), ("snapMod", 23)):
            _run_root(out, f"{fn}-0834-{tag}", "Snap0834", fn, ["uint8", "uint8"], lambda _, w=last: [("ok", [3, 7], {}, "ok", [3, w])], solc=None, settings=cfg, proj=src)
    if not keys: return
    for tag, via, fns, calls_fn, want in (("viair", True, ("keyInc(uint8)", "keyWrites(uint8)", "keySame(uint8)"), lambda p: (p.add("keyInc(uint8)", ["uint8"], [4]), p.add("keyWrites(uint8)", ["uint8"], [4]), p.add("keySame(uint8)", ["uint8"], [4])), ([1], [2, 3, 3, 4], [4])), ("legacy", False, ("keyInc(uint8)", "keySame(uint8)"), lambda p: (p.add("keyInc(uint8)", ["uint8"], [4]), p.add("keySame(uint8)", ["uint8"], [4])), ([1], [4]))):
        d = out / f"keys-0834-{tag}"; d.mkdir(); drv = d / "Driver.lean"; prof = f'using {{ evmVersion := "osaka", viaIR := {str(via).lower()}, optimizerRuns := some 466, bytecodeHash := "none" }}'
        drv.write_text(legacy_sequence.driver_text("Snap0834.sol", "Snap0834", fns).replace(str(legacy_sequence.FIXTURES), str(src)).replace(legacy_sequence.PROFILE, prof))
        ev = legacy_sequence.solc_compile({"language": "Solidity", "sources": {"Snap0834.sol": {"content": SNAP_0834}}, "settings": {"evmVersion": "osaka", "viaIR": via, "optimizer": {"enabled": True, "runs": 466}, "metadata": {"bytecodeHash": "none"}, "outputSelection": {"*": {"*": ["evm.bytecode.object", "evm.methodIdentifiers"]}}}}, src, d / "solc", solc=legacy_sequence.SOLC)["contracts"]["Snap0834.sol"]["Snap0834"]["evm"]
        write_json(d / "selectors.json", [int(ev["methodIdentifiers"][r], 16) for r in fns])
        legacy_sequence.command(["lake", "env", "lean", "--run", drv, "compile", d / "selectors.json", d / "model.yul"], timeout=600, log=d / "compile.log")
        comp = list(legacy_sequence.solc_compile({"language": "Yul", "sources": {"M.yul": {"content": (d / "model.yul").read_text()}}, "settings": {"evmVersion": "osaka", "optimizer": {"enabled": True, "runs": 466}, "outputSelection": {"*": {"*": ["evm.bytecode.object"]}}}}, src, d / "comp", solc=legacy_sequence.SOLC)["contracts"]["M.yul"].values())[0]["evm"]["bytecode"]["object"]
        tgt = legacy_sequence.address(0); pl = legacy_sequence.routes.Plan(tgt, 0, True); calls_fn(pl)
        res, _ = legacy_sequence.routes.replay_triple(d, "aligned", pl.calls, {"driver": drv, "helpers": [], "runtimes": [], "sourceCode": "0x" + ev["bytecode"]["object"], "compiledCode": "0x" + comp}, tgt, [], legacy_sequence.routes.Setup(), 30)
        got = [(r["status"], r["data"]) for r in res["observations"]["source"]]; exp = [("ok", "0x" + "".join(f"{w:064x}" for w in ws)) for ws in want]
        if res["divergences"] or got != exp: raise HarnessError(f"keys-0834-{tag}: got={got} exp={exp} div={res['divergences']}")
        print(f"memory-structs keys-0834-{tag}: {len(pl.calls)} cases 0 divergences", flush=True)
if __name__ == "__main__":
    out = Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True); divs = []; src = (out / "src0834").resolve(); src.mkdir(exist_ok=True); (src / "Snap0834.sol").write_text(SNAP_0834)
    for tag, ct, fn, sc, st, pr, rows in (("v076", V1, "helperValueSnap", legacy_sequence.LEGACY_SOLC, legacy_sequence.SETTINGS, ROOT / "Contracts/SolidityImportSmoke", [("ok", [3, 7], {}, "ok", [3, 9, 15, 12, 7, 13]), ("dirty", [259, 263], {}, "ok", [3, 9, 15, 12, 7, 13])]), ("viair", "Snap0834", "snap", None, {}, src, [("ok", [3, 7], {}, "ok", [3, 9, 15, 12, 13, 7, 14])]), ("legacy", "Snap0834", "snap", None, {"viaIR": False}, src, [("ok", [3, 7], {}, "ok", [3, 9, 15, 12, 13, 7, 14])]),
                                          ("super-viair", "Snap0834", "snapSuper", None, {}, src, [("ok", [3, 7], {}, "ok", [3, 21])]), ("super-legacy", "Snap0834", "snapSuper", None, {"viaIR": False}, src, [("ok", [3, 7], {}, "ok", [3, 21])]),
                                          ("mod-viair", "Snap0834", "snapMod", None, {}, src, [("ok", [3, 7], {}, "ok", [3, 23])]), ("mod-legacy", "Snap0834", "snapMod", None, {"viaIR": False}, src, [("ok", [3, 7], {}, "ok", [3, 23])])):
        try: _run_root(out, tag, ct, fn, ["uint8", "uint8"], lambda _, r=rows: r, solc=sc, settings=st, proj=pr)
        except HarnessError as e: divs.append(str(e))
    write_json(out / "results.json", {"cases": 8, "divergences": divs}); raise SystemExit(int(bool(divs)))
