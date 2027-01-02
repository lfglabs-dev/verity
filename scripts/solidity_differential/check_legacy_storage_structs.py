"""A/B/C differential and rejection checks for 0.7.6 storage struct member reads."""
import hashlib, json, re
from . import legacy_sequence
from .cases import keccak
from .engine import ROOT, HarnessError, execute, parse_evm, prepare, run_bounded, write_json

V1, V2, ALL1, NOISE = "LegacyStorageStructs", "LegacyStorageStructsV2", (1 << 256) - 1, int("a5" * 32, 16)
USING = legacy_sequence.PROFILE.removeprefix("using ")
_word = lambda *vs: "0x" + "".join(f"{v:064x}" for v in vs)
_pack = lambda fill, items: [fill := (fill & ~(((1 << b) - 1) << (o * 8))) | (v << (o * 8)) for o, b, v in items][-1]


def _mslot(base, *keys):
    for key in keys:
        base = int.from_bytes(keccak(key.to_bytes(32, "big") + base.to_bytes(32, "big")), "big")
    return base


def _run_root(out, tag, ct, fn, params, build_cases):
    d, cfg = out / tag, out / f"{tag}.json"
    write_json(cfg, {"project": str(ROOT / "Contracts/SolidityImportSmoke"), "entry": f"{ct}.sol", "contract": ct,
                     "function": fn, "param_types": params, "variables": {"seed": 8},
                     "solc": legacy_sequence.LEGACY_SOLC, "settings": legacy_sequence.SETTINGS})
    _, _, _, layout, _ = prepare(cfg, d)
    slots = {item["label"]: int(item["slot"]) for item in layout["storage"]}
    if slots["primary"] != 3:
        raise HarnessError(f"{tag}: expected primary at slot 3, got {slots['primary']}")
    sel = keccak(f"{fn}({','.join(params)})".encode())[:4]
    cases, expected = [], []
    for cid, args, store, ok, words in build_cases(slots):
        payload, obs = b"".join(a.to_bytes(32, "big") for a in args), sorted(store)
        cases.append({"id": cid, "args": list(map(str, args)), "timestamp": "0",
                      "storage": [[str(k), str(store[k])] for k in obs], "observe": list(map(str, obs)),
                      "storageCount": len(obs), "observeCount": len(obs),
                      "sourceCalldata": "0x" + (sel + payload).hex(), "compiledCalldata": "0x12345678" + payload.hex()})
        expected.append(("ok", _word(*words)) if ok else ("revert", "0x"))
    manifest = json.loads((d / "manifest.json").read_text())
    manifest["casesSha256"] = hashlib.sha256(json.dumps(cases, sort_keys=True).encode()).hexdigest()
    write_json(d / "manifest.json", manifest)
    res = execute(d, cases)
    got = [(r["status"], r["data"]) for r in parse_evm(d / "out/source.txt", cases)]
    if res["divergences"] or got != expected:
        raise HarnessError(f"{tag}: mismatch got={got} expected={expected} div={len(res['divergences'])}")
    print(f"storage-structs {tag}: {len(cases)} cases 0 divergences", flush=True)


def _lean(path, src):
    path.write_text(src)
    proc = run_bounded(["lake", "env", "lean", str(path)], cwd=ROOT, timeout=180)
    log = proc.stdout + proc.stderr
    path.with_suffix(".log").write_text(log)
    return proc.returncode, log


def _check_nonpayable(out):
    tgt, o1, o2 = legacy_sequence.address(0), int("aa" * 20, 16), int("bb" * 20, 16)
    setup = legacy_sequence.routes.Setup(storage=(
        (tgt, _word(0), _word(_pack(ALL1, [(0, 160, o1), (20, 16, 40), (22, 8, 0x02)]))),
        (tgt, _word(_mslot(1, int(tgt, 16))), _word(_pack(ALL1, [(0, 160, o2), (20, 16, 7), (22, 8, 0xff)]))),
        (tgt, _word(_mslot(1, o2)), _word(_pack(ALL1, [(0, 160, o1), (20, 16, 3), (22, 8, 0)]))),
        (tgt, _word(_mslot(2, o2)), _word(99))))
    def plan(p, _):
        for amt, fail, val in ((5, False, 0), (100, True, 0), (1, False, 1)):
            p.add("applyStruct(address,uint256,bool)", ["address", "uint256", "bool"], ["0x" + "bb" * 20, amt, fail], value=val)
        p.add("bumpAndClear()"); p.add("snapshot()")
    def verify(rows, _):
        cleared = {s: v for _, s, v in rows[3]["storage"]}.get(_word(_mslot(2, o2)))
        if ([(r["status"], len(r["events"])) for r in rows] != [("ok", 1), ("revert", 0), ("revert", 0), ("ok", 0), ("ok", 0)]
                or rows[0]["data"] != _word(45) or rows[0]["events"][0]["topics"][2] != _word(1)
                or cleared != _word(0) or rows[4]["data"] != _word(46, 10, 1)):
            raise HarnessError(f"storage-structs nonpayable mismatch: {rows}")
    if legacy_sequence.check(out, "nonpayable", f"{V1}.sol", "LegacyStorageStructNonpayable",
            ("applyStruct(address,uint256,bool)", "bumpAndClear()", "snapshot()"),
            plan, verify, ("uint256(hdr.counter)", "uint256(hdr.counter) + 1"), setup=setup)["divergences"]:
        raise HarnessError("storage-structs nonpayable diverged")


def run(output):
    out = output / "storage-structs"
    out.mkdir()
    a1, a2, dig, wide = (1 << 156) + 0xa1, (2 << 156) + 0xb2, int("1234" * 16, 16), (1 << 255) + 0x99
    hdr = _pack(ALL1, [(0, 160, a1), (20, 24, 0xabcdef), (23, 16, 0x4321), (25, 8, 0x7e), (26, 8, 0x02)])
    vw0 = _pack(ALL1, [(0, 8, 0x55), (1, 8, 0x80), (2, 160, a1), (22, 32, 0xdeadbeef)])
    vw3, vexp = _pack(NOISE, [(0, 160, a2), (20, 16, 0xbeef)]), [0x55, 1, a1, 0xdeadbeef, dig, wide, a2, 0xbeef]
    vslots = lambda b: {b: vw0, b + 1: dig, b + 2: wide, b + 3: vw3}
    alm, ex, sp, k, sm, gk, b2 = (1 << 247) + 5, (1 << 95) + 7, (1 << 103) + 9, 0x11, 7, int("ab" * 32, 16), 9
    roots = [
        ("packed", V1, "readPacked", [], lambda s: [
            ("zero", [], {0: 0, 1: 0, s["primary"]: 0, s["secondary"]: 0}, True, [0] * 7),
            ("dirty", [], {0: ALL1, 1: _pack(ALL1, [(0, 8, 0x33), (1, 8, 0xff)]), s["primary"]: hdr,
                s["secondary"]: _pack(NOISE, [(23, 16, 0x1111)])}, True, [a1, 0x4321, 0x7e, 1, 0x1111, 0x33, 1])]),
        *[(tag, V1, fn, [], lambda s: [("dirty", [], vslots(s["values"]), True, vexp), ("zero", [], {s["values"] + i: 0 for i in range(4)}, True, [0] * 8)]) for tag, fn in (("read-values", "readValues"), ("pub-values", "values"))],
        ("pub-single", V1, "single", [], lambda s: [("dirty", [], {s["single"]: _pack(ALL1, [(0, 8, 0x5a)])}, True, [0x5a]), ("zero", [], {s["single"]: 0}, True, [0])]),
        ("tight-opaque", V1, "readTightAndOpaque", [], lambda s: [("dirty", [], {
            s["tight"]: _pack(0, [(0, 248, alm), (31, 8, 0xee)]), s["tight"] + 1: _pack(0, [(0, 160, a1), (20, 96, ex)]),
            s["tight"] + 2: _pack(ALL1, [(0, 160, a2)]), s["tight"] + 3: _pack(ALL1, [(0, 104, sp)]),
            s["opaqueRec"]: _pack(ALL1, [(0, 8, 0x44)]), s["opaqueRec"] + 1: NOISE, s["opaqueRec"] + 2: ALL1,
            s["opaqueRec"] + 3: NOISE, s["opaqueRec"] + 4: wide, s["outer"]: _pack(ALL1, [(0, 8, 0x66)]), s["outer"] + 1: ALL1},
            True, [alm, 0xee, a1, ex, a2, sp, 0x44, wide, 0x66])]),
        ("bool-ops", V1, "readBoolOps", ["bool"], lambda s: [
            (f"b{i}", [x], {s["primary"]: _pack(NOISE, [(26, 8, f1)]), s["values"]: _pack(NOISE, [(1, 8, f2)]),
                _mslot(s["byFlag"], 0): 11, _mslot(s["byFlag"], 1): 22, _mslot(s["byFlag"], 2): 99, _mslot(s["byFlag"], 0xff): 88}, True, exp)
            for i, (f1, f2, x, exp) in enumerate([(0x02, 0x03, 2, [1, 0, 1, 1, 1, 22, 1]), (0x02, 0x00, 0, [1, 0, 0, 0, 0, 22, 1]),
                (0x00, 0xff, 1, [0, 1, 0, 0, 0, 11, 2]), (0xff, 0x01, ALL1, [1, 0, 1, 1, 1, 22, 1])])]),
        ("wrapping", V1, "readWrapping", ["uint8", "uint16"], lambda s: [(cid, args, {s["values"]: _pack(ALL1, [(0, 8, 250)]), s["primary"]: _pack(ALL1, [(23, 16, 3)])}, True, [4, 65534, 250]) for cid, args in (("clean", [10, 5]), ("dirty", [266, 65541]))]),
        ("grid", V1, "readGrid", ["bytes32", "uint16"], lambda s: [(cid, [gk, arg], {_mslot(s["grid"], gk, b2): hdr, s["values"]: _pack(ALL1, [(0, 8, 5)]), _mslot(s["byU256"], 5): _pack(ALL1, [(0, 8, 0x9c)])}, True, [0x4321, 1, 0x9c]) for cid, arg in (("ok", b2), ("dirty", 65536 + b2))]),
        ("helper", V1, "readViaHelper", ["address"], lambda s: [("ok", [k], {s["primary"]: hdr, **vslots(_mslot(s["byAddr"], k))}, True, [0x7e, a1])]),
        ("inherited", V1, "inheritedView", [], lambda s: [("ok", [], {1: _pack(ALL1, [(0, 8, 0x29)])}, True, [0x29])]),
    ]
    for strict, ct, sfx in ((False, V1, "v1"), (True, V2, "v2")):
        roots += [
            (f"mapped-{sfx}", ct, "readMapped", ["address", "uint8", "bool"], lambda s, st=strict: [
                (cid, args, {**vslots(_mslot(s["byAddr"], k)), _mslot(s["bySmall"], sm): vw0, _mslot(s["byFlag"], 1): _pack(NOISE, [(16, 128, 777)]),
                    _mslot(s["opaqueMap"], k) + 4: 888, _mslot(s["byAddr"], (1 << 160) + k): 0}, ok, [1, a2, 0xbeef, 0xdeadbeef, 777, 888])
                for cid, args, ok in (("ok", [k, sm, 1], True), ("d-addr", [(1 << 160) + k, sm, 1], not st), ("d-u8", [k, 256 + sm, 1], not st), ("d-bool", [k, sm, 2], not st), ("short", [k, sm], False))]),
            (f"byAddr-{sfx}", ct, "byAddr", ["address"], lambda s, st=strict: [("ok", [k], vslots(_mslot(s["byAddr"], k)), True, vexp), ("dirty", [(1 << 160) + k], vslots(_mslot(s["byAddr"], k)), not st, vexp), ("short", [], {}, False, [])]),
            (f"pub-grid-{sfx}", ct, "publicGrid", ["bytes32", "uint16"], lambda s, st=strict: [(cid, args, {_mslot(s["publicGrid"], gk, b2): _pack(0, [(0, 128, 33), (16, 128, 44)])}, ok, [33, 44]) for cid, args, ok in (("ok", [gk, b2], True), ("dirty", [gk, 65536 + b2], not st))]),
        ]
    for root in roots:
        _run_root(out, *root)
    admitted = ("readPacked()", "readValues()", "readTightAndOpaque()", "readBoolOps(bool)", "readWrapping(uint8, uint16)",
        "readMapped(address, uint8, bool)", "readGrid(bytes32, uint16)", "readViaHelper(address)", "inheritedView()",
        "values()", "single()", "byAddr(address)", "publicGrid(bytes32, uint16)")
    for name, body in (
        ("Combined.lean", f'import Compiler.SolidityImport.Import\nsolidity_import ok from "Contracts/SolidityImportSmoke" entry "{V1}.sol"\n  using {USING}\n  contract {V1}\n' + "".join(f"  function {f}\n" for f in admitted)
            + "#guard ok.report.functions.all (fun f => f.denoteCovered && f.unsupported.isEmpty)\nexample : Compiler.CompilationModel.SolidityImport.modelImportCovered ok.model = true := ok.covered\nexample : ok.model.functions.length = 13 := rfl\n"),
        ("Survey.lean", f'import Compiler.SolidityImport.Import\nsolidity_import sv from "Contracts/SolidityImportSmoke" entry "{V1}.sol"\n  using {USING[:-1]}, collectUnsupported := true }}\n  contract {V1}\n  function readPacked()\n  function rejectNested()\n  function rejectKeyDiv(uint256, uint256)\n'
            '#guard sv.report.functions.map (fun f => (f.function, f.denoteCovered)) == [("readPacked", true), ("rejectNested", false), ("rejectKeyDiv", false)]\n'),
    ):
        rc, log = _lean(out / name, body)
        if rc:
            raise HarnessError(f"storage-struct {name} failed:\n{log}")
    s_rej = ("rejectStorageLocal()", "rejectStorageParam()", "rejectMapStorageLocal(address)", "rejectMemoryCopy()",
        "rejectConstructor()", "rejectNested()", "rejectInnerMap(uint256)", "rejectDynArr()", "rejectFixArr()",
        "rejectThreeKey(uint256, uint256, uint256)", "rejectPeerMember()", "rejectPeerKey(LegacyStructPeer)",
        "withPeer()", "withFixed()", "byPeer(LegacyStructPeer)", "tri(uint256, uint256, uint256)",
        "rejectWrite(uint8)", "rejectWriteCompound(uint8)", "rejectWritePreInc()", "rejectWriteUnary()",
        "rejectWriteDeleteField()", "rejectWriteMapped(address, uint8)", "rejectWriteTuple(uint8)", "rejectDelete()", "rejectCopy()")
    rejects = [(f"{V1}.sol", V1, sig, "does not support type struct") for sig in s_rej] + [
        (f"{V1}.sol", V1, "rejectInnerDynLen()", "does not support type uint256[]"), (f"{V1}.sol", V1, "rejectInnerFixLen()", "does not support type uint256[2]"),
        (f"{V1}.sol", V1, "dynArr(uint256)", "does not support type"), (f"{V1}.sol", V1, "rejectKeyDiv(uint256, uint256)", "legacy exceptional halt is not modeled"),
        (f"{V1}.sol", "LegacyStorageStructShadowed", "rejectShadowed()", "shadowed storage declaration"),
        *[(f"{V2}.sol", V2, sig, "does not support type struct") for sig in ("outerV2()", "rejectMemoryParam(Single)", "rejectMemoryReturn()")],
    ]
    for i, (entry, ct, sig, needle) in enumerate(rejects):
        rc, log = _lean(out / f"rej-{i}.lean", f'import Compiler.SolidityImport.Import\nsolidity_import bad from "Contracts/SolidityImportSmoke" entry "{entry}"\n  using {USING}\n  contract {ct}\n  function {sig}\n')
        if rc == 0 or "[solidity-import:unsupported]" not in log or needle not in log or not re.search(rf"{re.escape(entry)}:\d+:\d+:", log):
            raise HarnessError(f"rejection {ct}.{sig} missing located {needle!r}:\n{log}")
    print(f"storage-structs rejections: {len(rejects)}/{len(rejects)} located", flush=True)
    _check_nonpayable(out)
