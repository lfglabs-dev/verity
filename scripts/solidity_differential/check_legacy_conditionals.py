"""Solidity 0.7.6 scalar conditional differential and located-rejection checks."""
import argparse, copy, hashlib, json
from pathlib import Path
from . import legacy_sequence
from .engine import ROOT, HarnessError, campaign, execute, run_bounded, write_json

PROFILE = {"solc": "0.7.6+commit.7338295f", "settings": {
    "evmVersion": "istanbul", "viaIR": False,
    "optimizer": {"enabled": False, "runs": 200}, "metadata": {"bytecodeHash": "ipfs"}}}
PROFILE_LEAN = ('{ solc := "0.7.6+commit.7338295f", evmVersion := "istanbul", viaIR := false, '
                'optimizerRuns := none, bytecodeHash := "ipfs" }')
SCALAR = "Solidity 0.7.6 scalar slice conditionals require an unsigned, bool, address, or bytes32 result"
DIV = "Solidity 0.7.6 division/modulo may execute INVALID; legacy exceptional halt is not modeled"
ROOTS = [
    ("narrowWrap", "flag:bool a:uint8 b:uint8 c:uint16",
     [{"name": "u", "flag": 1, "a": 0, "b": 1, "c": 5}, {"name": "m", "flag": 1, "a": 200, "b": 2, "c": 5}, {"name": "w", "flag": 1, "a": 255, "b": 1, "c": 5}]),
    ("narrowShifts", "flag:bool a:uint8 s:uint8 b:uint16", [{"name": "s8", "flag": 1, "a": 1, "s": 8, "b": 5}, {"name": "p16", "flag": 1, "a": 16, "s": 0, "b": 5}]),
    ("scalars", "flag:bool a:bool b:bool u:uint8 v:uint16 x:address y:address", []),
    ("wordsAndLiterals", "flag:bool a:bytes32 b:bytes32", []),
    ("localEffects", "flag:bool x:uint256 a:uint256 b:uint256", [{"name": "w1", "flag": 1, "x": 5, "a": 2**256 - 1, "b": 7}, {"name": "w0", "flag": 0, "x": 5, "a": 2**256 - 1, "b": 7}, {"name": "ok1", "flag": 1, "x": 5, "a": 9, "b": 7}]),
    ("condEffectAndControl", "flag:bool a:uint8 x:uint256", [{"name": "t255", "flag": 1, "a": 255, "x": 5}, {"name": "f255", "flag": 0, "a": 255, "x": 10}]),
    ("shortCircuit", "flag:bool alt:bool n:uint256 m:uint256", [{"name": f"s{f}{a}{n}{m}", "flag": f, "alt": a, "n": n, "m": m} for f in (0, 1) for a in (0, 1) for n in (0, 1, 2) for m in (0, 1, 2)]),
    ("requireChoice", "flag:bool n:uint256 m:uint256", [{"name": f"r{f}{n}{m}", "flag": f, "n": n, "m": m} for f in (0, 1) for n in (0, 2, 4) for m in (0, 1)]),
    ("evaluationOrder", "flag:bool alt:bool a:uint256 b:uint256", [{"name": f"o{a}{b}", "flag": 1, "alt": 1, "a": a, "b": b} for a in (0, 1) for b in (0, 1)]),
    ("storageView", "flag:bool a:uint8", [{"name": "t255", "flag": 1, "a": 255}, {"name": "f255", "flag": 0, "a": 255}]),
    ("addressCastAndSeq", "flag:bool x:uint256 y:address", [{"name": "d5", "flag": 1, "x": 2**160 + 5, "y": 5}]),
    ("discardAndFlag", "flag:bool a:uint256 b:uint256", [{"name": f"d{f}{a}{b}", "flag": f, "a": a, "b": b} for f in (0, 1) for a in (0, 1) for b in (0, 1)]),
]
REJECTIONS = {
    "tupleCond": ("(bool f,uint256 a,uint256 b) external pure returns(uint256,uint256){return f?(a,b):(b,a);}", "bool,uint256,uint256", SCALAR),
    "voidCond": ("(bool f) external pure{f?noop():noop();}", "bool", SCALAR),
    "revertCond": ("(bool f) external pure{f?revert():revert();}", "bool", SCALAR),
    "mappingCond": ("(bool f,uint256 k) external view returns(uint256){return (f?m1:m2)[k];}", "bool,uint256", SCALAR),
    "fixedPointCond": ("(bool f) external pure{f?1.5:2.5;}", "bool", SCALAR),
    "deleteCond": ("(bool f,uint256 n) external pure{f?delete n:delete n;}", "bool,uint256", SCALAR),
    "stringCond": ('(bool f) external pure{f?"a":"b";}', "bool", "does not support type string memory"),
    "structCond": ("(bool f) external view returns(uint256){return (f?s1:s2).a;}", "bool", "does not support type struct Reject.Pair"),
    "inlineArrayCond": ("(bool f) external pure{f?[1,2]:[3,4];}", "bool", "does not support type uint8[2] memory"),
    "rationalMulCond": ("(bool f) external pure returns(uint256){return f?0.5*2:1;}", "bool", "fractional numeric literal"),
    "rationalDivCond": ("(bool f) external pure returns(uint256){return f?(3/2)*2:1;}", "bool", DIV),
    "guardedDiv": ("(uint256 n,uint256 d) external pure returns(uint256){return d==0?0:n/d;}", "uint256,uint256", DIV),
    "guardedMod": ("(uint256 n,uint256 d) external pure returns(uint256){return d!=0?n%d:0;}", "uint256,uint256", DIV),
    "falseDiv": ("(uint256 n,uint256 d) external pure returns(uint256){return false?n/d:0;}", "uint256,uint256", DIV),
    "helperDiv": ("(uint256 n,uint256 d) external pure returns(uint256){return true?1:divH(n,d);}", "uint256,uint256", DIV),
    "badConstDiv": ("() external pure returns(uint256){return BAD_DIV;}", "", DIV),
    "gasleftArm": ("(bool f) external view returns(uint256){return f?1:gasleft();}", "bool", "builtin call is outside"),
    "effectfulNeighbor": ("(bool f,uint256 n) external pure returns(uint256){return add2(f?n++:0,n);}", "bool,uint256", "assignment expression in multi-argument call"),
    "compoundArm": ("(bool f,uint256 n) external pure returns(uint256){return f?(n+=1):(n-=1);}", "bool,uint256", "compound assignment expressions are outside"),
    "emitCond": ("(bool f,uint256 a,uint256 b) external{emit Ev(f?a:b);}", "bool,uint256,uint256", "event arguments currently require total scalar expressions"),
    "mapAssignArm": ("(bool f,uint256 k,uint256 a,uint256 b) external returns(uint256){return f?(m1[k]=a):(m1[k]=b);}", "bool,uint256,uint256,uint256", "assignment expressions currently require a scalar local or storage identifier"),
    "thisCondCast": ("(bool f) external view returns(address){return address(f?this:this);}", "bool", "admits only unsigned/address conversions"),
    "modCondTuple": ("(bool f,uint256 a,uint256 b) external mCond(f,a,b){}", "bool,uint256,uint256", SCALAR),
    "structWriteArm": ("(bool f) external returns(uint256){return f?(s1.a=1):0;}", "bool", "assignment expressions currently require a scalar local, a storage identifier or a mutable struct member"),
    "bytesMemCond": ("(bool f,bytes memory a,bytes memory b) external pure returns(uint256){return (f?a:b).length;}", "bool,bytes,bytes", SCALAR),
    "voidAssertCond": ("(bool f,uint256 a,uint256 b) external pure{f?assert(a>0):assert(b>0);}", "bool,uint256,uint256", SCALAR),
    "branchSelfCond": ("(bool f,uint256 x,uint256 y) external pure returns(uint256){return (f?(x=1):y)+x;}", "bool,uint256,uint256", "assignment operand with non-atomic sibling"),
}
_BITS = lambda ty: 1 if ty == "bool" else 160 if ty == "address" else 256 if ty == "bytes32" else int(ty[4:])

def _replay_dirty(directory, rows):
    cases = json.loads((directory / "model-cases.json").read_text())
    for label, words in rows:
        case = copy.deepcopy(cases[0])
        case["id"], case["args"] = label, [str(w) for w in words]
        payload = b"".join(w.to_bytes(32, "big") for w in words).hex()
        case["sourceCalldata"], case["compiledCalldata"] = case["sourceCalldata"][:10] + payload, case["compiledCalldata"][:10] + payload
        cases.append(case)
    m = json.loads((directory / "manifest.json").read_text())
    m["casesSha256"] = hashlib.sha256(json.dumps(cases, sort_keys=True).encode()).hexdigest()
    write_json(directory / "manifest.json", m)
    if execute(directory, cases)["divergences"]:
        raise HarnessError(f"{directory.name}: dirty ABI divergence")

def check_rejection(output, only=None):
    src = output / "reject-src"; src.mkdir(parents=True, exist_ok=True)
    selected = [only] if only else list(REJECTIONS)
    body = "\n".join(f"  function {k}{REJECTIONS[k][0]}" for k in selected)
    (src / "Reject.sol").write_text(
        "// SPDX-License-Identifier: MIT\npragma solidity 0.7.6;\ncontract Reject {\n"
        "  struct Pair{uint256 a;} mapping(uint256=>uint256) m1; mapping(uint256=>uint256) m2; event Ev(uint256 v);\n"
        "  Pair s1; Pair s2; uint256 constant BAD_DIV = true ? 1 : uint256(4) / 2; modifier mCond(bool f,uint256 a,uint256 b){_;f?(a,b):(b,a);} function noop() internal pure {}\n"
        "  function add2(uint256 a,uint256 b) internal pure returns(uint256){return a+b;}\n"
        f"  function divH(uint256 n,uint256 d) internal pure returns(uint256){{return n/d;}}\n{body}\n}}\n")
    for name in selected:
        _, sig, reason = REJECTIONS[name]
        drv = output / f"reject-{name}.lean"
        drv.write_text(f'import Compiler.SolidityImport.Import\nsolidity_import r from {json.dumps(str(src))} entry "Reject.sol"\n'
                       f'  using {PROFILE_LEAN}\n  contract Reject\n  function {name}({sig})\n')
        proc = run_bounded(["lake", "env", "lean", str(drv)], cwd=ROOT, timeout=180)
        log = proc.stdout + proc.stderr
        if proc.returncode == 0 or "[solidity-import:unsupported]" not in log or reason not in log:
            raise HarnessError(f"{name}: expected exact located rejection ({reason!r}), exit {proc.returncode}: {log}")

def _run_root(sub, project, entry, contract, fn, spec, corpus, count, seed):
    sub.mkdir()
    pairs = [item.split(":") for item in spec.split()]
    cfg = {"project": str(project), "entry": entry, "contract": contract, "function": fn,
           "param_types": [ty for _, ty in pairs], "variables": {k: _BITS(ty) for k, ty in pairs},
           "arguments": {k: k for k, _ in pairs}, "storage": [], **PROFILE}
    if corpus:
        write_json(sub / "corpus.json", corpus); cfg["corpus"] = str(sub / "corpus.json")
    write_json(sub / "config.json", cfg)
    if campaign(sub / "config.json", sub, count, seed)["divergences"]:
        raise HarnessError(f"{contract}.{fn}: divergence")

def check_conditionals(output, count=16):
    directory = output / "conditionals-extra"; directory.mkdir(parents=True, exist_ok=False)
    eval_results = output / "conditionals/model-results.json"
    if eval_results.exists():
        first = json.loads(eval_results.read_text())[0]
        if first["status"] != "ok" or first["words"] != ["3", "0", "0", "13", "22"]:
            raise HarnessError(f"conditionals evaluate mismatch: {first}")
    fixture = ROOT / "Contracts/SolidityImportSmoke"
    for fn, spec, corpus in ROOTS:
        _run_root(directory / fn, fixture, "LegacyConditionals.sol", "LegacyConditionals", fn, spec, corpus, count, 7610)
    _replay_dirty(directory / "scalars", [
        ("dirty-flag-2", [2, 1, 0, 7, 9, 1, 2]), ("dirty-flag-max", [2**256 - 1, 0, 1, 7, 9, 1, 2]),
        ("dirty-bool-t", [1, 2, 0, 7, 9, 1, 2]), ("dirty-u8-t", [1, 1, 0, 263, 9, 1, 2]),
        ("dirty-addr-t", [1, 1, 0, 7, 9, 2**160 + 5, 2])])
    v2_src = directory / "abi-v2-src"; v2_src.mkdir()
    (v2_src / "V2.sol").write_text(
        "// SPDX-License-Identifier: MIT\npragma solidity 0.7.6;\npragma experimental ABIEncoderV2;\n"
        "contract V2 { function pick(bool f,bool a,uint8 u,uint16 v,address x) external pure returns(bool,uint16,address)"
        "{ return (f?a:!a, f?u:v, f?x:address(0)); } }\n")
    _run_root(directory / "abi-v2", v2_src, "V2.sol", "V2", "pick", "f:bool a:bool u:uint8 v:uint16 x:address", [], 8, 7611)
    _replay_dirty(directory / "abi-v2", [("v2-flag", [2, 1, 7, 9, 1]), ("v2-u8", [0, 1, 256, 9, 1]), ("v2-addr", [0, 1, 7, 9, 2**160 + 1])])
    check_rejection(directory)
    _check_stateful(directory)

def _check_stateful(directory):
    other, slot1, slot3, b2 = "0x" + "aa" * 20, "0x" + (1).to_bytes(32, "big").hex(), "0x" + (3).to_bytes(32, "big").hex(), ["bool", "uint256", "uint256"]
    setup = legacy_sequence.routes.Setup(storage=((legacy_sequence.address(0), slot1, "0x" + (0xab << 232).to_bytes(32, "big").hex()),
                                                  (legacy_sequence.address(0), slot3, "0x" + ((0xcd << 8) | 42).to_bytes(32, "big").hex())))
    ca, mo, ss = ("callArms(bool,uint256,uint256)", b2), ("modOrder(bool,uint256,uint256)", b2), ("selfState(bool,address,uint256)", ["bool", "address", "uint256"])
    calls = ((*ca, [True, 5, 0], 0), (*ca, [False, 0, 2], 0), (*ca, [True, 0, 2], 0),
             ("assignWrap(bool,uint256,uint256,uint8,uint16)", ["bool", "uint256", "uint256", "uint8", "uint16"], [True, 10, 20, 255, 7], 0),
             (*ss, [True, other, 13], 0), (*ss, [False, other, 17], 0), (*ss, [True, other, 1], 1), (*mo, [True, 3, 0], 0), (*mo, [False, 1, 0], 0), ("state(address)", ["address"], [other], 0))
    def verify(rows, _):
        w = lambda *vs: "0x" + "".join(v.to_bytes(32, "big").hex() for v in vs)
        if ((rows[0]["status"], rows[0]["data"], len(rows[0]["events"])) != ("ok", w(6), 2)
                or (rows[2]["status"], len(rows[2]["events"])) != ("revert", 0) or rows[6]["status"] != "revert" or rows[8]["status"] != "revert"
                or (rows[3]["status"], rows[3]["data"]) != ("ok", w(10, 0, 1, 42))
                or (rows[4]["status"], rows[4]["data"], len(rows[4]["events"])) != ("ok", w(int(legacy_sequence.address(0), 16), 13), 1)
                or (rows[7]["status"], rows[7]["data"], len(rows[7]["events"])) != ("ok", w(10, 13), 1)
                or int({s: v for _, s, v in rows[9]["storage"]}.get(slot1, "0x0"), 16) >> 232 != 0xab):
            raise HarnessError(f"stateful cond mismatch: {rows}")
    if legacy_sequence.check(directory, "stateful", "LegacyConditionals.sol", "LegacyConditionalState",
            (ca[0], "assignWrap(bool,uint256,uint256,uint8,uint16)", ss[0], mo[0], "state(address)"),
            lambda p, _: [p.add(s, t, a, value=v) for s, t, a, v in calls], verify, ("count += a;", "count += a + 1;"), setup=setup)["divergences"]:
        raise HarnessError("stateful conditionals diverged")

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output", type=Path, required=True); p.add_argument("--only-rejection", choices=tuple(REJECTIONS))
    args = p.parse_args(); out = args.output.resolve(); out.mkdir(parents=True, exist_ok=True)
    check_rejection(out, args.only_rejection) if args.only_rejection else check_conditionals(out)

if __name__ == "__main__":
    raise SystemExit(main())
