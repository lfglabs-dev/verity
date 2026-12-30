"""Real importer acceptance/rejection controls for complete nested dynamic struct schemas."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile
from .engine import write_json

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--output',type=Path,required=True)
out=p.parse_args().output.resolve()
out.mkdir(parents=True,exist_ok=False)
repo=Path.cwd()
interface_path='imported-types/interfaces/INestedRecord.sol'
interface=(repo/'Contracts/SolidityImportSmoke'/interface_path).read_text()
contract='pragma solidity 0.8.34;\nimport {NestedRecord} from "imported-types/interfaces/INestedRecord.sol";\ncontract C { function f(NestedRecord memory record) external pure returns (uint256) { return 7; } }\n'
variants=[('canonical',interface,contract,'f(NestedRecord)',None)]
# Signed (`int8..int256`) and fixed-byte (`bytes1..bytes31`) struct fields are
# admitted in `AbiSchema` since 8dafc9158 with ABI v2 validation (A/B/C parity in
# `StructParamFieldsSequence` / `storage-struct-param-fields`), so `signed-root`,
# `signed-element`, and `bytes-element` are now positive controls verifying
# `.explicitPrelude` ABI decoding and zero projections.
for name,old,new,message in [
    ('signed-root','uint256 deadline;','int256 deadline;',None),
    ('fixed-array','RecordItem[] items;','RecordItem[2] items;','fixed arrays are unsupported'),
    ('nested-array','RecordItem[] items;','RecordItem[][] items;','expected a flat struct array element'),
    ('signed-element','uint256 weight;','int256 weight;',None),
    ('dynamic-element','uint256 weight;','uint256[] weight;','expected an unsigned scalar type'),
    ('bytes-element','uint256 weight;','bytes16 weight;',None)]:
    if interface.count(old) != 1:
        raise RuntimeError(f'nonunique imported struct mutation anchor: {name}')
    variants.append((name,interface.replace(old,new),contract,'f(NestedRecord)',message))
computed=contract.replace('NestedRecord memory record','NestedRecord calldata record, uint256 i').replace('return 7;','return uint256(uint160(record.items[i + 1].token));')
variants.append(('computed-index',interface,computed,'f(NestedRecord, uint256)',None))
assign_computed=computed.replace('i + 1','i += 1')
variants.append(('assignment-index',interface,assign_computed,'f(NestedRecord, uint256)','compound assignment expressions are outside this slice'))
mixed=contract.replace('contract C','struct Tiny { uint256 value; }\ncontract C').replace('NestedRecord memory record','NestedRecord memory record, Tiny memory other')
# A static struct beside a dynamic one is imported (A/B/C parity in `mixed-struct-params`); a
# static struct whose member is a struct or a fixed array, and an array of static structs, are not.
variants.append(('mixed-structs',interface,mixed,'f(NestedRecord, Tiny)',None))
variants.append(('mixed-structs-static-first',interface,
    mixed.replace('NestedRecord memory record, Tiny memory other','Tiny calldata other, NestedRecord memory record'),
    'f(Tiny, NestedRecord)',None))
variants.append(('mixed-static-nested-struct',interface,
    mixed.replace('struct Tiny { uint256 value; }','struct Leaf { uint256 value; }\nstruct Tiny { Leaf leaf; }'),
    'f(NestedRecord, Tiny)','static nested structs inside dynamic structs are outside this slice'))
variants.append(('mixed-static-array-member',interface,
    mixed.replace('uint256 value;','uint256[2] value;'),'f(NestedRecord, Tiny)','fixed arrays are unsupported'))
variants.append(('mixed-static-struct-fixed-array',interface,
    mixed.replace('Tiny memory other','Tiny[2] memory other'),'f(NestedRecord, «Tiny[2]»)','unsupported parameter type'))
results=[]
project_parent=repo/'.lake/imported-nested-struct-rejections'
project_parent.mkdir(parents=True,exist_ok=True)
project_root=Path(tempfile.mkdtemp(prefix=out.name+'-',dir=project_parent))
for name,interface_text,source,signature,message in variants:
    project=project_root/name
    project.mkdir(parents=True,exist_ok=False)
    dest=project/interface_path
    dest.parent.mkdir(parents=True)
    dest.write_text(interface_text)
    (project/'Case.sol').write_text(source)
    artifact=project/'Check.olean'
    driver=project/'Check.lean'
    driver.write_text('import Compiler.SolidityImport.Import\nimport Compiler.SolidityImport.Coverage\n'
      'open Compiler.CompilationModel Compiler.CompilationModel.SolidityImport\n'
      f'solidity_import tested from {json.dumps(str(project))} entry "Case.sol"\n'
      '  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }\n'
      f'  contract C\n  function {signature}\n')
    if message is None:
        with driver.open('a') as out_driver:
            out_driver.write('example : (tested.model.functions.map (fun fn => fn.abiDecoding)) = [.explicitPrelude] := by decide\n')
            out_driver.write('example : tested.report.projections.isEmpty = true := by decide\n')
    proc=subprocess.run(['lake','env','lean','-j1',str(driver),'-o',str(artifact)],text=True,capture_output=True,timeout=180)
    log=proc.stdout+proc.stderr
    (out/(name+'.log')).write_text(log)
    if message is None:
        assert proc.returncode==0 and artifact.exists(),log
        # Complete ABI metadata is checked by the permanent A/B/C driver.
    else:
        assert proc.returncode!=0 and not artifact.exists(),log
        assert message in log,log
        assert re.search(r'(?:Case\.sol|imported-types/interfaces/INestedRecord\.sol):\d+:\d+:',log),log
    results.append({'name':name,'accepted':proc.returncode==0,'expected':message or 'accepted'})
    write_json(out/'results.json',results)
    print('PASS',name,flush=True)
write_json(out/'complete.json',{'exit':0,'cases':len(results)})
