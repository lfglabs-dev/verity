"""Generic irrelevant-context re-import check for pinned corpus sequences (#2834 Check 5).

For a pinned-sequence configuration, copies the pinned Solidity sources into a
temporary directory without mutating the cached checkout, appends one fresh
unrelated `uint256` state variable and one unused external pure function at the
end of the target contract body, verifies with `solc`'s `storageLayout` that
every original storage variable keeps its exact slot, offset and type while the
probe occupies a strictly fresh slot after them, and compares the normalized
`CompilationModel` representations imported from the base and variant sources
after stripping only the appended probe field.
"""
import difflib
import hashlib
from pathlib import Path
import shutil

from .engine import HarnessError, command, solc_compile, write_json
from .pinned_sequence import import_command, load_config, pinned_sources, source_solc

PROBE = 'verityIrrelevantContextProbe'
PROBE_FUNCTION = 'verityIrrelevantContextProbeUnused'
AUXILIARY_FILES = ('remappings.txt', 'foundry.toml')


def probe_declaration():
    return (f'\n    uint256 private {PROBE};\n'
            f'    function {PROBE_FUNCTION}(uint256 x) external pure returns (uint256) '
            f'{{ return x; }}\n')


def check_probe_fresh(sources):
    """Fail closed if either probe identifier already appears anywhere in the sources."""
    for name, entry in sorted(sources.items()):
        text = entry['content']
        for ident in (PROBE_FUNCTION, PROBE):
            if ident in text:
                raise HarnessError(f'{name}: probe identifier {ident} already present in source')


def contract_definition(solc_output, entry, contract):
    """Locate the unique ContractDefinition AST node for `contract` in `entry`."""
    source = solc_output.get('sources', {}).get(entry)
    if source is None or 'ast' not in source:
        raise HarnessError(f'{entry}: missing solc AST output')
    matches = [node for node in source['ast'].get('nodes', [])
               if node.get('nodeType') == 'ContractDefinition' and node.get('name') == contract]
    if len(matches) != 1:
        raise HarnessError(f'{entry}: expected one contract definition for {contract}, found {len(matches)}')
    return matches[0]


def insert_probe(text, node, at='end'):
    """Insert the irrelevant-context probe into `node`'s contract body using AST byte offsets."""
    data = text.encode('utf-8')
    start, length, _ = (int(part) for part in node['src'].split(':'))
    probe = probe_declaration().encode('utf-8')
    if at == 'start':
        position = data.index(b'{', start) + 1
    elif at == 'end':
        position = start + length - 1
        if data[position:position + 1] != b'}':
            raise HarnessError('target contract body does not end with }')
    else:
        raise HarnessError(f'unknown probe insertion position: {at}')
    return (data[:position] + probe + data[position:]).decode('utf-8')


def layout_entries(layout):
    """Canonical (label, slot, offset, type_label, encoding, bytes) tuples from solc storageLayout."""
    types = layout.get('types') or {}
    rows = []
    for entry in layout.get('storage', []):
        ty = types.get(entry['type']) or {}
        rows.append((
            entry['label'],
            int(entry['slot']),
            int(entry['offset']),
            ty.get('label', entry['type']),
            ty.get('encoding'),
            ty.get('numberOfBytes'),
        ))
    return rows


def check_layout(base_layout, variant_layout):
    """Assert original variables keep exact slot/offset/type and the probe takes a fresh slot."""
    base_entries = layout_entries(base_layout)
    variant_entries = layout_entries(variant_layout)
    originals = [entry for entry in variant_entries if entry[0] != PROBE]
    probes = [entry for entry in variant_entries if entry[0] == PROBE]
    if originals != base_entries:
        raise HarnessError('irrelevant-context probe shifted or altered original storage variables')
    if len(probes) != 1:
        raise HarnessError(f'irrelevant-context probe expected 1 storage entry, found {len(probes)}')
    base_types = base_layout.get('types') or {}
    end = max((int(entry['slot'])
               + -(-(int(entry['offset']) + int(base_types[entry['type']]['numberOfBytes'])) // 32)
               for entry in base_layout.get('storage', [])), default=0)
    probe_slot, probe_offset = probes[0][1], probes[0][2]
    if probe_slot < end or probe_offset != 0:
        raise HarnessError(f'irrelevant-context probe slot {probe_slot} (offset {probe_offset}) '
                           f'overlaps original storage layout (first free slot {end})')
    return probe_slot


def copy_sources(repository, sources, destination):
    """Copy pinned Solidity sources and optional root config files into `destination`."""
    repository = Path(repository).resolve()
    destination = Path(destination).resolve()
    destination.mkdir(parents=True, exist_ok=False)
    for rel, entry in sorted(sources.items()):
        target = destination / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(entry['content'], encoding='utf-8')
    for name in AUXILIARY_FILES:
        src = repository / name
        if src.is_file() and not src.is_symlink() and src.resolve().is_relative_to(repository):
            shutil.copyfile(src, destination / name)
    return destination


def comparison_source(base_repo, variant_repo, config):
    """Lean driver importing base and variant models and writing normalized representations."""
    base_import = import_command('baseImport', base_repo, config, config['entry'],
                                 config['contract'], config['signatures'])
    variant_import = import_command('variantImport', variant_repo, config, config['entry'],
                                    config['contract'], config['signatures'])
    return f'''import Compiler.SolidityImport.Import
open Compiler.CompilationModel
{base_import}
{variant_import}
def normalizedModel (m : CompilationModel) : String :=
  (repr {{ m with fields := m.fields.filter (·.name != "{PROBE}") }}).pretty 120

def main (args : List String) : IO UInt32 := do
  match args with
  | [baseOut, variantOut] =>
      if baseImport.model.fields.any (·.name == "{PROBE}") then
        throw (IO.userError "base model already contains irrelevant-context probe field")
      IO.FS.writeFile baseOut (normalizedModel baseImport.model)
      IO.FS.writeFile variantOut (normalizedModel variantImport.model)
      return 0
  | _ =>
      throw (IO.userError "expected [baseOut, variantOut]")
'''


def _solc_layout_and_ast(repository, entry, config, reference_solc, out_prefix):
    settings = {**config['settings'], 'outputSelection': {'*': {'': ['ast'], '*': ['storageLayout']}}}
    entry_content = (Path(repository) / entry).read_text(encoding='utf-8')
    return solc_compile({'language': 'Solidity',
                         'sources': {entry: {'content': entry_content}},
                         'settings': settings},
                        repository, out_prefix, solc=reference_solc)


def check_irrelevant_context(config_path, output, *, probe_at='end', variant_edit=None,
                             lean=('lake', 'env', 'lean', '--run')):
    """Verify adding an unrelated state variable and function leaves the imported model unchanged."""
    config = load_config(config_path)
    output = Path(output).resolve()
    if not output.is_relative_to(Path.cwd().resolve()):
        raise HarnessError('irrelevant-context output must be inside Lake workspace')
    output.mkdir(parents=True, exist_ok=False)

    sources, _ = pinned_sources(config['project'], config['revision'], config['entry'])
    check_probe_fresh(sources)
    _, reference_solc, _ = source_solc(config)

    base_solc = _solc_layout_and_ast(config['project'], config['entry'], config, reference_solc,
                                     output / 'base-solc')
    base_layout = base_solc['contracts'][config['entry']][config['contract']]['storageLayout']
    node = contract_definition(base_solc, config['entry'], config['contract'])

    variant_repo = copy_sources(config['project'], sources, output / 'variant-sources')
    variant_entry = variant_repo / config['entry']
    variant_text = insert_probe(variant_entry.read_text(encoding='utf-8'), node, at=probe_at)
    if variant_edit is not None:
        old, new = variant_edit
        if variant_text.count(old) != 1:
            raise HarnessError(f'variant edit anchor {old!r} is not unique')
        variant_text = variant_text.replace(old, new)
    variant_entry.write_text(variant_text, encoding='utf-8')

    variant_solc = _solc_layout_and_ast(variant_repo, config['entry'], config, reference_solc,
                                        output / 'variant-solc')
    variant_layout = variant_solc['contracts'][config['entry']][config['contract']]['storageLayout']
    probe_slot = check_layout(base_layout, variant_layout)

    driver = output / 'IrrelevantContext.lean'
    driver.write_text(comparison_source(config['project'], variant_repo, config), encoding='utf-8')
    base_out = output / 'base-model.txt'
    variant_out = output / 'variant-model.txt'
    command([*lean, driver, base_out, variant_out], timeout=1800,
            log=output / 'irrelevant-context.log')

    if not base_out.is_file() or not variant_out.is_file():
        raise HarnessError('irrelevant-context driver did not write normalized model files')
    base_model = base_out.read_text(encoding='utf-8')
    variant_model = variant_out.read_text(encoding='utf-8')
    if not base_model:
        raise HarnessError('irrelevant-context driver wrote an empty normalized model')

    if base_model != variant_model:
        diff = ''.join(difflib.unified_diff(
            base_model.splitlines(keepends=True),
            variant_model.splitlines(keepends=True),
            fromfile='base-model.txt',
            tofile='variant-model.txt',
        ))
        (output / 'model.diff').write_text(diff, encoding='utf-8')
        preview = '\n'.join(diff.splitlines()[:40])
        raise HarnessError(f'{config["contract"]}: irrelevant-context re-import changed '
                           f'normalized model (see {output / "model.diff"}):\n{preview}')

    # Confirm the cached base checkout was never mutated.
    pinned_sources(config['project'], config['revision'], config['entry'])
    digest = hashlib.sha256(base_model.encode('utf-8')).hexdigest()
    result = {'probeSlot': probe_slot, 'modelSha256': digest}
    write_json(output / 'result.json', result)
    return result
