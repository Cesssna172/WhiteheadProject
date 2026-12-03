"""Validate the recorded audit and package the source-only release."""
from pathlib import Path
import hashlib
import json
import re
import zipfile

root = Path(__file__).resolve().parents[1]
declarations = json.loads((root / 'verification/declarations.json').read_text(encoding='utf-8-sig'))
audit = (root / 'verification/axioms.txt').read_text(encoding='utf-8-sig')
entries = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", audit, re.M)
assert len(entries) == len(declarations)
actual_names = {name for name, _ in entries}
expected_names = {item['name'] for item in declarations}
assert actual_names == expected_names, {
    'missing': sorted(expected_names - actual_names),
    'unexpected': sorted(actual_names - expected_names),
}
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
axioms = {a for _, names in entries for a in names.split(', ') if a}
assert axioms <= allowed, axioms
assert 'sorryAx' not in audit and 'error:' not in audit
build = (root / 'verification/build.txt').read_text(encoding='utf-8-sig')
assert 'Build completed successfully' in build and 'error:' not in build
sources = [root / 'Whitehead.lean', *sorted((root / 'Whitehead').glob('*.lean'))]
for path in sources:
    code = path.read_text(encoding='utf-8-sig')
    assert not re.search(r'\b(sorry|admit|sorryAx)\b|^\s*(axiom|unsafe)\b', code, re.M), path
    for imported in re.findall(r'^(?:public )?import (\S+)', code, re.M):
        assert imported.startswith(('Mathlib.', 'Whitehead.')), (path, imported)
files = [*sources, *[root / f for f in (
    'README.md', 'LICENSE', '.gitignore', 'lakefile.lean', 'lake-manifest.json',
    'lean-toolchain', 'verify.ps1', 'verification/generate_audit.py',
    'verification/package_release.py', 'verification/Audit.lean',
    'verification/Statement.lean', 'verification/statement.txt',
    'verification/axioms.txt', 'verification/build.txt', 'verification/declarations.json')]]
assert all(p.is_file() for p in files)
hashes = {p.relative_to(root).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
status = {
    'complete': True,
    'theorem': 'Whitehead.whitehead',
    'cw_definition': 'Mathlib.TopCat.CWComplex (categorical cell construction)',
    'lean': (root / 'lean-toolchain').read_text().strip(),
    'mathlib_commit': 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842',
    'lean_modules': len(sources),
    'named_declarations_audited': len(entries),
    'lean_source_lines': sum(len(p.read_text(encoding='utf-8-sig').splitlines()) for p in sources),
    'axioms': sorted(axioms),
    'proof_holes': False,
    'imports_only_mathlib_and_own_modules': True,
    'source_sha256': hashes,
}
status_path = root / 'verification/status.json'
status_path.write_text(json.dumps(status, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
files.append(status_path)
target = root.parent / 'WhiteheadProject-complete.zip'
with zipfile.ZipFile(target, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
    for path in files:
        archive.write(path, 'WhiteheadProject/' + path.relative_to(root).as_posix())
with zipfile.ZipFile(target) as archive:
    assert archive.testzip() is None
    for relative, expected in hashes.items():
        assert hashlib.sha256(archive.read('WhiteheadProject/' + relative)).hexdigest() == expected
print(json.dumps({
    'archive': str(target), 'bytes': target.stat().st_size,
    'sha256': hashlib.sha256(target.read_bytes()).hexdigest(),
    'modules': len(sources), 'declarations': len(entries), 'lines': status['lean_source_lines'],
}, ensure_ascii=False))
