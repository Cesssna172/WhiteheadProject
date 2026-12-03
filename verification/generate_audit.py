from pathlib import Path
import json
import re

root = Path(__file__).resolve().parents[1]
declarations = []


def erase_comments(source):
    # Keep line positions, including nested Lean block comments.
    result = []
    depth = 0
    index = 0
    while index < len(source):
        if source.startswith('/-', index):
            depth += 1
            result.extend('  ')
            index += 2
        elif depth and source.startswith('-/', index):
            depth -= 1
            result.extend('  ')
            index += 2
        elif not depth and source.startswith('--', index):
            while index < len(source) and source[index] != '\n':
                result.append(' ')
                index += 1
        else:
            character = source[index]
            result.append(character if not depth or character == '\n' else ' ')
            index += 1
    assert depth == 0
    return ''.join(result)


for path in [root / 'Whitehead.lean', *sorted((root / 'Whitehead').glob('*.lean'))]:
    text = path.read_text(encoding='utf-8-sig')
    assert not re.search(r'\b(sorry|admit|sorryAx)\b', text), path
    assert not re.search(r'^\s*(axiom|unsafe)\b|@\[implemented_by', text, re.M), path
    stack = []
    for line_number, raw in enumerate(erase_comments(text).splitlines(), 1):
        line = re.sub(r'@\[[^\]]*\]', '', raw).strip()
        match = re.match(r'^namespace (\S+)', line)
        if match:
            stack.append(match[1])
            continue
        match = re.match(r'^end (\S+)', line)
        if match and stack:
            assert stack[-1] == match[1], (path, line)
            stack.pop()
            continue
        match = re.match(r'^(?:noncomputable\s+)?(def|abbrev|theorem|lemma|instance)\s+([\w.]+)', line)
        if match:
            declarations.append({'name': '.'.join([*stack, match[2]]), 'kind': match[1],
                'file': path.relative_to(root).as_posix(), 'line': line_number})
names = [item['name'] for item in declarations]
assert len(names) == len(set(names))
(root / 'verification' / 'declarations.json').write_text(json.dumps(declarations, indent=2), encoding='utf-8')
(root / 'verification' / 'Audit.lean').write_text('module\nimport Whitehead\n\n' +
    '\n'.join('#print axioms ' + name for name in names) + '\n', encoding='utf-8')
print(f'Auditing {len(names)} declarations')
