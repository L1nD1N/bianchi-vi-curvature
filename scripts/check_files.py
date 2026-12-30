"""Check SHA256SUMS in a freshly unpacked copy using Python's standard library."""
from hashlib import sha256
from pathlib import Path

root = Path(__file__).resolve().parents[1]
seen = set()
for line in (root / 'SHA256SUMS').read_text(encoding='utf8').splitlines():
    digest, name = line.split('  ', 1)
    item = (root / name).resolve()
    if name in seen or not item.is_relative_to(root):
        raise SystemExit('Invalid checksum path ' + name)
    seen.add(name)
    if sha256(item.read_bytes()).hexdigest() != digest:
        raise SystemExit('Checksum mismatch in ' + name)
if not {'Proof/BianchiZero.lean', 'Proof/BianchiPast.lean', 'evidence/external.json', 'paper/paper.tex', 'paper/paper.pdf', 'evidence/verification.json'} <= seen:
    raise SystemExit('Incomplete checksum manifest')
print('PASS: all', len(seen), 'listed files match SHA256SUMS.')
