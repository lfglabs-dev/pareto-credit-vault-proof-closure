#!/usr/bin/env python3
"""Exact byte-preserving split and independent verification against b76c0a4."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
SOURCE = Path('ParetoCreditVault/Audit/Verity/Source')
BASE = 'b76c0a46b06f929b5dadf5fd5c4cca7796f55f9b'
PREFIX = 'ParetoCreditVault.Audit.Verity.Source.'
# Inclusive original line ranges include every original byte after the import.
GROUPS = [
    ('InvariantCurrentLoss', 3, 313, 22, []),
    ('InvariantDuringLedger', 314, 390, 1, []),
    ('InvariantFundedWitnesses', 391, 442, 4, []),
    ('InvariantClaimInstant', 443, 512, 3, []),
    ('InvariantClaimClosedPool', 513, 699, 15, []),
    ('InvariantDepositCash', 700, 1235, 51, ['InvariantDuringLedger']),
    ('InvariantRequestReceipts', 1236, 1331, 3, []),
    ('InvariantRunningDeposit', 1332, 1418, 10, []),
]

def header(deps):
    return ''.join('import ' + PREFIX + d + '\n' for d in ['InvariantPreLoss', *deps]).encode() + b'\n'

def declarations(data):
    """Top-level command boundaries in this fixed source; whole-block equality is stronger."""
    lines = data.splitlines(keepends=True)
    starts = [i for i, l in enumerate(lines) if re.match(
        rb'^(?: ?(?:theorem|def) |namespace |end |open |set_option |attribute |/--)', l)]
    result = []
    namespace = ''
    for j, i in enumerate(starts):
        line = lines[i]
        if line.startswith(b'namespace '):
            namespace = line.decode().strip().split(' ', 1)[1]
        m = re.match(rb'^ ?theorem (\S+)', line)
        if m:
            end = starts[j + 1] if j + 1 < len(starts) else len(lines)
            text = b''.join(lines[i:end])
            result.append((namespace + '.' + m[1].decode(), hashlib.sha256(text).hexdigest()))
    return result

def main():
    old = subprocess.check_output(['git', 'show', f'{BASE}:{SOURCE}/Invariant.lean'], cwd=ROOT)
    lines = old.splitlines(keepends=True)
    assert len(lines) == 1418
    aggregator = ''.join('import ' + PREFIX + g[0] + '\n' for g in GROUPS).encode()
    if '--split' in sys.argv:
        for name, lo, hi, count, deps in GROUPS:
            (ROOT / SOURCE / (name + '.lean')).write_bytes(header(deps) + b''.join(lines[lo-1:hi]))
        (ROOT / SOURCE / 'Invariant.lean').write_bytes(aggregator)
    assert (ROOT / SOURCE / 'Invariant.lean').read_bytes() == aggregator
    all_decls, bodies, manifest = [], [], []
    for name, lo, hi, count, deps in GROUPS:
        content = (ROOT / SOURCE / (name + '.lean')).read_bytes()
        assert content.startswith(header(deps)), name
        body = content[len(header(deps)):]
        expected = b''.join(lines[lo-1:hi])
        assert body == expected, f'{name}: original bytes changed'
        actual_decls = declarations(body)
        assert actual_decls == declarations(expected), name
        assert len(actual_decls) == count, name
        bodies.append(body)
        all_decls.extend(actual_decls)
        manifest.append(dict(file=name+'.lean', theorems=count,
            lines=len(content.splitlines()), shard_imports=deps, declarations=actual_decls))
    assert b''.join(bodies) == b''.join(lines[2:])
    assert all_decls == declarations(old)
    assert len(all_decls) == len(set(n for n, _ in all_decls)) == 109
    print(json.dumps(dict(base=BASE, theorem_count=109, groups=manifest), indent=2))

if __name__ == '__main__':
    start = time.time()
    code = 0
    try:
        main()
    except Exception:
        code = 1
        raise
    finally:
        receipt = dict(exit=code, seconds=time.time()-start, base=BASE,
            checker_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
        (ROOT / 'split-check.receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
