#!/usr/bin/env python3
"""Verify tested copies equal patches against the pinned source, modulo imports."""
from pathlib import Path
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
FIXES = Path(__file__).resolve().parent
for patch in sorted(FIXES.glob('*.patch')):
    sources = re.findall(r'^--- a/(.+)$', patch.read_text(), re.M)
    assert sources, f'No source diff in {patch.name}'
    with tempfile.TemporaryDirectory(prefix='m2-patch-') as temporary:
        checkout = Path(temporary)
        for source in sources:
            target = checkout / source
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes((ROOT / source).read_bytes())
        subprocess.run(['git', 'apply', '--unsafe-paths', str(patch)], cwd=checkout, check=True)
        for source in sources:
            copied = FIXES / 'copies' / patch.stem / Path(source).name
            def relocate(match):
                name = match[1]
                if name.startswith('.'):
                    name = os.path.relpath((ROOT / source).parent / name, copied.parent)
                return '"' + name + '"'
            expected = re.sub(r'"([^"\n]+\.sol)"', relocate, (checkout / source).read_text())
            assert copied.read_text() == expected, f'Copy differs: {copied}'
    print(f'{patch.name}: applies cleanly; compiled copies match')
