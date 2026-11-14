#!/usr/bin/env python3
"""Compile exactly one module in this worktree; never invokes Lake builds."""
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import time

root = Path(__file__).resolve().parent
name, module = sys.argv[1:3]
logs = root / 'worker-logs'
logs.mkdir(exist_ok=True)
os.chdir(root)
env = os.environ.copy()
env['LEAN_NUM_THREADS'] = '1'
env['LEAN_PATH'] = ':'.join(str(p) for p in [root/'.lake/build/lib/lean',
    *sorted((root/'.lake/packages').glob('*/.lake/build/lib/lean'))])
lean = os.environ.get('LEAN_BIN', '/var/lib/orb-node/work/caches/elan/toolchains/leanprover--lean4---v4.31.0/bin/lean')
if not Path(lean).exists():
    lean = shutil.which('lean') or 'lean'
out = root / '.lake/build/lib/lean' / (module + '.olean')
out.parent.mkdir(parents=True, exist_ok=True)
start = time.time()
digest = hashlib.sha256((root/(module+'.lean')).read_bytes()).hexdigest()
def cap():
    resource.setrlimit(resource.RLIMIT_AS, (8*1024**3, 8*1024**3))
code = 1
try:
    with (logs/(name+'.log')).open('w') as log:
        proc = subprocess.run(['stdbuf', '-oL', '-eL', lean, '-j', '1', '-M', '7600',
            '-DElab.async=false', '-Dtrace.Elab.command=true', '-o', str(out), module+'.lean'],
            env=env, stdout=log, stderr=subprocess.STDOUT, preexec_fn=cap)
        code = proc.returncode
finally:
    (logs/(name+'.receipt.json')).write_text(json.dumps(dict(exit=code,
        seconds=time.time()-start, module=module, source_sha256=digest,
        root=str(root), address_space_limit_bytes=8*1024**3), indent=2)+'\n')
sys.exit(code if code >= 0 else 128-code)
