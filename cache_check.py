#!/usr/bin/env python3
"""Import-only no-op check: load precompiled closure without building any proofs."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

root = Path(__file__).resolve().parent
names = ['Witnesses', 'DeploymentBase', 'Accounting', 'StrategyFrames', 'EpochFrames',
         'Mint', 'DepositBase', 'Deposit', 'EpochMint', 'EpochDeposit', 'During', 'Burn', 'PreLoss']
files = [root/'.lake/build/lib/lean/ParetoCreditVault/Audit/Verity/Source'/('Invariant'+n+'.olean') for n in names]
def snapshot():
    return {p.name: dict(sha256=hashlib.sha256(p.read_bytes()).hexdigest(),
        mtime_ns=p.stat().st_mtime_ns, inode=p.stat().st_ino) for p in files}
before = snapshot()
env = os.environ.copy()
env['LEAN_NUM_THREADS'] = '1'
env['LEAN_PATH'] = ':'.join(str(p) for p in [root/'.lake/build/lib/lean',
    *sorted((root/'.lake/packages').glob('*/.lake/build/lib/lean'))])
lean = '/var/lib/orb-node/work/caches/elan/toolchains/leanprover--lean4---v4.31.0/bin/lean'
start = time.time()
p = subprocess.run([lean, '-j', '1', '-DElab.async=false', '--stdin'], cwd=root, env=env,
    input='import ParetoCreditVault.Audit.Verity.Source.InvariantPreLoss\n',
    text=True, capture_output=True)
after = snapshot()
assert before == after, 'cache changed during import-only check'
result = dict(exit=p.returncode, seconds=time.time()-start, root=str(root),
    check='import-only; no output requested; all 13 oleans unchanged',
    modules=before, stdout=p.stdout, stderr=p.stderr)
(root/'cache-check.receipt.json').write_text(json.dumps(result, indent=2)+'\n')
print(json.dumps(result, indent=2))
raise SystemExit(p.returncode)
