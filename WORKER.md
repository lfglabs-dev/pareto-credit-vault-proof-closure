# Frozen split handover
Only the eight Invariant shard files may be edited after this checkpoint.
Shared Lean sources, aggregator, build config and handover scripts are frozen.
Work in wt-a (branch shard-a) or wt-b (branch shard-b), beside proof-closure.
Each has its own copied .lake/build and .lake/packages; do not symlink these.
The original passing modules are precompiled; direct Lean imports their oleans.

From your worktree root, compile exactly one shard detached:
```sh
nohup python3 run_lean.py current-loss-1 ParetoCreditVault/Audit/Verity/Source/InvariantCurrentLoss > current-loss-1.runner.log 2>&1 &
```
Replace the run label and final module name for other shards.
Logs: worker-logs/<label>.log; receipts: worker-logs/<label>.receipt.json.
Only an exit-0 receipt proves success; command-trace checkmarks do not.
Runner uses Lean 4.31.0, -j 1, -M 7600, -DElab.async=false,
LEAN_NUM_THREADS=1 and a hard per-child 8 GiB address-space limit.
At most three builds total across the campaign; coordinate with controller.
Do not run lake build during shard repair: it can rebuild shared dependencies.
InvariantDepositCash imports InvariantDuringLedger: compile ledger first in
the same worktree, or copy its verified output from the owning worker.
All other shards import only InvariantPreLoss.

Traps: turbo-lean --decl was a dead end; do not retry it.
Thread-creation failures occurred: retain -j 1 and LEAN_NUM_THREADS=1.
CurrentLossClaimCE.before_Phase4InvD has decide +kernel steps whose
kernel-checking cost remains unknown. Do not interpret its trace as a pass.
Preserve theorem statements; no sorry, new axioms or native_decide.
No push or Pareto-team messages. Shared files stay read-only.
VM expiry approximately 03:45Z; flag unfinished work at 02:30Z.
split_check.py checks exact original bytes against b76c0a4; its exit-0
receipt certifies the mechanical split only, not Lean compilation.
