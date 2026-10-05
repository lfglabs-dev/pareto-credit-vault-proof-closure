# Parallel closure plan (2026-10-05, controller)

Goal: close INV-1 and prove every guarantee (under explicitly named assumptions where needed;
counterexamples stay findings). Max 6 workers in parallel.

## Principle: INV-1 as a named hypothesis (never a Lean `axiom`)
- `Source/InvInterface.lean` defines `InvFacts s`: exactly the state facts downstream guarantees need.
- Downstream theorems are stated `forall s, InvFacts s -> ...` and recorded under assumption
  A-INV-FACTS (temporary, to be discharged by INV-1).
- INV-1 must prove (1) `ClosureInvD s -> InvFacts s` and (2) ClosureInvD established at deployment and
  preserved by every public entry. A final corollary discharges A-INV-FACTS everywhere.
- `InvInterface.lean` is FROZEN after wave 0; changes go through the controller.

## File ownership (to avoid conflicts)
- Each track writes only its own new files (`Source/<Track>*.lean`) and its own
  `Source/AxiomsTrack/<Track>.lean`.
- Nobody edits `Source/Invariant.lean`, `Source/InvInterface.lean`, `audit/guarantees.yaml`,
  `audit/assumptions.yaml` except the owner named below / the controller. Tracks put their yaml
  changes as a JSON fragment in `audit/pending/<track>.json` ({"guarantees": {...}, "assumptions": [...]})
  and the controller merges them.
- Builds: during work build only your modules (`lake build ParetoCreditVault.Audit.Verity.Source.<Mod>`);
  one full build + single receipt at the end of the PR.

## Tracks
- W0 interface (Opus): InvFacts + `closureInvD_facts` for proved clauses; list per guarantee.
- I-a stop/stopWithDuration full ClosureInvD incl. DefaultPhase on default catch + LossPriceEpochs at
  transaction boundary (Opus).
- I-b CDO requestWithdraw + strategy/CDO normal claims (Codex).
- I-c finalizeDefault / finalizeDefaultRecovery (allowance + collected-reserve backing; exclude
  FinalizeSelfRecoveryCE) (Opus).
- I-d historical deposit lifts + remaining frames + final adoption InvD := ClosureInvD (Codex).
- G-1 APR0-1, G-2 LOSS-1, G-3 RECOVERY-1, G-4 CLAIM-1, G-5 PRICE-1/APR-1/INTEREST-1 named variants,
  V Verity gaps G2/G14/G28/G29 — each under InvFacts.
- Final: discharge A-INV-FACTS, FINAL-REPORT.
