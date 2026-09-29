# M6: LOSS-1 full loss path

Track: Loss. Branch `m6/loss`. Module `Source/Loss1Full.lean`. Depends on M3b.

## Deliverable
For every successful registered-loss stop (M3b path 3): pending + active
loss = L; pending allocation = floor(L*Q/(A+Q)) with A the actual eligible
active basis computed by `_lossActiveBasis` and Q the pending basis;
remainder charged to active, BB first (`_virtualPriceAux` waterfall);
old funded receipts not charged again. Tie Q to the real
`withdrawsRequestsByEpoch` mapping (symbolic `mapChain` channel, no
injectivity axiom) with a ghost sum over requesters; cover instant vs
normal pending and APR0 open principal inside the basis; zero-basis,
rejected-loss and zero-price cases. Instantiate
`Spec.ExplicitLossAllocation` on the generated step. Update LOSS-1 in
`guarantees.yaml` and the brief.
