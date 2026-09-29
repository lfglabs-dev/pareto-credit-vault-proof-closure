# M8: APR0-1

Track: Apr0. Branch `m8/apr0`. Module `Source/Apr0Full.lean`. Depends on M3b.

## Deliverable
On the generated model: a request retains principal once and receives only
its request epoch's realized-interest share; repeated settlement, later
requests or later epochs cannot credit twice; rounded individual interest
sum <= bucket allocation, with the residue identified. Ghost sum over
`apr0Users` on the `mapChain` channel. Investigate
`_requestWithdrawApr0` (strategy L567-573: `principalEpoch` not restamped
while open principal != 0): prove it safe or formalize the counterexample
(kernel witness + Forge replay) as a finding. Interaction with A7
(mid-epoch `setAprs` making `prepareStopEpochWithApr0` revert): state it.
Instantiate `Spec.Apr0PrincipalInterestOnce`. Update APR0-1 in
`guarantees.yaml` and the brief.
