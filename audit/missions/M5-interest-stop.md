# M5: INTEREST-1 stop side

Track: Interest. Branch `m5/interest-stop`. Module `Source/Interest1Stop.lean`.
Depends on M3a, M3b.

## Deliverable
Using the M3b summaries: for every successful non-override `stopEpoch`,
the interest credited equals `expectedEpochInterest` recorded at
`startEpoch` (proved in `Interest1Start.startEpoch_expectedEpochInterest`)
adjusted by the mid-epoch adjustments of `depositDuringEpoch`,
`writeOffDeposit` (L936) and `requestWithdraw` (M3a); fees split correctly
between cash and minted modes; recalled principal is never counted as
interest; close-pool sentinel behaves as specified. State it with
`Spec.CorrectEpochInterest`. Formalize CE-INTEREST-2 on the generated model:
a kernel witness where a fixed-APR epoch is settled with an override below
the committed interest (`interest2_override_refuted`). Update INTEREST-1 in
`guarantees.yaml` and the brief.
