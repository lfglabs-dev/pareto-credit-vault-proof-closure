# Specification & Statement Changes (`unblock` branch vs `da2f014`)

This document records all specification/statement updates made on `unblock` relative to `da2f0147db3b77d31b1900355181c90ede114d81` (`repair-2`).

## 1. `Pending.WriteOffInterest` and `writeOffDeposit` Interest Specification
- **Files**:
  - `ParetoCreditVault/Audit/Verity/Source/Pending.lean`
  - `ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean`
  - `ParetoCreditVault/Audit/Verity/Source/KeyringBridgeInterest.lean`
  - `ParetoCreditVault/Audit/Verity/Source/G5Interest.lean`
  - `ParetoCreditVault/Audit/Verity/Source/Guarantees.lean`
- **Summary**:
  - Updated `writeOffBase`, `writeOffRawInterest`, `writeOffPostExpected`, `writeOffInterest`, `writeoffSpec`, `WriteoffMath`, and `writeoffPreSpec` so `writeOffDeposit` evaluates `_trancheToUnderlyings` on the post-`epochPrelude` (`_updateAccounting`) state `U` and scales by `lastNAVAA + lastNAVBB + unclaimedFees - openingUnclaimedFees` on the post-conversion state `u`, matching commit `440fe500bf`.
  - Added `(hW : Pending.WriteOffInterest)` hypothesis to `writeOffDeposit_interest`, `writeOffInterest_spec`, `interest1_stop_cash`, `interest1_stop_minted`, and their callers in `KeyringBridgeInterest.lean`, `G5Interest.lean`, and `Guarantees.lean`.

## 2. `G2LossAPR0Witness.actual_pending_values` (`G2LossAPR0Witness.lean`)
- **File**: `ParetoCreditVault/Audit/Verity/Source/G2LossAPR0Witness.lean:245`
- **Summary**:
  - Updated the concrete witness theorem `actual_pending_values` from:
    - `(running_end.readSlot expectedEpochInterestSlot).val = 2000` and `(prepared.readSlot instantWithdrawApr0Slot).val = 23`
  - to:
    - `(running_end.readSlot expectedEpochInterestSlot).val = 0` and `(prepared.readSlot instantWithdrawApr0Slot).val = 20`
  - **Reason**: In commit `440fe500bf`, `_beforeStopEpoch` with `loss ≠ 0` resets `expectedEpochInterest := pendingWithdrawFees` (`0` in this witness) before computing APR0 interest share, so APR0 net interest is `0` on a loss stop and post-preparation `Q` equals the principal `20`.

## 3. `Guarantees` Example Check (`Guarantees.lean`)
- **File**: `ParetoCreditVault/Audit/Verity/Source/Guarantees.lean:706`
- **Summary**:
  - Updated the unnamed `example` checking `G2LossClosure.positiveNetGainCheck` by changing the 5th argument of `IdleCDOCreditVault._virtualPriceAux` from `50000` to `0` to match the definition of `G2LossClosure.positiveNetGainCheck` in `G2LossClosure.lean`.
