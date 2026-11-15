# Pending Proof Obligations (`unblock` branch)

This document records the single pending proof obligation introduced on the `unblock` branch to unblock full compilation of the 247-module target cone while preserving sound axioms (`[propext, Classical.choice, Quot.sound]` only; zero `axiom`, `sorry`, `admit`, `native_decide`).

## 1. `Pending.WriteOffInterest`

- **Definition location**: `ParetoCreditVault/Audit/Verity/Source/Pending.lean:43`
- **Restated root theorem**: `ParetoCreditVault.Audit.Verity.Source.Interest1Stop.writeOffDeposit_interest` (`ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:314`)
- **Statement**:
  ```lean
  def WriteOffInterest : Prop :=
    ∀ {ctx : Contracts.ExecutableCallContext}
      {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState}
      (_href : RefinesPareto ctx s.thisAddress strat tok) (_hw : CdoWired strat tok aa bb s)
      (_h : IdleCDOEpochVariant.writeOffDeposit ctx amount tr s = .success () t),
      ∃ U u und,
        Jrnl (epochPrelude s strat tok) U ∧
        IdleCDOEpochVariant._trancheToUnderlyings amount tr U = .success und u ∧
        RefinesPareto ctx u.thisAddress strat tok ∧ CdoWired strat tok aa bb u ∧
        u.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot =
          s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot ∧
        u.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot =
          s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot ∧
        u.readSlot IdleCDOEpochVariant.openingUnclaimedFees.slot =
          s.readSlot IdleCDOEpochVariant.openingUnclaimedFees.slot ∧
        (t.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val =
          writeOffPostExpected u und ∧
        ((s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val ≤
          (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val →
          (t.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val +
            writeOffInterest u und =
            (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val)
  ```
- **Why introduced**:
  Commit `440fe500bf` updated `IdleCDOEpochVariant.writeOffDeposit` to match the Solidity implementation: it first calls `_updateAccounting` (`epochPrelude`), then converts shares via `_trancheToUnderlyings`, and computes `writeOffInterest` using `(und * (expectedEpochInterest - pendingWithdrawFees)) / (lastNAVAA + lastNAVBB + unclaimedFees - openingUnclaimedFees)` with saturation against `expectedEpochInterest - pendingWithdrawFees`. The pre-existing proof in `Interest1Stop.lean` expected the pre-`440fe500bf` command sequence (without `_updateAccounting` at the entry of `writeOffDeposit`).
- **Threaded dependents** (take `(hW : Pending.WriteOffInterest)` explicitly):
  1. `ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean`:
     - `writeOffDeposit_interest`
     - `writeOffInterest_spec`
     - `interest1_stop_cash`
     - `interest1_stop_minted`
  2. `ParetoCreditVault/Audit/Verity/Source/KeyringBridgeInterest.lean`:
     - `cdoStep_preserves_running`
     - `trace_preserves_running`
     - `interest1_episode_cash_settlement`
     - `interest1_episode_minted_settlement`
  3. `ParetoCreditVault/Audit/Verity/Source/G5Interest.lean`:
     - `stopPremises_of_facts`
     - `interest1_episode_cash_settlement`
     - `interest1_episode_minted_settlement`
     - `interest1_joint_witness`
  4. `ParetoCreditVault/Audit/Verity/Source/Guarantees.lean`:
     - `interest1_episode_cash_settlement`
     - `interest1_episode_minted_settlement`
     - `interest1_episode_witness`
- **Discharge plan for Worker 2**:
  In `Interest1Stop.lean`, peel the `epochPrelude` (`_updateAccounting`) prefix at the start of `writeOffDeposit` using `EpochEnd.updateAccounting_jrnl` and `updateAccounting_preserves_refines` / `updateAccounting_preserves_cdoWired` (and slot frames for `expectedEpochInterest`, `pendingWithdrawFees`, `openingUnclaimedFees`), then step through `_trancheToUnderlyings` and the `expectedEpochInterest` update arithmetic to prove `Pending.WriteOffInterest`. Once proved as a theorem `writeOffInterest_holds : Pending.WriteOffInterest`, instantiate `hW` across the four files above and remove the parameter.
