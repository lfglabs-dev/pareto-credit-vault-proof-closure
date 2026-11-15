pending hypotheses: 1

# Pending Proof Obligations (`unblock` branch)

The sole pending hypothesis remains `Pending.WriteOffInterest`. The controller-approved `Loss1Full.NegativeWaterfallEnabled` / `BBFirstAccounting` model-definition port in `1e80b783` is not a pending hypothesis; its definitions and downstream conclusions are recorded in `SPEC-CHANGES.md` §§3–4. Decision 1C's 15 unique `StartNavState` declarations and Decisions 2/3 are recorded in §§5–6. The fixed Solidity target remains to be gated. The `WriteoffMath` fee-floor condition remains a stated premise, as documented below. These documentation repairs preserve the approved frozen statements and do not discharge the pending hypothesis.

This document records the single pending proof obligation introduced on the `unblock` branch to unblock full compilation of the 247-module target cone while preserving sound axioms (`[propext, Classical.choice, Quot.sound]` only; zero `axiom`, `sorry`, `admit`, `native_decide`).

## 1. `Pending.WriteOffInterest`

- **Definition location**: `ParetoCreditVault/Audit/Verity/Source/Pending.lean:43`
- **Restated root theorem**: `ParetoCreditVault.Audit.Verity.Source.Interest1Stop.writeOffDeposit_interest` (`ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:265`)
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
- **Threaded dependents** (take `(hP / hW : Pending.WriteOffInterest)` explicitly):
  1. `ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean`:
     - `writeOffDeposit_interest` (`:265`)
     - `writeOffDeposit_spec` (`:668`)
     - `writeoff_step` (`:745`)
     - `interestStep_sound` (`:753`)
     - `interestTrace_sound` (`:791`)
     - `start_trace_correctEpochInterest` (`:800`)
     - `start_trace_cash_settlement` (`:864`)
     - `start_trace_minted_settlement` (`:905`)
     - `Episode.cash_composition` (`:1123`)
  2. `ParetoCreditVault/Audit/Verity/Source/KeyringBridgeInterest.lean`:
     - `writeoff_step` (`:39`)
     - `interestStep_sound` (`:47`)
     - `interestTrace_sound` (`:85`)
     - `start_trace_correctEpochInterest` (`:94`)
     - `start_trace_cash_settlement` (`:115`)
     - `start_trace_minted_settlement` (`:156`)
  3. `ParetoCreditVault/Audit/Verity/Source/G5Interest.lean`:
     - `interest1_episode_commitment` (`:110`)
     - `interest1_episode_cash_settlement` (`:127`)
     - `interest1_episode_minted_settlement` (`:158`)
     - `interest1_joint_witness` (`:188`)
  4. `ParetoCreditVault/Audit/Verity/Source/Guarantees.lean`:
     - `interest1_episode_cash_settlement` (`:491`)
     - `interest1_episode_minted_settlement` (`:530`)
     - `interest1_episode_witness` (`:568`)
- **Discharge plan for Worker 2**:
  In `Interest1Stop.lean`, peel the `epochPrelude` (`_updateAccounting`) prefix at the start of `writeOffDeposit` using `EpochEnd.updateAccounting_jrnl` and `updateAccounting_preserves_refines` / `updateAccounting_preserves_cdoWired` (and slot frames for `expectedEpochInterest`, `pendingWithdrawFees`, `openingUnclaimedFees`), then step through `_trancheToUnderlyings` and the `expectedEpochInterest` update arithmetic to prove `Pending.WriteOffInterest`. Once proved as a theorem `writeOffInterest_holds : Pending.WriteOffInterest`, instantiate `hW` across the four files above and remove the parameter.

---

## Stated premise: fee floor (WriteoffMath)

This is a stated premise of the `writeOffDeposit` step theorems (not an unproved theorem or pending proof obligation).

### 1. Exact Lean text of `WriteoffMath` before (`6599011a`) and now (`unblock`)

- **Before (`6599011a`, `ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:773-779`)**:
  ```lean
  def WriteoffMath (u : ContractState) (strat : Address) (und : Uint256) : Prop :=
    u.readSlot epochDurationSlot ≠ 0 ∧
    und.val * ((strategyAprValue u strat).val / 100) < Core.Uint256.modulus ∧
    und.val * ((strategyAprValue u strat).val / 100) * (u.readSlot epochDurationSlot).val < Core.Uint256.modulus ∧
    (u.readSlot epochDurationSlot).val + (u.readSlot bufferPeriodSlot).val < Core.Uint256.modulus ∧
    Spec.Units.calcInterestWithApr und.val (strategyAprValue u strat).val (u.readSlot epochDurationSlot).val *
      (u.readSlot epochDurationSlot).val < Core.Uint256.modulus
  ```
- **Now (`unblock`, `ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:652`)**:
  ```lean
  def WriteoffMath (u : ContractState) (_strat : Address) (_und : Uint256) : Prop :=
    (u.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val ≤ (u.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val
  ```

### 2. Declarations carrying `WriteoffMath` (directly or via `InterestStep` / `InterestTrace`) and affected `Guarantees`

- **Direct `WriteoffMath` hypothesis**:
  - `Pending.WriteOffInterest` (`ParetoCreditVault/Audit/Verity/Source/Pending.lean:60` — second conclusion is guarded by `(s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val ≤ (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val → ...`)
  - `Interest1Stop.writeOffDeposit_interest` (`ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:265`, guard at `:281`)
  - `Interest1Stop.writeOffInterest_spec` (`ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:655`, hypothesis `(_hb : WriteoffMath u strat und)` at `:658`)
  - `Interest1Stop.writeOffDeposit_spec` (`ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:668`, hypothesis `(math : WriteoffMath (skimState s tok) strat (trancheToUnderlyingsValue (skimState s tok) amount tr))` at `:672`)
  - `Interest1Stop.InterestStep.writeoff` (`ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:732`, hypothesis `(math : WriteoffMath (skimState s tok) strat (trancheToUnderlyingsValue (skimState s tok) amount tr))` at `:735`)
  - `Interest1Stop.writeoff_step` (`ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:745`, hypothesis `(math : WriteoffMath (skimState s tok) strat (trancheToUnderlyingsValue (skimState s tok) amount tr))` at `:749`)
  - `KeyringBridgeInterest.InterestStep.writeoff` (`ParetoCreditVault/Audit/Verity/Source/KeyringBridgeInterest.lean:26`, hypothesis `(math : WriteoffMath (skimState s tok) strat (trancheToUnderlyingsValue (skimState s tok) amount tr))` at `:29`)
  - `KeyringBridgeInterest.writeoff_step` (`ParetoCreditVault/Audit/Verity/Source/KeyringBridgeInterest.lean:39`, hypothesis `(math : WriteoffMath (skimState s tok) strat (trancheToUnderlyingsValue (skimState s tok) amount tr))` at `:43`)
- **Declarations above them (taking `InterestStep` or `InterestTrace`)**:
  - `Interest1Stop.interestStep_sound` (`ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:753`)
  - `Interest1Stop.InterestTrace` (`ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:784`)
  - `Interest1Stop.interestTrace_sound` (`ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:791`)
  - `Interest1Stop.start_trace_correctEpochInterest` (`ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:800`)
  - `Interest1Stop.start_trace_cash_settlement` (`ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:864`)
  - `Interest1Stop.start_trace_minted_settlement` (`ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:905`)
  - `Interest1Stop.Episode.cash_composition` (`ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:1123`, instantiated on `Episode.trace` without a `writeoff` step)
  - `KeyringBridgeInterest.interestStep_sound` (`ParetoCreditVault/Audit/Verity/Source/KeyringBridgeInterest.lean:47`)
  - `KeyringBridgeInterest.InterestTrace` (`ParetoCreditVault/Audit/Verity/Source/KeyringBridgeInterest.lean:78`)
  - `KeyringBridgeInterest.interestTrace_sound` (`ParetoCreditVault/Audit/Verity/Source/KeyringBridgeInterest.lean:85`)
  - `KeyringBridgeInterest.start_trace_correctEpochInterest` (`ParetoCreditVault/Audit/Verity/Source/KeyringBridgeInterest.lean:94`)
  - `KeyringBridgeInterest.start_trace_cash_settlement` (`ParetoCreditVault/Audit/Verity/Source/KeyringBridgeInterest.lean:115`)
  - `KeyringBridgeInterest.start_trace_minted_settlement` (`ParetoCreditVault/Audit/Verity/Source/KeyringBridgeInterest.lean:156`)
  - `G5Interest.interest1_episode_commitment` (`ParetoCreditVault/Audit/Verity/Source/G5Interest.lean:110`)
  - `G5Interest.interest1_episode_cash_settlement` (`ParetoCreditVault/Audit/Verity/Source/G5Interest.lean:127`)
  - `G5Interest.interest1_episode_minted_settlement` (`ParetoCreditVault/Audit/Verity/Source/G5Interest.lean:158`)
  - `G5Interest.interest1_joint_witness` (`ParetoCreditVault/Audit/Verity/Source/G5Interest.lean:188`, instantiated on `.nil _`)
  - `Guarantees.interest1_episode_cash_settlement` (`ParetoCreditVault/Audit/Verity/Source/Guarantees.lean:491`)
  - `Guarantees.interest1_episode_minted_settlement` (`ParetoCreditVault/Audit/Verity/Source/Guarantees.lean:530`)
  - `Guarantees.interest1_episode_witness` (`ParetoCreditVault/Audit/Verity/Source/Guarantees.lean:568`, instantiated on `.nil _`)
- **Which of the 7 guarantees in `AxiomsTrack/Guarantees.lean` depend on it**:
  - Only **Guarantee 3 (`INTEREST-1`)** (`ParetoCreditVault/Audit/Verity/Source/AxiomsTrack/Guarantees.lean:25-29`): specifically `Guarantees.interest1_episode_cash_settlement` (`:27`) and `Guarantees.interest1_episode_minted_settlement` (`:28`) take an `Interest1Stop.InterestTrace` whose `.writeoff` constructor carries `WriteoffMath` (`Guarantees.interest1_episode_witness` at `:29` uses the empty trace `.nil _`, and `Guarantees.interest1_override_replaces_commitment` at `:26` does not use `InterestTrace`). None of the other 6 guarantees (`PRICE-1`, `APR-1`, `APR0-1`, `LOSS-1`, `RECOVERY-1`, `CLAIM-1`) or `INV-1` depend on `WriteoffMath`.

### 3. What `WriteoffMath` leaves out

- A successful `writeOffDeposit` call from a state with `expectedEpochInterest < pendingWithdrawFees` is outside `InterestStep.writeoff` / `writeOffDeposit_spec`.
- In that regime, the contract **raises** `expectedEpochInterest` to `pendingWithdrawFees` (`writeOffPostExpected u und = F` when `E ≤ F`), which is still covered unconditionally by the first conclusion of `Pending.WriteOffInterest` (`(t.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val = writeOffPostExpected u und`, which is total).

### 4. Why it is believed true whenever `writeOffDeposit` can succeed (Solidity at `2ac4eab34d`)

- `startEpoch` is the only entry point setting `isEpochRunning = true`, and it sets `allowAAWithdrawRequest = allowBBWithdrawRequest = false` and `expectedEpochInterest = pendingWithdrawFees + uint256(adjustedActiveInterest)` (`IdleCDOEpochVariant.sol:246-264`).
- While the epoch is running (`isEpochRunning == true`), nothing re-enables withdraw requests (`restoreOperations` returns early at `IdleCDOEpochVariant.sol:634`), so `requestWithdraw` (`IdleCDOEpochVariant.sol:749, 785`)—the only place that increases `pendingWithdrawFees`—reverts.
- Every mid-epoch write to `expectedEpochInterest` (`depositDuringEpoch` at `:722`, `writeOffDeposit` at `:979-983`, `_stopEpoch` at `:362, 394-395`) preserves `expectedEpochInterest >= pendingWithdrawFees`.
- *(Note: raw `IdleCDOEpochVariant.sol` is not checked into `wt-unblock`; the generated Verity translation in `ParetoCreditVault/Audit/Verity/Source/Cdo/IdleCDOEpochVariant.lean` matches this exact control flow.)*

### 5. Why it is not derived in the proof tree

- None of the transaction-boundary invariants—`InvFacts` (`ParetoCreditVault/Audit/Verity/Source/InvInterface.lean:66`), `ClosureInvD` (`ParetoCreditVault/Audit/Verity/Source/InvariantDefaultPhaseRequests.lean:183`), `EpochClosureInvD` (`ParetoCreditVault/Audit/Verity/Source/InvariantEpochEnd.lean:208`), `CandidateInvD` (`ParetoCreditVault/Audit/Verity/Source/InvariantWitnesses.lean:1964`), `RunningPaused` (`ParetoCreditVault/Audit/Verity/Source/InvariantPreLoss.lean:4526`), `RunningEndDate` (`ParetoCreditVault/Audit/Verity/Source/InvariantEpochEnd.lean:204`), `DefaultPhase` (`ParetoCreditVault/Audit/Verity/Source/InvariantDefaultPhase.lean:18`), or `StopInv` (`ParetoCreditVault/Audit/Verity/Source/Steps/StopFrame.lean:105`)—constrains CDO slot `289` (`expectedEpochInterest`) against slot `294` (`pendingWithdrawFees`).
- `startEpoch_expectedEpochInterest` establishes the floor at epoch start (`ParetoCreditVault/Audit/Verity/Source/Interest1Start.lean:221`; note the prompt cited `:369`, which in our tree is inside the proof body of `startEpoch_expectedEpochInterest` at lines `221-450`), but `InterestStep.request` and `InterestStep.preserve` only track `expectedEpochInterest` (slot `289`) and do not carry `pendingWithdrawFees` (slot `294`) or `allowAAWithdrawRequest` / `allowBBWithdrawRequest` (`1286001` / `1286002`).

### 6. How tested

- Foundry suite `tests/solidity/PendingWriteOffInterest.t.sol` (held by the steward; not present in `wt-unblock`), where `expectedEpochInterest < pendingWithdrawFees` during a running epoch was reachable only by directly seeding storage.

### 7. Status

- **STATED PREMISE** per operator's decision of 15 Nov 10:06Z.
