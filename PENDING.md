# Pending Hypotheses (`N = 0` pending hypotheses)

`INTEREST-1` (`Interest1Stop`, `KeyringBridgeInterest`, `G5Interest`, and
`Guarantees`) is proved **without** the `WriteoffMath` premise on
`InterestStep.writeoff` / `writeoff_step` and **without** any pending
hypotheses (`N = 0`). `Pending.lean` defines the running-epoch invariant
`FeeFloorInv`:

```lean
def FeeFloorInv (s : ContractState) : Prop :=
  s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 →
    s.readSlot IdleCDOEpochVariant.allowAAWithdrawRequest.slot = 0 ∧
    s.readSlot IdleCDOEpochVariant.allowBBWithdrawRequest.slot = 0 ∧
    (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val ≤
      (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val
```

and `Interest1Stop.writeOffDeposit_spec_of_feeFloor` derives
`WriteoffMath (skimState s tok) strat (trancheToUnderlyingsValue (skimState s tok) amount tr)`
directly from `FeeFloorInv s` using `writeOffDeposit_running`
(`IdleCDOEpochVariant.sol` L957: `!isEpochRunning` reverts) and
`underlyingsTo_frame`.

Zero `axiom` and zero `sorry` declarations are used, and all 8 `Pending.FeeFloor*`
propositions defined in `ParetoCreditVault/Audit/Verity/Source/Pending.lean`
are proved as theorems (`feeFloorStart_proved`, `feeFloorDeposit_proved`,
`feeFloorWriteOff_proved`, `feeFloorRequest_proved`, `feeFloorRestore_proved`,
`feeFloorPreserve_proved`, `feeFloorStop_proved`, `feeFloorDefault_proved`) and
folded directly into `Interest1Stop`, `KeyringBridgeInterest`, `G5Interest`, and
`Guarantees`:

## 1. `Pending.FeeFloorStart` — **PROVED** (`feeFloorStart_proved`, `FeeFloorShardA.lean`)
- **Contract lines (`reference/solidity/contracts/IdleCDOEpochVariant.sol`)**:
  `startEpoch()` L234-L306 (specifically L246-L265 setting `isEpochRunning = true`,
  `allowAAWithdrawRequest = false`, `allowBBWithdrawRequest = false`,
  `expectedEpochInterest = pendingWithdrawFees + uint256(adjustedActiveInterest)`,
  and catch path `_handleBorrowerDefault` L292-L294 / L585-L607 setting
  `isEpochRunning = false`).
- **Exact Lean text (`Pending.lean:83-91`)**:
```lean
def FeeFloorStart : Prop :=
  ∀ {ctx : Contracts.ExecutableCallContext} {s started : ContractState},
    s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot →
    s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.token.slot →
    s.readAddrSlot IdleCDOEpochVariant.token.slot ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot →
    s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 →
    StepsStrategy.StratWired s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot) →
    IdleCDOEpochVariant.startEpoch ctx s = .success () started →
    FeeFloorInv started
```

## 2. `Pending.FeeFloorDeposit` — **PROVED** (`feeFloorDeposit_proved`, `FeeFloorShardDeposit.lean`)
- **Contract lines (`reference/solidity/contracts/IdleCDOEpochVariant.sol`)**:
  `depositDuringEpoch(uint256, address)` L664-L727 (specifically L675 checking
  `!isEpochRunning`, L679-L681 zero-amount early return, L722 checked
  `expectedEpochInterest += interest` with `pendingWithdrawFees` and withdraw
  request flags untouched; covers both base and `IdleCDOEpochVariantKeyring`
  planes).
- **Exact Lean text (`Pending.lean:98-113`)**:
```lean
def FeeFloorDeposit : Prop :=
  (∀ {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256},
    RefinesPareto ctx s.thisAddress strat tok →
    CdoWired strat tok aa bb s →
    s.readAddrSlot keyringSlot = zeroAddress →
    FeeFloorInv s →
    IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t →
    FeeFloorInv t) ∧
  (∀ {ctx : Contracts.ExecutableCallContext} {allowed : Keyring.Allowed} {fails : Keyring.Reverts}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256},
    RefinesPareto ctx s.thisAddress strat tok →
    CdoWired strat tok aa bb s →
    FeeFloorInv s →
    IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t →
    FeeFloorInv t)
```

## 3. `Pending.FeeFloorWriteOff` — **PROVED** (`feeFloorWriteOff_proved`, `Interest1Stop.lean`)
- **Contract lines (`reference/solidity/contracts/IdleCDOEpochVariant.sol`)**:
  `writeOffDeposit(uint256, address)` L955-L984 (specifically L957 checking
  `!isEpochRunning` and L979-L983 clamping `expectedEpochInterest` at or above
  `feeFloor = pendingWithdrawFees` while preserving `allowAAWithdrawRequest = 0`,
  `allowBBWithdrawRequest = 0`, and `pendingWithdrawFees`).
- **Exact Lean text (`Pending.lean:120-127`)**:
```lean
def FeeFloorWriteOff : Prop :=
  ∀ {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState},
    RefinesPareto ctx s.thisAddress strat tok →
    CdoWired strat tok aa bb s →
    FeeFloorInv s →
    IdleCDOEpochVariant.writeOffDeposit ctx amount tr s = .success () t →
    FeeFloorInv t
```

## 4. `Pending.FeeFloorRequest` — **PROVED** (`feeFloorRequest_proved`, `Interest1Stop.lean`)
- **Contract lines (`reference/solidity/contracts/IdleCDOEpochVariant.sol`)**:
  `requestWithdraw(uint256, address)` L746-L798 (specifically L748-L751 reverting
  when `_tranche == AATranche ? !allowAAWithdrawRequest : !allowBBWithdrawRequest`,
  which holds whenever `isEpochRunning ≠ 0` under `FeeFloorInv`, and preserving
  `isEpochRunning = 0` when `isEpochRunning = 0`; covers both base and
  `IdleCDOEpochVariantKeyring` planes).
- **Exact Lean text (`Pending.lean:134-149`)**:
```lean
def FeeFloorRequest : Prop :=
  (∀ {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256},
    RefinesPareto ctx s.thisAddress strat tok →
    CdoWired strat tok aa bb s →
    s.readAddrSlot keyringSlot = zeroAddress →
    FeeFloorInv s →
    IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t →
    FeeFloorInv t) ∧
  (∀ {ctx : Contracts.ExecutableCallContext} {allowed : Keyring.Allowed} {fails : Keyring.Reverts}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256},
    RefinesPareto ctx s.thisAddress strat tok →
    CdoWired strat tok aa bb s →
    FeeFloorInv s →
    IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t →
    FeeFloorInv t)
```

## 5. `Pending.FeeFloorRestore` — **PROVED** (`feeFloorRestore_proved`, `FeeFloorShardA.lean`)
- **Contract lines (`reference/solidity/contracts/IdleCDOEpochVariant.sol`)**:
  `restoreOperations()` L627-L640 (specifically L631-L634 setting
  `skipDefaultCheck = false` and returning immediately when `isEpochRunning`
  before reopening `allowAAWithdrawRequest` / `allowBBWithdrawRequest` at
  L637-L638, leaving all five `FeeFloorInv` slots and `expectedEpochInterest`
  intact during a running epoch).
- **Exact Lean text (`Pending.lean:155-160`)**:
```lean
def FeeFloorRestore : Prop :=
  ∀ {s t : ContractState},
    FeeFloorInv s →
    IdleCDOEpochVariant.restoreOperations s = .success () t →
    FeeFloorInv t ∧
    t.readSlot expectedEpochInterestSlot = s.readSlot expectedEpochInterestSlot
```

## 6. `Pending.FeeFloorPreserve` — **PROVED** (`feeFloorPreserve_proved`, `FeeFloorShardA.lean`)
- **Contract lines (`reference/solidity/contracts/IdleCDOEpochVariant.sol`)**:
  Remaining non-epoch-mutating entry points framed by `Hoare feeFloorFrame`
  (`feeFloorSlot`: `isEpochRunning`, `allowAAWithdrawRequest`,
  `allowBBWithdrawRequest`, `pendingWithdrawFees`, `expectedEpochInterest`).
- **Exact Lean text (`Pending.lean:165-172`)**:
```lean
def FeeFloorPreserve : Prop :=
  ∀ {α : Type} {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {value : α}
    (entry : Contracts.ExecutableCallContext → Contract α),
    Hoare feeFloorFrame (entry ctx) →
    FeeFloorInv s →
    entry ctx s = .success value t →
    FeeFloorInv t ∧
    t.readSlot expectedEpochInterestSlot = s.readSlot expectedEpochInterestSlot
```

## 7. `Pending.FeeFloorStop` — **PROVED** (`feeFloorStop_proved`, `FeeFloorShardA.lean`)
- **Contract lines (`reference/solidity/contracts/IdleCDOEpochVariant.sol`)**:
  `_stopEpoch(uint256, uint256, uint256)` L332-L512 (invoked by `stopEpoch` L321-L323
  and `stopEpochWithDuration` L530-L536; clears `isEpochRunning = false` at L482 on
  normal/loss/override completion and at L600 via `_handleBorrowerDefault` in the
  L507-L511 catch path).
- **Exact Lean text (`Pending.lean:178-183`)**:
```lean
def FeeFloorStop : Prop :=
  ∀ {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {apr interest loss : Uint256} {s t : ContractState},
    StopInv strat tok aa s →
    IdleCDOEpochVariant._stopEpoch ctx apr interest loss s = .success () t →
    FeeFloorInv t
```

## 8. `Pending.FeeFloorDefault` — **PROVED** (`feeFloorDefault_proved`, `FeeFloorShardA.lean`)
- **Contract lines (`reference/solidity/contracts/IdleCDOEpochVariant.sol`)**:
  `_handleBorrowerDefault(uint256)` L585-L607 (specifically L600-L604 setting
  `isEpochRunning = false`, `allowAAWithdrawRequest = false`, and
  `allowBBWithdrawRequest = false` across all borrower-default paths).
- **Exact Lean text (`Pending.lean:188-191`)**:
```lean
def FeeFloorDefault : Prop :=
  ∀ {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {s t : ContractState},
    IdleCDOEpochVariant._handleBorrowerDefault ctx amount s = .success () t →
    FeeFloorInv t
```

## Listed resource-limit deviations (unchanged from `383281cc`)
- `DepositClosure.cashFixedFrm_epoch_mintSharesAtCurrPrice` (`InvariantDepositCash.lean`): `maxHeartbeats 9600000`.
- `Steps.finalizeDefault_fees` and `Steps.finalizeDefault_unclaimedFees`: `maxHeartbeats 4000000`.

---

## A-P2 CDO Token Backing (`Pending.BackingAll`, `N = 0` pending obligations)

All 9 A-P2 backing obligations (`Pending.BackingAccounting`, `BackingDeploy`, `BackingDeposit`, `BackingRequest`, `BackingWriteOff`, `BackingStart`, `BackingStop`, `BackingFinalize`, `BackingPreserve`) defined in `ParetoCreditVault/Audit/Verity/Source/BackingPending.lean` and `Pending.lean` are proved with zero `sorry`, zero custom axioms, and zero `native_decide`, composed into `BackingAll.backingAll_proved` (`Guarantees.backing_all_obligations`), and wired into `Guarantees.price1_backed_lifecycle_episode` (eliminating the per-step A-P2 `NoUnregisteredNavDrop` / `lifecycleNoUnregisteredNavDrop` assumption in favor of `BackingDefs.BackingInv` and `stratBalOf s < 2 ^ 255`):

| ID | Obligation | Status | Proof Module & Theorem | Axiom Audit |
|---|---|---|---|---|
| **B0** | `Pending.BackingAccounting` (`updateAccounting`) | **PROVED** | `BackingShardAccountingProof.backingAccounting_proved` (+ `updateAccounting_backing_ne`) | `AxiomsTrack/BackingAccounting.lean` |
| **B1** | `Pending.BackingDeploy` (`Deployment.run`) | **PROVED** | `BackingShardDeploy.backingDeploy_proved` | `AxiomsTrack/BackingDeploy.lean` |
| **B2** | `Pending.BackingDeposit` (`depositAA`/`BB`/`DuringEpoch`, base + keyring, under `StratBalLeSupply`) | **PROVED** | `BackingShardDepositProof.backingDeposit_proved` | `AxiomsTrack/BackingDeposit.lean` |
| **B3** | `Pending.BackingRequest` (`requestWithdraw` base + keyring under `RecoveryOpenOrInstant` ∧ `CdoDoesNotRequestItself`; claims under `CdoDoesNotRequestItself`) | **PROVED** | `BackingRequestProof.backingRequest_proved` | `AxiomsTrack/BackingRequest.lean` |
| **B4** | `Pending.BackingWriteOff` (`writeOffDeposit`) | **PROVED** | `BackingAll.backingWriteOff_proved` (via `BackingShardWriteOff.backingWriteOff_proved_of` + B0) | `AxiomsTrack/BackingAll.lean` |
| **B5** | `Pending.BackingStart` (`startEpoch`) | **PROVED** | `BackingAll.backingStart_proved` (via `BackingShardStopProof.backingStart_proved_of` + B0) | `AxiomsTrack/BackingAll.lean` |
| **B6** | `Pending.BackingStop` (`stopEpoch`, `stopEpochWithDuration`) | **PROVED** | `BackingShardStopEpochProof.backingStop_proved` (via `BackingAccountingCash`, `BackingStopSteps`, `BackingStopWalk`) | `AxiomsTrack/BackingStopEpoch.lean` |
| **B7** | `Pending.BackingFinalize` (`finalizeDefault`, under `0 < supplyAA`) | **PROVED** | `BackingFinalizeProved.backingFinalize_proved` | `AxiomsTrack/BackingFinalize2.lean` |
| **B8** | `Pending.BackingPreserve` (framed entries via `Hoare backingFrame`) | **PROVED** | `BackingShardDeploy.backingPreserve_proved` | `AxiomsTrack/BackingDeploy.lean` |
| **All** | `Pending.BackingAll` + backed `PRICE-1` | **PROVED** | `Guarantees.backing_all_obligations`, `Guarantees.price1_backed_lifecycle_episode`, `Guarantees.price1_backed_lifecycle_witness` | `AxiomsTrack/BackingAll.lean`, `AxiomsTrack/Guarantees.lean` |
