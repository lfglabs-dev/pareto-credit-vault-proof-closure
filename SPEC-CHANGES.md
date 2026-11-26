# Specification & Statement Changes (`unblock` branch vs `6599011a`)

Baseline for statement comparison: `6599011a703a7d489d230105bb1ec8596a9cd43b`.
Every difference from `6599011a` that is not a pure file move is listed below with its name, `file:line`, commit, exact old text (`6599011a`), exact new text (`unblock`), and reason.

---

## 1. Write-off theorem, definitions, and discharged assumption

### 1.1 Discharge integration
The temporary write-off proposition introduced in `37d7cc0` is removed.
Candidate `aa3eb032f68be63abf85836ff1777749ee77133c` supplies the proof body
ported into the current `Interest1Stop.writeOffDeposit_interest` layout.
The statement below retains the approved post-state formula and guarded
reconciliation. Downstream theorem parameters carrying the former obligation
are removed, while all other premises are retained. Compilation and same-head
gates remain outstanding; this records the source change, not certification.

### 1.2 `Interest1Stop.writeOffBase`, `Interest1Stop.writeOffRawInterest`, `Interest1Stop.writeOffPostExpected` (new helper definitions)
- **Names**:
  - `ParetoCreditVault.Audit.Verity.Source.Interest1Stop.writeOffBase` (`ParetoCreditVault/Audit/Verity/Source/Pending.lean:10`)
  - `ParetoCreditVault.Audit.Verity.Source.Interest1Stop.writeOffRawInterest` (`ParetoCreditVault/Audit/Verity/Source/Pending.lean:16`)
  - `ParetoCreditVault.Audit.Verity.Source.Interest1Stop.writeOffPostExpected` (`ParetoCreditVault/Audit/Verity/Source/Pending.lean:22`)
- **Commit**: `37d7cc0`
- **Old text (`6599011a`)**: *(none — new declarations)*
- **New text (`unblock`, `ParetoCreditVault/Audit/Verity/Source/Pending.lean:10-26`)**:
  ```lean
  def writeOffBase (u : ContractState) : Nat :=
    (u.readSlot IdleCDOEpochVariant.lastNAVAA.slot).val +
      (u.readSlot IdleCDOEpochVariant.lastNAVBB.slot).val +
      (u.readSlot IdleCDOEpochVariant.unclaimedFees.slot).val -
      (u.readSlot IdleCDOEpochVariant.openingUnclaimedFees.slot).val

  def writeOffRawInterest (u : ContractState) (und : Uint256) : Nat :=
    let E := (u.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val
    let F := (u.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val
    if und.val = 0 ∨ E ≤ F then 0
    else (und.val * (E - F)) / writeOffBase u

  def writeOffPostExpected (u : ContractState) (und : Uint256) : Nat :=
    let E := (u.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val
    let F := (u.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val
    let i := writeOffRawInterest u und
    if E ≤ F ∨ E - F ≤ i then F else E - i
  ```
- **Reason**: Express the `440fe500bf` `writeOffDeposit` denominator (`lastNAVAA + lastNAVBB + unclaimedFees - openingUnclaimedFees`), raw proportional interest `(und * (E - F)) / writeOffBase u`, and fee-floored post-state `expectedEpochInterest`.

### 1.3 `Interest1Stop.writeOffInterest`
- **Name**: `ParetoCreditVault.Audit.Verity.Source.Interest1Stop.writeOffInterest`
- **Location**: `ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:262` at `6599011a` → `ParetoCreditVault/Audit/Verity/Source/Pending.lean:28` on `unblock` (commit `37d7cc0`)
- **Old text (`6599011a`, `ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:262-266`)**:
  ```lean
  def writeOffInterest (u : ContractState) (interest : Uint256) (diff : Int256) : Nat :=
    (Verity.toUint256 (Verity.Core.Int256.add (Verity.toInt256 interest) diff)).val *
      ((u.readSlot IdleCDOEpochVariant.epochDuration.slot).val +
        (u.readSlot IdleCDOEpochVariant.bufferPeriod.slot).val) /
      (u.readSlot IdleCDOEpochVariant.epochDuration.slot).val
  ```
- **New text (`unblock`, `ParetoCreditVault/Audit/Verity/Source/Pending.lean:28-31`)**:
  ```lean
  def writeOffInterest (u : ContractState) (und : Uint256) : Nat :=
    let E := (u.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val
    let F := (u.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val
    Nat.min (E - F) (writeOffRawInterest u und)
  ```
- **Reason**: Matches the updated `writeOffDeposit` formula in `440fe500bf`, which deducts `min(E - F, writeOffRawInterest u und)` instead of calling `_calcInterestWithdrawRequest`.

### 1.4 `Interest1Stop.writeOffDeposit_interest`
- **Name**: `ParetoCreditVault.Audit.Verity.Source.Interest1Stop.writeOffDeposit_interest`
- **Location**: `ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:272` at `6599011a` → `ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:265` on `unblock` (commit `37d7cc0`)
- **Old text (`6599011a`, `ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:272-285`)**:
  ```lean
  theorem writeOffDeposit_interest {ctx : Contracts.ExecutableCallContext}
      {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState}
      (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
      (h : IdleCDOEpochVariant.writeOffDeposit ctx amount tr s = .success () t) :
      ∃ U u und interest diff v,
        Jrnl (skimState s tok) U ∧
        IdleCDOEpochVariant._trancheToUnderlyings amount tr U = .success und u ∧
        RefinesPareto ctx u.thisAddress strat tok ∧ CdoWired strat tok aa bb u ∧
        u.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot = s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot ∧
        u.readSlot IdleCDOEpochVariant.epochDuration.slot = s.readSlot IdleCDOEpochVariant.epochDuration.slot ∧
        u.readSlot IdleCDOEpochVariant.bufferPeriod.slot = s.readSlot IdleCDOEpochVariant.bufferPeriod.slot ∧
        IdleCDOEpochVariant._calcInterestWithdrawRequest ctx und tr u = .success (interest, diff) v ∧
        (t.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val + writeOffInterest u interest diff =
          (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val := by
  ```
- **New text (`unblock`, `ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:265-285`)**:
  ```lean
  theorem writeOffDeposit_interest {ctx : Contracts.ExecutableCallContext}
      {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState}
      (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
      (h : IdleCDOEpochVariant.writeOffDeposit ctx amount tr s = .success () t) :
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
            (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val) := by
    -- Proof body ported from aa3eb032; see Interest1Stop.lean.
  ```
- **Reason**: Restated for the `440fe500bf` `writeOffDeposit` body (which runs `_updateAccounting` (`epochPrelude`) before `_trancheToUnderlyings` and uses the fee-floored proportional formula). The integration supplies a proof instead of an assumed obligation.

### 1.5 `Interest1Stop.writeoffSpec`, `Interest1Stop.WriteoffMath`, `Interest1Stop.writeOffInterest_spec`, `Interest1Stop.writeoffPreSpec`
- **Names & Locations**:
  - `Interest1Stop.writeoffSpec`: `ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:769` (`6599011a`) → `:649` (`unblock`), commit `37d7cc0`
  - `Interest1Stop.WriteoffMath`: `ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:773` (`6599011a`) → `:652` (`unblock`), commit `37d7cc0`
  - `Interest1Stop.writeOffInterest_spec`: `ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:781` (`6599011a`) → `:655` (`unblock`), commit `37d7cc0`
  - `Interest1Stop.writeoffPreSpec`: `ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:803` (`6599011a`) → `:663` (`unblock`), commit `37d7cc0`
- **Old text (`6599011a`, `ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:769-804`)**:
  ```lean
  def writeoffSpec (u : ContractState) (strat : Address) (und : Uint256) : Nat :=
    Interest1StopSpec.writeOffEpochInterest und.val (strategyAprValue u strat).val
      (u.readSlot epochDurationSlot).val (u.readSlot bufferPeriodSlot).val

  def WriteoffMath (u : ContractState) (strat : Address) (und : Uint256) : Prop :=
    u.readSlot epochDurationSlot ≠ 0 ∧
    und.val * ((strategyAprValue u strat).val / 100) < Core.Uint256.modulus ∧
    und.val * ((strategyAprValue u strat).val / 100) * (u.readSlot epochDurationSlot).val < Core.Uint256.modulus ∧
    (u.readSlot epochDurationSlot).val + (u.readSlot bufferPeriodSlot).val < Core.Uint256.modulus ∧
    Spec.Units.calcInterestWithApr und.val (strategyAprValue u strat).val (u.readSlot epochDurationSlot).val *
      (u.readSlot epochDurationSlot).val < Core.Uint256.modulus

  theorem writeOffInterest_spec {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
      {u v : ContractState} {und interest : Uint256} {diff : Int256} {tr : Address}
      (href : RefinesPareto ctx u.thisAddress strat tok) (hw : CdoWired strat tok aa bb u)
      (hcalc : IdleCDOEpochVariant._calcInterestWithdrawRequest ctx und tr u = .success (interest, diff) v)
      (hb : WriteoffMath u strat und) : writeOffInterest u interest diff = writeoffSpec u strat und := by
  ...
  def writeoffPreSpec (s : ContractState) (strat tok : Address) (amount : Uint256) (tr : Address) : Nat :=
    writeoffSpec (skimState s tok) strat (trancheToUnderlyingsValue (skimState s tok) amount tr)
  ```
- **New text (`unblock`, `ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:649-664`)**:
  ```lean
  def writeoffSpec (u : ContractState) (_strat : Address) (und : Uint256) : Nat :=
    writeOffInterest u und

  def WriteoffMath (u : ContractState) (_strat : Address) (_und : Uint256) : Prop :=
    (u.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val ≤ (u.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val

  theorem writeOffInterest_spec {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
      {u : ContractState} {und : Uint256} {_tr : Address}
      (_href : RefinesPareto ctx u.thisAddress strat tok) (_hw : CdoWired strat tok aa bb u)
      (_hb : WriteoffMath u strat und) : writeOffInterest u und = writeoffSpec u strat und := by
    rfl

  /-- Write-off amount is the actual saved-price tranche conversion at the
  generated post-skim checkpoint, before calculating independent interest. -/
  def writeoffPreSpec (s : ContractState) (strat tok : Address) (amount : Uint256) (tr : Address) : Nat :=
    writeOffInterest (epochPrelude s strat tok) (trancheToUnderlyingsValue (epochPrelude s strat tok) amount tr)
  ```
- **Reason**: Aligns `writeoffSpec`, `WriteoffMath`, `writeOffInterest_spec`, and `writeoffPreSpec` with the `440fe500bf` `writeOffDeposit` implementation (evaluating on `epochPrelude s strat tok` and requiring the fee-floor premise `pendingWithdrawFees ≤ expectedEpochInterest` for additive interest reduction).

### 1.6 Downstream declarations after removal of the temporary assumption
- **Commits**: `37d7cc0` (`Interest1Stop.lean`) and `81208a2` (`KeyringBridgeInterest.lean`, `G5Interest.lean`, `Guarantees.lean`)
- **Reason**: The temporary assumption threaded by these commits is now removed from all downstream theorem headers and calls. The old/new headers below describe the integrated result; line numbers refer to the historical checkpoints.
- **Exact declaration headers (`6599011a` → `unblock`)**:
  1. `Interest1Stop.writeOffDeposit_spec` (`ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:808` → `:668`):
     - Old: `theorem writeOffDeposit_spec {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}`
     - New: `theorem writeOffDeposit_spec {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}`
  2. `Interest1Stop.writeoff_step` (`ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:879` → `:745`):
     - Old: `theorem writeoff_step {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}`
     - New: `theorem writeoff_step {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}`
  3. `Interest1Stop.interestStep_sound` (`ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:887` → `:753`):
     - Old: `theorem interestStep_sound {strat tok aa bb : Address} {s t : ContractState} {delta : Int}`
     - New: `theorem interestStep_sound {strat tok aa bb : Address} {s t : ContractState} {delta : Int}`
  4. `Interest1Stop.interestTrace_sound` (`ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:925` → `:791`):
     - Old: `theorem interestTrace_sound {strat tok aa bb : Address} {s t : ContractState} {delta : Int}`
     - New: `theorem interestTrace_sound {strat tok aa bb : Address} {s t : ContractState} {delta : Int}`
  5. `Interest1Stop.start_trace_correctEpochInterest` (`ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:934` → `:800`):
     - Old: `theorem start_trace_correctEpochInterest {startCtx : Contracts.ExecutableCallContext}`
     - New: `theorem start_trace_correctEpochInterest {startCtx : Contracts.ExecutableCallContext}`
  6. `Interest1Stop.start_trace_cash_settlement` (`ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:998` → `:864`):
     - Old: `theorem start_trace_cash_settlement {startCtx stopCtx : Contracts.ExecutableCallContext}`
     - New: `theorem start_trace_cash_settlement {startCtx stopCtx : Contracts.ExecutableCallContext}`
  7. `Interest1Stop.start_trace_minted_settlement` (`ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:1039` → `:905`):
     - Old: `theorem start_trace_minted_settlement {startCtx stopCtx : Contracts.ExecutableCallContext}`
     - New: `theorem start_trace_minted_settlement {startCtx stopCtx : Contracts.ExecutableCallContext}`
  8. `Interest1Stop.Episode.cash_composition` (`ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:1257` → `:1123`):
     - Old: `theorem cash_composition :`
     - New: `theorem cash_composition :`
  9. `KeyringBridgeInterest.writeoff_step` (`ParetoCreditVault/Audit/Verity/Source/KeyringBridgeInterest.lean:39` → `:39`):
     - Old: `theorem writeoff_step {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}`
     - New: `theorem writeoff_step {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}`
  10. `KeyringBridgeInterest.interestStep_sound` (`ParetoCreditVault/Audit/Verity/Source/KeyringBridgeInterest.lean:47` → `:47`):
      - Old: `theorem interestStep_sound {strat tok aa bb : Address} {s t : ContractState} {delta : Int}`
      - New: `theorem interestStep_sound {strat tok aa bb : Address} {s t : ContractState} {delta : Int}`
  11. `KeyringBridgeInterest.interestTrace_sound` (`ParetoCreditVault/Audit/Verity/Source/KeyringBridgeInterest.lean:85` → `:85`):
      - Old: `theorem interestTrace_sound {strat tok aa bb : Address} {s t : ContractState} {delta : Int}`
      - New: `theorem interestTrace_sound {strat tok aa bb : Address} {s t : ContractState} {delta : Int}`
  12. `KeyringBridgeInterest.start_trace_correctEpochInterest` (`ParetoCreditVault/Audit/Verity/Source/KeyringBridgeInterest.lean:94` → `:94`):
      - Old: `theorem start_trace_correctEpochInterest {startCtx : Contracts.ExecutableCallContext}`
      - New: `theorem start_trace_correctEpochInterest {startCtx : Contracts.ExecutableCallContext}`
  13. `KeyringBridgeInterest.start_trace_cash_settlement` (`ParetoCreditVault/Audit/Verity/Source/KeyringBridgeInterest.lean:115` → `:115`):
      - Old: `theorem start_trace_cash_settlement {startCtx stopCtx : Contracts.ExecutableCallContext}`
      - New: `theorem start_trace_cash_settlement {startCtx stopCtx : Contracts.ExecutableCallContext}`
  14. `KeyringBridgeInterest.start_trace_minted_settlement` (`ParetoCreditVault/Audit/Verity/Source/KeyringBridgeInterest.lean:156` → `:156`):
      - Old: `theorem start_trace_minted_settlement {startCtx stopCtx : Contracts.ExecutableCallContext}`
      - New: `theorem start_trace_minted_settlement {startCtx stopCtx : Contracts.ExecutableCallContext}`
  15. `G5Interest.interest1_episode_commitment` (`ParetoCreditVault/Audit/Verity/Source/G5Interest.lean:110` → `:110`):
      - Old: `theorem interest1_episode_commitment {startCtx : Contracts.ExecutableCallContext}`
      - New: `theorem interest1_episode_commitment {startCtx : Contracts.ExecutableCallContext}`
  16. `G5Interest.interest1_episode_cash_settlement` (`ParetoCreditVault/Audit/Verity/Source/G5Interest.lean:127` → `:127`):
      - Old: `theorem interest1_episode_cash_settlement {startCtx stopCtx : Contracts.ExecutableCallContext}`
      - New: `theorem interest1_episode_cash_settlement {startCtx stopCtx : Contracts.ExecutableCallContext}`
  17. `G5Interest.interest1_episode_minted_settlement` (`ParetoCreditVault/Audit/Verity/Source/G5Interest.lean:158` → `:158`):
      - Old: `theorem interest1_episode_minted_settlement {startCtx stopCtx : Contracts.ExecutableCallContext}`
      - New: `theorem interest1_episode_minted_settlement {startCtx stopCtx : Contracts.ExecutableCallContext}`
  18. `G5Interest.interest1_joint_witness` (`ParetoCreditVault/Audit/Verity/Source/G5Interest.lean:188` → `:188`):
      - Old: `theorem interest1_joint_witness : ∃ (s started : ContractState),`
      - New: `theorem interest1_joint_witness : ∃ (s started : ContractState),`
  19. `Guarantees.interest1_episode_cash_settlement` (`ParetoCreditVault/Audit/Verity/Source/Guarantees.lean:491` → `:491`):
      - Old: `theorem interest1_episode_cash_settlement`
      - New: `theorem interest1_episode_cash_settlement`
  20. `Guarantees.interest1_episode_minted_settlement` (`ParetoCreditVault/Audit/Verity/Source/Guarantees.lean:530` → `:530`):
      - Old: `theorem interest1_episode_minted_settlement`
      - New: `theorem interest1_episode_minted_settlement`
  21. `Guarantees.interest1_episode_witness` (`ParetoCreditVault/Audit/Verity/Source/Guarantees.lean:568` → `:568`):
      - Old: `theorem interest1_episode_witness :`
      - New: `theorem interest1_episode_witness :`

---

## 2. Other Statement & Declaration Differences from `6599011a`

### (a) `Steps.stop_virtualBalance_frame`
- **Name**: `ParetoCreditVault.Audit.Verity.Source.Steps.stop_virtualBalance_frame`
- **Location**: `ParetoCreditVault/Audit/Verity/Source/Steps/StopFrame.lean:510` (`6599011a`) → `ParetoCreditVault/Audit/Verity/Source/Steps/StopFrame.lean:511` (`unblock`)
- **Commit**: `971e02d` (`971e02dc`)
- **Old text (`6599011a`, `ParetoCreditVault/Audit/Verity/Source/Steps/StopFrame.lean:510-516`)**:
  ```lean
  theorem stop_virtualBalance_frame (ctx : Contracts.ExecutableCallContext) (t0 : Address) :
      Hoare (stopFrm strat tok aa stopKeep) (IdleCDOEpochVariant._virtualBalance ctx t0) := by
    simp -zeta only [IdleCDOEpochVariant._virtualBalance, IdleCDOEpochVariant._trancheSupply]
    repeat' (first
      | exact stop_virtualPriceView_frame _ _
      | exact stop_viewRet
      | hoare_step)
  ```
- **New text (`unblock`, `ParetoCreditVault/Audit/Verity/Source/Steps/StopFrame.lean:511-518`)**:
  ```lean
  theorem stop_virtualBalance_frame (ctx : Contracts.ExecutableCallContext) (t0 : Address) (inst : Bool) :
      Hoare (stopFrm strat tok aa stopKeep) (IdleCDOEpochVariant._virtualBalance ctx t0 inst) := by
    simp -zeta only [IdleCDOEpochVariant._virtualBalance, IdleCDOEpochVariant._trancheSupply]
    repeat' (first
      | exact stop_virtualPriceView_frame _ _
      | exact stop_tranchePrice_frame _
      | exact stop_viewRet
      | hoare_step)
  ```
- **Reason**: `IdleCDOEpochVariant._virtualBalance` gained the `(inst : Bool)` parameter (`_useInstantPrice` flag in `440fe500bf`), so `stop_virtualBalance_frame` takes `(inst : Bool)` and frames both the `_virtualPriceView` and `_tranchePrice` branches.

### (b) `Steps.lastSavedNAVValue` / `Steps.lastSavedNAV_value` in `Steps/EpochOps.lean`
- **Names**:
  - `Steps.lastSavedNAVValue` → `private def epochLastSavedNAVValue` (`ParetoCreditVault/Audit/Verity/Source/Steps/EpochOps.lean:102`)
  - `Steps.lastSavedNAV_value` → `private theorem epochLastSavedNAV_value` (`ParetoCreditVault/Audit/Verity/Source/Steps/EpochOps.lean:106`)
- **Commit**: `971e02d` (`971e02dc`)
- **Old text (`6599011a`, `ParetoCreditVault/Audit/Verity/Source/Steps/EpochOps.lean:102-109`)**:
  ```lean
  def lastSavedNAVValue (s : ContractState) (tr : Address) : Uint256 :=
    if tr = s.readAddrSlot IdleCDOCreditVault.AATranche.slot then s.readSlot lastNAVAASlot
    else s.readSlot lastNAVBBSlot

  theorem lastSavedNAV_value {tr : Address} {s t : ContractState} {v : Uint256}
      (h : IdleCDOEpochVariant._lastSavedNAV tr s = .success v t) :
      v = lastSavedNAVValue s tr ∧ t = s := by
  ```
- **New text (`unblock`, `ParetoCreditVault/Audit/Verity/Source/Steps/EpochOps.lean:102-109`)**:
  ```lean
  private def epochLastSavedNAVValue (s : ContractState) (tr : Address) : Uint256 :=
    if tr = s.readAddrSlot IdleCDOCreditVault.AATranche.slot then s.readSlot lastNAVAASlot
    else s.readSlot lastNAVBBSlot

  private theorem epochLastSavedNAV_value {tr : Address} {s t : ContractState} {v : Uint256}
      (h : IdleCDOEpochVariant._lastSavedNAV tr s = .success v t) :
      v = epochLastSavedNAVValue s tr ∧ t = s := by
  ```
- **Reason**: Two declarations of the same name existed in namespace `Steps` after the module split; the public `Steps.lastSavedNAVValue` (`Steps/AccountingReads.lean:110`) and `Steps.lastSavedNAV_value` (`Steps/AccountingReads.lean:114`) are kept in `Steps/AccountingReads.lean`.

### (c) `Interest1Start.StartNavState`
- **Name**: `ParetoCreditVault.Audit.Verity.Source.Interest1Start.StartNavState`
- **Location**: `ParetoCreditVault/Audit/Verity/Source/Interest1Start.lean:199` (`6599011a` and `unblock`)
- **Commit**: `971e02d` (`971e02dc`)
- **Old text (`6599011a`, `ParetoCreditVault/Audit/Verity/Source/Interest1Start.lean:199-205`)**:
  ```lean
  structure StartNavState (s u : ContractState) : Prop where
    this_eq : u.thisAddress = s.thisAddress
    addr_eq : ∀ n, u.readAddrSlot n = s.readAddrSlot n
    slot_eq : ∀ n, n ≠ IdleCDOEpochVariant.isEpochRunning.slot → n ≠ IdleCDOEpochVariant._paused.slot →
      n ≠ IdleCDOEpochVariant.allowAAWithdrawRequest.slot → n ≠ IdleCDOEpochVariant.allowBBWithdrawRequest.slot →
      u.readSlot n = s.readSlot n
    strategy_world : KeyAgree (fun c => c ≠ (s.readAddrSlot IdleCDOEpochVariant.strategy.slot).toNat) s u
  ```
- **New text (`unblock`, `ParetoCreditVault/Audit/Verity/Source/Interest1Start.lean:199-208`)**:
  ```lean
  structure StartNavState (s u : ContractState) : Prop where
    this_eq : u.thisAddress = s.thisAddress
    addr_eq : ∀ n, u.readAddrSlot n = s.readAddrSlot n
    opening_fees : u.readSlot IdleCDOEpochVariant.openingUnclaimedFees.slot =
      s.readSlot IdleCDOEpochVariant.unclaimedFees.slot
    slot_eq : ∀ n, n ≠ IdleCDOEpochVariant.isEpochRunning.slot → n ≠ IdleCDOEpochVariant._paused.slot →
      n ≠ IdleCDOEpochVariant.allowAAWithdrawRequest.slot → n ≠ IdleCDOEpochVariant.allowBBWithdrawRequest.slot →
      n ≠ IdleCDOEpochVariant.openingUnclaimedFees.slot →
      u.readSlot n = s.readSlot n
    strategy_world : KeyAgree (fun c => c ≠ (s.readAddrSlot IdleCDOEpochVariant.strategy.slot).toNat) s u
  ```
- **Reason** (confirmed in `ParetoCreditVault/Audit/Verity/Source/Cdo/IdleCDOEpochVariant.lean:738-739`): `startEpoch` reads `_unclaimedFees0 ← getStorage unclaimedFees` and writes `setStorage openingUnclaimedFees _unclaimedFees0` before `getContractValue()`, so the old `slot_eq` field described behaviour the model no longer has; the new `opening_fees` field states what `openingUnclaimedFees` becomes and `slot_eq` excludes `openingUnclaimedFees.slot`.

### (d) `G2LossAPR0Witness.actual_pending_values` and `Guarantees` example check
- **Name**: `ParetoCreditVault.Audit.Verity.Source.G2Loss.APR0Witness.actual_pending_values`
  - **Location**: `ParetoCreditVault/Audit/Verity/Source/G2LossAPR0Witness.lean:44` (`6599011a` and `unblock`)
  - **Commit**: `8eb0cec`
  - **Old text (`6599011a`, `ParetoCreditVault/Audit/Verity/Source/G2LossAPR0Witness.lean:44-48`)**:
    ```lean
    theorem actual_pending_values :
        (before.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.pendingWithdraws.slot)).val = 20 ∧
        (G2LossAPR0.stopLossApr0PreparedValues before stratAddr tokAddr).1.val = 14 ∧
        ((G2LossAPR0.stopLossApr0PrefixState before stratAddr tokAddr).storageWords
          (.contractSlot stratAddr.toNat IdleCreditVault.pendingWithdraws.slot)).val = 34 := by decide +kernel
    ```
  - **New text (`unblock`, `ParetoCreditVault/Audit/Verity/Source/G2LossAPR0Witness.lean:44-48`)**:
    ```lean
    theorem actual_pending_values :
        (before.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.pendingWithdraws.slot)).val = 20 ∧
        (G2LossAPR0.stopLossApr0PreparedValues before stratAddr tokAddr).1.val = 0 ∧
        ((G2LossAPR0.stopLossApr0PrefixState before stratAddr tokAddr).storageWords
          (.contractSlot stratAddr.toNat IdleCreditVault.pendingWithdraws.slot)).val = 20 := by decide +kernel
    ```
  - **Reason**: In commit `440fe500bf`, `_beforeStopEpoch` with registered loss (`loss ≠ 0`) sets `expectedEpochInterest = pendingWithdrawFees` (`0` in this witness) before `_strategyPrepareStopEpochWithApr0`, so APR0 net interest is `0` and post-preparation `Q` equals the entry principal `20`.
- **Name**: Unnamed `example` in `Guarantees.lean`
  - **Location**: `ParetoCreditVault/Audit/Verity/Source/Guarantees.lean:705` (`6599011a` and `unblock`)
  - **Commit**: `81208a2`
  - **Old text (`6599011a`, `ParetoCreditVault/Audit/Verity/Source/Guarantees.lean:705-709`)**:
    ```lean
    example : G2LossClosure.positiveNetGainCheck =
        (match IdleCDOCreditVault._virtualPriceAux (2 : Address) 150 140 40 50000 Loss1.bbState with
          | .success (_, gBB) _ => gBB == Core.Int256.ofInt 5
          | .revert _ _ => false) :=
      rfl
    ```
  - **New text (`unblock`, `ParetoCreditVault/Audit/Verity/Source/Guarantees.lean:705-709`)**:
    ```lean
    example : G2LossClosure.positiveNetGainCheck =
        (match IdleCDOCreditVault._virtualPriceAux (2 : Address) 150 140 40 0 Loss1.bbState with
          | .success (_, gBB) _ => gBB == Core.Int256.ofInt 5
          | .revert _ _ => false) :=
      rfl
    ```
  - **Reason**: Matches `G2LossClosure.positiveNetGainCheck` (`G2LossClosure.lean`), where the 5th argument (`mgmtFees`) of `_virtualPriceAux` is `0`.

### (e) Added statements (each new and replacing nothing)
1. **`base_principal_zero`, `epoch_principal_zero`, `ce4_principal_zero`, `legacy_principal_zero`, `stamp_other_zero`**:
   - **Location**: `ParetoCreditVault/Audit/Verity/Source/InvariantCurrentLoss.lean:84, 88, 99, 112, 178`
   - **Commit**: Introduced in `b76c0a4` (`b76c0a46`) inside `Invariant.lean`, then moved into `InvariantCurrentLoss.lean` by `efca009` and adjusted in `d8fd994`.
   - **Old text (`6599011a`)**: *(none — new helper theorems)*
   - **New text (`unblock`, `ParetoCreditVault/Audit/Verity/Source/InvariantCurrentLoss.lean:84, 88, 99, 112, 178-179`)**:
     ```lean
     theorem base_principal_zero (u : Address) (offset : Nat) : cdoBase.storageWords (.scoped 3 (.mapChain 219 [u.toNat] offset)) = 0 := by
     ...
     theorem epoch_principal_zero (u : Address) (offset : Nat) : epochDD.storageWords (.scoped 3 (.mapChain 219 [u.toNat] offset)) = 0 := by
     ...
     theorem ce4_principal_zero (u : Address) (offset : Nat) : CE4Deployed.before.storageWords (.scoped 3 (.mapChain 219 [u.toNat] offset)) = 0 := by
     ...
     theorem legacy_principal_zero (u : Address) (hu : u ≠ user) (offset : Nat) : AprPrepareCE.before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] offset)) = 0 := by
     ...
     theorem stamp_other_zero (u : Address) (hu : u ≠ user) :
         before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) = 0 := by
     ```
   - **Reason**: Decompose the storage lookup chain for APR0 user receipt words (`mapChain 219 [u.toNat] offset`) across the layered counterexample states so `principal_other_zero` and `before_Phase4InvD` elaborate within heartbeat limits.
2. **`Steps.pair_bind_pure`**:
   - **Location**: `ParetoCreditVault/Audit/Verity/Source/Steps/StopEpoch.lean:19`
   - **Commit**: `971e02d` (`971e02dc`)
   - **Old text (`6599011a`)**: *(none in `Steps/StopEpoch.lean`)*
   - **New text (`unblock`, `ParetoCreditVault/Audit/Verity/Source/Steps/StopEpoch.lean:19-20`)**:
     ```lean
     private theorem pair_bind_pure (body : Contract (Uint256 × Uint256)) :
         (do let (a, b) ← body; Pure.pure (a, b)) = body := by
     ```
   - **Reason**: Simplifies the trailing `let (a, b) ← body; pure (a, b)` bind pattern produced by `IdleCreditVault.prepareStopEpochWithApr0`.
3. **`Steps.normalEntryBody` and `Steps.normalEntryBody_factor`**:
   - **Location**: `ParetoCreditVault/Audit/Verity/Source/Steps/StopWitnessStages.lean:23` and `:38`
   - **Commit**: `971e02d` (`971e02dc`)
   - **Old text (`6599011a`)**: *(none — new private helper definition and theorem)*
   - **New text (`unblock`, `ParetoCreditVault/Audit/Verity/Source/Steps/StopWitnessStages.lean:23-40`)**:
     ```lean
     private def normalEntryBody (tail : Address → Uint256 → Contract Unit) : Contract Unit := do
       IdleCDOEpochVariant._checkOnlyOwnerOrManager
       IdleCDOEpochVariant._checkProgrammableBorrowerMode
       let strat ← getStorageAddr IdleCDOEpochVariant.strategy
       let fees ← getStorage IdleCDOEpochVariant.pendingWithdrawFees
       let running ← getStorage IdleCDOEpochVariant.isEpochRunning
       let now ← blockTimestamp
       let endDate ← getStorage IdleCDOEpochVariant.epochEndDate
       if (running == 0 || decide (now < endDate)) = true then
         Contracts.revertCustomError "NotAllowed" []
       else
         let pending ← IdleCDOEpochVariant._pendingInstant
         IdleCDOEpochVariant._checkNotAllowed (pending != 0)
       tail strat fees

     private theorem normalEntryBody_factor (tail : Address → Uint256 → Contract Unit) :
         normalEntryBody tail = (stopNormalEntry >>= fun strat =>
           getStorage IdleCDOEpochVariant.pendingWithdrawFees >>= tail strat) := by
     ```
   - **Reason**: Factors the common normal-stop entry prefix in `stopS0_normal_factor` before unfolding `stopS1`.
4. **`Steps.StopValuesSupport.interest0Entry_factor`**:
   - **Location**: `ParetoCreditVault/Audit/Verity/Source/Steps/StopModeStages.lean:7`
   - **Commit**: `da2f014`
   - **Old text (`6599011a`)**: *(none — new private helper theorem)*
   - **New text (`unblock`, `ParetoCreditVault/Audit/Verity/Source/Steps/StopModeStages.lean:7-23`)**:
     ```lean
     private theorem interest0Entry_factor (tail : Address → Uint256 → Contract Unit) :
         (do
           IdleCDOEpochVariant._checkOnlyOwnerOrManager
           IdleCDOEpochVariant._checkProgrammableBorrowerMode
           let strat ← getStorageAddr IdleCDOEpochVariant.strategy
           let fees ← getStorage IdleCDOEpochVariant.pendingWithdrawFees
           let running ← getStorage IdleCDOEpochVariant.isEpochRunning
           let now ← blockTimestamp
           let endDate ← getStorage IdleCDOEpochVariant.epochEndDate
           if (running == 0 || decide (now < endDate)) = true then
             Contracts.revertCustomError "NotAllowed" []
           else
             let pending ← IdleCDOEpochVariant._pendingInstant
             IdleCDOEpochVariant._checkNotAllowed (pending != 0)
           tail strat fees) =
         (stopNormalEntry >>= fun strat =>
           getStorage IdleCDOEpochVariant.pendingWithdrawFees >>= tail strat) := by
     ```
   - **Reason**: Factors the entry prefix in `stopS0_interest0_factor` without unfolding `stopS1`.

### (f) Tactic macros: `vp_checkpoint_tree` and `claims_run`
1. **`vp_checkpoint_tree`**:
   - **Location**: `ParetoCreditVault/Audit/Verity/Source/InvariantOrdinaryPrice.lean:113`
   - **Commit**: `957e340`
   - **Old text (`6599011a`, `ParetoCreditVault/Audit/Verity/Source/InvariantOrdinaryPrice.lean:112-135`)**:
     ```lean
     set_option hygiene false in
     macro "vp_checkpoint_tree" T0:term : tactic => `(tactic| (
       astepE T hT_mgmt
       subst hT_mgmt
       gaddr A hA
       rw [withCallsRd_readAddrSlot] at hA
       subst hA
       by_cases hAt0 : (tranche == s.readAddrSlot IdleCDOCreditVault.AATranche.slot) = true
       · rw [if_pos hAt0] at h
         astepE bnav hbnav
         subst hbnav
         repeat peelu
         astepE bfProd hbfProd
         astepE bf hbf
         subst hbfProd hbf
         vp_split_checkpoint_aa (Core.Int256.add $T0 (toInt256 mgmtFees))
       · rw [if_neg hAt0] at h
         repeat peelu
         astepE bfProd hbfProd
         astepE bf hbf
         subst hbfProd hbf
         vp_split_checkpoint_bb (Core.Int256.add $T0 (toInt256 mgmtFees))))
     ```
   - **New text (`unblock`, `ParetoCreditVault/Audit/Verity/Source/InvariantOrdinaryPrice.lean:112-134`)**:
     ```lean
     set_option hygiene false in
     macro "vp_checkpoint_tree" T0:term : tactic => `(tactic| (
       astepE T hT_mgmt
       gaddr A hA
       rw [withCallsRd_readAddrSlot] at hA
       subst hA
       by_cases hAt0 : (tranche == s.readAddrSlot IdleCDOCreditVault.AATranche.slot) = true
       · simp only [hAt0, Bool.true_eq, if_true] at h
         astepE bnav hbnav
         subst hbnav
         repeat peelu
         astepE bfProd hbfProd
         astepE bf hbf
         subst hbfProd hbf
         vp_split_checkpoint_aa T
       · simp only [hAt0, Bool.false_eq_true, if_false] at h
         repeat peelu
         astepE bfProd hbfProd
         astepE bf hbf
         subst hbfProd hbf
         vp_split_checkpoint_bb T))
     ```
   - **Reason**: In `_virtualPriceAux`, `T` is now bound by `subI T0 (toInt256 mgmtFees)` rather than `addI T0 (toInt256 mgmtFees)`, so keeping `T` abstract (instead of substituting `hT_mgmt` and passing `Core.Int256.add $T0 (toInt256 mgmtFees)`) lets `vp_split_checkpoint_aa`/`bb` discharge the checkpoint inequality.
2. **`claims_run`**:
   - **Location**: `ParetoCreditVault/Audit/Verity/Source/Steps/Claims.lean:84` (`6599011a`) → `ParetoCreditVault/Audit/Verity/Source/Steps/Claims.lean:85` (`unblock`)
   - **Commit**: `971e02d` (`971e02dc`)
   - **Old text (`6599011a`, `ParetoCreditVault/Audit/Verity/Source/Steps/Claims.lean:83-91`)**:
     ```lean
     set_option hygiene false in
     macro "claims_run" : tactic => `(tactic| repeat' (first
       | with_reducible (exact absurd h revertCustomError_not_success)
       | with_reducible (exact absurd hs revertCustomError_not_success)
       | (exfalso; contradiction)
       | (split at hs; try claims_prim hs)
       | (rw [bindM_success] at h; obtain ⟨_, _, hs, h⟩ := h; try claims_prim hs)
       | (split at h)
       | claims_prim h))
     ```
   - **New text (`unblock`, `ParetoCreditVault/Audit/Verity/Source/Steps/Claims.lean:84-93`)**:
     ```lean
     set_option hygiene false in
     macro "claims_run" : tactic => `(tactic| repeat' (first
       | with_reducible (exact absurd h revertCustomError_not_success)
       | with_reducible (exact absurd hs revertCustomError_not_success)
       | (exfalso; contradiction)
       | (simp only [bind_assoc_c, pure_bind_c] at hs)
       | (split at hs; try claims_prim hs)
       | (rw [bindM_success] at h; obtain ⟨_, _, hs, h⟩ := h; try claims_prim hs)
       | (split at h)
       | claims_prim h))
     ```
   - **Reason**: Inserts `| (simp only [bind_assoc_c, pure_bind_c] at hs)` before `| (split at hs; try claims_prim hs)` so nested monadic binds inside branched `hs` hypotheses associate before splitting.

### (g) Duplicate `Steps.uaBB_withJ` removed
- **Name**: `ParetoCreditVault.Audit.Verity.Source.Steps.uaBB_withJ`
- **Location**: `ParetoCreditVault/Audit/Verity/Source/Steps/CdoDeposit.lean:338` removed; identical copy at `ParetoCreditVault/Audit/Verity/Source/Steps/CdoDeposit.lean:335` remains.
- **Commit**: `971e02d` (`971e02dc`)
- **Old text (`6599011a`, `ParetoCreditVault/Audit/Verity/Source/Steps/CdoDeposit.lean:335-340`)**:
  ```lean
  @[simp] theorem uaBB_withJ (X : ContractState) e c r a b : uaBB (withJ X e c r) a b = uaBB X a b := by
    unfold uaBB; simp only [uaFeeState_withJ, virtualPriceValue_withJ, uaNav_withJ, uaLastNAV_withJ,
      accruedPendingManagementFees_withJ, withJ_readAddrSlot, withJ_readSlot]
  @[simp] theorem uaBB_withJ (X : ContractState) e c r a b : uaBB (withJ X e c r) a b = uaBB X a b := by
    unfold uaBB; simp only [uaFeeState_withJ, virtualPriceValue_withJ, uaNav_withJ, uaLastNAV_withJ,
      withJ_readAddrSlot, withJ_readSlot]
  ```
- **New text (`unblock`, `ParetoCreditVault/Audit/Verity/Source/Steps/CdoDeposit.lean:335-337`)**:
  ```lean
  @[simp] theorem uaBB_withJ (X : ContractState) e c r a b : uaBB (withJ X e c r) a b = uaBB X a b := by
    unfold uaBB; simp only [uaFeeState_withJ, virtualPriceValue_withJ, uaNav_withJ, uaLastNAV_withJ,
      accruedPendingManagementFees_withJ, withJ_readAddrSlot, withJ_readSlot]
  ```
- **Reason**: Removed duplicate declaration of `Steps.uaBB_withJ` at line 338 so the file compiles without a duplicate theorem name error.

### (h) File moves of the `Invariant.lean` split with unchanged statement text
- **Commits**: `971e02d` / `efca009` (`split: Invariant remainder into 8 shards`)
- **Summary**: Pure file moves of declarations out of `Invariant.lean` into shard modules (`InvariantPreLoss.lean`, `InvariantMint.lean`, `InvariantDepositPrereq.lean`, `InvariantCreditDeposit.lean`, `InvariantEpochDeposit.lean`, `InvariantDuringDeposit.lean`, `InvariantBurn.lean`, `InvariantLossPre.lean`, `InvariantDuringLedger.lean`, `InvariantRequestReceipts.lean`, `InvariantClaimInstant.lean`, `InvariantDepositCash.lean`, `InvariantFundedWitnesses.lean`, `InvariantRunningDeposit.lean`, `InvariantClaimClosedPool.lean`, `InvariantCurrentLoss.lean`) with unchanged declaration text (1,206 moved declarations counted by the checker).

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
- **Now (`unblock`, `ParetoCreditVault/Audit/Verity/Source/Interest1Stop.lean:652-653`)**:
  ```lean
  def WriteoffMath (u : ContractState) (_strat : Address) (_und : Uint256) : Prop :=
    (u.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val ≤ (u.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val
  ```

### 2. Declarations carrying `WriteoffMath` (directly or via `InterestStep` / `InterestTrace`) and affected `Guarantees`

- **Direct `WriteoffMath` hypothesis**:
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
- In that regime, the contract **raises** `expectedEpochInterest` to `pendingWithdrawFees` (`writeOffPostExpected u und = F` when `E ≤ F`), which is covered unconditionally by the post-state conclusion of `Interest1Stop.writeOffDeposit_interest` (`(t.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val = writeOffPostExpected u und`, which is total).

### 4. Why it is believed true whenever `writeOffDeposit` can succeed (Solidity at `2ac4eab34d`)

- `startEpoch` is the only entry point setting `isEpochRunning = true`, and it sets `allowAAWithdrawRequest = allowBBWithdrawRequest = false` and `expectedEpochInterest = pendingWithdrawFees + uint256(adjustedActiveInterest)` (`IdleCDOEpochVariant.sol:246-264`).
- While the epoch is running (`isEpochRunning == true`), nothing re-enables withdraw requests (`restoreOperations` returns early at `IdleCDOEpochVariant.sol:634`), so `requestWithdraw` (`IdleCDOEpochVariant.sol:749, 785`)—the only place that increases `pendingWithdrawFees`—reverts.
- Every mid-epoch write to `expectedEpochInterest` (`depositDuringEpoch` at `:722`, `writeOffDeposit` at `:979-983`, `_stopEpoch` at `:362, 394-395`) preserves `expectedEpochInterest >= pendingWithdrawFees`.
- *(Note: raw `IdleCDOEpochVariant.sol` is not checked into `wt-unblock`; the generated Verity translation in `ParetoCreditVault/Audit/Verity/Source/Cdo/IdleCDOEpochVariant.lean` matches this exact control flow.)*

### 5. Why it is not derived in the proof tree

- None of the transaction-boundary invariants—`InvFacts` (`ParetoCreditVault/Audit/Verity/Source/InvInterface.lean:66`), `ClosureInvD` (`ParetoCreditVault/Audit/Verity/Source/InvariantDefaultPhaseRequests.lean:183`), `EpochClosureInvD` (`ParetoCreditVault/Audit/Verity/Source/InvariantEpochEnd.lean:208`), `CandidateInvD` (`ParetoCreditVault/Audit/Verity/Source/InvariantWitnesses.lean:1964`), `RunningPaused` (`ParetoCreditVault/Audit/Verity/Source/InvariantPreLoss.lean:4526`), `RunningEndDate` (`ParetoCreditVault/Audit/Verity/Source/InvariantEpochEnd.lean:204`), `DefaultPhase` (`ParetoCreditVault/Audit/Verity/Source/InvariantDefaultPhase.lean:18`), or `StopInv` (`ParetoCreditVault/Audit/Verity/Source/Steps/StopFrame.lean:105`)—constrains CDO slot `289` (`expectedEpochInterest`) against slot `294` (`pendingWithdrawFees`).
- `startEpoch_expectedEpochInterest` establishes the floor at epoch start (`ParetoCreditVault/Audit/Verity/Source/Interest1Start.lean:221`; note the prompt cited `:369`, which in our tree is inside the proof body of `startEpoch_expectedEpochInterest` at lines `221-450`), but `InterestStep.request` and `InterestStep.preserve` only track `expectedEpochInterest` (slot `289`) and do not carry `pendingWithdrawFees` (slot `294`) or `allowAAWithdrawRequest` / `allowBBWithdrawRequest` (`1286001` / `1286002`).

### 6. How tested

- The write-off Foundry suite held by the steward (absent from the base checkout) reportedly reached `expectedEpochInterest < pendingWithdrawFees` during a running epoch only by directly seeding storage. The integration has not yet received or run that suite.

### 7. Status

- **STATED PREMISE** per operator's decision of 15 Nov 10:06Z.

---

## 3. Controller-approved model-definition port (`Loss1Full`, commit `1e80b783`)

The controller-approved port at `ParetoCreditVault/Audit/Verity/Source/Loss1Full.lean:1821-1831,1836-1853` changes the model definitions used by the negative-loss waterfall. The types are unchanged. `NegativeWaterfallEnabled` now includes the accrued management-fee term, and `BBFirstAccounting` uses the four-argument `accountingNetGain` introduced when `187cd0f4` added `mgmtFees`; the old ill-typed three-argument call and obsolete zero-fee cap are removed. The new BB/AA formulas are management-fee-adjusted and match `trancheGainOf`, including the fee-adjusted BB cap and AA remainder. The universal/kernel proofs remain proofs of the definitions, not hypotheses.

The downstream conclusions are `Loss1Full.accounting_bbFirst`, `Loss1Full.cash_waterfall`, `Loss1Full.mint_waterfall`, `Loss1Full.NegativeWitness.waterfallEnabled`, `Loss1Full.NegativeWitness.waterfallNonvacuous`, `Loss1Full.NegativeMintWitness.waterfallEnabled`, `Loss1Full.NegativeMintWitness.waterfallNonvacuous`, `G2LossClosure.g2_loss_registered_cash_closure`, `G2LossClosure.g2_loss_accounting_waterfall_package`, and `Guarantees.loss1_registered_accounting_and_frame`. This is **not a pending hypothesis**. The fixed Solidity target remains to be gated.

The last three names above are the controller's downstream labels. At the inspected `bcd309f6938d491fb75b379c14209263ad3a54db` source, the corresponding package declarations are named `G2LossClosure.stopEpoch_records_loss_prices_registeredLoss`, `G2LossClosure.loss1_waterfall_and_accounting_conservation`, and `Guarantees.loss1_bb_first_waterfall_and_conservation`; the controller labels are not additional declarations at this head.

Both definition signatures remain `(s : ContractState) (strat tok : Address) : Prop`. The exact replacement body of `BBFirstAccounting` is:

```lean
  let mgmtFees := accruedPendingManagementFees s strat
  let gain := accountingNetGain (uaFeeState s strat tok) (uaNav s strat tok) (uaLastNAV s) mgmtFees
  let bbFee := EVM.Uint256.div (EVM.Uint256.mul mgmtFees (s.readSlot lastNAVBBSlot)) (uaLastNAV s)
  let bbFeeAA := EVM.Uint256.div
    (EVM.Uint256.mul mgmtFees (EVM.Uint256.sub (uaLastNAV s) (s.readSlot lastNAVAASlot)))
    (uaLastNAV s)
  let cap := Core.Int256.sub (toInt256 bbFee) (toInt256 (s.readSlot lastNAVBBSlot))
  let capAA := Core.Int256.sub (toInt256 bbFeeAA)
    (toInt256 (EVM.Uint256.sub (uaLastNAV s) (s.readSlot lastNAVAASlot)))
  let bb := if gain > cap then gain else cap
  let bbAA := if gain > capAA then gain else capAA
  NegativeWaterfallEnabled s strat tok →
    (uaBB s strat tok).2 = Core.Int256.sub bb (toInt256 bbFee) ∧
    (uaAA s strat tok).2 = Core.Int256.sub
      (Core.Int256.ofUint256
        (EVM.Uint256.sub (Core.Int256.toUint256 gain) (Core.Int256.toUint256 bbAA)))
      (toInt256 (EVM.Uint256.sub mgmtFees bbFeeAA))
```

Previously `gain` omitted the final `mgmtFees` argument, `cap` was `Core.Int256.neg (toInt256 (s.readSlot lastNAVBBSlot))`, and the conclusion was `(uaBB s strat tok).2 = bb ∧ (uaAA s strat tok).2 = Core.Int256.sub gain bb`. The enabled predicate likewise changes its last conjunct from the ill-typed `¬ accountingNetGain u (uaNav s strat tok) (uaLastNAV s) > toInt256 0` to `¬ accountingNetGain u (uaNav s strat tok) (uaLastNAV s) mgmtFees > toInt256 0`, with `mgmtFees := accruedPendingManagementFees s strat`. `accounting_bbFirst` is universally quantified over `s`, `strat`, and `tok`; each negative witness establishes the selectors with `decide +kernel` and composes the full-stop conclusion. These are source proof descriptions, not new execution receipts.

## 4. Loss1Full receipts, domain sums, and resolved-state helpers

`Loss1Full` now requires and propagates `hL : loss ≠ 0` through cash/mint receipts and `cash_fullDomain_sums`/`mint_fullDomain_sums`; the normal-loss-zero branches were removed from these registered-loss statements. `ReceiptFrame` normal-state removals accompany that specialization. The added repair helpers are `recovery_prepareResolved`, `runStageCheck_pull_withJ`, `lifecycleScope_prepareResolved`, and `lossStop_prepareResolved`.

Specifically, commit `1e80b783` adds the hypothesis between `hM` and `hReady` in `cash_receipts` (`Loss1Full.lean:1658`), `cash_fullDomain_sums` (`:1681`), `mint_receipts` (`:1708`), and `mint_fullDomain_sums` (`:1731`). Their receipt-equality and sum-equality conclusions remain unchanged, but their domain now excludes loss zero. It deletes `Loss1Full.ReceiptFrame.normalCashState` and `Loss1Full.ReceiptFrame.normalMintState`; the registered-loss `cashState` and `mintState` remain. The cash/minted `receiptsNonvacuous` witnesses supply `(20 : Uint256) ≠ 0` by kernel decision.

New helper locations and introducing commits (paths relative to `ParetoCreditVault/Audit/Verity/Source/`):

| Helper | Location | Commit | Purpose |
| --- | --- | --- | --- |
| `recovery_prepareResolved` | `InvariantRecoveryFrames.lean:227` | `8e35d5c` | Frame the resolved preparation call for recovery. |
| `Loss1Full.Witness.runStageCheck_pull_withJ` | `Loss1Full.lean:778` | `1e80b783` | Show the borrower-pull stage check is unchanged by journal replacement. |
| `lifecycleScope_prepareResolved` | `InvariantEpochLifecycleScope.lean:58` | `cd3aadc` | Frame resolved preparation in lifecycle scope. |
| `lossStop_prepareResolved` | `InvariantLossStopScope.lean:105` | `221a155` | Frame resolved preparation in loss-stop scope. |

## 5. Decision 1C — exact `StartNavState` downstream declarations

The actual source has **15 unique declarations** in the `StartNavState` downstream set (including the defining start theorem):

1. `Interest1Start.startEpoch_expectedEpochInterest`
2. `Interest1Stop.start_trace_correctEpochInterest` (`Interest1Stop.lean:800`)
3. `Interest1Stop.start_trace_cash_settlement` (`Interest1Stop.lean:864`)
4. `Interest1Stop.start_trace_minted_settlement` (`Interest1Stop.lean:905`)
5. `Interest1Stop.Episode.cash_composition` (`Interest1Stop.lean:1123`)
6. `KeyringBridgeInterest.start_trace_correctEpochInterest` (`KeyringBridgeInterest.lean:94`)
7. `KeyringBridgeInterest.start_trace_cash_settlement` (`KeyringBridgeInterest.lean:115`)
8. `KeyringBridgeInterest.start_trace_minted_settlement` (`KeyringBridgeInterest.lean:156`)
9. `G5Interest.interest1_episode_commitment` (`G5Interest.lean:110`)
10. `G5Interest.interest1_episode_cash_settlement` (`G5Interest.lean:127`)
11. `G5Interest.interest1_episode_minted_settlement` (`G5Interest.lean:158`)
12. `G5Interest.interest1_joint_witness` (`G5Interest.lean:188`)
13. `Guarantees.interest1_episode_cash_settlement` (`Guarantees.lean:491`)
14. `Guarantees.interest1_episode_minted_settlement` (`Guarantees.lean:530`)
15. `Guarantees.interest1_episode_witness` (`Guarantees.lean:568`)

This is a declaration count, not an occurrence or group count: 1 + 4 + 3 + 4 + 3 = 15. The defining structure and its documentation comment are excluded. The `interestTrace_sound` declarations do not themselves contain `StartNavState` and are not extra members. The structure change in §2(c) changes the meaning of these conclusions without changing their displayed `StartNavState s u` text.

## 6. Decisions 2/3 — resource controls, shard split, and axiom checks

- Three resource limits are retained as operator-approved listed deviations: `Steps.finalizeDefault_fees` and `Steps.finalizeDefault_unclaimedFees` each retain `maxHeartbeats 4000000` because the baseline attempt did not finish within 66 minutes; `DepositClosure.cashFixedFrm_epoch_mintSharesAtCurrPrice` in `InvariantDepositCash.lean` retains `maxHeartbeats 9600000` because restoring its baseline limit forces a rebuild of `InvariantOrdinaryReserve` that exceeds the 8.5 GB build cap. These resource bounds do not change theorem statements.
- Nine limits were lowered as part of the resource-control repair.
- 116 declarations were moved outside `Elab.async=false`, across 24 shard headers.
- Local irreducibles: `Steps/StopWitnessStages.lean:3` sets `stopS1 stopS2 stopS3 stopS4 stopS5` locally irreducible. Decision 3 also records `epochPrelude`; no `local irreducible` attribute for `epochPrelude` is present in the inspected head, so this item requires controller reconciliation rather than a claim of a source change here.
- Seven stale Keyring `#print axioms` lines were removed by `cee0a25` from `AxiomsTrack/Keyring.lean`: under `Cdo.IdleCDOEpochVariantKeyring`, `epochNumber.eq_1`, `epochNumber_bridge`, `epochNumber_cei_compliant`, `epochNumber_semantic_preservation`, `prepareStopEpochWithApr0Resolved.eq_1`, `prepareStopEpochWithApr0Resolved_bridge`, and `prepareStopEpochWithApr0Resolved_semantic_preservation`. The real wrapper checks were retained; these removals are diagnostic-command cleanup, not deletion of proof declarations.

These record Decisions 2/3, with source discrepancies identified explicitly. The counts of nine lowered limits, 116 moved declarations, and 24 shard headers are the controller's decision inventory, not newly reproduced checker totals.

---

## 7. Fee-floor strengthening (`N = 0` pending hypotheses vs `6599011a` / `383281cc`)

`INTEREST-1` removes the `WriteoffMath` arithmetic/fee-floor premise from `InterestStep.writeoff` and `writeoff_step` (both in `Interest1Stop.lean` and `KeyringBridgeInterest.lean`) and instead threads the running-epoch invariant `FeeFloorInv` (`Pending.lean:43-48`), with all 8 per-function `Pending.FeeFloor*` obligations proved (`N = 0` pending hypotheses; zero `axiom`, zero `sorry`) by `feeFloorStart_proved`, `feeFloorDeposit_proved`, `feeFloorWriteOff_proved`, `feeFloorRequest_proved`, `feeFloorRestore_proved`, `feeFloorPreserve_proved`, `feeFloorStop_proved`, and `feeFloorDefault_proved`.

### 7.1 New definitions in `Pending.lean` and proved theorems in `FeeFloorShardDeposit.lean`, `FeeFloorShardA.lean`, and `Interest1Stop.lean`
- `Interest1Stop.FeeFloorInv`, `Interest1Stop.feeFloorSlot`, `Interest1Stop.feeFloorFrame` (`Pending.lean:43-65`).
- `Pending.FeeFloorStart` (`:83`, proved by `feeFloorStart_proved` in `FeeFloorShardA.lean`), `Pending.FeeFloorDeposit` (`:98`, proved by `feeFloorDeposit_proved` in `FeeFloorShardDeposit.lean`), `Pending.FeeFloorWriteOff` (`:120`, proved by `feeFloorWriteOff_proved` in `Interest1Stop.lean`), `Pending.FeeFloorRequest` (`:134`, proved by `feeFloorRequest_proved` in `Interest1Stop.lean`), `Pending.FeeFloorRestore` (`:155`, proved by `feeFloorRestore_proved` in `FeeFloorShardA.lean`), `Pending.FeeFloorPreserve` (`:165`, proved by `feeFloorPreserve_proved` in `FeeFloorShardA.lean`), `Pending.FeeFloorStop` (`:178`, proved by `feeFloorStop_proved` in `FeeFloorShardA.lean`), `Pending.FeeFloorDefault` (`:188`, proved by `feeFloorDefault_proved` in `FeeFloorShardA.lean`) — full Lean text and contract line mapping in `PENDING.md`.

### 7.2 New helper lemmas in `Interest1Stop.lean`
- `Interest1Stop.writeOffDeposit_running`: extracts `s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0` from a successful `IdleCDOEpochVariant.writeOffDeposit`.
- `Interest1Stop.writeOffDeposit_spec_of_feeFloor`: derives `WriteoffMath (skimState s tok) strat ...` from `FeeFloorInv s` via `writeOffDeposit_running` and `underlyingsTo_frame`, discharging `writeOffDeposit_spec` without assuming `WriteoffMath`.
- `Interest1Stop.tickState_feeFloor`: `tickState` preserves `FeeFloorInv`.
- `feeFloorRequest_proved : Pending.FeeFloorRequest` and `feeFloorWriteOff_proved : Pending.FeeFloorWriteOff`.

### 7.3 Updated inductive/theorem statements vs `6599011a`
1. `Interest1Stop.InterestStep` and `KeyringBridgeInterest.InterestStep`:
   - `writeoff` constructor: **drops** `(math : WriteoffMath (skimState s tok) strat (trancheToUnderlyingsValue (skimState s tok) amount tr))`.
   - Adds `| restore {s t : ContractState} (h : IdleCDOEpochVariant.restoreOperations s = .success () t) : InterestStep strat tok aa bb s t 0`.
   - `preserve` constructor: strengthens `Hoare interestFrame (entry ctx)` to `Hoare feeFloorFrame (entry ctx)`.
2. `Interest1Stop.writeoff_step` and `KeyringBridgeInterest.writeoff_step`:
   - **Drops** `(math : WriteoffMath ...)`.
3. `Interest1Stop.interestStep_sound`, `Interest1Stop.interestTrace_sound`, `KeyringBridgeInterest.interestStep_sound`, `KeyringBridgeInterest.interestTrace_sound`:
   - Take `(hff : FeeFloorInv s)` (with all `Pending.FeeFloor*` obligations discharged internally) and conclude `FeeFloorInv t ∧ ((t.readSlot expectedEpochInterestSlot).val : Int) = ...`.
4. `Interest1Stop.start_trace_correctEpochInterest`, `KeyringBridgeInterest.start_trace_correctEpochInterest`, and `G5Interest.interest1_episode_commitment`:
   - Unconditional (no `Pending.FeeFloor*` parameters) and append `∧ FeeFloorInv stopping` to the existential conclusion.
5. `Interest1Stop.start_trace_cash_settlement`, `Interest1Stop.start_trace_minted_settlement`, `Interest1Stop.Episode.cash_composition`, `KeyringBridgeInterest.start_trace_cash_settlement`, `KeyringBridgeInterest.start_trace_minted_settlement`, `G5Interest.interest1_episode_cash_settlement`, `G5Interest.interest1_episode_minted_settlement`, `Guarantees.interest1_episode_cash_settlement`, and `Guarantees.interest1_episode_minted_settlement`:
   - Unconditional (no `Pending.FeeFloor*` parameters) and append `∧ FeeFloorInv settled` to the existential conclusion, with no `WriteoffMath` premise on any write-off step in `InterestTrace`.
6. `G5Interest.interest1_episode_default_reset` and `Guarantees.interest1_episode_default_reset`:
   - Unconditional theorem recording epoch-ending borrower default (`_handleBorrowerDefault`) re-establishing `FeeFloorInv` via `feeFloorDefault_proved`.
7. `G5Interest.interest1_joint_witness` and `Guarantees.interest1_episode_witness`:
   - Unchanged statement vs `6599011a` / `383281cc` (zero pending hypotheses needed; proved directly from `InvFactsDeploy.Witness.after_InvFacts`, `EpochFreshRunningWitness.start_success`, and `Interest1Start.startEpoch_expectedEpochInterest`).

## 8. `Interest1Start` — `_updateAccounting` in the `startEpoch` prefix (gen2 model)

The regenerated `IdleCDOEpochVariant.startEpoch` runs `_skimDonatedAssets` and then
`_updateAccounting` before the NAV read. The old `StartNavState` compared the NAV-read
state with the raw pre-state, which is false under the new model because accounting
rewrites `unclaimedFees`, `lastNAVAA/BB`, the prices and the strategy world. This is
a **correction, not a weakening**: the frame is now exact against `startPrelude s`
(`= epochPrelude s strat tok` at the pre-state wiring), excluding the same five slots.
The formula statement (`CorrectEpochInterest`) is unchanged: pending fees, duration,
APR and adjustment are outside `AccW`, so they are still read from `s` (proved via
`prelude_slot`).

### 8.1 `Interest1Start.startPrelude` (new), `Interest1Start.startPrelude_eq` (new), `Interest1Start.prelude_slot` (new)
`startPrelude s` is the approved reference state `epochPrelude s strat tok`; it is only a
name that reads `strat`/`tok` from the pre-state's own wiring slots (212/207), so that
`StartNavState s u` keeps its two-argument signature. `startPrelude_eq` proves the
identification: under `CdoWired strat tok aa bb s`, `startPrelude s = epochPrelude s strat tok`.
```lean
def startPrelude (s : ContractState) : ContractState :=
  epochPrelude s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot) (s.readAddrSlot IdleCDOEpochVariant.token.slot)

theorem startPrelude_eq {strat tok aa bb : Address} {s : ContractState}
    (hw : CdoWired strat tok aa bb s) : startPrelude s = epochPrelude s strat tok

theorem prelude_slot {strat tok aa bb : Address} {s : ContractState}
    (hw : CdoWired strat tok aa bb s) (n : Nat) (hn : ¬ AccW (.slot n)) :
    (epochPrelude s strat tok).readSlot n = s.readSlot n
```

### 8.2 `Interest1Start.StartNavState`
- **Old**:
  ```lean
  opening_fees : u.readSlot IdleCDOEpochVariant.openingUnclaimedFees.slot =
    s.readSlot IdleCDOEpochVariant.unclaimedFees.slot
  slot_eq : ∀ n, … → u.readSlot n = s.readSlot n
  strategy_world : KeyAgree (fun c => c ≠ (s.readAddrSlot IdleCDOEpochVariant.strategy.slot).toNat) s u
  ```
- **New**:
  ```lean
  opening_fees : u.readSlot IdleCDOEpochVariant.openingUnclaimedFees.slot =
    (startPrelude s).readSlot IdleCDOEpochVariant.unclaimedFees.slot
  slot_eq : ∀ n, … → u.readSlot n = (startPrelude s).readSlot n
  strategy_world : KeyAgree (fun c => c ≠ (s.readAddrSlot IdleCDOEpochVariant.strategy.slot).toNat) (startPrelude s) u
  ```
  `this_eq` and `addr_eq` are unchanged (still against `s`). The excluded slots are unchanged
  (`isEpochRunning`, `_paused`, `allowAAWithdrawRequest`, `allowBBWithdrawRequest`,
  `openingUnclaimedFees`). `startNavState_latestHarvestBlock` now concludes
  `= (startPrelude s).readSlot latestHarvestBlock`.

### 8.3 `Interest1Start.startEpoch_expectedEpochInterest`
- **Added premises**:
  ```lean
  {strat tok aa bb : Address} (href : RefinesPareto ctx s.thisAddress strat tok)
  (hwS : CdoWired strat tok aa bb s)
  ```
  These are needed to symbolically execute the skim and `_updateAccounting` (the same
  premises `epochUpdateAccounting_success` / `epochPrelude_keep` already use).

### 8.4 Callers (premise propagation only, conclusions unchanged)
- `Interest1Stop` and `KeyringBridgeInterest`: `start_trace_correctEpochInterest`,
  `start_trace_cash_settlement`, `start_trace_minted_settlement` gain
  `{strat₀ tok₀ aa₀ bb₀} (hrefS : RefinesPareto startCtx s.thisAddress strat₀ tok₀) (hwS : CdoWired strat₀ tok₀ aa₀ bb₀ s)`.
- `G5Interest.interest1_episode_{commitment,cash_settlement,minted_settlement}` and
  `Guarantees.interest1_episode_{cash,minted}_settlement` gain
  `(hrefS : RefinesPareto startCtx s.thisAddress (strategyOf s) (tokenOf s))`; `CdoWired` is
  derived from `InvFacts` (`hi.deployment.cdo`).
- Witnesses are discharged with `pareto_refines` (new `Interest1Stop.Episode.initial_this`,
  `G5Interest.after_refines`).
- `FeeFloorShardA.feeFloorStart_proved`: unchanged (it already stepped through the skim and accounting).

## 9. A-P2 CDO token backing — per-entry-point obligations (operator decisions (a) and Gen-2 premises)

New file `Pending`-namespace obligations in `BackingPending.lean`, on the `FeeFloor*` pattern
(one `Prop` per public entry point; each is discharged by a `*_proved` theorem in a
`BackingShard*` file, and `PENDING.md` counts the undischarged ones):

| Obligation | Entry points | Domain |
|---|---|---|
| `BackingAccounting` (B0, existing) | `updateAccounting` | `RefinesPareto`, `CdoWired` |
| `BackingDeploy` (B1) | `Deployment.run` | `Fresh`, address distinctness |
| `BackingDeposit` (B2) | `depositAA`, `depositBB`, `depositDuringEpoch` (base, keyring = 0) and the three keyring-plane variants | `DeploymentWiring`, `RefinesPareto`, **plus** `StratBalLeSupply` |
| `BackingRequest` (B3) | `requestWithdraw` (both planes), `claimWithdrawRequest`, `claimInstantWithdrawRequest` | same, **plus** `RecoveryOpenOrInstant` (requests) / `CdoDoesNotRequestItself` (claims) |
| `BackingWriteOff` (B4) | `writeOffDeposit` | same |
| `BackingStart` (B5) | `startEpoch` | same |
| `BackingStop` (B6) | `stopEpoch`, `stopEpochWithDuration` (with the `_stopEpoch` performance-fee charge) | same |
| `BackingFinalize` (B7) | `finalizeDefault` | same, **plus** `0 < supplyAA` |
| `BackingPreserve` (B8) | any entry with `Hoare backingFrame` | — |

`BackingAll` is their conjunction.

**Finalize premise.** `BackingFinalize.GuardWitness.guarded_step_not_inductive` exhibits a
`DeploymentWiring`/`BackingInv`/`RefinesPareto` pre-state with both tranche supplies zero where
`finalizeDefault` succeeds into `navAA = 1`, `supplyAA = 0`, so `SupplyZeroImpliesNavZero` (and
hence `BackingInv`) fails. `BackingFinalize` therefore assumes the nonempty-tranche premise
`0 < (supplyOf s (aaOf s)).val ∨ 0 < (supplyOf s (bbOf s)).val` on the pre-state. It is implied by
`G5Price.APNonempty` (a conjunct of `G5PriceDomain`), see
`Pending.backingFinalize_premise_of_apNonempty`; no theorem consuming `G5PriceDomain` gains a
hypothesis. The counterexample is kept as the evidence that the premise is necessary.

### 9.1 Gen-2 operator-approved premises (commit `20f325cc`)

Each premise is exactly the hypothesis violated by a kernel-checked counterexample to the
unpremised statement. The unpremised statements are kept in `BackingPending.lean` as
`BackingDepositUnpremised`, `BackingRequestUnpremised` and `BackingFinalizeUnpremised`. The
refutations `backingDeposit_false`, `backingRequest*_false` and `backingFinalize_false` now target
those, so the necessity evidence stays checked.

| Premise | Where | Refuting witness without it | Discharge in practice |
|---|---|---|---|
| `aa ≠ bb` | new field `Steps.CdoWired.aa_ne_bb` (hence `DeploymentWiring.cdo`) | aliased-tranche states in `DepositAliasCE`, `BackingShardAccounting.alias_*`, `BackingShardStart.aliasStart_*`, `BackingShardStop.aliasRunning_*` (B0/B5/B6) | `Deployment.run_*` take `hab : aa ≠ bb` (callers already supplied `htranches`); witnesses check it by `decide +kernel` |
| `StratBalLeSupply s` | B2, all six conjuncts | `BackingShardDeposit.baseCE` / `epochCE` (CDO strategy balance `2^256 − 10`, supply `0`: the 1:1 mint wraps) | ERC-20 conservation of the strategy token |
| `RecoveryOpenOrInstant s` (strategy slot 225 word `= 0` ∨ `epochDuration = 0`; the low-byte form was refuted by `BackingRequestPremiseCE`, slot 225 = 256, because the model's `getStorage defaultRecoveryFinalized` reads the whole word) | B3 `requestWithdraw`, both planes | `BackingShardRequest.request_base_false` / `request_keyring_false` | default recovery not finalized, or instant epochs |
| `Invariant.CdoDoesNotRequestItself s` (`sender ≠ thisAddress`) | B3 `claimWithdrawRequest`, `claimInstantWithdrawRequest`, and (t36) both `requestWithdraw` planes | `BackingShardRequest.claim_false` / `claimInstant_false`; for requests `BackingRequestSelfCE` (CDO self-request: strategy burn+mint to the CDO wraps its balance) | `InvFacts.cdo_no_receipts` |
| `0 < supplyAA` (option (b)) | B7 `finalizeDefault` (replaces `supplyAA ∨ supplyBB`) | `BackingShardFinalize.backingFinalize_false` (AA empty, BB saved NAV 0) | `G5Price.APNonempty` in `G5PriceDomain`; `Pending.backingFinalize_premise_of_apNonempty` shows it strengthens the old premise |

Consequential restatements (no new hypotheses): `DepositAliasCE.wired`/`deployed` →
`not_wired`/`excluded_DeployState`, `depositAA_breaks_RunningInvD` →
`depositAA_alias_breaks_checkpoint`; `BackingShardAccounting.alias_wired` → `alias_not_wired`
with bridges `updateAccountingBacking_of_ne`, `backingAccounting_of_ne`;
`backingStart_of_ne`, `backingStop_of_ne` (Ne-form → `Pending` form).
`InvariantEpochKeyring.entry_wiring` now derives `DeploymentWiring` via
`KeyringBridge.config_deployment` (commit `9078af0d`; it replaces a `decide +kernel` that ran out
of memory).

### 9.2 PRICE-1 `startEpoch` step (commit `7ce50f46`)

Gen-2 `startEpoch` now runs `_skimDonatedAssets` and then `_updateAccounting`
(`IdleCDOEpochVariant` L737–739), so it writes `priceAA`. The former frame lemma
`Steps.startEpoch_priceAA_frame` ("startEpoch leaves `priceAA` unchanged") is false under the new
source and has been **deleted**.

| Item | Before | After |
|---|---|---|
| `G5Price.FullLifecyclePriceStep.startEpoch` | `(call)` only | `(href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (ap2 : lifecycleNoUnregisteredNavDrop ctx s) (call)`: the same two premises every other accounting entry point (`depositAA/BB`, `requestWithdraw`, …) already carries |
| `Steps.startEpoch_price_factors` | frame to the checkpoint | factors `t.priceAA = u.priceAA`, where `u` is the post-`_updateAccounting` state of the skimmed prestate |
| `price1_full_lifecycle_step`, case `startEpoch` | frame (price unchanged) | `startEpoch_price_factors` + `lifecycle_accounting_drop`; it yields the `lifecycleManagementFeeAccrual` disjunct, like the other accounting entries |
| `G5Price.startEpoch_nonvacuous` | `.startEpoch call` | `.startEpoch hrefS hnav call` (`hnav` via `lifecycle_nav_bound_of_formula`, kernel-checked) |

The PRICE-1 conclusion is unchanged. The added premises are the standard A-P1 refinement (`href`) and
A-P2 (`ap2`); `Guarantees.lean` uses `G5Price` only through `G5PriceDomain` (L182) and the
`sourcePriceStep` A-P2 consumer, so no guarantee statement changes (checked by integ-full6).

### 9.3 A-P2 Backing closure (`BackingAll.lean`), backed `PRICE-1` in `Guarantees.lean`, and Gen-2 fixture note

- **Complete A-P2 closure (`0 pending`):** All nine backing obligations B0–B8 are discharged and composed into `BackingAll.backingAll_proved : Pending.BackingAll` and exported as `Guarantees.backing_all_obligations`:
  - B0 (`BackingShardAccountingProof.backingAccounting_proved`, `updateAccounting_backing_ne`),
  - B1 (`BackingShardDeploy.backingDeploy_proved`),
  - B2 (`BackingShardDepositProof.backingDeposit_proved`),
  - B3 (`BackingRequestProof.backingRequest_proved`),
  - B4 (`BackingAll.backingWriteOff_proved`),
  - B5 (`BackingAll.backingStart_proved`),
  - B6 (`BackingShardStopEpochProof.backingStop_proved` via `BackingAccountingCash.updateAccounting_cash`, `BackingStopSteps`, `BackingStopWalk`),
  - B7 (`BackingFinalizeProved.backingFinalize_proved`),
  - B8 (`BackingShardDeploy.backingPreserve_proved`).
- **Backed `PRICE-1` (`Guarantees.price1_backed_lifecycle_episode` & `Guarantees.price1_backed_lifecycle_witness`):**
  - `BackingAll.lifecycle_noUnregisteredNavDropAt_of_backing` and `BackingAll.forced_noUnregisteredNavDropAt_of_backing` discharge `G5Price.NoUnregisteredNavDropAt` directly from `BackingDefs.BackingInv s` and `BackingDefs.stratBalOf s < 2 ^ 255` (which also implies `AP3NavBB s`).
  - `BackingAll.BackedLifecyclePriceStep` covers `depositAA`, `depositBB`, `startEpoch`, `requestWithdraw`, `updateAccounting`, `stopEpochWithDuration` (`loss ≠ 0`), and `finalizeDefault` with **no** per-step A-P2 `NoUnregisteredNavDrop` / `lifecycleNoUnregisteredNavDrop` hypothesis on any arm.
  - `Guarantees.price1_backed_lifecycle_witness` jointly discharges `BackedPriceDomain` and a real generated `depositAA` step forming a `BackedPriceEpisode`.
- **Gen-2 witness fixture adjustment (`06edfa4e`, `G1Apr0JointWitness.lean`):**
  - The support fixture in `G1Apr0JointWitness.lean` sets `fee := 0` (no theorem statement changed), because Gen-2 `_stopEpoch` transfers performance fees to `feeReceiver`, which is unset in that witness fixture and would otherwise revert.

