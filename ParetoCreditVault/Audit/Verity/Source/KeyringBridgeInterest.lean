import ParetoCreditVault.Audit.Verity.Source.KeyringBridgeProjections
import ParetoCreditVault.Audit.Verity.Source.Interest1Stop

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
namespace ParetoCreditVault.Audit.Verity.Source.KeyringBridgeInterest
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps StepsCdo Interest1Stop

inductive InterestStep (strat tok aa bb : Address) : ContractState → ContractState → Int → Prop where
  | tick {s : ContractState} (now : Uint256) (caller : Address)
      (monotone : s.blockTimestamp.val ≤ now.val) :
      InterestStep strat tok aa bb s (tickState s now caller) 0
  | deposit {ctx : Contracts.ExecutableCallContext} {allowed : Keyring.Allowed} {fails : Keyring.Reverts} {s t : ContractState}
      {amount : Uint256} {tr : Address} {v : Uint256}
      (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
      (math : DepositMath s strat tok amount)
      (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) :
      InterestStep strat tok aa bb s t (depositSpec s strat tok amount : Int)
  | request {ctx : Contracts.ExecutableCallContext} {allowed : Keyring.Allowed} {fails : Keyring.Reverts} {s t : ContractState}
      {amount : Uint256} {tr : Address} {v : Uint256}
      (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
      (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) :
      InterestStep strat tok aa bb s t 0
  | writeoff {ctx : Contracts.ExecutableCallContext} {s t : ContractState}
      {amount : Uint256} {tr : Address}
      (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
      (math : WriteoffMath (skimState s tok) strat (trancheToUnderlyingsValue (skimState s tok) amount tr))
      (h : IdleCDOEpochVariant.writeOffDeposit ctx amount tr s = .success () t) :
      InterestStep strat tok aa bb s t (-(writeoffPreSpec s strat tok amount tr : Int))
  | preserve {α : Type} {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {value : α}
      (entry : Contracts.ExecutableCallContext → Contract α)
      (frame : Hoare interestFrame (entry ctx))
      (h : entry ctx s = .success value t) : InterestStep strat tok aa bb s t 0

/-- The write-off constructor uses only genuine generated success, wiring,
and explicit arithmetic bounds at its fixed post-skim input checkpoint. -/
theorem writeoff_step (_hP : Pending.WriteOffInterest) {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant.writeOffDeposit ctx amount tr s = .success () t)
    (math : WriteoffMath (skimState s tok) strat (trancheToUnderlyingsValue (skimState s tok) amount tr)) :
    InterestStep strat tok aa bb s t (-(writeoffPreSpec s strat tok amount tr : Int)) :=
  InterestStep.writeoff href hw math h

theorem interestStep_sound (hP : Pending.WriteOffInterest) {strat tok aa bb : Address} {s t : ContractState} {delta : Int}
    (h : InterestStep strat tok aa bb s t delta) :
    ((t.readSlot expectedEpochInterestSlot).val : Int) = (s.readSlot expectedEpochInterestSlot).val + delta := by
  cases h with
  | tick => rfl
  | @deposit ctx allowed fails s t amount tr v href hw math h =>
    have he := KeyringBridge.depositDuringEpoch_expectedEpochInterest allowed fails href hw h
    rw [received_expectedInterest _ _ _ _ _ _ hw] at he
    by_cases hz : amount = 0
    · subst amount
      simp [depositSpec, Interest1StopSpec.depositEpochInterest, Spec.Units.calcInterestWithApr] at *
      exact he
    · obtain ⟨ht, hb, ha⟩ := math hz
      rw [if_neg (by simpa using hz)] at he
      have hd := ddInterest_spec s strat tok amount ht hb
      have hadd : (EVM.Uint256.add (s.readSlot expectedEpochInterestSlot)
          (ddInterest (ddReceived s strat tok amount) strat amount s.blockTimestamp)).val =
          (s.readSlot expectedEpochInterestSlot).val + depositSpec s strat tok amount := by
        change (_ + _ : Uint256).val = _
        rw [Core.Uint256.add_eq_of_lt (by rw [hd]; exact ha), hd]
      rw [he, hadd]; omega
  | @request ctx allowed fails s t amount tr v href hw h =>
    rw [KeyringBridge.cdo_requestWithdraw_expectedEpochInterest allowed fails href hw h]; omega
  | writeoff href hw math h =>
    have hd := writeOffDeposit_spec hP href hw h math
    omega
  | preserve entry frame h =>
    have he := (frame s _ t trivial h).1
    change t.readSlot expectedEpochInterestSlot = s.readSlot expectedEpochInterestSlot at he
    rw [he]; omega

inductive InterestTrace (strat tok aa bb : Address) : ContractState → ContractState → Int → Prop where
  | nil (s : ContractState) : InterestTrace strat tok aa bb s s 0
  | cons {s u t : ContractState} {d rest : Int}
      (step : InterestStep strat tok aa bb s u d)
      (tail : InterestTrace strat tok aa bb u t rest) :
      InterestTrace strat tok aa bb s t (d + rest)

theorem interestTrace_sound (hP : Pending.WriteOffInterest) {strat tok aa bb : Address} {s t : ContractState} {delta : Int}
    (h : InterestTrace strat tok aa bb s t delta) :
    ((t.readSlot expectedEpochInterestSlot).val : Int) = (s.readSlot expectedEpochInterestSlot).val + delta := by
  induction h with
  | nil => omega
  | cons step tail ih => have hs := interestStep_sound hP step; omega

/-- Forward specification: the stopping commitment is spec(start) plus the
sum of independently specified deltas, with no reconstructed start argument. -/
theorem start_trace_correctEpochInterest (hP : Pending.WriteOffInterest) {startCtx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {s started stopping : ContractState} {delta : Int}
    (hne_s : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (hne_t : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.token.slot)
    (hts : s.readAddrSlot IdleCDOEpochVariant.token.slot ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (hw : StepsStrategy.StratWired s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot))
    (hstart : IdleCDOEpochVariant.startEpoch startCtx s = .success () started)
    (htrace : InterestTrace strat tok aa bb started stopping delta) :
    ∃ u nav u', Interest1Start.StartNavState s u ∧
      IdleCDOEpochVariant.getContractValue startCtx u = .success nav u' ∧
      ((stopping.readSlot expectedEpochInterestSlot).val : Int) =
        (Spec.startEpochExpectedInterest (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val
          nav.val (Interest1.strategyApr s).val (s.readSlot epochDurationSlot).val (Interest1.adjustmentOf s) : Int) + delta ∧
      Interest1.adjustmentOf started = 0 := by
  obtain ⟨u, nav, u', hu, hv, hs⟩ := Interest1Start.startEpoch_expectedEpochInterest
    s started startCtx hne_s hne_t hts hpb hw hstart
  have ht := interestTrace_sound hP htrace
  exact ⟨u, nav, u', hu, hv, by rw [ht, hs.1], hs.2⟩


theorem start_trace_cash_settlement (hW : Pending.WriteOffInterest) {startCtx stopCtx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {s started stopping settled : ContractState} {delta : Int} {apr : Uint256}
    (hne_s : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (hne_t : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.token.slot)
    (hts : s.readAddrSlot IdleCDOEpochVariant.token.slot ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (hw : StepsStrategy.StratWired s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot))
    (hstart : IdleCDOEpochVariant.startEpoch startCtx s = .success () started)
    (htrace : InterestTrace strat tok aa bb started stopping delta)
    (href : RefinesPareto stopCtx stopping.thisAddress strat tok) (hI : StopInv strat tok aa stopping)
    (hST : stopping.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok stopping strat IdleCreditVault.idleCDO.slot = stopping.thisAddress)
    (hUT : strat ≠ stratTok stopping strat IdleCreditVault.underlyingToken.slot)
    (hP : stopping.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : stopping.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hReady : StopNormalCashPullReady stopCtx stopping strat tok)
    (h : IdleCDOEpochVariant._stopEpoch stopCtx apr 0 0 stopping = .success () settled) :
    ∃ u nav u', Interest1Start.StartNavState s u ∧
      IdleCDOEpochVariant.getContractValue startCtx u = .success nav u' ∧
      Interest1StopSpec.CorrectEpochSettlement
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val nav.val (Interest1.strategyApr s).val
        (s.readSlot epochDurationSlot).val (Interest1.adjustmentOf s)
        (started.readSlot expectedEpochInterestSlot).val
        (settled.readSlot IdleCDOEpochVariant.lastEpochInterest.slot).val
        (Interest1.adjustmentOf started) delta (cashChargedFees (stopPullState (stopNormalCashPrefixState stopping strat tok) strat (EVM.Uint256.add (stopping.readSlot expectedEpochInterestSlot) (stopping.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))) strat tok (stopping.readSlot expectedEpochInterestSlot) (stopping.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) := by
  obtain ⟨u, nav, u', hu, hv, hs, hadj⟩ := start_trace_correctEpochInterest hW
    hne_s hne_t hts hpb hw hstart htrace
  have he := stopEpoch_cash_interest href hI hST hC hUT hP hM hReady h
  have ht := interestTrace_sound hW htrace
  refine ⟨u, nav, u', hu, hv, ?_, ?_⟩
  · exact ⟨by omega, hadj⟩
  ·
    rw [he, cashNet_spec]
    change (stopping.readSlot expectedEpochInterestSlot).val - (cashChargedFees (stopPullState (stopNormalCashPrefixState stopping strat tok) strat (EVM.Uint256.add (stopping.readSlot expectedEpochInterestSlot) (stopping.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))) strat tok (stopping.readSlot expectedEpochInterestSlot) (stopping.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) =
      ((Spec.startEpochExpectedInterest (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val
        nav.val (Interest1.strategyApr s).val (s.readSlot epochDurationSlot).val (Interest1.adjustmentOf s) : Int) +
          delta - (cashChargedFees (stopPullState (stopNormalCashPrefixState stopping strat tok) strat (EVM.Uint256.add (stopping.readSlot expectedEpochInterestSlot) (stopping.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))) strat tok (stopping.readSlot expectedEpochInterestSlot) (stopping.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot))).toNat
    rw [← hs]
    omega

/-- Pairs the unchanged start predicate with the local independent formula on the ACTUAL STOP interest slot. -/
theorem start_trace_minted_settlement (hW : Pending.WriteOffInterest) {startCtx stopCtx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {s started stopping settled : ContractState} {delta : Int} {apr : Uint256}
    (hne_s : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (hne_t : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.token.slot)
    (hts : s.readAddrSlot IdleCDOEpochVariant.token.slot ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (hw : StepsStrategy.StratWired s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot))
    (hstart : IdleCDOEpochVariant.startEpoch startCtx s = .success () started)
    (htrace : InterestTrace strat tok aa bb started stopping delta)
    (href : RefinesPareto stopCtx stopping.thisAddress strat tok) (hI : StopInv strat tok aa stopping)
    (hST : stopping.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok stopping strat IdleCreditVault.idleCDO.slot = stopping.thisAddress)
    (hUT : strat ≠ stratTok stopping strat IdleCreditVault.underlyingToken.slot)
    (hP : stopping.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : stopping.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hReady : StopNormalMintPullReady stopCtx stopping strat tok)
    (h : IdleCDOEpochVariant._stopEpoch stopCtx apr 0 0 stopping = .success () settled) :
    ∃ u nav u', Interest1Start.StartNavState s u ∧
      IdleCDOEpochVariant.getContractValue startCtx u = .success nav u' ∧
      Interest1StopSpec.CorrectEpochSettlement
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val nav.val (Interest1.strategyApr s).val
        (s.readSlot epochDurationSlot).val (Interest1.adjustmentOf s)
        (started.readSlot expectedEpochInterestSlot).val
        (settled.readSlot IdleCDOEpochVariant.lastEpochInterest.slot).val
        (Interest1.adjustmentOf started) delta (mintChargedFees (stopPullState (stopNormalCashPrefixState stopping strat tok) strat (EVM.Uint256.add 0 (stopping.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))) strat tok (stopping.readSlot expectedEpochInterestSlot) (stopping.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) := by
  obtain ⟨u, nav, u', hu, hv, hs, hadj⟩ := start_trace_correctEpochInterest hW
    hne_s hne_t hts hpb hw hstart htrace
  have he := stopEpoch_minted_interest href hI hST hC hUT hP hM hReady h
  have ht := interestTrace_sound hW htrace
  refine ⟨u, nav, u', hu, hv, ?_, ?_⟩
  · exact ⟨by omega, hadj⟩
  ·
    rw [he, mintNet_spec]
    change (stopping.readSlot expectedEpochInterestSlot).val - (mintChargedFees (stopPullState (stopNormalCashPrefixState stopping strat tok) strat (EVM.Uint256.add 0 (stopping.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))) strat tok (stopping.readSlot expectedEpochInterestSlot) (stopping.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) =
      ((Spec.startEpochExpectedInterest (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val
        nav.val (Interest1.strategyApr s).val (s.readSlot epochDurationSlot).val (Interest1.adjustmentOf s) : Int) +
          delta - (mintChargedFees (stopPullState (stopNormalCashPrefixState stopping strat tok) strat (EVM.Uint256.add 0 (stopping.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))) strat tok (stopping.readSlot expectedEpochInterestSlot) (stopping.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot))).toNat
    rw [← hs]
    omega


end ParetoCreditVault.Audit.Verity.Source.KeyringBridgeInterest
