import ParetoCreditVault.Audit.Verity.Source.InvFinalizeCdoLift

/-! Replay of the merged `Steps.finalizeDefault_success` exposing the actual
generated strategy hop run (needed to apply strategy-level results). -/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Verity.Source.ClaimCore
open ParetoCreditVault.Audit.Verity.Source.Cdo

set_option maxHeartbeats 4000000 in
theorem finalizeDefault_success_hop {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {s t : ContractState} {amount : Uint256} {source : Address} {u : Unit}
    (href : RefinesPareto ctx s.thisAddress strat tok)
    (hI : StepsCdo.CdoInv strat tok s) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success u t) :
    ∃ a d z : ContractState, ∃ bb : Uint256,
      Jrnl s a ∧ Jrnl (skimState a tok) d ∧
      IdleCDOEpochVariant._skimDonatedAssets ctx a = .success () d ∧
      d.thisAddress = s.thisAddress ∧
      (d.enterHop d.thisAddress strat).readAddrSlot 205 = d.thisAddress ∧
      (d.enterHop d.thisAddress strat).readAddrSlot 204 = tok ∧
      IdleCreditVault.finalizeDefaultRecovery ctx amount source (d.enterHop d.thisAddress strat) = .success bb z ∧
      Jrnl (defaultAprState (defaultEpochTail (forcedAccountingState
        (defaultAccountingSeed (d.exitHop z d.thisAddress strat) strat bb) strat tok)) strat) t := by
  simp only [IdleCDOEpochVariant.finalizeDefault,IdleCDOEpochVariant._strategyFinalizeDefaultRecovery,
    bind_assoc_c,pure_bind_c] at h
  peel auth a hauth
  have hc := hoare_result (_checkOnlyOwnerOrManager_frame strat tok FinalizeCdoKeep) hauth hI
  have hAuthState := stopEpoch_authorize_state s a (by cases auth; exact hauth)
  obtain ⟨rd,hA⟩ := hAuthState
  have jAuth : Jrnl s a := by rw [hA]; rfl
  have hwA : CdoWired strat tok aa bb a := by
    rw [hA]
    exact hw.withJ' (e := s.events) (c := s.calls) (r := rd)
  have hrefA : RefinesPareto ctx a.thisAddress strat tok := by simpa only [hA] using href
  peel skim d hskim
  have jSkim := skim_success hrefA hwA hskim
  have hk := hoare_result (_skimDonatedAssets_frame strat tok FinalizeCdoKeep ctx) hskim hc.2
  peel target q1 htarget
  obtain ⟨hv,hq1⟩ := getStorageAddr_inv htarget
  subst q1
  have heTarget : target = strat := hv.trans hk.2.strat_eq
  clear hv
  subst target
  peel bbNAV m hrecover
  have hr := hoare_result (StepsCdo.cdo_hop_strategy (strat := strat) (tok := tok)
    (keep := FinalizeCdoKeep) (fun x => finalizeDefaultRecovery_wiring_frame x ctx amount source)) hrecover hk.2
  obtain ⟨z,hz,hm⟩ := (hopCall_success hk.2.this_ne_strat).mp hrecover
  have hthisD : d.thisAddress = s.thisAddress := hk.1.this_eq.trans hc.1.this_eq
  have hdKeep : AddrKeep a d := by
    obtain ⟨e,c,r,hd⟩ := jSkim.exists'
    rw [hd]
    exact (keep_underlyingsTo a _ _ (fun e => hwA.ne_tok (Core.Address.toNat_injective _ _
      (e.trans (congrArg Core.Address.toNat hwA.tok_eq))))).trans (keep_withJ _ e c r)
  have hwD := hwA.of_keep hdKeep
  have hAddrC : (d.enterHop d.thisAddress strat).readAddrSlot 205 = d.thisAddress :=
    (enteredAddr d d.thisAddress strat 205).trans hwD.strat_cdo
  have hAddrU : (d.enterHop d.thisAddress strat).readAddrSlot 204 = tok :=
    (enteredAddr d d.thisAddress strat 204).trans hwD.strat_tok
  have hAddrS : (d.enterHop d.thisAddress strat).thisAddress = strat := rfl
  have hrefR : RefinesPareto ctx ((d.enterHop d.thisAddress strat).readAddrSlot 205)
      (d.enterHop d.thisAddress strat).thisAddress ((d.enterHop d.thisAddress strat).readAddrSlot 204) := by
    rw [hAddrC,hAddrU,hAddrS,hthisD]
    exact href
  have hp := finalizeDefaultRecovery_success hrefR
    (by simpa only [hAddrS,hAddrC] using hk.2.this_ne_strat.symm)
    (by simpa only [hAddrS,hAddrU] using
      fun e => hw.strat_ne_tok (Core.Address.toNat_injective _ _ e)) hz
  simp only [IdleCDOEpochVariant.fee,IdleCDOEpochVariant.managementFee,
    IdleCDOEpochVariant.pendingManagementFees,
    IdleCDOEpochVariant.unclaimedFees,IdleCDOEpochVariant.latestHarvestBlock,
    IdleCDOEpochVariant.lastNAVAA,IdleCDOEpochVariant.lastNAVBB,IdleCDOEpochVariant.strategyToken,
    IdleCDOEpochVariant.expectedEpochInterest,IdleCDOEpochVariant.pendingWithdrawFees,
    IdleCDOEpochVariant.allowAAWithdrawRequest,IdleCDOEpochVariant.allowBBWithdrawRequest,
    IdleCDOEpochVariant.allowInstantWithdraw,IdleCDOEpochVariant.disableInstantWithdraw,
    IdleCDOEpochVariant.epochDuration,IdleCDOEpochVariant.epochEndDate] at h
  default_set
  default_set
  default_set
  default_set
  peel now qtime htime
  obtain ⟨hv,hqt⟩ := blockTimestamp_inv htime
  subst qtime
  subst now
  default_set
  default_set
  peel strategyToken qr hsToken
  obtain ⟨hv,hqr⟩ := getStorageAddr_inv hsToken
  subst qr
  have hsTok : strategyToken = strat := by
    rw [hv]
    simp only [readAddrSlot_writeSlot]
    rw [hr.1.addr_eq,hk.1.addr_eq,hc.1.addr_eq]
    exact hw.stratTok_eq
  clear hv
  subst strategyToken
  peel balance p hbalance
  have hb0 := accounting_strategyBalance_value (strat := strat) (tok := tok) href (h := hbalance)
  have hb := hb0 (by simpa [ContractState.writeSlot,ContractState.withStorageWords] using hr.2.this_ne_strat)
    hw.strat_ne_tok
  obtain ⟨hval,c,r,hpstate⟩ := hb
  subst p
  have hv : balance = m.storageWords (.scoped strat.toNat (.map 101 m.thisAddress)) := by
    simpa [ContractState.writeSlot,ContractState.withStorageWords] using hval
  clear hval
  subst balance
  peel navAA qnav hnav
  have hSeedBound := checkedSub_bound (subU_success.mp hnav).1
  claims_prim hnav
  default_set
  peel forced f hForce
  change IdleCDOEpochVariant._forceUpdateAccounting ctx
    (withJ (defaultAccountingSeed m strat bbNAV) m.events c r) = .success forced f at hForce
  have hSeedI : StepsCdo.CdoInv strat tok (withJ (defaultAccountingSeed m strat bbNAV) m.events c r) := by
    repeat' (first | exact hr.2 | apply cdoInv_withCallsRd | (apply cdoInv_writeSlot; on_goal 1 => decide))
  have hForceFrame := hoare_result (_forceUpdateAccounting_frame strat tok ctx) hForce hSeedI
  have hj0 := forceAccounting_success href (h := hForce)
  have hj := hj0 hSeedI.this_ne_strat hSeedI.this_ne_tok hw.strat_ne_tok
    (by simp only [withJ_readAddrSlot,defaultAccountingSeed,readAddrSlot_writeSlot];
        rw [hr.1.addr_eq,hk.1.addr_eq,hc.1.addr_eq]; exact hw.stratTok_eq)
    (by simp only [withJ_readAddrSlot,defaultAccountingSeed,readAddrSlot_writeSlot];
        rw [hr.1.addr_eq,hk.1.addr_eq,hc.1.addr_eq]; exact hw.tok_eq)
  rw [forcedAccountingState_withJ] at hj
  have jForce := hj.of_withJ
  default_set
  default_set
  default_set
  default_set
  default_set
  default_set
  default_set
  default_set
  change IdleCDOEpochVariant._setScaledApr ctx 0 (defaultEpochTail f) = .success u t at h
  have jApr := setScaledApr_zero_success (h := h)
    (by simpa [defaultEpochTail,ContractState.writeSlot,ContractState.withStorageWords] using hForceFrame.2.this_ne_strat)
    (by simpa [defaultEpochTail,readAddrSlot_writeSlot,StepsCdo.strategySlot,IdleCDOEpochVariant.strategy]
      using hForceFrame.2.strat_eq)
    (by simp [defaultEpochTail,ContractState.readSlot,ContractState.storage,
      ContractState.writeSlot,ContractState.withStorageWords])
  have jTail : Jrnl (defaultEpochTail (forcedAccountingState (defaultAccountingSeed m strat bbNAV) strat tok))
      (defaultEpochTail f) := by
    exact ((((((((jForce.write 289 0).write 294 0).write 1286001 1).write 1286002 1).write
      296 1).write 1296001 1).write 287 0).write 290 0)
  obtain ⟨e1,c1,r1,heTail⟩ := jTail.exists'
  rw [heTail,defaultAprState_withJ] at jApr
  refine ⟨a,d,z,bbNAV,jAuth,jSkim,hskim,hthisD,hAddrC,hAddrU,hz,?_⟩
  simpa only [← hm] using jApr.of_withJ


end ParetoCreditVault.Audit.Verity.Source.Steps
