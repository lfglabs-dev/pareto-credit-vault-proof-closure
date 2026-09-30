import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintFees
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def stopMintFeePayment (ctx : Contracts.ExecutableCallContext) (fees : Uint256) : Contract Unit :=
  if fees != 0 then stopMintFeeShares ctx fees else Pure.pure ()

def stopMintFeePaymentState (s : ContractState) (aa : Address) (fees : Uint256) : ContractState :=
  if fees != 0 then stopMintFeeSharesState s aa fees else s

theorem stopMintFeePayment_success {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {fees : Uint256} {s t : ContractState} (hI : StopInv strat tok aa s)
    (h : stopMintFeePayment ctx fees s = .success () t) : Jrnl (stopMintFeePaymentState s aa fees) t := by
  unfold stopMintFeePayment stopMintFeePaymentState at *
  split at h
  · rename_i hn
    rw [if_pos hn]
    exact stopMintFeeShares_success hI h
  · rename_i hz
    rw [if_neg hz]
    obtain ⟨-, ht⟩ := pure_success.mp h
    subst t
    exact Jrnl.refl _

theorem stopMintFeeSharesState_withJ (s : ContractState) e c r (aa : Address) (fees : Uint256) :
    stopMintFeeSharesState (withJ s e c r) aa fees = withJ (stopMintFeeSharesState s aa fees) e c r := by
  unfold stopMintFeeSharesState
  simp only [stopFeeReceiverValue, withJ_readSlot, withJ_readAddrSlot, stopMintReceiverState_withJ,
    mintAtPriceState_withJ, updateSplitState_withJ, aaRatioInstant_withJ]

theorem stopMintFeePaymentState_withJ (s : ContractState) e c r (aa : Address) (fees : Uint256) :
    stopMintFeePaymentState (withJ s e c r) aa fees = withJ (stopMintFeePaymentState s aa fees) e c r := by
  unfold stopMintFeePaymentState
  split
  · exact stopMintFeeSharesState_withJ s e c r aa fees
  · rfl

def stopMintAccounting (ctx : Contracts.ExecutableCallContext) : Contract Uint256 := do
  let _ ← IdleCDOEpochVariant._updateAccounting ctx
  let fees ← getStorage IdleCDOEpochVariant.unclaimedFees
  stopMintFeePayment ctx fees
  let allFees ← getStorage IdleCDOEpochVariant.unclaimedFees
  let remaining ← Verity.Stdlib.Math.SubPanic.subPanic allFees fees
  setStorage IdleCDOEpochVariant.unclaimedFees remaining
  Pure.pure fees

def stopMintAccountingState (s : ContractState) (strat tok aa : Address) : ContractState :=
  let updated := updateAccountingState sdEpoch s strat tok
  let fees := updated.readSlot IdleCDOEpochVariant.unclaimedFees.slot
  let paid := stopMintFeePaymentState updated aa fees
  paid.writeSlot IdleCDOEpochVariant.unclaimedFees.slot
    (EVM.Uint256.sub (paid.readSlot IdleCDOEpochVariant.unclaimedFees.slot) fees)

set_option maxHeartbeats 1000000 in
theorem stopS6_minted_factor (ctx : Contracts.ExecutableCallContext) (apr : Uint256)
    (strat : Address) (pendingFees expected borrowed gross : Uint256) :
    stopS6 ctx apr false strat pendingFees expected borrowed gross true 0 =
      (stopMintAccounting ctx >>= fun fees => stopS7 ctx apr false strat pendingFees expected borrowed gross true 0 fees) := by
  simp only [stopS6, stopMintAccounting, stopMintFeePayment, stopMintFeeShares, stopMintReceiver,
    if_true, pure_bind_c, bind_assoc_c, ite_bind_c]

set_option maxHeartbeats 2000000 in
theorem stopMintAccounting_success {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {s t : ContractState} {fees : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (h : stopMintAccounting ctx s = .success fees t) :
    fees = (updateAccountingState sdEpoch s strat tok).readSlot IdleCDOEpochVariant.unclaimedFees.slot ∧
      Jrnl (stopMintAccountingState s strat tok aa) t := by
  unfold stopMintAccountingState
  dsimp only
  generalize hX : updateAccountingState sdEpoch s strat tok = X
  generalize hY : stopMintFeePaymentState X aa (X.readSlot IdleCDOEpochVariant.unclaimedFees.slot) = Y
  unfold stopMintAccounting at h
  peel updated u hupdate
  have hj := (epochUpdateAccounting_success href hI.base.this_ne_strat
    hI.base.this_ne_tok hI.base.tok_ne_strat.symm hST hI.base.tok_eq hupdate).2.2
  rw [hX] at hj
  have hf := stop_updateAccounting_frame (strat := strat) (tok := tok) (aa := aa)
    ctx s updated u hI hupdate
  peel initialFees v hfees
  obtain ⟨hv, hvs⟩ := getStorage_inv hfees
  subst v
  have hfv : initialFees = X.readSlot IdleCDOEpochVariant.unclaimedFees.slot :=
    hv.trans (stopJrnl_readSlot hj _)
  rw [hfv] at h
  peel paid z hpaid
  cases paid
  have hjp := stopMintFeePayment_success hf.2 hpaid
  obtain ⟨e, c, r, hu⟩ := hj.exists'
  rw [hu, stopMintFeePaymentState_withJ, hY] at hjp
  have hjz : Jrnl Y z := hjp.of_withJ
  peel allFees v1 hall
  obtain ⟨ha, hv1⟩ := getStorage_inv hall
  subst v1
  have hallv : allFees = Y.readSlot IdleCDOEpochVariant.unclaimedFees.slot :=
    ha.trans (stopJrnl_readSlot hjz _)
  rw [hallv] at h
  peel remaining v2 hremaining
  obtain ⟨hsafe, hv2⟩ := subU_success.mp hremaining
  subst v2
  have hremainingv := request_sub_value hsafe
  peel written v3 hwritten
  have hv3 := setStorage_inv hwritten
  subst v3
  obtain ⟨hfeesOut, ht⟩ := pure_success.mp h
  subst t
  refine ⟨hfeesOut.symm, ?_⟩
  rw [hremainingv]
  exact hjz.write _ _

end ParetoCreditVault.Audit.Verity.Source.Steps
