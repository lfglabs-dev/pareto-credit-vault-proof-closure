import ParetoCreditVault.Audit.Verity.Source.Steps.StopNormal
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def stopMintReceiver (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (receiver aa : Address) : Contract Unit :=
  if amount != 0 then do
    let _ ← IdleCDOEpochVariant._mintSharesAtCurrPrice ctx amount receiver aa
    Pure.pure ()
  else Pure.pure ()

def stopMintReceiverState (s : ContractState) (amount : Uint256) (receiver aa : Address) : ContractState :=
  if amount != 0 then mintAtPriceState s amount receiver aa else s

theorem stopMintReceiver_success {ctx : Contracts.ExecutableCallContext} {amount : Uint256}
    {receiver aa : Address} {s t : ContractState} (hne : s.thisAddress ≠ aa)
    (h : stopMintReceiver ctx amount receiver aa s = .success () t) :
    Jrnl (stopMintReceiverState s amount receiver aa) t := by
  unfold stopMintReceiver stopMintReceiverState at *
  split at h
  · rename_i hn
    rw [if_pos hn]
    peel minted u hmint
    have hj := (mintSharesAtCurrPrice_success (ctx := ctx) hne hmint).2
    obtain ⟨-, ht⟩ := pure_success.mp h
    subst t
    exact hj
  · rename_i hz
    rw [if_neg hz]
    obtain ⟨-, ht⟩ := pure_success.mp h
    subst t
    exact Jrnl.refl _

theorem keep_stopMintReceiver (s : ContractState) (amount : Uint256) (receiver aa : Address)
    (hne : s.thisAddress ≠ aa) : AddrKeep s (stopMintReceiverState s amount receiver aa) := by
  unfold stopMintReceiverState mintAtPriceState
  split
  · exact keep_mintShares _ _ _ _ _ (natne hne)
  · exact AddrKeep.refl _

def stopMintFeeShares (ctx : Contracts.ExecutableCallContext) (fees : Uint256) : Contract Unit := do
  let received ← IdleCDOEpochVariant._feeReceiverAmount fees
  let receiver ← getStorageAddr IdleCDOEpochVariant.feeReceiver
  let aa ← getStorageAddr IdleCDOEpochVariant.AATranche
  stopMintReceiver ctx received receiver aa
  let owner ← IdleCDOEpochVariant.owner
  let remaining ← Verity.Stdlib.Math.SubPanic.subPanic fees received
  let _ ← IdleCDOEpochVariant._mintSharesAtCurrPrice ctx remaining owner aa
  let ratio ← IdleCDOEpochVariant._getAARatio ctx true
  IdleCDOEpochVariant._updateSplitRatio ratio

def stopMintFeeSharesState (s : ContractState) (aa : Address) (fees : Uint256) : ContractState :=
  let received := stopFeeReceiverValue s fees
  let first := stopMintReceiverState s received (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot) aa
  let second := mintAtPriceState first (EVM.Uint256.sub fees received)
    (s.readAddrSlot IdleCDOEpochVariant._owner.slot) aa
  updateSplitState second (aaRatioInstant second)

theorem stopMintReceiverState_withJ (s : ContractState) e c r (amount : Uint256) (receiver aa : Address) :
    stopMintReceiverState (withJ s e c r) amount receiver aa =
      withJ (stopMintReceiverState s amount receiver aa) e c r := by
  unfold stopMintReceiverState
  split
  · exact mintAtPriceState_withJ s e c r amount receiver aa
  · rfl

set_option maxHeartbeats 2000000 in
theorem stopMintFeeShares_success {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {fees : Uint256} {s t : ContractState} (hI : StopInv strat tok aa s)
    (h : stopMintFeeShares ctx fees s = .success () t) : Jrnl (stopMintFeeSharesState s aa fees) t := by
  unfold stopMintFeeSharesState
  dsimp only
  generalize hX : stopMintReceiverState s (stopFeeReceiverValue s fees)
    (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot) aa = X
  generalize hY : mintAtPriceState X (EVM.Uint256.sub fees (stopFeeReceiverValue s fees))
    (s.readAddrSlot IdleCDOEpochVariant._owner.slot) aa = Y
  unfold stopMintFeeShares at h
  peel received s1 hreceived
  obtain ⟨hr, hs1⟩ := stopFeeReceiverAmount_value hreceived
  subst s1
  rw [hr] at h
  gaddrK receiver hreceiver
  subst receiver
  gaddrK tranche htranche
  have htaa : tranche = aa := htranche.trans hI.aa_eq
  rw [htaa] at h
  peel first u hfirst
  cases first
  have hj := stopMintReceiver_success hI.this_ne_aa hfirst
  have hk := (keep_stopMintReceiver s _ _ aa hI.this_ne_aa).of_jrnl hj
  rw [hX] at hj
  peel owner v howner
  unfold IdleCDOEpochVariant.owner at howner
  obtain ⟨hov, hv⟩ := getStorageAddr_inv howner
  subst v
  have ho : owner = s.readAddrSlot IdleCDOEpochVariant._owner.slot := by
    rw [hov]
    change wordToAddress _ = wordToAddress _
    rw [hk.keys (.addr IdleCDOEpochVariant._owner.slot) trivial]
  rw [ho] at h
  peel remaining w hremaining
  obtain ⟨hsafe, hw⟩ := subU_success.mp hremaining
  subst w
  have hrem := request_sub_value hsafe
  rw [hrem] at h
  peel minted z hmint
  have hne : u.thisAddress ≠ aa := by rw [hk.this_eq]; exact hI.this_ne_aa
  have hjm := (mintSharesAtCurrPrice_success (ctx := ctx) hne hmint).2
  obtain ⟨e1, c1, r1, hu⟩ := hj.exists'
  rw [hu, mintAtPriceState_withJ, hY] at hjm
  have hjz : Jrnl Y z := hjm.of_withJ
  peel ratio v1 hratio
  obtain ⟨hratioValue, hframe⟩ := getAARatio_instant_value (ctx := ctx) hratio
  have hjr := frame_jrnl hframe
  have hjs := updateSplitRatio_success h
  obtain ⟨e2, c2, r2, hz⟩ := hjz.exists'
  rw [hz, aaRatioInstant_withJ] at hratioValue
  rw [hratioValue] at hjs
  obtain ⟨e3, c3, r3, hv1⟩ := hjr.exists'
  rw [hv1, hz] at hjs
  simp only [updateSplitState_withJ, withJ_withJ] at hjs
  exact hjs.of_withJ

end ParetoCreditVault.Audit.Verity.Source.Steps
