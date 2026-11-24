import ParetoCreditVault.Audit.Verity.Source.BackingDefs
import ParetoCreditVault.Audit.Verity.Source.InvFinalizeCheckpoint

namespace ParetoCreditVault.Audit.Verity.Source.BackingFinalize

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open BackingDefs Cdo Invariant Steps

theorem bbNAV_of_savedBB_zero {i : ContractState} {c : Address} (amount : Uint256)
    (hb : cdoWord i c 223 = 0) : finalBBNAV i c amount = 0 := by
  simp [finalBBNAV, bbRecoveryBasis, hb, Core.Uint256.zero_mul, Core.Uint256.zero_div]

theorem bbNAV_of_savedAA_zero {i : ContractState} {c : Address} (amount : Uint256)
    (ha : cdoWord i c 222 = 0) : finalBBNAV i c amount =
      if cdoWord i c 223 = 0 then 0 else finalActiveNAV i c amount := by
  by_cases hb : cdoWord i c 223 = 0
  · simpa [hb] using bbNAV_of_savedBB_zero amount hb
  · by_cases hz : i.readMap 101 c + activeInterestBasis i c = 0 <;>
      simp [finalBBNAV, bbRecoveryBasis, finalActiveNAV, ha, hb, hz,
        Core.Uint256.zero_mul, Core.Uint256.zero_div]

private theorem nav_with_zero_gain (n : Uint256) :
    toUint256 (Core.Int256.add (toInt256 n) (toInt256 0)) = n :=
  Core.Uint256.add_zero _

theorem accounting_empty_AA (q : ContractState) (strat tok : Address)
    (hz : supplyAt q (q.readAddrSlot aaTrancheSlot) = 0) :
    uaNewNavAA q strat tok = q.readSlot lastNAVAASlot := by
  have he := fee_state_supply q strat tok (q.readAddrSlot aaTrancheSlot)
  simp [uaNewNavAA, uaAA, virtualPriceValue, he, hz, nav_with_zero_gain]

theorem accounting_empty_BB (q : ContractState) (strat tok : Address)
    (hz : supplyAt q (q.readAddrSlot bbTrancheSlot) = 0) :
    uaNewNavBB q strat tok = q.readSlot lastNAVBBSlot := by
  have he := fee_state_supply q strat tok (q.readAddrSlot bbTrancheSlot)
  simp [uaNewNavBB, uaBB, virtualPriceValue, he, hz, nav_with_zero_gain]

theorem finalize_seed_backing {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount : Uint256} {source : Address}
    (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) :
    ∃ a d z : ContractState, ∃ b : Uint256,
      Jrnl s a ∧ Jrnl (skimState a (tokenOf s)) d ∧
      RecoveryFinalPost (d.enterHop d.thisAddress (strategyOf s)) z source amount b ∧
      let m := d.exitHop z d.thisAddress (strategyOf s)
      let seed := defaultAccountingSeed m (strategyOf s) b
      navAAOf seed + navBBOf seed = (m.storageWords (.scoped (strategyOf s).toNat
        (.map 101 m.thisAddress))).val ∧
      Jrnl (defaultAprState (defaultEpochTail (forcedAccountingState seed (strategyOf s)
        (tokenOf s))) (strategyOf s)) t := by
  obtain ⟨a,d,z,b,ja,jd,hr,hb,jt⟩ := finalizeDefault_success href
    (deployment_cdoFrm hw (fun _ => True)) hw.cdo h
  refine ⟨a,d,z,b,ja,jd,hr,?_,jt⟩
  let m := d.exitHop z d.thisAddress (strategyOf s)
  let bal := m.storageWords (.scoped (strategyOf s).toNat (.map 101 m.thisAddress))
  change b.val ≤ bal.val at hb
  change (bal - b).val + b.val = bal.val
  rw [Core.Uint256.sub_eq_of_le hb, Nat.sub_add_cancel hb]

theorem finalize_frame_fields {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount : Uint256} {source : Address}
    (hw : DeploymentWiring s) (hb : BackingInv s)
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) :
    unclaimedFeesOf t = 0 ∧
    t.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot ≠ t.thisAddress ∧
    t.readAddrSlot IdleCDOEpochVariant._owner.slot ≠ t.thisAddress := by
  have hf := (finalizeDefault_frame (strategyOf s) (tokenOf s) ctx amount source
    s () t (deployment_cdoFrm hw FinalizeCdoKeep) h).1
  refine ⟨?_, ?_, ?_⟩
  · change (t.readSlot IdleCDOEpochVariant.unclaimedFees.slot).val = 0
    exact congrArg (fun w : Uint256 => w.val)
      (finalizeDefault_unclaimedFees (deployment_cdoFrm hw (fun _ => True)) h)
  · rw [hf.addr_eq, hf.this_eq]; exact hb.feeReceiver_ne
  · rw [hf.addr_eq, hf.this_eq]; exact hb.owner_ne

end ParetoCreditVault.Audit.Verity.Source.BackingFinalize
