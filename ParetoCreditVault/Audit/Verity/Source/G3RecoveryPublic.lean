import ParetoCreditVault.Audit.Verity.Source.G3Recovery
import ParetoCreditVault.Audit.Verity.Source.InvariantFinalizePhase

namespace ParetoCreditVault.Audit.Verity.Source.G3RecoveryPublic
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Invariant InvInterface G3Recovery Strategy Cdo Steps ClaimCore
open ParetoCreditVault.Audit.Common.Exec
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem defaultAprState_chain (s : ContractState) (strat : Address)
    (p : Nat) (us : List Nat) (off : Nat) (_hne : s.thisAddress ≠ strat) :
    (defaultAprState s strat).storageWords (.scoped strat.toNat (.mapChain p us off)) =
      s.storageWords (.scoped strat.toNat (.mapChain p us off)) := by
  simp [defaultAprState,hopEffect,ContractState.exitHop,ContractState.enterHop,
    ContractState.switchSlotWorld,ContractState.withStorageWords,ContractState.writeSlot,
    StorageKey.isPlainNonSlot]

/-- The generated public CDO finalizer preserves every historical normal,
instant and APR0 receipt word, including users outside any selected witness. -/
theorem finalizeDefault_chain {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {source : Address} {amount : Uint256}
    (hi : InvFacts s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t)
    (p : Nat) (us : List Nat) (off : Nat) :
    t.storageWords (.scoped (strategyOf t).toNat (.mapChain p us off)) =
      s.storageWords (.scoped (strategyOf s).toNat (.mapChain p us off)) := by
  have hw := hi.deployment
  obtain ⟨a,d,z,bb,hA,hD,hR,hB,hT⟩ := finalizeDefault_success href
    (deployment_cdoFrm hw (fun _ => True)) hw.cdo h
  have hd : d.thisAddress = s.thisAddress := by
    rw [((AddrKeep.refl (skimState a (tokenOf s))).of_jrnl hD).this_eq,skimState_this]
    exact ((AddrKeep.refl s).of_jrnl hA).this_eq
  have hne : d.thisAddress ≠ strategyOf s := by rw [hd]; exact hw.cdo.ne_strat
  have hst : strategyOf t = strategyOf s :=
    (hoare_result (finalizeDefault_frame (strategyOf s) (tokenOf s) ctx amount source)
      h (deployment_cdoFrm hw FinalizeCdoKeep)).2.strat_eq
  rw [hst,hT.sw]
  rw [defaultAprState_chain _ _ p us off (by
    simp only [defaultEpochTail,ContractState.writeSlot,forcedAccountingState_this,
      defaultAccountingSeed,ContractState.exitHop]
    exact hne)]
  rw [defaultEpochTail_scoped,forcedAccountingState_scoped,defaultAccountingSeed_scoped]
  rw [exitHop_scoped_callee d z d.thisAddress (strategyOf s) (natne hne) _ rfl]
  rw [recoveryFinalPost_frame hR _ (Or.inr rfl) (by simp [RecoveryFinalKey])]
  rw [ContractState.enterHop_storageWords_plainNonSlot _ _ _ _ rfl]
  rw [hD.sw]
  unfold skimState
  have ha : a.thisAddress = s.thisAddress := ((AddrKeep.refl s).of_jrnl hA).this_eq
  rw [underlyingsTo_frame _ _ _ _ (by
    simp [OwnAlias,ha,Ne.symm (natne hw.cdo.ne_strat)])
    (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp)]
  rw [hA.sw]

/-- Full-domain sums of actual normal and instant receipt words survive the
complete generated CDO public entry, not merely its strategy subcall. -/
theorem finalizeDefault_receipt_sums {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {source : Address} {amount : Uint256}
    (hi : InvFacts s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) :
    ∀ e : Uint256, normalEpochBucket t e = normalEpochBucket s e ∧
      instantEpochBucket t e = instantEpochBucket s e := by
  intro e
  constructor
  · unfold normalEpochBucket normalReceipt
    apply Finset.sum_congr rfl
    intro u _; rw [finalizeDefault_chain hi href h]
  · unfold instantEpochBucket instantReceipt
    apply Finset.sum_congr rfl
    intro u _; rw [finalizeDefault_chain hi href h]


theorem defaultAprState_mapUint (s : ContractState) (strat : Address)
    (p : Nat) (e : Uint256) (_hne : s.thisAddress ≠ strat) :
    (defaultAprState s strat).storageWords (.scoped strat.toNat (.mapUint p e)) =
      s.storageWords (.scoped strat.toNat (.mapUint p e)) := by
  simp [defaultAprState,hopEffect,ContractState.exitHop,ContractState.enterHop,
    ContractState.switchSlotWorld,ContractState.withStorageWords,ContractState.writeSlot,
    StorageKey.isPlainNonSlot]

/-- The generated public CDO finalizer preserves every historical normal,
instant and APR0 receipt word, including users outside any selected witness. -/
theorem finalizeDefault_mapUint {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {source : Address} {amount : Uint256}
    (hi : InvFacts s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t)
    (p : Nat) (e : Uint256) :
    t.storageWords (.scoped (strategyOf t).toNat (.mapUint p e)) =
      s.storageWords (.scoped (strategyOf s).toNat (.mapUint p e)) := by
  have hw := hi.deployment
  obtain ⟨a,d,z,bb,hA,hD,hR,hB,hT⟩ := finalizeDefault_success href
    (deployment_cdoFrm hw (fun _ => True)) hw.cdo h
  have hd : d.thisAddress = s.thisAddress := by
    rw [((AddrKeep.refl (skimState a (tokenOf s))).of_jrnl hD).this_eq,skimState_this]
    exact ((AddrKeep.refl s).of_jrnl hA).this_eq
  have hne : d.thisAddress ≠ strategyOf s := by rw [hd]; exact hw.cdo.ne_strat
  have hst : strategyOf t = strategyOf s :=
    (hoare_result (finalizeDefault_frame (strategyOf s) (tokenOf s) ctx amount source)
      h (deployment_cdoFrm hw FinalizeCdoKeep)).2.strat_eq
  rw [hst,hT.sw]
  rw [defaultAprState_mapUint _ _ p e (by
    simp only [defaultEpochTail,ContractState.writeSlot,forcedAccountingState_this,
      defaultAccountingSeed,ContractState.exitHop]
    exact hne)]
  rw [defaultEpochTail_scoped,forcedAccountingState_scoped,defaultAccountingSeed_scoped]
  rw [exitHop_scoped_callee d z d.thisAddress (strategyOf s) (natne hne) _ rfl]
  rw [recoveryFinalPost_frame hR _ (Or.inr rfl) (by simp [RecoveryFinalKey])]
  rw [ContractState.enterHop_storageWords_plainNonSlot _ _ _ _ rfl]
  rw [hD.sw]
  unfold skimState
  have ha : a.thisAddress = s.thisAddress := ((AddrKeep.refl s).of_jrnl hA).this_eq
  rw [underlyingsTo_frame _ _ _ _ (by
    simp [OwnAlias,ha,Ne.symm (natne hw.cdo.ne_strat)])
    (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp)]
  rw [hA.sw]


/-- Applicable APR0 rates are also transported through the entire public
finalizer, so historical receipt interest is not silently treated as principal. -/
theorem finalizeDefault_claim_calculator {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {source : Address} {amount : Uint256}
    (hi : InvFacts s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) :
    ∀ user : Address, ∀ e : Uint256,
      epochClaimBasis (strategyView t) user e = epochClaimBasis (strategyView s) user e := by
  intro user e
  have hhop (x : ContractState) (p : Nat) (us : List Nat) (off : Nat) :
      (x.enterHop x.thisAddress (strategyOf x)).storageWords (.mapChain p us off) =
        x.storageWords (.scoped (strategyOf x).toNat (.mapChain p us off)) :=
    ContractState.enterHop_storageWords_plainNonSlot _ _ _ _ rfl
  unfold epochClaimBasis epochApr0Interest epochReq apr0InEpoch apr0Principal apr0Epoch apr0Word
  simp only [strategyView,ContractState.enterHop_readMapUint,hhop]
  rw [finalizeDefault_chain hi href h,finalizeDefault_chain hi href h,
    finalizeDefault_chain hi href h,finalizeDefault_mapUint hi href h]



/-- Fee waiver on the actual full CDO public entry under the frozen interface. -/
theorem finalizeDefault_fee_waiver {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {source : Address} {amount : Uint256}
    (hi : InvFacts s)
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) :
    t.readSlot IdleCDOEpochVariant.fee.slot = 0 ∧
    t.readSlot IdleCDOEpochVariant.managementFee.slot = 0 ∧
    t.readSlot IdleCDOEpochVariant.unclaimedFees.slot = 0 :=
  Recovery1Full.public_finalization_fee_waiver
    (deployment_cdoFrm hi.deployment (fun _ => True)) h

end ParetoCreditVault.Audit.Verity.Source.G3RecoveryPublic
