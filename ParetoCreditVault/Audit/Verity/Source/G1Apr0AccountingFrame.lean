import ParetoCreditVault.Audit.Verity.Source.G1Apr0AdminFrames

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Invariant Apr0Full Steps Cdo

/-- Storage outside the actual accounting writes survives forced accounting,
including both shutdown and skip-check restoration branches. -/
theorem generated_force_accounting_storage_frame {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant._forceUpdateAccounting ctx s = .success () t)
    (k : StorageKey) (hk : ¬ AccW k) : t.storageWords k = s.storageWords k := by
  unfold IdleCDOEpochVariant._forceUpdateAccounting at h
  peel skip ss hread
  obtain ⟨hskip, hss⟩ := getStorage_inv hread
  subst ss
  peel w s1 hs1
  obtain rfl := setStorage_inv hs1
  have hkeep := AddrKeep.writeSlot s IdleCDOEpochVariant.skipDefaultCheck.slot 1
  have hw1 := hw.of_keep hkeep
  peel shutdown s2 hacc
  obtain ⟨_, _, hj⟩ := epochUpdateAccounting_success (href_of_keep href hkeep)
    hw1.ne_strat hw1.ne_tok hw1.strat_ne_tok hw1.stratTok_eq hw1.tok_eq hacc
  obtain ⟨ev, ca, re, rfl⟩ := hj.exists'
  have hbase := updateAccounting_sw sdEpoch sdEpoch_sw
    (s.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1) strat tok k hk
  have hne : ¬ k = .slot IdleCDOEpochVariant.skipDefaultCheck.slot := by
    intro he; apply hk; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))))))
  split at h
  · obtain ⟨_, ht⟩ := pure_success.mp h
    rw [← ht, withJ_storageWords, hbase, ContractState.storageWords_writeSlot, if_neg (by simpa only [beq_iff_eq] using hne)]
  · obtain rfl := setStorage_inv h
    rw [ContractState.storageWords_writeSlot, if_neg (by simpa only [beq_iff_eq] using hne), withJ_storageWords,
      hbase, ContractState.storageWords_writeSlot, if_neg (by simpa only [beq_iff_eq] using hne)]

/-- Actual public accounting includes the original skim and forced accounting;
all strategy parked inputs are framed from generated execution. -/
theorem public_updateAccounting_storage_frame {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant.updateAccounting ctx s = .success () t)
    (k : StorageKey) (hown : ¬ OwnAlias s.thisAddress.toNat k) (hwf : WfKey k)
    (hacc : ¬ AccW k) (hskim : ¬ SkimW s tok k) : t.storageWords k = s.storageWords k := by
  have h' : (do
    IdleCDOEpochVariant._checkOnlyOwnerOrGuardian
    IdleCDOEpochVariant._skimDonatedAssets ctx
    IdleCDOEpochVariant._forceUpdateAccounting ctx) s = .success () t := by
    simpa only [IdleCDOEpochVariant.updateAccounting, IdleCDOEpochVariant._skimDonatedAssets, bind_assoc_c] using h
  clear h
  have h := h'
  peel auth s1 hauth
  have hs1 := epoch_ownerGuardian_check_state hauth
  subst s1
  peel sk s2 hsk
  obtain ⟨ev, ca, re, rfl⟩ := (skim_success href hw hsk).exists'
  have hAB : s.thisAddress.toNat ≠ (s.readAddrSlot tokenAddrSlot).toNat := by
    exact fun e => hw.ne_tok (Verity.Core.Address.toNat_injective _ _
      (e.trans (congrArg Verity.Core.Address.toNat hw.tok_eq)))
  have hkeep : AddrKeep s (withJ (skimState s tok) ev ca re) :=
    (keep_underlyingsTo s _ _ hAB).trans (keep_withJ _ ev ca re)
  have hf := generated_force_accounting_storage_frame (href_of_keep href hkeep) (hw.of_keep hkeep) h k hacc
  rw [hf, withJ_storageWords]
  unfold skimState
  apply underlyingsTo_frame s _ _ k hown hwf
  have htk : s.readAddrSlot tokenAddrSlot = tok := hw.tok_eq
  rw [htk]
  exact fun he => hskim he

/-- Public accounting preserves all APR0 rate/receipt words and strategy epoch. -/
theorem public_updateAccounting_apr0_frames {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} (hi : InvInterface.InvFacts s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.updateAccounting ctx s = .success () t) :
    (∀ e, (strategyView t).readMapUint 220 e = (strategyView s).readMapUint 220 e) ∧
    (∀ (u : Address) (offset : Nat), (strategyView t).readMapChain 219 [u.toNat] offset =
      (strategyView s).readMapChain 219 [u.toNat] offset) ∧
    epoch (strategyView t) = epoch (strategyView s) ∧
    t.readSlot IdleCDOEpochVariant.defaulted.slot = s.readSlot IdleCDOEpochVariant.defaulted.slot := by
  have hf := public_updateAccounting_storage_frame href hi.deployment.cdo h
  have hn := natne hi.deployment.cdo.ne_strat.symm
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress
    (hf (.addr 212) (by simp [OwnAlias]) (by trivial) (by simp [AccW]) (by simp [SkimW]))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e
    simp only [strategyView, ContractState.enterHop_readMapUint, hs]
    exact hf _ (by exact hn) (by rfl) (by simp [AccW])
      (by simp only [SkimW, StorageKey.scoped.injEq, reduceCtorEq, and_false, or_false, not_false_eq_true])
  · intro u offset
    simp only [strategyView, ContractState.enterHop_readMapChain, hs]
    exact hf _ (by exact hn) (by rfl) (by simp [AccW])
      (by simp only [SkimW, StorageKey.scoped.injEq, reduceCtorEq, and_false, or_false, not_false_eq_true])
  · simp only [epoch, strategyView, ContractState.enterHop_readSlot, hs]
    exact hf _ (by exact hn) (by trivial) (by simp [AccW]) (by simp [SkimW])
  · exact hf _ (by exact False.elim) (by trivial)
      (by simp [AccW, IdleCDOEpochVariant.defaulted, unclaimedFeesSlot, latestHarvestBlockSlot,
        lastNAVAASlot, lastNAVBBSlot, priceAASlot, priceBBSlot, pausedSlot,
        allowBBWithdrawRequestSlot, skipDefaultCheckSlot, pendingManagementFeesSlot]; decide +kernel) (by simp [SkimW])

/-- Boundary rate freshness survives the actual public accounting update. -/
theorem public_updateAccounting_preserves_Apr0RateFresh {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} (hi : InvInterface.InvFacts s) (hf : Apr0RateFresh s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.updateAccounting ctx s = .success () t) : Apr0RateFresh t := by
  have hr := public_updateAccounting_apr0_frames hi href h
  intro hn e he
  rw [hr.2.2.1] at he
  rw [hr.1 e]
  exact hf (hr.2.2.2.symm.trans hn) e he

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
