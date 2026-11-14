import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Ready
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

set_option maxHeartbeats 1000000 in
theorem stopHop_back_readAddrSlot (s : ContractState) (strat : Address) (n : Nat)
    :
    ((s.enterHop s.thisAddress strat).enterHop strat s.thisAddress).readAddrSlot n = s.readAddrSlot n := by
  simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
    ContractState.readAddrSlot, ContractState.storageAddr, StorageKey.isPlainNonSlot]

def stopPrepareApr0HopState (s : ContractState) (strat tok : Address) (interest : Uint256) : ContractState :=
  hopEffect s strat (fun u => apr0PreparationState u s.thisAddress strat tok interest)

def stopPrepareApr0HopValues (s : ContractState) (strat tok : Address) (interest : Uint256) : Uint256 × Uint256 × Uint256 :=
  apr0PreparationValues (s.enterHop s.thisAddress strat) s.thisAddress strat tok interest

set_option maxHeartbeats 2000000 in
theorem stopPrepareApr0Hop_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {interest : Uint256} {s t : ContractState} {result : Uint256 × Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (h : IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx strat interest s = .success result t) :
    result = ((stopPrepareApr0HopValues s strat tok interest).2.2,
      (stopPrepareApr0HopValues s strat tok interest).2.1) ∧
      Jrnl (stopPrepareApr0HopState s strat tok interest) t := by
  unfold IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0
    IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved at h
  peel value u hhop
  obtain ⟨hv, ht⟩ := pure_success.mp h
  subst result
  subst t
  have hc : (s.enterHop s.thisAddress strat).readAddrSlot IdleCreditVault.idleCDO.slot = s.thisAddress := by
    exact hC
  have hp : (s.enterHop s.thisAddress strat).readSlot IdleCreditVault.apr0TotalPrincipal.slot ≠ 0 := by
    exact hP
  have hst : ((s.enterHop s.thisAddress strat).enterHop strat s.thisAddress).readAddrSlot
      IdleCDOEpochVariant.strategyToken.slot = strat := by
    rw [stopHop_back_readAddrSlot s strat _]
    exact hST
  have htk : ((s.enterHop s.thisAddress strat).enterHop strat s.thisAddress).readAddrSlot
      IdleCDOEpochVariant.token.slot = tok := by
    rw [stopHop_back_readAddrSlot s strat _]
    exact hI.base.tok_eq
  obtain ⟨v, hvbody, hu⟩ := (hopCall_success hI.base.this_ne_strat).mp hhop
  have hwrap : IdleCreditVault.prepareStopEpochWithApr0 ctx interest
      (s.enterHop s.thisAddress strat) = .success value v := by
    simp only [IdleCreditVault.prepareStopEpochWithApr0, Verity.bind, Bind.bind,
      hvbody, Verity.pure, Pure.pure]
  obtain ⟨hval, -⟩ := apr0Prepare_principal_success href hI.base.this_ne_strat.symm hc hp
    hI.base.this_ne_strat hI.base.this_ne_tok hI.base.tok_ne_strat.symm hst htk hwrap
  refine ⟨hval, ?_⟩
  unfold stopPrepareApr0HopState
  apply hopCall_effect' hI.base.this_ne_strat ?_ hhop
  intro post returned hb
  have hwrap : IdleCreditVault.prepareStopEpochWithApr0 ctx interest
      (s.enterHop s.thisAddress strat) = .success returned post := by
    simp only [IdleCreditVault.prepareStopEpochWithApr0, Verity.bind, Bind.bind,
      hb, Verity.pure, Pure.pure]
  exact (apr0Prepare_principal_success href hI.base.this_ne_strat.symm hc hp
    hI.base.this_ne_strat hI.base.this_ne_tok hI.base.tok_ne_strat.symm hst htk hwrap).2

theorem apr0PreparationState_withJ (s : ContractState) e c r (cdo strat tok : Address) (interest : Uint256) :
    apr0PreparationState (withJ s e c r) cdo strat tok interest =
      withJ (apr0PreparationState s cdo strat tok interest) e c r := by
  unfold apr0PreparationState apr0Tvl apr0Expected
  rw [apr0AllocationState_withJ]
  rfl

theorem stopPrepareApr0HopState_withJ (s : ContractState) e c r (strat tok : Address) (interest : Uint256) :
    stopPrepareApr0HopState (withJ s e c r) strat tok interest =
      withJ (stopPrepareApr0HopState s strat tok interest) e c r := by
  unfold stopPrepareApr0HopState
  exact hopEffect_withJ (fun X e c r => apr0PreparationState_withJ X e c r _ _ _ _) s e c r strat

theorem stopPrepareApr0HopValues_withJ (s : ContractState) e c r (strat tok : Address) (interest : Uint256) :
    stopPrepareApr0HopValues (withJ s e c r) strat tok interest = stopPrepareApr0HopValues s strat tok interest := rfl

theorem keep_apr0MapUint (s : ContractState) (n : Nat) (k v : Uint256) :
    AddrKeep s (s.writeMapUint n k v) :=
  ⟨rfl, rfl, fun key hk => by
    cases key <;> simp [IsAddrKey] at hk <;> simp [ContractState.writeMapUint]
⟩

theorem keep_apr0Commit (s : ContractState) (principal net : Uint256) :
    AddrKeep s (apr0CommitState s principal net) := by
  unfold apr0CommitState
  split
  · exact ((AddrKeep.writeSlot _ _ _).trans (keep_apr0MapUint _ _ _ _)).trans (AddrKeep.writeSlot _ _ _)
  · exact AddrKeep.writeSlot _ _ _

theorem keep_stopPrepareApr0Hop {strat tok aa : Address} {s : ContractState} (interest : Uint256)
    (hI : StopInv strat tok aa s) : AddrKeep s (stopPrepareApr0HopState s strat tok interest) := by
  unfold stopPrepareApr0HopState apr0PreparationState apr0AllocationState
  apply AddrKeep.hop (natne hI.base.this_ne_strat)
  exact keep_apr0Commit _ _ _

theorem apr0Commit_ownWorld (s : ContractState) (principal net : Uint256) :
    ClaimCore.OwnWorld s (apr0CommitState s principal net) := by
  unfold apr0CommitState
  split
  · constructor
    · intro c n
      simp [ContractState.writeSlot, ContractState.writeMapUint]
    · intro c k
      simp [ContractState.writeSlot, ContractState.writeMapUint]
  · exact ownWorld_writeSlot _ _ _

theorem stopPrepareApr0Hop_readSlot {s : ContractState} {strat tok : Address} (interest : Uint256)
    (hne : s.thisAddress ≠ strat) (n : Nat) :
    (stopPrepareApr0HopState s strat tok interest).readSlot n = s.readSlot n := by
  apply hopEffect_readSlot (natne hne)
  unfold apr0PreparationState apr0AllocationState
  exact apr0Commit_ownWorld _ _ _

end ParetoCreditVault.Audit.Verity.Source.Steps
