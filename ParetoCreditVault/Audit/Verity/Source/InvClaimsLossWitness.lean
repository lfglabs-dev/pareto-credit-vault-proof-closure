import ParetoCreditVault.Audit.Verity.Source.InvClaimsWitness
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsLossWitness
open _root_.Verity
open scoped BigOperators
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
abbrev base := InvClaimsWitness.before
/-- Completed epoch zero has a half-price loss claim; the live epoch is one. -/
def before : ContractState :=
  let s := Links.writeKey base (.contractSlot strat.toNat 216) 1
  let s := Links.writeKey s (.scoped strat.toNat (.mapUint 230 0)) 500000000000000000
  Links.writeKey s (.scoped strat.toNat (.mapChain 226 [user.toNat,0] 0)) 200

theorem principal_zero (u : Address) :
    before.storageWords (.scoped (strategyOf before).toNat (.mapChain 219 [u.toNat] 0)) = 0 := by
  have hs : strategyOf before = strat := by decide +kernel
  rw [hs]
  simp [before,base,InvClaimsWitness.before,ClaimNonvacuity.before,CE4Deployed.before,
    CE4.before,epochDD,epochBase,cdoBase,Links.writeKey,Links.writeScopedAddr,
    ContractState.writeContractSlot,ContractState.writeSlot,ContractState.writeAddrSlot,
    ContractState.withStorageWords,Verity.defaultState,
    show strat.toNat = 3 from by decide +kernel,show tok.toNat = 4 from by decide +kernel,
    show cdo.toNat = 7 from by decide +kernel,
    show aa.toNat = 1 from by decide +kernel,show bb.toNat = 2 from by decide +kernel]

theorem stamp_zero (u : Address) :
    before.storageWords (.scoped (strategyOf before).toNat (.mapChain 219 [u.toNat] 1)) = 0 := by
  have hs : strategyOf before = strat := by decide +kernel
  rw [hs]
  simp [before,base,InvClaimsWitness.before,ClaimNonvacuity.before,CE4Deployed.before,
    CE4.before,epochDD,epochBase,cdoBase,Links.writeKey,Links.writeScopedAddr,
    ContractState.writeContractSlot,ContractState.writeSlot,ContractState.writeAddrSlot,
    ContractState.withStorageWords,Verity.defaultState,
    show strat.toNat = 3 from by decide +kernel,show tok.toNat = 4 from by decide +kernel,
    show cdo.toNat = 7 from by decide +kernel,
    show aa.toNat = 1 from by decide +kernel,show bb.toNat = 2 from by decide +kernel]

theorem open_zero (u : Address) : openAPR0Principal before u = 0 := by
  unfold openAPR0Principal; rw [principal_zero]; split <;> rfl

theorem before_InvD : InvD before := by
  have hi := InvClaimsWitness.before_ClosureInvD.1.1.1
  have hs : strategyOf before = strategyOf base := rfl
  have ht : tokenOf before = tokenOf base := rfl
  have ha : aaOf before = aaOf base := rfl
  have hb : bbOf before = bbOf base := rfl
  have hd : DeployState before := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · exact deployment_of_keep hi.1.deployment
        ⟨rfl,rfl,by
          intro k hk
          cases k <;> simp [IsAddrKey] at hk <;> simp [before,ContractState.writeContractSlot,Links.writeKey]
          all_goals rename_i k'; cases k' <;> simp [IsAddrKey] at hk <;> simp [before,ContractState.writeContractSlot,Links.writeKey]⟩ rfl
    · constructor
      · simpa [TokenConsistency,ht,before,ContractState.writeContractSlot,Links.writeKey,ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,ContractState.storageAddr,ContractState.withStorageWords,Tokens.ERC20._balances,Tokens.ERC20._totalSupply] using hi.1.underlying.balances_le_supply
      · exact (before.storageWords (.contractSlot (tokenOf before).toNat 2)).isLt
    · constructor
      · simpa [TokenConsistency,hs,before,ContractState.writeContractSlot,Links.writeKey,ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,ContractState.storageAddr,ContractState.withStorageWords,ERC20Upgradeable._balances,ERC20Upgradeable._totalSupply] using hi.1.strategy.balances_le_supply
      · exact (before.storageWords (.contractSlot (strategyOf before).toNat 103)).isLt
    · simpa [RecoveryInitialized,IdleCreditVault.defaultRecoveryInitialized,hs,before,ContractState.writeContractSlot,Links.writeKey,ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,ContractState.storageAddr,ContractState.withStorageWords] using hi.1.initialized
    · constructor <;> decide +kernel
  apply InvD.ofPhase4
  · refine ⟨hd,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · right; unfold Checkpoint; decide +kernel
    · left; decide +kernel
    · exact hi.2.fee
    · constructor
      · intro _; unfold OpenAPR0Accounting; simp_rw [open_zero]; simp only [Finset.sum_const_zero]; decide +kernel
      · intro h; exact False.elim (h (by decide +kernel))
    · simpa [NoOrphanReceipts,ERC20Upgradeable._balances,receiptShareBasis,hs,before,ContractState.writeContractSlot,Links.writeKey,ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,ContractState.storageAddr,ContractState.withStorageWords] using hi.2.no_orphans
    · simpa [instantEpochBucket,instantReceipt,hs,before,ContractState.writeContractSlot,Links.writeKey,ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,ContractState.storageAddr,ContractState.withStorageWords] using hi.2.instant_epochs
    · simpa [ReserveBound,Tokens.ERC20._balances,IdleCreditVault.defaultRecoveryReserve,hs,ht,before,ContractState.writeContractSlot,Links.writeKey,ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,ContractState.storageAddr,ContractState.withStorageWords] using hi.2.reserve
    · simpa [CdoNoReceipts,receiptShareBasis,hs,before,ContractState.writeContractSlot,Links.writeKey,ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,ContractState.storageAddr,ContractState.withStorageWords] using hi.2.cdo_no_receipts
    · intro u; rw [principal_zero u,stamp_zero u]; constructor
      · exact Nat.zero_le _
      · intro _; rfl
    · intro _ _; constructor
      · decide +kernel
      · simp_rw [open_zero]; simp
  · exact hi.2.running_paused
  · exact hi.2.tranches_distinct


theorem before_ClosureInvD : ClosureInvD before := by
  have hi := InvClaimsWitness.before_ClosureInvD
  have ht : TrancheConsistency before := by
    constructor
    all_goals constructor
    · simpa [TokenConsistency,before,base,Links.writeKey,ContractState.writeContractSlot,
        ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,
        ContractState.storageAddr,ContractState.withStorageWords] using hi.1.1.2.aa.balances_le_supply
    · exact (before.storageWords (.contractSlot (aaOf before).toNat 2)).isLt
    · simpa [TokenConsistency,before,base,Links.writeKey,ContractState.writeContractSlot,
        ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,
        ContractState.storageAddr,ContractState.withStorageWords] using hi.1.1.2.bb.balances_le_supply
    · exact (before.storageWords (.contractSlot (bbOf before).toNat 2)).isLt
  have hd : before.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by decide +kernel
  have hf : ¬ recoveryFinalized before := by unfold recoveryFinalized; decide +kernel
  refine ⟨⟨⟨before_InvD,ht⟩,⟨fun h => False.elim (hf h),fun h => False.elim (hf h),
    fun h => False.elim (h hd),fun h _ => False.elim (h hd)⟩⟩,?_⟩
  intro e hn
  have hs : strategyOf before = strat := by decide +kernel
  have hz := hi.2
  have hm : before.storageWords (.scoped (strategyOf before).toNat (.mapUint 230 e)) =
      if e = 0 then 500000000000000000 else 0 := by
    rw [hs]
    have he : (0 : Uint256) = e ↔ e = 0 := eq_comm
    simp [before,base,InvClaimsWitness.before,ClaimNonvacuity.before,CE4Deployed.before,
      CE4.before,epochDD,epochBase,cdoBase,Links.writeKey,Links.writeScopedAddr,
      ContractState.writeContractSlot,ContractState.writeSlot,ContractState.writeAddrSlot,
      ContractState.withStorageWords,Verity.defaultState,he,
      show strat.toNat = 3 from by decide +kernel,show tok.toNat = 4 from by decide +kernel,
      show cdo.toNat = 7 from by decide +kernel,
    show aa.toNat = 1 from by decide +kernel,show bb.toNat = 2 from by decide +kernel]
  rw [hm] at hn
  by_cases he : e = 0
  · subst e; decide +kernel
  · simp [he] at hn
/-- Both source entry points execute the historical half-price claim. -/
theorem historical_loss_nonvacuous : ∃ s q t, ClosureInvD s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    (s.storageWords (.contractSlot (strategyOf s).toNat 216)) = 1 ∧
    s.storageWords (.scoped (strategyOf s).toNat (.mapUint 230 0)) = 500000000000000000 ∧
    s.storageWords (.scoped (strategyOf s).toNat (.mapChain 226 [user.toNat,0] 0)) = 200 ∧
    IdleCreditVault.claimWithdrawRequest ctx user
      (s.enterHop s.thisAddress (strategyOf s)) = .success 100 q ∧
    IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success () t ∧
    t = s.exitHop q s.thisAddress (strategyOf s) ∧
    DefaultPhase t ∧ TrancheConsistency t ∧ RunningPaused t ∧ LossPriceEpochs t := by
  have hok : okB ((IdleCDOEpochVariant.claimWithdrawRequest ctx).run before) = true := by decide +kernel
  obtain ⟨v,t,hr⟩ := ok_of_okB hok
  have h : IdleCDOEpochVariant.claimWithdrawRequest ctx before = .success () t := by
    cases v; exact run_success_iff.mp hr
  obtain ⟨amount,q,hq,he⟩ := cdo_claimWithdrawRequest_hop before_ClosureInvD h
  have hv : (match (IdleCreditVault.claimWithdrawRequest ctx before.sender).run
      (before.enterHop before.thisAddress (strategyOf before)) with
      | .success a _ => a | .revert _ _ => 0) = 100 := by decide +kernel
  rw [run_success_iff.mpr hq] at hv
  dsimp only at hv
  have hu : before.sender = user := by decide +kernel
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  have ht : tokenOf before = tok := by decide +kernel
  have href : RefinesPareto ctx before.thisAddress (strategyOf before) (tokenOf before) := by
    rw [hc,hs,ht]; exact pareto_refines _ _ _
  refine ⟨before,q,t,before_ClosureInvD,href,by decide +kernel,by decide +kernel,
    by decide +kernel,?_,h,he,?_,?_,?_,?_⟩
  · simpa only [hu,hv] using hq
  · exact cdo_claimWithdrawRequest_preserves_DefaultPhase before_ClosureInvD h
  · exact cdo_claimWithdrawRequest_preserves_TrancheConsistency before_ClosureInvD h
  · exact cdo_claimWithdrawRequest_preserves_RunningPaused before_ClosureInvD h
  · exact cdo_claimWithdrawRequest_preserves_lossPriceEpochs
      ⟨before_ClosureInvD.1.1.1,before_ClosureInvD.2⟩ h
end ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsLossWitness
