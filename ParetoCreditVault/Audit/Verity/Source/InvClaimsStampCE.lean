import ParetoCreditVault.Audit.Verity.Source.InvClaimsWitness

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsStampCE
open _root_.Verity
open scoped BigOperators
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

abbrev base := CurrentLossClaimPausedCE.before

def before : ContractState :=
  Links.writeKey (Links.writeKey base (.scoped strat.toNat (.mapUint 230 1)) 0)
    (.scoped strat.toNat (.map 215 user)) 0

theorem before_InvD : InvD before := by
  have hi := CurrentLossClaimPausedCE.before_InvD
  have hs : strategyOf before = strategyOf base := rfl
  have ht : tokenOf before = tokenOf base := rfl
  have ha : aaOf before = aaOf base := rfl
  have hb : bbOf before = bbOf base := rfl
  have hd : DeployState before := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · exact deployment_of_keep hi.1.deployment
        ⟨rfl,rfl,by
          intro k hk
          cases k <;> simp [IsAddrKey] at hk <;> simp [before,Links.writeKey]
          all_goals rename_i k'; cases k' <;> simp [IsAddrKey] at hk <;> simp [before,Links.writeKey]⟩ rfl
    · constructor
      · simpa [TokenConsistency,ht,before,Links.writeKey,ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,ContractState.storageAddr,ContractState.withStorageWords,Tokens.ERC20._balances,Tokens.ERC20._totalSupply] using hi.1.underlying.balances_le_supply
      · exact (before.storageWords (.contractSlot (tokenOf before).toNat 2)).isLt
    · constructor
      · simpa [TokenConsistency,hs,before,Links.writeKey,ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,ContractState.storageAddr,ContractState.withStorageWords,ERC20Upgradeable._balances,ERC20Upgradeable._totalSupply] using hi.1.strategy.balances_le_supply
      · exact (before.storageWords (.contractSlot (strategyOf before).toNat 103)).isLt
    · simpa [RecoveryInitialized,hs,before,Links.writeKey,ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,ContractState.storageAddr,ContractState.withStorageWords] using hi.1.initialized
    · constructor <;> decide +kernel
  apply InvD.ofPhase4
  · refine ⟨hd,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [EmptyOrCheckpoint,Checkpoint,Price1Proof.supplyOf,ha,before,Links.writeKey,ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,ContractState.storageAddr,ContractState.withStorageWords] using hi.2.aa
    · simpa [EmptyOrCheckpoint,Checkpoint,Price1Proof.supplyOf,hb,before,Links.writeKey,ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,ContractState.storageAddr,ContractState.withStorageWords] using hi.2.bb
    · exact hi.2.fee
    · simpa [PhaseAPR0Accounting,OpenAPR0Accounting,openAPR0Principal,hs,before,Links.writeKey,ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,ContractState.storageAddr,ContractState.withStorageWords] using hi.2.apr0
    · simpa [NoOrphanReceipts,ERC20Upgradeable._balances,receiptShareBasis,hs,before,Links.writeKey,ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,ContractState.storageAddr,ContractState.withStorageWords] using hi.2.no_orphans
    · simpa [instantEpochBucket,instantReceipt,hs,before,Links.writeKey,ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,ContractState.storageAddr,ContractState.withStorageWords] using hi.2.instant_epochs
    · simpa [ReserveBound,Tokens.ERC20._balances,IdleCreditVault.defaultRecoveryReserve,hs,ht,before,Links.writeKey,ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,ContractState.storageAddr,ContractState.withStorageWords] using hi.2.reserve
    · simpa [CdoNoReceipts,receiptShareBasis,hs,before,Links.writeKey,ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,ContractState.storageAddr,ContractState.withStorageWords] using hi.2.cdo_no_receipts
    · simpa [APR0StampRange,hs,before,Links.writeKey,ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,ContractState.storageAddr,ContractState.withStorageWords] using hi.2.stamp_range
    · simpa [ClosedPoolAPR0,openAPR0Principal,hs,before,Links.writeKey,ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,ContractState.storageAddr,ContractState.withStorageWords] using hi.2.closed_pool
  · exact hi.2.running_paused
  · exact hi.2.tranches_distinct

theorem before_ClosureInvD : ClosureInvD before := by
  have ha : aaOf before = aa := by decide +kernel
  have hb : bbOf before = bb := by decide +kernel
  have ht : TrancheConsistency before := by
    constructor
    · rw [ha]
      constructor
      · have h := TrancheWitness.ordinary_TrancheInvD.2.aa.balances_le_supply
        have ha0 : aaOf DepositNonvacuity.before = aa := by decide +kernel
        rw [ha0] at h
        simpa [before,base,CurrentLossClaimPausedCE.before,ClaimPhaseCE.before,AprPrepareCE.before,
          LegacyReset.before,DepositNonvacuity.before,CE4Deployed.before,CE4.before,
          Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,
          show strat.toNat = 3 from by decide +kernel,
          show tok.toNat = 4 from by decide +kernel,
          show aa.toNat = 1 from by decide +kernel,
          show bb.toNat = 2 from by decide +kernel] using h
      · exact (before.storageWords (.contractSlot aa.toNat 2)).isLt
    · rw [hb]
      constructor
      · have h := TrancheWitness.ordinary_TrancheInvD.2.bb.balances_le_supply
        have hb0 : bbOf DepositNonvacuity.before = bb := by decide +kernel
        rw [hb0] at h
        simpa [before,base,CurrentLossClaimPausedCE.before,ClaimPhaseCE.before,AprPrepareCE.before,
          LegacyReset.before,DepositNonvacuity.before,CE4Deployed.before,CE4.before,
          Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,
          show strat.toNat = 3 from by decide +kernel,
          show tok.toNat = 4 from by decide +kernel,
          show aa.toNat = 1 from by decide +kernel,
          show bb.toNat = 2 from by decide +kernel] using h
      · exact (before.storageWords (.contractSlot bb.toNat 2)).isLt
  have hd : before.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by decide +kernel
  have hf : ¬ recoveryFinalized before := by unfold recoveryFinalized; decide +kernel
  refine ⟨⟨⟨before_InvD,ht⟩,
    ⟨fun h => False.elim (hf h),fun h => False.elim (hf h),
      fun h => False.elim (h hd),fun h _ => False.elim (h hd)⟩⟩,lossPriceEpochs_of_zero ?_⟩
  intro e
  have hs : strategyOf before = strat := by decide +kernel
  rw [hs]
  have he : (1 : Uint256) = e ↔ e = 1 := eq_comm
  simp [before,base,CurrentLossClaimPausedCE.before,ClaimPhaseCE.before,AprPrepareCE.before,
    LegacyReset.before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
    Links.writeKey,Links.writeScopedAddr,ContractState.writeSlot,ContractState.writeContractSlot,
    ContractState.writeAddrSlot,ContractState.withStorageWords,Verity.defaultState,
    show strat.toNat = 3 from by decide +kernel,
    show tok.toNat = 4 from by decide +kernel,
    show aa.toNat = 1 from by decide +kernel,
    show bb.toNat = 2 from by decide +kernel,
    show cdo.toNat = 7 from by decide +kernel]
  all_goals intro hn he; exact False.elim (hn he)

def run := (IdleCDOEpochVariant.claimWithdrawRequest ctx).run before

theorem succeeds : okB run = true := by decide +kernel

def after : ContractState := match run with | .success _ t => t | .revert _ t => t
attribute [local irreducible] after

theorem actual_success : IdleCDOEpochVariant.claimWithdrawRequest ctx before = .success () after := by
  obtain ⟨v,t,h⟩ := ok_of_okB succeeds
  cases v
  have ht : after = t := by simp only [after,h]
  simpa only [ht] using run_success_iff.mp h

theorem fields : before.storageWords (.scoped strat.toNat (.mapChain 219 [user.toNat] 0)) = 200 ∧
    before.storageWords (.scoped strat.toNat (.mapChain 219 [user.toNat] 1)) = 1 ∧
    before.storageWords (.scoped strat.toNat (.map 215 user)) = 0 ∧
    before.storageWords (.contractSlot strat.toNat 216) = 1 ∧
    after.storageWords (.contractSlot strat.toNat 218) = 200 ∧
    after.storageWords (.scoped strat.toNat (.mapChain 219 [user.toNat] 0)) = 0 ∧
    after.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by
  unfold after run
  decide +kernel

theorem principal_other_zero (u : Address) (hu : u ≠ user) :
    before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 := by
  simpa [before,base,CurrentLossClaimPausedCE.before,CurrentLossClaimCE.before,
    Links.writeKey,ContractState.writeSlot] using CurrentLossClaimCE.principal_other_zero u hu

theorem after_open_principal_zero (u : Address) : openAPR0Principal after u = 0 := by
  have hs : strategyOf after = strat := by unfold after run; decide +kernel
  have hp : after.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 := by
    by_cases hu : u = user
    · subst u; exact fields.2.2.2.2.2.1
    · obtain ⟨amount,q,hq,he⟩ := cdo_claimWithdrawRequest_hop before_ClosureInvD actual_success
      have hc : before.thisAddress = cdo := by decide +kernel
      have hb : strategyOf before = strat := by decide +kernel
      have huser : before.sender = user := by decide +kernel
      rw [hc,hb] at hq he
      rw [huser] at hq
      have hSU : (before.enterHop cdo strat).thisAddress.toNat ≠
          ((before.enterHop cdo strat).readAddrSlot 204).toNat := by decide +kernel
      have hn : cdo.toNat ≠ strat.toNat := by decide +kernel
      have hun := natne hu
      have hf := claimWithdrawRequest_frame hSU hq (.mapChain 219 [u.toNat] 0) (Or.inr rfl)
        (by simp [FundedKey,hun]) (by simp [PostDefaultKey])
        (fun e => by simp [DefaultedKey,hun]) (fun e => by simp [LossAdjustedKey,hun])
      rw [he,ClaimCore.exitHop_scoped_callee before q cdo strat hn _ rfl,hf,
        ClaimCore.enterHop_plainNonSlot before cdo strat _ rfl]
      exact principal_other_zero u hu
  unfold openAPR0Principal
  rw [hs,hp]
  split_ifs <;> rfl

theorem broken_ClosureInvD : ¬ ClosureInvD after := by
  intro hi
  have h := hi.1.1.1.2.apr0.1 fields.2.2.2.2.2.2
  have hs : strategyOf after = strat := by unfold after run; decide +kernel
  unfold OpenAPR0Accounting at h
  simp_rw [after_open_principal_zero] at h
  rw [Finset.sum_const_zero,hs] at h
  simp only [IdleCreditVault.apr0TotalPrincipal] at h
  rw [fields.2.2.2.2.1] at h
  exact (by decide +kernel : ¬ ((200 : Uint256).val = 0)) h

/-- A faithful nonzero public claim breaks the exact candidate, without
asserting a deployment trace to this arbitrary support state. -/
theorem obstruction : ∃ s t, ClosureInvD s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [user.toNat] 0)) = 200 ∧
    IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success () t ∧ ¬ ClosureInvD t := by
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  have ht : tokenOf before = tok := by decide +kernel
  have href : RefinesPareto ctx before.thisAddress (strategyOf before) (tokenOf before) := by
    rw [hc,hs,ht]; exact pareto_refines _ _ _
  exact ⟨before,after,before_ClosureInvD,href,by rw [hs]; exact fields.1,
    actual_success,broken_ClosureInvD⟩

theorem strategy_obstruction : ∃ s q amount, ClosureInvD s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧ amount ≠ 0 ∧
    IdleCreditVault.claimWithdrawRequest ctx s.sender
      (s.enterHop s.thisAddress (strategyOf s)) = .success amount q ∧
    ¬ ClosureInvD (s.exitHop q s.thisAddress (strategyOf s)) := by
  obtain ⟨s,t,hi,href,hp,h,hn⟩ := obstruction
  obtain ⟨amount,q,hq,he⟩ := cdo_claimWithdrawRequest_hop hi h
  -- Use the concrete public witness to check its returned strategy amount.
  obtain ⟨a,q0,hq0,he0⟩ := cdo_claimWithdrawRequest_hop before_ClosureInvD actual_success
  have hv : (match (IdleCreditVault.claimWithdrawRequest ctx before.sender).run
      (before.enterHop before.thisAddress (strategyOf before)) with
      | .success a _ => a | .revert _ _ => 0) = 200 := by decide +kernel
  rw [run_success_iff.mpr hq0] at hv
  dsimp only at hv
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  have ht : tokenOf before = tok := by decide +kernel
  have href0 : RefinesPareto ctx before.thisAddress (strategyOf before) (tokenOf before) := by
    rw [hc,hs,ht]; exact pareto_refines _ _ _
  exact ⟨before,q0,a,before_ClosureInvD,href0,by rw [hv]; decide +kernel,hq0,
    fun hi => broken_ClosureInvD (he0.symm ▸ hi)⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsStampCE
