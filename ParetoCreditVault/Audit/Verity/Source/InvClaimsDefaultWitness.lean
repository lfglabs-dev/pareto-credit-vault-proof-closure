import ParetoCreditVault.Audit.Verity.Source.InvClaimsWitness
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsDefaultWitness
open _root_.Verity
open scoped BigOperators
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
abbrev base := InvClaimsWitness.before
/-- The two default dispatches have distinct receipt ownership and phase flags. -/
def before (post : Bool) : ContractState :=
  let s := Links.writeKey base (.contractSlot strat.toNat 216) 1
  let s := Links.writeKey s (.contractSlot strat.toNat 222) 200
  let s := Links.writeKey s (.contractSlot strat.toNat 223) 1000000000000000000
  let s := Links.writeKey s (.contractSlot strat.toNat 224) (if post then 1 else 0)
  let s := Links.writeKey s (.contractSlot strat.toNat 225) (if post then 1 else 0)
  let s := s.writeSlot IdleCDOEpochVariant.defaulted.slot 1
  let s := s.writeSlot IdleCDOEpochVariant.isEpochRunning.slot 0
  let s := s.writeSlot IdleCDOEpochVariant.epochEndDate.slot 1000
  let s := Links.writeKey s (.scoped strat.toNat (.mapChain 226 [user.toNat,0] 0)) 200
  let s := Links.writeKey s (.scoped strat.toNat (.map 209 user)) (if post then 0 else 200)
  Links.writeKey s (.scoped strat.toNat (.map 227 user)) (if post then 200 else 0)

theorem basis_eq (post : Bool) (u : Address) :
    receiptShareBasis (before post) u = receiptShareBasis base u := by
  by_cases hu : u = user
  · subst u; cases post <;> unfold receiptShareBasis <;> decide +kernel
  · have hn := natne hu
    have hs : strategyOf (before post) = strategyOf base := rfl
    unfold receiptShareBasis; rw [hs]
    simp [receiptShareBasis,before,Links.writeKey,ContractState.writeSlot,ContractState.withStorageWords,hu,hn]

theorem principal_zero (post : Bool) (u : Address) :
    (before post).storageWords (.scoped (strategyOf (before post)).toNat (.mapChain 219 [u.toNat] 0)) = 0 := by
  have hs : strategyOf (before post) = strat := by cases post <;> decide +kernel
  rw [hs]
  simp [before,base,InvClaimsWitness.before,ClaimNonvacuity.before,CE4Deployed.before,
    CE4.before,epochDD,epochBase,cdoBase,Links.writeKey,Links.writeScopedAddr,
    ContractState.writeContractSlot,ContractState.writeSlot,ContractState.writeSlot,ContractState.writeAddrSlot,
    ContractState.withStorageWords,Verity.defaultState,
    show strat.toNat = 3 from by decide +kernel,show tok.toNat = 4 from by decide +kernel,
    show cdo.toNat = 7 from by decide +kernel,
    show aa.toNat = 1 from by decide +kernel,show bb.toNat = 2 from by decide +kernel]

theorem stamp_zero (post : Bool) (u : Address) :
    (before post).storageWords (.scoped (strategyOf (before post)).toNat (.mapChain 219 [u.toNat] 1)) = 0 := by
  have hs : strategyOf (before post) = strat := by cases post <;> decide +kernel
  rw [hs]
  simp [before,base,InvClaimsWitness.before,ClaimNonvacuity.before,CE4Deployed.before,
    CE4.before,epochDD,epochBase,cdoBase,Links.writeKey,Links.writeScopedAddr,
    ContractState.writeContractSlot,ContractState.writeSlot,ContractState.writeSlot,ContractState.writeAddrSlot,
    ContractState.withStorageWords,Verity.defaultState,
    show strat.toNat = 3 from by decide +kernel,show tok.toNat = 4 from by decide +kernel,
    show cdo.toNat = 7 from by decide +kernel,
    show aa.toNat = 1 from by decide +kernel,show bb.toNat = 2 from by decide +kernel]

theorem open_zero (post : Bool) (u : Address) : openAPR0Principal (before post) u = 0 := by
  unfold openAPR0Principal; rw [principal_zero post]; split <;> rfl

theorem before_InvD (post : Bool) : InvD (before post) := by
  have hi := InvClaimsWitness.before_ClosureInvD.1.1.1
  have hs : strategyOf (before post) = strategyOf base := rfl
  have ht : tokenOf (before post) = tokenOf base := rfl
  have ha : aaOf (before post) = aaOf base := rfl
  have hb : bbOf (before post) = bbOf base := rfl
  have hd : DeployState (before post) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · exact deployment_of_keep hi.1.deployment
        ⟨rfl,rfl,by
          intro k hk
          cases k <;> simp [IsAddrKey] at hk <;> simp [before,ContractState.writeContractSlot,ContractState.writeSlot,Links.writeKey]
          all_goals rename_i k'; cases k' <;> simp [IsAddrKey] at hk <;> simp [before,ContractState.writeContractSlot,ContractState.writeSlot,Links.writeKey]⟩ rfl
    · constructor
      · simpa [TokenConsistency,ht,before,ContractState.writeContractSlot,ContractState.writeSlot,Links.writeKey,ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,ContractState.storageAddr,ContractState.withStorageWords,Tokens.ERC20._balances,Tokens.ERC20._totalSupply] using hi.1.underlying.balances_le_supply
      · exact ((before post).storageWords (.contractSlot (tokenOf (before post)).toNat 2)).isLt
    · constructor
      · simpa [TokenConsistency,hs,before,ContractState.writeContractSlot,ContractState.writeSlot,Links.writeKey,ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,ContractState.storageAddr,ContractState.withStorageWords,ERC20Upgradeable._balances,ERC20Upgradeable._totalSupply] using hi.1.strategy.balances_le_supply
      · exact ((before post).storageWords (.contractSlot (strategyOf (before post)).toNat 103)).isLt
    · simpa [RecoveryInitialized,IdleCreditVault.defaultRecoveryInitialized,hs,before,ContractState.writeContractSlot,ContractState.writeSlot,Links.writeKey,ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,ContractState.storageAddr,ContractState.withStorageWords] using hi.1.initialized
    · constructor <;> cases post <;> decide +kernel
  apply InvD.ofPhase4
  · refine ⟨hd,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · right; unfold Checkpoint; cases post <;> decide +kernel
    · left; cases post <;> decide +kernel
    · exact hi.2.fee
    · constructor
      · intro h; exact False.elim ((by cases post <;> decide +kernel : (before post).readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0) h)
      · intro _; simp_rw [open_zero post]; simp only [Finset.sum_const_zero]; cases post <;> decide +kernel
    · intro u; rw [basis_eq post u]
      have hm : (before post).storageWords (.scoped (strategyOf (before post)).toNat (.map 101 u)) = base.storageWords (.scoped (strategyOf base).toNat (.map 101 u)) := by
        rw [hs]
        simp [before,Links.writeKey,ContractState.writeSlot,ContractState.withStorageWords]
      simpa only [ERC20Upgradeable._balances,hm] using hi.2.no_orphans u
    · simpa [instantEpochBucket,instantReceipt,hs,before,ContractState.writeContractSlot,ContractState.writeSlot,Links.writeKey,ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,ContractState.storageAddr,ContractState.withStorageWords] using hi.2.instant_epochs
    · unfold ReserveBound; cases post <;> decide +kernel
    · unfold CdoNoReceipts; rw [basis_eq post]; exact hi.2.cdo_no_receipts
    · intro u; rw [principal_zero post u,stamp_zero post u]; constructor
      · exact Nat.zero_le _
      · intro _; rfl
    · intro _ h; exact False.elim ((by cases post <;> decide +kernel : (before post).readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0) h)
  · unfold RunningPaused; cases post <;> decide +kernel
  · exact hi.2.tranches_distinct



theorem before_ClosureInvD (post : Bool) : ClosureInvD (before post) := by
  have hi := InvClaimsWitness.before_ClosureInvD
  have ht : TrancheConsistency (before post) := by
    constructor
    all_goals constructor
    · simpa [TokenConsistency,before,Links.writeKey,ContractState.writeSlot,
        ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,
        ContractState.storageAddr,ContractState.withStorageWords] using hi.1.1.2.aa.balances_le_supply
    · exact ((before post).storageWords (.contractSlot (aaOf (before post)).toNat 2)).isLt
    · simpa [TokenConsistency,before,Links.writeKey,ContractState.writeSlot,
        ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,
        ContractState.storageAddr,ContractState.withStorageWords] using hi.1.1.2.bb.balances_le_supply
    · exact ((before post).storageWords (.contractSlot (bbOf (before post)).toNat 2)).isLt
  have hp : DefaultPhase (before post) := by
    cases post <;> constructor <;> (try simp only [recoveryFinalized]) <;> decide +kernel
  refine ⟨⟨⟨before_InvD post,ht⟩,hp⟩,?_⟩
  apply lossPriceEpochs_transport hi.2
  · intro e
    rw [show strategyOf (before post) = strategyOf base from rfl]
    simp [before,Links.writeKey,ContractState.writeSlot,ContractState.withStorageWords]
  · cases post <;> decide +kernel

/-- Both generated default branches pay a nonzero 200-unit claim from full closure. -/
theorem default_nonvacuous (post : Bool) : ∃ s q t, ClosureInvD s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    (recoveryFinalized s ↔ post = true) ∧
    s.readSlot IdleCDOEpochVariant.defaulted.slot = 1 ∧
    s.storageWords (.contractSlot (strategyOf s).toNat 222) = 200 ∧
    IdleCreditVault.claimWithdrawRequest ctx user
      (s.enterHop s.thisAddress (strategyOf s)) = .success 200 q ∧
    IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success () t ∧
    t = s.exitHop q s.thisAddress (strategyOf s) ∧
    DefaultPhase t ∧ TrancheConsistency t ∧ RunningPaused t ∧ LossPriceEpochs t := by
  have hok : okB ((IdleCDOEpochVariant.claimWithdrawRequest ctx).run (before post)) = true := by cases post <;> decide +kernel
  obtain ⟨v,t,hr⟩ := ok_of_okB hok
  have h : IdleCDOEpochVariant.claimWithdrawRequest ctx (before post) = .success () t := by
    cases v; exact run_success_iff.mp hr
  obtain ⟨amount,q,hq,he⟩ := cdo_claimWithdrawRequest_hop (before_ClosureInvD post) h
  have hv : (match (IdleCreditVault.claimWithdrawRequest ctx (before post).sender).run
      ((before post).enterHop (before post).thisAddress (strategyOf (before post))) with
      | .success a _ => a | .revert _ _ => 0) = 200 := by cases post <;> decide +kernel
  rw [run_success_iff.mpr hq] at hv
  dsimp only at hv
  have hu : (before post).sender = user := by rfl
  have hc : (before post).thisAddress = cdo := by rfl
  have hs : strategyOf (before post) = strat := by cases post <;> decide +kernel
  have ht : tokenOf (before post) = tok := by cases post <;> decide +kernel
  have href : RefinesPareto ctx (before post).thisAddress (strategyOf (before post)) (tokenOf (before post)) := by
    rw [hc,hs,ht]; exact pareto_refines _ _ _
  refine ⟨before post,q,t,before_ClosureInvD post,href,?_,?_,?_,?_,h,he,?_,?_,?_,?_⟩
  · unfold recoveryFinalized; cases post <;> decide +kernel
  · cases post <;> decide +kernel
  · cases post <;> decide +kernel
  · simpa only [hu,hv] using hq
  · exact cdo_claimWithdrawRequest_preserves_DefaultPhase (before_ClosureInvD post) h
  · exact cdo_claimWithdrawRequest_preserves_TrancheConsistency (before_ClosureInvD post) h
  · exact cdo_claimWithdrawRequest_preserves_RunningPaused (before_ClosureInvD post) h
  · exact cdo_claimWithdrawRequest_preserves_lossPriceEpochs
      ⟨(before_ClosureInvD post).1.1.1,(before_ClosureInvD post).2⟩ h
end ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsDefaultWitness
