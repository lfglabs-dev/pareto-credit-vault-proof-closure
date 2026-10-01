import ParetoCreditVault.Audit.Verity.Source.InvariantRunning

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.DepositAliasCE
open _root_.Verity
open scoped BigOperators
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before : ContractState :=
  let s := DepositNonvacuity.before.writeAddrSlot IdleCDOEpochVariant.BBTranche.slot aa
  let s := s.writeSlot lastNAVBBSlot 1000000000
  let s := Links.writeKey s (.scoped strat.toNat (.map 101 cdo)) 2000000000
  s.writeContractSlot strat.toNat 103 2000000000

theorem wired : CdoWired strat tok aa aa before := by
  constructor <;> decide +kernel

theorem underlying_consistent : TokenConsistency before tok 0 2 := by
  apply tokenConsistency_of_single_balance RequestResetCE.requester 100000000
  · intro u
    have hi := RequestResetCE.address_index u
    have hv : (100000000 : Uint256).val = 100000000 := by decide +kernel
    have hs : strat.toNat = 3 := by decide +kernel
    have ht : tok.toNat = 4 := by decide +kernel
    have hc : cdo.toNat = 7 := by decide +kernel
    have ha : aa.toNat = 1 := by decide +kernel
    have hbb : bb.toNat = 2 := by decide +kernel
    simp [before, DepositNonvacuity.before, CE4Deployed.before, CE4.before, epochDD, epochBase, cdoBase,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, Tokens.ERC20._balances, Tokens.ERC20._totalSupply,
      Tokens.ERC20._allowances, ERC20Upgradeable._allowances, IdleCreditVault.defaultRecoveryInitialized,
      hs, ht, hc, ha, hbb, hi, hv]
  · decide +kernel

theorem strategy_consistent : TokenConsistency before strat 101 103 := by
  apply tokenConsistency_of_single_balance CE4Deployed.cdoIndex 2000000000
  · intro u
    have hi := CE4Deployed.address_cdo_index u
    have hv : (2000000000 : Uint256).val = 2000000000 := by decide +kernel
    have hs : strat.toNat = 3 := by decide +kernel
    have ht : tok.toNat = 4 := by decide +kernel
    have hc : cdo.toNat = 7 := by decide +kernel
    have ha : aa.toNat = 1 := by decide +kernel
    have hbb : bb.toNat = 2 := by decide +kernel
    simp [before, DepositNonvacuity.before, CE4Deployed.before, CE4.before, epochDD, epochBase, cdoBase,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, ERC20Upgradeable._balances,
      Tokens.ERC20._allowances, ERC20Upgradeable._allowances, IdleCreditVault.defaultRecoveryInitialized,
      hs, ht, hc, ha, hbb, hi, hv]
    all_goals split_ifs <;> simp_all
  · decide +kernel

theorem deployed : DeployState before := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact ⟨wired,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · change TokenConsistency before tok 0 2
    exact underlying_consistent
  · change TokenConsistency before strat 101 103
    exact strategy_consistent
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel

theorem receipts_zero : ReceiptWordsZero before := by
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hbb : bb.toNat = 2 := by decide +kernel
  unfold ReceiptWordsZero
  rw [show strategyOf before = strat from by decide +kernel]
  simp [before, DepositNonvacuity.before, CE4Deployed.before, CE4.before, epochDD, epochBase, cdoBase,
    Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
    ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
    Verity.defaultState, hs, ht, hc, ha, hbb]

theorem stamp_zero (u : Address) :
    before.storageWords (.scoped (strategyOf before).toNat (.mapChain 219 [u.toNat] 1)) = 0 := by
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hbb : bb.toNat = 2 := by decide +kernel
  rw [show strategyOf before = strat from by decide +kernel]
  simp [before, DepositNonvacuity.before, CE4Deployed.before, CE4.before, epochDD, epochBase, cdoBase,
    Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
    ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
    Verity.defaultState, hs, ht, hc, ha, hbb]

theorem before_RunningInvD : RunningInvD before := by
  constructor
  · refine ⟨deployed,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · right; unfold Checkpoint; decide +kernel
    · right; unfold Checkpoint; decide +kernel
    · unfold FeeBound; decide +kernel
    · apply phaseAPR0Accounting_of_identity
      exact openAPR0Accounting_of_zero receipts_zero (by decide +kernel)
    · exact noOrphanReceipts_of_zero receipts_zero
    · exact (receiptAccounting_of_zero receipts_zero (by decide +kernel)).instant
    · unfold ReserveBound; decide +kernel
    · exact cdoNoReceipts_of_zero receipts_zero
    · exact apr0StampRange_of_zero_stamps stamp_zero
    · exact closedPoolAPR0_of_zero receipts_zero (by decide +kernel)
  · apply RunningPaused.of_not_running
    decide +kernel

def result := (IdleCDOEpochVariant.depositAA ctx 1000000).run before
def after := match result with | .success _ t => t | .revert _ t => t
attribute [local irreducible] after

theorem succeeds : okB result = true := by decide +kernel

theorem actual_success : ∃ v, IdleCDOEpochVariant.depositAA ctx 1000000 before = .success v after := by
  obtain ⟨v,t,h⟩ := ok_of_okB succeeds
  have ht : after = t := by simp [after,h]
  exact ⟨v,by simpa only [ht] using run_success_iff.mp h⟩

theorem after_not_checkpoint : ¬ EmptyOrCheckpoint after (bbOf after)
    IdleCDOEpochVariant.priceBB.slot IdleCDOEpochVariant.lastNAVBB.slot := by
  unfold EmptyOrCheckpoint Checkpoint
  decide +kernel

theorem depositAA_breaks_RunningInvD : ∃ s t v, RunningInvD s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = 0 ∧
    IdleCDOEpochVariant.depositAA ctx 1000000 s = .success v t ∧ ¬ RunningInvD t := by
  obtain ⟨v,h⟩ := actual_success
  have href : RefinesPareto ctx before.thisAddress (strategyOf before) (tokenOf before) := by
    change RefinesPareto ctx cdo strat tok
    exact pareto_refines cdo strat tok
  exact ⟨before,after,v,before_RunningInvD,href,by decide +kernel,h,
    fun hi => after_not_checkpoint hi.1.2.bb⟩
theorem excluded_InvD : ¬ InvD before := by
  intro hi
  have hab : aaOf before = bbOf before := by decide +kernel
  exact hi.2.tranches_distinct hab

end ParetoCreditVault.Audit.Verity.Source.Invariant.DepositAliasCE
