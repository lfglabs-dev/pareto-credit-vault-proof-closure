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

/-- Aliased tranches are outside the reviewed scope: `CdoWired` carries the
operator-approved deployment premise `aa ≠ bb` (SPEC-CHANGES §9). -/
theorem not_wired : ¬ CdoWired strat tok aa aa before := fun hw => hw.aa_ne_bb rfl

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

theorem excluded_DeployState : ¬ DeployState before := by
  intro hd
  have hab : aaOf before = bbOf before := by decide +kernel
  exact hd.deployment.cdo.aa_ne_bb hab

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

/-- Historical M4-7 counterexample, restated on the excluded aliased world:
a successful `depositAA` with `aa = bb` breaks the BB checkpoint. -/
theorem depositAA_alias_breaks_checkpoint : ∃ v,
    aaOf before = bbOf before ∧ ¬ DeployState before ∧
    IdleCDOEpochVariant.depositAA ctx 1000000 before = .success v after ∧
    ¬ EmptyOrCheckpoint after (bbOf after)
      IdleCDOEpochVariant.priceBB.slot IdleCDOEpochVariant.lastNAVBB.slot := by
  obtain ⟨v,h⟩ := actual_success
  exact ⟨v,by decide +kernel,excluded_DeployState,h,after_not_checkpoint⟩

theorem excluded_InvD : ¬ InvD before := by
  intro hi
  have hab : aaOf before = bbOf before := by decide +kernel
  exact hi.2.tranches_distinct hab

end ParetoCreditVault.Audit.Verity.Source.Invariant.DepositAliasCE
