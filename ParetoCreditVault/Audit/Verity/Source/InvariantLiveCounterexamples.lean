import ParetoCreditVault.Audit.Verity.Source.InvariantRunningEntries

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimPausedCE
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before : ContractState :=
 let s := ClaimPhaseCE.before.writeSlot IdleCDOEpochVariant.epochEndDate.slot 1000
 let s := s.writeContractSlot strat.toNat 216 1
 let s := Links.writeKey s (.scoped strat.toNat (.mapChain 219 [user.toNat] 1)) 1
 let s := Links.writeKey s (.scoped strat.toNat (.map 215 user)) 1
 (Links.writeKey s (.scoped strat.toNat (.mapUint 230 1)) 1000000000000000000).writeSlot IdleCDOEpochVariant._paused.slot 1

def run := (IdleCDOEpochVariant.claimWithdrawRequest ctx).run before
 theorem succeeds : okB run = true := by decide +kernel
 def after := match run with | .success _ s => s | .revert _ s => s
 theorem fields : after.storageWords (.contractSlot strat.toNat 218) = 200 ∧
 after.storageWords (.scoped strat.toNat (.mapChain 219 [user.toNat] 0)) = 0 ∧
 after.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by decide +kernel
end ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimPausedCE

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimPausedCE
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem strat_nat : strat.toNat = 3 := by decide +kernel

theorem before_addresses : strategyOf before = strat ∧ tokenOf before = tok ∧
 aaOf before = aa ∧ bbOf before = bb ∧ before.thisAddress = cdo := by decide +kernel

theorem underlying_words (k : StorageKey) : before.storageWords (.scoped tok.toNat k) = ClaimPhaseCE.before.storageWords (.scoped tok.toNat k) := by
 have hs : strat.toNat = 3 := by decide +kernel
 have ht : tok.toNat = 4 := by decide +kernel
 simp [before,Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,hs,ht]

theorem share_words (u : Address) : before.storageWords (.scoped strat.toNat (.map 101 u)) = ClaimPhaseCE.before.storageWords (.scoped strat.toNat (.map 101 u)) := by
 simp [before,Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,strat_nat]

theorem basis_eq (u : Address) : receiptShareBasis before u = receiptShareBasis ClaimPhaseCE.before u := by
 have ho : strategyOf ClaimPhaseCE.before = strat := by decide +kernel
 unfold receiptShareBasis
 rw [before_addresses.1,ho]
 simp [before,Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,strat_nat]

theorem principal_other_zero (u : Address) (hu : u ≠ user) : before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 := by
 have hs : strat.toNat = 3 := by decide +kernel
 have ht : tok.toNat = 4 := by decide +kernel
 have ha : aa.toNat = 1 := by decide +kernel
 have hb : bb.toNat = 2 := by decide +kernel
 have hc : cdo.toNat = 7 := by decide +kernel
 have hn : u.toNat ≠ user.toNat := Steps.natne hu
 simp [before,ClaimPhaseCE.before,AprPrepareCE.before,LegacyReset.before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
   Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,ContractState.writeSlot,
   ContractState.writeAddrSlot,ContractState.withStorageWords,Verity.defaultState,hs,ht,ha,hb,hc,hn]

theorem open_principal_eq (u : Address) : openAPR0Principal before u = openAPR0Principal ClaimPhaseCE.before u := by
 by_cases hu : u = user
 · subst u; decide +kernel
 · have hn : u.toNat ≠ user.toNat := Steps.natne hu
   have ho : strategyOf ClaimPhaseCE.before = strat := by decide +kernel
   have hp : ClaimPhaseCE.before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 := by
     simpa [before,Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,strat_nat] using principal_other_zero u hu
   unfold openAPR0Principal
   simp only [before_addresses.1,ho,principal_other_zero u hu,hp]
   split_ifs <;> rfl

theorem before_deployState : DeployState before := by
 refine ⟨?_,?_,?_,?_,?_⟩
 · constructor
   · constructor <;> decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
 · rw [before_addresses.2.1]
   have ho : tokenOf ClaimPhaseCE.before = tok := by decide +kernel
   have ht : before.storageWords (.contractSlot tok.toNat 2) = ClaimPhaseCE.before.storageWords (.contractSlot tok.toNat 2) := by decide +kernel
   constructor
   · simpa only [Tokens.ERC20._balances,Tokens.ERC20._totalSupply,underlying_words,ho,ht] using ClaimPhaseCE.before_deploy.underlying.balances_le_supply
   · exact (before.storageWords (.contractSlot tok.toNat 2)).isLt
 · rw [before_addresses.1]
   have ho : strategyOf ClaimPhaseCE.before = strat := by decide +kernel
   have ht : before.storageWords (.contractSlot strat.toNat 103) = ClaimPhaseCE.before.storageWords (.contractSlot strat.toNat 103) := by decide +kernel
   constructor
   · simpa only [ERC20Upgradeable._balances,ERC20Upgradeable._totalSupply,share_words,ho,ht] using ClaimPhaseCE.before_deploy.strategy.balances_le_supply
   · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt
 · unfold RecoveryInitialized; decide +kernel
 · constructor <;> decide +kernel

theorem before_Phase4InvD : Phase4InvD before :=
 phase4_pause_repair CurrentLossClaimCE.before_Phase4InvD
end ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimPausedCE

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimPausedCE
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem actual_success : ∃ v, IdleCDOEpochVariant.claimWithdrawRequest ctx before = .success v after := by
 obtain ⟨v,t,h⟩ := ok_of_okB succeeds
 have he : after = t := by simp [after,h]
 exact ⟨v,by simpa only [he] using run_success_iff.mp h⟩

theorem strategy_success : ∃ v q, IdleCreditVault.claimWithdrawRequest ctx user (before.enterHop cdo strat) = .success v q ∧
 after = before.exitHop q cdo strat := by
 obtain ⟨v,h⟩ := actual_success
 simp only [IdleCDOEpochVariant.claimWithdrawRequest,IdleCDOEpochVariant._strategyClaimWithdrawRequest,bind_assoc_c,pure_bind_c] at h
 peel strategy s1 hstrategy
 obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hstrategy
 peel sender s2 hsender
 obtain ⟨rfl,rfl⟩ := msgSender_inv hsender
 peel claimed s3 hclaim
 have hs : before.readAddrSlot IdleCDOEpochVariant.strategy.slot = strat := by decide +kernel
 have hu : before.sender = user := by decide +kernel
 rw [hs,hu] at hclaim
 obtain ⟨q,hq,rfl⟩ := (hopCall_success (by decide +kernel : before.thisAddress ≠ strat)).mp hclaim
 obtain ⟨rfl,he⟩ := pure_success.mp h
 have hc : before.thisAddress = cdo := before_addresses.2.2.2.2
 exact ⟨claimed,q,by simpa only [hc] using hq,by simpa only [hc] using he.symm⟩

theorem after_principal_other_zero (u : Address) (hu : u ≠ user) : after.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 := by
 obtain ⟨v,q,hq,he⟩ := strategy_success
 have hne : cdo.toNat ≠ strat.toNat := by decide +kernel
 have hSU : (before.enterHop cdo strat).thisAddress.toNat ≠ ((before.enterHop cdo strat).readAddrSlot 204).toNat := by decide +kernel
 have hn : u.toNat ≠ user.toNat := Steps.natne hu
 have hf := claimWithdrawRequest_frame hSU hq (.mapChain 219 [u.toNat] 0) (Or.inr rfl)
   (by simp [FundedKey,hn]) (by simp [PostDefaultKey])
   (fun e => by simp [DefaultedKey,hn]) (fun e => by simp [LossAdjustedKey,hn])
 rw [he,ClaimCore.exitHop_scoped_callee before q cdo strat hne _ rfl,hf,ClaimCore.enterHop_plainNonSlot before cdo strat _ rfl]
 exact principal_other_zero u hu

theorem after_open_principal_zero (u : Address) : openAPR0Principal after u = 0 := by
 have hs : strategyOf after = strat := by decide +kernel
 have hp : after.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 := by
   by_cases hu : u = user
   · subst u; exact fields.2.1
   · exact after_principal_other_zero u hu
 unfold openAPR0Principal
 rw [hs,hp]
 split_ifs <;> rfl

theorem after_not_Phase4InvD : ¬ Phase4InvD after := by
 intro hi
 have h := hi.2.apr0.1 fields.2.2
 clear hi
 have hs : strategyOf after = strat := by decide +kernel
 unfold OpenAPR0Accounting at h
 simp_rw [after_open_principal_zero] at h
 rw [Finset.sum_const_zero,hs] at h
 simp only [IdleCreditVault.apr0TotalPrincipal] at h
 rw [fields.1] at h
 exact (by decide +kernel : ¬ ((200 : Uint256).val = 0)) h

/-- The ten-clause domain permits a non-default current-epoch loss price.
This is a domain gap; deployment reachability is not asserted. -/
theorem cdo_claimWithdrawRequest_breaks_Phase4InvD : ∃ s t v, Phase4InvD s ∧
 IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t ∧ ¬ Phase4InvD t := by
 obtain ⟨v,h⟩ := actual_success
 exact ⟨before,after,v,before_Phase4InvD,h,after_not_Phase4InvD⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimPausedCE



namespace ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimPausedCE
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem before_InvD : InvD before :=
 invD_pause_repair CurrentLossClaimCE.before_Phase4InvD (by decide +kernel)

theorem cdo_claimWithdrawRequest_breaks_InvD : ∃ s t v, InvD s ∧
 IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t ∧ ¬ InvD t := by
 obtain ⟨v,h⟩ := actual_success
 exact ⟨before,after,v,before_InvD,h,fun hi => after_not_Phase4InvD hi.phase4⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimPausedCE

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeSelfRecoveryPausedCE
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before := FinalizeSelfRecoveryCE.before.writeSlot IdleCDOEpochVariant._paused.slot 1

theorem before_InvD : InvD before :=
 invD_pause_repair FinalizeSelfRecoveryCE.before_Phase4InvD (by decide +kernel)

theorem before_collectedBacking : CollectedInstantReserveBacking before :=
 collectedInstantReserveBacking_of_zero_pending (by decide +kernel)

def result := (IdleCDOEpochVariant.finalizeDefault ctx 1 strat).run before
def after := match result with | .success _ t => t | .revert _ t => t
attribute [local irreducible] after

theorem succeeds : okB result = true := by decide +kernel

theorem actual_success : IdleCDOEpochVariant.finalizeDefault ctx 1 strat before = .success () after := by
 obtain ⟨v,t,h⟩ := ok_of_okB succeeds
 cases v
 have ht : after = t := by simp [after,h]
 simpa only [ht] using run_success_iff.mp h

theorem after_cash : after.storageWords (.scoped tok.toNat (.map 0 strat)) = 1 ∧
 after.storageWords (.contractSlot strat.toNat 222) = 2 := by decide +kernel

theorem after_not_InvD : ¬ InvD after := by
 intro hi
 have h := hi.2.reserve
 have hs : strategyOf after = strat := by decide +kernel
 have ht : tokenOf after = tok := by decide +kernel
 unfold ReserveBound at h
 simp only [IdleCreditVault.defaultRecoveryReserve,Tokens.ERC20._balances] at h
 rw [hs,ht,after_cash.2,after_cash.1] at h
 exact (by decide +kernel : ¬ ((2 : Uint256).val ≤ (1 : Uint256).val)) h

theorem cdo_finalizeDefault_breaks_collected_domain : ∃ s t, InvD s ∧
 CollectedInstantReserveBacking s ∧
 IdleCDOEpochVariant.finalizeDefault ctx 1 strat s = .success () t ∧ ¬ InvD t :=
 ⟨before,after,before_InvD,before_collectedBacking,actual_success,after_not_InvD⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeSelfRecoveryPausedCE
