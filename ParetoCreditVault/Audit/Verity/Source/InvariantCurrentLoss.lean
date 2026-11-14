import ParetoCreditVault.Audit.Verity.Source.InvariantPreLoss

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimCE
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
 Links.writeKey s (.scoped strat.toNat (.mapUint 230 1)) 1000000000000000000

def run := (IdleCDOEpochVariant.claimWithdrawRequest ctx).run before
 theorem succeeds : okB run = true := by decide +kernel
 def after := match run with | .success _ s => s | .revert _ s => s
 theorem fields : after.storageWords (.contractSlot strat.toNat 218) = 200 ∧
 after.storageWords (.scoped strat.toNat (.mapChain 219 [user.toNat] 0)) = 0 ∧
 after.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by decide +kernel
end ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimCE

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimCE
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 200000

theorem strat_nat : strat.toNat = 3 := by decide +kernel

theorem before_addresses : strategyOf before = strat ∧ tokenOf before = tok ∧
 aaOf before = aa ∧ bbOf before = bb ∧ before.thisAddress = cdo := by decide +kernel

theorem underlying_words (k : StorageKey) : before.storageWords (.scoped tok.toNat k) = ClaimPhaseCE.before.storageWords (.scoped tok.toNat k) := by
  change (if StorageKey.scoped 4 k = .scoped 3 (.mapUint 230 1) then 1000000000000000000 else
    if StorageKey.scoped 4 k = .scoped 3 (.map 215 user) then 1 else
    if StorageKey.scoped 4 k = .scoped 3 (.mapChain 219 [user.toNat] 1) then 1 else
    if StorageKey.scoped 4 k = .contractSlot 3 216 then 1 else
    if StorageKey.scoped 4 k = .slot IdleCDOEpochVariant.epochEndDate.slot then 1000 else
    ClaimPhaseCE.before.storageWords (.scoped 4 k)) = _
  simp only [StorageKey.scoped.injEq, reduceCtorEq, Nat.reduceEqDiff, false_and, if_false]
  rfl

theorem share_words (u : Address) : before.storageWords (.scoped strat.toNat (.map 101 u)) = ClaimPhaseCE.before.storageWords (.scoped strat.toNat (.map 101 u)) := by
  change (if StorageKey.scoped 3 (.map 101 u) = .scoped 3 (.mapUint 230 1) then 1000000000000000000 else
    if StorageKey.scoped 3 (.map 101 u) = .scoped 3 (.map 215 user) then 1 else
    if StorageKey.scoped 3 (.map 101 u) = .scoped 3 (.mapChain 219 [user.toNat] 1) then 1 else
    if StorageKey.scoped 3 (.map 101 u) = .contractSlot 3 216 then 1 else
    if StorageKey.scoped 3 (.map 101 u) = .slot IdleCDOEpochVariant.epochEndDate.slot then 1000 else
    ClaimPhaseCE.before.storageWords (.scoped 3 (.map 101 u))) = _
  simp only [StorageKey.scoped.injEq, StorageKey.map.injEq, reduceCtorEq, Nat.reduceEqDiff, true_and, false_and, if_false]
  rfl

theorem basis_eq (u : Address) : receiptShareBasis before u = receiptShareBasis ClaimPhaseCE.before u := by
 have frame (k : StorageKey)
     (h1 : k ≠ .mapUint 230 1) (h2 : k ≠ .map 215 user)
     (h3 : k ≠ .mapChain 219 [user.toNat] 1) :
     before.storageWords (.scoped 3 k) = ClaimPhaseCE.before.storageWords (.scoped 3 k) := by
   change (if StorageKey.scoped 3 k = .scoped 3 (.mapUint 230 1) then 1000000000000000000 else
     if StorageKey.scoped 3 k = .scoped 3 (.map 215 user) then 1 else
     if StorageKey.scoped 3 k = .scoped 3 (.mapChain 219 [user.toNat] 1) then 1 else
     if StorageKey.scoped 3 k = .contractSlot 3 216 then 1 else
     if StorageKey.scoped 3 k = .slot IdleCDOEpochVariant.epochEndDate.slot then 1000 else
     ClaimPhaseCE.before.storageWords (.scoped 3 k)) = _
   simp only [StorageKey.scoped.injEq, true_and, h1, h2, h3, reduceCtorEq, if_false]
 have ho : strategyOf ClaimPhaseCE.before = strat := by decide +kernel
 unfold receiptShareBasis
 rw [before_addresses.1,ho]
 change _ = _
 have hs : strat.toNat = 3 := strat_nat
 simp only [hs]
 rw [frame (.map 209 u) (by simp) (by simp) (by simp),
   frame (.map 210 u) (by simp) (by simp) (by simp),
   frame (.map 227 u) (by simp) (by simp) (by simp),
   frame (.mapChain 219 [u.toNat] 0) (by simp) (by simp) (by simp),
   frame (.mapChain 219 [u.toNat] 2) (by simp) (by simp) (by simp)]

theorem base_principal_zero (u : Address) (offset : Nat) : cdoBase.storageWords (.scoped 3 (.mapChain 219 [u.toNat] offset)) = 0 := by
 simp [cdoBase, Links.writeKey, Links.writeScopedAddr, ContractState.writeSlot,
   ContractState.writeAddrSlot, ContractState.withStorageWords, _root_.Verity.defaultState]

theorem epoch_principal_zero (u : Address) (offset : Nat) : epochDD.storageWords (.scoped 3 (.mapChain 219 [u.toNat] offset)) = 0 := by
 have hs : strat.toNat = 3 := by decide +kernel
 have ha : aa.toNat = 1 := by decide +kernel
 simp only [epochDD, Links.writeScopedAddr, Links.writeKey, ContractState.withStorageWords,
   hs, StorageKey.scoped.injEq, reduceCtorEq, and_false, if_false]
 simp only [epochBase, Links.writeKey, ContractState.writeContractSlot, ContractState.writeSlot,
   ContractState.withStorageWords, hs, ha, Nat.reduceBEq, Bool.false_eq_true, if_false,
   beq_iff_eq, StorageKey.scoped.injEq, reduceCtorEq, Nat.reduceEqDiff,
   false_and, and_false, true_and, if_false]
 exact base_principal_zero u offset

theorem ce4_principal_zero (u : Address) (offset : Nat) : CE4Deployed.before.storageWords (.scoped 3 (.mapChain 219 [u.toNat] offset)) = 0 := by
 have hs : strat.toNat = 3 := by decide +kernel
 have ht : tok.toNat = 4 := by decide +kernel
 have ha : aa.toNat = 1 := by decide +kernel
 simp only [CE4Deployed.before, Links.writeKey, ContractState.writeContractSlot, ContractState.writeSlot,
   ContractState.withStorageWords, hs, ht, Nat.reduceBEq, Bool.false_eq_true, if_false,
   beq_iff_eq, StorageKey.scoped.injEq, reduceCtorEq, Nat.reduceEqDiff,
   false_and, true_and, if_false]
 simp only [CE4.before, Links.writeScopedAddr, Links.writeKey, ContractState.writeContractSlot, ContractState.writeSlot,
   ContractState.withStorageWords, hs, ha, Nat.reduceBEq, Bool.false_eq_true, if_false,
   beq_iff_eq, StorageKey.scoped.injEq, reduceCtorEq, false_and, true_and, if_false]
 exact epoch_principal_zero u offset

theorem legacy_principal_zero (u : Address) (hu : u ≠ user) (offset : Nat) : AprPrepareCE.before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] offset)) = 0 := by
 have hs : strat.toNat = 3 := by decide +kernel
 have ht : tok.toNat = 4 := by decide +kernel
 have ha : aa.toNat = 1 := by decide +kernel
 have hb : bb.toNat = 2 := by decide +kernel
 have hc : cdo.toNat = 7 := by decide +kernel
 have hn : u.toNat ≠ user.toNat := Steps.natne hu
 simp only [AprPrepareCE.before, ContractState.writeContractSlot, ContractState.writeSlot,
   ContractState.withStorageWords, hs, Nat.reduceBEq, Bool.false_eq_true, if_false,
   beq_iff_eq, reduceCtorEq, if_false]
 simp only [LegacyReset.before, Links.writeKey, ContractState.writeContractSlot, ContractState.writeSlot,
   ContractState.withStorageWords, hs, Nat.reduceBEq, Bool.false_eq_true, if_false,
   beq_iff_eq, StorageKey.scoped.injEq, StorageKey.mapChain.injEq, reduceCtorEq,
   List.cons.injEq, hn, false_and, true_and, and_true, if_false]
 exact ce4_principal_zero u offset

theorem principal_other_zero (u : Address) (hu : u ≠ user) : before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 := by
 have frame : before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) =
     ClaimPhaseCE.before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) := by
   change (if StorageKey.scoped 3 (.mapChain 219 [u.toNat] 0) = .scoped 3 (.mapUint 230 1) then 1000000000000000000 else
     if StorageKey.scoped 3 (.mapChain 219 [u.toNat] 0) = .scoped 3 (.map 215 user) then 1 else
     if StorageKey.scoped 3 (.mapChain 219 [u.toNat] 0) = .scoped 3 (.mapChain 219 [user.toNat] 1) then 1 else
     if StorageKey.scoped 3 (.mapChain 219 [u.toNat] 0) = .contractSlot 3 216 then 1 else
     if StorageKey.scoped 3 (.mapChain 219 [u.toNat] 0) = .slot IdleCDOEpochVariant.epochEndDate.slot then 1000 else
     ClaimPhaseCE.before.storageWords (.scoped 3 (.mapChain 219 [u.toNat] 0))) = _
   simp only [StorageKey.scoped.injEq, StorageKey.mapChain.injEq, reduceCtorEq,
     Nat.reduceEqDiff, and_false, if_false]
   rfl
 rw [frame, ClaimPhaseCE.strategy_words]
 exact legacy_principal_zero u hu 0

theorem open_principal_eq (u : Address) : openAPR0Principal before u = openAPR0Principal ClaimPhaseCE.before u := by
  by_cases hu : u = user
  · subst u; decide +kernel
  · have ho : strategyOf ClaimPhaseCE.before = strat := by decide +kernel
    have hp : ClaimPhaseCE.before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 := by
      rw [ClaimPhaseCE.strategy_words]
      exact legacy_principal_zero u hu 0
    unfold openAPR0Principal
    simp only [before_addresses.1, ho, principal_other_zero u hu, hp,
      show (0 : Uint256).val = 0 from rfl, ite_self]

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

theorem stamp_other_zero (u : Address) (hu : u ≠ user) :
    before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) = 0 := by
  have hn := Steps.natne hu
  have frame : before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) =
      ClaimPhaseCE.before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) := by
    change (if StorageKey.scoped 3 (.mapChain 219 [u.toNat] 1) = .scoped 3 (.mapUint 230 1) then 1000000000000000000 else
      if StorageKey.scoped 3 (.mapChain 219 [u.toNat] 1) = .scoped 3 (.map 215 user) then 1 else
      if StorageKey.scoped 3 (.mapChain 219 [u.toNat] 1) = .scoped 3 (.mapChain 219 [user.toNat] 1) then 1 else
      if StorageKey.scoped 3 (.mapChain 219 [u.toNat] 1) = .contractSlot 3 216 then 1 else
      if StorageKey.scoped 3 (.mapChain 219 [u.toNat] 1) = .slot IdleCDOEpochVariant.epochEndDate.slot then 1000 else
      ClaimPhaseCE.before.storageWords (.scoped 3 (.mapChain 219 [u.toNat] 1))) = _
    simp only [StorageKey.scoped.injEq, StorageKey.mapChain.injEq, reduceCtorEq,
      List.cons.injEq, hn, true_and, false_and, and_true, if_false]
    rfl
  rw [frame, ClaimPhaseCE.strategy_words]
  exact legacy_principal_zero u hu 1

set_option maxHeartbeats 200000 in
theorem before_Phase4InvD : Phase4InvD before := by
 have ho : strategyOf ClaimPhaseCE.before = strat := by decide +kernel
 have ht : tokenOf ClaimPhaseCE.before = tok := by decide +kernel
 have hi := ClaimPhaseCE.before_inv
 refine ⟨before_deployState,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · right; unfold Checkpoint; decide +kernel
 · left; decide +kernel
 · unfold FeeBound; decide +kernel
 · apply phaseAPR0Accounting_of_identity
   have htotal : before.storageWords (.contractSlot strat.toNat 218) = ClaimPhaseCE.before.storageWords (.contractSlot strat.toNat 218) := by decide +kernel
   simpa only [OpenAPR0Accounting,before_addresses.1,ho,IdleCreditVault.apr0TotalPrincipal,htotal,open_principal_eq] using hi.apr0
 · intro u
   change receiptShareBasis before u ≤ (before.storageWords (.scoped strat.toNat (.map 101 u))).val
   rw [basis_eq,share_words]
   exact hi.no_orphans u
 · intro e
   have hh := hi.instant_epochs e
   unfold instantEpochBucket instantReceipt at hh ⊢
   rw [before_addresses.1]
   rw [ho] at hh
   simpa [before,Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,strat_nat] using hh
 · unfold ReserveBound; decide +kernel
 · unfold CdoNoReceipts
   rw [before_addresses.2.2.2.2,basis_eq]
   exact hi.cdo_no_receipts
 · intro u
   by_cases hu : u = user
   · subst u
     constructor
     · decide +kernel
     · intro hz
       have hp : before.storageWords (.scoped (strategyOf before).toNat (.mapChain 219 [user.toNat] 0)) ≠ 0 := by decide +kernel
       exact False.elim (hp hz)
   · have hn : u.toNat ≠ user.toNat := Steps.natne hu
     have hs : strat.toNat = 3 := by decide +kernel
     have ht : tok.toNat = 4 := by decide +kernel
     have ha : aa.toNat = 1 := by decide +kernel
     have hb : bb.toNat = 2 := by decide +kernel
     simp [before_addresses.1, stamp_other_zero u hu]
 · intro hend _
   have he : before.readSlot IdleCDOEpochVariant.epochEndDate.slot = 1000 := by decide +kernel
   rw [hend] at he
   contradiction
end ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimCE

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimCE
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem actual_success : ∃ v, IdleCDOEpochVariant.claimWithdrawRequest ctx before = .success v after := by
  obtain ⟨value, state, hrun⟩ := ok_of_okB succeeds
  have he : after = state := by simp [after, hrun]
  exact ⟨value, by simpa only [he] using run_success_iff.mp hrun⟩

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
end ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimCE
