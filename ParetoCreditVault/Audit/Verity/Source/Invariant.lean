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
end ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimCE


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.DepositClosure
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-- Receipt and APR0 components at the actual depositDuringEpoch entry.
The A-P1 checkpoint exception is CE-4; cash-reserve preservation is separate. -/
theorem depositDuringEpoch_preserves_ledger {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hkey : s.readAddrSlot keyringSlot = 0) (hi : Phase4InvD s)
 (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) :
 DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
 (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
 CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t := by
 obtain ⟨htr,_,_,_,hj⟩ := depositDuringEpoch_success href hi.1.deployment.cdo hkey h
 have hne : s.thisAddress ≠ tr := by
   rcases htr with e | e
   · rw [e]; exact hi.1.deployment.cdo.ne_aa
   · rw [e]; exact hi.1.deployment.cdo.ne_bb
 have hk := (ddState_keep amount hi.1.deployment.cdo hne).of_jrnl hj
 have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hk.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have hf := depositDuringEpoch_frame href hi.1.deployment.cdo hkey h
 have hns : (strategyOf s).toNat ≠ s.thisAddress.toNat := Steps.natne hi.1.deployment.cdo.ne_strat.symm
 have hss (n : Nat) (hn : n ≠ 2) (h103 : n ≠ 103) :
   t.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW,hn,h103])
 have hsm (n : Nat) (u : Address) (hn : n ≠ 0) (h101 : n ≠ 101) :
   t.storageWords (.scoped (strategyOf s).toNat (.map n u)) = s.storageWords (.scoped (strategyOf s).toNat (.map n u)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW,hn,h101])
 have hsc (n : Nat) (ks : List Nat) (o : Nat) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) = s.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW])
 have hsu (n : Nat) (e : Uint256) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapUint n e)) = s.storageWords (.scoped (strategyOf s).toNat (.mapUint n e)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW])
 have hdefault : t.readSlot IdleCDOEpochVariant.defaulted.slot = s.readSlot IdleCDOEpochVariant.defaulted.slot := by
   exact hf _ (by simp [OwnAlias]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW]; decide +kernel)
 have hend : t.readSlot IdleCDOEpochVariant.epochEndDate.slot = s.readSlot IdleCDOEpochVariant.epochEndDate.slot := by
   exact hf _ (by simp [OwnAlias]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW]; decide +kernel)
 have hbasis (u : Address) : receiptShareBasis t u = receiptShareBasis s u := by
   unfold receiptShareBasis
   simp only [hst,hsm 209 _ (by decide) (by decide),hsm 210 _ (by decide) (by decide),hsm 227 _ (by decide) (by decide),hsc]
 have hc : CdoNoReceipts t := by unfold CdoNoReceipts; rw [hk.this_eq,hbasis]; exact hi.2.cdo_no_receipts
 refine ⟨cdo_depositDuringEpoch_preserves_DeployState hi.1 h,?_,?_,?_,?_,hc,?_,?_⟩
 · exact depositDuringEpoch_preserves_fee href hi.1.deployment.cdo hkey hi.2.fee h
 · unfold PhaseAPR0Accounting OpenAPR0Accounting openAPR0Principal
   simp only [hst,hdefault,IdleCreditVault.apr0TotalPrincipal,IdleCreditVault.epochNumber,hss 218 (by decide) (by decide),hss 216 (by decide) (by decide),hsc]
   exact hi.2.apr0
 · intro u
   by_cases hu : u = s.thisAddress
   · subst u
     have hzero : receiptShareBasis t s.thisAddress = 0 := by rw [hbasis]; exact hi.2.cdo_no_receipts
     rw [hzero]
     exact Nat.zero_le _
   · have hsbal : t.storageWords (.scoped (strategyOf s).toNat (.map 101 u)) = s.storageWords (.scoped (strategyOf s).toNat (.map 101 u)) :=
       hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW,hu])
     change receiptShareBasis t u ≤ (t.storageWords (.scoped (strategyOf t).toNat (.map 101 u))).val
     rw [hbasis,hst,hsbal]
     exact hi.2.no_orphans u
 · intro e
   unfold instantEpochBucket instantReceipt
   simp only [hst,hsu,hsc]
   exact hi.2.instant_epochs e
 · unfold APR0StampRange
   simp only [hst,hsc,hss 216 (by decide) (by decide)]
   exact hi.2.stamp_range
 · unfold ClosedPoolAPR0 openAPR0Principal
   simp only [hst,hend,hdefault,IdleCreditVault.apr0TotalPrincipal,IdleCreditVault.epochNumber,hss 218 (by decide) (by decide),hss 216 (by decide) (by decide),hsc]
   exact hi.2.closed_pool
end ParetoCreditVault.Audit.Verity.Source.Invariant.DepositClosure


namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem FundedStopNonvacuity.before_Phase4InvD : Phase4InvD FundedStopNonvacuity.before := by
  apply phase4InvD_of_candidate FundedStopNonvacuity.before_CandidateInvD
  · apply apr0StampRange_of_zero_stamps
    intro u
    have hn : strategyOf FundedStopNonvacuity.before = stratAddr := by decide +kernel
    rw [hn]
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [FundedStopNonvacuity.before,StopFundedWitness.fundedState,StopFundedWitness.word,
      stopState,Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,
      ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.withStorageWords,
      Verity.defaultState,ha,hb,hs,ht,hc,hbor,
      IdleCreditVault._balances,IdleCreditVault._totalSupply,IdleCreditVault.pendingWithdraws,
      IdleCreditVault.defaultRecoveryInitialized,IdleCreditVault.maxApr,IdleCDOEpochVariant.epochDuration]
  · exact closedPoolAPR0_of_zero FundedStopNonvacuity.before_receipts_zero (by decide +kernel)
theorem FundedDurationNonvacuity.before_Phase4InvD : Phase4InvD FundedDurationNonvacuity.before := by
  apply phase4InvD_of_candidate FundedDurationNonvacuity.before_CandidateInvD
  · apply apr0StampRange_of_zero_stamps
    intro u
    have hn : strategyOf FundedDurationNonvacuity.before = stratAddr := by decide +kernel
    rw [hn]
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [FundedDurationNonvacuity.before,StopFundedWitness.fundedState,StopFundedWitness.word,
      stopState,Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,
      ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.withStorageWords,
      Verity.defaultState,ha,hb,hs,ht,hc,hbor,
      IdleCreditVault._balances,IdleCreditVault._totalSupply,IdleCreditVault.pendingWithdraws,
      IdleCreditVault.defaultRecoveryInitialized,IdleCreditVault.maxApr,IdleCDOEpochVariant.epochDuration]
  · exact closedPoolAPR0_of_zero FundedDurationNonvacuity.before_receipts_zero (by decide +kernel)
theorem FundedStopNonvacuity.stop_repaired_nonvacuous : ∃ s t, Phase4InvD s ∧
    IdleCDOEpochVariant.stopEpoch FundedStopNonvacuity.ctx 7 0 s = .success () t :=
  ⟨FundedStopNonvacuity.before,FundedStopNonvacuity.finished,FundedStopNonvacuity.before_Phase4InvD,FundedStopNonvacuity.stop_success⟩
theorem FundedDurationNonvacuity.duration_repaired_nonvacuous : ∃ s t, Phase4InvD s ∧
    IdleCDOEpochVariant.stopEpochWithDuration FundedDurationNonvacuity.ctx 7 0 1 0 s = .success () t :=
  ⟨FundedDurationNonvacuity.before,FundedDurationNonvacuity.durationAfter,FundedDurationNonvacuity.before_Phase4InvD,FundedDurationNonvacuity.duration_success⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.NormalClaimClosure
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem claimWithdrawRequest_instant_frame {ctx : Contracts.ExecutableCallContext}
 {user u : Address} {e amount : Uint256} {s t : ContractState}
 (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
 (h : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount t) :
 t.storageWords (.mapUint 229 e) = s.storageWords (.mapUint 229 e) ∧
 t.storageWords (.mapChain 228 [u.toNat,e.val] 0) = s.storageWords (.mapChain 228 [u.toNat,e.val] 0) := by
 constructor
 all_goals apply claimWithdrawRequest_frame hSU h _ (Or.inr rfl)
 all_goals simp [FundedKey,PostDefaultKey,DefaultedKey,LossAdjustedKey]

theorem strategy_claimWithdrawRequest_preserves_instant_epochs {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {user : Address} {v : Uint256}
 (hi : Phase4InvD s)
 (h : IdleCreditVault.claimWithdrawRequest ctx user (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 ∀ e : Uint256, ((s.exitHop t s.thisAddress (strategyOf s)).storageWords
 (.scoped (strategyOf (s.exitHop t s.thisAddress (strategyOf s))).toNat (.mapUint 229 e))).val =
 instantEpochBucket (s.exitHop t s.thisAddress (strategyOf s)) e := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 obtain ⟨hf,ht⟩ := strategyTokenFrm_claimWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
   a v t (strategyTokenState_enter hi.1) h
 have ha : Steps.AddrKeep a t := hf.addr
 have hSU : a.thisAddress.toNat ≠ (a.readAddrSlot 204).toNat := by
   have wi := strategyTokenState_enter hi.1
   dsimp only [a]
   rw [wi.this_eq,wi.underlying_eq]
   exact wi.ne_token
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have hek (k : StorageKey) (hk : k.isPlainNonSlot = true) : a.storageWords k = s.storageWords (.scoped (strategyOf s).toNat k) := ClaimCore.enterHop_plainNonSlot s _ _ k hk
 have hpk (k : StorageKey) (hk : k.isPlainNonSlot = true) : out.storageWords (.scoped (strategyOf s).toNat k) = t.storageWords k := ClaimCore.exitHop_scoped_callee s t _ _ hne k hk
 intro e
 change (out.storageWords (.scoped (strategyOf out).toNat (.mapUint 229 e))).val = instantEpochBucket out e
 unfold instantEpochBucket instantReceipt
 simp only [hst,hpk (.mapUint 229 _) rfl,hpk (.mapChain 228 _ _) rfl,
   (claimWithdrawRequest_instant_frame (u := user) (e := e) hSU h).1,
   (claimWithdrawRequest_instant_frame (e := e) hSU h).2,
   hek (.mapUint 229 _) rfl,hek (.mapChain 228 _ _) rfl]
 exact hi.2.instant_epochs e

theorem cdo_claimWithdrawRequest_preserves_instant_epochs {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : Phase4InvD s)
 (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) :
 ∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e := by
 simp only [IdleCDOEpochVariant.claimWithdrawRequest,IdleCDOEpochVariant._strategyClaimWithdrawRequest,bind_assoc_c,pure_bind_c] at h
 peel strat q1 hStrat
 obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hStrat
 peel sender q2 hSender
 obtain ⟨rfl,rfl⟩ := msgSender_inv hSender
 peel claimed q3 hClaim
 obtain ⟨q,hq,rfl⟩ := (hopCall_success hi.1.deployment.cdo.ne_strat).mp hClaim
 obtain ⟨rfl,rfl⟩ := pure_success.mp h
 exact strategy_claimWithdrawRequest_preserves_instant_epochs hi hq
end ParetoCreditVault.Audit.Verity.Source.Invariant.NormalClaimClosure


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.NormalClaimClosure
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps APR0Closure ClaimCore
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def ActiveEmptyAPR0 (s : ContractState) : Prop := s.readSlot 218 = 0 ∧
 (∑ u : Fin (2^160), activeOpenPrincipal s (Core.Address.ofNat u.val)) = 0

theorem emptyAPR0_of_pairs {s t : ContractState} (hi : ActiveEmptyAPR0 s)
 (ht : t.readSlot 218 = 0) (he : t.readSlot 216 = s.readSlot 216)
 (hp : PrincipalStampPairs s t.storageWords) : ActiveEmptyAPR0 t := by
 refine ⟨ht,?_⟩
 have hl (u : Address) : activeOpenPrincipal t u ≤ activeOpenPrincipal s u := by
   rcases hp u with ⟨h0,h1⟩ | ⟨h0,h1⟩
   · simp only [activeOpenPrincipal,ContractState.readMapChain,ContractState.storageMapChain,he,h0,h1]
     exact Nat.le_refl _
   · simp [activeOpenPrincipal,ContractState.readMapChain,ContractState.storageMapChain,h0,h1]
 have hs := Finset.sum_le_sum (s := Finset.univ) (fun (u : Fin (2^160)) _ => hl (Core.Address.ofNat u.val))
 rw [hi.2] at hs
 exact Nat.eq_zero_of_le_zero hs

theorem clearedWords_total_zero (s : ContractState) (user : Address) (epoch : Uint256) (clear : Bool)
 (hz : s.readSlot 218 = 0) : clearedWords s user epoch clear (.slot 218) = 0 := by
 have hb : s.readSlot 218 ≤ apr0Principal s user := by
   rw [hz]
   change (0 : Nat) ≤ _
   exact Nat.zero_le _
 have hs : s.storageWords (.slot 218) = 0 := hz
 simp [clearedWords,hz,hb,hs]

theorem postDefaultWords_total_zero (s : ContractState) (user : Address)
 (hz : s.readSlot 218 = 0) : postDefaultBurnWords s user (.slot 218) = 0 := by
 simpa [postDefaultBurnWords,ContractState.readSlot,ContractState.storage] using hz

theorem defaultedWords_total_zero (s : ContractState) (user : Address)
 (hz : s.readSlot 218 = 0) : defaultedBurnWords s user (.slot 218) = 0 := by
 simp [defaultedBurnWords,clearedWords_total_zero s user _ _ hz]

theorem lossWords_total_zero (s : ContractState) (user : Address)
 (hz : s.readSlot 218 = 0) : lossBurnWords s user (.slot 218) = 0 := by
 have hs : s.storageWords (.slot 218) = 0 := hz
 simp [lossBurnWords,hs,clearedWords_total_zero s user _ _ hz]

theorem fundedWords_total_zero (s : ContractState) (user : Address)
 (hz : s.readSlot 218 = 0) : fundedWords s user (.slot 218) = 0 := by
 simpa [fundedWords,settledWords,ContractState.readSlot,ContractState.storage] using hz

theorem fundedPayment_preserves_emptyAPR0 {s t : ContractState} {user : Address} {amount : Uint256}
 (hp : FundedPayment s t user amount) (hi : ActiveEmptyAPR0 s) : ActiveEmptyAPR0 t := by
 rcases hp.1 with ⟨_,rfl⟩ | ⟨_,_,_,ht⟩
 · exact hi
 · apply emptyAPR0_of_pairs hi ((ht.hslot 218).trans hi.1) (ht.hslot 216)
   intro u; left
   simp [ht.hplain (.mapChain 219 _ _) rfl,ContractState.readMapChain,ContractState.storageMapChain]

theorem recoveryPayment_preserves_emptyAPR0 {s t : ContractState} {user : Address} {amount : Uint256}
 (hp : RecoveryPayment s t user amount) (hi : ActiveEmptyAPR0 s) : ActiveEmptyAPR0 t := by
 rcases hp.1 with ⟨_,rfl⟩ | ⟨_,ht⟩
 · exact hi
 · have hj : ActiveEmptyAPR0 (s.writeSlot 222 (s.readSlot 222 - amount)) := by
     apply emptyAPR0_of_pairs hi
     · simpa [ContractState.readSlot,ContractState.storage,ContractState.writeSlot] using hi.1
     · simp [ContractState.readSlot,ContractState.storage,ContractState.writeSlot]
     · intro u; left; simp [ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeSlot]
   apply emptyAPR0_of_pairs hj ((ht.hslot 218).trans hj.1) (ht.hslot 216)
   intro u; left
   simp [ht.hplain (.mapChain 219 _ _) rfl,ContractState.readMapChain,ContractState.storageMapChain]

theorem postDefault_preserves_emptyAPR0 {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : PostDefaultClaimPost s t user amount) (hi : ActiveEmptyAPR0 s) : ActiveEmptyAPR0 t := by
 rcases hf.2 with ⟨_,rfl⟩ | ⟨_,m,hm,ha,hs,hp⟩
 · exact hi
 · apply recoveryPayment_preserves_emptyAPR0 hp
   apply emptyAPR0_of_pairs hi
   · exact (hm (.slot 218)).trans (postDefaultWords_total_zero s user hi.1)
   · simp [ContractState.readSlot,ContractState.storage,hm,postDefaultBurnWords]
   · intro u; simpa only [hm] using postDefaultWords_pairs s user u

theorem defaulted_preserves_emptyAPR0 {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : DefaultedClaimPost s t user amount) (hi : ActiveEmptyAPR0 s) : ActiveEmptyAPR0 t := by
 obtain ⟨_,m,hm,ha,hs,hp⟩ := hf
 apply recoveryPayment_preserves_emptyAPR0 hp
 apply emptyAPR0_of_pairs hi
 · exact (hm (.slot 218)).trans (defaultedWords_total_zero s user hi.1)
 · simp [ContractState.readSlot,ContractState.storage,hm,defaultedBurnWords,clearedWords]
 · intro u; simpa only [hm] using defaultedWords_pairs s user u

theorem loss_preserves_emptyAPR0 {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : LossAdjustedClaimPost s t user amount) (hi : ActiveEmptyAPR0 s) : ActiveEmptyAPR0 t := by
 obtain ⟨_,m,hm,ha,hs,hp⟩ := hf
 apply fundedPayment_preserves_emptyAPR0 hp
 apply emptyAPR0_of_pairs hi
 · exact (hm (.slot 218)).trans (lossWords_total_zero s user hi.1)
 · simp [ContractState.readSlot,ContractState.storage,hm,lossBurnWords,clearedWords]
 · intro u; simpa only [hm] using lossWords_pairs s user u

theorem funded_preserves_emptyAPR0 {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : FundedPost ctx s t user amount) (hi : ActiveEmptyAPR0 s) : ActiveEmptyAPR0 t := by
 obtain ⟨_,m,hm,ha,hs,hp⟩ := hf.1
 apply fundedPayment_preserves_emptyAPR0 hp
 apply emptyAPR0_of_pairs hi
 · exact (hm (.slot 218)).trans (fundedWords_total_zero s user hi.1)
 · simp [ContractState.readSlot,ContractState.storage,hm,fundedWords,settledWords]
 · intro u; simpa only [hm] using fundedWords_pairs s user u

theorem claimWithdrawRequest_preserves_emptyAPR0 {ctx : Contracts.ExecutableCallContext}
 {user : Address} {amount : Uint256} {s t : ContractState}
 (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat) (hi : ActiveEmptyAPR0 s)
 (h : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount t) : ActiveEmptyAPR0 t := by
 have hp := (claimWithdrawRequest_success hSU h).2
 rcases hp with ⟨_,_,hp⟩ | ⟨d,l,aD,aL,aF,hd,hl,hf,_⟩
 · exact postDefault_preserves_emptyAPR0 hp hi
 · apply funded_preserves_emptyAPR0 hf
   apply loss_preserves_emptyAPR0 hl
   rcases hd with ⟨_,rfl,_⟩ | ⟨_,_,hd⟩
   · exact hi
   · exact defaulted_preserves_emptyAPR0 hd hi
theorem strategy_claimWithdrawRequest_preserves_closedPool {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {user : Address} {v : Uint256}
 (hi : Phase4InvD s)
 (h : IdleCreditVault.claimWithdrawRequest ctx user (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 ClosedPoolAPR0 (s.exitHop t s.thisAddress (strategyOf s)) := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 obtain ⟨hf,ht⟩ := strategyTokenFrm_claimWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
   a v t (strategyTokenState_enter hi.1) h
 have ha : Steps.AddrKeep a t := hf.addr
 have hSU : a.thisAddress.toNat ≠ (a.readAddrSlot 204).toNat := by
   have wi := strategyTokenState_enter hi.1
   dsimp only [a]
   rw [wi.this_eq,wi.underlying_eq]
   exact wi.ne_token
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf out = tokenOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have haa : aaOf out = aaOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
 have hbb : bbOf out = bbOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
 have hs (n : Nat) : out.readSlot n = s.readSlot n := strategyToken_exit_callerSlot hi.1 hf n
 have hek (k : StorageKey) (hk : k.isPlainNonSlot = true) : a.storageWords k = s.storageWords (.scoped (strategyOf s).toNat k) := ClaimCore.enterHop_plainNonSlot s _ _ k hk
 have hpk (k : StorageKey) (hk : k.isPlainNonSlot = true) : out.storageWords (.scoped (strategyOf s).toNat k) = t.storageWords k := ClaimCore.exitHop_scoped_callee s t _ _ hne k hk
 have hps (n : Nat) : out.storageWords (.contractSlot (strategyOf s).toNat n) = t.storageWords (.slot n) := ClaimCore.exitHop_contractSlot_callee s t _ _ hne n
 have has : a.sender = s.thisAddress := rfl
 have hes (n : Nat) : a.readSlot n = s.storageWords (.contractSlot (strategyOf s).toNat n) := ClaimCore.enterHop_slot s _ _ n
 change ClosedPoolAPR0 out
 intro hc hd
 have hc0 : s.readSlot IdleCDOEpochVariant.epochEndDate.slot = 0 := (hs _).symm.trans hc
 have hd0 : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := (hs _).symm.trans hd
 have hclosed := hi.2.closed_pool hc0 hd0
 have hpre : ActiveEmptyAPR0 a := by
   unfold ActiveEmptyAPR0 activeOpenPrincipal
   dsimp only [ContractState.readMapChain,ContractState.storageMapChain]
   simp only [hes,hek (.mapChain 219 _ _) rfl]
   exact hclosed
 have hp := claimWithdrawRequest_preserves_emptyAPR0 hSU hpre h
 change out.storageWords (.contractSlot (strategyOf out).toNat 218) = 0 ∧
   (∑ u : Fin (2^160), openAPR0Principal out (Core.Address.ofNat u.val)) = 0
 unfold openAPR0Principal
 simp only [hst,hps,hpk (.mapChain 219 _ _) rfl,IdleCreditVault.epochNumber]
 exact hp

theorem cdo_claimWithdrawRequest_preserves_closedPool {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : Phase4InvD s)
 (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) : ClosedPoolAPR0 t := by
 simp only [IdleCDOEpochVariant.claimWithdrawRequest,IdleCDOEpochVariant._strategyClaimWithdrawRequest,bind_assoc_c,pure_bind_c] at h
 peel strat q1 hStrat
 obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hStrat
 peel sender q2 hSender
 obtain ⟨rfl,rfl⟩ := msgSender_inv hSender
 peel claimed q3 hClaim
 obtain ⟨q,hq,rfl⟩ := (hopCall_success hi.1.deployment.cdo.ne_strat).mp hClaim
 obtain ⟨rfl,rfl⟩ := pure_success.mp h
 exact strategy_claimWithdrawRequest_preserves_closedPool hi hq

end ParetoCreditVault.Audit.Verity.Source.Invariant.NormalClaimClosure


/-! Cash preservation through the existing generated CDO Hoare composition.
The complete nonprice deposit law derives all bounds from DeployState and actual success. -/
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.DepositClosure
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps ClaimCore
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem xfer_target_nondec (m : Address → Uint256) (src dst target : Address) (amount : Uint256)
 (supply : Nat) (hi : (∑ u : Fin (2^160), (m (Core.Address.ofNat u.val)).val) ≤ supply)
 (hS : supply < Core.Uint256.modulus) (hb : amount.val ≤ (m src).val)
 (hs : src = target → amount = 0) : (m target).val ≤ (xferMap m src dst amount target).val := by
 by_cases he : src = target
 · rw [hs he,Steps.xferMap_zero]
 · by_cases hd : dst = target
   · subst dst
     rw [CollectionClosure.xfer_receiver_increases m src target amount supply hi hS hb he]
     exact Nat.le_add_right _ _
   · simp [xferMap,Ne.symm hd,Ne.symm he]

theorem cdo_safeTransfer_cash_nondec {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {dst : Address} {amount : Uint256} {v : Unit} (hi : DeployState s)
 (h : IdleCDOCreditVault._safeTransfer ctx (tokenOf s) dst amount s = .success v t) :
 (ubal s (tokenOf s) (strategyOf s)).val ≤ (ubal t (tokenOf s) (strategyOf s)).val := by
 have hs : IdleCreditVault._safeTransfer ctx (tokenOf s) dst amount s = .success v t := by
   simpa only [IdleCDOCreditVault._safeTransfer,IdleCreditVault._safeTransfer] using h
 obtain ⟨hb,_,hh⟩ := safeTransfer_spec (Steps.natne hi.deployment.cdo.ne_tok) hs
 rw [hh.hbal]
 apply xfer_target_nondec (ubal s (tokenOf s)) s.thisAddress dst (strategyOf s) amount
   (s.storageWords (.contractSlot (tokenOf s).toNat 2)).val
   hi.underlying.balances_le_supply hi.underlying.supply_lt_word
 · exact (Core.Uint256.le_def _ _).mp hb
 · intro he; exact False.elim (hi.deployment.cdo.ne_strat he)

theorem cdo_safeTransferFrom_cash_nondec {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {src dst : Address} {amount : Uint256} {v : Unit} (hi : DeployState s)
 (h : IdleCDOCreditVault._safeTransferFrom ctx (tokenOf s) src dst amount s = .success v t) :
 (ubal s (tokenOf s) (strategyOf s)).val ≤ (ubal t (tokenOf s) (strategyOf s)).val := by
 have hs : IdleCreditVault._safeTransferFrom ctx (tokenOf s) src dst amount s = .success v t := by
   simpa only [IdleCDOCreditVault._safeTransferFrom,IdleCreditVault._safeTransferFrom] using h
 obtain ⟨hb,_,_,hal,hh⟩ := safeTransferFrom_spec (Steps.natne hi.deployment.cdo.ne_tok) hs
 rw [hh.hbal]
 apply xfer_target_nondec (ubal s (tokenOf s)) src dst (strategyOf s) amount
   (s.storageWords (.contractSlot (tokenOf s).toNat 2)).val
   hi.underlying.balances_le_supply hi.underlying.supply_lt_word
 · exact (Core.Uint256.le_def _ _).mp hb
 · intro he
   subst src
   have hz : uallow s (tokenOf s) (strategyOf s) s.thisAddress = 0 := hi.allowances.no_reverse_underlying
   have hn : uallow s (tokenOf s) (strategyOf s) s.thisAddress ≠ Tokens.ERC20.MAX_UINT256 := by
     rw [hz]; decide +kernel
   have hx := hal hn
   rw [hz] at hx
   apply Core.Uint256.ext
   change amount.val = 0
   exact Nat.eq_zero_of_le_zero ((Core.Uint256.le_def _ _).mp hx)

def cashOf (s : ContractState) (tok strat : Address) : Nat := (ubal s tok strat).val

def cashFrm (tok strat : Address) : Frm where
 R := fun s t => Steps.AddrKeep s t ∧ cashOf s tok strat ≤ cashOf t tok strat
 I := (cdoDeployFrm tok strat).I
 refl := fun s => ⟨Steps.AddrKeep.refl s,Nat.le_refl _⟩
 trans := fun h1 h2 => ⟨h1.1.trans h2.1,h1.2.trans h2.2⟩

theorem cashFrm_of {tok strat : Address} {s t : ContractState}
 (hi : (cashFrm tok strat).I s) (ha : Steps.AddrKeep s t) (hd : DeployState t)
 (hc : cashOf s tok strat ≤ cashOf t tok strat) :
 (cashFrm tok strat).R s t ∧ (cashFrm tok strat).I t :=
 ⟨⟨ha,hc⟩,(cdoDeployFrm_of hi ha hd).2⟩

theorem cashFrm_writeSlot (tok strat : Address) (n : Nat) (v : Uint256)
 (hn : n ≠ IdleCDOEpochVariant.isProgrammableBorrower.slot) :
 ∀ s, (cashFrm tok strat).I s → (cashFrm tok strat).R s (s.writeSlot n v) ∧ (cashFrm tok strat).I (s.writeSlot n v) := by
 intro s hi
 obtain ⟨ha,hd⟩ := cdoDeployFrm_writeSlot tok strat n v hn s hi
 exact ⟨⟨ha,by exact Nat.le_refl _⟩,hd⟩

theorem cashFrm_mapState (tok strat : Address) (n : Nat) (a : Address) (v : Uint256) :
 ∀ s, (cashFrm tok strat).I s → (cashFrm tok strat).R s (mapState s n a v) ∧ (cashFrm tok strat).I (mapState s n a v) := by
 intro s hi
 obtain ⟨ha,hd⟩ := cdoDeployFrm_mapState tok strat n a v s hi
 exact ⟨⟨ha,by exact Nat.le_refl _⟩,hd⟩

theorem cashFrm_withCallsRd (tok strat : Address) :
 ∀ s c r, (cashFrm tok strat).I s → (cashFrm tok strat).R s (withCallsRd s c r) ∧ (cashFrm tok strat).I (withCallsRd s c r) := by
 intro s c r hi
 obtain ⟨ha,hd⟩ := cdoDeployFrm_withCallsRd tok strat s c r hi
 exact ⟨⟨ha,Nat.le_refl _⟩,hd⟩

theorem cashFrm_withEvent (tok strat : Address) :
 ∀ s e, (cashFrm tok strat).I s → (cashFrm tok strat).R s (withEvent s e) ∧ (cashFrm tok strat).I (withEvent s e) := by
 intro s e hi
 obtain ⟨ha,hd⟩ := cdoDeployFrm_withEvent tok strat s e hi
 exact ⟨⟨ha,Nat.le_refl _⟩,hd⟩

theorem cashFrm_viewRet (tok strat : Address) :
 ∀ s t, (cashFrm tok strat).I s → (cashFrm tok strat).R s (viewRet s t) ∧ (cashFrm tok strat).I (viewRet s t) := by
 intro s t hi
 obtain ⟨ha,hd⟩ := cdoDeployFrm_viewRet tok strat s t hi
 exact ⟨⟨ha,Nat.le_refl _⟩,hd⟩

theorem cashFrm_safeTransfer (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
 (dst : Address) (amount : Uint256) : Hoare (cashFrm tok strat) (IdleCDOCreditVault._safeTransfer ctx tok dst amount) := by
 intro s v t hi h
 obtain ⟨ha,hd⟩ := cdoDeployFrm_safeTransfer tok strat ctx dst amount s v t hi h
 refine ⟨⟨ha,?_⟩,hd⟩
 rw [← hi.2.1] at h
 rw [← hi.2.1,← hi.2.2]
 exact cdo_safeTransfer_cash_nondec hi.1 h

theorem cashFrm_safeTransferFrom (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
 (src dst : Address) (amount : Uint256) : Hoare (cashFrm tok strat) (IdleCDOCreditVault._safeTransferFrom ctx tok src dst amount) := by
 intro s v t hi h
 obtain ⟨ha,hd⟩ := cdoDeployFrm_safeTransferFrom tok strat ctx src dst amount s v t hi h
 refine ⟨⟨ha,?_⟩,hd⟩
 rw [← hi.2.1] at h
 rw [← hi.2.1,← hi.2.2]
 exact cdo_safeTransferFrom_cash_nondec hi.1 h

theorem cashFrm_mulI (tok strat : Address) (a b : Core.Int256) :
    Hoare (cashFrm tok strat) (Stdlib.Math.mulPanic a b : Contract Core.Int256) :=
  Hoare.stateless (fun _ _ _ h => (mulI_success.mp h).2)


theorem cashFrm_divI (tok strat : Address) (a b : Core.Int256) :
    Hoare (cashFrm tok strat) (Stdlib.Math.divPanic a b : Contract Core.Int256) :=
  Hoare.stateless (fun _ _ _ h => (divI_success h).2.2.2)


theorem cashFrm_transferUnderlyingsFrom (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (src dst : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOCreditVault._transferUnderlyingsFrom ctx src dst amount) := by
  simp only [IdleCDOCreditVault._transferUnderlyingsFrom]
  repeat' hoare_step
  obtain ⟨s, hi, he⟩ := ha
  have hat : a = tok := he.trans hi.2.1
  rw [hat]
  exact cashFrm_safeTransferFrom _ _ _ _ _ _


theorem cashFrm_transferUnderlyings (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (dst : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOCreditVault._transferUnderlyings ctx dst amount) := by
  simp only [IdleCDOCreditVault._transferUnderlyings]
  repeat' hoare_step
  obtain ⟨s, hi, he⟩ := ha
  have hat : a = tok := he.trans hi.2.1
  rw [hat]
  exact cashFrm_safeTransfer _ _ _ _ _


/-- Management accrual mutates only CDO accounting scalars. All token
worlds, approvals and recovery initialization remain deployed. -/

theorem cashFrm_epoch_accrueManagementFee (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._accrueManagementFee ctx) := by
  simp -zeta only [IdleCDOEpochVariant._accrueManagementFee,
    IdleCDOEpochVariant._managedContractValue, IdleCDOEpochVariant._contractTokenBalance,
    IdleCDOEpochVariant._calculateManagementFee, IdleCDOEpochVariant._strategyEpochNumber]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact cashFrm_writeSlot _ _ _ _ (by decide +kernel)
    | exact cashFrm_withCallsRd _ _
    | exact cashFrm_viewRet _ _


theorem cashFrm_epoch_getContractValue (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant.getContractValue ctx) := by
  simp only [IdleCDOEpochVariant.getContractValue, IdleCDOEpochVariant._erc20BalanceOf]
  repeat' hoare_step
  all_goals exact cashFrm_withCallsRd _ _


theorem cashFrm_epoch_virtualPriceAux (tok strat tr : Address)
    (nav lastNav lastTrancheNav split : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._virtualPriceAux tr nav lastNav lastTrancheNav split) := by
  simp -zeta only [IdleCDOEpochVariant._virtualPriceAux, IdleCDOEpochVariant._trancheSupply,
    IdleCDOEpochVariant._tranchePrice, IdleCDOEpochVariant._performanceFee]
  repeat' (first | exact cashFrm_mulI _ _ _ _ | exact cashFrm_divI _ _ _ _ | apply_assumption | hoare_jp | hoare_step)
  all_goals first | exact cashFrm_withCallsRd _ _ | exact cashFrm_viewRet _ _


theorem cashFrm_epoch_updateAccounting (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._updateAccounting ctx) := by
  simp -zeta only [IdleCDOEpochVariant._updateAccounting, IdleCDOEpochVariant._emergencyShutdown,
    IdleCDOEpochVariant.paused, IdleCDOEpochVariant._pause, IdleCDOEpochVariant._performanceFee]
  repeat' (first
    | exact cashFrm_epoch_accrueManagementFee _ _ _
    | exact cashFrm_epoch_getContractValue _ _ _
    | exact cashFrm_epoch_virtualPriceAux _ _ _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact cashFrm_writeSlot _ _ _ _ (by decide +kernel)
    | exact cashFrm_withEvent _ _


theorem cashFrm_epoch_safeTransfer (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (dst : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._safeTransfer ctx tok dst amount) := by
  intro s v t hi h
  have hb : IdleCDOCreditVault._safeTransfer ctx tok dst amount s = .success v t := by
    simpa only [IdleCDOEpochVariant._safeTransfer, IdleCDOCreditVault._safeTransfer] using h
  exact cashFrm_safeTransfer _ _ _ _ _ _ _ _ hi hb


theorem cashFrm_epoch_transferUnderlyings (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (dst : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._transferUnderlyings ctx dst amount) := by
  simp only [IdleCDOEpochVariant._transferUnderlyings]
  repeat' hoare_step
  obtain ⟨s, hi, he⟩ := ha
  have hat : a = tok := he.trans hi.2.1
  rw [hat]
  exact cashFrm_epoch_safeTransfer _ _ _ _ _


theorem cashFrm_epoch_skimDonatedAssets (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._skimDonatedAssets ctx) := by
  simp only [IdleCDOEpochVariant._skimDonatedAssets, IdleCDOEpochVariant._contractTokenBalance]
  repeat' (first | exact cashFrm_epoch_transferUnderlyings _ _ _ _ _ | hoare_step)
  all_goals exact cashFrm_withCallsRd _ _



theorem cashFrm_epoch_guarded (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) : Hoare (cashFrm tok strat) (IdleCDOEpochVariant._guarded ctx amount) := by
  simp -zeta only [IdleCDOEpochVariant._guarded]
  repeat' (first | with_reducible exact cashFrm_epoch_getContractValue _ _ _ | with_reducible hoare_step)


theorem cashFrm_epoch_transferUnderlyingsFrom (tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (src dst : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._transferUnderlyingsFrom ctx src dst amount) := by
  simpa only [IdleCDOEpochVariant._transferUnderlyingsFrom, IdleCDOCreditVault._transferUnderlyingsFrom,
    IdleCDOEpochVariant._safeTransferFrom, IdleCDOCreditVault._safeTransferFrom,
    IdleCDOEpochVariant.token, IdleCDOCreditVault.token] using
      cashFrm_transferUnderlyingsFrom tok strat ctx src dst amount


theorem cashFrm_epoch_keyringCheckCredential (tok strat key : Address) (policy : Uint256) (user : Address) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._keyringCheckCredential key policy user) := by
  simp only [IdleCDOEpochVariant._keyringCheckCredential]
  repeat' (with_reducible hoare_step)
  all_goals exact cashFrm_withCallsRd _ _


theorem cashFrm_epoch_contractTokenBalance (tok strat target : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._contractTokenBalance ctx target) := by
  simp only [IdleCDOEpochVariant._contractTokenBalance]
  repeat' (with_reducible hoare_step)
  all_goals exact cashFrm_withCallsRd _ _


theorem cashFrm_epoch_calcInterest (tok strat : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._calcInterest amount) := by
  simp -zeta only [IdleCDOEpochVariant._calcInterest, IdleCDOEpochVariant._getStrategyApr,
    IdleCDOEpochVariant._strategyGetApr, IdleCDOEpochVariant._calcInterestWithApr]
  repeat' (with_reducible hoare_step)
  all_goals exact cashFrm_viewRet _ _


theorem cashFrm_epoch_calculateManagementFee (tok strat : Address) (nav duration : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._calculateManagementFee nav duration) := by
  simp -zeta only [IdleCDOEpochVariant._calculateManagementFee, IdleCDOEpochVariant._strategyEpochNumber]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cashFrm_viewRet _ _


theorem cashFrm_epoch_performanceFee (tok strat : Address) (gain : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._performanceFee gain) := by
  simp -zeta only [IdleCDOEpochVariant._performanceFee]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)


theorem cashFrm_epoch_calcTrancheInterestShare (tok strat : Address) (interest : Uint256) (tr : Address) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._calcTrancheInterestShare interest tr) := by
  simp -zeta only [IdleCDOEpochVariant._calcTrancheInterestShare]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)


theorem cashFrm_epoch_lastSavedNAV (tok strat : Address) (tr : Address) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._lastSavedNAV tr) := by
  simp -zeta only [IdleCDOEpochVariant._lastSavedNAV]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)


theorem cashFrm_epoch_projectedTrancheNAV (tok strat : Address) (interest : Uint256) (tr : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._projectedTrancheNAV interest tr amount) := by
  simp -zeta only [IdleCDOEpochVariant._projectedTrancheNAV]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._lastSavedNAV => exact cashFrm_epoch_lastSavedNAV _ _ _)
    | (deploy_call IdleCDOEpochVariant._calculateManagementFee => exact cashFrm_epoch_calculateManagementFee _ _ _ _)
    | (deploy_call IdleCDOEpochVariant._virtualPriceAux => exact cashFrm_epoch_virtualPriceAux _ _ _ _ _ _ _)
    | deploy_assumption | deploy_join | with_reducible hoare_step)


theorem cashFrm_epoch_borrower (tok strat : Address)  :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._borrower) := by
  simp -zeta only [IdleCDOEpochVariant._borrower, IdleCDOEpochVariant._strategyBorrower]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cashFrm_viewRet _ _


theorem cashFrm_epoch_trancheSupply (tok strat : Address) (tr : Address) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._trancheSupply tr) := by
  simp -zeta only [IdleCDOEpochVariant._trancheSupply]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cashFrm_viewRet _ _


theorem cashFrm_epoch_isWalletAllowed (tok strat user : Address) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant.isWalletAllowed user) := by
  simp -zeta only [IdleCDOEpochVariant.isWalletAllowed]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._keyringCheckCredential => exact cashFrm_epoch_keyringCheckCredential _ _ _ _ _)
    | deploy_assumption | deploy_join | with_reducible hoare_step)


theorem erc20_mint_balance_nondec {s t : ContractState} {a target : Address} {amount : Uint256} {v : Unit}
 (hi : ActiveTokenConsistency s 0 2) (h : Tokens.ERC20._mint a amount s = .success v t) :
 (s.readMap 0 target).val ≤ (t.readMap 0 target).val := by
 have he := erc20_mint_success h
 have hp := erc20Mint_balances (a := a) hi (erc20_mint_checked h) (addressIndex target)
 simp only [address_of_index] at hp
 have ht : t.readMap 0 target = (Steps.erc20Mint s a amount).readMap 0 target := by rw [he]; rfl
 rw [ht,hp]
 by_cases ha : target = a
 · subst target
   simp only [Function.update_self]
   exact Nat.le_add_right _ _
 · have hn : addressIndex target ≠ addressIndex a := by
     intro hh
     have hh' := congrArg (fun u : Fin (2^160) => Core.Address.ofNat u.val) hh
     exact ha (by simpa only [address_of_index] using hh')
   simp [Function.update_of_ne hn,address_of_index]

def activeMintCashFrm (target : Address) : Frm where
 R := fun s t => (s.readMap 0 target).val ≤ (t.readMap 0 target).val
 I := fun s => ActiveTokenConsistency s 0 2
 refl := fun _ => Nat.le_refl _
 trans := Nat.le_trans

theorem activeMintCashFrm_mint_internal (target a : Address) (amount : Uint256) :
 Hoare (activeMintCashFrm target) (Tokens.IdleCDOTranche._mint a amount) := by
 intro s v t hi h
 have hb : Tokens.ERC20._mint a amount s = .success v t := by
   simpa only [Tokens.ERC20._mint,Tokens.IdleCDOTranche._mint,
    Tokens.ERC20._beforeTokenTransfer,Tokens.ERC20._afterTokenTransfer,
    Tokens.IdleCDOTranche._beforeTokenTransfer,Tokens.IdleCDOTranche._afterTokenTransfer,
    Tokens.ERC20._balances,Tokens.ERC20._totalSupply,
    Tokens.IdleCDOTranche._balances,Tokens.IdleCDOTranche._totalSupply] using h
 exact ⟨erc20_mint_balance_nondec (target := target) hi hb,erc20_mint_preserves_activeTokenConsistency hi hb⟩

theorem activeMintCashFrm_mint (target a : Address) (amount : Uint256) :
 Hoare (activeMintCashFrm target) (Tokens.IdleCDOTranche.mint a amount) := by
 simp only [Tokens.IdleCDOTranche.mint]
 repeat' (first | exact activeMintCashFrm_mint_internal target _ _ | apply_assumption | hoare_jp | hoare_step)

theorem tranche_mint_cash_nondec {s t : ContractState} {tr dst : Address} {amount : Uint256} {v : Unit}
 (hi : DeployState s) (hne : s.thisAddress ≠ tr)
 (h : Contract.hopCall tr (Tokens.IdleCDOTranche.mint dst amount) s = .success v t) :
 cashOf s (tokenOf s) (strategyOf s) ≤ cashOf t (tokenOf s) (strategyOf s) := by
 by_cases he : tr = tokenOf s
 · subst tr
   obtain ⟨a,ha,rfl⟩ := (hopCall_success hne).mp h
   have hm := (activeMintCashFrm_mint (strategyOf s) dst amount _ _ _ (tokenConsistency_enterHop hi.underlying) ha).1
   change ((s.enterHop s.thisAddress (tokenOf s)).readMap 0 (strategyOf s)).val ≤ (a.readMap 0 (strategyOf s)).val at hm
   unfold cashOf ubal
   rw [ClaimCore.exitHop_scoped_callee s a _ _ (Steps.natne hne) (.map 0 (strategyOf s)) rfl]
   simpa only [ContractState.readMap,ContractState.storageMap,
    ClaimCore.enterHop_plainNonSlot s s.thisAddress (tokenOf s) (.map 0 (strategyOf s)) rfl] using hm
 · unfold cashOf ubal
   rw [tranche_mint_hop_map hne hi.deployment.cdo.ne_tok h 0 (strategyOf s) (Or.inr (Ne.symm he))]

-- Fixed CDO coordinates allow composition through tranche-address reads.
def cashFixedFrm (cdo tok strat : Address) : Frm where
 R := (cashFrm tok strat).R
 I := fun s => (cashFrm tok strat).I s ∧ s.thisAddress = cdo
 refl := (cashFrm tok strat).refl
 trans := (cashFrm tok strat).trans

theorem cashFixedFrm_lift {α : Type} (cdo tok strat : Address) (body : Contract α)
 (hb : Hoare (cashFrm tok strat) body) : Hoare (cashFixedFrm cdo tok strat) body := by
 intro s v t hi h
 obtain ⟨ha,hd⟩ := hb _ _ _ hi.1 h
 exact ⟨ha,hd,ha.1.this_eq.trans hi.2⟩

theorem cashFixedFrm_writeSlot (cdo tok strat : Address) (n : Nat) (v : Uint256)
 (hn : n ≠ IdleCDOEpochVariant.isProgrammableBorrower.slot) :
 ∀ s, (cashFixedFrm cdo tok strat).I s → (cashFixedFrm cdo tok strat).R s (s.writeSlot n v) ∧ (cashFixedFrm cdo tok strat).I (s.writeSlot n v) := by
 intro s hi
 obtain ⟨ha,hd⟩ := cashFrm_writeSlot tok strat n v hn s hi.1
 exact ⟨ha,hd,ha.1.this_eq.trans hi.2⟩

theorem cashFixedFrm_viewRet (cdo tok strat : Address) :
 ∀ s t, (cashFixedFrm cdo tok strat).I s → (cashFixedFrm cdo tok strat).R s (viewRet s t) ∧ (cashFixedFrm cdo tok strat).I (viewRet s t) := by
 intro s t hi
 obtain ⟨ha,hd⟩ := cashFrm_viewRet tok strat s t hi.1
 exact ⟨ha,hd,ha.1.this_eq.trans hi.2⟩

theorem cashFixedFrm_trancheMint (cdo tok strat tr dst : Address) (amount : Uint256)
 (hne : cdo ≠ tr) : Hoare (cashFixedFrm cdo tok strat) (Contract.hopCall tr (Tokens.IdleCDOTranche.mint dst amount)) := by
 intro s v t hi h
 have hn : s.thisAddress ≠ tr := by rw [hi.2]; exact hne
 obtain ⟨ha,hd⟩ := cdoFixedDeployFrm_trancheMint cdo tok strat tr dst amount hne s v t hi h
 refine ⟨⟨ha,?_⟩,hd⟩
 rw [← hi.1.2.1,← hi.1.2.2]
 exact tranche_mint_cash_nondec hi.1.1 hn h
theorem cashFixedFrm_epoch_mintShares (cdo tok strat tr dst : Address)
    (ctx : Contracts.ExecutableCallContext) (shares underlyings : Uint256) (hne : cdo ≠ tr) :
    Hoare (cashFixedFrm cdo tok strat) (IdleCDOEpochVariant._mintShares ctx tr dst shares underlyings) := by
  simp -zeta only [IdleCDOEpochVariant._mintShares, IdleCDOEpochVariant._trancheMint]
  refine Hoare.bind' (cashFixedFrm_trancheMint cdo tok strat tr dst shares hne) (fun _ => ?_)
  repeat' (first | with_reducible hoare_step)
  all_goals exact cashFixedFrm_writeSlot _ _ _ _ _ (by decide +kernel)

set_option maxHeartbeats 9600000 in
theorem cashFixedFrm_epoch_mintSharesAtCurrPrice (cdo tok strat tr dst : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (hne : cdo ≠ tr) :
    Hoare (cashFixedFrm cdo tok strat) (IdleCDOEpochVariant._mintSharesAtCurrPrice ctx amount dst tr) := by
  simp -zeta only [IdleCDOEpochVariant._mintSharesAtCurrPrice, IdleCDOEpochVariant._lastSavedNAV, IdleCDOEpochVariant._trancheSupply]
  repeat' (first | with_reducible exact cashFixedFrm_epoch_mintShares _ _ _ _ _ _ _ _ hne | apply_assumption | hoare_jp | with_reducible hoare_step)
  all_goals exact cashFixedFrm_viewRet _ _ _


theorem cashFrm_epoch_strategyMint (tok strat : Address) (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
 Hoare (cashFrm tok strat) (IdleCDOEpochVariant._strategyMintStrategyTokens ctx strat amount) := by
 intro s v t hi h
 have hread : ∃ w, (cdoFixedDeployFrm s.thisAddress tok strat).I w ∧ strat = w.readAddrSlot 212 := by
   refine ⟨s,⟨hi,rfl⟩,?_⟩
   exact hi.2.2.symm
 obtain ⟨ha,hd⟩ := cdoFixedDeployFrm_epoch_strategyMint_read s.thisAddress tok strat strat ctx amount hread
   s v t ⟨hi,rfl⟩ h
 have hw : CdoWired strat tok (aaOf s) (bbOf s) s := by
   simpa only [hi.2.1,hi.2.2] using hi.1.deployment.cdo
 have hj := strategyMintTokens_hop hw h
 have hn : tok.toNat ≠ s.thisAddress.toNat := by
   rw [← hi.2.1]
   exact Steps.natne hi.1.deployment.cdo.ne_tok.symm
 have hts : tok.toNat ≠ strat.toNat := by
   rw [← hi.2.1,← hi.2.2]
   exact Steps.natne hi.1.deployment.cdo.strat_ne_tok.symm
 have hc : t.storageWords (.scoped tok.toNat (.map 0 strat)) = s.storageWords (.scoped tok.toNat (.map 0 strat)) := by
   rw [hj.sw]
   apply hopEffect_sw _ (by simp [OwnAlias,hn]) (by intro _; rfl)
   apply strategyMint_sw
   all_goals simp [Steps.toInner,hts]
 exact ⟨⟨ha,by unfold cashOf ubal; rw [hc]⟩,hd.1⟩

theorem cashFixedFrm_epoch_strategyMint_read (cdo tok strat target : Address)
 (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
 (hread : ∃ s, (cashFixedFrm cdo tok strat).I s ∧ target = s.readAddrSlot 212) :
 Hoare (cashFixedFrm cdo tok strat) (IdleCDOEpochVariant._strategyMintStrategyTokens ctx target amount) := by
 obtain ⟨s,hi,he⟩ := hread
 rw [he.trans (show s.readAddrSlot 212 = strat from hi.1.2.2)]
 apply cashFixedFrm_lift
 exact cashFrm_epoch_strategyMint tok strat ctx amount
theorem cashFixedFrm_depositDuringEpoch (cdo tok strat tr : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (hne : cdo ≠ tr) :
    Hoare (cashFixedFrm cdo tok strat) (IdleCDOEpochVariant.depositDuringEpoch ctx amount tr) := by
  simp -zeta only [IdleCDOEpochVariant.depositDuringEpoch, IdleCDOEpochVariant._checkTranche,
    IdleCDOEpochVariant._checkNotAllowed, IdleCDOEpochVariant._mintStrategyTokens]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._mintShares => with_reducible exact cashFixedFrm_epoch_mintShares _ _ _ _ _ _ _ _ hne)
    | (deploy_call IdleCDOEpochVariant._skimDonatedAssets => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_skimDonatedAssets _ _ _))
    | (deploy_call IdleCDOEpochVariant._guarded => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_guarded _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._updateAccounting => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_updateAccounting _ _ _))
    | (deploy_call IdleCDOEpochVariant._transferUnderlyingsFrom => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_transferUnderlyingsFrom _ _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._transferUnderlyings => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_transferUnderlyings _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._calcInterest => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_calcInterest _ _ _))
    | (deploy_call IdleCDOEpochVariant._projectedTrancheNAV => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_projectedTrancheNAV _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._borrower => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_borrower _ _))
    | (deploy_call IdleCDOEpochVariant._trancheSupply => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_trancheSupply _ _ _))
    | (deploy_call IdleCDOEpochVariant.isWalletAllowed => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_isWalletAllowed _ _ _))
    | (deploy_call IdleCDOEpochVariant._strategyMintStrategyTokens => (with_reducible apply cashFixedFrm_epoch_strategyMint_read; simpa only [IdleCDOEpochVariant.strategy] using ha))
    | deploy_assumption
    | deploy_join
    | with_reducible hoare_step)
  all_goals exact cashFixedFrm_writeSlot _ _ _ _ _ (by decide +kernel)


theorem depositDuringEpoch_preserves_reserve {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hkey : s.readAddrSlot keyringSlot = 0) (hi : Phase4InvD s)
 (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) : ReserveBound t := by
 obtain ⟨htr,_,_,_,_⟩ := depositDuringEpoch_success href hi.1.deployment.cdo hkey h
 have hne : s.thisAddress ≠ tr := by
   rcases htr with he | he
   · rw [he]; exact hi.1.deployment.cdo.ne_aa
   · rw [he]; exact hi.1.deployment.cdo.ne_bb
 have hc := cashFixedFrm_depositDuringEpoch s.thisAddress (tokenOf s) (strategyOf s) tr ctx amount hne
   s v t ⟨⟨hi.1,rfl,rfl⟩,rfl⟩ h
 have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hc.1.1.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf t = tokenOf s := congrArg wordToAddress (hc.1.1.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have hf := depositDuringEpoch_frame href hi.1.deployment.cdo hkey h
 have hns := Steps.natne hi.1.deployment.cdo.ne_strat.symm
 have hr : t.storageWords (.contractSlot (strategyOf s).toNat 222) = s.storageWords (.contractSlot (strategyOf s).toNat 222) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey]) (by simp [DdW,DdW1,AccW,SkimW])
 change (t.storageWords (.contractSlot (strategyOf t).toNat 222)).val ≤
   (t.storageWords (.scoped (tokenOf t).toNat (.map 0 (strategyOf t)))).val
 rw [hst,htok,hr]
 exact hi.2.reserve.trans hc.1.2

theorem depositDuringEpoch_preserves_nonprice {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hkey : s.readAddrSlot keyringSlot = 0) (hi : Phase4InvD s)
 (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) :
 DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
 (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
 ReserveBound t ∧ CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t := by
 obtain ⟨hd,hf,ha,hn,he,hc,hs,hp⟩ := depositDuringEpoch_preserves_ledger href hkey hi h
 exact ⟨hd,hf,ha,hn,he,depositDuringEpoch_preserves_reserve href hkey hi h,hc,hs,hp⟩

theorem depositDuringEpoch_nonprice_nonvacuous : ∃ s t v, Phase4InvD s ∧
 RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
 s.readAddrSlot keyringSlot = 0 ∧
 IdleCDOEpochVariant.depositDuringEpoch Steps.Witness.ctx 1000000 Steps.Witness.aa s = .success v t ∧
 ReserveBound t := by
 obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB CE4Deployed.succeeds_true
 have hs : strategyOf CE4Deployed.before = Steps.Witness.strat := CE4Deployed.before_wired.strat_eq
 have ht : tokenOf CE4Deployed.before = Steps.Witness.tok := CE4Deployed.before_wired.tok_eq
 have hc : CE4Deployed.before.thisAddress = Steps.Witness.cdo := by decide +kernel
 have href : RefinesPareto Steps.Witness.ctx CE4Deployed.before.thisAddress (strategyOf CE4Deployed.before) (tokenOf CE4Deployed.before) := by
   rw [hc,hs,ht]
   exact pareto_refines _ _ _
 have hkey : CE4Deployed.before.readAddrSlot keyringSlot = 0 := by decide +kernel
 have hrun := run_success_iff.mp h
 exact ⟨CE4Deployed.before,t,v,CE4Deployed.before_Phase4InvD,href,hkey,hrun,
   depositDuringEpoch_preserves_reserve href hkey CE4Deployed.before_Phase4InvD hrun⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.DepositClosure


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.CdoRequestClosure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem cdo_requestWithdraw_preserves_cdoNoReceipts {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hkey : s.readAddrSlot keyringSlot = 0) (hi : Phase4InvD s)
 (hself : CdoDoesNotRequestItself s)
 (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
 CdoNoReceipts t := by
 have hj := (cdo_requestWithdraw_success href hi.1.deployment.cdo hkey h).2.2.2.1
 have hf := cdo_requestWithdraw_frame href hi.1.deployment.cdo hkey h
 have hc := requestWithdrawState_this_sender (tr := tr) hi.1.deployment.cdo amount
 have hthis : t.thisAddress = s.thisAddress := by rw [hj]; exact hc.1
 have hst : strategyOf t = strategyOf s := by
   have ha := addrKey_request_frame s (strategyOf s) (tokenOf s) tr (.addr 212) (by trivial)
   exact congrArg wordToAddress (hf _ ha.1 ha.2.1 ha.2.2)
 have hn : s.thisAddress ≠ s.sender := Ne.symm hself
 have hnu : s.thisAddress.toNat ≠ s.sender.toNat := Steps.natne hn
 have hns : (strategyOf s).toNat ≠ s.thisAddress.toNat := Steps.natne hi.1.deployment.cdo.ne_strat.symm
 have hm (n : Nat) (h209 : n = 209 ∨ n = 210 ∨ n = 227) :
   t.storageWords (.scoped (strategyOf s).toNat (.map n s.thisAddress)) =
   s.storageWords (.scoped (strategyOf s).toNat (.map n s.thisAddress)) := by
   rcases h209 with rfl | rfl | rfl
   all_goals
     exact hf _ (by simp [OwnAlias,hns]) (by simp [WfKey,StorageKey.isPlainNonSlot])
       (by simp [RequestW,AccW,SkimW,BurnW,StratReqW,hn])
 have hp (n : Nat) (h0 : n = 0 ∨ n = 2) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [s.thisAddress.toNat] n)) =
   s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [s.thisAddress.toNat] n)) := by
   rcases h0 with rfl | rfl
   all_goals
     exact hf _ (by simp [OwnAlias,hns]) (by simp [WfKey,StorageKey.isPlainNonSlot])
       (by simp [RequestW,AccW,SkimW,BurnW,StratReqW,hnu])
 unfold CdoNoReceipts receiptShareBasis
 rw [hthis,hst,hm 209 (by simp),hm 210 (by simp),hm 227 (by simp),hp 0 (by simp),hp 2 (by simp)]
 exact hi.2.cdo_no_receipts

theorem cdo_requestWithdraw_preserves_foreign_stampRange {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr u : Address}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hkey : s.readAddrSlot keyringSlot = 0) (hi : Phase4InvD s) (hu : u ≠ s.sender)
 (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
 (t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [u.toNat] 1))).val ≤
   (t.storageWords (.contractSlot (strategyOf t).toNat 216)).val ∧
 (t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [u.toNat] 0)) = 0 →
   t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [u.toNat] 1)) = 0) := by
 have hf := cdo_requestWithdraw_frame href hi.1.deployment.cdo hkey h
 have hst : strategyOf t = strategyOf s := by
   have ha := addrKey_request_frame s (strategyOf s) (tokenOf s) tr (.addr 212) (by trivial)
   exact congrArg wordToAddress (hf _ ha.1 ha.2.1 ha.2.2)
 have hnu := Steps.natne hu
 have hns := Steps.natne hi.1.deployment.cdo.ne_strat.symm
 have he : t.storageWords (.contractSlot (strategyOf s).toNat 216) =
   s.storageWords (.contractSlot (strategyOf s).toNat 216) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey])
     (by simp [RequestW,AccW,SkimW,BurnW,StratReqW])
 have hp (n : Nat) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] n)) =
   s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] n)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey,StorageKey.isPlainNonSlot])
     (by simp [RequestW,AccW,SkimW,BurnW,StratReqW,hnu])
 rw [hst,he,hp 0,hp 1]
 exact hi.2.stamp_range u

theorem cdo_requestWithdraw_receipt_nonvacuous : ∃ s t v, Phase4InvD s ∧
 RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
 s.readAddrSlot keyringSlot = 0 ∧ CdoDoesNotRequestItself s ∧
 IdleCDOEpochVariant.requestWithdraw Steps.Witness.ctx 1000000000000000000 Steps.Witness.aa s = .success v t ∧
 CdoNoReceipts t ∧
 ((t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [s.thisAddress.toNat] 1))).val ≤
   (t.storageWords (.contractSlot (strategyOf t).toNat 216)).val ∧
 (t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [s.thisAddress.toNat] 0)) = 0 →
   t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [s.thisAddress.toNat] 1)) = 0)) := by
 obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB CdoRequestNonvacuity.succeeds
 have hc : CdoRequestNonvacuity.before.thisAddress = Steps.Witness.cdo := by decide +kernel
 have hs : strategyOf CdoRequestNonvacuity.before = Steps.Witness.strat := by decide +kernel
 have ht : tokenOf CdoRequestNonvacuity.before = Steps.Witness.tok := by decide +kernel
 have href : RefinesPareto Steps.Witness.ctx CdoRequestNonvacuity.before.thisAddress
   (strategyOf CdoRequestNonvacuity.before) (tokenOf CdoRequestNonvacuity.before) := by
   rw [hc,hs,ht]
   exact pareto_refines _ _ _
 have hkey : CdoRequestNonvacuity.before.readAddrSlot keyringSlot = 0 := by decide +kernel
 have hself : CdoDoesNotRequestItself CdoRequestNonvacuity.before := by unfold CdoDoesNotRequestItself; decide +kernel
 have hrun := run_success_iff.mp h
 exact ⟨CdoRequestNonvacuity.before,t,v,CdoRequestNonvacuity.before_Phase4InvD,href,hkey,hself,hrun,
   cdo_requestWithdraw_preserves_cdoNoReceipts href hkey CdoRequestNonvacuity.before_Phase4InvD hself hrun,
   cdo_requestWithdraw_preserves_foreign_stampRange href hkey CdoRequestNonvacuity.before_Phase4InvD (Ne.symm hself) hrun⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.CdoRequestClosure


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.EpochDepositRunningCE
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before := StopPhaseCE.before
def entry (bbEntry : Bool) := if bbEntry then IdleCDOEpochVariant.depositBB ctx 1 else IdleCDOEpochVariant.depositAA ctx 1
def result (bbEntry : Bool) := (entry bbEntry).run before
def after (bbEntry : Bool) := match result bbEntry with | .success _ t => t | .revert _ t => t
attribute [local irreducible] after

theorem before_Phase4InvD : Phase4InvD before := StopPhaseCE.before_Phase4InvD

theorem succeeds (bbEntry : Bool) : okB (result bbEntry) = true := by
  cases bbEntry <;> decide +kernel

theorem actual_success (bbEntry : Bool) : ∃ v, entry bbEntry before = .success v (after bbEntry) := by
  obtain ⟨v,t,h⟩ := ok_of_okB (succeeds bbEntry)
  have ht : after bbEntry = t := by simp [after,h]
  exact ⟨v,by simpa only [ht] using run_success_iff.mp h⟩

theorem before_fields : before.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 1 ∧
    before.storageWords (.contractSlot strat.toNat 218) = 200 ∧
    before.storageWords (.contractSlot strat.toNat 216) = 0 := by decide +kernel

theorem after_fields (bbEntry : Bool) : strategyOf (after bbEntry) = strat ∧
    (after bbEntry).storageWords (.contractSlot strat.toNat 218) = 200 ∧
    (after bbEntry).storageWords (.contractSlot strat.toNat 216) = 1 ∧
    (after bbEntry).readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by
  cases bbEntry <;> decide +kernel

theorem stamp_kept (bbEntry : Bool) (u : Address) :
    (after bbEntry).storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) =
      before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) := by
  obtain ⟨v,h⟩ := actual_success bbEntry
  have hw : CdoWired strat tok aa bb before := by
    simpa only [show strategyOf before = strat from by decide +kernel,
      show tokenOf before = tok from by decide +kernel,
      show aaOf before = aa from by decide +kernel,
      show bbOf before = bb from by decide +kernel] using before_Phase4InvD.1.deployment.cdo
  have hc : before.thisAddress = cdo := by decide +kernel
  have href : RefinesPareto ctx before.thisAddress strat tok := by
    rw [hc]; exact pareto_refines cdo strat tok
  cases bbEntry
  · exact epochDepositAA_frame href hw (by decide +kernel) h _ (by simp [OwnAlias,hc]; decide +kernel) (by rfl)
      (by simp [EpochDepositW,DepositW,AccW,SkimW])
  · exact epochDepositBB_frame href hw (by decide +kernel) h _ (by simp [OwnAlias,hc]; decide +kernel) (by rfl)
      (by simp [EpochDepositW,DepositW,AccW,SkimW])

theorem open_principal_zero (bbEntry : Bool) (u : Address) : openAPR0Principal (after bbEntry) u = 0 := by
  have hr := (before_Phase4InvD.2.stamp_range u).1
  have hs : strategyOf before = strat := by decide +kernel
  rw [hs,before_fields.2.2] at hr
  have hz : before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) = 0 :=
    Core.Uint256.ext (Nat.eq_zero_of_le_zero hr)
  have hstamp : (after bbEntry).storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) = 0 :=
    (stamp_kept bbEntry u).trans hz
  have hepoch : (after bbEntry).storageWords (.contractSlot strat.toNat IdleCreditVault.epochNumber.slot) = 1 := by
    simpa only [IdleCreditVault.epochNumber] using (after_fields bbEntry).2.2.1
  unfold openAPR0Principal
  apply if_neg
  rw [(after_fields bbEntry).1,hstamp,hepoch]
  decide +kernel

theorem after_not_Phase4InvD (bbEntry : Bool) : ¬ Phase4InvD (after bbEntry) := by
  intro hi
  have h := hi.2.apr0.1 (after_fields bbEntry).2.2.2
  unfold OpenAPR0Accounting at h
  simp only [IdleCreditVault.apr0TotalPrincipal] at h
  simp_rw [open_principal_zero] at h
  rw [Finset.sum_const_zero,(after_fields bbEntry).1,(after_fields bbEntry).2.1] at h
  contradiction

theorem epoch_depositAA_breaks_Phase4InvD : ∃ s t v, Phase4InvD s ∧
    IdleCDOEpochVariant.depositAA ctx 1 s = .success v t ∧ ¬ Phase4InvD t := by
  obtain ⟨v,h⟩ := actual_success false
  exact ⟨before,after false,v,before_Phase4InvD,h,after_not_Phase4InvD false⟩

theorem epoch_depositBB_breaks_Phase4InvD : ∃ s t v, Phase4InvD s ∧
    IdleCDOEpochVariant.depositBB ctx 1 s = .success v t ∧ ¬ Phase4InvD t := by
  obtain ⟨v,h⟩ := actual_success true
  exact ⟨before,after true,v,before_Phase4InvD,h,after_not_Phase4InvD true⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.EpochDepositRunningCE
