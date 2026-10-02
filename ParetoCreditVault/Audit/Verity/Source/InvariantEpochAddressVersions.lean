import ParetoCreditVault.Audit.Verity.Source.InvariantEpochControlScope
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochKeyringScope
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochTrancheVersions

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
open Lean Meta Elab Tactic
set_option linter.unusedVariables false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

structure AddressVersions (s t : ContractState) : Prop where
  addr : AddrKeep s t
  own : t.readSlot 0 = s.readSlot 0
  foreign : ∀ c, c ≠ s.thisAddress.toNat → t.storageWords (.contractSlot c 0) = s.storageWords (.contractSlot c 0)

def addressVersionsFrm : Frm where
  R := AddressVersions
  I := fun _ => True
  refl := fun s => ⟨AddrKeep.refl s,rfl,fun _ _ => rfl⟩
  trans := fun h1 h2 => ⟨h1.addr.trans h2.addr,h2.own.trans h1.own,
    fun c hc => (h2.foreign c (by rw [h1.addr.this_eq]; exact hc)).trans (h1.foreign c hc)⟩

theorem addressVersions_write (n : Nat) (v : Uint256) (hn : n ≠ 0) :
    ∀ s, addressVersionsFrm.I s → addressVersionsFrm.R s (s.writeSlot n v) ∧ addressVersionsFrm.I (s.writeSlot n v) := by
  intro s _
  refine ⟨⟨AddrKeep.writeSlot s n v,?_,fun _ _ => rfl⟩,trivial⟩
  simp [ContractState.readSlot,ContractState.storage,ContractState.writeSlot,Ne.symm hn]

theorem addressVersions_event : ∀ s e, addressVersionsFrm.I s →
    addressVersionsFrm.R s (withEvent s e) ∧ addressVersionsFrm.I (withEvent s e) :=
  fun s _ _ => ⟨⟨⟨rfl,rfl,fun _ _ => rfl⟩,rfl,fun _ _ => rfl⟩,trivial⟩

theorem addressVersions_view : ∀ s t, addressVersionsFrm.I s →
    addressVersionsFrm.R s (viewRet s t) ∧ addressVersionsFrm.I (viewRet s t) :=
  fun s _ _ => ⟨⟨⟨rfl,rfl,fun _ _ => rfl⟩,rfl,fun _ _ => rfl⟩,trivial⟩

theorem addressVersions_calls : ∀ s c rd, addressVersionsFrm.I s →
    addressVersionsFrm.R s (withCallsRd s c rd) ∧ addressVersionsFrm.I (withCallsRd s c rd) :=
  fun s _ _ _ => ⟨⟨⟨rfl,rfl,fun _ _ => rfl⟩,rfl,fun _ _ => rfl⟩,trivial⟩

theorem addressVersions_hop {α : Type} {body : Contract α} (a : Address)
    (hb : Hoare addressVersionsFrm body) : Hoare addressVersionsFrm (Contract.hopCall a body) := by
  intro s v t hi h
  by_cases he : s.thisAddress = a
  · unfold Contract.hopCall at h
    rw [if_pos he] at h
    obtain ⟨q,hq,rfl⟩ := selfCall_success.mp h
    have hr := (hb _ _ _ trivial hq).1
    exact ⟨⟨⟨rfl,rfl,hr.addr.keys⟩,hr.own,hr.foreign⟩,trivial⟩
  · obtain ⟨q,hq,rfl⟩ := (hopCall_success he).mp h
    have hr := (hb _ _ _ trivial hq).1
    have hne : s.thisAddress.toNat ≠ a.toNat := natne he
    refine ⟨⟨⟨rfl,rfl,?_⟩,?_,?_⟩,trivial⟩
    · intro k hk
      cases k with
      | addr n =>
        rw [ContractState.exitHop_storageWords_plainNonSlot _ _ _ _ _ rfl]
        rw [hr.addr.keys (.scoped s.thisAddress.toNat (.addr n)) (by exact hne)]
        exact ContractState.enterHop_scoped_caller _ _ _ _ rfl
      | «scoped» c k =>
        cases k <;> simp only [IsAddrKey] at hk
        rename_i n
        by_cases hc : c = a.toNat
        · subst c
          rw [ContractState.exitHop_scoped_callee _ _ _ _ _ rfl]
          rw [hr.addr.keys (.addr n) trivial]
          exact ContractState.enterHop_storageWords_plainNonSlot _ _ _ _ rfl
        · change (q.switchSlotWorld a.toNat s.thisAddress.toNat).storageWords (.scoped c (.addr n)) = _
          rw [ContractState.switchSlotWorld_scoped_other _ _ _ _ _ hc]
          rw [hr.addr.keys (.scoped c (.addr n)) hc]
          exact ContractState.switchSlotWorld_scoped_other s s.thisAddress.toNat a.toNat c (.addr n) hk
      | _ => simp [IsAddrKey] at hk
    · change (q.switchSlotWorld a.toNat s.thisAddress.toNat).readSlot 0 = _
      rw [ContractState.switchSlotWorld_readSlot]
      rw [hr.foreign _ hne]
      exact ContractState.switchSlotWorld_contractSlot_park s s.thisAddress.toNat a.toNat 0
    · intro c hc
      by_cases hca : c = a.toNat
      · subst c
        rw [ContractState.exitHop_contractSlot_callee]
        change q.readSlot 0 = _
        rw [hr.own]
        exact ContractState.enterHop_readSlot _ _ _ _
      · change (q.switchSlotWorld a.toNat s.thisAddress.toNat).storageWords (.contractSlot c 0) = _
        rw [ContractState.switchSlotWorld_contractSlot_other _ _ _ _ _ hca]
        rw [hr.foreign _ hca]
        exact ContractState.switchSlotWorld_contractSlot_other s s.thisAddress.toNat a.toNat c 0 hc


theorem token_transfer_addressVersions (dst : Address) (v : Uint256) :
    Hoare addressVersionsFrm (Tokens.ERC20.transfer dst v) := by
  simp -zeta only [Tokens.ERC20.transfer,Tokens.ERC20._transfer,Tokens.ERC20._beforeTokenTransfer,
    Tokens.ERC20._afterTokenTransfer]
  repeat' (first | epoch_zeta_scalar | epoch_guarded_jp | funds_structural | apply_assumption | hoare_step)
  all_goals intros
  all_goals refine ⟨⟨⟨rfl,rfl,?_⟩,rfl,fun _ _ => rfl⟩,trivial⟩
  all_goals intro k hk
  all_goals rcases k with n | ⟨c,n⟩ | n | n | ⟨n,a⟩ | ⟨n,a⟩ | ⟨n,a,b⟩ | ⟨n,ks,o⟩ | ⟨n,ks⟩ | ⟨c,k⟩
  all_goals simp [IsAddrKey] at hk
  all_goals rfl

theorem token_transferFrom_addressVersions (src dst : Address) (v : Uint256) :
    Hoare addressVersionsFrm (Tokens.ERC20.transferFrom src dst v) := by
  simp -zeta only [Tokens.ERC20.transferFrom,Tokens.ERC20._spendAllowance,Tokens.ERC20._approve,
    Tokens.ERC20._transfer,Tokens.ERC20._beforeTokenTransfer,Tokens.ERC20._afterTokenTransfer]
  repeat' (first | epoch_zeta_scalar | epoch_guarded_jp | funds_structural | apply_assumption | hoare_step)
  all_goals intros
  all_goals refine ⟨⟨⟨rfl,rfl,?_⟩,rfl,fun _ _ => rfl⟩,trivial⟩
  all_goals intro k hk
  all_goals rcases k with n | ⟨c,n⟩ | n | n | ⟨n,a⟩ | ⟨n,a⟩ | ⟨n,a,b⟩ | ⟨n,ks,o⟩ | ⟨n,ks⟩ | ⟨c,k⟩
  all_goals simp [IsAddrKey] at hk
  all_goals rfl

elab "address_versions_token_leaf" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := target.getAppArgs.back!.consumeMData
  unless c.getAppFn.isConstOf ``Contract.hopCall do throwError "not hop"
  let body := c.getAppArgs.back!.consumeMData
  if body.getAppFn.isConstOf ``Tokens.ERC20.transfer then
    evalTactic (← `(tactic| exact addressVersions_hop _ (token_transfer_addressVersions _ _)))
  else if body.getAppFn.isConstOf ``Tokens.ERC20.transferFrom then
    evalTactic (← `(tactic| exact addressVersions_hop _ (token_transferFrom_addressVersions _ _ _)))
  else throwError "not token body"

theorem cdo_get_addressVersions (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare addressVersionsFrm (IdleCDOEpochVariant.getFundsFromBorrower ctx amount) := by
  simp -zeta only [IdleCDOEpochVariant.getFundsFromBorrower,
    IdleCDOEpochVariant._checkNotAllowed,IdleCDOEpochVariant._borrower,
    IdleCDOEpochVariant._strategyBorrower,IdleCDOEpochVariant._transferUnderlyingsFrom,
    IdleCDOEpochVariant._safeTransferFrom]
  repeat' (first
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | address_versions_token_leaf
    | exact addressVersions_view
    | exact addressVersions_calls
    | apply_assumption
    | hoare_step)

theorem cdo_send_addressVersions (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare addressVersionsFrm (IdleCDOEpochVariant.sendFundsToBorrower ctx amount) := by
  simp -zeta only [IdleCDOEpochVariant.sendFundsToBorrower,
    IdleCDOEpochVariant._checkNotAllowed,IdleCDOEpochVariant._borrower,
    IdleCDOEpochVariant._strategyBorrower,IdleCDOEpochVariant._transferUnderlyings,
    IdleCDOEpochVariant._safeTransfer]
  repeat' (first
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | address_versions_token_leaf
    | exact addressVersions_view
    | exact addressVersions_calls
    | apply_assumption
    | hoare_step)

theorem addressVersions_preserves_scope {s t : ContractState} (hw : DeploymentWiring s)
    (hr : AddressVersions s t) (hp : t.readSlot pbSlot = s.readSlot pbSlot) :
    DeploymentWiring t ∧ t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress (hr.addr.keys (.addr 212) trivial)
  refine ⟨deployment_of_keep hw hr.addr hp,hr.own,?_⟩
  unfold strategyInitializedWord
  rw [hs]
  exact hr.foreign _ (natne hw.cdo.ne_strat.symm)

theorem getFundsFromBorrower_preserves_epoch_scope (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) {s t : ContractState} (hw : DeploymentWiring s) (hi : RunningEndDate s)
    (h : IdleCDOEpochVariant.getFundsFromBorrower ctx amount s = .success () t) :
    DeploymentWiring t ∧ RunningEndDate t ∧ t.readSlot 0 = s.readSlot 0 ∧
    strategyInitializedWord t = strategyInitializedWord s := by
  have hr := (cdo_get_addressVersions ctx amount _ _ _ trivial h).1
  have hp := (cdo_funds_get_frame _ _ ctx amount _ _ _ (deployment_cdoFrm hw lifecycleKeep) h).1.keep_eq _ (Or.inr rfl)
  have hs := addressVersions_preserves_scope hw hr hp
  exact ⟨hs.1,getFundsFromBorrower_preserves_RunningEndDate ctx amount hw hi h,hs.2⟩

theorem sendFundsToBorrower_preserves_epoch_scope (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) {s t : ContractState} (hw : DeploymentWiring s) (hi : RunningEndDate s)
    (h : IdleCDOEpochVariant.sendFundsToBorrower ctx amount s = .success () t) :
    DeploymentWiring t ∧ RunningEndDate t ∧ t.readSlot 0 = s.readSlot 0 ∧
    strategyInitializedWord t = strategyInitializedWord s := by
  have hr := (cdo_send_addressVersions ctx amount _ _ _ trivial h).1
  have hp := (cdo_funds_send_frame _ _ ctx amount _ _ _ (deployment_cdoFrm hw lifecycleKeep) h).1.keep_eq _ (Or.inr rfl)
  have hs := addressVersions_preserves_scope hw hr hp
  exact ⟨hs.1,sendFundsToBorrower_preserves_RunningEndDate ctx amount hw hi h,hs.2⟩

namespace EpochFundsScopeWitness
open Steps.Witness

theorem get_nonvacuous : ∃ s t, DeploymentWiring s ∧ RunningEndDate s ∧
    addressVersionsFrm.I s ∧ (cdoFrm (strategyOf s) (tokenOf s) lifecycleKeep).I s ∧
    Hoare addressVersionsFrm (IdleCDOEpochVariant.getFundsFromBorrower ctx 1) ∧
    Hoare (cdoFrm (strategyOf s) (tokenOf s) lifecycleKeep) (IdleCDOEpochVariant.getFundsFromBorrower ctx 1) ∧
    IdleCDOEpochVariant.getFundsFromBorrower ctx 1 s = .success () t ∧
    DeploymentWiring t ∧ RunningEndDate t ∧ t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  obtain ⟨s,t,hw,hi,h,hpost⟩ := EpochFundsWitness.get_nonvacuous
  exact ⟨s,t,hw,hi,trivial,deployment_cdoFrm hw lifecycleKeep,cdo_get_addressVersions _ _,
    cdo_funds_get_frame _ _ _ _,h,getFundsFromBorrower_preserves_epoch_scope ctx 1 hw hi h⟩

theorem send_nonvacuous : ∃ s t, DeploymentWiring s ∧ RunningEndDate s ∧
    addressVersionsFrm.I s ∧ (cdoFrm (strategyOf s) (tokenOf s) lifecycleKeep).I s ∧
    Hoare addressVersionsFrm (IdleCDOEpochVariant.sendFundsToBorrower ctx 1) ∧
    Hoare (cdoFrm (strategyOf s) (tokenOf s) lifecycleKeep) (IdleCDOEpochVariant.sendFundsToBorrower ctx 1) ∧
    IdleCDOEpochVariant.sendFundsToBorrower ctx 1 s = .success () t ∧
    DeploymentWiring t ∧ RunningEndDate t ∧ t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  obtain ⟨s,t,hw,hi,h,hpost⟩ := EpochFundsWitness.send_nonvacuous
  exact ⟨s,t,hw,hi,trivial,deployment_cdoFrm hw lifecycleKeep,cdo_send_addressVersions _ _,
    cdo_funds_send_frame _ _ _ _,h,sendFundsToBorrower_preserves_epoch_scope ctx 1 hw hi h⟩

theorem token_hop_nonvacuous : ∃ s t v,
    Hoare addressVersionsFrm (Tokens.ERC20.transfer borrower 1) ∧ addressVersionsFrm.I s ∧
    Contract.hopCall tok (Tokens.ERC20.transfer borrower 1) s = .success v t ∧ AddressVersions s t := by
  have hok : okB ((Contract.hopCall tok (Tokens.ERC20.transfer borrower 1)).run EpochFundsWitness.sending) = true := by decide +kernel
  obtain ⟨v,t,hr⟩ := ok_of_okB hok
  have h := run_success_iff.mp hr
  exact ⟨EpochFundsWitness.sending,t,v,token_transfer_addressVersions _ _,trivial,h,
    (addressVersions_hop tok (token_transfer_addressVersions borrower 1) _ _ _ trivial h).1⟩

end EpochFundsScopeWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
