import ParetoCreditVault.Audit.Verity.Source.InvariantEpochDefaultStopped

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
open Lean Meta Elab Tactic
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

structure RescueWords (s t : ContractState) : Prop where
  this_eq : t.thisAddress = s.thisAddress
  own : ∀ n, t.readSlot n = s.readSlot n
  foreign : ∀ c n, c ≠ s.thisAddress.toNat → 
    t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n)

def rescueWordsFrm : Frm where
  R := RescueWords
  I := fun _ => True
  refl := fun _ => ⟨rfl,fun _ => rfl,fun _ _ _ => rfl⟩
  trans := fun h1 h2 => ⟨h2.this_eq.trans h1.this_eq,fun n => (h2.own n).trans (h1.own n),
    fun c n hc => (h2.foreign c n (by rw [h1.this_eq]; exact hc)).trans (h1.foreign c n hc)⟩

theorem rescueWords_view : ∀ s t, rescueWordsFrm.I s → rescueWordsFrm.R s (viewRet s t) ∧ rescueWordsFrm.I (viewRet s t) :=
  fun _ _ _ => ⟨⟨rfl,fun _ => rfl,fun _ _ _ => rfl⟩,trivial⟩

theorem rescueWords_calls : ∀ s c rd, rescueWordsFrm.I s → rescueWordsFrm.R s (withCallsRd s c rd) ∧ rescueWordsFrm.I (withCallsRd s c rd) :=
  fun _ _ _ _ => ⟨⟨rfl,fun _ => rfl,fun _ _ _ => rfl⟩,trivial⟩

theorem rescueWords_event : ∀ s e, rescueWordsFrm.I s → rescueWordsFrm.R s (withEvent s e) ∧ rescueWordsFrm.I (withEvent s e) :=
  fun _ _ _ => ⟨⟨rfl,fun _ => rfl,fun _ _ _ => rfl⟩,trivial⟩

theorem rescueWords_hop {α : Type} {body : Contract α} (a : Address)
    (hb : Hoare rescueWordsFrm body) : Hoare rescueWordsFrm (Contract.hopCall a body) := by
  intro s v t hi h
  by_cases he : s.thisAddress = a
  · unfold Contract.hopCall at h
    rw [if_pos he] at h
    obtain ⟨q,hq,rfl⟩ := selfCall_success.mp h
    have hr := (hb _ _ _ trivial hq).1
    exact ⟨⟨rfl,hr.own,hr.foreign⟩,trivial⟩
  · obtain ⟨q,hq,rfl⟩ := (hopCall_success he).mp h
    have hr := (hb _ _ _ trivial hq).1
    have hne : s.thisAddress.toNat ≠ a.toNat := natne he
    refine ⟨⟨rfl,?_,?_⟩,trivial⟩
    · intro n
      change (q.switchSlotWorld a.toNat s.thisAddress.toNat).readSlot n = _
      rw [ContractState.switchSlotWorld_readSlot,hr.foreign _ _ hne]
      exact ContractState.switchSlotWorld_contractSlot_park s s.thisAddress.toNat a.toNat n
    · intro c n hc
      by_cases hca : c = a.toNat
      · subst c
        rw [ContractState.exitHop_contractSlot_callee]
        change q.readSlot n = _
        rw [hr.own n]
        exact ContractState.enterHop_readSlot s s.thisAddress a n
      · change (q.switchSlotWorld a.toNat s.thisAddress.toNat).storageWords (.contractSlot c n) = _
        rw [ContractState.switchSlotWorld_contractSlot_other _ _ _ _ _ hca,hr.foreign _ _ hca]
        exact ContractState.switchSlotWorld_contractSlot_other s s.thisAddress.toNat a.toNat c n hc

theorem token_transfer_rescueWords (dst : Address) (v : Uint256) : Hoare rescueWordsFrm (Tokens.ERC20.transfer dst v) := by
  simp -zeta only [Tokens.ERC20.transfer,Tokens.ERC20._transfer,Tokens.ERC20._beforeTokenTransfer,Tokens.ERC20._afterTokenTransfer]
  repeat' (first | epoch_zeta_scalar | epoch_guarded_jp | funds_structural | apply_assumption | hoare_step)
  all_goals intros
  all_goals exact ⟨⟨rfl,fun _ => rfl,fun _ _ _ => rfl⟩,trivial⟩

def rescueScopeFrm : Frm where
  R := fun s t => AddressVersions s t ∧ RescueWords s t
  I := fun _ => True
  refl := fun s => ⟨addressVersionsFrm.refl s,rescueWordsFrm.refl s⟩
  trans := fun h1 h2 => ⟨addressVersionsFrm.trans h1.1 h2.1,rescueWordsFrm.trans h1.2 h2.2⟩

theorem rescueScope_lift {α : Type} {body : Contract α}
    (ha : Hoare addressVersionsFrm body) (hw : Hoare rescueWordsFrm body) : Hoare rescueScopeFrm body := by
  intro s v t _ h
  exact ⟨⟨(ha _ _ _ trivial h).1,(hw _ _ _ trivial h).1⟩,trivial⟩

theorem rescueScope_view : ∀ s t, rescueScopeFrm.I s → rescueScopeFrm.R s (viewRet s t) ∧ rescueScopeFrm.I (viewRet s t) :=
  fun s t _ => ⟨⟨(addressVersions_view s t trivial).1,(rescueWords_view s t trivial).1⟩,trivial⟩

theorem rescueScope_calls : ∀ s c rd, rescueScopeFrm.I s → rescueScopeFrm.R s (withCallsRd s c rd) ∧ rescueScopeFrm.I (withCallsRd s c rd) :=
  fun s c rd _ => ⟨⟨(addressVersions_calls s c rd trivial).1,(rescueWords_calls s c rd trivial).1⟩,trivial⟩

theorem rescueScope_token_hop (a dst : Address) (v : Uint256) :
    Hoare rescueScopeFrm (Contract.hopCall a (Tokens.ERC20.transfer dst v)) :=
  rescueScope_lift (addressVersions_hop a (token_transfer_addressVersions dst v))
    (rescueWords_hop a (token_transfer_rescueWords dst v))

elab "rescue_scope_token_leaf" : tactic => withMainContext do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := t.getAppArgs.back!.consumeMData
  unless c.getAppFn.isConstOf ``Contract.hopCall do throwError "not hop"
  unless c.getAppArgs.back!.consumeMData.getAppFn.isConstOf ``Tokens.ERC20.transfer do throwError "not token"
  evalTactic (← `(tactic| exact rescueScope_token_hop _ _ _))

theorem strategy_transferToken_rescue_frame (ctx : Contracts.ExecutableCallContext) (token dst : Address) (amount : Uint256) :
    Hoare rescueScopeFrm (IdleCreditVault.transferToken ctx token amount dst) := by
  repeat' (first
    | rescue_scope_token_leaf
    | address_versions_strategy_helper
    | exact rescueScope_view
    | exact rescueScope_calls
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)

theorem rescueScope_exitHop {s q : ContractState} (a caller : Address) (he : s.thisAddress ≠ a)
    (hr : rescueScopeFrm.R {s.enterHop s.thisAddress a with sender := caller} q) :
    rescueScopeFrm.R s (s.exitHop q s.thisAddress a) := by
  have ha : AddressVersions {s.enterHop s.thisAddress a with sender := caller} q := hr.1
  have hz : AddressVersions s (s.exitHop q s.thisAddress a) := by
    have hne : s.thisAddress.toNat ≠ a.toNat := natne he
    refine ⟨⟨rfl,rfl,?_⟩,?_,?_⟩
    · intro k hk
      cases k with
      | addr n =>
        rw [ContractState.exitHop_storageWords_plainNonSlot _ _ _ _ _ rfl]
        rw [ha.addr.keys (.scoped s.thisAddress.toNat (.addr n)) (by exact hne)]
        exact ContractState.enterHop_scoped_caller s s.thisAddress a (.addr n) rfl
      | «scoped» c k =>
        cases k <;> simp only [IsAddrKey] at hk
        rename_i n
        by_cases hc : c = a.toNat
        · subst c
          rw [ContractState.exitHop_scoped_callee _ _ _ _ _ rfl]
          rw [ha.addr.keys (.addr n) trivial]
          exact ContractState.enterHop_storageWords_plainNonSlot s s.thisAddress a (.addr n) rfl
        · change (q.switchSlotWorld a.toNat s.thisAddress.toNat).storageWords (.scoped c (.addr n)) = _
          rw [ContractState.switchSlotWorld_scoped_other _ _ _ _ _ hc]
          rw [ha.addr.keys (.scoped c (.addr n)) hc]
          exact ContractState.switchSlotWorld_scoped_other s s.thisAddress.toNat a.toNat c (.addr n) hk
      | _ => simp [IsAddrKey] at hk
    · change (q.switchSlotWorld a.toNat s.thisAddress.toNat).readSlot 0 = _
      rw [ContractState.switchSlotWorld_readSlot]
      rw [ha.foreign _ hne]
      exact ContractState.switchSlotWorld_contractSlot_park s s.thisAddress.toNat a.toNat 0
    · intro c hc
      by_cases hca : c = a.toNat
      · subst c
        rw [ContractState.exitHop_contractSlot_callee]
        change q.readSlot 0 = _
        rw [ha.own]
        exact ContractState.enterHop_readSlot s s.thisAddress a 0
      · change (q.switchSlotWorld a.toNat s.thisAddress.toNat).storageWords (.contractSlot c 0) = _
        rw [ContractState.switchSlotWorld_contractSlot_other _ _ _ _ _ hca]
        rw [ha.foreign _ hca]
        exact ContractState.switchSlotWorld_contractSlot_other s s.thisAddress.toNat a.toNat c 0 hc
  refine ⟨hz,⟨rfl,?_,?_⟩⟩
  · intro n
    change (q.switchSlotWorld a.toNat s.thisAddress.toNat).readSlot n = _
    rw [ContractState.switchSlotWorld_readSlot,hr.2.foreign _ _ (natne he)]
    exact ContractState.switchSlotWorld_contractSlot_park s s.thisAddress.toNat a.toNat n
  · intro c n hc
    by_cases hca : c = a.toNat
    · subst c
      rw [ContractState.exitHop_contractSlot_callee]
      change q.readSlot n = _
      rw [hr.2.own n]
      exact ContractState.enterHop_readSlot s s.thisAddress a n
    · change (q.switchSlotWorld a.toNat s.thisAddress.toNat).storageWords (.contractSlot c n) = _
      rw [ContractState.switchSlotWorld_contractSlot_other _ _ _ _ _ hca,hr.2.foreign _ _ hca]
      exact ContractState.switchSlotWorld_contractSlot_other s s.thisAddress.toNat a.toNat c n hc

theorem strategy_transferToken_preserves_epoch_scope (ctx : Contracts.ExecutableCallContext)
    (caller token dst : Address) (amount : Uint256) {s q : ContractState} {v : Unit}
    (hw : DeploymentWiring s) (hi : RunningEndDate s) (hd : DefaultStopped s)
    (h : IdleCreditVault.transferToken ctx token amount dst (strategyEntryState s caller) = .success v q) :
    let t := s.exitHop q s.thisAddress (strategyOf s)
    DeploymentWiring t ∧ RunningEndDate t ∧ DefaultStopped t ∧
    t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  have hr := (strategy_transferToken_rescue_frame ctx token dst amount _ _ _ trivial h).1
  have hs := rescueScope_exitHop (strategyOf s) caller hw.cdo.ne_strat hr
  have hp := addressVersions_preserves_scope hw hs.1 (hs.2.own pbSlot)
  exact ⟨hp.1,hi.transport (hs.2.own _) (hs.2.own _),hd.transport (hs.2.own _) (hs.2.own _),hp.2⟩


namespace RescueScopeWitness
open Steps.Witness

abbrev rescueTok : Address := (15 : Address)

def before : ContractState :=
  let s := EpochStrategyScalarWitness.before.writeAddrSlot IdleCDOEpochVariant.governanceRecoveryFund.slot user
  {s with storageWords := fun k =>
    if k = .scoped tok.toNat (.map Tokens.ERC20._balances.slot strat) then 1
    else if k = .scoped tok.toNat (.map Tokens.ERC20._balances.slot cdo) then 1
    else if k = .scoped rescueTok.toNat (.map Tokens.ERC20._balances.slot strat) then 1
    else s.storageWords k}

theorem strategy_nonvacuous : ∃ s q,
    DeploymentWiring s ∧ RunningEndDate s ∧ DefaultStopped s ∧
    rescueScopeFrm.I (strategyEntryState s user) ∧
    Hoare rescueScopeFrm (IdleCreditVault.transferToken ctx rescueTok 1 user) ∧
    IdleCreditVault.transferToken ctx rescueTok 1 user (strategyEntryState s user) = .success () q ∧
    rescueScopeFrm.R (strategyEntryState s user) q ∧
    let t := s.exitHop q s.thisAddress (strategyOf s)
    DeploymentWiring t ∧ RunningEndDate t ∧ DefaultStopped t ∧
    t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  have hw : DeploymentWiring before := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · constructor <;> decide +kernel
    all_goals decide +kernel
  have hi : RunningEndDate before := RunningEndDate.of_stopped (by decide +kernel)
  have hd : DefaultStopped before := DefaultStopped.of_stopped (by unfold EpochStopped; decide +kernel)
  have hok : okB ((IdleCreditVault.transferToken ctx rescueTok 1 user).run (strategyEntryState before user)) = true := by decide +kernel
  obtain ⟨v,q,hr⟩ := ok_of_okB hok
  cases v
  have h := run_success_iff.mp hr
  exact ⟨before,q,hw,hi,hd,trivial,strategy_transferToken_rescue_frame _ _ _ _,h,
    (strategy_transferToken_rescue_frame _ _ _ _ _ _ _ trivial h).1,
    strategy_transferToken_preserves_epoch_scope ctx user rescueTok user 1 hw hi hd h⟩

end RescueScopeWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
