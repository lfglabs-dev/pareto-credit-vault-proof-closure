import ParetoCreditVault.Audit.Verity.Source.InvariantLossEpochCollection
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def lossDepositBasis (s : ContractState) (amount : Uint256) : ContractState :=
  if amount > 0 then strategyMint (hopEffect s (s.readAddrSlot 204)
    (fun w => erc20TransferFromState w s.sender s.thisAddress amount)) s.sender amount else s

theorem lossDepositBasis_counter (s : ContractState) (amount : Uint256) :
    (lossDepositBasis s amount).readSlot 216 = s.readSlot 216 := by
  unfold lossDepositBasis
  split
  · change (strategyMint _ _ _).storageWords (.slot 216) = _
    rw [strategyMint_sw _ _ _ _ (by decide) (by simp)]
    apply hopEffect_sw (.slot 216) (by simp [OwnAlias]) trivial
    apply erc20TransferFromState_sw <;> simp [toInner]
  · rfl

theorem lossDepositBasis_running (s : ContractState) (amount : Uint256) (cdo : Address)
    (hne : s.thisAddress ≠ cdo) :
    (lossDepositBasis s amount).storageWords (.contractSlot cdo.toNat 286) =
      s.storageWords (.contractSlot cdo.toNat 286) := by
  unfold lossDepositBasis
  split
  · rw [strategyMint_sw _ _ _ _ (by simp) (by simp)]
    apply hopEffect_sw (.contractSlot cdo.toNat 286) (by simpa [OwnAlias] using (natne hne).symm) trivial
    apply erc20TransferFromState_sw <;> (simp only [toInner]; split <;> simp)
  · rfl

theorem lossDepositState_counter_running (s : ContractState) (amount : Uint256) (cdo : Address)
    (hcdo : s.readAddrSlot 205 = cdo) (hne : s.thisAddress ≠ cdo)
    (hrun : s.storageWords (.contractSlot cdo.toNat 286) ≠ 0) :
    (strategyDepositState s amount).readSlot 216 = EVM.Uint256.add (s.readSlot 216) 1 := by
  change (if (lossDepositBasis s amount).storageWords (.contractSlot (s.readAddrSlot 205).toNat 286) != 0 then
    ((lossDepositBasis s amount).writeSlot 213 0).writeSlot 216 (EVM.Uint256.add ((lossDepositBasis s amount).readSlot 216) 1)
    else (lossDepositBasis s amount).writeSlot 213 (EVM.Uint256.add ((lossDepositBasis s amount).readSlot 213) amount)).readSlot 216 = _
  rw [hcdo,lossDepositBasis_running s amount cdo hne]
  simp only [bne_iff_ne]
  rw [if_pos hrun,ContractState.readSlot_writeSlot_same,lossDepositBasis_counter]

theorem uint_increment_strict_of_monotone (old : Uint256)
    (hm : old.val ≤ (EVM.Uint256.add old 1).val) : old.val < (EVM.Uint256.add old 1).val := by
  have hb : old.val < Core.Uint256.modulus := old.isLt
  have hmod : 1 < Core.Uint256.modulus := by decide +kernel
  change old.val ≤ (old.val + 1) % Core.Uint256.modulus at hm
  change old.val < (old.val + 1) % Core.Uint256.modulus
  by_cases hn : old.val + 1 < Core.Uint256.modulus
  · rw [Nat.mod_eq_of_lt hn]
    omega
  · have he : old.val + 1 = Core.Uint256.modulus := by omega
    rw [he,Nat.mod_self] at hm ⊢
    omega

theorem deposit_running_advances {ctx : Contracts.ExecutableCallContext} {cdo strat tok : Address}
    (href : RefinesPareto ctx cdo strat tok) {amount : Uint256} {s t : ContractState} {v : Uint256}
    (hcdo : s.readAddrSlot 205 = cdo) (hne : s.thisAddress ≠ cdo)
    (hUT : s.thisAddress ≠ s.readAddrSlot 204)
    (hrun : s.storageWords (.contractSlot cdo.toNat 286) ≠ 0)
    (h : IdleCreditVault.deposit ctx amount s = .success v t) :
    (∀ e, t.readMapUint 230 e = s.readMapUint 230 e) ∧ (s.readSlot 216).val < (t.readSlot 216).val := by
  have hf := (deposit_epochLoss_frame ctx amount _ _ _ trivial h).1
  have hj := (strategy_deposit_success href hcdo hne hUT h).2.2
  have he : t.readSlot 216 = EVM.Uint256.add (s.readSlot 216) 1 := by
    change t.storageWords (.slot 216) = _
    rw [hj.sw]
    exact lossDepositState_counter_running s amount cdo hcdo hne hrun
  exact ⟨hf.1,by rw [he]; exact uint_increment_strict_of_monotone _ (by simpa only [he] using hf.2)⟩

theorem deposit_running_restores_strict {ctx : Contracts.ExecutableCallContext} {cdo strat tok : Address}
    (href : RefinesPareto ctx cdo strat tok) {amount : Uint256} {s t : ContractState} {v : Uint256}
    (hcdo : s.readAddrSlot 205 = cdo) (hne : s.thisAddress ≠ cdo)
    (hUT : s.thisAddress ≠ s.readAddrSlot 204)
    (hrun : s.storageWords (.contractSlot cdo.toNat 286) ≠ 0)
    (hi : ActiveLossPriceEpochsRelaxed s)
    (h : IdleCreditVault.deposit ctx amount s = .success v t) : ActiveLossPriceEpochs t := by
  have hf := deposit_running_advances href hcdo hne hUT hrun h
  exact hi.strict_after_advance hf.1 hf.2

namespace LossEpochAdvanceWitness
open Steps.Witness LossEpochCollectionWitness

theorem simultaneous_nonvacuous : ∃ s t v,
    RefinesPareto ctx cdo strat tok ∧ s.readAddrSlot 205 = cdo ∧ s.thisAddress ≠ cdo ∧
    s.thisAddress ≠ s.readAddrSlot 204 ∧ s.storageWords (.contractSlot cdo.toNat 286) ≠ 0 ∧
    ActiveLossPriceEpochsRelaxed s ∧ IdleCreditVault.deposit ctx 0 s = .success v t ∧
    (∀ e, t.readMapUint 230 e = s.readMapUint 230 e) ∧
    (s.readSlot 216).val < (t.readSlot 216).val ∧ ActiveLossPriceEpochs t := by
  have hok : okB ((IdleCreditVault.deposit ctx 0).run runningBefore) = true := by decide +kernel
  obtain ⟨v,h⟩ := Interest1Stop.Episode.runPost_success _ _ hok
  have href : RefinesPareto ctx cdo strat tok := pareto_refines _ _ _
  have hcdo : runningBefore.readAddrSlot 205 = cdo := by decide +kernel
  have hne : runningBefore.thisAddress ≠ cdo := by decide +kernel
  have hut : runningBefore.thisAddress ≠ runningBefore.readAddrSlot 204 := by decide +kernel
  have hrun : runningBefore.storageWords (.contractSlot cdo.toNat 286) ≠ 0 := by decide +kernel
  have hi : ActiveLossPriceEpochsRelaxed runningBefore := by intro e hn; exact False.elim (hn rfl)
  have hf := deposit_running_advances href hcdo hne hut hrun h
  exact ⟨runningBefore,advanced,v,href,hcdo,hne,hut,hrun,hi,h,hf.1,hf.2,
    deposit_running_restores_strict href hcdo hne hut hrun hi h⟩

/-- A successful partial-loss collection followed by the generated epoch deposit.
This is a simultaneous support execution, without a deployment reachability claim. -/
def collectingBefore :=
  let s := (runningBefore.writeSlot IdleCreditVault.pendingWithdraws.slot 20).writeSlot IdleCreditVault.defaultRecoveryInitialized.slot 1
  let s := Links.writeKey s (.scoped tok.toNat (.map 0 cdo)) 20
  Links.writeKey s (.scoped tok.toNat (.map2 1 cdo strat)) 20

def collected := Interest1Stop.Episode.runPost (IdleCreditVault.collectWithdrawFunds ctx 19) collectingBefore
def deposited := Interest1Stop.Episode.runPost (IdleCreditVault.deposit ctx 0) collected

theorem partial_loss_cycle_nonvacuous : ∃ s u t v,
    RefinesPareto ctx cdo strat tok ∧ ActiveLossPriceEpochs s ∧
    s.thisAddress ≠ s.readAddrSlot 204 ∧
    IdleCreditVault.collectWithdrawFunds ctx 19 s = .success () u ∧
    ActiveLossPriceEpochsRelaxed u ∧
    u.readMapUint 230 (u.readSlot 216) ≠ 0 ∧
    u.readAddrSlot 205 = cdo ∧ u.thisAddress ≠ cdo ∧ u.thisAddress ≠ u.readAddrSlot 204 ∧
    u.storageWords (.contractSlot cdo.toNat 286) ≠ 0 ∧
    IdleCreditVault.deposit ctx 0 u = .success v t ∧
    (∀ e, t.readMapUint 230 e = u.readMapUint 230 e) ∧
    (u.readSlot 216).val < (t.readSlot 216).val ∧ ActiveLossPriceEpochs t := by
  have hc : okB ((IdleCreditVault.collectWithdrawFunds ctx 19).run collectingBefore) = true := by decide +kernel
  have hd : okB ((IdleCreditVault.deposit ctx 0).run collected) = true := by decide +kernel
  obtain ⟨x,hc⟩ := Interest1Stop.Episode.runPost_success _ _ hc
  cases x
  obtain ⟨v,hd⟩ := Interest1Stop.Episode.runPost_success _ _ hd
  have href : RefinesPareto ctx cdo strat tok := pareto_refines _ _ _
  have hi : ActiveLossPriceEpochs collectingBefore := by intro e hn; exact False.elim (hn rfl)
  have hut : collectingBefore.thisAddress ≠ collectingBefore.readAddrSlot 204 := by decide +kernel
  have hu := lossCollect_preserves_relaxed ctx 19 hut hi.relaxed hc
  have hm : collected.readMapUint 230 (collected.readSlot 216) ≠ 0 := by decide +kernel
  have hcd : collected.readAddrSlot 205 = cdo := by decide +kernel
  have hne : collected.thisAddress ≠ cdo := by decide +kernel
  have hut' : collected.thisAddress ≠ collected.readAddrSlot 204 := by decide +kernel
  have hr : collected.storageWords (.contractSlot cdo.toNat 286) ≠ 0 := by decide +kernel
  have hf := deposit_running_advances href hcd hne hut' hr hd
  exact ⟨collectingBefore,collected,deposited,v,href,hi,hut,hc,hu,hm,hcd,hne,hut',hr,hd,hf.1,hf.2,
    deposit_running_restores_strict href hcd hne hut' hr hu hd⟩
end LossEpochAdvanceWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
