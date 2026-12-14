import ParetoCreditVault.Audit.Verity.Source.InvariantEpochStrategy

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
open Lean Meta Elab Tactic
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

theorem strat_epoch_setStorageAddr (x : Address) (f : StorageSlot Address) (a : Address)
    (h1 : f.slot ≠ IdleCreditVault.token.slot) (h2 : f.slot ≠ IdleCreditVault.underlyingToken.slot) :
    Hoare (stratFrm x) (setStorageAddr f a) := by
  intro s v t hi h
  obtain rfl := setStorageAddr_inv h
  have ht : (s.writeAddrSlot f.slot a).readAddrSlot IdleCreditVault.token.slot =
      s.readAddrSlot IdleCreditVault.token.slot := by
    simp [ContractState.readAddrSlot,ContractState.storageAddr,ContractState.writeAddrSlot,Ne.symm h1]
  have hu : (s.writeAddrSlot f.slot a).readAddrSlot IdleCreditVault.underlyingToken.slot =
      s.readAddrSlot IdleCreditVault.underlyingToken.slot := by
    simp [ContractState.readAddrSlot,ContractState.storageAddr,ContractState.writeAddrSlot,Ne.symm h2]
  exact ⟨⟨keyAgree_writeAddrSlot _ s f.slot a,rfl,ht,hu⟩,
    hi.1,by rw [ht]; exact hi.2.1,by rw [hu]; exact hi.2.2⟩

theorem strat_epoch_view : ∀ (x : Address) s t, (stratFrm x).I s →
    (stratFrm x).R s (viewRet s t) ∧ (stratFrm x).I (viewRet s t) :=
  fun x s t hi => stratFrm_of (fun _ _ => rfl) rfl (fun _ => rfl) hi

elab "strat_epoch_addr_leaf" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := target.getAppArgs.back!.consumeMData
  unless c.getAppFn.isConstOf ``Verity.setStorageAddr do throwError "not address setter"
  evalTactic (← `(tactic| exact strat_epoch_setStorageAddr _ _ _ (by decide) (by decide)))

inductive StrategyScalarEntry where
  | approve (a : Address) (v : Uint256)
  | allowance (a : Address) (b : Address)
  | balance (a : Address)
  | decimals
  | increase (a : Address) (v : Uint256)
  | decrease (a : Address) (v : Uint256)
  | owner
  | transferOwner (a : Address)
  | renounce
  | transfer (a : Address) (v : Uint256)
  | transferFrom (a : Address) (b : Address) (v : Uint256)
  | price
  | apr
  | manager (a : Address)
  | borrower (a : Address)
  | maxApr (v : Uint256)
  /-- Conservative internal-helper step for `IdleCreditVault._setApr` (not an external entrypoint at `2ac4eab34d`). -/
  | setApr (ctx : Contracts.ExecutableCallContext) (v : Uint256)
  | setAprs (ctx : Contracts.ExecutableCallContext) (a : Uint256) (b : Uint256)
  | canTransfer (b : Bool)
  | whitelist (a : Address)
  | token
  | redeem (v : Uint256)
  | redeemUnderlying (v : Uint256)
  | pull
  | defaultBasis
  | preview (ctx : Contracts.ExecutableCallContext) (v : Uint256)

def StrategyScalarEntry.resultType : StrategyScalarEntry → Type
  | .approve _ _ => Bool
  | .allowance _ _ => Uint256
  | .balance _ => Uint256
  | .decimals => Uint256
  | .increase _ _ => Bool
  | .decrease _ _ => Bool
  | .owner => Address
  | .transferOwner _ => Unit
  | .renounce => Unit
  | .transfer _ _ => Bool
  | .transferFrom _ _ _ => Bool
  | .price => Uint256
  | .apr => Uint256
  | .manager _ => Unit
  | .borrower _ => Unit
  | .maxApr _ => Unit
  | .setApr _ _ => Unit
  | .setAprs _ _ _ => Unit
  | .canTransfer _ => Unit
  | .whitelist _ => Unit
  | .token => Address
  | .redeem _ => Uint256
  | .redeemUnderlying _ => Uint256
  | .pull => Uint256
  | .defaultBasis => Uint256
  | .preview _ _ => Uint256 × Uint256

def StrategyScalarEntry.body : (e : StrategyScalarEntry) → Contract e.resultType
  | .approve a v => IdleCreditVault.approve a v
  | .allowance a b => IdleCreditVault.allowance a b
  | .balance a => IdleCreditVault.balanceOf a
  | .decimals => IdleCreditVault.decimals
  | .increase a v => IdleCreditVault.increaseAllowance a v
  | .decrease a v => IdleCreditVault.decreaseAllowance a v
  | .owner => IdleCreditVault.owner
  | .transferOwner a => IdleCreditVault.transferOwnership a
  | .renounce => IdleCreditVault.renounceOwnership
  | .transfer a v => IdleCreditVault.transfer a v
  | .transferFrom a b v => IdleCreditVault.transferFrom a b v
  | .price => IdleCreditVault.price
  | .apr => IdleCreditVault.getApr
  | .manager a => IdleCreditVault.setManager a
  | .borrower a => IdleCreditVault.setBorrower a
  | .maxApr v => IdleCreditVault.setMaxApr v
  | .setApr ctx v => IdleCreditVault._setApr ctx v
  | .setAprs ctx a b => IdleCreditVault.setAprs ctx a b
  | .canTransfer b => IdleCreditVault.setCanTransfer b
  | .whitelist a => IdleCreditVault.setWhitelistedCDO a
  | .token => IdleCreditVault.strategyToken
  | .redeem v => IdleCreditVault.redeem v
  | .redeemUnderlying v => IdleCreditVault.redeemUnderlying v
  | .pull => IdleCreditVault.pullStkAAVE
  | .defaultBasis => IdleCreditVault.defaultPendingClaimBasis
  | .preview ctx v => IdleCreditVault.previewLossAdjustedWithdrawFunds ctx v

theorem strategy_scalar_body_frame (e : StrategyScalarEntry) (x : Address) :
    Hoare (stratFrm x) e.body := by
  cases e <;> simp -zeta only [StrategyScalarEntry.body,
    IdleCreditVault.approve,
    IdleCreditVault.allowance,
    IdleCreditVault.balanceOf,
    IdleCreditVault.decimals,
    IdleCreditVault.increaseAllowance,
    IdleCreditVault.decreaseAllowance,
    IdleCreditVault.owner,
    IdleCreditVault.transferOwnership,
    IdleCreditVault.renounceOwnership,
    IdleCreditVault.transfer,
    IdleCreditVault.transferFrom,
    IdleCreditVault.price,
    IdleCreditVault.getApr,
    IdleCreditVault.setManager,
    IdleCreditVault.setBorrower,
    IdleCreditVault.setMaxApr,
    IdleCreditVault._setApr,
    IdleCreditVault.setAprs,
    IdleCreditVault.setCanTransfer,
    IdleCreditVault.setWhitelistedCDO,
    IdleCreditVault.strategyToken,
    IdleCreditVault.redeem,
    IdleCreditVault.redeemUnderlying,
    IdleCreditVault.pullStkAAVE,
    IdleCreditVault.defaultPendingClaimBasis,
    IdleCreditVault.previewLossAdjustedWithdrawFunds,
    IdleCreditVault._approve,
    IdleCreditVault._transfer,
    IdleCreditVault._spendAllowance,
    IdleCreditVault._beforeTokenTransfer,
    IdleCreditVault._afterTokenTransfer,
    IdleCreditVault._transferOwnership,
    IdleCreditVault._checkOwner,
    IdleCreditVault._msgSender,
    IdleCreditVault._lossActiveBasis,
    IdleCreditVault._cdoGetContractValue,
    IdleCreditVault._cdoIsEpochRunning,
    IdleCreditVault._cdoLastNAVAA,
    IdleCreditVault._cdoLastNAVBB,
    IdleCreditVault._cdoExpectedEpochInterest,
    IdleCreditVault._cdoPendingWithdrawFees,
    IdleCreditVault._cdoFee,
    IdleCreditVault._cdoUnclaimedFees,
    IdleCreditVault._cdoOpeningUnclaimedFees,
    IdleCreditVault._cdoIsInterestMinted, Contracts.emit]
  all_goals repeat' (first
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | strat_epoch_addr_leaf
    | apply_assumption
    | hoare_step)
  all_goals first
    | exact stratFrm_writeSlot _ _ _
    | exact stratFrm_writeMapUint _ _ _ _
    | exact stratFrm_writeMap2 _ _ _ _ _
    | exact stratFrm_mapState _ _ _ _
    | exact stratFrm_withEvent _
    | exact stratFrm_withCallsRd _
    | exact strat_epoch_view _

theorem strategy_scalar_preserves_RunningEndDate (e : StrategyScalarEntry) (caller : Address)
    {s q : ContractState} {v : e.resultType} (hw : DeploymentWiring s) (hi : RunningEndDate s)
    (h : e.body (strategyEntryState s caller) = .success v q) :
    RunningEndDate (s.exitHop q s.thisAddress (strategyOf s)) :=
  RunningEndDate.transport hi
    (strategy_entry_epoch_words caller (strategy_scalar_body_frame e _) hw h _)
    (strategy_entry_epoch_words caller (strategy_scalar_body_frame e _) hw h _)

namespace EpochStrategyScalarWitness
open Steps.Witness

def before : ContractState :=
  Links.writeScopedAddr (Links.writeScopedAddr EpochEndWitness.before strat IdleCreditVault._owner.slot user)
    strat IdleCreditVault.manager.slot cdo

def caller : StrategyScalarEntry → Address
  | .approve _ _ => cdo
  | .allowance _ _ => cdo
  | .balance _ => cdo
  | .decimals => cdo
  | .increase _ _ => cdo
  | .decrease _ _ => cdo
  | .owner => cdo
  | .transferOwner _ => user
  | .renounce => user
  | .transfer _ _ => cdo
  | .transferFrom _ _ _ => cdo
  | .price => cdo
  | .apr => cdo
  | .manager _ => user
  | .borrower _ => user
  | .maxApr _ => user
  | .setApr _ _ => cdo
  | .setAprs _ _ _ => cdo
  | .canTransfer _ => cdo
  | .whitelist _ => user
  | .token => cdo
  | .redeem _ => cdo
  | .redeemUnderlying _ => cdo
  | .pull => cdo
  | .defaultBasis => cdo
  | .preview _ _ => cdo

def entries : List StrategyScalarEntry :=
  [.approve user 1,
   .allowance cdo user,
   .balance cdo,
   .decimals,
   .increase user 1,
   .decrease user 0,
   .owner,
   .transferOwner user,
   .renounce,
   .transfer user 0,
   .transferFrom cdo user 0,
   .price,
   .apr,
   .manager user,
   .borrower user,
   .maxApr 1,
   .setApr ctx 1,
   .setAprs ctx 1 1,
   .canTransfer false,
   -- `.whitelist cdo` is omitted from `entries`: `IdleCreditVault.setWhitelistedCDO`
   -- (`38bf155`) reverts whenever `idleCDO ≠ 0`, which is incompatible with
   -- `DeploymentWiring` (`idleCDO = cdo ≠ 0`). It is witnessed separately on the
   -- pre-whitelist state `whitelistBefore` (`idleCDO = 0`) in `whitelist_nonvacuous`.
   .token,
   .redeem 1,
   .redeemUnderlying 1,
   .pull,
   .defaultBasis,
   .preview ctx 0]

theorem before_wiring : DeploymentWiring before := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem entries_nonvacuous : ∀ e ∈ entries, ∃ (s q : ContractState) (v : e.resultType) (a : Address),
    DeploymentWiring s ∧ RunningEndDate s ∧
    (stratFrm s.thisAddress).I (strategyEntryState s a) ∧
    Hoare (stratFrm s.thisAddress) e.body ∧
    e.body (strategyEntryState s a) = .success v q ∧
    RunningEndDate (s.exitHop q s.thisAddress (strategyOf s)) := by
  have hok : entries.all (fun e => okB (e.body.run (strategyEntryState before (caller e)))) = true := by decide +kernel
  intro e he
  have heok := List.all_eq_true.mp hok e he
  obtain ⟨v,q,hr⟩ := ok_of_okB heok
  have h := run_success_iff.mp hr
  have hi : RunningEndDate before := RunningEndDate.of_stopped (by decide +kernel)
  exact ⟨before,q,v,caller e,before_wiring,hi,strategy_entry_scope (caller e) before_wiring,
    strategy_scalar_body_frame e _,h,
    strategy_scalar_preserves_RunningEndDate e (caller e) before_wiring hi h⟩

/-- Pre-whitelist witness state (`idleCDO = 0`, matching `setWhitelistedCDO` after `38bf155`). -/
def whitelistBefore : ContractState :=
  Links.writeScopedAddr before strat IdleCreditVault.idleCDO.slot zeroAddress

theorem whitelist_nonvacuous : ∃ (s q : ContractState) (v : Unit),
    RunningEndDate s ∧
    (stratFrm s.thisAddress).I (strategyEntryState s user) ∧
    Hoare (stratFrm s.thisAddress) (StrategyScalarEntry.whitelist cdo).body ∧
    (StrategyScalarEntry.whitelist cdo).body (strategyEntryState s user) = .success v q ∧
    RunningEndDate (s.exitHop q s.thisAddress (strategyOf s)) := by
  have hok : okB ((StrategyScalarEntry.whitelist cdo).body.run (strategyEntryState whitelistBefore user)) = true := by
    decide +kernel
  obtain ⟨v, q, hr⟩ := ok_of_okB hok
  have h := run_success_iff.mp hr
  have hi : RunningEndDate whitelistBefore := RunningEndDate.of_stopped (by decide +kernel)
  have hI : (stratFrm whitelistBefore.thisAddress).I (strategyEntryState whitelistBefore user) := by
    unfold stratFrm strategyEntryState
    dsimp only
    decide +kernel
  have hf := strategy_scalar_body_frame (.whitelist cdo) whitelistBefore.thisAddress
  have hk : KeyAgree (fun c => c ≠ whitelistBefore.thisAddress.toNat)
      (whitelistBefore.enterHop whitelistBefore.thisAddress (strategyOf whitelistBefore)) q :=
    (hf _ _ _ hI h).1.1
  have hr1 : (whitelistBefore.exitHop q whitelistBefore.thisAddress (strategyOf whitelistBefore)).readSlot
      IdleCDOEpochVariant.isEpochRunning.slot =
      whitelistBefore.readSlot IdleCDOEpochVariant.isEpochRunning.slot :=
    hopCall_plain (A := fun c => c ≠ whitelistBefore.thisAddress.toNat) (fun e => e rfl) hk (.slot _) trivial
  have hr2 : (whitelistBefore.exitHop q whitelistBefore.thisAddress (strategyOf whitelistBefore)).readSlot
      IdleCDOEpochVariant.epochEndDate.slot =
      whitelistBefore.readSlot IdleCDOEpochVariant.epochEndDate.slot :=
    hopCall_plain (A := fun c => c ≠ whitelistBefore.thisAddress.toNat) (fun e => e rfl) hk (.slot _) trivial
  exact ⟨whitelistBefore, q, v, hi, hI, hf, h, hi.transport hr1 hr2⟩

end EpochStrategyScalarWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
