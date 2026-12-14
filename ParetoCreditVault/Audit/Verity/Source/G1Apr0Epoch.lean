import ParetoCreditVault.Audit.Verity.Source.G1Apr0PublicDeltas

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option Elab.async false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Steps StepsCdo Cdo Strategy Invariant Apr0Full Steps.StopValuesSupport

/-- The original strategy deposit effect increments the epoch when the CDO
is running, including zero deposit. Exact EVM addition is asserted here;
strict Nat monotonicity requires the successful checked-addition bound. -/
theorem strategyDepositState_running_epoch {s : ContractState} {cdo : Address}
    (amount : Uint256) (hC : s.readAddrSlot 205 = cdo)
    (hne : s.thisAddress ≠ cdo) (hUT : s.thisAddress ≠ s.readAddrSlot 204)
    (hrunning : s.storageWords (.contractSlot cdo.toNat 286) ≠ 0) :
    (strategyDepositState s amount).readSlot 216 = EVM.Uint256.add (s.readSlot 216) 1 := by
  let pulled := hopEffect s (s.readAddrSlot 204) (fun w => erc20TransferFromState w s.sender s.thisAddress amount)
  have he : pulled.readSlot 216 = s.readSlot 216 :=
    hopEffect_readSlot (natne hUT) (erc20TransferFromState_ownWorld _ _ _ _) 216
  have hr : pulled.storageWords (.contractSlot cdo.toNat 286) =
      s.storageWords (.contractSlot cdo.toNat 286) := by
    apply hopEffect_sw (.contractSlot cdo.toNat 286)
      (by simp [OwnAlias,natne hne.symm]) trivial
    by_cases hc : cdo.toNat = (s.readAddrSlot 204).toNat
    all_goals simp only [toInner,hc,if_true,if_false]
    all_goals apply erc20TransferFromState_sw <;> simp
  have hme : (strategyMint pulled s.sender amount).readSlot 216 = s.readSlot 216 := by
    simpa [strategyMint,mapState,ContractState.readSlot,ContractState.storage,
      ContractState.writeSlot,ContractState.writeMap] using he
  have hmr : (strategyMint pulled s.sender amount).storageWords (.contractSlot cdo.toNat 286) =
      s.storageWords (.contractSlot cdo.toNat 286) := by
    simpa [strategyMint,mapState,ContractState.writeSlot,ContractState.writeMap] using hr
  unfold strategyDepositState
  by_cases hp : amount > 0
  · rw [if_pos hp]
    change ((if (strategyMint pulled s.sender amount).storageWords
      (.contractSlot (s.readAddrSlot 205).toNat 286) != 0 then
      ((strategyMint pulled s.sender amount).writeSlot 213 0).writeSlot 216
        (EVM.Uint256.add ((strategyMint pulled s.sender amount).readSlot 216) 1)
      else (strategyMint pulled s.sender amount).writeSlot 213
        (EVM.Uint256.add ((strategyMint pulled s.sender amount).readSlot 213) amount))).readSlot 216 = _
    rw [hC,hmr]
    simp only [show (s.storageWords (.contractSlot cdo.toNat 286) != 0) = true by simpa using hrunning,
      if_true,ContractState.readSlot_writeSlot_same,hme]
  · rw [if_neg hp,hC]
    simp only [show (s.storageWords (.contractSlot cdo.toNat 286) != 0) = true by simpa using hrunning,
      if_true,ContractState.readSlot_writeSlot_same]

/-- Successful original generated deposit, with running CDO, has the exact
epoch increment derived from its generated summary. No epoch frame is assumed. -/
theorem generated_running_deposit_epoch {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {s t : ContractState} {amount result : Uint256}
    (href : RefinesPareto ctx cdo strat tok)
    (hC : s.readAddrSlot 205 = cdo) (hne : s.thisAddress ≠ cdo)
    (hUT : s.thisAddress ≠ s.readAddrSlot 204)
    (hrunning : s.storageWords (.contractSlot cdo.toNat 286) ≠ 0)
    (hcall : IdleCreditVault.deposit ctx amount s = .success result t) :
    t.readSlot 216 = EVM.Uint256.add (s.readSlot 216) 1 := by
  have hj := (strategy_deposit_success href hC hne hUT hcall).2.2
  rw [stopJrnl_readSlot hj]
  exact strategyDepositState_running_epoch amount hC hne hUT hrunning

/-- Token funding and minting preceding the checked epoch increment preserve
the old epoch and the CDO running flag. -/
theorem deposit_preMint_epoch_running_frame {s : ContractState} {cdo : Address}
    (amount : Uint256) (hne : s.thisAddress ≠ cdo) (hUT : s.thisAddress ≠ s.readAddrSlot 204) :
    let m := strategyMint (hopEffect s (s.readAddrSlot 204)
      (fun w => erc20TransferFromState w s.sender s.thisAddress amount)) s.sender amount
    m.readSlot 216 = s.readSlot 216 ∧
    m.storageWords (.contractSlot cdo.toNat 286) = s.storageWords (.contractSlot cdo.toNat 286) := by
  let pulled := hopEffect s (s.readAddrSlot 204) (fun w => erc20TransferFromState w s.sender s.thisAddress amount)
  have he : pulled.readSlot 216 = s.readSlot 216 :=
    hopEffect_readSlot (natne hUT) (erc20TransferFromState_ownWorld _ _ _ _) 216
  have hr : pulled.storageWords (.contractSlot cdo.toNat 286) =
      s.storageWords (.contractSlot cdo.toNat 286) := by
    apply hopEffect_sw (.contractSlot cdo.toNat 286)
      (by simp [OwnAlias,natne hne.symm]) trivial
    by_cases hc : cdo.toNat = (s.readAddrSlot 204).toNat
    all_goals simp only [toInner,hc,if_true,if_false]
    all_goals apply erc20TransferFromState_sw <;> simp
  have hme : (strategyMint pulled s.sender amount).readSlot 216 = s.readSlot 216 := by
    simpa [strategyMint,mapState,ContractState.readSlot,ContractState.storage,
      ContractState.writeSlot,ContractState.writeMap] using he
  have hmr : (strategyMint pulled s.sender amount).storageWords (.contractSlot cdo.toNat 286) =
      s.storageWords (.contractSlot cdo.toNat 286) := by
    simpa [strategyMint,mapState,ContractState.writeSlot,ContractState.writeMap] using hr
  exact ⟨hme,hmr⟩

/-- Successful checked addition in the actual running-deposit body proves
strict Nat advancement and excludes Uint256 wraparound, for any amount. -/
theorem generated_running_deposit_epoch_nat {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {u t : ContractState} {amount result : Uint256}
    (href : RefinesPareto ctx cdo strat tok)
    (hcdo : u.readAddrSlot 205 = cdo) (hne : u.thisAddress ≠ cdo)
    (hUT : u.thisAddress ≠ u.readAddrSlot 204)
    (hrunning : u.storageWords (.contractSlot cdo.toNat 286) ≠ 0)
    (h : IdleCreditVault.deposit ctx amount u = .success result t) :
    (t.readSlot 216).val = (u.readSlot 216).val + 1 := by
  unfold IdleCreditVault.deposit at h
  peel _x s1 hown
  obtain ⟨hs1, hsend⟩ := request_onlyCDO_state hown
  obtain rfl := hs1.symm
  peel snd s2 hsender
  obtain ⟨rfl, hs2⟩ := msgSender_inv hsender
  obtain rfl := hs2.symm
  clear hown hsender
  dsimp only at h
  have hUT' : u.thisAddress.toNat ≠ (u.readAddrSlot 204).toNat := fun e =>
    hUT (Verity.Core.Address.toNat_injective _ _ e)
  by_cases hpos : amount > 0
  · rw [if_pos hpos] at h
    peel ut s3 hut
    obtain ⟨hut', hs3⟩ := getStorageAddr_inv hut
    obtain rfl := hs3.symm
    subst hut'
    peel self s4 hself
    obtain ⟨rfl, hs4⟩ := contractAddress_inv hself
    obtain rfl := hs4.symm
    peel _y s5 hstf
    unfold IdleCreditVault._safeTransferFrom at hstf
    rw [bindM_success] at hstf
    obtain ⟨ok, s6, hhop, hreq⟩ := hstf
    obtain ⟨-, rfl⟩ := require_inv hreq
    have hJ := hopCall_effect hUT (fun u t w hb => (erc20_transferFrom_success hb).2) hhop
    obtain ⟨e1, c1, r1, rfl⟩ := hJ.exists'
    peel _z s7 hmint
    have hJ2 := strategy_mint_success hmint
    obtain ⟨e2, c2, r2, rfl⟩ := hJ2.exists'
    peel cd s8 hcd
    obtain ⟨hcd', hs8⟩ := getStorageAddr_inv hcd
    obtain rfl := hs8.symm
    have hOW := erc20TransferFromState_ownWorld (u.enterHop u.thisAddress (u.readAddrSlot 204)) u.sender u.thisAddress amount
    have hra := hopEffect_readAddrSlot (f := fun w => erc20TransferFromState w u.sender u.thisAddress amount) hUT' hOW 205
    have hcd2 : cd = cdo := by
      rw [hcd']; simp only [withJ_readAddrSlot, strategyMint_readAddrSlot]; exact hra.trans hcdo
    subst hcd2
    peel run s9 hrun
    obtain ⟨hrv, c3, r3, rfl⟩ := strategy_cdoIsEpochRunning_value href (by simpa using hne) hrun
    have hm := deposit_preMint_epoch_running_frame amount hne hUT
    have hr : run = true := by
      rw [hrv]
      simp only [strategyMint_withJ,withJ_storageWords,withJ_withJ,withCallsRd_storageWords]
      rw [hm.2]
      simpa using hrunning
    rw [if_pos hr] at h
    peel y1 s10 hy1
    obtain rfl := setStorage_inv hy1
    peel en s11 hen
    obtain ⟨hen',hs11⟩ := getStorage_inv hen
    subst s11
    peel nx snext hinc
    obtain ⟨ha,hsnext⟩ := addU_success.mp hinc
    have hvalue := (ParetoCreditVault.Audit.Common.Exec.safeAddU_some ha).1
    subst snext
    peel y2 s12 hy2
    obtain rfl := setStorage_inv hy2
    obtain ⟨hv,rfl⟩ := pure_success.mp h
    have henval : en.val = (u.readSlot 216).val := by
      rw [hen']
      simpa only [strategyMint_withJ,withJ_readSlot,withJ_withJ,
        withCallsRd_readSlot,IdleCreditVault.totEpochDeposits,IdleCreditVault.epochNumber,ContractState.readSlot_writeSlot_other _ (show (216 : Nat) ≠ 213 by decide)] using congrArg Core.Uint256.val hm.1
    have hnx : nx.val = (u.readSlot 216).val + 1 := by
      simpa only [henval,show (1 : Uint256).val = 1 from rfl] using hvalue
    simpa [ContractState.readSlot,ContractState.storage,ContractState.writeSlot,
      IdleCreditVault.epochNumber] using hnx
  · rw [if_neg hpos] at h
    peelu
    peel cd s8 hcd
    obtain ⟨hcd', hs8⟩ := getStorageAddr_inv hcd
    obtain rfl := hs8.symm
    have hcd2 : cd = cdo := hcd'.trans hcdo
    subst hcd2
    peel run s9 hrun
    obtain ⟨hrv, c3, r3, rfl⟩ := strategy_cdoIsEpochRunning_value href hne hrun
    have hr : run = true := by
      rw [hrv]
      simpa only [withCallsRd_storageWords] using (show (u.storageWords (.contractSlot cd.toNat 286) != 0) = true by simpa using hrunning)
    rw [if_pos hr] at h
    peel y1 s10 hy1
    obtain rfl := setStorage_inv hy1
    peel en s11 hen
    obtain ⟨hen',hs11⟩ := getStorage_inv hen
    subst s11
    peel nx snext hinc
    obtain ⟨ha,hsnext⟩ := addU_success.mp hinc
    have hvalue := (ParetoCreditVault.Audit.Common.Exec.safeAddU_some ha).1
    subst snext
    peel y2 s12 hy2
    obtain rfl := setStorage_inv hy2
    obtain ⟨hv,rfl⟩ := pure_success.mp h
    have henval : en.val = (u.readSlot 216).val := by
      rw [hen']
      simp [ContractState.readSlot,ContractState.storage,ContractState.writeSlot,
        withCallsRd,IdleCreditVault.epochNumber,IdleCreditVault.totEpochDeposits]
    have hnx : nx.val = (u.readSlot 216).val + 1 := by
      simpa only [henval,show (1 : Uint256).val = 1 from rfl] using hvalue
    simpa [ContractState.readSlot,ContractState.storage,ContractState.writeSlot,
      IdleCreditVault.epochNumber] using hnx

/-- The actual generated CDO-to-strategy deposit hop advances the parked
strategy epoch by one in Nat, when the CDO is still running. -/
theorem generated_running_strategy_deposit_hop_epoch_nat
    {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {amount result : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hrunning : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0)
    (h : IdleCDOEpochVariant._strategyDeposit ctx strat amount s = .success result t) :
    (strategySlot t strat 216).val = (strategySlot s strat 216).val + 1 := by
  unfold IdleCDOEpochVariant._strategyDeposit at h
  peel value u hhop
  obtain ⟨hv,hs⟩ := pure_success.mp h
  subst u
  obtain ⟨post,hpost,ht⟩ := (hopCall_success hI.base.this_ne_strat).mp hhop
  have hcd : (s.enterHop s.thisAddress strat).readAddrSlot 205 = s.thisAddress := hC
  have hut : (s.enterHop s.thisAddress strat).thisAddress ≠
      (s.enterHop s.thisAddress strat).readAddrSlot 204 := hUT
  have hr : (s.enterHop s.thisAddress strat).storageWords (.contractSlot s.thisAddress.toNat 286) ≠ 0 := by
    simpa [ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
      ContractState.readSlot,ContractState.storage,IdleCDOEpochVariant.isEpochRunning] using hrunning
  have he := generated_running_deposit_epoch_nat href hcd hI.base.this_ne_strat.symm hut hr hpost
  rw [ht]
  change ((s.exitHop post s.thisAddress strat).storageWords (.contractSlot strat.toNat 216)).val = _
  rw [ContractState.exitHop_contractSlot_callee]
  exact he

/-- APR and flag writes after deposit preserve the advanced strategy epoch. -/
theorem cashFinish_epoch_after_deposit (s : ContractState) (strat : Address)
    (apr net : Uint256) :
    strategySlot (stopCashFinishState s strat apr net) strat 216 =
      strategySlot (stopStrategyDepositState
        (s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot net) strat net) strat 216 := by
  unfold stopCashFinishState
  rw [flags_strategySlot,setApr_other _ _ _ _ (by decide) (by decide),writeSlot_strategySlot]

/-- Successful generated cash finish advances the strategy epoch exactly
once while the CDO is running; its later flag clearing cannot undo deposit. -/
theorem generated_running_cash_finish_epoch_nat
    {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {apr expected borrowed totalFees netInterest : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hrunning : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0)
    (hcall : stopCashFinish ctx apr strat expected borrowed totalFees netInterest s = .success () t) :
    (strategySlot t strat 216).val = (strategySlot s strat 216).val + 1 := by
  have hJ := stopCashFinish_success href hI hC hUT hcall
  have h := hcall
  unfold stopCashFinish at h
  peel written s1 hw
  obtain rfl := setStorage_inv hw
  peel deposited u hd
  unfold IdleCDOEpochVariant._depositInStrategy at hd
  rw [bindM_success] at hd
  obtain ⟨strat', s1', hst', hd⟩ := hd
  obtain ⟨hstrat', rfl⟩ := getStorageAddr_inv hst'
  have hstEq : strat' = strat := hstrat'.trans
    (by simpa [ContractState.readAddrSlot, ContractState.storageAddr, ContractState.writeSlot] using hI.base.strat_eq)
  rw [hstEq] at hd
  rw [bindM_success] at hd
  obtain ⟨shares, u', hd, hu'⟩ := hd
  obtain ⟨-, huEq⟩ := pure_success.mp hu'
  rw [huEq] at hd
  have hi1 := (stop_writeSlot (strat := strat) (tok := tok) (aa := aa) (keep := stopKeep)
    IdleCDOEpochVariant.lastEpochInterest.slot netInterest (by simp [stopKeep]) (by decide) s hI).2
  have hc1 : stratTok (s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot netInterest)
      strat IdleCreditVault.idleCDO.slot = s.thisAddress := by
    simpa [stratTok,ContractState.writeSlot] using hC
  have hut1 : strat ≠ stratTok (s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot netInterest)
      strat IdleCreditVault.underlyingToken.slot := by
    simpa [stratTok,ContractState.writeSlot] using hUT
  have hr1 : (s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot netInterest).readSlot
      IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 := by
    simpa [ContractState.readSlot,ContractState.storage,ContractState.writeSlot,
      IdleCDOEpochVariant.lastEpochInterest,IdleCDOEpochVariant.isEpochRunning] using hrunning
  have he := generated_running_strategy_deposit_hop_epoch_nat
    (s := s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot netInterest) href hi1 hc1 hut1 hr1 hd
  have hjd := (stopStrategyDeposit_success
    (s := s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot netInterest) href hi1 hc1 hut1 hd).2
  have hue : strategySlot u strat 216 = strategySlot
      (stopStrategyDepositState (s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot netInterest)
        strat netInterest) strat 216 := by
    change u.storageWords _ = _
    rw [hjd]
    rfl
  change (t.storageWords (.contractSlot strat.toNat 216)).val = _
  rw [hJ]
  change (strategySlot (stopCashFinishState s strat apr netInterest) strat 216).val = _
  rw [cashFinish_epoch_after_deposit,← hue]
  simpa only [writeSlot_strategySlot] using he

/-- The generated cash S7 segment, including checked net computation and
all final APR/flag writes, advances a running strategy epoch exactly once. -/
theorem generated_running_cash_stop_tail_epoch_nat
    {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {apr pendingFees expected borrowed gross fees : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hrunning : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0)
    (h : stopS7 ctx apr false strat pendingFees expected borrowed gross false 0 fees s = .success () t) :
    (strategySlot t strat 216).val = (strategySlot s strat 216).val + 1 := by
  rw [stopS7_cash_factor] at h
  peel result u hnet
  obtain ⟨hvalues,rfl⟩ := stopCashNet_success hnet
  exact generated_running_cash_finish_epoch_nat href hI hC hUT hrunning h

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
