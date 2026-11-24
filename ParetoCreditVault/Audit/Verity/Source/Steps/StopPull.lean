import ParetoCreditVault.Audit.Verity.Source.Steps.StopTail
import ParetoCreditVault.Audit.Verity.Source.Steps.EpochDeposit
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.StepsCdo ParetoCreditVault.Audit.Verity.Source.Strategy

/-- On a successful borrower pull, the generated try/catch runs S5 on its post-state. -/
theorem stopS4_pull_success {ctx : Contracts.ExecutableCallContext}
    {apr pendingFees expected borrowed gross amount pending toPull : Uint256} {strat : Address}
    {s u t : ContractState}
    (hp : Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx toPull) s = .success () u)
    (h : stopS4 ctx apr false strat pendingFees expected borrowed gross false amount pending 0 0 toPull s =
      .success () t) :
    stopS5 ctx apr false strat pendingFees expected borrowed gross false pending 0 0 u = .success () t := by
  unfold stopS4 at h
  rcases tryWith_success.mp h with ⟨v, w, hw, ht⟩ | ⟨msg, w, hw, ht⟩
  · rw [hp] at hw
    cases hw
    exact ht
  · rw [hp] at hw
    contradiction

/-- The non-programmable pre-pull stage computes exactly expected plus pending funding. -/
theorem stopS3_pb0_success {ctx : Contracts.ExecutableCallContext}
    {apr pendingFees expected borrowed gross amount pending : Uint256} {strat : Address}
    {s t : ContractState}
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (h : stopS3 ctx apr false strat pendingFees expected borrowed gross false amount pending 0 s = .success () t) :
    stopS4 ctx apr false strat pendingFees expected borrowed gross false amount pending 0 0
      (EVM.Uint256.add amount pending) s = .success () t := by
  unfold stopS3 at h
  peel pb s1 hread
  obtain ⟨hv, hs1⟩ := getStorage_inv hread
  subst s1
  subst pb
  simp only [hpb, bne_self_eq_false, Bool.false_eq_true, if_false, pure_bind_c] at h
  peel toPull u hadd
  obtain ⟨ha, hu⟩ := addU_success.mp hadd
  subst u
  have hv := request_add_value ha
  subst toPull
  simpa only [bne_self_eq_false, Bool.false_eq_true, if_false] using h

theorem stopUnderlyingsFromState_withJ (s : ContractState) e c r
    (src dst : Address) (amount : Uint256) :
    underlyingsFromState (withJ s e c r) src dst amount =
      withJ (underlyingsFromState s src dst amount) e c r := by
  unfold underlyingsFromState
  split
  · rfl
  · simp only [withJ_readAddrSlot]
    exact hopEffect_withJ (fun X e c r => erc20TransferFromState_withJ X e c r src dst amount) s e c r _

set_option maxHeartbeats 1000000 in
theorem stopGetFunds_success {ctx : Contracts.ExecutableCallContext}
    {strat : Address} {amount : Uint256} {s t : ContractState}
    (hne : s.thisAddress ≠ strat)
    (hst : s.readAddrSlot IdleCDOEpochVariant.strategy.slot = strat)
    (hnt : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot)
    (h : IdleCDOEpochVariant.getFundsFromBorrower ctx amount s = .success () t) :
    Jrnl (underlyingsFromState s (strategyBorrowerValue s strat) s.thisAddress amount) t := by
  unfold IdleCDOEpochVariant.getFundsFromBorrower at h
  peel sender s1 hsender
  obtain ⟨hsv, hs1⟩ := msgSender_inv hsender
  subst s1
  subst sender
  peel self s2 hself
  obtain ⟨hselfv, hs2⟩ := contractAddress_inv hself
  subst s2
  subst self
  peel checked s3 hguard
  cases checked
  obtain ⟨-, hs3⟩ := stopEpoch_checkNotAllowed_success _ _ _ hguard
  subst s3
  peel borrower u hborrower
  obtain ⟨hb, hj⟩ := borrower_value hne hst hborrower
  have hk := (AddrKeep.refl s).of_jrnl hj
  have hut : u.thisAddress ≠ u.readAddrSlot tokenAddrSlot := by
    rw [hk.this_eq]
    have ha := hk.keys (.addr tokenAddrSlot) trivial
    change s.thisAddress ≠ wordToAddress _
    rw [ha]
    exact hnt
  have ht := transferUnderlyingsFrom_success (ctx := ctx) hut h
  obtain ⟨e, c, r, hu⟩ := hj.exists'
  rw [hb, hu, stopUnderlyingsFromState_withJ] at ht
  exact ht.of_withJ

def stopPullState (s : ContractState) (strat : Address) (amount : Uint256) : ContractState :=
  let entered := {s with sender := s.thisAddress, msgValue := 0, returndata := []}
  let pulled := underlyingsFromState entered (strategyBorrowerValue s strat) s.thisAddress amount
  {pulled with sender := s.sender, thisAddress := s.thisAddress, msgValue := s.msgValue}

set_option maxHeartbeats 1000000 in
theorem stopPull_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {amount : Uint256} {s t : ContractState}
    (hI : StopInv strat tok aa s)
    (h : Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx amount) s = .success () t) :
    Jrnl (stopPullState s strat amount) t := by
  obtain ⟨u, hu, ht⟩ := selfCall_success.mp h
  have hj := stopGetFunds_success (ctx := ctx)
    (s := {s with sender := s.thisAddress, msgValue := 0, returndata := []})
    hI.base.this_ne_strat hI.base.strat_eq
    (by change s.thisAddress ≠ s.readAddrSlot tokenSlot; rw [hI.base.tok_eq]; exact hI.base.this_ne_tok) hu
  unfold stopPullState
  dsimp only
  generalize hX : underlyingsFromState
    {s with sender := s.thisAddress, msgValue := 0, returndata := []}
    (strategyBorrowerValue s strat) s.thisAddress amount = X
  change Jrnl (underlyingsFromState
    {s with sender := s.thisAddress, msgValue := 0, returndata := []}
    (strategyBorrowerValue s strat) s.thisAddress amount) u at hj
  rw [hX] at hj
  obtain ⟨e, c, r, huJ⟩ := hj.exists'
  rw [huJ] at ht
  subst t
  simp [Jrnl, withJ]

theorem keep_stopPull {strat tok aa : Address} {s : ContractState} (amount : Uint256)
    (hI : StopInv strat tok aa s) : AddrKeep s (stopPullState s strat amount) := by
  let entered := {s with sender := s.thisAddress, msgValue := (0 : Uint256), returndata := []}
  have hn : entered.thisAddress.toNat ≠ (entered.readAddrSlot tokenAddrSlot).toNat := by
    change s.thisAddress.toNat ≠ (s.readAddrSlot tokenSlot).toNat
    rw [hI.base.tok_eq]
    exact natne hI.base.this_ne_tok
  have hk := keep_underlyingsFrom entered (strategyBorrowerValue s strat) s.thisAddress amount hn
  refine ⟨rfl, rfl, ?_⟩
  intro k hkey
  exact hk.keys k hkey

theorem stopUnderlyingsFrom_contractSlot (s : ContractState) (src dst : Address)
    (amount : Uint256) (c n : Nat)
    (hnt : s.thisAddress.toNat ≠ (s.readAddrSlot tokenAddrSlot).toNat)
    (hca : c ≠ s.thisAddress.toNat) (hct : c ≠ (s.readAddrSlot tokenAddrSlot).toNat) :
    (underlyingsFromState s src dst amount).storageWords (.contractSlot c n) =
      s.storageWords (.contractSlot c n) := by
  unfold underlyingsFromState
  split
  · rfl
  · exact ClaimCore.exitHop_contractSlot_other s _ s.thisAddress _ hnt
      (erc20TransferFromState_ownWorld _ _ _ _) c hca hct n

theorem stopPull_pending {s : ContractState} {strat tok aa : Address} (amount : Uint256)
    (hI : StopInv strat tok aa s) :
    (stopPullState s strat amount).storageWords
      (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) =
    s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
  unfold stopPullState
  dsimp only
  apply stopUnderlyingsFrom_contractSlot
  · change s.thisAddress.toNat ≠ (s.readAddrSlot tokenSlot).toNat
    rw [hI.base.tok_eq]
    exact natne hI.base.this_ne_tok
  · exact natne hI.base.this_ne_strat.symm
  · change strat.toNat ≠ (s.readAddrSlot tokenSlot).toNat
    rw [hI.base.tok_eq]
    exact natne hI.base.tok_ne_strat.symm

theorem stopCashTailState_withJ (s : ContractState) e c r (strat tok : Address)
    (apr pendingFees gross : Uint256) :
    stopCashTailState (withJ s e c r) strat tok apr pendingFees gross =
      withJ (stopCashTailState s strat tok apr pendingFees gross) e c r := by
  unfold stopCashTailState stopCashSettlementState stopCashFundingState stopCashPayState
    stopCollectFullHopState
  rw [hopEffect_withJ (fun X e c r => by
    unfold stopCollectFullState
    simp only [withJ_readSlot, writeSlot_withJ, withJ_readAddrSlot, withJ_thisAddress]
    split
    · exact hopEffect_withJ (fun X e c r => erc20TransferFromState_withJ X e c r _ _ _) _ _ _ _ _
    · rfl)]
  simp only [stopTransferFeeState_withJ, stopPerfChargeState_withJ, stopCashAccountingState_withJ,
    stopCashFees_withJ, stopCashFinishState_withJ]

def stopPulledCashState (s : ContractState) (strat tok : Address)
    (apr pendingFees gross amount : Uint256) : ContractState :=
  stopCashTailState (stopPullState s strat amount) strat tok apr pendingFees gross

set_option maxHeartbeats 2000000 in
theorem stopS3_cash_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr pendingFees expected borrowed gross amount : Uint256}
    {s u t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hp : Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx
      (EVM.Uint256.add amount
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))) s = .success () u)
    (h : stopS3 ctx apr false strat pendingFees expected borrowed gross false amount
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 s = .success () t) :
    Jrnl (stopPulledCashState s strat tok apr pendingFees gross
      (EVM.Uint256.add amount
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)))) t := by
  have h4 := stopS3_pb0_success hI.base.pb0 h
  have h5 := stopS4_pull_success hp h4
  have hj := stopPull_success hI hp
  have hk := (keep_stopPull _ hI).of_jrnl hj
  have hf := stop_selfCall (stop_getFunds_frame ctx _) s () u hI hp
  have hc : stratTok u strat IdleCreditVault.idleCDO.slot = u.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk.this_eq]
    exact hC
  have hut : strat ≠ stratTok u strat IdleCreditVault.underlyingToken.slot := by
    rw [hf.1.tok2]
    exact hUT
  have hst : u.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat :=
    (hf.1.addr_eq _).trans hST
  have hpending : u.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) =
      s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    obtain ⟨e, c, r, hu⟩ := hj.exists'
    rw [hu, withJ_storageWords]
    exact stopPull_pending _ hI
  rw [← hpending] at h5
  have hout := stopS5_cash_success (href_of_keep href hk) hf.2 hst hc hut h5
  unfold stopPulledCashState
  generalize hX : stopPullState s strat
    (EVM.Uint256.add amount
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))) = X
  rw [hX] at hj
  obtain ⟨e, c, r, hu⟩ := hj.exists'
  rw [hu, stopCashTailState_withJ] at hout
  exact hout.of_withJ

end ParetoCreditVault.Audit.Verity.Source.Steps
