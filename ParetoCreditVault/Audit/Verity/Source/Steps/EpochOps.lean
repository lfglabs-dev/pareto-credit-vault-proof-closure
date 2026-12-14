import ParetoCreditVault.Audit.Verity.Source.Steps.DepositEntry

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo

/-!
Building blocks for the epoch `requestWithdraw` summary: explicit value functions for the
epoch helper views (`_trancheToUnderlyings`, `_calcInterestWithdrawRequest`,
`_totalWithdrawFees`, ...), the skim of donated assets and the tranche-burn tail
`_withdrawOps`.
-/
theorem checkNotAllowed_success {b : Bool} {s t : ContractState} {x : Unit}
    (h : IdleCDOEpochVariant._checkNotAllowed b s = .success x t) : b = false ∧ t = s := by
  unfold IdleCDOEpochVariant._checkNotAllowed at h
  cases b
  · simp only [Bool.false_eq_true, if_false] at h
    exact ⟨rfl, (pure_success.mp h).2.symm⟩
  · simp only [if_true] at h
    exact absurd h revertCustomError_not_success

theorem checkTranche_success {tr : Address} {s t : ContractState} {x : Unit}
    (h : IdleCDOEpochVariant._checkTranche tr s = .success x t) :
    (tr = s.readAddrSlot 214 ∨ tr = s.readAddrSlot 215) ∧ t = s := by
  unfold IdleCDOEpochVariant._checkTranche at h
  gaddrK a ha
  gaddrK b hb
  obtain ⟨hb', ht⟩ := checkNotAllowed_success h
  refine ⟨?_, ht⟩
  subst ha hb
  by_cases h1 : tr = s.readAddrSlot IdleCDOEpochVariant.AATranche.slot
  · exact Or.inl h1
  · right
    by_contra h2
    simp [h1] at hb'
    exact h2 hb'



abbrev keyringSlot : Nat := IdleCDOEpochVariant.keyring.slot
abbrev feeReceiverSlot : Nat := IdleCDOEpochVariant.feeReceiver.slot

theorem isWalletAllowed_true {user : Address} {s t : ContractState} {v : Bool}
    (hk : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.isWalletAllowed user s = .success v t) : v = true ∧ t = s := by
  unfold IdleCDOEpochVariant.isWalletAllowed at h
  gaddrK kr hkr
  have : kr = zeroAddress := hkr.trans hk
  subst this
  simp only [beq_self_eq_true, if_true] at h
  exact ⟨(pure_success.mp h).1.symm, (pure_success.mp h).2.symm⟩

theorem underlyingsToState_withJ (X : ContractState) e c r d n :
    underlyingsToState (withJ X e c r) d n = withJ (underlyingsToState X d n) e c r := by
  unfold underlyingsToState
  rw [hopEffect_withJ (f := fun w => erc20TransferState w d n) (fun X e c r => erc20TransferState_withJ X e c r d n) X e c r]
  simp only [withJ_readAddrSlot]
  split <;> rfl

/-- Post-state of `_skimDonatedAssets`: the vault's whole underlying balance goes to the fee receiver. -/
def skimState (s : ContractState) (tok : Address) : ContractState :=
  underlyingsToState s (s.readAddrSlot feeReceiverSlot)
    (s.storageWords (.scoped tok.toNat (.map 0 s.thisAddress)))

theorem skim_success {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {s t : ContractState} {x : Unit}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant._skimDonatedAssets ctx s = .success x t) : Jrnl (skimState s tok) t := by
  unfold IdleCDOEpochVariant._skimDonatedAssets at h
  gaddrK fr hfr
  gaddrK tk htk
  have e : tk = tok := htk.trans hw.tok_eq
  subst e
  peel bal sb hb
  obtain ⟨hbv, c1, r1, rfl⟩ := accounting_tokenBalance_value href hw.ne_tok hb
  have hx := transferUnderlyings_success (ctx := ctx) (s := withCallsRd s c1 r1) (dst := fr) (amount := bal)
    (fun e => hw.ne_tok (e.trans hw.tok_eq)) h
  have e2 : withCallsRd s c1 r1 = withJ s s.events c1 r1 := rfl
  rw [e2, underlyingsToState_withJ] at hx
  subst hfr hbv
  exact hx.of_withJ


abbrev epochDurationSlot : Nat := IdleCDOEpochVariant.epochDuration.slot
abbrev epochEndDateSlot : Nat := IdleCDOEpochVariant.epochEndDate.slot
abbrev bufferPeriodSlot : Nat := IdleCDOEpochVariant.bufferPeriod.slot
abbrev lastEpochAprSlot : Nat := IdleCDOEpochVariant.lastEpochApr.slot
abbrev instantWithdrawAprDeltaSlot : Nat := IdleCDOEpochVariant.instantWithdrawAprDelta.slot
abbrev pendingWithdrawFeesSlot : Nat := IdleCDOEpochVariant.pendingWithdrawFees.slot
abbrev disableInstantWithdrawSlot : Nat := IdleCDOEpochVariant.disableInstantWithdraw.slot
abbrev isProgrammableBorrowerSlot : Nat := IdleCDOEpochVariant.isProgrammableBorrower.slot
abbrev allowAAWithdrawRequestSlot : Nat := IdleCDOEpochVariant.allowAAWithdrawRequest.slot
abbrev adjustmentSlot : Nat := IdleCDOEpochVariant.interestForOverUnderPerformance.slot
abbrev expectedEpochInterestSlot : Nat := IdleCDOEpochVariant.expectedEpochInterest.slot

/-- `_lastSavedNAV`. -/
private def epochLastSavedNAVValue (s : ContractState) (tr : Address) : Uint256 :=
  if tr = s.readAddrSlot IdleCDOCreditVault.AATranche.slot then s.readSlot lastNAVAASlot
  else s.readSlot lastNAVBBSlot

private theorem epochLastSavedNAV_value {tr : Address} {s t : ContractState} {v : Uint256}
    (h : IdleCDOEpochVariant._lastSavedNAV tr s = .success v t) :
    v = epochLastSavedNAVValue s tr ∧ t = s := by
  unfold IdleCDOEpochVariant._lastSavedNAV at h
  gaddrK a ha
  unfold epochLastSavedNAVValue
  by_cases hA : tr = a
  · simp only [beq_iff_eq, hA, if_true] at h
    ggetK n hn
    obtain ⟨hv, ht⟩ := pure_success.mp h
    subst hv
    refine ⟨?_, ht.symm⟩
    rw [if_pos (show tr = s.readAddrSlot IdleCDOCreditVault.AATranche.slot from hA.trans ha)]
    exact hn
  · simp only [beq_iff_eq, hA, if_false] at h
    ggetK n hn
    obtain ⟨hv, ht⟩ := pure_success.mp h
    subst hv
    refine ⟨?_, ht.symm⟩
    rw [if_neg (show ¬ tr = s.readAddrSlot IdleCDOCreditVault.AATranche.slot from fun e => hA (e.trans ha.symm))]
    exact hn

/-- `_trancheToUnderlyings`: exact pro-rata share of `_lastSavedNAV` (`0` when `amount == 0`). -/
def trancheToUnderlyingsValue (s : ContractState) (amount : Uint256) (tr : Address) : Uint256 :=
  if amount == 0 then 0
  else EVM.Uint256.div (EVM.Uint256.mul amount (lastSavedNAVValue s tr)) (supplyAt s tr)

theorem trancheToUnderlyings_value {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (h : IdleCDOEpochVariant._trancheToUnderlyings amount tr s = .success v t) :
    v = trancheToUnderlyingsValue s amount tr ∧ Frame s t := by
  unfold IdleCDOEpochVariant._trancheToUnderlyings at h
  by_cases hz : (amount == 0) = true
  · rw [if_pos hz] at h
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    refine ⟨?_, s.calls, s.returndata, rfl⟩
    unfold trancheToUnderlyingsValue
    rw [if_pos hz]
  · rw [if_neg hz] at h
    simp only [pure_bind_c] at h
    peel nav s1 hnav
    obtain ⟨hnavv, rfl⟩ := epochLastSavedNAV_value hnav
    peel sup s2 hsup
    obtain ⟨hsupv, c1, r1, rfl⟩ := trancheSupply_inv hsup
    astepE pr hpr
    astepE q hq
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    refine ⟨?_, c1, r1, rfl⟩
    unfold trancheToUnderlyingsValue
    rw [if_neg hz]
    subst hq hpr hnavv hsupv
    simp [epochLastSavedNAVValue, lastSavedNAVValue]

/-- `_isInstantWithdrawEnabled`. -/
def instantEnabledValue (s : ContractState) : Bool :=
  (s.readSlot disableInstantWithdrawSlot == 0 && s.readSlot isProgrammableBorrowerSlot == 0)

theorem isInstantWithdrawEnabled_value {s t : ContractState} {v : Bool}
    (h : IdleCDOEpochVariant._isInstantWithdrawEnabled s = .success v t) :
    v = instantEnabledValue s ∧ t = s := by
  unfold IdleCDOEpochVariant._isInstantWithdrawEnabled at h
  gget a ha
  gget b hb
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  subst ha hb
  exact ⟨rfl, rfl⟩


abbrev trancheAPRSplitRatioSlot' : Nat := IdleCDOEpochVariant.trancheAPRSplitRatio.slot
abbrev feeSlot' : Nat := IdleCDOEpochVariant.fee.slot

/-- `_calcTrancheInterestShare`: the tranche's share of a total interest. -/
def trancheInterestShareValue (s : ContractState) (total : Uint256) (tr : Address) : Uint256 :=
  EVM.Uint256.div (EVM.Uint256.mul total
    (if tr = s.readAddrSlot IdleCDOCreditVault.AATranche.slot then s.readSlot trancheAPRSplitRatioSlot'
     else EVM.Uint256.sub IdleCDOCreditVault.FULL_ALLOC (s.readSlot trancheAPRSplitRatioSlot')))
    IdleCDOCreditVault.FULL_ALLOC

theorem calcTrancheInterestShare_value {total : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (h : IdleCDOEpochVariant._calcTrancheInterestShare total tr s = .success v t) :
    v = trancheInterestShareValue s total tr ∧ t = s := by
  unfold IdleCDOEpochVariant._calcTrancheInterestShare at h
  ggetK ratio hratio
  gaddrK a hadr
  unfold trancheInterestShareValue
  by_cases hA : tr = a
  · have hAA : tr = s.readAddrSlot IdleCDOCreditVault.AATranche.slot := hA.trans hadr
    simp only [beq_iff_eq, hA, if_true, pure_bind_c] at h
    astepE p hp
    astepE q hq
    obtain ⟨hv, ht⟩ := pure_success.mp h
    subst hv
    refine ⟨?_, ht.symm⟩
    rw [if_pos hAA]
    subst hq hp hratio; rfl
  · have hAA : ¬ tr = s.readAddrSlot IdleCDOCreditVault.AATranche.slot := fun e => hA (e.trans hadr.symm)
    simp only [beq_iff_eq, hA, if_false, pure_bind_c] at h
    astepE bb hbb
    astepE p hp
    astepE q hq
    obtain ⟨hv, ht⟩ := pure_success.mp h
    subst hv
    refine ⟨?_, ht.symm⟩
    rw [if_neg hAA]
    subst hq hp hbb hratio; rfl

/-- `_calcInterestWithApr`: linear interest of `amount` at `apr` percent over the epoch. -/
def calcInterestWithAprValue (s : ContractState) (amount apr : Uint256) : Uint256 :=
  EVM.Uint256.div
    (EVM.Uint256.mul (EVM.Uint256.mul amount (EVM.Uint256.div apr 100)) (s.readSlot epochDurationSlot))
    (EVM.Uint256.mul 31536000 IdleCDOCreditVault.ONE_TRANCHE_TOKEN)

theorem calcInterestWithApr_value {amount apr : Uint256} {s t : ContractState} {v : Uint256}
    (h : IdleCDOEpochVariant._calcInterestWithApr amount apr s = .success v t) :
    v = calcInterestWithAprValue s amount apr ∧ t = s := by
  unfold IdleCDOEpochVariant._calcInterestWithApr at h
  astepE a hax
  astepE p1 hp1
  ggetK ed hed
  astepE p2 hp2
  astepE dn hdn
  astepE r hr
  obtain ⟨hv, ht⟩ := pure_success.mp h
  subst hv
  refine ⟨?_, ht.symm⟩
  subst hr hdn hp2 hed hp1 hax; rfl

/-- `_withdrawRequestManagementFeeDuration`: epoch length plus the remaining buffer. -/
def withdrawFeeDurationValue (s : ContractState) : Uint256 :=
  if s.blockTimestamp < EVM.Uint256.add (s.readSlot epochEndDateSlot) (s.readSlot bufferPeriodSlot) then
    EVM.Uint256.add (s.readSlot epochDurationSlot)
      (EVM.Uint256.sub (EVM.Uint256.add (s.readSlot epochEndDateSlot) (s.readSlot bufferPeriodSlot))
        s.blockTimestamp)
  else s.readSlot epochDurationSlot

theorem withdrawRequestManagementFeeDuration_value {s t : ContractState} {v : Uint256}
    (h : IdleCDOEpochVariant._withdrawRequestManagementFeeDuration s = .success v t) :
    v = withdrawFeeDurationValue s ∧ t = s := by
  unfold IdleCDOEpochVariant._withdrawRequestManagementFeeDuration at h
  request_run
  all_goals (refine ⟨?_, rfl⟩; simp_all [withdrawFeeDurationValue, epochEndDateSlot, bufferPeriodSlot, epochDurationSlot])


/-- `_performanceFee(interest, managementFees)`: the fee on the interest in excess of the
management fees, zero when the management fees cover the interest. -/
def performanceFeeValue (s : ContractState) (interest mgmt : Uint256) : Uint256 :=
  if mgmt < interest then
    EVM.Uint256.div (EVM.Uint256.mul (EVM.Uint256.sub interest mgmt) (s.readSlot feeSlot'))
      IdleCDOCreditVault.FULL_ALLOC
  else 0

@[simp] theorem performanceFeeValue_withCallsRd (s : ContractState) (c r) (interest mgmt : Uint256) :
    performanceFeeValue (withCallsRd s c r) interest mgmt = performanceFeeValue s interest mgmt := rfl

theorem performanceFee_value {interest mgmt : Uint256} {s t : ContractState} {v : Uint256}
    (h : IdleCDOEpochVariant._performanceFee interest mgmt s = .success v t) :
    v = performanceFeeValue s interest mgmt ∧ t = s := by
  unfold IdleCDOEpochVariant._performanceFee at h
  unfold performanceFeeValue
  by_cases hc : mgmt < interest
  · rw [if_pos hc] at h ⊢
    astepE d hd
    ggetK f hf
    astepE p hp
    astepE q hq
    obtain ⟨hv, ht⟩ := pure_success.mp h
    subst hv hq hp hf hd
    exact ⟨rfl, ht.symm⟩
  · rw [if_neg hc] at h ⊢
    obtain ⟨hv, ht⟩ := pure_success.mp h
    exact ⟨hv.symm, ht.symm⟩

/-- `_totalWithdrawFees`: management fee, or management fee plus performance fee on remaining interest. -/
def totalWithdrawFeesValue (s : ContractState) (principal interest : Uint256) : Uint256 :=
  let mgmt := managementFeeValue s principal (withdrawFeeDurationValue s)
  if mgmt >= interest then
    mgmt
  else
    let rem := EVM.Uint256.sub interest mgmt
    let perf := EVM.Uint256.div (EVM.Uint256.mul rem (s.readSlot feeSlot')) IdleCDOCreditVault.FULL_ALLOC
    EVM.Uint256.add mgmt perf

theorem totalWithdrawFees_value {principal interest : Uint256} {s t : ContractState} {v : Uint256}
    (h : IdleCDOEpochVariant._totalWithdrawFees principal interest s = .success v t) :
    v = totalWithdrawFeesValue s principal interest ∧ Frame s t := by
  unfold IdleCDOEpochVariant._totalWithdrawFees at h
  peel d s1 hd
  obtain ⟨hdv, hh1⟩ := withdrawRequestManagementFeeDuration_value hd
  obtain rfl := hh1.symm
  peel m s2 hm
  obtain ⟨hmv, c1, r1, rfl⟩ := calculateManagementFee_value _ _ hm
  subst hdv hmv
  peel perf sperf hperf
  obtain ⟨hperfv, rfl⟩ := performanceFee_value hperf
  astepE tot htot
  obtain ⟨hv, rfl⟩ := pure_success.mp h
  refine ⟨?_, c1, r1, rfl⟩
  subst hv htot hperfv
  unfold totalWithdrawFeesValue performanceFeeValue
  dsimp only
  by_cases hc : managementFeeValue s principal (withdrawFeeDurationValue s) >= interest
  · have hlt : ¬ managementFeeValue s principal (withdrawFeeDurationValue s) < interest :=
      Nat.not_lt.mpr hc
    rw [if_pos hc, if_neg hlt]
    exact Core.Uint256.add_zero _
  · have hlt : managementFeeValue s principal (withdrawFeeDurationValue s) < interest :=
      Nat.lt_of_not_le hc
    rw [if_neg hc, if_pos hlt]
    rfl

/-- Reading a plain-slot view of `callee` through a bound view hop. -/
theorem viewHop_read {α : Type} {callee : Address} {body : Contract α} {f : ContractState → α}
    {s s' : ContractState} {v : α}
    (hbody : ∀ u, body u = .success (f u) u) (hne : s.thisAddress ≠ callee)
    (h : Contract.hopCallView callee body s = .success v s') :
    v = f (s.enterHop s.thisAddress callee) ∧ Jrnl s s' := by
  obtain ⟨t, ht, rfl⟩ := (hopCallView_success hne).mp h
  rw [hbody] at ht
  cases ht
  exact ⟨rfl, rfl⟩


open ParetoCreditVault.Audit.Verity.Source.ClaimCore in
/-- A tranche holder's balance, seen from the executing CDO. -/
def trancheBalanceValue (s : ContractState) (tr user : Address) : Uint256 :=
  s.storageWords (.scoped tr.toNat (.map 0 user))

theorem userTrancheBal_value {tr user : Address} {s t : ContractState} {v : Uint256}
    (hne : s.thisAddress ≠ tr)
    (h : IdleCDOEpochVariant._userTrancheBal user tr s = .success v t) :
    v = trancheBalanceValue s tr user ∧ Jrnl s t := by
  unfold IdleCDOEpochVariant._userTrancheBal at h
  peel bal s1 hb
  obtain ⟨hbv, hj⟩ := viewHop_read (f := fun u => u.readMap 0 user) (fun u => rfl) hne hb
  obtain ⟨hv, ht⟩ := pure_success.mp h
  subst hv
  refine ⟨?_, ?_⟩
  · rw [hbv]
    exact ClaimCore.enterHop_plainNonSlot (s := s) (A := s.thisAddress) (B := tr) (StorageKey.map 0 user) rfl
  · obtain rfl := ht
    exact hj


abbrev lastAprSlot : Nat := Strategy.IdleCreditVault.lastApr.slot
abbrev unscaledAprSlot : Nat := Strategy.IdleCreditVault.unscaledApr.slot

/-- The strategy's stored APR, seen from the CDO. -/
def strategyAprValue (s : ContractState) (strat : Address) : Uint256 :=
  s.storageWords (.contractSlot strat.toNat lastAprSlot)

/-- The strategy's stored unscaled APR, seen from the CDO. -/
def strategyUnscaledAprValue (s : ContractState) (strat : Address) : Uint256 :=
  s.storageWords (.contractSlot strat.toNat unscaledAprSlot)

theorem getStrategyApr_value {strat : Address} {s t : ContractState} {v : Uint256}
    (hne : s.thisAddress ≠ strat) (hst : s.readAddrSlot IdleCDOEpochVariant.strategy.slot = strat)
    (h : IdleCDOEpochVariant._getStrategyApr s = .success v t) :
    v = strategyAprValue s strat ∧ Jrnl s t := by
  unfold IdleCDOEpochVariant._getStrategyApr at h
  gaddrK st hstr
  rw [hst] at hstr
  subst hstr
  peel a s1 hb0
  obtain ⟨hv, ht⟩ := pure_success.mp h
  subst hv
  clear h
  have h := hb0
  unfold IdleCDOEpochVariant._strategyGetApr at h
  peel a2 s2 hb
  obtain ⟨hbv, hj⟩ := viewHop_read (f := fun u => u.readSlot lastAprSlot) (fun u => rfl) hne hb
  obtain ⟨hv2, ht2⟩ := pure_success.mp h
  subst hv2
  refine ⟨?_, ?_⟩
  · rw [hbv]
    exact ClaimCore.enterHop_slot (s := s) (A := s.thisAddress) (B := st) lastAprSlot
  · obtain rfl := ht
    obtain rfl := ht2
    exact hj

theorem strategyUnscaledApr_value {strat : Address} {s t : ContractState} {v : Uint256}
    (hne : s.thisAddress ≠ strat)
    (h : IdleCDOEpochVariant._strategyUnscaledApr strat s = .success v t) :
    v = strategyUnscaledAprValue s strat ∧ Jrnl s t := by
  unfold IdleCDOEpochVariant._strategyUnscaledApr at h
  peel a s1 hb
  obtain ⟨hbv, hj⟩ := viewHop_read (f := fun u => u.readSlot unscaledAprSlot) (fun u => rfl) hne hb
  obtain ⟨hv, ht⟩ := pure_success.mp h
  subst hv
  refine ⟨?_, ?_⟩
  · rw [hbv]
    exact ClaimCore.enterHop_slot (s := s) (A := s.thisAddress) (B := strat) unscaledAprSlot
  · obtain rfl := ht
    exact hj

theorem getUnscaledApr_value {strat : Address} {s t : ContractState} {v : Uint256}
    (hne : s.thisAddress ≠ strat)
    (h : IdleCDOEpochVariant._getUnscaledApr strat s = .success v t) :
    v = strategyUnscaledAprValue s strat ∧ Jrnl s t := by
  unfold IdleCDOEpochVariant._getUnscaledApr at h
  peel a s1 h1
  obtain ⟨hv, hj⟩ := strategyUnscaledApr_value hne h1
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  exact ⟨hv, hj⟩


@[simp] theorem trancheToUnderlyingsValue_withJ (X : ContractState) e c r a tr :
    trancheToUnderlyingsValue (withJ X e c r) a tr = trancheToUnderlyingsValue X a tr := rfl
@[simp] theorem instantEnabledValue_withJ (X : ContractState) e c r :
    instantEnabledValue (withJ X e c r) = instantEnabledValue X := rfl
@[simp] theorem lastSavedNAVValue_withJ (X : ContractState) e c r tr :
    lastSavedNAVValue (withJ X e c r) tr = lastSavedNAVValue X tr := rfl
@[simp] theorem trancheInterestShareValue_withJ (X : ContractState) e c r a tr :
    trancheInterestShareValue (withJ X e c r) a tr = trancheInterestShareValue X a tr := rfl
@[simp] theorem calcInterestWithAprValue_withJ (X : ContractState) e c r a b :
    calcInterestWithAprValue (withJ X e c r) a b = calcInterestWithAprValue X a b := rfl
@[simp] theorem withdrawFeeDurationValue_withJ (X : ContractState) e c r :
    withdrawFeeDurationValue (withJ X e c r) = withdrawFeeDurationValue X := rfl
@[simp] theorem performanceFeeValue_withJ (X : ContractState) e c r a b :
    performanceFeeValue (withJ X e c r) a b = performanceFeeValue X a b := rfl
@[simp] theorem totalWithdrawFeesValue_withJ (X : ContractState) e c r a b :
    totalWithdrawFeesValue (withJ X e c r) a b = totalWithdrawFeesValue X a b := rfl
@[simp] theorem trancheBalanceValue_withJ (X : ContractState) e c r a b :
    trancheBalanceValue (withJ X e c r) a b = trancheBalanceValue X a b := rfl
@[simp] theorem strategyAprValue_withJ (X : ContractState) e c r a :
    strategyAprValue (withJ X e c r) a = strategyAprValue X a := rfl
@[simp] theorem strategyUnscaledAprValue_withJ (X : ContractState) e c r a :
    strategyUnscaledAprValue (withJ X e c r) a = strategyUnscaledAprValue X a := rfl

theorem frame_jrnl {s t : ContractState} (h : ∃ c r, t = withCallsRd s c r) : Jrnl s t := by
  obtain ⟨c, r, rfl⟩ := h; rfl

theorem frame_withJ {s t : ContractState} (h : ∃ c r, t = withCallsRd s c r) :
    ∃ c r, t = withJ s s.events c r := by
  obtain ⟨c, r, rfl⟩ := h; exact ⟨c, r, rfl⟩

theorem calcInterest_value {strat : Address} {amount : Uint256} {s t : ContractState} {v : Uint256}
    (hne : s.thisAddress ≠ strat) (hst : s.readAddrSlot IdleCDOEpochVariant.strategy.slot = strat)
    (h : IdleCDOEpochVariant._calcInterest amount s = .success v t) :
    v = calcInterestWithAprValue s amount (strategyAprValue s strat) ∧ Jrnl s t := by
  unfold IdleCDOEpochVariant._calcInterest at h
  peel apr s1 hapr
  obtain ⟨hv, hj⟩ := getStrategyApr_value hne hst hapr
  obtain ⟨e, c, r, rfl⟩ := hj.exists'
  peel q s2 hq
  obtain ⟨hqv, hqt⟩ := calcInterestWithApr_value hq
  obtain ⟨hv2, ht⟩ := pure_success.mp h
  subst hv2 hqt
  refine ⟨?_, ?_⟩
  · rw [hqv, hv]; rfl
  · rw [← ht]; exact jrnl_withJ _ _ _ _


/-- `_availableInterest`: gross interest adjusted by `interestForOverUnderPerformance`, clamped at `0`. -/
def availableInterestValue (s : ContractState) (grossInterest : Uint256) : Uint256 :=
  let adj := toInt256 (s.readSlot adjustmentSlot)
  let adjusted := Core.Int256.add (toInt256 grossInterest) adj
  if adjusted > toInt256 0 then toUint256 adjusted else 0

@[simp] theorem availableInterestValue_withJ (X : ContractState) e c r g :
    availableInterestValue (withJ X e c r) g = availableInterestValue X g := rfl

theorem availableInterest_value {grossInterest : Uint256} {s t : ContractState} {v : Uint256}
    (h : IdleCDOEpochVariant._availableInterest grossInterest s = .success v t) :
    v = availableInterestValue s grossInterest ∧ t = s := by
  unfold IdleCDOEpochVariant._availableInterest at h
  peel adjw s1 h1
  obtain ⟨hadjw, hs1⟩ := getStorage_inv h1
  subst s1
  peel adj s1b h1b
  obtain ⟨hadj, hs1b⟩ := pure_success.mp h1b
  subst s1b
  peel ad s2 had
  obtain ⟨hadval, hs2⟩ := addI_success.mp had
  subst s2
  have hadEq := accounting_addI_value hadval
  unfold availableInterestValue
  dsimp only
  subst hadj hadjw
  rw [hadEq] at h
  by_cases hc : Core.Int256.add (toInt256 grossInterest)
      (toInt256 (s.readSlot adjustmentSlot)) > toInt256 0
  · have hc' : Core.Int256.add (toInt256 grossInterest)
        (Core.Int256.ofUint256 (s.readSlot IdleCDOEpochVariant.interestForOverUnderPerformance.slot)) > toInt256 0 := hc
    rw [if_pos hc'] at h
    rw [if_pos hc]
    obtain ⟨hv, ht⟩ := pure_success.mp h
    exact ⟨hv.symm, ht.symm⟩
  · have hc' : ¬ Core.Int256.add (toInt256 grossInterest)
        (Core.Int256.ofUint256 (s.readSlot IdleCDOEpochVariant.interestForOverUnderPerformance.slot)) > toInt256 0 := hc
    rw [if_neg hc'] at h
    rw [if_neg hc]
    obtain ⟨hv, ht⟩ := pure_success.mp h
    exact ⟨hv.symm, ht.symm⟩

/-- The pro-rata interest (`_interest`) of `_calcInterestWithdrawRequest`. -/
def withdrawInterestValue (s : ContractState) (strat : Address) (amount : Uint256) (tr : Address) : Uint256 :=
  if s.readSlot epochDurationSlot == 0 || strategyUnscaledAprValue s strat == 0 then 0
  else
    let dur := s.readSlot epochDurationSlot
    let period := EVM.Uint256.add dur (s.readSlot bufferPeriodSlot)
    let vaultInterest := calcInterestWithAprValue s (managedValue s strat) (strategyAprValue s strat)
    let grossVault := EVM.Uint256.div (EVM.Uint256.mul vaultInterest dur) period
    let availVault := availableInterestValue s grossVault
    let trancheInterest := trancheInterestShareValue s availVault tr
    if lastSavedNAVValue s tr == 0 then 0
    else EVM.Uint256.div (EVM.Uint256.mul amount trancheInterest) (lastSavedNAVValue s tr)

/-- The signed split-ratio adjustment (`_diff`) of `_calcInterestWithdrawRequest`. -/
def withdrawInterestDiff (s : ContractState) (strat : Address) (amount : Uint256) (tr : Address) : Int256 :=
  if s.readSlot epochDurationSlot == 0 || strategyUnscaledAprValue s strat == 0 then toInt256 0
  else
    let dur := s.readSlot epochDurationSlot
    let period := EVM.Uint256.add dur (s.readSlot bufferPeriodSlot)
    let amountInterest := calcInterestWithAprValue s amount (strategyAprValue s strat)
    Core.Int256.sub (toInt256 (EVM.Uint256.div (EVM.Uint256.mul amountInterest dur) period))
      (toInt256 (withdrawInterestValue s strat amount tr))

@[simp] theorem managedValue_withJ' (X : ContractState) e c r a : managedValue (withJ X e c r) a = managedValue X a := rfl
@[simp] theorem withdrawInterestValue_withJ (X : ContractState) e c r a b tr :
    withdrawInterestValue (withJ X e c r) a b tr = withdrawInterestValue X a b tr := rfl
@[simp] theorem withdrawInterestDiff_withJ (X : ContractState) e c r a b tr :
    withdrawInterestDiff (withJ X e c r) a b tr = withdrawInterestDiff X a b tr := rfl

theorem calcInterestWithdrawRequest_value {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256 × Int256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant._calcInterestWithdrawRequest ctx amount tr s = .success v t) :
    v = (withdrawInterestValue s strat amount tr, withdrawInterestDiff s strat amount tr) ∧ Jrnl s t := by
  unfold IdleCDOEpochVariant._calcInterestWithdrawRequest at h
  ggetK dur hdur
  by_cases hz : (dur == 0) = true
  · rw [if_pos hz] at h
    obtain ⟨hv, ht⟩ := pure_success.mp h
    subst hv
    refine ⟨?_, by rw [← ht]; exact Jrnl.refl _⟩
    subst hdur
    simp only [withdrawInterestValue, withdrawInterestDiff, hz, Bool.true_or, if_true]
  · rw [if_neg hz] at h
    gaddrK st hst
    have hst' : st = strat := hst.trans hw.strat_eq
    peel unscaled s0 hunsc
    rw [hst'] at hunsc
    obtain ⟨hunscv, hunscj⟩ := getUnscaledApr_value hw.ne_strat hunsc
    obtain ⟨e0, c0, r0, rfl⟩ := hunscj.exists'
    by_cases hu0 : (unscaled == 0) = true
    · rw [if_pos hu0] at h
      obtain ⟨hv, ht⟩ := pure_success.mp h
      subst hv
      refine ⟨?_, by rw [← ht]; exact jrnl_withJ _ _ _ _⟩
      have hu0' : (strategyUnscaledAprValue s strat == 0) = true := by
        simpa [hunscv, strategyUnscaledAprValue_withJ] using hu0
      simp only [withdrawInterestValue, withdrawInterestDiff, hu0', Bool.or_true, if_true]
    · rw [if_neg hu0] at h
      simp only [pure_bind_c] at h
      ggetK buf hbuf
      astepE per hper
      peel mv s1 hmv
      obtain ⟨hmvv, hf⟩ := managedContractValue_value (s := withJ s e0 c0 r0) href hw.ne_strat hw.strat_ne_tok hw.stratTok_eq hmv
      obtain ⟨c1, r1, hs1⟩ := hf
      subst s1
      peel vi s2 hvi
      obtain ⟨hviv, hj2⟩ := calcInterest_value (strat := strat) (by exact hw.ne_strat) (by exact hw.strat_eq) hvi
      obtain ⟨e2, c2, r2, rfl⟩ := hj2.of_withJ.exists'
      astepE sv hsv
      astepE tot htot
      peel av s2b hav
      obtain ⟨havv, rfl⟩ := availableInterest_value hav
      peel tt s3 htt
      obtain ⟨httv, htth⟩ := calcTrancheInterestShare_value htt
      obtain rfl := htth
      peel nav s4 hnav
      obtain ⟨hnavv, hnavt⟩ := lastSavedNAV_value hnav
      obtain rfl := hnavt
      simp only [calcInterestWithAprValue_withJ, strategyAprValue_withJ, availableInterestValue_withJ,
        trancheInterestShareValue_withJ, lastSavedNAVValue_withJ, strategyUnscaledAprValue_withJ] at hviv havv httv hnavv hunscv
      subst hmvv hviv hsv hper htot havv httv hnavv
      subst hdur hbuf
      have hu0' : (strategyUnscaledAprValue s strat == 0) = false := by
        simpa [hunscv] using hu0
      by_cases hb0 : (lastSavedNAVValue s tr == 0) = true
      · rw [if_pos hb0] at h
        peel ai s5 hai
        obtain ⟨haiv, hj5⟩ := calcInterest_value (strat := strat) (by exact hw.ne_strat) (by exact hw.strat_eq) hai
        obtain ⟨e3, c3, r3, rfl⟩ := hj5.of_withJ.exists'
        astepE sa hsa
        astepE iws hiws
        astepE df hdf
        obtain ⟨hv, ht⟩ := pure_success.mp h
        subst hv
        refine ⟨?_, by rw [← ht]; exact jrnl_withJ _ _ _ _⟩
        simp only [calcInterestWithAprValue_withJ, strategyAprValue_withJ] at haiv
        subst hdf hiws hsa haiv
        simp only [withdrawInterestValue, withdrawInterestDiff, hz, hu0', Bool.or_self, hb0,
          if_true, Bool.false_eq_true, if_false]; rfl
      · rw [if_neg hb0] at h
        astepE pr hpr
        astepE ii hii
        peel ai s5 hai
        obtain ⟨haiv, hj5⟩ := calcInterest_value (strat := strat) (by exact hw.ne_strat) (by exact hw.strat_eq) hai
        obtain ⟨e3, c3, r3, rfl⟩ := hj5.of_withJ.exists'
        astepE sa hsa
        astepE iws hiws
        astepE df hdf
        obtain ⟨hv, ht⟩ := pure_success.mp h
        subst hv
        refine ⟨?_, by rw [← ht]; exact jrnl_withJ _ _ _ _⟩
        simp only [calcInterestWithAprValue_withJ, strategyAprValue_withJ] at haiv
        subst hdf hiws hsa haiv hii hpr
        simp only [withdrawInterestValue, withdrawInterestDiff, hz, hu0', Bool.or_self, hb0,
          Bool.false_eq_true, if_false]; rfl


/-- Post-state of `_trancheBurn` plus the saved-NAV decrement of `_withdrawOps`. -/
def burnSharesState (s : ContractState) (tr user : Address) (amount und : Uint256) : ContractState :=
  let s1 := hopEffect s tr (fun w => erc20Burn w user amount)
  if tr == s.readAddrSlot IdleCDOCreditVault.AATranche.slot then
    s1.writeSlot lastNAVAASlot (EVM.Uint256.sub (s.readSlot lastNAVAASlot) und)
  else s1.writeSlot lastNAVBBSlot (EVM.Uint256.sub (s.readSlot lastNAVBBSlot) und)

theorem burnSharesState_withJ (X : ContractState) e c r tr user amount und :
    burnSharesState (withJ X e c r) tr user amount und = withJ (burnSharesState X tr user amount und) e c r := by
  unfold burnSharesState
  rw [hopEffect_withJ (f := fun w => erc20Burn w user amount) (fun X e c r => erc20Burn_withJ X e c r user amount) X e c r tr]
  simp only [withJ_readAddrSlot, withJ_readSlot]
  split <;> rfl

/-- Post-state of `_withdrawOps`: burn, decrement the saved NAV, refresh the APR split. -/
def withdrawOpsState (s : ContractState) (tr : Address) (amount und : Uint256) : ContractState :=
  let s1 := burnSharesState s tr s.sender amount und
  updateSplitState s1 (aaRatioInstant s1)

theorem withdrawOps_success {ctx : Contracts.ExecutableCallContext}
    {tr : Address} {amount und : Uint256} {s t : ContractState} {x : Unit}
    (hne : s.thisAddress ≠ tr)
    (h : IdleCDOEpochVariant._withdrawOps ctx amount und tr s = .success x t) :
    Jrnl (withdrawOpsState s tr amount und) t := by
  unfold IdleCDOEpochVariant._withdrawOps at h
  peel snd s0 hsnd
  obtain ⟨rfl, hs0⟩ := msgSender_inv hsnd
  obtain rfl := hs0.symm
  peel _y s1 hm
  unfold IdleCDOEpochVariant._trancheBurn at hm
  have hJ := hopCall_effect hne (fun u t w hb => (tranche_burn_success hb)) hm
  obtain ⟨e1, c1, r1, rfl⟩ := hJ.exists'
  clear hm hJ
  peel aa s2 haa
  obtain ⟨haa', hs2⟩ := getStorageAddr_inv haa
  obtain rfl := hs2.symm
  have hOW := erc20Burn_ownWorld (s.enterHop s.thisAddress tr) s.sender amount
  have hne' : s.thisAddress.toNat ≠ tr.toNat := fun e => hne (Verity.Core.Address.toNat_injective _ _ e)
  have hra := hopEffect_readAddrSlot (f := fun w => erc20Burn w s.sender amount) hne' hOW IdleCDOEpochVariant.AATranche.slot
  have hrs22 := hopEffect_readSlot (f := fun w => erc20Burn w s.sender amount) hne' hOW IdleCDOEpochVariant.lastNAVAA.slot
  have hrs23 := hopEffect_readSlot (f := fun w => erc20Burn w s.sender amount) hne' hOW IdleCDOEpochVariant.lastNAVBB.slot
  simp only [withJ_readAddrSlot] at haa'
  rw [hra] at haa'
  subst haa'
  unfold withdrawOpsState burnSharesState
  by_cases hA : (tr == s.readAddrSlot IdleCDOEpochVariant.AATranche.slot) = true
  · have hA' : (tr == s.readAddrSlot IdleCDOCreditVault.AATranche.slot) = true := hA
    rw [if_pos hA] at h
    rw [if_pos hA']
    gget nv hnv
    astepE nx hnx
    peel _w s2b hst
    obtain rfl := setStorage_inv hst
    subst hnv hnx
    peel ratio s3 hratio
    obtain ⟨hratv, c5, r5, rfl⟩ := getAARatio_instant_value hratio
    have hJ3 := updateSplitRatio_success h
    subst hratv
    simp only [withCallsRd_withJ, updateSplitState_withJ, writeSlot_withJ, withJ_readSlot, aaRatioInstant_withJ,
      hrs22] at hJ3
    exact hJ3.of_withJ
  · have hA' : ¬ (tr == s.readAddrSlot IdleCDOCreditVault.AATranche.slot) = true := hA
    rw [if_neg hA] at h
    rw [if_neg hA']
    gget nv hnv
    astepE nx hnx
    peel _w s2b hst
    obtain rfl := setStorage_inv hst
    subst hnv hnx
    peel ratio s3 hratio
    obtain ⟨hratv, c5, r5, rfl⟩ := getAARatio_instant_value hratio
    have hJ3 := updateSplitRatio_success h
    subst hratv
    simp only [withCallsRd_withJ, updateSplitState_withJ, writeSlot_withJ, withJ_readSlot, aaRatioInstant_withJ,
      hrs23] at hJ3
    exact hJ3.of_withJ

end ParetoCreditVault.Audit.Verity.Source.Steps
