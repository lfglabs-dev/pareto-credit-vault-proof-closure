import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Mint
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

theorem lossLinkedWord_success {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {name : String} {fld : StorageSlot Uint256}
    {inst : Contracts.ExternalResult Uint256} {sid : Nat} {s t : ContractState} {v : Uint256}
    (hinst : ∀ w : Uint256, inst.fromWords [w] = w)
    (h : @Contracts.externalStaticCallContractWordsTo Uint256 inst name cdo [].flatten ctx.adversary 1 sid s = .success v t)
    (href : RefinesPareto ctx cdo strat tok)
    (hl : Links.paretoLinks cdo strat tok name cdo = some (Links.wordFieldLink fld))
    (hne : s.thisAddress ≠ cdo) :
    v = s.storageWords (.contractSlot cdo.toNat fld.slot) ∧ Frame s t :=
  ⟨request_linkedWord_read href hinst hl hne h, staticCall_frame _ _ _ _ _ _ _ _ _ h⟩

set_option maxHeartbeats 1000000 in
theorem lossActiveMint_value {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ cdo)
    (hC : s.readAddrSlot IdleCreditVault.idleCDO.slot = cdo)
    (hM : s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.isInterestMinted.slot) ≠ 0)
    (h : IdleCreditVault._lossActiveBasis ctx cdo s = .success v t) :
    v = EVM.Uint256.add (s.readMap IdleCreditVault._balances.slot cdo)
      (s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.expectedEpochInterest.slot)) ∧ Frame s t := by
  simp only [IdleCreditVault._lossActiveBasis, IdleCreditVault._cdoIsInterestMinted,
    IdleCreditVault._cdoExpectedEpochInterest, bind_assoc_c, pure_bind_c] at h
  peel minted u hminted
  have hmv := linkedBool_read (e := s) href (fld := IdleCDOEpochVariant.isInterestMinted)
    (by simp [Links.paretoLinks, Links.cdoLinks]) hne hminted
  obtain ⟨c1, r1, hu⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hminted
  subst u
  have hmtrue : minted = true := by
    rw [hmv]
    exact bne_iff_ne.mpr hM
  rw [hmtrue] at h
  simp only [if_true] at h
  gaddrK cd hcd
  rw [withCallsRd_readAddrSlot, hC] at hcd
  subst cd
  peel balance u1 hbalance
  obtain ⟨hb, hu1⟩ := getMapping_inv hbalance
  subst u1
  rw [hb] at h
  peel expected u2 hexpected
  obtain ⟨hev, c2, r2, hu2⟩ := lossLinkedWord_success (fun w => rfl) hexpected href
    (Links.paretoLinks_expectedEpochInterest cdo strat tok) hne
  subst u2
  rw [hev] at h
  peel total u3 htotal
  obtain ⟨ha, hu3⟩ := addU_success.mp htotal
  subst u3
  have hav := request_add_value ha
  rw [hav] at h
  obtain ⟨hr, ht⟩ := pure_success.mp h
  exact ⟨hr.symm, c2, r2, ht.symm⟩

def lossPerfStage (ctx : Contracts.ExecutableCallContext) (cdo : Address) (activeInterest : Uint256) : Contract Uint256 := do
  let unclaimed ← IdleCreditVault._cdoUnclaimedFees ctx cdo
  let opening ← IdleCreditVault._cdoOpeningUnclaimedFees ctx cdo
  let epochFees ← Stdlib.Math.subPanic unclaimed opening
  if activeInterest > epochFees then
    let excess ← Stdlib.Math.subPanic activeInterest epochFees
    let fee ← IdleCreditVault._cdoFee ctx cdo
    let prod ← Stdlib.Math.mulPanic excess fee
    let amount ← Stdlib.Math.divPanic prod IdleCreditVault.FULL_ALLOC
    let net ← Stdlib.Math.subPanic activeInterest amount
    Pure.pure net
  else Pure.pure activeInterest

def lossPerfValue (s : ContractState) (cdo : Address) (activeInterest : Uint256) : Uint256 :=
  let epochFees := EVM.Uint256.sub
    (s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.unclaimedFees.slot))
    (s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.openingUnclaimedFees.slot))
  if activeInterest > epochFees then
    EVM.Uint256.sub activeInterest (EVM.Uint256.div
      (EVM.Uint256.mul (EVM.Uint256.sub activeInterest epochFees)
        (s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.fee.slot))) IdleCreditVault.FULL_ALLOC)
  else activeInterest

set_option maxHeartbeats 1000000 in
theorem lossPerfStage_value {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {activeInterest : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ cdo)
    (h : lossPerfStage ctx cdo activeInterest s = .success v t) :
    v = lossPerfValue s cdo activeInterest ∧ Frame s t := by
  simp only [lossPerfStage, IdleCreditVault._cdoUnclaimedFees, IdleCreditVault._cdoOpeningUnclaimedFees,
    IdleCreditVault._cdoFee, bind_assoc_c, pure_bind_c] at h
  unfold lossPerfValue
  peel unclaimed u1 hunc
  obtain ⟨hUnc, c1, r1, hu1⟩ := lossLinkedWord_success (fld := IdleCDOEpochVariant.unclaimedFees)
    (fun w => rfl) hunc href (Links.paretoLinks_unclaimedFees cdo strat tok) hne
  subst u1
  rw [hUnc] at h
  peel opening u2 hopen
  obtain ⟨hOpen, c2, r2, hu2⟩ := lossLinkedWord_success (fld := IdleCDOEpochVariant.openingUnclaimedFees)
    (fun w => rfl) hopen href (Links.paretoLinks_openingUnclaimedFees cdo strat tok) hne
  subst u2
  change opening = s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.openingUnclaimedFees.slot) at hOpen
  rw [hOpen] at h
  peel epochFees u3 hepoch
  obtain ⟨hsub0, hu3⟩ := subU_success.mp hepoch
  subst u3
  have hsub0v := request_sub_value hsub0
  rw [hsub0v] at h
  split at h
  · rename_i hexcess
    rw [if_pos hexcess]
    peel excess u4 hexcessRead
    obtain ⟨hsub, hu4⟩ := subU_success.mp hexcessRead
    subst u4
    have hsubv := request_sub_value hsub
    rw [hsubv] at h
    peel fee u5 hfee
    obtain ⟨hfv, c3, r3, hu5⟩ := lossLinkedWord_success (fld := IdleCDOEpochVariant.fee)
      (fun w => rfl) hfee href (by simp [Links.paretoLinks, Links.cdoLinks]) hne
    subst u5
    change fee = s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.fee.slot) at hfv
    rw [hfv] at h
    peel prod u6 hprod
    obtain ⟨hm, hu6⟩ := mulU_success.mp hprod
    subst u6
    have hmv := request_mul_value hm
    rw [hmv] at h
    peel amount u7 hamount
    obtain ⟨hd, hu7⟩ := divU_success.mp hamount
    subst u7
    have hdv := request_div_value hd
    rw [hdv] at h
    peel net u8 hnet
    obtain ⟨hs, hu8⟩ := subU_success.mp hnet
    subst u8
    have hsv := request_sub_value hs
    rw [hsv] at h
    obtain ⟨hr, ht⟩ := pure_success.mp h
    exact ⟨hr.symm, c3, r3, ht.symm⟩
  · rename_i hexcess
    rw [if_neg hexcess]
    obtain ⟨hr, ht⟩ := pure_success.mp h
    exact ⟨hr.symm, c2, r2, ht.symm⟩

def lossCashBefore (ctx : Contracts.ExecutableCallContext) (cdo : Address) : Contract Uint256 := do
  let value ← IdleCreditVault._cdoGetContractValue ctx cdo
  let expected ← IdleCreditVault._cdoExpectedEpochInterest ctx cdo
  let fees ← IdleCreditVault._cdoPendingWithdrawFees ctx cdo
  if expected > fees then
    let activeInterest0 ← Stdlib.Math.subPanic expected fees
    let activeInterest ← lossPerfStage ctx cdo activeInterest0
    let withInterest ← Stdlib.Math.addPanic value activeInterest
    Pure.pure withInterest
  else Pure.pure value

def lossCashBeforeValue (s : ContractState) (cdo strat tok : Address) : Uint256 :=
  let value := apr0Tvl s cdo strat tok
  let expected := s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.expectedEpochInterest.slot)
  let fees := s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.pendingWithdrawFees.slot)
  if expected > fees then
    EVM.Uint256.add value (lossPerfValue s cdo (EVM.Uint256.sub expected fees))
  else value

set_option maxHeartbeats 1000000 in
theorem lossCashBefore_value {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ cdo)
    (hcs : cdo ≠ strat) (hct : cdo ≠ tok) (hst : strat ≠ tok)
    (hST : (s.enterHop s.thisAddress cdo).readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hTok : (s.enterHop s.thisAddress cdo).readAddrSlot IdleCDOEpochVariant.token.slot = tok)
    (h : lossCashBefore ctx cdo s = .success v t) :
    v = lossCashBeforeValue s cdo strat tok ∧ Frame s t := by
  simp only [lossCashBefore, IdleCreditVault._cdoExpectedEpochInterest,
    IdleCreditVault._cdoPendingWithdrawFees, bind_assoc_c, pure_bind_c] at h
  unfold lossCashBeforeValue
  peel value u1 hvalue
  obtain ⟨hvv, c1, r1, hu1⟩ := apr0CdoTvl_value href hne hcs hct hst hST hTok hvalue
  subst u1
  rw [hvv] at h
  peel expected u2 hexpected
  obtain ⟨hev, c2, r2, hu2⟩ := lossLinkedWord_success (fun w => rfl) hexpected href
    (Links.paretoLinks_expectedEpochInterest cdo strat tok) hne
  subst u2
  change expected = s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.expectedEpochInterest.slot) at hev
  rw [hev] at h
  peel fees u3 hfees
  obtain ⟨hfv, c3, r3, hu3⟩ := lossLinkedWord_success (fld := IdleCDOEpochVariant.pendingWithdrawFees)
    (fun w => rfl) hfees href (by simp [Links.paretoLinks, Links.cdoLinks]) hne
  subst u3
  change fees = s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.pendingWithdrawFees.slot) at hfv
  rw [hfv] at h
  split at h
  · rename_i hg
    rw [if_pos hg]
    peel activeInterest0 u4 hnet
    obtain ⟨hs, hu4⟩ := subU_success.mp hnet
    subst u4
    have hsv := request_sub_value hs
    rw [hsv] at h
    peel activeInterest u5 hperf
    obtain ⟨hpv, c4, r4, hu5⟩ := lossPerfStage_value
      (s := withCallsRd (withCallsRd (withCallsRd s c1 r1) c2 r2) c3 r3) href hne hperf
    subst u5
    change activeInterest = lossPerfValue s cdo
      (EVM.Uint256.sub (s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.expectedEpochInterest.slot))
        (s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.pendingWithdrawFees.slot))) at hpv
    rw [hpv] at h
    peel withInterest u6 hadd
    obtain ⟨ha, hu6⟩ := addU_success.mp hadd
    subst u6
    have hav := request_add_value ha
    rw [hav] at h
    obtain ⟨hr, ht⟩ := pure_success.mp h
    exact ⟨hr.symm, c4, r4, ht.symm⟩
  · rename_i hg
    rw [if_neg hg]
    obtain ⟨hr, ht⟩ := pure_success.mp h
    exact ⟨hr.symm, c3, r3, ht.symm⟩

set_option maxHeartbeats 1000000 in
theorem lossActiveCash_value {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ cdo)
    (hM : s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.isInterestMinted.slot) = 0)
    (hcs : cdo ≠ strat) (hct : cdo ≠ tok) (hst : strat ≠ tok)
    (hST : (s.enterHop s.thisAddress cdo).readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hTok : (s.enterHop s.thisAddress cdo).readAddrSlot IdleCDOEpochVariant.token.slot = tok)
    (h : IdleCreditVault._lossActiveBasis ctx cdo s = .success v t) :
    v = lossCashBeforeValue s cdo strat tok ∧ Frame s t := by
  simp only [IdleCreditVault._lossActiveBasis, IdleCreditVault._cdoIsInterestMinted,
    bind_assoc_c, pure_bind_c] at h
  peel minted u hminted
  have hmv := linkedBool_read (e := s) href (fld := IdleCDOEpochVariant.isInterestMinted)
    (by simp [Links.paretoLinks, Links.cdoLinks]) hne hminted
  obtain ⟨c0, r0, hu⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hminted
  subst u
  have hmfalse : minted = false := by simp only [hmv, hM, bne_self_eq_false]
  rw [hmfalse] at h
  simp only [Bool.false_eq_true, if_false, pure_bind_c] at h
  have hcore : lossCashBefore ctx cdo (withCallsRd s c0 r0) = .success v t := by
    simpa only [lossCashBefore, lossPerfStage,
      bind_assoc_c, pure_bind_c, ite_bind_c] using h
  obtain ⟨hbv, c1, r1, hw⟩ := lossCashBefore_value (s := withCallsRd s c0 r0)
    href hne hcs hct hst hST hTok hcore
  exact ⟨hbv, c1, r1, hw⟩

def lossActiveBasisValue (s : ContractState) (cdo strat tok : Address) : Uint256 :=
  if s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.isInterestMinted.slot) = 0 then
    lossCashBeforeValue s cdo strat tok
  else EVM.Uint256.add (s.readMap IdleCreditVault._balances.slot cdo)
    (s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.expectedEpochInterest.slot))

theorem lossActiveBasis_value {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ cdo)
    (hC : s.readAddrSlot IdleCreditVault.idleCDO.slot = cdo)
    (hcs : cdo ≠ strat) (hct : cdo ≠ tok) (hst : strat ≠ tok)
    (hST : (s.enterHop s.thisAddress cdo).readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hTok : (s.enterHop s.thisAddress cdo).readAddrSlot IdleCDOEpochVariant.token.slot = tok)
    (h : IdleCreditVault._lossActiveBasis ctx cdo s = .success v t) :
    v = lossActiveBasisValue s cdo strat tok ∧ Frame s t := by
  unfold lossActiveBasisValue
  by_cases hm : s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.isInterestMinted.slot) = 0
  · rw [if_pos hm]
    exact lossActiveCash_value href hne hm hcs hct hst hST hTok h
  · rw [if_neg hm]
    exact lossActiveMint_value href hne hC hm h

theorem lossActiveBasisValue_withJ (s : ContractState) e c r (cdo strat tok : Address) :
    lossActiveBasisValue (withJ s e c r) cdo strat tok = lossActiveBasisValue s cdo strat tok := rfl

end ParetoCreditVault.Audit.Verity.Source.Steps
