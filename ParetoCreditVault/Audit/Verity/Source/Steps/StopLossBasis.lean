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

def lossPerfStage (ctx : Contracts.ExecutableCallContext) (cdo : Address) (before : Uint256) : Contract Uint256 := do
  let savedAA ← IdleCreditVault._cdoLastNAVAA ctx cdo
  let savedBB ← IdleCreditVault._cdoLastNAVBB ctx cdo
  let saved ← Stdlib.Math.addPanic savedAA savedBB
  if before > saved then
    let gain ← Stdlib.Math.subPanic before saved
    let fee ← IdleCreditVault._cdoFee ctx cdo
    let prod ← Stdlib.Math.mulPanic gain fee
    let amount ← Stdlib.Math.divPanic prod IdleCreditVault.FULL_ALLOC
    let active ← Stdlib.Math.subPanic before amount
    Pure.pure active
  else Pure.pure before

def lossPerfValue (s : ContractState) (cdo : Address) (before : Uint256) : Uint256 :=
  let saved := EVM.Uint256.add
    (s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.lastNAVAA.slot))
    (s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.lastNAVBB.slot))
  if before > saved then
    EVM.Uint256.sub before (EVM.Uint256.div
      (EVM.Uint256.mul (EVM.Uint256.sub before saved)
        (s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.fee.slot))) IdleCreditVault.FULL_ALLOC)
    else before

set_option maxHeartbeats 1000000 in
theorem lossPerfStage_value {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {before : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ cdo)
    (h : lossPerfStage ctx cdo before s = .success v t) :
    v = lossPerfValue s cdo before ∧ Frame s t := by
  simp only [lossPerfStage, IdleCreditVault._cdoLastNAVAA, IdleCreditVault._cdoLastNAVBB,
    IdleCreditVault._cdoFee, bind_assoc_c, pure_bind_c] at h
  unfold lossPerfValue
  peel savedAA u1 haa
  obtain ⟨hAA, c1, r1, hu1⟩ := lossLinkedWord_success (fld := IdleCDOEpochVariant.lastNAVAA)
    (fun w => rfl) haa href (by simp [Links.paretoLinks, Links.cdoLinks]) hne
  subst u1
  rw [hAA] at h
  peel savedBB u2 hbb
  obtain ⟨hBB, c2, r2, hu2⟩ := lossLinkedWord_success (fld := IdleCDOEpochVariant.lastNAVBB)
    (fun w => rfl) hbb href (by simp [Links.paretoLinks, Links.cdoLinks]) hne
  subst u2
  change savedBB = s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.lastNAVBB.slot) at hBB
  rw [hBB] at h
  peel saved u3 hsaved
  obtain ⟨ha, hu3⟩ := addU_success.mp hsaved
  subst u3
  have hav := request_add_value ha
  rw [hav] at h
  split at h
  · rename_i hgain
    rw [if_pos hgain]
    peel gain u4 hgainRead
    obtain ⟨hsub, hu4⟩ := subU_success.mp hgainRead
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
    peel active u8 hactive
    obtain ⟨hs, hu8⟩ := subU_success.mp hactive
    subst u8
    have hsv := request_sub_value hs
    rw [hsv] at h
    obtain ⟨hr, ht⟩ := pure_success.mp h
    exact ⟨hr.symm, c3, r3, ht.symm⟩
  · rename_i hgain
    rw [if_neg hgain]
    obtain ⟨hr, ht⟩ := pure_success.mp h
    exact ⟨hr.symm, c2, r2, ht.symm⟩

def lossCashBefore (ctx : Contracts.ExecutableCallContext) (cdo : Address) : Contract Uint256 := do
  let value ← IdleCreditVault._cdoGetContractValue ctx cdo
  let expected ← IdleCreditVault._cdoExpectedEpochInterest ctx cdo
  let fees ← IdleCreditVault._cdoPendingWithdrawFees ctx cdo
  if expected > fees then
    let net ← Stdlib.Math.subPanic expected fees
    Stdlib.Math.addPanic value net
  else Pure.pure value

def lossCashBeforeValue (s : ContractState) (cdo strat tok : Address) : Uint256 :=
  let value := apr0Tvl s cdo strat tok
  let expected := s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.expectedEpochInterest.slot)
  let fees := s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.pendingWithdrawFees.slot)
  if expected > fees then EVM.Uint256.add value (EVM.Uint256.sub expected fees) else value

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
    peel net u4 hnet
    obtain ⟨hs, hu4⟩ := subU_success.mp hnet
    subst u4
    have hsv := request_sub_value hs
    rw [hsv] at h
    obtain ⟨ha, ht⟩ := addU_success.mp h
    exact ⟨request_add_value ha, c3, r3, ht⟩
  · rename_i hg
    rw [if_neg hg]
    obtain ⟨hr, ht⟩ := pure_success.mp h
    exact ⟨hr.symm, c3, r3, ht.symm⟩

def lossCashStage (ctx : Contracts.ExecutableCallContext) (cdo : Address) : Contract Uint256 :=
  lossCashBefore ctx cdo >>= fun before => lossPerfStage ctx cdo before

set_option maxHeartbeats 1000000 in
theorem lossActiveCash_value {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ cdo)
    (hM : s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.isInterestMinted.slot) = 0)
    (hcs : cdo ≠ strat) (hct : cdo ≠ tok) (hst : strat ≠ tok)
    (hST : (s.enterHop s.thisAddress cdo).readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hTok : (s.enterHop s.thisAddress cdo).readAddrSlot IdleCDOEpochVariant.token.slot = tok)
    (h : IdleCreditVault._lossActiveBasis ctx cdo s = .success v t) :
    v = lossPerfValue s cdo (lossCashBeforeValue s cdo strat tok) ∧ Frame s t := by
  simp only [IdleCreditVault._lossActiveBasis, IdleCreditVault._cdoIsInterestMinted,
    bind_assoc_c, pure_bind_c] at h
  peel minted u hminted
  have hmv := linkedBool_read (e := s) href (fld := IdleCDOEpochVariant.isInterestMinted)
    (by simp [Links.paretoLinks, Links.cdoLinks]) hne hminted
  obtain ⟨c0, r0, hu⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hminted
  subst u
  have hmfalse : minted = false := by simp only [hmv, hM, bne_self_eq_false]
  rw [hmfalse] at h
  simp only [Bool.false_eq_true, if_false] at h
  have hcore : lossCashStage ctx cdo (withCallsRd s c0 r0) = .success v t := by
    simpa only [lossCashStage, lossCashBefore, lossPerfStage,
      bind_assoc_c, pure_bind_c, ite_bind_c] using h
  unfold lossCashStage at hcore
  obtain ⟨before, w, hbefore, hperf⟩ := bind_success.mp hcore
  obtain ⟨hbv, c1, r1, hw⟩ := lossCashBefore_value (s := withCallsRd s c0 r0)
    href hne hcs hct hst hST hTok hbefore
  subst w
  obtain ⟨hpv, c2, r2, ht⟩ := lossPerfStage_value (s := withCallsRd (withCallsRd s c0 r0) c1 r1) href hne hperf
  rw [hbv] at hpv
  exact ⟨hpv, c2, r2, ht⟩

def lossActiveBasisValue (s : ContractState) (cdo strat tok : Address) : Uint256 :=
  if s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.isInterestMinted.slot) = 0 then
    lossPerfValue s cdo (lossCashBeforeValue s cdo strat tok)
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
