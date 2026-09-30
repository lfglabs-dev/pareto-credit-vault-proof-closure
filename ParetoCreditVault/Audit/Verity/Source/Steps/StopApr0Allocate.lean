import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Commit
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

/-- Net APR0 allocation, adjusted fees, and remaining active interest. -/
def apr0Allocation (principal tvl pendingFees adjusted expected fee : Uint256) : Uint256 × Uint256 × Uint256 :=
  if (decide (expected > 1) && decide (expected > pendingFees)) = true then
    let total := EVM.Uint256.add tvl principal
    if total != 0 then
      let gross := EVM.Uint256.div (EVM.Uint256.mul (EVM.Uint256.sub expected pendingFees) principal) total
      if gross != 0 then
        let apr0Fee := EVM.Uint256.div (EVM.Uint256.mul gross fee) IdleCreditVault.FULL_ALLOC
        let net := EVM.Uint256.sub gross apr0Fee
        (net, EVM.Uint256.add adjusted apr0Fee, EVM.Uint256.sub expected net)
      else (0, adjusted, expected)
    else (0, adjusted, expected)
  else (0, adjusted, expected)

def apr0AllocationState (s : ContractState) (cdo : Address)
    (principal tvl pendingFees adjusted expected : Uint256) : ContractState :=
  let out := apr0Allocation principal tvl pendingFees adjusted expected
    (s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.fee.slot))
  apr0CommitState s principal out.1

set_option maxHeartbeats 2000000 in
theorem apr0Allocate_success {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {principal tvl pendingFees adjusted expected : Uint256}
    {s t : ContractState} {result : Uint256 × Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ cdo)
    (h : apr0Allocate ctx cdo principal tvl pendingFees adjusted expected s = .success result t) :
    let out := apr0Allocation principal tvl pendingFees adjusted expected
      (s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.fee.slot))
    result = (out.2.2, out.2.1) ∧ Jrnl (apr0AllocationState s cdo principal tvl pendingFees adjusted expected) t := by
  unfold apr0AllocationState
  dsimp only
  unfold apr0Allocation
  simp only [apr0Allocate] at h
  split at h
  · rename_i hg
    rw [if_pos hg]
    peel netOfFees s1 hnetOfFees
    obtain ⟨hn, hs1⟩ := subU_success.mp hnetOfFees
    subst s1
    have hnv := request_sub_value hn
    rw [hnv] at h
    peel total s2 htotal
    obtain ⟨ha, hs2⟩ := addU_success.mp htotal
    subst s2
    have hav := request_add_value ha
    rw [hav] at h
    split at h
    · rename_i ht
      rw [if_pos ht]
      peel prod s3 hprod
      obtain ⟨hm, hs3⟩ := mulU_success.mp hprod
      subst s3
      have hmv := request_mul_value hm
      rw [hmv] at h
      peel gross s4 hgross
      obtain ⟨hd, hs4⟩ := divU_success.mp hgross
      subst s4
      have hdv := request_div_value hd
      rw [hdv] at h
      split at h
      · rename_i hgr
        rw [if_pos hgr]
        peel fee u hfee
        unfold IdleCreditVault._cdoFee at hfee
        obtain ⟨feeWord, uf, hfeeRead, hfeeReturn⟩ := bind_success.mp hfee
        have hfv := request_linkedWord_read href (fld := IdleCDOEpochVariant.fee)
          (fun w => rfl) (by simp [Links.paretoLinks, Links.cdoLinks]) hne hfeeRead
        obtain ⟨c, r, huf⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hfeeRead
        obtain ⟨hfr, hur⟩ := pure_success.mp hfeeReturn
        have hu : u = withCallsRd s c r := hur.symm.trans huf
        rw [hu] at h
        have hfeeValue := hfr.symm.trans hfv
        rw [hfeeValue] at h
        peel feeProd s5 hfeeProd
        obtain ⟨hfm, hs5⟩ := mulU_success.mp hfeeProd
        subst s5
        have hfmv := request_mul_value hfm
        rw [hfmv] at h
        peel apr0Fee s6 hapr0Fee
        obtain ⟨hfd, hs6⟩ := divU_success.mp hapr0Fee
        subst s6
        have hfdv := request_div_value hfd
        rw [hfdv] at h
        peel net s7 hnet
        obtain ⟨hns, hs7⟩ := subU_success.mp hnet
        subst s7
        have hnsv := request_sub_value hns
        rw [hnsv] at h
        peel adj s8 hadj
        obtain ⟨had, hs8⟩ := addU_success.mp hadj
        subst s8
        have hadv := request_add_value had
        rw [hadv] at h
        peel exp s9 hexp
        obtain ⟨hes, hs9⟩ := subU_success.mp hexp
        subst s9
        have hesv := request_sub_value hes
        rw [hesv] at h
        peelu
        obtain ⟨hr, ht⟩ := apr0Commit_success h
        rw [ht]
        exact ⟨hr, by rw [show withCallsRd s c r = withJ s s.events c r from rfl,
          apr0CommitState_withJ]; exact Jrnl.of_withJ (Jrnl.refl _)⟩
      · rename_i hgr
        rw [if_neg hgr]
        peelu
        obtain ⟨hr, ht⟩ := apr0Commit_success h
        exact ⟨hr, by rw [ht]; exact Jrnl.refl _⟩
    · rename_i ht
      rw [if_neg ht]
      peelu
      obtain ⟨hr, ht⟩ := apr0Commit_success h
      exact ⟨hr, by rw [ht]; exact Jrnl.refl _⟩
  · rename_i hg
    rw [if_neg hg]
    peelu
    obtain ⟨hr, ht⟩ := apr0Commit_success h
    exact ⟨hr, by rw [ht]; exact Jrnl.refl _⟩

end ParetoCreditVault.Audit.Verity.Source.Steps
