import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Segments
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def apr0CommitState (s : ContractState) (principal net : Uint256) : ContractState :=
  let u := if net != 0 then
    let pending := s.readSlot IdleCreditVault.pendingWithdraws.slot
    let epoch := s.readSlot IdleCreditVault.epochNumber.slot
    let rate := EVM.Uint256.div (EVM.Uint256.mul net 1000000000000000000) principal
    (s.writeSlot IdleCreditVault.pendingWithdraws.slot (EVM.Uint256.add pending net)).writeMapUint
      IdleCreditVault.apr0RateByEpoch.slot epoch rate
    else s
  u.writeSlot IdleCreditVault.apr0TotalPrincipal.slot 0

set_option maxHeartbeats 1000000 in
theorem apr0Commit_success {s t : ContractState} {principal adjusted net expected : Uint256}
    {result : Uint256 × Uint256}
    (h : apr0Commit principal adjusted net expected PUnit.unit s = .success result t) :
    result = (expected, adjusted) ∧ t = apr0CommitState s principal net := by
  simp only [apr0Commit] at h
  unfold apr0CommitState
  split at h
  · rename_i hn
    rw [if_pos hn]
    peel pending s1 hpending
    obtain ⟨hv, hs1⟩ := getStorage_inv hpending
    subst s1
    rw [hv] at h
    peel next s2 hnext
    obtain ⟨ha, hs2⟩ := addU_success.mp hnext
    subst s2
    have hnv := request_add_value ha
    rw [hnv] at h
    peel written s3 hwritten
    have hs3 := setStorage_inv hwritten
    subst s3
    peel epoch s4 hepoch
    obtain ⟨he, hs4⟩ := getStorage_inv hepoch
    subst s4
    rw [ContractState.readSlot_writeSlot_other _ (by decide)] at he
    rw [he] at h
    peel prod s5 hprod
    obtain ⟨hm, hs5⟩ := mulU_success.mp hprod
    subst s5
    have hmv := request_mul_value hm
    rw [hmv] at h
    peel rate s6 hrate
    obtain ⟨hd, hs6⟩ := divU_success.mp hrate
    subst s6
    have hdv := request_div_value hd
    rw [hdv] at h
    peel mapped s7 hmapped
    have hs7 := setMappingUint_inv hmapped
    subst s7
    peel cleared s8 hcleared
    have hs8 := setStorage_inv hcleared
    subst s8
    obtain ⟨hr, ht⟩ := pure_success.mp h
    exact ⟨hr.symm, ht.symm⟩
  · rename_i hn
    rw [if_neg hn]
    peelu
    peel cleared s8 hcleared
    have hs8 := setStorage_inv hcleared
    subst s8
    obtain ⟨hr, ht⟩ := pure_success.mp h
    exact ⟨hr.symm, ht.symm⟩

theorem apr0CommitState_withJ (s : ContractState) e c r (principal net : Uint256) :
    apr0CommitState (withJ s e c r) principal net = withJ (apr0CommitState s principal net) e c r := by
  unfold apr0CommitState
  split <;> rfl

end ParetoCreditVault.Audit.Verity.Source.Steps
