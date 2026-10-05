import ParetoCreditVault.Audit.Verity.Source.InvClaimsStampSteps
import ParetoCreditVault.Audit.Verity.Source.InvRequestStampRange

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsAccounting
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps APR0Closure
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Only current principal words, the epoch and total principal enter the
phase accounting clause. Token payments do not change these observations. -/
theorem phaseAccounting_of_frame {s t : ContractState} (d : Uint256)
    (hi : ActivePhaseAccounting s d)
    (he : t.readSlot 216 = s.readSlot 216)
    (ht : t.readSlot 218 = s.readSlot 218)
    (hp : ∀ u : Address, t.readMapChain 219 [u.toNat] 0 = s.readMapChain 219 [u.toNat] 0)
    (hs : ∀ u : Address, t.readMapChain 219 [u.toNat] 1 = s.readMapChain 219 [u.toNat] 1) :
    ActivePhaseAccounting t d := by
  unfold ActivePhaseAccounting ActiveAPR0Accounting activeOpenPrincipal at *
  simpa only [he,ht,hp,hs] using hi

theorem fundedPayment_preserves_phaseAccounting {s t : ContractState}
    {user : Address} {amount : Uint256} (d : Uint256)
    (hp : FundedPayment s t user amount) (hi : ActivePhaseAccounting s d) :
    ActivePhaseAccounting t d := by
  rcases hp.1 with ⟨_,rfl⟩ | ⟨_,_,_,ht⟩
  · exact hi
  · apply phaseAccounting_of_frame d hi (ht.hslot 216) (ht.hslot 218)
    · intro u; exact ht.hplain (.mapChain 219 [u.toNat] 0) rfl
    · intro u; exact ht.hplain (.mapChain 219 [u.toNat] 1) rfl

theorem recoveryPayment_preserves_phaseAccounting {s t : ContractState}
    {user : Address} {amount : Uint256} (d : Uint256)
    (hp : RecoveryPayment s t user amount) (hi : ActivePhaseAccounting s d) :
    ActivePhaseAccounting t d := by
  rcases hp.1 with ⟨_,rfl⟩ | ⟨_,ht⟩
  · exact hi
  · have hj : ActivePhaseAccounting (s.writeSlot 222 (s.readSlot 222 - amount)) d := by
      apply phaseAccounting_of_frame d hi
      · simp [ContractState.readSlot,ContractState.storage,ContractState.writeSlot]
      · simp [ContractState.readSlot,ContractState.storage,ContractState.writeSlot]
      · intro u; simp [ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeSlot]
      · intro u; simp [ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeSlot]
    apply phaseAccounting_of_frame d hj (ht.hslot 216) (ht.hslot 218)
    · intro u; exact ht.hplain (.mapChain 219 [u.toNat] 0) rfl
    · intro u; exact ht.hplain (.mapChain 219 [u.toNat] 1) rfl

theorem postDefault_preserves_phaseAccounting {s t : ContractState}
    {user : Address} {amount : Uint256} (d : Uint256)
    (hf : PostDefaultClaimPost s t user amount) (hi : ActivePhaseAccounting s d) :
    ActivePhaseAccounting t d := by
  rcases hf.2 with ⟨_,rfl⟩ | ⟨_,m,hm,ha,hs,hp⟩
  · exact hi
  · apply recoveryPayment_preserves_phaseAccounting d hp
    apply phaseAccounting_of_frame d hi
    · simp [ContractState.readSlot,ContractState.storage,hm,postDefaultBurnWords]
    · simp [ContractState.readSlot,ContractState.storage,hm,postDefaultBurnWords]
    · intro u; simp [ContractState.readMapChain,ContractState.storageMapChain,hm,postDefaultBurnWords]
    · intro u; simp [ContractState.readMapChain,ContractState.storageMapChain,hm,postDefaultBurnWords]

theorem generated_postDefault_preserves_phaseAccounting {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user : Address} {amount : Uint256} (d : Uint256)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hi : ActivePhaseAccounting s d)
    (h : IdleCreditVault._claimPostDefaultWithdrawRequest ctx user s = .success amount t) :
    ActivePhaseAccounting t d :=
  postDefault_preserves_phaseAccounting d (_claimPostDefaultWithdrawRequest_success hSU h) hi

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsAccounting
