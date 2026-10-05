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

/-- Historical loss clearing cannot consume current-epoch APR0 principal. -/
theorem lossWords_openPrincipal {s m : ContractState} {user : Address}
    (hm : ∀ k, m.storageWords k = lossBurnWords s user k)
    (hl : ActiveLossPriceEpochs s) (u : Address) :
    activeOpenPrincipal m u = activeOpenPrincipal s u := by
  have he : m.readSlot 216 = s.readSlot 216 := by
    simp [ContractState.readSlot,ContractState.storage,hm,lossBurnWords,clearedWords]
  unfold activeOpenPrincipal
  dsimp only [ContractState.readMapChain,ContractState.storageMapChain]
  simp only [hm,he]
  by_cases hz : lossPrice s user = 0
  · simp [lossBurnWords,hz]
  · have hhist := hl (lossEpoch s user) hz
    have hne : lossEpoch s user ≠ s.readSlot 216 := by
      intro h; rw [h] at hhist; omega
    by_cases hu : u = user
    · subst u
      by_cases ha : apr0InEpoch s user (lossEpoch s user)
      · have hp : s.readMapChain 219 [user.toNat] 1 ≠ s.readSlot 216 := by
          intro h; exact hne (ha.2.symm.trans h)
        simp [lossBurnWords,hz,clearedWords,ha,lossBasis,
          ContractState.readMapChain,ContractState.storageMapChain] at hp ⊢
        split_ifs <;> simp_all
      · simp [lossBurnWords,hz,clearedWords,ha,lossBasis]
    · have hn := natne hu
      simp [lossBurnWords,hz,clearedWords,hu,hn]

theorem loss_preserves_phaseAccounting {s t : ContractState}
    {user : Address} {amount : Uint256} (d : Uint256)
    (hf : LossAdjustedClaimPost s t user amount) (hl : ActiveLossPriceEpochs s)
    (hi : ActivePhaseAccounting s d) : ActivePhaseAccounting t d := by
  obtain ⟨_,m,hm,ha,hs,hp⟩ := hf
  apply fundedPayment_preserves_phaseAccounting d hp
  have ht : m.readSlot 218 = s.readSlot 218 := by
    simp [ContractState.readSlot,ContractState.storage,hm,lossBurnWords,clearedWords]
  unfold ActivePhaseAccounting ActiveAPR0Accounting at *
  simpa only [ht,lossWords_openPrincipal hm hl] using hi

theorem generated_loss_preserves_phaseAccounting {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user : Address} {amount : Uint256} (d : Uint256)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hl : ActiveLossPriceEpochs s) (hi : ActivePhaseAccounting s d)
    (h : IdleCreditVault._claimLossAdjustedWithdrawRequest ctx user s = .success amount t) :
    ActivePhaseAccounting t d :=
  loss_preserves_phaseAccounting d (_claimLossAdjustedWithdrawRequest_success hSU h) hl hi

theorem loss_preserves_openPrincipal {s t : ContractState}
    {user : Address} {amount : Uint256}
    (hf : LossAdjustedClaimPost s t user amount) (hl : ActiveLossPriceEpochs s) (u : Address) :
    activeOpenPrincipal t u = activeOpenPrincipal s u := by
  obtain ⟨_,m,hm,ha,hs,hp⟩ := hf
  have ho := lossWords_openPrincipal hm hl u
  rcases hp.1 with ⟨_,rfl⟩ | ⟨_,_,_,ht⟩
  · exact ho
  · have he : t.readSlot 216 = m.readSlot 216 := ht.hslot 216
    unfold activeOpenPrincipal at ho ⊢
    have h0 := ht.hplain (.mapChain 219 [u.toNat] 0) rfl
    have h1 := ht.hplain (.mapChain 219 [u.toNat] 1) rfl
    simp only [ContractState.readMapChain,ContractState.storageMapChain,h0,h1,he]
    simpa only [ContractState.readMapChain,ContractState.storageMapChain] using ho

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsAccounting
