import ParetoCreditVault.Audit.Verity.Source.G3Recovery

namespace ParetoCreditVault.Audit.Verity.Source.G3RecoveryBacking
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Invariant InvInterface G3Recovery Strategy Steps ClaimCore
open ParetoCreditVault.Audit.Common.Exec
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Field 23 covers partially prefunded instant receipts while slot 225 = 0; field 15 covers
the no-pending branch. Neither asserts that a self-transfer brings new cash. -/
theorem held_and_prefunded {s : ContractState} (hi : InvFacts s)
    (hfin : s.storageWords (.contractSlot (strategyOf s).toNat 225) = 0) :
    ((strategyView s).readSlot 222).val + (prefundedInstantReserve (strategyView s)).val ≤
      (ubal (strategyView s) (tokenOf s) (strategyOf s)).val := by
  have hcash : ubal (strategyView s) (tokenOf s) (strategyOf s) =
      s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s))) :=
    enterHop_foreign_ubal _ (natne hi.deployment.cdo.strat_ne_tok.symm)
      (natne hi.deployment.cdo.ne_tok.symm)
  rw [hcash]
  unfold prefundedInstantReserve
  split_ifs with hp hb
  · exact hi.reserve
  · have hnon : ((strategyView s).readSlot 212).val ≠ 0 := by
      intro hz; apply hp; exact Core.Uint256.ext hz
    have hc := hi.collected_backing hfin hnon
    have hle : ((strategyView s).readSlot 212).val ≤
        ((strategyView s).readMapUint 229 ((strategyView s).readSlot 216)).val := hc.1
    rw [Core.Uint256.sub_eq_of_le hle]
    exact hc.2
  · exact hi.reserve

/-- Actual incoming recovery cash, with no unchecked recipient overflow.
A-RECOVERY-EXTERNAL-SOURCE excludes the known self-recovery obstruction. -/
theorem incoming_cash {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hTok : Recovery1Full.TokenConsistent s (s.readAddrSlot 204))
    (hsource : s.thisAddress ≠ source)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = .success nav t) :
    (ubal t (s.readAddrSlot 204) s.thisAddress).val =
      (ubal s (s.readAddrSlot 204) s.thisAddress).val + recovered.val := by
  have hp := finalizeDefaultRecovery_balances href hne hSU h s.thisAddress
  have hb := Recovery1Full.success_recovery_source_balance href hne hSU h
  change recovered.val ≤ (ubal s (s.readAddrSlot 204) source).val at hb
  have hs := Recovery1Full.tokenConsistent_pair hTok hsource
  have hlt : (ubal s (s.readAddrSlot 204) s.thisAddress).val + recovered.val < Core.Uint256.modulus :=
    lt_of_le_of_lt (le_trans (Nat.add_le_add_left hb _) hs) (s.storageWords _).isLt
  have hx : EVM.Uint256.add (ubal s (s.readAddrSlot 204) s.thisAddress) recovered =
      ubal s (s.readAddrSlot 204) s.thisAddress + recovered := by
    have ho : ∀ x : Uint256, Core.Uint256.ofNat x.val = x := fun x =>
      Core.Uint256.ext (Nat.mod_eq_of_lt x.isLt)
    apply Core.Uint256.ext
    simp [ho,EVM.Uint256.add,Core.Uint256.add,Nat.add_comm]
  have hpost : ubal t (s.readAddrSlot 204) s.thisAddress =
      ubal s (s.readAddrSlot 204) s.thisAddress + recovered := by
    simpa only [xferMap,if_pos rfl,if_neg hsource,ite_true,hx] using hp
  rw [hpost,Core.Uint256.add_eq_of_lt hlt]

/-- The actual recorded final reserve is backed by actual post-step cash. -/
theorem finalization_backed {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {source : Address} {recovered nav : Uint256}
    (hi : InvFacts s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hsource : strategyOf s ≠ source)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source (strategyView s) = .success nav t) :
    (t.readSlot 222).val ≤ (ubal t (tokenOf s) (strategyOf s)).val := by
  obtain ⟨hc,ht,hne,hSU⟩ := strategy_wiring hi
  have hr : RefinesPareto ctx ((strategyView s).readAddrSlot 205)
      (strategyView s).thisAddress ((strategyView s).readAddrSlot 204) := by
    rw [hc,ht]; exact href
  have hTok : Recovery1Full.TokenConsistent (strategyView s) ((strategyView s).readAddrSlot 204) := by
    rw [ht]
    constructor
    · have hb := hi.underlying_tokens.balances_le_supply
      have hbalances (u : Fin (2 ^ 160)) :
          (strategyView s).storageWords (.scoped (tokenOf s).toNat
            (.map Tokens.ERC20._balances.slot (Core.Address.ofNat u.val))) =
          s.storageWords (.scoped (tokenOf s).toNat
            (.map Tokens.ERC20._balances.slot (Core.Address.ofNat u.val))) :=
        enterHop_foreign_ubal (Core.Address.ofNat u.val) (natne hi.deployment.cdo.strat_ne_tok.symm)
          (natne hi.deployment.cdo.ne_tok.symm)
      have hsupply :
          (strategyView s).storageWords (.contractSlot (tokenOf s).toNat Tokens.ERC20._totalSupply.slot) =
          s.storageWords (.contractSlot (tokenOf s).toNat Tokens.ERC20._totalSupply.slot) := by
        simp [strategyView, ContractState.enterHop, ContractState.switchSlotWorld,
          ContractState.withStorageWords,
          natne hi.deployment.cdo.strat_ne_tok.symm, natne hi.deployment.cdo.ne_tok.symm]
      simp_rw [hbalances, hsupply]
      exact hb
    · exact ((strategyView s).storageWords _).isLt
  have hcash := incoming_cash hr hne hSU hTok hsource h
  rw [ht] at hcash
  change (ubal t (tokenOf s) (strategyOf s)).val =
    (ubal (strategyView s) (tokenOf s) (strategyOf s)).val + recovered.val at hcash
  have hreserve := Recovery1Full.successful_reserve_sum hr hne hSU h
  have hrecord := (Recovery1Full.successful_shared_multiplier hr hne hSU h).2.1
  rw [snapshot_eq hi] at hreserve hrecord
  rw [hrecord,hreserve,hcash]
  have hspec := (finalization_spec hi href h).1.2.1
  have hfin : s.storageWords (.contractSlot (strategyOf s).toNat 225) = 0 :=
    bne_eq_false_iff_eq.mp hspec
  have hb := held_and_prefunded hi hfin
  omega

end ParetoCreditVault.Audit.Verity.Source.G3RecoveryBacking
