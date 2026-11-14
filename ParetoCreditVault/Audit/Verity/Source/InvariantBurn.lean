import ParetoCreditVault.Audit.Verity.Source.InvariantDuring

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy
open ParetoCreditVault.Audit.Common.Exec
open scoped BigOperators
section DeploymentClosure
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem tranche_burn_balance_guard {s t : ContractState} {a : Address}
    {amount : Uint256} {v : Unit}
    (h : Tokens.IdleCDOTranche.burn a amount s = .success v t) :
    amount.val ≤ (s.readMap 0 a).val := by
  unfold Tokens.IdleCDOTranche.burn at h
  peel sender s1 hSender
  obtain ⟨rfl, rfl⟩ := msgSender_inv hSender
  peel minter s2 hMinter
  obtain ⟨rfl, rfl⟩ := getStorageAddr_inv hMinter
  peel authorized s3 hAuth
  obtain ⟨_, rfl⟩ := require_inv hAuth
  simp only [Tokens.IdleCDOTranche._burn, Tokens.IdleCDOTranche._beforeTokenTransfer,
    pure_bind_c] at h
  peel nonzero s4 hNonzero
  obtain ⟨_, rfl⟩ := require_inv hNonzero
  peel balance s5 hBalance
  obtain ⟨rfl, rfl⟩ := getMapping_inv hBalance
  peel enough s6 hEnough
  obtain ⟨hEnough, rfl⟩ := require_inv hEnough
  exact (Core.Uint256.le_def _ _).mp (of_decide_eq_true hEnough)

theorem erc20Burn_balances {s : ContractState} {a : Address} {amount : Uint256}
    (hb : amount.val ≤ (s.readMap 0 a).val) (u : Fin (2 ^ 160)) :
    ((Steps.erc20Burn s a amount).readMap 0 (Core.Address.ofNat u.val)).val =
      Function.update (fun v : Fin (2 ^ 160) => (s.readMap 0 (Core.Address.ofNat v.val)).val)
        (addressIndex a) ((s.readMap 0 a).val - amount.val) u := by
  by_cases hu : u = addressIndex a
  · subst u
    simp [Steps.erc20Burn, mapState, ContractState.readMap, ContractState.storageMap,
      ContractState.writeSlot, ContractState.writeMap, address_of_index]
    exact Core.Uint256.subNoWrap hb
  · have haddr : Core.Address.ofNat u.val ≠ a := fun h => hu ((address_eq_index u a).mp h)
    simp [Steps.erc20Burn, mapState, ContractState.readMap, ContractState.storageMap,
      ContractState.writeSlot, ContractState.writeMap, Function.update_of_ne hu, haddr]

theorem tranche_burn_preserves_activeTokenConsistency {s t : ContractState}
    {a : Address} {amount : Uint256} {v : Unit} (hi : ActiveTokenConsistency s 0 2)
    (h : Tokens.IdleCDOTranche.burn a amount s = .success v t) : ActiveTokenConsistency t 0 2 := by
  have hb := tranche_burn_balance_guard h
  have hs := hb.trans (active_balance_le_supply hi a)
  have hj := Steps.tranche_burn_success h
  rw [hj]
  constructor
  · change (∑ u : Fin (2 ^ 160),
      ((Steps.erc20Burn s a amount).readMap 0 (Core.Address.ofNat u.val)).val) ≤
      ((Steps.erc20Burn s a amount).readSlot 2).val
    have hSupply : ((Steps.erc20Burn s a amount).readSlot 2).val =
        (s.readSlot 2).val - amount.val := by
      simpa [Steps.erc20Burn, mapState, ContractState.readSlot,
        ContractState.writeMap, ContractState.writeSlot, ContractState.storage] using Core.Uint256.subNoWrap hs
    rw [hSupply]
    simp_rw [erc20Burn_balances hb]
    have hsum := balanceSum_update_delta
      (fun u : Fin (2 ^ 160) => (s.readMap 0 (Core.Address.ofNat u.val)).val)
      (addressIndex a) ((s.readMap 0 a).val - amount.val)
    simp only [address_of_index] at hsum
    have hi := hi.balances_le_supply
    omega
  · exact ((Steps.erc20Burn s a amount).readSlot 2).isLt

theorem tranche_burn_hop_preserves_underlyingTokenConsistency {s t : ContractState}
    {tok a : Address} {amount : Uint256} {v : Unit}
    (hne : s.thisAddress.toNat ≠ tok.toNat) (hi : TokenConsistency s tok 0 2)
    (h : Contract.hopCall tok (Tokens.IdleCDOTranche.burn a amount) s = .success v t) :
    TokenConsistency t tok 0 2 := by
  exact hopCall_preserves_tokenConsistency hne hi
    (fun _ _ _ hp hb => tranche_burn_preserves_activeTokenConsistency hp hb) h

theorem erc20Burn_storageWords (s : ContractState) (a : Address) (amount : Uint256) (k : StorageKey)
    (hslot : k ≠ .slot 2) (huser : k ≠ .map 0 a) :
    (Steps.erc20Burn s a amount).storageWords k = s.storageWords k := by
  simp [Steps.erc20Burn, mapState, ContractState.writeMap, ContractState.writeSlot, hslot, huser]

theorem erc20Burn_addrKeep (s : ContractState) (a : Address) (amount : Uint256) :
    Steps.AddrKeep s (Steps.erc20Burn s a amount) := by
  exact (Steps.AddrKeep.mapState _ _ _ _).trans (Steps.AddrKeep.writeSlot _ _ _)

theorem tranche_burn_hop_protected {s t : ContractState} {tr dst : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.burn dst amount) s = .success v t)
    (k : StorageKey) (ha : ¬ Steps.OwnAlias s.thisAddress.toNat k)
    (hp : Steps.HopKey tr.toNat k)
    (hslot : Steps.toInner s.thisAddress.toNat tr.toNat k ≠ .slot 2)
    (huser : Steps.toInner s.thisAddress.toNat tr.toNat k ≠ .map 0 dst)
    :
    t.storageWords k = s.storageWords k := by
  have hj := Steps.hopCall_effect' (f := fun w => Steps.erc20Burn w dst amount) hne (fun _ _ hb => Steps.tranche_burn_success hb) h
  rw [hj.sw]
  exact Steps.hopEffect_sw k ha hp (erc20Burn_storageWords _ _ _ _ hslot huser)

theorem tranche_burn_hop_rootSlot {s t : ContractState} {tr dst : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.burn dst amount) s = .success v t) (n : Nat) :
    t.readSlot n = s.readSlot n := by
  apply tranche_burn_hop_protected hne h (.slot n)
  all_goals simp [Steps.OwnAlias, Steps.HopKey, Steps.toInner]

theorem tranche_burn_hop_contractSlot {s t : ContractState} {tr dst other : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (ho : s.thisAddress ≠ other)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.burn dst amount) s = .success v t)
    (n : Nat) (hn : n ≠ 2 ∨ other ≠ tr) :
    t.storageWords (.contractSlot other.toNat n) = s.storageWords (.contractSlot other.toNat n) := by
  have hnat : other.toNat ≠ s.thisAddress.toNat := Steps.natne ho.symm
  apply tranche_burn_hop_protected hne h (.contractSlot other.toNat n)
  · simpa [Steps.OwnAlias] using hnat
  · trivial
  all_goals by_cases hc : other.toNat = tr.toNat
  all_goals simp only [Steps.toInner, hc, if_true, if_false]
  all_goals first
    | (simp; done)
    | (rcases hn with hn | hn
       · simpa using hn
       · exact False.elim (hn (Core.Address.toNat_injective _ _ hc)))

theorem tranche_burn_hop_map {s t : ContractState} {tr dst other : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (ho : s.thisAddress ≠ other)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.burn dst amount) s = .success v t)
    (n : Nat) (u : Address) (hn : n ≠ 0 ∨ other ≠ tr) :
    t.storageWords (.scoped other.toNat (.map n u)) = s.storageWords (.scoped other.toNat (.map n u)) := by
  have hnat : other.toNat ≠ s.thisAddress.toNat := Steps.natne ho.symm
  apply tranche_burn_hop_protected hne h (.scoped other.toNat (.map n u))
  · simpa [Steps.OwnAlias] using hnat
  · intro _; rfl
  all_goals by_cases hc : other.toNat = tr.toNat
  all_goals simp only [Steps.toInner, hc, if_true, if_false]
  all_goals first
    | (simp; done)
    | (rcases hn with hn | hn
       · simp [hn]
       · exact False.elim (hn (Core.Address.toNat_injective _ _ hc)))

theorem tranche_burn_hop_map2 {s t : ContractState} {tr dst other : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (ho : s.thisAddress ≠ other)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.burn dst amount) s = .success v t)
    (n : Nat) (a b : Address) :
    t.storageWords (.scoped other.toNat (.map2 n a b)) = s.storageWords (.scoped other.toNat (.map2 n a b)) := by
  have hnat : other.toNat ≠ s.thisAddress.toNat := Steps.natne ho.symm
  apply tranche_burn_hop_protected hne h (.scoped other.toNat (.map2 n a b))
  · simpa [Steps.OwnAlias] using hnat
  · intro _; rfl
  all_goals by_cases hc : other.toNat = tr.toNat <;> simp [Steps.toInner, hc]

theorem tranche_burn_hop_addrKeep {s t : ContractState} {tr dst : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.burn dst amount) s = .success v t) :
    Steps.AddrKeep s t := by
  have hj := Steps.hopCall_effect' (f := fun w => Steps.erc20Burn w dst amount) hne (fun _ _ hb => Steps.tranche_burn_success hb) h
  exact Steps.AddrKeep.of_jrnl
    (Steps.AddrKeep.hop (Steps.natne hne) (erc20Burn_addrKeep _ _ _)) hj

/-- Every successful generated tranche burn preserves deployment obligations.
A tranche may coincide with the underlying or strategy token. -/
theorem tranche_burn_hop_preserves_DeployState {s t : ContractState} {tr dst : Address}
    {amount : Uint256} {v : Unit} (hi : DeployState s) (hne : s.thisAddress ≠ tr)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.burn dst amount) s = .success v t) :
    DeployState t := by
  have ha := tranche_burn_hop_addrKeep hne h
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress (ha.keys (.addr 212) trivial)
  have ht : tokenOf t = tokenOf s := congrArg wordToAddress (ha.keys (.addr 207) trivial)
  have hsupply := tranche_burn_hop_contractSlot hne hi.deployment.cdo.ne_strat h 103 (Or.inl (by decide +kernel))
  have hbal (u : Fin (2 ^ 160)) := tranche_burn_hop_map hne hi.deployment.cdo.ne_strat h 101
    (Core.Address.ofNat u.val) (Or.inl (by decide +kernel))
  refine ⟨deployment_of_keep hi.deployment ha (tranche_burn_hop_rootSlot hne h _), ?_, ?_, ?_, ?_⟩
  · rw [ht]
    by_cases htr : tr = tokenOf s
    · subst tr
      exact tranche_burn_hop_preserves_underlyingTokenConsistency (Steps.natne hi.deployment.cdo.ne_tok) hi.underlying h
    · constructor
      · have hm (u : Fin (2 ^ 160)) := tranche_burn_hop_map hne hi.deployment.cdo.ne_tok h 0
          (Core.Address.ofNat u.val) (Or.inr (Ne.symm htr))
        change (∑ u : Fin (2 ^ 160), (t.storageWords (.scoped (tokenOf s).toNat
          (.map 0 (Core.Address.ofNat u.val)))).val) ≤ (t.storageWords (.contractSlot (tokenOf s).toNat 2)).val
        simp_rw [hm]
        rw [tranche_burn_hop_contractSlot hne hi.deployment.cdo.ne_tok h 2 (Or.inr (Ne.symm htr))]
        exact hi.underlying.balances_le_supply
      · exact (t.storageWords (.contractSlot (tokenOf s).toNat 2)).isLt
  · rw [hst]
    constructor
    · change (∑ u : Fin (2 ^ 160), (t.storageWords (.scoped (strategyOf s).toNat
        (.map 101 (Core.Address.ofNat u.val)))).val) ≤ (t.storageWords (.contractSlot (strategyOf s).toNat 103)).val
      simp_rw [hbal]
      rw [hsupply]
      exact hi.strategy.balances_le_supply
    · exact (t.storageWords (.contractSlot (strategyOf s).toNat 103)).isLt
  · unfold RecoveryInitialized
    rw [hst]
    change t.storageWords (.contractSlot (strategyOf s).toNat 231) ≠ 0
    rw [tranche_burn_hop_contractSlot hne hi.deployment.cdo.ne_strat h 231 (Or.inl (by decide +kernel))]
    exact hi.initialized
  · constructor
    · rw [ht, hst, ha.this_eq, tranche_burn_hop_map2 hne hi.deployment.cdo.ne_tok h]
      exact hi.allowances.underlying_to_strategy
    · rw [hst, ha.this_eq, tranche_burn_hop_map2 hne hi.deployment.cdo.ne_strat h]
      exact hi.allowances.shares_to_strategy
    · rw [ht, hst, ha.this_eq, tranche_burn_hop_map2 hne hi.deployment.cdo.ne_tok h]
      exact hi.allowances.no_reverse_underlying

theorem cdoFixedDeployFrm_trancheBurn (cdo tok strat tr dst : Address) (amount : Uint256)
    (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (Contract.hopCall tr (Tokens.IdleCDOTranche.burn dst amount)) := by
  intro s v t hi h
  have hst : s.thisAddress ≠ tr := by rw [hi.2]; exact hne
  exact cdoFixedDeployFrm_of hi (tranche_burn_hop_addrKeep hst h)
    (tranche_burn_hop_preserves_DeployState hi.1.1 hst h)

end DeploymentClosure
end ParetoCreditVault.Audit.Verity.Source.Invariant
