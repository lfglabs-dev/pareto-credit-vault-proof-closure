import ParetoCreditVault.Audit.Verity.Source.InvariantWitnesses

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy
open ParetoCreditVault.Audit.Common.Exec
open scoped BigOperators
section DeploymentClosure
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- Token calls preserve all deployed address words, including a tranche
address that happens to alias the underlying token. -/
theorem tokenHop_addrKeep {s t : ContractState} {u : Address}
    {bal' : Address → Uint256} {allow' : Address → Address → Uint256}
    (hh : ClaimCore.TokenHop s t u bal' allow') : Steps.AddrKeep s t := by
  refine ⟨hh.hthis, hh.hsender, fun k hk => ?_⟩
  cases k with
  | addr n => exact hh.hplain (.addr n) rfl
  | «scoped» c k =>
    cases k <;> simp only [Steps.IsAddrKey] at hk
    rename_i n
    by_cases hu : c = u.toNat
    · subst c
      exact hh.htk (.addr n) rfl ⟨fun _ => by simp, fun _ _ => by simp⟩
    · exact hh.hok c (.addr n) hk hu
  | _ => simp [Steps.IsAddrKey] at hk

/-- Assemble the deployment predicate after a faithful underlying-token hop.
The balance and allowance postconditions are discharged by actual generated
helper success in the public helper lemmas below. -/
theorem deployState_of_underlyingHop {s t : ContractState}
    {bal' : Address → Uint256} {allow' : Address → Address → Uint256}
    (hi : DeployState s)
    (hh : ClaimCore.TokenHop s t (tokenOf s) bal' allow')
    (ht : TokenConsistency t (tokenOf s) 0 2)
    (hfwd : ClaimCore.uallow t (tokenOf s) s.thisAddress (strategyOf s) = Tokens.ERC20.MAX_UINT256)
    (hrev : ClaimCore.uallow t (tokenOf s) (strategyOf s) s.thisAddress = 0) : DeployState t := by
  have ha := tokenHop_addrKeep hh
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hh.hplain (.addr 212) rfl)
  have htok : tokenOf t = tokenOf s := congrArg wordToAddress
    (hh.hplain (.addr IdleCDOEpochVariant.token.slot) rfl)
  have hct (n : Nat) := hh.hoc (strategyOf s).toNat n
    (Steps.natne hi.deployment.cdo.ne_strat.symm) (Steps.natne hi.deployment.cdo.strat_ne_tok)
  have hcb (k : StorageKey) := hh.hok (strategyOf s).toNat k
    (Steps.natne hi.deployment.cdo.ne_strat.symm) (Steps.natne hi.deployment.cdo.strat_ne_tok)
  refine ⟨deployment_of_keep hi.deployment ha (hh.hslot _), ?_, ?_, ?_, ?_⟩
  · rw [htok]
    exact ht
  · rw [hst]
    constructor
    · have hb (u : Fin (2 ^ 160)) := hcb (.map ERC20Upgradeable._balances.slot (Core.Address.ofNat u.val))
      simp_rw [hb]
      rw [hct]
      exact hi.strategy.balances_le_supply
    · exact (t.storageWords (.contractSlot (strategyOf s).toNat ERC20Upgradeable._totalSupply.slot)).isLt
  · unfold RecoveryInitialized
    rw [hst, hct]
    exact hi.initialized
  · constructor
    · simpa only [htok, hst, hh.hthis, Tokens.ERC20._allowances, ClaimCore.uallow] using hfwd
    · rw [hst, hh.hthis, hcb]
      exact hi.allowances.shares_to_strategy
    · simpa only [htok, hst, hh.hthis, Tokens.ERC20._allowances, ClaimCore.uallow] using hrev

/-- Every successful CDO SafeERC20 transfer preserves the entire corrected
deployment predicate. Token separation comes from deployment wiring. -/
theorem cdo_safeTransfer_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {dst : Address} {amount : Uint256} {v : Unit}
    (hi : DeployState s)
    (h : IdleCDOCreditVault._safeTransfer ctx (tokenOf s) dst amount s = .success v t) : DeployState t := by
  have hs : IdleCreditVault._safeTransfer ctx (tokenOf s) dst amount s = .success v t := by
    simpa only [IdleCDOCreditVault._safeTransfer, IdleCreditVault._safeTransfer] using h
  have hne := Steps.natne hi.deployment.cdo.ne_tok
  obtain ⟨_, _, hh⟩ := ClaimCore.safeTransfer_spec hne hs
  apply deployState_of_underlyingHop hi hh (safeTransfer_preserves_tokenConsistency hne hi.underlying hs)
  · rw [safeTransfer_preserves_allowance hne hs]
    exact hi.allowances.underlying_to_strategy
  · rw [safeTransfer_preserves_allowance hne hs]
    exact hi.allowances.no_reverse_underlying

/-- Every successful CDO SafeERC20 transferFrom preserves both full-domain
token worlds and the deployed MAX/MAX/zero allowances, even if caller roles
alias an allowance owner or spender. -/
theorem cdo_safeTransferFrom_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {src dst : Address} {amount : Uint256} {v : Unit}
    (hi : DeployState s)
    (h : IdleCDOCreditVault._safeTransferFrom ctx (tokenOf s) src dst amount s = .success v t) : DeployState t := by
  have hs : IdleCreditVault._safeTransferFrom ctx (tokenOf s) src dst amount s = .success v t := by
    simpa only [IdleCDOCreditVault._safeTransferFrom, IdleCreditVault._safeTransferFrom] using h
  have hne := Steps.natne hi.deployment.cdo.ne_tok
  obtain ⟨_, _, _, _, hh⟩ := ClaimCore.safeTransferFrom_spec hne hs
  apply deployState_of_underlyingHop hi hh (safeTransferFrom_preserves_tokenConsistency hne hi.underlying hs)
  · exact safeTransferFrom_preserves_extreme_allowance hne (Or.inr rfl)
      hi.allowances.underlying_to_strategy hs
  · exact safeTransferFrom_preserves_extreme_allowance hne (Or.inl rfl)
      hi.allowances.no_reverse_underlying hs


/-- A CDO transition which leaves parked token/storage worlds and deployed
address words unchanged preserves every corrected deployment component. -/
theorem deployState_of_parkedKeep {s t : ContractState} (hi : DeployState s)
    (ha : Steps.AddrKeep s t)
    (hp : t.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot =
      s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot)
    (hc : ∀ c n, t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n))
    (hk : ∀ c k, t.storageWords (.scoped c k) = s.storageWords (.scoped c k)) : DeployState t := by
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress (ha.keys (.addr 212) trivial)
  have htok : tokenOf t = tokenOf s := congrArg wordToAddress
    (ha.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
  refine ⟨deployment_of_keep hi.deployment ha hp, ?_, ?_, ?_, ?_⟩
  · rw [htok]
    constructor
    · simp_rw [hk]; rw [hc]; exact hi.underlying.balances_le_supply
    · exact (t.storageWords (.contractSlot (tokenOf s).toNat Tokens.ERC20._totalSupply.slot)).isLt
  · rw [hst]
    constructor
    · simp_rw [hk]; rw [hc]; exact hi.strategy.balances_le_supply
    · exact (t.storageWords (.contractSlot (strategyOf s).toNat ERC20Upgradeable._totalSupply.slot)).isLt
  · unfold RecoveryInitialized
    rw [hst, hc]
    exact hi.initialized
  · constructor
    · rw [htok, hst, ha.this_eq, hk]
      exact hi.allowances.underlying_to_strategy
    · rw [hst, ha.this_eq, hk]
      exact hi.allowances.shares_to_strategy
    · rw [htok, hst, ha.this_eq, hk]
      exact hi.allowances.no_reverse_underlying

/-- Fixed address parameters allow Hoare composition through address reads
without assuming a token/strategy configuration of intermediate states. -/
def cdoDeployFrm (tok strat : Address) : Frm where
  R := Steps.AddrKeep
  I := fun s => DeployState s ∧ tokenOf s = tok ∧ strategyOf s = strat
  refl := Steps.AddrKeep.refl
  trans := Steps.AddrKeep.trans

theorem cdoDeployFrm_of {tok strat : Address} {s t : ContractState}
    (hi : (cdoDeployFrm tok strat).I s) (ha : Steps.AddrKeep s t) (hd : DeployState t) :
    (cdoDeployFrm tok strat).R s t ∧ (cdoDeployFrm tok strat).I t := by
  refine ⟨ha, hd, ?_, ?_⟩
  · exact (congrArg wordToAddress (ha.keys (.addr IdleCDOEpochVariant.token.slot) trivial)).trans hi.2.1
  · exact (congrArg wordToAddress (ha.keys (.addr 212) trivial)).trans hi.2.2

theorem cdoDeployFrm_writeSlot (tok strat : Address) (n : Nat) (v : Uint256)
    (hn : n ≠ IdleCDOEpochVariant.isProgrammableBorrower.slot) :
    ∀ s, (cdoDeployFrm tok strat).I s → (cdoDeployFrm tok strat).R s (s.writeSlot n v) ∧
      (cdoDeployFrm tok strat).I (s.writeSlot n v) := by
  intro s hi
  have ha := Steps.AddrKeep.writeSlot s n v
  apply cdoDeployFrm_of hi ha
  apply deployState_of_parkedKeep hi.1 ha
  · exact ContractState.readSlot_writeSlot_other s (Ne.symm hn) v
  · intro c m; simp [ContractState.writeSlot]
  · intro c k; simp [ContractState.writeSlot]

theorem cdoDeployFrm_mapState (tok strat : Address) (n : Nat) (a : Address) (v : Uint256) :
    ∀ s, (cdoDeployFrm tok strat).I s → (cdoDeployFrm tok strat).R s (mapState s n a v) ∧
      (cdoDeployFrm tok strat).I (mapState s n a v) := by
  intro s hi
  have ha := Steps.AddrKeep.mapState s n a v
  apply cdoDeployFrm_of hi ha
  apply deployState_of_parkedKeep hi.1 ha
  · exact mapState_readSlot s n a v _
  · intro c m; simp [mapState, ContractState.writeMap]
  · intro c k; simp [mapState, ContractState.writeMap]

theorem cdoDeployFrm_withCallsRd (tok strat : Address) :
    ∀ s c r, (cdoDeployFrm tok strat).I s → (cdoDeployFrm tok strat).R s (withCallsRd s c r) ∧
      (cdoDeployFrm tok strat).I (withCallsRd s c r) := by
  intro s c r hi
  have ha : Steps.AddrKeep s (withCallsRd s c r) := ⟨rfl, rfl, fun _ _ => rfl⟩
  exact cdoDeployFrm_of hi ha (deployState_of_parkedKeep hi.1 ha rfl (fun _ _ => rfl) (fun _ _ => rfl))

theorem cdoDeployFrm_withEvent (tok strat : Address) :
    ∀ s e, (cdoDeployFrm tok strat).I s → (cdoDeployFrm tok strat).R s (withEvent s e) ∧
      (cdoDeployFrm tok strat).I (withEvent s e) := by
  intro s e hi
  have ha : Steps.AddrKeep s (withEvent s e) := ⟨rfl, rfl, fun _ _ => rfl⟩
  exact cdoDeployFrm_of hi ha (deployState_of_parkedKeep hi.1 ha rfl (fun _ _ => rfl) (fun _ _ => rfl))

theorem cdoDeployFrm_viewRet (tok strat : Address) :
    ∀ s t, (cdoDeployFrm tok strat).I s → (cdoDeployFrm tok strat).R s (viewRet s t) ∧
      (cdoDeployFrm tok strat).I (viewRet s t) := by
  intro s t hi
  have ha : Steps.AddrKeep s (viewRet s t) := ⟨rfl, rfl, fun _ _ => rfl⟩
  exact cdoDeployFrm_of hi ha (deployState_of_parkedKeep hi.1 ha rfl (fun _ _ => rfl) (fun _ _ => rfl))

theorem cdoDeployFrm_mulI (tok strat : Address) (a b : Core.Int256) :
    Hoare (cdoDeployFrm tok strat) (Stdlib.Math.mulPanic a b : Contract Core.Int256) :=
  Hoare.stateless (fun _ _ _ h => (mulI_success.mp h).2)

theorem cdoDeployFrm_divI (tok strat : Address) (a b : Core.Int256) :
    Hoare (cdoDeployFrm tok strat) (Stdlib.Math.divPanic a b : Contract Core.Int256) :=
  Hoare.stateless (fun _ _ _ h => (divI_success h).2.2.2)

theorem cdoDeployFrm_safeTransfer (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (dst : Address) (amount : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault._safeTransfer ctx tok dst amount) := by
  intro s v t hi h
  rw [← hi.2.1] at h
  have hs : IdleCreditVault._safeTransfer ctx (tokenOf s) dst amount s = .success v t := by
    simpa only [IdleCDOCreditVault._safeTransfer, IdleCreditVault._safeTransfer] using h
  have hh := (ClaimCore.safeTransfer_spec (Steps.natne hi.1.deployment.cdo.ne_tok) hs).2.2
  exact cdoDeployFrm_of hi (tokenHop_addrKeep hh) (cdo_safeTransfer_preserves_DeployState hi.1 h)

theorem cdoDeployFrm_safeTransferFrom (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (src dst : Address) (amount : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault._safeTransferFrom ctx tok src dst amount) := by
  intro s v t hi h
  rw [← hi.2.1] at h
  have hs : IdleCreditVault._safeTransferFrom ctx (tokenOf s) src dst amount s = .success v t := by
    simpa only [IdleCDOCreditVault._safeTransferFrom, IdleCreditVault._safeTransferFrom] using h
  have hh := (ClaimCore.safeTransferFrom_spec (Steps.natne hi.1.deployment.cdo.ne_tok) hs).2.2.2.2
  exact cdoDeployFrm_of hi (tokenHop_addrKeep hh) (cdo_safeTransferFrom_preserves_DeployState hi.1 h)

theorem cdoDeployFrm_transferUnderlyingsFrom (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (src dst : Address) (amount : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault._transferUnderlyingsFrom ctx src dst amount) := by
  simp only [IdleCDOCreditVault._transferUnderlyingsFrom]
  repeat' hoare_step
  obtain ⟨s, hi, he⟩ := ha
  have hat : a = tok := he.trans hi.2.1
  rw [hat]
  exact cdoDeployFrm_safeTransferFrom _ _ _ _ _ _

theorem cdoDeployFrm_transferUnderlyings (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (dst : Address) (amount : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault._transferUnderlyings ctx dst amount) := by
  simp only [IdleCDOCreditVault._transferUnderlyings]
  repeat' hoare_step
  obtain ⟨s, hi, he⟩ := ha
  have hat : a = tok := he.trans hi.2.1
  rw [hat]
  exact cdoDeployFrm_safeTransfer _ _ _ _ _


/-- Management accrual mutates only CDO accounting scalars. All token
worlds, approvals and recovery initialization remain deployed. -/
theorem cdoDeployFrm_accrueManagementFee (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault._accrueManagementFee ctx) := by
  simp -zeta only [IdleCDOCreditVault._accrueManagementFee,
    IdleCDOCreditVault._managedContractValue, IdleCDOCreditVault._contractTokenBalance,
    IdleCDOCreditVault._calculateManagementFee, IdleCDOCreditVault._strategyEpochNumber]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact cdoDeployFrm_writeSlot _ _ _ _ (by decide +kernel)
    | exact cdoDeployFrm_withCallsRd _ _
    | exact cdoDeployFrm_viewRet _ _

theorem cdoDeployFrm_getContractValue (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault.getContractValue ctx) := by
  simp only [IdleCDOCreditVault.getContractValue, IdleCDOCreditVault._erc20BalanceOf]
  repeat' hoare_step
  all_goals exact cdoDeployFrm_withCallsRd _ _

theorem cdoDeployFrm_virtualPriceAux (tok strat tr : Address)
    (nav lastNav lastTrancheNav split : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault._virtualPriceAux tr nav lastNav lastTrancheNav split) := by
  simp -zeta only [IdleCDOCreditVault._virtualPriceAux, IdleCDOCreditVault._trancheSupply,
    IdleCDOCreditVault._tranchePrice, IdleCDOCreditVault._performanceFee]
  repeat' (first | exact cdoDeployFrm_mulI _ _ _ _ | exact cdoDeployFrm_divI _ _ _ _ | apply_assumption | hoare_jp | hoare_step)
  all_goals first | exact cdoDeployFrm_withCallsRd _ _ | exact cdoDeployFrm_viewRet _ _


end DeploymentClosure
end ParetoCreditVault.Audit.Verity.Source.Invariant
