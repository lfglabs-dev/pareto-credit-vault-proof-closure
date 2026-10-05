import ParetoCreditVault.Audit.Verity.Source.InvFinalizeCdoHop

/-!
INV-1 track I-c, iteration 3, part (2c): `ReserveBound` and
`StrategySelfAllowanceZero` after the generated public `finalizeDefault`,
from `FinalizeInvD` and the (current, unguarded) collected clause.
-/

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps StepsCdo DepositClosure

/-- Tail transport: the post-state words of the strategy world and of the
underlying token equal those of the hop exit `m`. -/
theorem finalize_tail_word {d z t : ContractState} {strat tok : Address} {bb : Uint256}
    (hne : d.thisAddress ≠ strat)
    (hj : Jrnl (defaultAprState (defaultEpochTail (forcedAccountingState
      (defaultAccountingSeed (d.exitHop z d.thisAddress strat) strat bb) strat tok)) strat) t)
    (k : StorageKey) (hk : k = .contractSlot strat.toNat 222 ∨ ∃ c k', k = .scoped c k' ∧ c ≠ strat.toNat ∧
      c ≠ d.thisAddress.toNat) :
    t.storageWords k = (d.exitHop z d.thisAddress strat).storageWords k := by
  rw [hj.sw]
  have hthis : (defaultEpochTail (forcedAccountingState
      (defaultAccountingSeed (d.exitHop z d.thisAddress strat) strat bb) strat tok)).thisAddress =
      d.thisAddress := by
    simp [defaultEpochTail,ContractState.writeSlot,ContractState.withStorageWords,
      forcedAccountingState_this,defaultAccountingSeed,ContractState.exitHop]
  rcases hk with rfl | ⟨c,k',rfl,hc1,hc2⟩
  · rw [defaultAprState_keep _ (by rw [hthis]; exact hne)
      (by simp only [OwnAlias,hthis]; exact (natne hne).symm)
      (by simp [HopKey])
      (by simp [toInner,IdleCreditVault.unscaledApr,IdleCreditVault.lastApr])]
    rw [defaultEpochTail_contractSlot,forcedAccountingState_contractSlot,defaultAccountingSeed_contractSlot]
  · rw [defaultAprState_keep _ (by rw [hthis]; exact hne)
      (by simp [OwnAlias,hthis,hc2])
      (by simp [HopKey,hc1])
      (by simp [toInner,hc1])]
    rw [defaultEpochTail_scoped,forcedAccountingState_scoped,defaultAccountingSeed_scoped]


/-- The donated-asset skim moves only underlying-token words. -/
theorem skimState_keep (a : ContractState) (tok : Address) (k : StorageKey)
    (hne : a.thisAddress ≠ a.readAddrSlot Steps.tokenAddrSlot)
    (hk : ¬ OwnAlias a.thisAddress.toNat k)
    (hp : HopKey (a.readAddrSlot Steps.tokenAddrSlot).toNat k)
    (hw : ∀ x n, toInner a.thisAddress.toNat (a.readAddrSlot Steps.tokenAddrSlot).toNat k ≠ .map n x) :
    (skimState a tok).storageWords k = a.storageWords k := by
  unfold skimState underlyingsToState
  split
  · rfl
  · apply hopEffect_sw k hk hp
    simp only [erc20TransferState,erc20Move,mapState,ContractState.writeMap]
    simp [hw]


set_option maxHeartbeats 8000000 in
/-- Task 2, `ReserveBound` with recovery inflow, CDO world: from `ClosureInvD`
(DeployState, ReserveBound), `StrategySelfAllowanceZero` and the collected
clause, ReserveBound holds after the generated public `finalizeDefault`. -/
theorem cdo_finalizeDefault_preserves_ReserveBound {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount : Uint256} {source : Address}
    (hi : FinalizeInvD s) (hcol : CollectedInstantReserveBacking s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) :
    ReserveBound t := by
  have hD : DeployState s := hi.1.1.1.1.1
  have hw := hD.deployment
  have hI := deployment_cdoFrm hw (fun _ => True)
  obtain ⟨a,d,z,bb,hA,hS,hskim,hdthis,hAC,hAU,hz,hT⟩ := finalizeDefault_success_hop href hI hw.cdo h
  have hRt := (finalizeDefault_frame (strategyOf s) (tokenOf s) ctx amount source
    s () t (deployment_cdoFrm hw FinalizeCdoKeep) h).1
  have hst : strategyOf t = strategyOf s := by unfold strategyOf; rw [hRt.addr_eq]
  have htk : tokenOf t = tokenOf s := by unfold tokenOf; rw [hRt.addr_eq]
  have hAa : a.storageWords = s.storageWords := hA.sw
  have hathis : a.thisAddress = s.thisAddress := by rw [hA]
  -- skim: generated cash frame on the actual call (a ⊢ d)
  have hta : tokenOf a = tokenOf s := by
    unfold tokenOf; simp [ContractState.readAddrSlot,ContractState.storageAddr,hAa]
  have hsa : strategyOf a = strategyOf s := by
    unfold strategyOf; simp [ContractState.readAddrSlot,ContractState.storageAddr,hAa]
  have hDa : DeployState a := by
    have hk : AddrKeep s a := ⟨hathis, by rw [hA], fun k _ => by rw [hAa]⟩
    refine ⟨deployment_of_keep hw hk (by simp [ContractState.readSlot,ContractState.storage,hAa]),
      ?_,?_,?_,?_⟩
    · rw [hta]; constructor
      · simpa only [ContractState.readMap,ContractState.storageMap,ContractState.readSlot,
          ContractState.storage,hAa] using hD.underlying.balances_le_supply
      · exact (a.storageWords _).isLt
    · rw [hsa]; constructor
      · simpa only [ContractState.readMap,ContractState.storageMap,ContractState.readSlot,
          ContractState.storage,hAa] using hD.strategy.balances_le_supply
      · exact (a.storageWords _).isLt
    · unfold RecoveryInitialized; rw [hsa, hAa]; exact hD.initialized
    · obtain ⟨x1,x2,x3⟩ := hD.allowances
      exact ⟨by rw [hta,hsa,hAa,hathis]; exact x1, by rw [hsa,hAa,hathis]; exact x2,
        by rw [hta,hsa,hAa,hathis]; exact x3⟩
  have hc := cashFrm_epoch_skimDonatedAssets (tokenOf s) (strategyOf s) ctx a () d ⟨hDa,hta,hsa⟩ hskim
  have hdS : d.storageWords = (skimState a (tokenOf s)).storageWords := hS.sw
  have hwc := hw.cdo
  have hSn : (strategyOf s).toNat ≠ s.thisAddress.toNat := natne hwc.ne_strat.symm
  have hUn : (tokenOf s).toNat ≠ s.thisAddress.toNat := natne hwc.ne_tok.symm
  have hSU : (strategyOf s).toNat ≠ (tokenOf s).toNat := natne hwc.strat_ne_tok
  have haTok : a.readAddrSlot Steps.tokenAddrSlot = tokenOf s := by
    rw [← hta]; rfl
  have hane : a.thisAddress ≠ a.readAddrSlot Steps.tokenAddrSlot := by
    rw [haTok, hathis]; exact hwc.ne_tok
  -- d-side words
  have hd222 : d.storageWords (.contractSlot (strategyOf s).toNat 222) =
      s.storageWords (.contractSlot (strategyOf s).toNat 222) := by
    rw [hdS, skimState_keep a _ _ hane (by simp [OwnAlias,hathis,hSn])
      (by simp [HopKey]) (by intro x n; simp [toInner,haTok,hSU])]
    rw [hAa]
  have hdKey (k : StorageKey) : d.storageWords (.scoped (strategyOf s).toNat k) =
      s.storageWords (.scoped (strategyOf s).toNat k) := by
    rw [hdS, skimState_keep a _ _ hane (by simp [OwnAlias,hathis,hSn])
      (by simp [HopKey,haTok,hSU]) (by intro x n; simp [toInner,haTok,hSU])]
    rw [hAa]
  have hdTotal : d.storageWords (.contractSlot (tokenOf s).toNat 2) =
      s.storageWords (.contractSlot (tokenOf s).toNat 2) := by
    rw [hdS, skimState_keep a _ _ hane (by simp [OwnAlias,hathis,hUn])
      (by simp [HopKey]) (by intro x n; simp [toInner,haTok])]
    rw [hAa]
  have hdcash : (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
      (d.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val := by
    have := hc.1.2
    simpa [cashOf,ClaimCore.ubal,hAa] using this
  -- strategy hop
  set e := d.enterHop d.thisAddress (strategyOf s)
  have heThis : e.thisAddress = strategyOf s := rfl
  have hdne : d.thisAddress ≠ strategyOf s := by rw [hdthis]; exact hwc.ne_strat
  have hrefE : RefinesPareto ctx (e.readAddrSlot 205) e.thisAddress (e.readAddrSlot 204) := by
    rw [hAC, hAU, heThis, hdthis]; exact href
  have hneE : e.thisAddress ≠ e.readAddrSlot 205 := by rw [hAC, heThis, hdthis]; exact hwc.ne_strat.symm
  have hSUE : e.thisAddress.toNat ≠ (e.readAddrSlot 204).toNat := by rw [hAU, heThis]; exact hSU
  have eTok (k : StorageKey) : e.storageWords (.scoped (tokenOf s).toNat k) =
      d.storageWords (.scoped (tokenOf s).toNat k) := by
    simp [e,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
      (natne hdne), hdthis, hUn]
  have eSlot (n : Nat) : e.readSlot n = d.storageWords (.contractSlot (strategyOf s).toNat n) := by
    simp [e,ContractState.readSlot,ContractState.storage,ContractState.enterHop,
      ContractState.switchSlotWorld,ContractState.withStorageWords]
  have ePlain (k : StorageKey) (hk : k.isPlainNonSlot = true) :
      e.storageWords k = d.storageWords (.scoped (strategyOf s).toNat k) :=
    ClaimCore.enterHop_plainNonSlot d _ _ k hk
  have hTokE : Recovery1Full.TokenConsistent e (e.readAddrSlot 204) := by
    rw [hAU]; constructor
    · simp only [ContractState.readMap,ContractState.storageMap,ContractState.readSlot,
        ContractState.storage,Tokens.ERC20._balances,Tokens.ERC20._totalSupply]
      have hDd := hc.2.1
      have hdt : tokenOf d = tokenOf s := hc.2.2.1
      have hb := hDd.underlying.balances_le_supply
      rw [hdt] at hb
      have eSup : e.storageWords (.contractSlot (tokenOf s).toNat 2) =
          d.storageWords (.contractSlot (tokenOf s).toNat 2) := by
        simp [e,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords, hSU.symm]
        intro hx; exact absurd (hx.trans hdthis) hwc.ne_tok.symm
      simp_rw [eTok]
      rw [eSup]
      simpa only [ContractState.readMap,ContractState.storageMap,ContractState.readSlot,
        ContractState.storage,Tokens.ERC20._balances,Tokens.ERC20._totalSupply] using hb
    · exact (e.storageWords _).isLt
  have hselfE : ClaimCore.uallow e (e.readAddrSlot 204) e.thisAddress e.thisAddress = 0 := by
    rw [hAU, heThis]
    change e.storageWords (.scoped (tokenOf s).toNat (.map2 1 (strategyOf s) (strategyOf s))) = 0
    rw [eTok, hdS, skimState_keep a _ _ hane (by simp [OwnAlias,hathis,hUn])
      (by simp [HopKey,haTok,StorageKey.isPlainNonSlot]) (by intro x n; simp [toInner,haTok])]
    rw [hAa]; exact hi.2
  have hcashE : ClaimCore.ubal e (e.readAddrSlot 204) e.thisAddress =
      d.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s))) := by
    rw [hAU, heThis]; exact eTok _
  have hresE : (e.readSlot 222).val ≤ (ClaimCore.ubal e (e.readAddrSlot 204) e.thisAddress).val := by
    rw [hcashE, eSlot, hd222]
    exact le_trans hi.1.1.1.1.2.reserve hdcash
  have hcolE : e.readSlot 212 ≠ 0 →
      (e.readSlot 222).val + ((e.readMapUint 229 (e.readSlot 216)).val - (e.readSlot 212).val) ≤
        (ClaimCore.ubal e (e.readAddrSlot 204) e.thisAddress).val := by
    rw [hcashE, eSlot, eSlot, eSlot, hd222]
    intro hz
    have h212 : d.storageWords (.contractSlot (strategyOf s).toNat 212) =
        s.storageWords (.contractSlot (strategyOf s).toNat 212) := by
      rw [hdS, skimState_keep a _ _ hane (by simp [OwnAlias,hathis,hSn])
        (by simp [HopKey]) (by intro x n; simp [toInner,haTok,hSU])]
      rw [hAa]
    have h216 : d.storageWords (.contractSlot (strategyOf s).toNat 216) =
        s.storageWords (.contractSlot (strategyOf s).toNat 216) := by
      rw [hdS, skimState_keep a _ _ hane (by simp [OwnAlias,hathis,hSn])
        (by simp [HopKey]) (by intro x n; simp [toInner,haTok,hSU])]
      rw [hAa]
    have h229 : e.readMapUint 229 (s.storageWords (.contractSlot (strategyOf s).toNat 216)) =
        s.storageWords (.scoped (strategyOf s).toNat
          (.mapUint 229 (s.storageWords (.contractSlot (strategyOf s).toNat 216)))) := by
      change e.storageWords _ = _
      rw [ePlain _ rfl, hdKey]
    rw [h212, h216, h229]
    rw [h212] at hz
    have hcs := (hcol (by intro h0; exact hz (Core.Uint256.ext h0))).2
    exact le_trans hcs hdcash
  have hR := Recovery1Full.successful_reserve_bound hrefE hneE hSUE hTokE hselfE hresE hcolE hz
  -- transport to t
  have ht222 : t.storageWords (.contractSlot (strategyOf s).toNat 222) = z.readSlot 222 := by
    rw [finalize_tail_word hdne hT _ (Or.inl rfl)]
    exact ClaimCore.exitHop_contractSlot_callee d z d.thisAddress (strategyOf s) (natne hdne) 222
  have htcash : t.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s))) =
      ClaimCore.ubal z (e.readAddrSlot 204) e.thisAddress := by
    rw [finalize_tail_word hdne hT _ (Or.inr ⟨_,_,rfl,hSU.symm,by rw [hdthis]; exact hUn⟩)]
    rw [hAU, heThis]
    simp [ClaimCore.ubal,ContractState.exitHop,ContractState.switchSlotWorld,
      ContractState.withStorageWords,hSU.symm]
  unfold ReserveBound
  simp only [IdleCreditVault.defaultRecoveryReserve,Tokens.ERC20._balances]
  rw [hst, htk, ht222, htcash]
  exact hR

set_option maxHeartbeats 8000000 in
/-- Task 3, finalization entry, CDO world: the strategy self-allowance row
stays zero across the generated public `finalizeDefault`. -/
theorem cdo_finalizeDefault_preserves_selfAllowance {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount : Uint256} {source : Address}
    (hi : FinalizeInvD s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) :
    StrategySelfAllowanceZero t := by
  have hD : DeployState s := hi.1.1.1.1.1
  have hw := hD.deployment
  have hI := deployment_cdoFrm hw (fun _ => True)
  obtain ⟨a,d,z,bb,hA,hS,hskim,hdthis,hAC,hAU,hz,hT⟩ := finalizeDefault_success_hop href hI hw.cdo h
  have hRt := (finalizeDefault_frame (strategyOf s) (tokenOf s) ctx amount source
    s () t (deployment_cdoFrm hw FinalizeCdoKeep) h).1
  have hst : strategyOf t = strategyOf s := by unfold strategyOf; rw [hRt.addr_eq]
  have htk : tokenOf t = tokenOf s := by unfold tokenOf; rw [hRt.addr_eq]
  have hAa : a.storageWords = s.storageWords := hA.sw
  have hathis : a.thisAddress = s.thisAddress := by rw [hA]
  -- skim: generated cash frame on the actual call (a ⊢ d)
  have hta : tokenOf a = tokenOf s := by
    unfold tokenOf; simp [ContractState.readAddrSlot,ContractState.storageAddr,hAa]
  have hsa : strategyOf a = strategyOf s := by
    unfold strategyOf; simp [ContractState.readAddrSlot,ContractState.storageAddr,hAa]
  have hDa : DeployState a := by
    have hk : AddrKeep s a := ⟨hathis, by rw [hA], fun k _ => by rw [hAa]⟩
    refine ⟨deployment_of_keep hw hk (by simp [ContractState.readSlot,ContractState.storage,hAa]),
      ?_,?_,?_,?_⟩
    · rw [hta]; constructor
      · simpa only [ContractState.readMap,ContractState.storageMap,ContractState.readSlot,
          ContractState.storage,hAa] using hD.underlying.balances_le_supply
      · exact (a.storageWords _).isLt
    · rw [hsa]; constructor
      · simpa only [ContractState.readMap,ContractState.storageMap,ContractState.readSlot,
          ContractState.storage,hAa] using hD.strategy.balances_le_supply
      · exact (a.storageWords _).isLt
    · unfold RecoveryInitialized; rw [hsa, hAa]; exact hD.initialized
    · obtain ⟨x1,x2,x3⟩ := hD.allowances
      exact ⟨by rw [hta,hsa,hAa,hathis]; exact x1, by rw [hsa,hAa,hathis]; exact x2,
        by rw [hta,hsa,hAa,hathis]; exact x3⟩
  have hc := cashFrm_epoch_skimDonatedAssets (tokenOf s) (strategyOf s) ctx a () d ⟨hDa,hta,hsa⟩ hskim
  have hdS : d.storageWords = (skimState a (tokenOf s)).storageWords := hS.sw
  have hwc := hw.cdo
  have hSn : (strategyOf s).toNat ≠ s.thisAddress.toNat := natne hwc.ne_strat.symm
  have hUn : (tokenOf s).toNat ≠ s.thisAddress.toNat := natne hwc.ne_tok.symm
  have hSU : (strategyOf s).toNat ≠ (tokenOf s).toNat := natne hwc.strat_ne_tok
  have haTok : a.readAddrSlot Steps.tokenAddrSlot = tokenOf s := by
    rw [← hta]; rfl
  have hane : a.thisAddress ≠ a.readAddrSlot Steps.tokenAddrSlot := by
    rw [haTok, hathis]; exact hwc.ne_tok
  -- d-side words
  have hd222 : d.storageWords (.contractSlot (strategyOf s).toNat 222) =
      s.storageWords (.contractSlot (strategyOf s).toNat 222) := by
    rw [hdS, skimState_keep a _ _ hane (by simp [OwnAlias,hathis,hSn])
      (by simp [HopKey]) (by intro x n; simp [toInner,haTok,hSU])]
    rw [hAa]
  have hdKey (k : StorageKey) : d.storageWords (.scoped (strategyOf s).toNat k) =
      s.storageWords (.scoped (strategyOf s).toNat k) := by
    rw [hdS, skimState_keep a _ _ hane (by simp [OwnAlias,hathis,hSn])
      (by simp [HopKey,haTok,hSU]) (by intro x n; simp [toInner,haTok,hSU])]
    rw [hAa]
  have hdTotal : d.storageWords (.contractSlot (tokenOf s).toNat 2) =
      s.storageWords (.contractSlot (tokenOf s).toNat 2) := by
    rw [hdS, skimState_keep a _ _ hane (by simp [OwnAlias,hathis,hUn])
      (by simp [HopKey]) (by intro x n; simp [toInner,haTok])]
    rw [hAa]
  have hdcash : (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
      (d.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val := by
    have := hc.1.2
    simpa [cashOf,ClaimCore.ubal,hAa] using this
  -- strategy hop
  set e := d.enterHop d.thisAddress (strategyOf s)
  have heThis : e.thisAddress = strategyOf s := rfl
  have hdne : d.thisAddress ≠ strategyOf s := by rw [hdthis]; exact hwc.ne_strat
  have hrefE : RefinesPareto ctx (e.readAddrSlot 205) e.thisAddress (e.readAddrSlot 204) := by
    rw [hAC, hAU, heThis, hdthis]; exact href
  have hneE : e.thisAddress ≠ e.readAddrSlot 205 := by rw [hAC, heThis, hdthis]; exact hwc.ne_strat.symm
  have hSUE : e.thisAddress.toNat ≠ (e.readAddrSlot 204).toNat := by rw [hAU, heThis]; exact hSU
  have eTok (k : StorageKey) : e.storageWords (.scoped (tokenOf s).toNat k) =
      d.storageWords (.scoped (tokenOf s).toNat k) := by
    simp [e,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
      (natne hdne), hdthis, hUn]
  have eSlot (n : Nat) : e.readSlot n = d.storageWords (.contractSlot (strategyOf s).toNat n) := by
    simp [e,ContractState.readSlot,ContractState.storage,ContractState.enterHop,
      ContractState.switchSlotWorld,ContractState.withStorageWords]
  have ePlain (k : StorageKey) (hk : k.isPlainNonSlot = true) :
      e.storageWords k = d.storageWords (.scoped (strategyOf s).toNat k) :=
    ClaimCore.enterHop_plainNonSlot d _ _ k hk
  have hTokE : Recovery1Full.TokenConsistent e (e.readAddrSlot 204) := by
    rw [hAU]; constructor
    · simp only [ContractState.readMap,ContractState.storageMap,ContractState.readSlot,
        ContractState.storage,Tokens.ERC20._balances,Tokens.ERC20._totalSupply]
      have hDd := hc.2.1
      have hdt : tokenOf d = tokenOf s := hc.2.2.1
      have hb := hDd.underlying.balances_le_supply
      rw [hdt] at hb
      have eSup : e.storageWords (.contractSlot (tokenOf s).toNat 2) =
          d.storageWords (.contractSlot (tokenOf s).toNat 2) := by
        simp [e,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords, hSU.symm]
        intro hx; exact absurd (hx.trans hdthis) hwc.ne_tok.symm
      simp_rw [eTok]
      rw [eSup]
      simpa only [ContractState.readMap,ContractState.storageMap,ContractState.readSlot,
        ContractState.storage,Tokens.ERC20._balances,Tokens.ERC20._totalSupply] using hb
    · exact (e.storageWords _).isLt
  have hselfE : ClaimCore.uallow e (e.readAddrSlot 204) e.thisAddress e.thisAddress = 0 := by
    rw [hAU, heThis]
    change e.storageWords (.scoped (tokenOf s).toNat (.map2 1 (strategyOf s) (strategyOf s))) = 0
    rw [eTok, hdS, skimState_keep a _ _ hane (by simp [OwnAlias,hathis,hUn])
      (by simp [HopKey,haTok,StorageKey.isPlainNonSlot]) (by intro x n; simp [toInner,haTok])]
    rw [hAa]; exact hi.2
  have hA2 := Recovery1Full.successful_self_allowance_zero hrefE hneE hSUE hselfE hz
  rw [hAU, heThis] at hA2
  unfold StrategySelfAllowanceZero
  rw [hst, htk, finalize_tail_word hdne hT _ (Or.inr ⟨_,_,rfl,hSU.symm,by rw [hdthis]; exact hUn⟩)]
  simpa [ClaimCore.uallow,ContractState.exitHop,ContractState.switchSlotWorld,
    ContractState.withStorageWords,hSU.symm,Tokens.ERC20._allowances] using hA2



set_option maxHeartbeats 8000000 in
/-- Strategy-world frame of the public `finalizeDefault`: every strategy word
not written by the recovery (`RecoveryFinalKey`) and not a strategy-share
balance row is unchanged. Covers LossPriceEpochs (230, 216) and receipts. -/
theorem cdo_finalizeDefault_strategy_frame {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount : Uint256} {source : Address}
    (hD : DeployState s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t)
    (k : StorageKey) (hk : k.isPlainNonSlot = true)
    (hkeep : ¬ RecoveryFinalKey s.thisAddress k) :
    t.storageWords (.scoped (strategyOf s).toNat k) = s.storageWords (.scoped (strategyOf s).toNat k) := by
  have hw := hD.deployment
  have hwc := hw.cdo
  have hI := deployment_cdoFrm hw (fun _ => True)
  obtain ⟨a,d,z,bb,hA,hS,hskim,hdthis,hAC,hAU,hz,hT⟩ := finalizeDefault_success_hop href hI hwc h
  have hAa : a.storageWords = s.storageWords := hA.sw
  have hathis : a.thisAddress = s.thisAddress := by rw [hA]
  have hdS : d.storageWords = (skimState a (tokenOf s)).storageWords := hS.sw
  have hSn : (strategyOf s).toNat ≠ s.thisAddress.toNat := natne hwc.ne_strat.symm
  have hSU : (strategyOf s).toNat ≠ (tokenOf s).toNat := natne hwc.strat_ne_tok
  have hUn : (tokenOf s).toNat ≠ s.thisAddress.toNat := natne hwc.ne_tok.symm
  have hta : tokenOf a = tokenOf s := by
    unfold tokenOf; simp [ContractState.readAddrSlot,ContractState.storageAddr,hAa]
  have haTok : a.readAddrSlot Steps.tokenAddrSlot = tokenOf s := by rw [← hta]; rfl
  have hane : a.thisAddress ≠ a.readAddrSlot Steps.tokenAddrSlot := by
    rw [haTok, hathis]; exact hwc.ne_tok
  have hdne : d.thisAddress ≠ strategyOf s := by rw [hdthis]; exact hwc.ne_strat
  set e := d.enterHop d.thisAddress (strategyOf s)
  have hrefE : RefinesPareto ctx (e.readAddrSlot 205) e.thisAddress (e.readAddrSlot 204) := by
    rw [hAC, hAU, show e.thisAddress = strategyOf s from rfl, hdthis]; exact href
  have hneE : e.thisAddress ≠ e.readAddrSlot 205 := by
    rw [hAC, show e.thisAddress = strategyOf s from rfl, hdthis]; exact hwc.ne_strat.symm
  have hSUE : e.thisAddress.toNat ≠ (e.readAddrSlot 204).toNat := by
    rw [hAU]; exact hSU
  have hzk := Steps.finalizeDefaultRecovery_frame hrefE hneE hSUE hz k (Or.inr hk)
    (by rw [hAC, hdthis]; exact hkeep)
  have hthis : (defaultEpochTail (forcedAccountingState
      (defaultAccountingSeed (d.exitHop z d.thisAddress (strategyOf s)) (strategyOf s) bb)
        (strategyOf s) (tokenOf s))).thisAddress = d.thisAddress := by
    simp [defaultEpochTail,ContractState.writeSlot,forcedAccountingState_this,
      defaultAccountingSeed,ContractState.exitHop]
  rw [hT.sw, defaultAprState_keep _ (by rw [hthis]; exact hdne)
      (by simp only [OwnAlias,hthis]; exact (natne hdne).symm)
      (by simp [HopKey,hk])
      (by cases k <;> simp_all [toInner,StorageKey.isPlainNonSlot])]
  rw [defaultEpochTail_scoped,forcedAccountingState_scoped,defaultAccountingSeed_scoped]
  rw [ClaimCore.exitHop_scoped_callee d z d.thisAddress (strategyOf s) (natne hdne) k hk, hzk]
  rw [ClaimCore.enterHop_plainNonSlot d _ _ k hk, hdS,
    skimState_keep a _ _ hane (by simp [OwnAlias,hathis,hSn])
      (by simp [HopKey,haTok,hSU,hk]) (by intro x n; simp [toInner,haTok,hSU])]
  rw [hAa]

set_option maxHeartbeats 8000000 in
/-- Strategy slot frame (non-recovery slots, e.g. 216 and 212). -/
theorem cdo_finalizeDefault_strategy_slot {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount : Uint256} {source : Address}
    (hD : DeployState s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t)
    (n : Nat) (hkeep : ¬ RecoveryFinalKey s.thisAddress (.slot n))
    (hapr : n ≠ IdleCreditVault.unscaledApr.slot ∧ n ≠ IdleCreditVault.lastApr.slot) :
    t.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n) := by
  have hw := hD.deployment
  have hwc := hw.cdo
  have hI := deployment_cdoFrm hw (fun _ => True)
  obtain ⟨a,d,z,bb,hA,hS,hskim,hdthis,hAC,hAU,hz,hT⟩ := finalizeDefault_success_hop href hI hwc h
  have hAa : a.storageWords = s.storageWords := hA.sw
  have hathis : a.thisAddress = s.thisAddress := by rw [hA]
  have hdS : d.storageWords = (skimState a (tokenOf s)).storageWords := hS.sw
  have hSn : (strategyOf s).toNat ≠ s.thisAddress.toNat := natne hwc.ne_strat.symm
  have hSU : (strategyOf s).toNat ≠ (tokenOf s).toNat := natne hwc.strat_ne_tok
  have hta : tokenOf a = tokenOf s := by
    unfold tokenOf; simp [ContractState.readAddrSlot,ContractState.storageAddr,hAa]
  have haTok : a.readAddrSlot Steps.tokenAddrSlot = tokenOf s := by rw [← hta]; rfl
  have hane : a.thisAddress ≠ a.readAddrSlot Steps.tokenAddrSlot := by
    rw [haTok, hathis]; exact hwc.ne_tok
  have hdne : d.thisAddress ≠ strategyOf s := by rw [hdthis]; exact hwc.ne_strat
  set e := d.enterHop d.thisAddress (strategyOf s)
  have hrefE : RefinesPareto ctx (e.readAddrSlot 205) e.thisAddress (e.readAddrSlot 204) := by
    rw [hAC, hAU, show e.thisAddress = strategyOf s from rfl, hdthis]; exact href
  have hneE : e.thisAddress ≠ e.readAddrSlot 205 := by
    rw [hAC, show e.thisAddress = strategyOf s from rfl, hdthis]; exact hwc.ne_strat.symm
  have hSUE : e.thisAddress.toNat ≠ (e.readAddrSlot 204).toNat := by
    rw [hAU]; exact hSU
  have hzk := Steps.finalizeDefaultRecovery_frame hrefE hneE hSUE hz (.slot n) (Or.inl rfl)
    (by rw [hAC, hdthis]; exact hkeep)
  have hthis : (defaultEpochTail (forcedAccountingState
      (defaultAccountingSeed (d.exitHop z d.thisAddress (strategyOf s)) (strategyOf s) bb)
        (strategyOf s) (tokenOf s))).thisAddress = d.thisAddress := by
    simp [defaultEpochTail,ContractState.writeSlot,forcedAccountingState_this,
      defaultAccountingSeed,ContractState.exitHop]
  rw [hT.sw, defaultAprState_keep _ (by rw [hthis]; exact hdne)
      (by simp only [OwnAlias,hthis]; exact (natne hdne).symm)
      (by simp [HopKey])
      (by simp [toInner,hapr.1,hapr.2])]
  rw [defaultEpochTail_contractSlot,forcedAccountingState_contractSlot,defaultAccountingSeed_contractSlot]
  rw [ClaimCore.exitHop_contractSlot_callee d z d.thisAddress (strategyOf s) (natne hdne) n, hzk]
  rw [ClaimCore.enterHop_slot, hdS,
    skimState_keep a _ _ hane (by simp [OwnAlias,hathis,hSn])
      (by simp [HopKey]) (by intro x m; simp [toInner,haTok,hSU])]
  rw [hAa]

/-- Task 2, clause (vi): `LossPriceEpochs` across public `finalizeDefault`. -/
theorem cdo_finalizeDefault_preserves_LossPriceEpochs {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount : Uint256} {source : Address}
    (hD : DeployState s) (hl : LossPriceEpochs s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) :
    LossPriceEpochs t := by
  have hRt := (finalizeDefault_frame (strategyOf s) (tokenOf s) ctx amount source
    s () t (deployment_cdoFrm hD.deployment FinalizeCdoKeep) h).1
  have hst : strategyOf t = strategyOf s := by unfold strategyOf; rw [hRt.addr_eq]
  apply lossPriceEpochs_transport hl
  · intro e
    rw [hst]
    exact cdo_finalizeDefault_strategy_frame hD href h (.mapUint 230 e) rfl
      (by simp [RecoveryFinalKey])
  · rw [hst, cdo_finalizeDefault_strategy_slot hD href h 216 (by simp [RecoveryFinalKey])
      (by simp [IdleCreditVault.unscaledApr,IdleCreditVault.lastApr])]

end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeCollectedCE
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Steps Steps.Witness

/-- Joint kernel non-vacuity for `cdo_finalizeDefault_preserves_ReserveBound`
and `cdo_finalizeDefault_preserves_selfAllowance`: all hypotheses hold on one
state with partially funded instant requests (prefunded cash 160 enters the
reserve), and the generated public step succeeds. -/
theorem cdo_finalize_reserve_nonvacuous : ∃ s t,
    FinalizeInvD s ∧ CollectedInstantReserveBacking s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    IdleCDOEpochVariant.finalizeDefault ctx 0 user s = .success () t ∧
    s.storageWords (.contractSlot (strategyOf s).toNat 212) ≠ 0 ∧
    ReserveBound t ∧ StrategySelfAllowanceZero t := by
  have href : RefinesPareto ctx before.thisAddress (strategyOf before) (tokenOf before) := by
    rw [before_strategy, before_token, show before.thisAddress = cdo by decide +kernel]
    exact pareto_refines _ _ _
  have hi : FinalizeInvD before := ⟨before_ClosureInvD, before_selfAllowance⟩
  exact ⟨before, after, hi, before_collected, href, actual_success,
    by rw [before_strategy, words.1]; decide,
    cdo_finalizeDefault_preserves_ReserveBound hi before_collected href actual_success,
    cdo_finalizeDefault_preserves_selfAllowance hi href actual_success⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeCollectedCE
