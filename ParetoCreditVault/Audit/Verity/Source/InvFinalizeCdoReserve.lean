import ParetoCreditVault.Audit.Verity.Source.InvFinalizeCdoHop
import ParetoCreditVault.Audit.Verity.Source.InvFinalizeLedger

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


/-- On an initialized strategy, the recovery keeps every plain key outside
the eight finalization outputs (211/218/214/231 included). -/
theorem recoveryFinalPost_frame_init {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (hf : RecoveryFinalPost s t source recovered nav) (hinit : s.readSlot 231 ≠ 0)
    (k : StorageKey) (hk : ClaimCore.IsPlain k)
    (hkeep : k ≠ .slot 225 ∧ k ≠ .slot 222 ∧ k ≠ .slot 223 ∧ k ≠ .slot 224 ∧
      k ≠ .slot 1225001 ∧ k ≠ .slot 103 ∧ k ≠ .map 101 (s.readAddrSlot 205)) :
    t.storageWords k = s.storageWords k := by
  rw [(recoveryFinalPost_accounting hf).2 k hk]
  obtain ⟨h225,h222,h223,h224,hflag,h103,h101⟩ := hkeep
  simp [finalRecoveryWords,recoverySnapshot,recoveryInitializedWords,hinit,
    h225,h222,h223,h224,hflag,h103,h101]

set_option maxHeartbeats 8000000 in
/-- Strategy slot frame (non-recovery slots, e.g. 216 and 212). -/
theorem cdo_finalizeDefault_strategy_slot {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount : Uint256} {source : Address}
    (hD : DeployState s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t)
    (n : Nat) (hkeep : n ≠ 225 ∧ n ≠ 222 ∧ n ≠ 223 ∧ n ≠ 224 ∧ n ≠ 1225001 ∧ n ≠ 103)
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
  have hinitE : e.readSlot 231 ≠ 0 := by
    change e.storageWords (.slot 231) ≠ 0
    rw [ClaimCore.enterHop_slot, hdS,
      skimState_keep a _ _ hane (by simp [OwnAlias,hathis,hSn])
        (by simp [HopKey]) (by intro x m; simp [toInner,haTok,hSU]), hAa]
    exact hD.initialized
  have hzk := recoveryFinalPost_frame_init (Steps.finalizeDefaultRecovery_success hrefE hneE hSUE hz)
    hinitE (.slot n) (Or.inl rfl)
    (by obtain ⟨a1,a2,a3,a4,a5,a6⟩ := hkeep; simp [a1,a2,a3,a4,a5,a6])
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
  · rw [hst, cdo_finalizeDefault_strategy_slot hD href h 216 (by decide)
      (by simp [IdleCreditVault.unscaledApr,IdleCreditVault.lastApr])]


/-- The strategy recovery hop leaves third-contract worlds untouched
(only the strategy's own world and the underlying token are written). -/
theorem recoveryFinalPost_other {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (hf : RecoveryFinalPost s t source recovered nav)
    (c : Nat) (hc1 : c ≠ s.thisAddress.toNat) (hc2 : c ≠ (s.readAddrSlot 204).toNat) :
    (∀ n, t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n)) ∧
    (∀ k, t.storageWords (.scoped c k) = s.storageWords (.scoped c k)) := by
  obtain ⟨_,i,m,hi,hit,_,_,hm,hmt,_,hp⟩ := hf.1
  have hmk : ∀ k, (∃ n, k = .contractSlot c n) ∨ (∃ k', k = .scoped c k') →
      m.storageWords k = s.storageWords k := by
    intro k hk
    rw [hm k]
    rcases hk with ⟨n,rfl⟩ | ⟨k',rfl⟩ <;>
      simp [finalRecoveryWords,hi,recoveryInitializedWords] <;> split_ifs <;> simp_all
  have hmu : m.readAddrSlot 204 = s.readAddrSlot 204 := by
    simp [ContractState.readAddrSlot,ContractState.storageAddr,hm,finalRecoveryWords,hi,recoveryInitializedWords]
  rcases hp with ⟨_,rfl⟩ | ⟨_,ht⟩
  · exact ⟨fun n => hmk _ (Or.inl ⟨n,rfl⟩), fun k => hmk _ (Or.inr ⟨k,rfl⟩)⟩
  · refine ⟨fun n => ?_, fun k => ?_⟩
    · rw [ht.hoc c n (by rw [hmt]; exact hc1) (by rw [hmu]; exact hc2)]
      exact hmk _ (Or.inl ⟨n,rfl⟩)
    · rw [ht.hok c k (by rw [hmt]; exact hc1) (by rw [hmu]; exact hc2)]
      exact hmk _ (Or.inr ⟨k,rfl⟩)


set_option maxHeartbeats 8000000 in
/-- Third-contract (e.g. tranche) worlds are untouched by public `finalizeDefault`. -/
theorem cdo_finalizeDefault_other_world {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount : Uint256} {source : Address}
    (hD : DeployState s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t)
    (c : Nat) (h1 : c ≠ s.thisAddress.toNat) (h2 : c ≠ (strategyOf s).toNat) (h3 : c ≠ (tokenOf s).toNat) :
    (∀ n, t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n)) ∧
    (∀ k, t.storageWords (.scoped c k) = s.storageWords (.scoped c k)) := by
  have hw := hD.deployment
  have hwc := hw.cdo
  have hI := deployment_cdoFrm hw (fun _ => True)
  obtain ⟨a,d,z,bb,hA,hS,hskim,hdthis,hAC,hAU,hz,hT⟩ := finalizeDefault_success_hop href hI hwc h
  have hAa : a.storageWords = s.storageWords := hA.sw
  have hathis : a.thisAddress = s.thisAddress := by rw [hA]
  have hdS : d.storageWords = (skimState a (tokenOf s)).storageWords := hS.sw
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
  have hSUE : e.thisAddress.toNat ≠ (e.readAddrSlot 204).toNat := by rw [hAU]; exact hSU
  have hO := recoveryFinalPost_other (Steps.finalizeDefaultRecovery_success hrefE hneE hSUE hz) c
    (by exact h2) (by rw [hAU]; exact h3)
  have hthis : (defaultEpochTail (forcedAccountingState
      (defaultAccountingSeed (d.exitHop z d.thisAddress (strategyOf s)) (strategyOf s) bb)
        (strategyOf s) (tokenOf s))).thisAddress = d.thisAddress := by
    simp [defaultEpochTail,ContractState.writeSlot,forcedAccountingState_this,
      defaultAccountingSeed,ContractState.exitHop]
  have hskimKeep (k : StorageKey) (hk1 : ¬ OwnAlias a.thisAddress.toNat k)
      (hk2 : HopKey (a.readAddrSlot Steps.tokenAddrSlot).toNat k)
      (hk3 : ∀ x n, toInner a.thisAddress.toNat (a.readAddrSlot Steps.tokenAddrSlot).toNat k ≠ .map n x) :
      d.storageWords k = s.storageWords k := by
    rw [hdS, skimState_keep a _ k hane hk1 hk2 hk3, hAa]
  refine ⟨fun n => ?_, fun k => ?_⟩
  · rw [hT.sw, defaultAprState_keep _ (by rw [hthis]; exact hdne)
      (by simp only [OwnAlias]; rw [hthis, hdthis]; exact h1)
      (by simp [HopKey])
      (by simp [toInner,h2])]
    rw [defaultEpochTail_contractSlot,forcedAccountingState_contractSlot,defaultAccountingSeed_contractSlot]
    rw [Steps.exit_sw d z _ _ _ (by simp [HopKey])]
    simp only [toInner,h2,if_false]
    rw [hO.1 n]
    simp only [e,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords]
    simp only [show (c == d.thisAddress.toNat) = false by simp [hdthis,h1]]
    simp only [Bool.false_eq_true, if_false]
    exact hskimKeep _ (by simp [OwnAlias,hathis,h1]) (by simp [HopKey]) (by intro x m; simp [toInner,haTok,h3])
  · rw [hT.sw, defaultAprState_keep _ (by rw [hthis]; exact hdne)
      (by simp only [OwnAlias]; rw [hthis, hdthis]; exact h1)
      (by simp [HopKey,h2])
      (by simp [toInner,h2])]
    rw [defaultEpochTail_scoped,forcedAccountingState_scoped,defaultAccountingSeed_scoped]
    rw [Steps.exit_sw d z _ _ _ (by simp [HopKey,h2])]
    simp only [toInner,h2,if_false]
    rw [hO.2 k]
    simp only [e,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords]
    simp only [show (c == d.thisAddress.toNat) = false by simp [hdthis,h1], Bool.false_and,
      Bool.false_eq_true, if_false]
    exact hskimKeep _ (by simp [OwnAlias,hathis,h1]) (by simp [HopKey,haTok,h3]) (by intro x m; simp [toInner,haTok,h3])

/-- Task 2: `TrancheConsistency` across public `finalizeDefault`. -/
theorem cdo_finalizeDefault_preserves_TrancheConsistency {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount : Uint256} {source : Address}
    (hi : TrancheInvD s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) :
    TrancheConsistency t := by
  have hD := hi.1.1
  have hw := hD.deployment
  have hRt := (finalizeDefault_frame (strategyOf s) (tokenOf s) ctx amount source
    s () t (deployment_cdoFrm hw FinalizeCdoKeep) h).1
  have haa : aaOf t = aaOf s := by unfold aaOf; rw [hRt.addr_eq]
  have hbb : bbOf t = bbOf s := by unfold bbOf; rw [hRt.addr_eq]
  have hc (tr : Address) (h1 : s.thisAddress ≠ tr) (h2 : tr ≠ strategyOf s) (h3 : tr ≠ tokenOf s)
      (hp : TokenConsistency s tr 0 2) : TokenConsistency t tr 0 2 := by
    have hO := cdo_finalizeDefault_other_world hD href h tr.toNat (natne h1).symm (natne h2) (natne h3)
    constructor
    · simpa only [ContractState.readMap,ContractState.storageMap,ContractState.readSlot,
        ContractState.storage,hO.1,hO.2] using hp.balances_le_supply
    · exact (t.storageWords _).isLt
  constructor
  · rw [haa]; exact hc _ hw.cdo.ne_aa hw.tranche_fresh.2.1 hw.tranche_fresh.1 hi.2.aa
  · rw [hbb]; exact hc _ hw.cdo.ne_bb hw.tranche_fresh.2.2.2 hw.tranche_fresh.2.2.1 hi.2.bb


section Fields
variable {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {amount : Uint256} {source : Address}

theorem fd_strategy_eq (hD : DeployState s)
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) :
    strategyOf t = strategyOf s := by
  have hRt := (finalizeDefault_frame (strategyOf s) (tokenOf s) ctx amount source
    s () t (deployment_cdoFrm hD.deployment FinalizeCdoKeep) h).1
  unfold strategyOf; rw [hRt.addr_eq]

theorem fd_this_eq (hD : DeployState s)
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) :
    t.thisAddress = s.thisAddress :=
  (finalizeDefault_frame (strategyOf s) (tokenOf s) ctx amount source
    s () t (deployment_cdoFrm hD.deployment FinalizeCdoKeep) h).1.this_eq

/-- Receipt words of every user are framed (not recovery keys). -/
theorem fd_receipt_keep (hD : DeployState s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t)
    (k : StorageKey) (hk : k.isPlainNonSlot = true)
    (hr : ∀ C, ¬ RecoveryFinalKey C k) :
    t.storageWords (.scoped (strategyOf t).toNat k) = s.storageWords (.scoped (strategyOf s).toNat k) := by
  rw [fd_strategy_eq hD h]
  exact cdo_finalizeDefault_strategy_frame hD href h k hk (hr _)

/-- Task 2 field: `NoOrphanReceipts`. Only the CDO's share balance (101[C])
moves; the CDO has no receipt basis (`CdoNoReceipts`). -/
theorem cdo_finalizeDefault_preserves_NoOrphanReceipts (hi : InvD s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) :
    NoOrphanReceipts t ∧ CdoNoReceipts t := by
  have hD := hi.1
  have hbasis (u : Address) : receiptShareBasis t u = receiptShareBasis s u := by
    unfold receiptShareBasis
    rw [fd_receipt_keep hD href h _ rfl (by intro C; simp [RecoveryFinalKey]),
      fd_receipt_keep hD href h _ rfl (by intro C; simp [RecoveryFinalKey]),
      fd_receipt_keep hD href h _ rfl (by intro C; simp [RecoveryFinalKey]),
      fd_receipt_keep hD href h _ rfl (by intro C; simp [RecoveryFinalKey]),
      fd_receipt_keep hD href h _ rfl (by intro C; simp [RecoveryFinalKey])]
  refine ⟨fun u => ?_, ?_⟩
  · rw [hbasis]
    by_cases hu : u = s.thisAddress
    · subst hu
      have hz := hi.2.cdo_no_receipts
      unfold CdoNoReceipts at hz
      rw [hz]; exact Nat.zero_le _
    · rw [fd_strategy_eq hD h, cdo_finalizeDefault_strategy_frame hD href h _ rfl
        (by simp [RecoveryFinalKey, ERC20Upgradeable._balances, hu])]
      exact hi.2.no_orphans u
  · unfold CdoNoReceipts
    rw [fd_this_eq hD h, hbasis]; exact hi.2.cdo_no_receipts

theorem fd_slot_keep (hD : DeployState s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t)
    (n : Nat) (hk : n ≠ 225 ∧ n ≠ 222 ∧ n ≠ 223 ∧ n ≠ 224 ∧ n ≠ 1225001 ∧ n ≠ 103) (h1 : n ≠ 217) (h2 : n ≠ 206) :
    t.storageWords (.contractSlot (strategyOf t).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n) := by
  rw [fd_strategy_eq hD h]
  exact cdo_finalizeDefault_strategy_slot hD href h n hk
    ⟨by simpa [IdleCreditVault.unscaledApr] using h1, by simpa [IdleCreditVault.lastApr] using h2⟩

theorem fd_defaulted (hD : DeployState s)
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) :
    t.readSlot IdleCDOEpochVariant.defaulted.slot = s.readSlot IdleCDOEpochVariant.defaulted.slot :=
  (finalizeDefault_frame (strategyOf s) (tokenOf s) ctx amount source
    s () t (deployment_cdoFrm hD.deployment FinalizeCdoKeep) h).1.keep_eq _ (by unfold FinalizeCdoKeep; decide)

theorem fd_running (hD : DeployState s)
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) :
    t.readSlot IdleCDOEpochVariant.isEpochRunning.slot = s.readSlot IdleCDOEpochVariant.isEpochRunning.slot :=
  (finalizeDefault_frame (strategyOf s) (tokenOf s) ctx amount source
    s () t (deployment_cdoFrm hD.deployment FinalizeCdoKeep) h).1.keep_eq _ (by unfold FinalizeCdoKeep; decide)

/-- Task 2 fields: instant bucket identity, APR0 stamps, APR0 default arm,
closed pool (vacuous: default kept nonzero), fee bound (fee := 0),
running-paused and distinct tranches. -/
theorem cdo_finalizeDefault_preserves_bucket_fields (hi : InvD s) (hph : DefaultPhase s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) :
    (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val =
      instantEpochBucket t e) ∧
    APR0StampRange t ∧ PhaseAPR0Accounting t ∧ ClosedPoolAPR0 t ∧ FeeBound t ∧
    RunningPaused t ∧ aaOf t ≠ bbOf t := by
  have hD := hi.1
  have hw := hD.deployment
  have hdef := finalizeDefault_requires_default hw href h
  have hdefT : t.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0 := by rw [fd_defaulted hD h]; exact hdef
  have hRt := (finalizeDefault_frame (strategyOf s) (tokenOf s) ctx amount source
    s () t (deployment_cdoFrm hw FinalizeCdoKeep) h).1
  have hk (k : StorageKey) (hk : k.isPlainNonSlot = true) (hr : ∀ C, ¬ RecoveryFinalKey C k) :=
    fd_receipt_keep hD href h k hk hr
  have h216 := fd_slot_keep hD href h 216 (by decide) (by decide) (by decide)
  have h218 : (t.storageWords (.contractSlot (strategyOf t).toNat 218)).val ≤
      (s.storageWords (.contractSlot (strategyOf s).toNat 218)).val := by
    rw [fd_slot_keep hD href h 218 (by decide) (by decide) (by decide)]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro e
    have hb : instantEpochBucket t e = instantEpochBucket s e := by
      unfold instantEpochBucket instantReceipt
      congr 1; funext u
      rw [hk _ rfl (by intro C; simp [RecoveryFinalKey])]
    rw [hb, hk _ rfl (by intro C; simp [RecoveryFinalKey])]
    exact hi.2.instant_epochs e
  · intro u
    rw [hk _ rfl (by intro C; simp [RecoveryFinalKey]), h216,
      hk _ rfl (by intro C; simp [RecoveryFinalKey])]
    exact hi.2.stamp_range u
  · refine ⟨fun hz => absurd hz hdefT, fun _ => ?_⟩
    have hsum : (∑ u : Fin (2 ^ 160), openAPR0Principal t (Core.Address.ofNat u.val)) =
        ∑ u : Fin (2 ^ 160), openAPR0Principal s (Core.Address.ofNat u.val) := by
      congr 1; funext u
      unfold openAPR0Principal
      rw [hk _ rfl (by intro C; simp [RecoveryFinalKey]),
        hk _ rfl (by intro C; simp [RecoveryFinalKey])]
      have h216' : t.storageWords (.contractSlot (strategyOf t).toNat IdleCreditVault.epochNumber.slot) =
          s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.epochNumber.slot) := h216
      simp only [h216']
    rw [hsum]
    exact le_trans h218 (hi.2.apr0.2 hdef)
  · intro _ hz; exact absurd hz hdefT
  · unfold FeeBound
    rw [(finalizeDefault_fees (deployment_cdoFrm hw (fun _ => True)) h).1]
    decide
  · intro hr
    rw [fd_running hD h] at hr
    exact absurd (hph.defaulted_stopped hdef) hr
  · have haa : aaOf t = aaOf s := by unfold aaOf; rw [hRt.addr_eq]
    have hbb : bbOf t = bbOf s := by unfold bbOf; rw [hRt.addr_eq]
    rw [haa, hbb]; exact hi.2.tranches_distinct

end Fields


/-- Task 2, assembled: every component of `ClosureInvD t ∧ RunningEndDate t`
except the two price checkpoints (`Phase4Inv'.aa/.bb`), plus the
finalization domain's allowance clause, across the generated public
`finalizeDefault`. Premises: `FinalizeInvD s`, the collected clause, A2.
OPEN: `EmptyOrCheckpoint t (aaOf t) ..` and `.. (bbOf t) ..`. -/
theorem cdo_finalizeDefault_closure_except_checkpoints {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount : Uint256} {source : Address}
    (hi : FinalizeInvD s) (hcol : CollectedInstantReserveBacking s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t) :
    DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
    (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val =
      instantEpochBucket t e) ∧
    ReserveBound t ∧ CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t ∧
    RunningPaused t ∧ aaOf t ≠ bbOf t ∧ TrancheConsistency t ∧ DefaultPhase t ∧
    LossPriceEpochs t ∧ RunningEndDate t ∧ StrategySelfAllowanceZero t := by
  have hc := hi.1
  have hInv : InvD s := hc.1.1.1
  have hD := hInv.1
  obtain ⟨hb1,hb2,hb3,hb4,hb5,hb6,hb7⟩ :=
    cdo_finalizeDefault_preserves_bucket_fields hInv hc.1.2 href h
  have hno := cdo_finalizeDefault_preserves_NoOrphanReceipts hInv href h
  have hbd := finalizeDefault_boundary_clauses hc href h
  exact ⟨cdo_finalizeDefault_preserves_DeployState hD h, hb5, hb3, hno.1, hb1,
    cdo_finalizeDefault_preserves_ReserveBound hi hcol href h, hno.2, hb2, hb4, hb6, hb7,
    cdo_finalizeDefault_preserves_TrancheConsistency hc.1.1 href h, hbd.2.2,
    cdo_finalizeDefault_preserves_LossPriceEpochs hD hc.2 href h, hbd.1,
    cdo_finalizeDefault_preserves_selfAllowance hi href h⟩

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
