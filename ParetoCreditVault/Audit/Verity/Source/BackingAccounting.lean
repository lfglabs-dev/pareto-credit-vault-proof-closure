import ParetoCreditVault.Audit.Verity.Source.BackingRead
import ParetoCreditVault.Audit.Verity.Source.BackingAccountingArithmetic
import ParetoCreditVault.Audit.Common.Exec

namespace ParetoCreditVault.Audit.Verity.Source.BackingAccounting

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open BackingDefs BackingAccountingArithmetic Cdo

set_option maxRecDepth 8192

theorem checkedJuniorFee {aa bb fees total product share : Uint256} {s t u v : ContractState}
    (hs : Stdlib.Math.addPanic aa bb s = .success total t)
    (hm : Stdlib.Math.mulPanic fees bb t = .success product u)
    (hd : Stdlib.Math.divPanic product total u = .success share v) :
    0 < aa.val + bb.val ∧ share.val = juniorFee aa.val bb.val fees.val ∧
      fees.val - share.val + share.val = fees.val := by
  have es := (safeAddU_some (addU_success.mp hs).1).1
  have em := (safeMulU_some (mulU_success.mp hm).1).1
  obtain ⟨hn, ed⟩ := safeDivU_some (divU_success.mp hd).1
  rw [es] at hn ed
  rw [em] at ed
  have hp : 0 < aa.val + bb.val := Nat.pos_of_ne_zero hn
  refine ⟨hp, ed, ?_⟩
  rw [ed]
  exact fee_split aa.val bb.val fees.val hp

theorem checkedPriceTail {own supply : Uint256} {gain : Int256} {s t : ContractState}
    {v : Uint256 × Int256}
    (h : (do
      let n ← Stdlib.Math.addPanic (toInt256 own) gain
      let scaled ← Stdlib.Math.mulPanic (toUint256 n) IdleCDOCreditVault.ONE_TRANCHE_TOKEN
      let price ← Stdlib.Math.divPanic scaled supply
      pure (price, gain) : Contract (Uint256 × Int256)) s = .success v t) :
    ∃ n : Int256, (n : Int) = ((toInt256 own : Int256) : Int) + (gain : Int) ∧
      (toUint256 n).val * 1000000000000000000 < 2^256 ∧ supply.val ≠ 0 ∧
      v.1.val = (toUint256 n).val * 1000000000000000000 / supply.val ∧ v.2 = gain := by
  rw [bindM_success] at h
  obtain ⟨n, _, hn, h⟩ := h
  rw [bindM_success] at h
  obtain ⟨scaled, _, hm, h⟩ := h
  rw [bindM_success] at h
  obtain ⟨price, _, hd, h⟩ := h
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  obtain ⟨em, bound⟩ := safeMulU_some (mulU_success.mp hm).1
  obtain ⟨nz, ed⟩ := safeDivU_some (divU_success.mp hd).1
  change (toUint256 n).val * 1000000000000000000 ≤ 2^256 - 1 at bound
  exact ⟨n, safeAdd_some (addI_success.mp hn).1, by omega, nz, ed.trans (congrArg (· / supply.val) em), rfl⟩

private def sample (fees : Uint256) : ContractState :=
  let s := Price1.base.writeSlot IdleCDOCreditVault.managementFee.slot 0
  let s := s.writeSlot IdleCDOCreditVault.lastNAVAA.slot 1
  let s := s.writeSlot IdleCDOCreditVault.unclaimedFees.slot fees
  let s := s.writeSlot IdleCDOCreditVault.pendingManagementFees.slot fees
  let s := s.writeContractSlot (2 : Address).toNat 2 0
  let s := Links.writeKey s (.scoped Price1.strategyTokenAddr.toNat (.map 101 Price1.cdoAddr)) 2
  Links.writeKey s (.scoped Price1.tokenAddr.toNat (.map 0 Price1.cdoAddr)) 1

private def violatesBacking (s : ContractState) : Bool :=
  match (IdleCDOCreditVault._updateAccounting Price1.ctx).run s with
  | .success false t => decide (stratBalOf t < navAAOf t + navBBOf t +
      (unclaimedFeesOf t - pendingMgmtFeesOf t))
  | _ => false

private theorem ofViolation {s : ContractState} (h : violatesBacking s = true) :
    ∃ t, Price1.stepUpdateAccounting s t ∧ ¬ BackingInv t := by
  unfold violatesBacking at h
  cases hr : (IdleCDOCreditVault._updateAccounting Price1.ctx).run s with
  | revert e t => simp [hr] at h
  | success b t =>
    cases b with
    | true => simp [hr] at h
    | false =>
      rw [hr] at h
      exact ⟨t, ⟨false, hr⟩, fun inv => (Nat.not_lt_of_ge inv.backing) (of_decide_eq_true h)⟩

set_option maxHeartbeats 2000000 in
theorem accounting_not_preserving : ∀ f ∈ ([0, 1] : List Uint256),
    BackingInv (sample f) ∧ ∃ t, Price1.stepUpdateAccounting (sample f) t ∧ ¬ BackingInv t := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> constructor
  all_goals first | (constructor <;> try unfold SupplyZeroImpliesNavZero <;> decide) | exact ofViolation (by decide)

open Steps Invariant

theorem accepted_zero_supply_delta {s t : ContractState} {tr : Address}
    {nav last own fees p : Uint256} {g : Int256}
    (hz : Price1Proof.supplyOf s tr = 0)
    (h : IdleCDOCreditVault._virtualPriceAux tr nav last own fees s = .success (p,g) t) :
    g = toInt256 0 := by
  unfold IdleCDOCreditVault._virtualPriceAux at h
  rw [bindM_success] at h
  obtain ⟨sup, v, hs, h⟩ := h
  obtain ⟨w, hw, _⟩ := Price1Proof.trancheSupply_eq tr s
  rw [hw] at hs
  cases hs
  simp only [hz, beq_self_eq_true, if_true] at h
  rw [bindM_success] at h
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨hp, _⟩ := pure_success.mp h
  cases hp
  rfl

private theorem skim_sender_zero (s : ContractState) (hw : DeploymentWiring s)
    (hb : BackingInv s) :
    (skimState s (tokenOf s)).storageWords (.scoped (tokenOf s).toNat (.map 0 s.thisAddress)) = 0 := by
  let tok := tokenOf s
  let bal := s.storageWords (.scoped tok.toNat (.map 0 s.thisAddress))
  let dst := s.readAddrSlot feeReceiverSlot
  change (underlyingsToState s dst bal).storageWords (.scoped tok.toNat (.map 0 s.thisAddress)) = 0
  unfold underlyingsToState
  split
  · rename_i hz
    exact beq_iff_eq.mp hz
  · let w := s.enterHop s.thisAddress tok
    change (s.exitHop (erc20TransferState w dst bal) s.thisAddress tok).storageWords _ = 0
    rw [ClaimCore.exitHop_scoped_callee s _ _ tok (natne hw.cdo.ne_tok) _ rfl]
    have henter : w.readMap 0 s.thisAddress = bal :=
      ClaimCore.enterHop_plainNonSlot s s.thisAddress tok (.map 0 s.thisAddress) rfl
    have hn : s.thisAddress ≠ dst := hb.feeReceiver_ne.symm
    have hsender : w.sender = s.thisAddress := rfl
    simp [erc20TransferState, erc20Move, hsender, mapState, ContractState.writeMap,
      hn, Ne.symm hn, henter, Core.Uint256.sub_self, EVM.Uint256.sub]

theorem lifecycleEntry_zero_underlying {s u : ContractState} (hw : DeploymentWiring s)
    (hb : BackingInv s) (hu : G5Price.lifecycleAccountingEntry s u) : tokenBalOf u = 0 := by
  obtain ⟨e,c,r,rfl⟩ := hu
  let a := skimState s (tokenOf s)
  have hk : AddrKeep s a := keep_underlyingsTo s _ _ (natne hw.cdo.ne_tok)
  have ht : a.readAddrSlot IdleCDOCreditVault.token.slot = tokenOf s :=
    congrArg wordToAddress (hk.keys (.addr _) trivial)
  change (a.storageWords (.scoped (a.readAddrSlot IdleCDOCreditVault.token.slot).toNat
    (.map 0 a.thisAddress))).val = 0
  rw [ht, hk.this_eq, skim_sender_zero s hw hb] <;> rfl

private theorem lifecycleEntry_strategy_frame {s u : ContractState} (hw : DeploymentWiring s)
    (hu : G5Price.lifecycleAccountingEntry s u) : stratBalOf u = stratBalOf s := by
  obtain ⟨e,c,r,rfl⟩ := hu
  let a := skimState s (tokenOf s)
  have hk : AddrKeep s a := keep_underlyingsTo s _ _ (natne hw.cdo.ne_tok)
  have ht : a.readAddrSlot IdleCDOCreditVault.strategyToken.slot = strategyOf s :=
    (hw.cdo.of_keep hk).stratTok_eq
  change (a.storageWords (.scoped (a.readAddrSlot IdleCDOCreditVault.strategyToken.slot).toNat
    (.map 101 a.thisAddress))).val = _
  rw [ht, hk.this_eq]
  unfold stratBalOf
  rw [hw.cdo.stratTok_eq]
  apply congrArg Core.Uint256.val
  exact underlyingsTo_frame s _ _ _ (by simp [OwnAlias, natne hw.cdo.ne_strat.symm])
    (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp)

theorem lifecycleEntry_backing {s u : ContractState} (hi : InvFacts s) (hb : BackingInv s)
    (hu : G5Price.lifecycleAccountingEntry s u) : BackingInv u := by
  obtain ⟨hthis, hslot, haddr, hsupply⟩ := G5Price.lifecycleAccountingEntry_priceView hi hu
  have hbal := lifecycleEntry_strategy_frame hi.deployment hu
  constructor
  · simpa only [pendingMgmtFeesOf, unclaimedFeesOf, Price1.pendingManagementFeesOf,
      Price1.unclaimedFeesOf, hslot] using hb.fees_le
  · simpa only [navAAOf, navBBOf, pendingMgmtFeesOf, unclaimedFeesOf, Price1.pendingManagementFeesOf,
      Price1.unclaimedFeesOf, hslot, hbal] using hb.backing
  · simpa only [SupplyZeroImpliesNavZero, navAAOf, navBBOf, hslot, haddr, hsupply] using hb.supplyZero
  · rw [haddr, hthis]; exact hb.feeReceiver_ne
  · rw [haddr, hthis]; exact hb.owner_ne

theorem lifecycle_read_backed {s u s1 s2 : ContractState} {nav : Uint256}
    {ctx : Contracts.ExecutableCallContext} (hw : DeploymentWiring s) (hb : BackingInv s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hu : G5Price.lifecycleAccountingEntry s u)
    (ha : IdleCDOCreditVault._accrueManagementFee ctx u = .success () s1)
    (hn : IdleCDOCreditVault.getContractValue ctx s1 = .success nav s2) :
    nav.val + unclaimedFeesOf s1 = stratBalOf s := by
  simpa only [lifecycleEntry_zero_underlying hw hb hu, Nat.add_zero,
    lifecycleEntry_strategy_frame hw hu] using BackingRead.lifecycle_accrue_read_sum hw href hu ha hn

theorem lifecycle_split_backed {s u s1 s2 : ContractState} {nav : Uint256}
    {ctx : Contracts.ExecutableCallContext} (hi : InvFacts s) (hb : BackingInv s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hu : G5Price.lifecycleAccountingEntry s u)
    (ha : IdleCDOCreditVault._accrueManagementFee ctx u = .success () s1)
    (hn : IdleCDOCreditVault.getContractValue ctx s1 = .success nav s2) :
    let aa := navAAOf u
    let bb := navBBOf u
    let sa := (Price1Proof.supplyOf u (u.readAddrSlot IdleCDOCreditVault.AATranche.slot)).val
    let sb := (Price1Proof.supplyOf u (u.readAddrSlot IdleCDOCreditVault.BBTranche.slot)).val
    let fees := pendingMgmtFeesOf s1
    let ratio := (u.readSlot IdleCDOCreditVault.trancheAPRSplitRatio.slot).val
    let skip := u.readSlot IdleCDOCreditVault.skipDefaultCheck.slot != 0
    (aa : Int) + savedDelta sa aa bb true skip nav.val fees ratio +
      (bb + savedDelta sb bb aa false skip nav.val fees ratio) + unclaimedFeesOf s1 ≤ stratBalOf s := by
  dsimp only
  have he := lifecycleEntry_backing hi hb hu
  have hr := lifecycle_read_backed hi.deployment hb href hu ha hn
  by_cases h : 0 < navAAOf u + navBBOf u
  · rw [recombine _ _ _ _ he.navAA_zero he.navBB_zero h]
    omega
  · have za : navAAOf u = 0 := by omega
    have zb : navBBOf u = 0 := by omega
    simp only [za, zb, zero_saved]
    omega

theorem lifecycle_read_signed {s u s1 s2 : ContractState} {nav : Uint256}
    {ctx : Contracts.ExecutableCallContext} (hw : DeploymentWiring s) (hb : BackingInv s)
    (cap : stratBalOf s < 2^255) (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hu : G5Price.lifecycleAccountingEntry s u)
    (ha : IdleCDOCreditVault._accrueManagementFee ctx u = .success () s1)
    (hn : IdleCDOCreditVault.getContractValue ctx s1 = .success nav s2) : nav.val < 2^255 := by
  have h := lifecycle_read_backed hw hb href hu ha hn
  omega

end ParetoCreditVault.Audit.Verity.Source.BackingAccounting
