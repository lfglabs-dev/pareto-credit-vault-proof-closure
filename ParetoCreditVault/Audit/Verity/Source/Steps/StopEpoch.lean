import ParetoCreditVault.Audit.Verity.Source.StepsCdo
import ParetoCreditVault.Audit.Verity.Source.StepsLinks
import ParetoCreditVault.Audit.Verity.Source.Fidelity
import ParetoCreditVault.Audit.Verity.Source.Steps.AccountingReads

/-!
Step summaries for the generated epoch-stop implementation.
The helper lemmas below are shared by the cash and minted-interest paths.
-/

namespace ParetoCreditVault.Audit.Verity.Source.Steps

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.StepsCdo

private theorem pair_bind_pure (body : Contract (Uint256 × Uint256)) :
    (do let (a, b) ← body; Pure.pure (a, b)) = body := by
  funext s
  simp only [Bind.bind, _root_.Verity.bind]
  cases body s with
  | success v t => cases v; rfl
  | «revert» msg t => rfl

/-- In the non-programmable scope, resolution preserves the supplied interest
argument and the entire state, including the close sentinel. -/
theorem stopEpoch_resolveInterest_success
    (i : Uint256) (s : ContractState)
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0) :
    IdleCDOEpochVariant._resolveStopEpochInterest i s =
      ContractResult.success i s := by
  simp [IdleCDOEpochVariant._resolveStopEpochInterest, getStorage,
    Verity.bind, Bind.bind, Pure.pure, Verity.pure, hpb]

/-- Interest resolution has an empty frame in the CDO wiring invariant. -/
theorem stopEpoch_resolveInterest_frame
    (strat tok : Address) (keep : Nat → Prop)
    (i : Uint256) :
    Hoare (cdoFrm strat tok keep) (IdleCDOEpochVariant._resolveStopEpochInterest i) := by
  intro s v t hI h
  rw [stopEpoch_resolveInterest_success i s hI.pb0] at h
  cases h
  exact ⟨(cdoFrm strat tok keep).refl s, hI⟩

open ParetoCreditVault.Audit.Verity.Source.Strategy

/-- The strategy APR setter changes `lastApr` and at most external-call
bookkeeping when it succeeds. -/
theorem stopEpoch_setApr_success (ctx : Contracts.ExecutableCallContext)
    (a : Uint256) (s t : ContractState)
    (h : IdleCreditVault._setApr ctx a s = ContractResult.success () t) :
    ∃ calls rd, t = withCallsRd (s.writeSlot IdleCreditVault.lastApr.slot a) calls rd := by
  simp only [IdleCreditVault._setApr, IdleCreditVault._cdoIsEpochRunning, bind_assoc_c, pure_bind_c] at h
  peel cdo s1 h1
  obtain ⟨rfl, e⟩ := getStorageAddr_inv h1
  subst s1
  split at h
  · peel sender s2 h2
    obtain ⟨rfl, e⟩ := msgSender_inv h2
    subst s2
    peel manager s3 h3
    obtain ⟨rfl, e⟩ := getStorageAddr_inv h3
    subst s3
    split at h
    · peel u sr hr
      exact False.elim (revertCustomError_not_success hr)
    · split at h
      · peel running s4 h4
        obtain ⟨calls, rd, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ h4
        split at h
        · peel u sr hr
          exact False.elim (revertCustomError_not_success hr)
        · peel unscaled su hu
          obtain ⟨rfl, eu⟩ := getStorage_inv hu
          subst su
          peel apr0 sa ha
          obtain ⟨rfl, ea⟩ := getStorage_inv ha
          subst sa
          split at h
          · peel u sr hr
            exact False.elim (revertCustomError_not_success hr)
          · peel maxApr sm hm
            obtain ⟨rfl, e⟩ := getStorage_inv hm
            subst sm
            split at h
            · peel u sr hr
              exact False.elim (revertCustomError_not_success hr)
            · have ht := setStorage_inv h
              exact ⟨calls, rd, ht⟩
      · peel unscaled su hu
        obtain ⟨rfl, eu⟩ := getStorage_inv hu
        subst su
        peel apr0 sa ha
        obtain ⟨rfl, ea⟩ := getStorage_inv ha
        subst sa
        split at h
        · peel u sr hr
          exact False.elim (revertCustomError_not_success hr)
        · peel maxApr sm hm
          obtain ⟨rfl, e⟩ := getStorage_inv hm
          subst sm
          split at h
          · peel u sr hr
            exact False.elim (revertCustomError_not_success hr)
          · have ht := setStorage_inv h
            exact ⟨s.calls, s.returndata, ht⟩
  · peel unscaled su hu
    obtain ⟨rfl, eu⟩ := getStorage_inv hu
    subst su
    peel apr0 sa ha
    obtain ⟨rfl, ea⟩ := getStorage_inv ha
    subst sa
    split at h
    · peel u sr hr
      exact False.elim (revertCustomError_not_success hr)
    · peel maxApr sm hm
      obtain ⟨rfl, e⟩ := getStorage_inv hm
      subst sm
      split at h
      · peel u sr hr
        exact False.elim (revertCustomError_not_success hr)
      · have ht := setStorage_inv h
        exact ⟨s.calls, s.returndata, ht⟩

/-- The next-epoch APR write preserves every field except the strategy's two
APR slots (and external-call bookkeeping). The quotient uses the source
multiplication/division order. -/
theorem stopEpoch_setAprsWithBuffer_success (ctx : Contracts.ExecutableCallContext)
    (a d b : Uint256) (s t : ContractState)
    (h : IdleCreditVault.setAprsWithBuffer ctx a d b s = ContractResult.success () t) :
    ∃ (scaled : Uint256) (calls : List ExternalCall) (rd : List Nat),
      scaled.val = (if d = 0 then a.val else a.val * (d.val + b.val) / d.val) ∧
      t = withCallsRd ((s.writeSlot IdleCreditVault.unscaledApr.slot a).writeSlot
        IdleCreditVault.lastApr.slot scaled) calls rd := by
  simp only [IdleCreditVault.setAprsWithBuffer, bind_assoc_c, pure_bind_c] at h
  peel u s1 h1
  have hs1 := setStorage_inv h1
  subst s1
  split at h
  · rename_i hd
    obtain ⟨calls, rd, ht⟩ := stopEpoch_setApr_success ctx _ _ _ h
    refine ⟨a, calls, rd, ?_, ht⟩
    simp only [beq_iff_eq] at hd
    rw [if_pos hd]
  · rename_i hd
    peel period s2 h2
    obtain ⟨hp, e⟩ := addU_success.mp h2
    subst s2
    peel prod s3 h3
    obtain ⟨hm, e⟩ := mulU_success.mp h3
    subst s3
    peel scaled s4 h4
    obtain ⟨hq, e⟩ := divU_success.mp h4
    subst s4
    obtain ⟨calls, rd, ht⟩ := stopEpoch_setApr_success ctx _ _ _ h
    refine ⟨scaled, calls, rd, ?_, ht⟩
    simp only [beq_iff_eq] at hd
    rw [if_neg hd, (safeDivU_some hq).2, (safeMulU_some hm).1,
      (safeAddU_some hp).1]

/-- Writing the next strategy APR preserves the CDO wiring and all of its
scalar accounting slots; the two APR writes live in the strategy world. -/
theorem stopEpoch_setScaledApr_frame (ctx : Contracts.ExecutableCallContext) (strat tok : Address) (keep : Nat → Prop)
    (a : Uint256) :
    Hoare (cdoFrm strat tok keep) (IdleCDOEpochVariant._setScaledApr ctx a) := by
  intro s v t hI h
  simp only [IdleCDOEpochVariant._setScaledApr,
    IdleCDOEpochVariant._strategySetAprsWithBuffer, bind_assoc_c, pure_bind_c] at h
  peel strategy s1 h1
  obtain ⟨rfl, e⟩ := getStorageAddr_inv h1
  subst s1
  peel duration s2 h2
  obtain ⟨rfl, e⟩ := getStorage_inv h2
  subst s2
  peel buffer s3 h3
  obtain ⟨rfl, e⟩ := getStorage_inv h3
  subst s3
  rw [hI.strat_eq] at h
  exact cdo_hop_strategy (fun x => StepsStrategy.setAprsWithBuffer_frame x ctx a _ _)
    s v t hI h

/-- The CDO's next-epoch APR helper writes the requested APR and its duration
scaling into the parked strategy world. -/
theorem stopEpoch_setScaledApr_success (ctx : Contracts.ExecutableCallContext) (strat tok : Address) (a : Uint256)
    (s t : ContractState) (hI : (cdoFrm strat tok (fun _ => True)).I s)
    (h : IdleCDOEpochVariant._setScaledApr ctx a s = ContractResult.success () t) :
    t.storageWords (.contractSlot strat.toNat IdleCreditVault.unscaledApr.slot) = a ∧
    (t.storageWords (.contractSlot strat.toNat IdleCreditVault.lastApr.slot)).val =
      (if s.readSlot IdleCDOEpochVariant.epochDuration.slot = 0 then a.val
       else a.val * ((s.readSlot IdleCDOEpochVariant.epochDuration.slot).val +
         (s.readSlot IdleCDOEpochVariant.bufferPeriod.slot).val) /
         (s.readSlot IdleCDOEpochVariant.epochDuration.slot).val) := by
  simp only [IdleCDOEpochVariant._setScaledApr,
    IdleCDOEpochVariant._strategySetAprsWithBuffer, bind_assoc_c, pure_bind_c] at h
  peel strategy s1 h1
  obtain ⟨rfl, e⟩ := getStorageAddr_inv h1
  subst s1
  peel duration s2 h2
  obtain ⟨rfl, e⟩ := getStorage_inv h2
  subst s2
  peel buffer s3 h3
  obtain ⟨rfl, e⟩ := getStorage_inv h3
  subst s3
  rw [hI.strat_eq] at h
  obtain ⟨r, hr, rfl⟩ := (hopCall_success hI.this_ne_strat).mp h
  obtain ⟨scaled, calls, rd, hv, rfl⟩ := stopEpoch_setAprsWithBuffer_success ctx _ _ _ _ _ hr
  rw [ContractState.exitHop_contractSlot_callee,
    ContractState.exitHop_contractSlot_callee]
  constructor
  · change ((s.enterHop s.thisAddress strat).writeSlot IdleCreditVault.unscaledApr.slot a
      |>.writeSlot IdleCreditVault.lastApr.slot scaled).readSlot IdleCreditVault.unscaledApr.slot = a
    rw [ContractState.readSlot_writeSlot_other _ (by decide),
      ContractState.readSlot_writeSlot_same]
  · change (((s.enterHop s.thisAddress strat).writeSlot IdleCreditVault.unscaledApr.slot a
      |>.writeSlot IdleCreditVault.lastApr.slot scaled).readSlot IdleCreditVault.lastApr.slot).val = _
    rw [ContractState.readSlot_writeSlot_same]
    exact hv

/-- Management fees use two checked products followed by the single source
quotient (or zero in epoch 0); the calculation itself only clears `returndata`
via its strategy view hop. -/
theorem stopEpoch_calculateManagementFee_success (nav elapsed : Uint256)
    (s t : ContractState) (fee : Uint256)
    (h : IdleCDOEpochVariant._calculateManagementFee nav elapsed s =
      ContractResult.success fee t) :
    (∃ calls rd, t = withCallsRd s calls rd) ∧
      fee.val = (if strategyEpochNumberAt s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot) == 0
        then 0
        else nav.val * (s.readSlot IdleCDOEpochVariant.managementFee.slot).val *
          elapsed.val / 3153600000000) := by
  unfold IdleCDOEpochVariant._calculateManagementFee at h
  peel strat s0 h0
  obtain ⟨hv0, hs0⟩ := getStorageAddr_inv h0
  subst s0
  subst strat
  peel ep s1 h1
  obtain ⟨hepv, c, r, heps⟩ := strategyEpochNumber_inv h1
  subst s1
  subst ep
  by_cases hz : (strategyEpochNumberAt s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot) == 0) = true
  · rw [if_pos hz] at h ⊢
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    exact ⟨⟨c, r, rfl⟩, rfl⟩
  · rw [if_neg hz] at h ⊢
    simp only [pure_bind_c] at h
    peel mf s2 h2
    obtain ⟨rfl, e⟩ := getStorage_inv h2
    subst s2
    peel prod1 s3 h3
    obtain ⟨hp1, e⟩ := mulU_success.mp h3
    subst s3
    peel prod2 s4 h4
    obtain ⟨hp2, e⟩ := mulU_success.mp h4
    subst s4
    peel quotient s5 h5
    obtain ⟨hq, e⟩ := divU_success.mp h5
    subst s5
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    refine ⟨⟨c, r, rfl⟩, ?_⟩
    rw [(safeDivU_some hq).2, (safeMulU_some hp2).1, (safeMulU_some hp1).1]
    rfl

/-- Management-fee arithmetic preserves the complete CDO frame. -/
theorem stopEpoch_calculateManagementFee_frame (strat tok : Address) (keep : Nat → Prop)
    (nav elapsed : Uint256) :
    Hoare (cdoFrm strat tok keep) (IdleCDOEpochVariant._calculateManagementFee nav elapsed) := by
  intro s v t hI h
  obtain ⟨⟨calls, rd, rfl⟩, -⟩ := stopEpoch_calculateManagementFee_success nav elapsed s t v h
  exact cdo_withCallsRd s calls rd hI

/-- The cash and minted fee paths share this checked fee-recipient split. -/
theorem stopEpoch_feeReceiverAmount_success (amount : Uint256)
    (s t : ContractState) (received : Uint256)
    (h : IdleCDOEpochVariant._feeReceiverAmount amount s = ContractResult.success received t) :
    t = s ∧ received.val = amount.val * (s.readSlot IdleCDOEpochVariant.feeSplit.slot).val / 100000 := by
  simp only [IdleCDOEpochVariant._feeReceiverAmount, bind_assoc_c, pure_bind_c] at h
  peel splitRate s1 h1
  obtain ⟨rfl, e⟩ := getStorage_inv h1
  subst s1
  peel prod s2 h2
  obtain ⟨hp, e⟩ := mulU_success.mp h2
  subst s2
  peel quotient s3 h3
  obtain ⟨hq, e⟩ := divU_success.mp h3
  subst s3
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  refine ⟨rfl, ?_⟩
  rw [(safeDivU_some hq).2, (safeMulU_some hp).1]
  rfl

/-- Splitting the fee between recipients preserves the CDO frame. -/
theorem stopEpoch_feeReceiverAmount_frame (strat tok : Address) (keep : Nat → Prop)
    (amount : Uint256) :
    Hoare (cdoFrm strat tok keep) (IdleCDOEpochVariant._feeReceiverAmount amount) := by
  intro s v t hI h
  obtain ⟨he, -⟩ := stopEpoch_feeReceiverAmount_success amount s t v h
  subst t
  exact ⟨(cdoFrm strat tok keep).refl s, hI⟩

/-- Without a registered loss, the generated preview funds the full pending
withdrawal liability and assigns no loss to active principal. -/
theorem stopEpoch_preview_noLoss_success (ctx : Contracts.ExecutableCallContext)
    (s : ContractState) :
    IdleCreditVault.previewLossAdjustedWithdrawFunds ctx 0 s = ContractResult.success
      (s.readSlot IdleCreditVault.pendingWithdraws.slot, 0) s := by
  simp [IdleCreditVault.previewLossAdjustedWithdrawFunds, getStorage,
    Verity.bind, Bind.bind, Pure.pure, Verity.pure]

/-- The no-loss preview preserves every byte of strategy state. -/
theorem stopEpoch_preview_noLoss_frame (x : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (StepsStrategy.stratFrm x) (IdleCreditVault.previewLossAdjustedWithdrawFunds ctx 0) := by
  intro s v t hI h
  rw [stopEpoch_preview_noLoss_success ctx s] at h
  cases h
  exact ⟨(StepsStrategy.stratFrm x).refl s, hI⟩

/-- The generated CDO preparation hop preserves all CDO accounting slots,
including on the APR0-principal branch. -/
theorem stopEpoch_prepareResolved_frame (strat tok : Address) (keep : Nat → Prop)
    (ctx : Contracts.ExecutableCallContext) (i : Uint256) (res : Bool) :
    Hoare (cdoFrm strat tok keep)
      (IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved ctx strat i res) := by
  intro s v t hI h
  simp only [IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved] at h
  peel pair r hpair
  rcases pair with ⟨interest, fees⟩
  obtain ⟨-, rfl⟩ := pure_success.mp h
  exact cdo_hop_strategy
    (fun x => StepsStrategy.prepareStopEpochWithApr0Resolved_frame x ctx i res) _ _ _ hI hpair

/-- The generated CDO preparation hop preserves all CDO accounting slots,
including on the APR0-principal branch. -/
theorem stopEpoch_prepare_frame (strat tok : Address) (keep : Nat → Prop)
    (ctx : Contracts.ExecutableCallContext) (i : Uint256) :
    Hoare (cdoFrm strat tok keep)
      (IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx strat i) :=
  stopEpoch_prepareResolved_frame strat tok keep ctx i false

/-- Preparation as observed from the CDO: absent APR0 principal, normal and
close stops use expected interest, while an override greater than one is
passed through. Pending withdrawal fees are returned unchanged. -/
theorem stopEpoch_prepare_noApr0_success (base : Contracts.ExecutableCallContext)
    (strat tok : Address) (i : Uint256) (s t : ContractState) (v : Uint256 × Uint256)
    (hI : (cdoFrm strat tok (fun _ => True)).I s)
    (hcdo : wordToAddress (s.storageWords (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))) =
      s.thisAddress)
    (hfix : s.storageWords (.contractSlot strat.toNat IdleCreditVault.unscaledApr.slot) ≠ 0 ∨
      s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (h : IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0
      (base.withLinks (Links.paretoLinks s.thisAddress strat tok)) strat i s =
      ContractResult.success v t) :
    v = (if i > 1 then i else s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot,
      s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) := by
  simp only [IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0,
    IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved] at h
  peel pair r hpair
  rcases pair with ⟨interest, fees⟩
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  obtain ⟨post, hp, rfl⟩ := (hopCall_success hI.this_ne_strat).mp hpair
  have hne : (s.enterHop s.thisAddress strat).thisAddress ≠ s.thisAddress :=
    hI.this_ne_strat.symm
  have hc : (s.enterHop s.thisAddress strat).readAddrSlot IdleCreditVault.idleCDO.slot =
      s.thisAddress := hcdo
  have hf : (s.enterHop s.thisAddress strat).readSlot IdleCreditVault.unscaledApr.slot ≠ 0 ∨
      (s.enterHop s.thisAddress strat).readSlot IdleCreditVault.apr0TotalPrincipal.slot = 0 := by
    simpa only [ContractState.enterHop_readSlot] using hfix
  have hp' : IdleCreditVault.prepareStopEpochWithApr0
      (base.withLinks (Links.paretoLinks s.thisAddress strat tok)) i
      (s.enterHop s.thisAddress strat) = .success (interest, fees) post := by
    simpa only [IdleCreditVault.prepareStopEpochWithApr0, pair_bind_pure] using hp
  have hv := (StepsLinks.prepareStop_noApr0_withLinks base hne hc hf hp').2.2
  simpa [ContractState.enterHop, ContractState.switchSlotWorld,
    ContractState.withStorageWords, ContractState.readSlot, ContractState.storage] using hv

/-- Funding a withdrawal through the generated ERC-20 transfer cannot change
any strategy scalar slot, including when the token address aliases the caller. -/
theorem stopEpoch_transferFrom_slot_frame (ctx : Contracts.ExecutableCallContext)
    (token src dst : Address) (amount : Uint256) (s t : ContractState)
    (h : IdleCreditVault._safeTransferFrom ctx token src dst amount s =
      ContractResult.success () t) : ∀ n, t.readSlot n = s.readSlot n := by
  simp only [IdleCreditVault._safeTransferFrom] at h
  peel ok r hr
  obtain ⟨-, rfl⟩ := require_inv h
  by_cases he : s.thisAddress = token
  · rw [Contract.hopCall, if_pos he] at hr
    obtain ⟨post, hp, rfl⟩ := selfCall_success.mp hr
    have hm := (StepsStrategy.erc20_transferFrom_mapOnly src dst amount _ _ _ trivial hp).1
    intro n
    exact StepsStrategy.mapOnly_readSlot hm n
  · obtain ⟨post, hp, rfl⟩ := (hopCall_success he).mp hr
    have hm := (StepsStrategy.erc20_transferFrom_mapOnly src dst amount _ _ _ trivial hp).1
    intro n
    exact hopCall_plain (A := fun _ => False) (fun h => h)
      (StepsStrategy.mapOnly_keyAgree hm) (.slot n) trivial

/-- Strategy authorization is read-only on every successful execution. -/
theorem stopEpoch_onlyCdo_state (s t : ContractState) (u : Unit)
    (h : IdleCreditVault._onlyIdleCDO s = ContractResult.success u t) : t = s := by
  unfold IdleCreditVault._onlyIdleCDO at h
  peel sender s1 h1
  obtain ⟨rfl, e⟩ := msgSender_inv h1
  subst s1
  peel cdo s2 h2
  obtain ⟨rfl, e⟩ := getStorageAddr_inv h2
  subst s2
  split at h
  · exact False.elim (revertCustomError_not_success h)
  · exact (pure_success.mp h).2.symm

/-- On normal funding, the pending withdrawal liability is cleared. The
underlying transfer preserves every other strategy scalar accounting slot. -/
theorem stopEpoch_collect_full_success (ctx : Contracts.ExecutableCallContext)
    (s t : ContractState)
    (h : IdleCreditVault.collectWithdrawFunds ctx
      (s.readSlot IdleCreditVault.pendingWithdraws.slot) s = ContractResult.success () t) :
    ∀ n, t.readSlot n = (s.writeSlot IdleCreditVault.pendingWithdraws.slot 0).readSlot n := by
  unfold IdleCreditVault.collectWithdrawFunds at h
  peel u s3 h3
  have hs3 := stopEpoch_onlyCdo_state _ _ _ h3
  subst s3
  peel basis s4 h4
  obtain ⟨rfl, e⟩ := getStorage_inv h4
  subst s4
  split at h
  · rename_i hlt
    exact False.elim (Nat.lt_irrefl _ hlt)
  · peel rest sr hr
    obtain ⟨hs, e⟩ := subU_success.mp hr
    subst sr
    have hz : rest = 0 := by
      apply Verity.Core.Uint256.ext
      simpa using (safeSubU_some hs).2
    subst rest
    peel u2 s5 h5
    have hs5 := setStorage_inv h5
    subst s5
    split at h
    · peel token s6 h6
      obtain ⟨rfl, e⟩ := getStorageAddr_inv h6
      subst s6
      peel cdo s7 h7
      obtain ⟨rfl, e⟩ := getStorageAddr_inv h7
      subst s7
      peel self s8 h8
      obtain ⟨rfl, e⟩ := contractAddress_inv h8
      subst s8
      exact stopEpoch_transferFrom_slot_frame _ _ _ _ _ _ _ h
    · obtain ⟨-, rfl⟩ := pure_success.mp h
      exact fun _ => rfl

/-- The generated CDO funding hop preserves its own accounting frame. -/
theorem stopEpoch_fundPending_frame (ctx : Contracts.ExecutableCallContext)
    (strat tok : Address) (keep : Nat → Prop) (amount : Uint256) :
    Hoare (cdoFrm strat tok keep)
      (IdleCDOEpochVariant._strategyCollectWithdrawFunds ctx strat amount) := by
  change Hoare (cdoFrm strat tok keep)
    (Contract.hopCall strat (IdleCreditVault.collectWithdrawFunds ctx amount))
  exact cdo_hop_strategy (fun x => StepsStrategy.collectWithdrawFunds_frame x ctx amount)

/-- Full funding through the actual CDO-to-strategy hop clears the parked
strategy liability and preserves every CDO scalar accounting slot. -/
theorem stopEpoch_fundPending_success (ctx : Contracts.ExecutableCallContext)
    (strat tok : Address) (keep : Nat → Prop) (s t : ContractState)
    (hI : (cdoFrm strat tok keep).I s)
    (h : IdleCDOEpochVariant._strategyCollectWithdrawFunds ctx strat
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) s =
      ContractResult.success () t) :
    t.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) = 0 ∧
      (cdoFrm strat tok keep).R s t ∧ (cdoFrm strat tok keep).I t := by
  have hf := stopEpoch_fundPending_frame ctx strat tok keep _ s () t hI h
  refine ⟨?_, hf⟩
  change Contract.hopCall strat (IdleCreditVault.collectWithdrawFunds ctx
    (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))) s =
      ContractResult.success () t at h
  obtain ⟨post, hp, rfl⟩ := (hopCall_success hI.this_ne_strat).mp h
  have hs := stopEpoch_collect_full_success ctx (s.enterHop s.thisAddress strat) post hp
  rw [ContractState.exitHop_contractSlot_callee]
  change post.readSlot IdleCreditVault.pendingWithdraws.slot = 0
  rw [hs, ContractState.readSlot_writeSlot_same]

set_option maxHeartbeats 2000000 in
/-- The price calculation used during stop accounting preserves every CDO
accounting slot, including its shutdown and fee flags. -/
theorem stopEpoch_virtualPrice_frame (strat tok : Address) (keep : Nat → Prop)
    (tranche : Address) (nav lastNAV lastTrancheNAV managementFees : Uint256) :
    Hoare (cdoFrm strat tok keep)
      (IdleCDOEpochVariant._virtualPriceAux tranche nav lastNAV lastTrancheNAV managementFees) := by
  have hmul (a b : Verity.Core.Int256) : Hoare (cdoFrm strat tok keep)
      (Verity.Stdlib.Math.mulPanic a b : Contract Verity.Core.Int256) :=
    Hoare.stateless (fun _ _ _ h => (mulI_success.mp h).2)
  have hdiv (a b : Verity.Core.Int256) : Hoare (cdoFrm strat tok keep)
      (Verity.Stdlib.Math.divPanic a b : Contract Verity.Core.Int256) :=
    Hoare.stateless (fun _ _ _ h => (divI_success h).2.2.2)
  simp -zeta only [IdleCDOEpochVariant._virtualPriceAux, IdleCDOEpochVariant._trancheSupply,
    IdleCDOEpochVariant._tranchePrice, IdleCDOEpochVariant._performanceFee]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals exact cdo_viewRet

/-- The managed-value read used for management fees preserves the CDO frame. -/
theorem stopEpoch_managedValue_frame (ctx : Contracts.ExecutableCallContext)
    (strat tok : Address) (keep : Nat → Prop) :
    Hoare (cdoFrm strat tok keep) (IdleCDOEpochVariant._managedContractValue ctx) := by
  simp -zeta only [IdleCDOEpochVariant._managedContractValue,
    IdleCDOEpochVariant._contractTokenBalance]
  repeat' hoare_step
  all_goals exact cdo_withCallsRd

/-- The active-NAV read used for performance fees preserves the CDO frame. -/
theorem stopEpoch_contractValue_frame (ctx : Contracts.ExecutableCallContext)
    (strat tok : Address) (keep : Nat → Prop) :
    Hoare (cdoFrm strat tok keep) (IdleCDOEpochVariant.getContractValue ctx) := by
  simp -zeta only [IdleCDOEpochVariant.getContractValue, IdleCDOEpochVariant._erc20BalanceOf]
  repeat' hoare_step
  all_goals exact cdo_withCallsRd

/-- Exactly the CDO scalar slots outside the accounting routine's write set. -/
def stopAccountingKeep (n : Nat) : Prop := n ∉
  [IdleCDOEpochVariant.unclaimedFees.slot, IdleCDOEpochVariant.pendingManagementFees.slot,
   IdleCDOEpochVariant.latestHarvestBlock.slot,
   IdleCDOEpochVariant.lastNAVAA.slot, IdleCDOEpochVariant.lastNAVBB.slot,
   IdleCDOEpochVariant.priceAA.slot, IdleCDOEpochVariant.priceBB.slot,
   IdleCDOEpochVariant._paused.slot, IdleCDOEpochVariant.allowAAWithdrawRequest.slot,
   IdleCDOEpochVariant.allowBBWithdrawRequest.slot, IdleCDOEpochVariant.skipDefaultCheck.slot,
   IdleCDOEpochVariant.trancheAPRSplitRatio.slot]

/-- Management-fee accrual preserves the accounting frame. -/
theorem stopEpoch_accrue_frame (ctx : Contracts.ExecutableCallContext) (strat tok : Address) :
    Hoare (cdoFrm strat tok stopAccountingKeep) (IdleCDOEpochVariant._accrueManagementFee ctx) := by
  simp -zeta only [IdleCDOEpochVariant._accrueManagementFee]
  repeat' (first
    | exact stopEpoch_managedValue_frame _ _ _ _
    | exact stopEpoch_calculateManagementFee_frame _ _ _ _ _
    | hoare_step)
  all_goals apply cdo_writeSlot <;> simp [stopAccountingKeep] <;> decide

/-- The accounting shutdown branch changes only flags in the accounting write set. -/
theorem stopEpoch_accountingShutdown_frame (strat tok : Address) (aa : Bool) :
    Hoare (cdoFrm strat tok stopAccountingKeep) (IdleCDOEpochVariant._emergencyShutdown aa) := by
  simp -zeta only [IdleCDOEpochVariant._emergencyShutdown, IdleCDOEpochVariant.paused,
    IdleCDOEpochVariant._pause, IdleCDOEpochVariant._msgSender]
  repeat' hoare_step
  all_goals first
    | exact cdo_withEvent
    | (apply cdo_writeSlot <;> simp [stopAccountingKeep] <;> decide)

theorem stopEpoch_updateSplitRatio_frame (strat tok : Address) (ratio : Uint256) :
    Hoare (cdoFrm strat tok stopAccountingKeep) (IdleCDOEpochVariant._updateSplitRatio ratio) := by
  simp -zeta only [IdleCDOEpochVariant._updateSplitRatio]
  repeat' (first
    | apply_assumption
    | hoare_jp
    | hoare_step)
  all_goals apply cdo_writeSlot <;> simp [stopAccountingKeep] <;> decide

set_option maxHeartbeats 2000000 in
/-- Both successful accounting branches preserve all CDO scalar slots outside
NAV, prices, accrued fees, harvest time, and shutdown flags. -/
theorem stopEpoch_updateAccounting_frame (ctx : Contracts.ExecutableCallContext)
    (strat tok : Address) :
    Hoare (cdoFrm strat tok stopAccountingKeep) (IdleCDOEpochVariant._updateAccounting ctx) := by
  simp -zeta only [IdleCDOEpochVariant._updateAccounting]
  repeat' (first
    | apply_assumption
    | exact stopEpoch_accrue_frame _ _ _
    | exact stopEpoch_contractValue_frame _ _ _ _
    | exact stopEpoch_virtualPrice_frame _ _ _ _ _ _ _ _
    | exact stopEpoch_updateSplitRatio_frame _ _ _
    | exact stopEpoch_accountingShutdown_frame _ _ _
    | hoare_jp
    | hoare_step)
  all_goals apply cdo_writeSlot <;> simp [stopAccountingKeep] <;> decide

/-- A generated balance query reads exactly the linked token mapping. -/
theorem stopEpoch_balance_success (base : Contracts.ExecutableCallContext)
    {cdo strat tok target account : Address} {fld : StorageSlot (Address → Uint256)}
    (hl : Links.paretoLinks cdo strat tok "IERC20Upgradeable.balanceOf" target =
      some (Links.addrArgLink (fun a => getMapping fld a)))
    {s t : ContractState} {v : Uint256} (hne : s.thisAddress ≠ target)
    (h : IdleCDOEpochVariant._erc20BalanceOf
      (base.withLinks (Links.paretoLinks cdo strat tok)) target account s =
      ContractResult.success v t) :
    v = s.storageWords (.scoped target.toNat (.map fld.slot account)) := by
  unfold IdleCDOEpochVariant._erc20BalanceOf at h
  peel bal s1 h1
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  have hv := StepsLinks.balanceField_read_withLinks base (fun w => rfl) hl hne h1
  have ha : account.toNat < Verity.Core.Uint256.modulus :=
    Nat.lt_trans account.isLt (by decide)
  simpa [Contracts.ExternalArg.toWords, Nat.mod_eq_of_lt ha, StepsLinks.addr_ofNat_toNat] using hv

/-- The generated contract-balance helper queries the executing CDO address. -/
theorem stopEpoch_contractBalance_success (base : Contracts.ExecutableCallContext)
    {cdo strat tok target : Address} {fld : StorageSlot (Address → Uint256)}
    (hl : Links.paretoLinks cdo strat tok "IERC20Upgradeable.balanceOf" target =
      some (Links.addrArgLink (fun a => getMapping fld a)))
    {s t : ContractState} {v : Uint256} (hne : s.thisAddress ≠ target)
    (h : IdleCDOEpochVariant._contractTokenBalance
      (base.withLinks (Links.paretoLinks cdo strat tok)) target s =
      ContractResult.success v t) :
    v = s.storageWords (.scoped target.toNat (.map fld.slot s.thisAddress)) := by
  unfold IdleCDOEpochVariant._contractTokenBalance at h
  peel self s1 h1
  obtain ⟨rfl, rfl⟩ := contractAddress_inv h1
  exact stopEpoch_balance_success base hl hne h

/-- A generated contract-balance read changes only call bookkeeping. -/
theorem stopEpoch_contractBalance_state (ctx : Contracts.ExecutableCallContext)
    (target : Address) {s t : ContractState} {v : Uint256}
    (h : IdleCDOEpochVariant._contractTokenBalance ctx target s =
      ContractResult.success v t) :
    ∃ calls rd, t = withCallsRd s calls rd := by
  unfold IdleCDOEpochVariant._contractTokenBalance at h
  peel self s1 h1
  obtain ⟨rfl, rfl⟩ := contractAddress_inv h1
  peel bal s2 h2
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  exact staticCall_frame _ _ _ _ _ _ _ _ _ h2

/-- Managed NAV is the linked strategy-token balance less unclaimed fees,
with the generated zero floor. -/
theorem stopEpoch_managedValue_success (base : Contracts.ExecutableCallContext)
    {cdo strat tok : Address} {fld : StorageSlot (Address → Uint256)}
    {s t : ContractState} {v : Uint256}
    (hl : Links.paretoLinks cdo strat tok "IERC20Upgradeable.balanceOf"
      (s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot) =
      some (Links.addrArgLink (fun a => getMapping fld a)))
    (hne : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot)
    (h : IdleCDOEpochVariant._managedContractValue
      (base.withLinks (Links.paretoLinks cdo strat tok)) s =
      ContractResult.success v t) :
    v.val = (s.storageWords (.scoped
      (s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot).toNat
      (.map fld.slot s.thisAddress))).val -
      (s.readSlot IdleCDOEpochVariant.unclaimedFees.slot).val := by
  unfold IdleCDOEpochVariant._managedContractValue at h
  peel token s1 h1
  obtain ⟨rfl, rfl⟩ := getStorageAddr_inv h1
  peel balance s2 h2
  have hv := stopEpoch_contractBalance_success base hl hne h2
  obtain ⟨calls, rd, rfl⟩ := stopEpoch_contractBalance_state _ _ h2
  peel fees s3 h3
  obtain ⟨rfl, rfl⟩ := getStorage_inv h3
  simp only [withCallsRd_readSlot] at h
  subst balance
  split at h
  · peel net s4 h4
    obtain ⟨hs, rfl⟩ := subU_success.mp h4
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    exact (safeSubU_some hs).2
  · rename_i hle
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    change 0 = _
    exact (Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hle)).symm

/-- Managed NAV evaluation changes only external-call bookkeeping. -/
theorem stopEpoch_managedValue_state (ctx : Contracts.ExecutableCallContext)
    {s t : ContractState} {v : Uint256}
    (h : IdleCDOEpochVariant._managedContractValue ctx s = ContractResult.success v t) :
    ∃ calls rd, t = withCallsRd s calls rd := by
  unfold IdleCDOEpochVariant._managedContractValue at h
  peel token s1 h1
  obtain ⟨rfl, rfl⟩ := getStorageAddr_inv h1
  peel balance s2 h2
  obtain ⟨calls, rd, rfl⟩ := stopEpoch_contractBalance_state _ _ h2
  peel fees s3 h3
  obtain ⟨rfl, rfl⟩ := getStorage_inv h3
  split at h
  · peel net s4 h4
    obtain ⟨_, rfl⟩ := subU_success.mp h4
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    exact ⟨calls, rd, rfl⟩
  · obtain ⟨rfl, rfl⟩ := pure_success.mp h
    exact ⟨calls, rd, rfl⟩

/-- Fee accrual exposes the generated NAV read, exact fee arithmetic, and
all three written slots; everything else differs only by call bookkeeping. -/
theorem stopEpoch_accrue_success (ctx : Contracts.ExecutableCallContext)
    {s t : ContractState}
    (h : IdleCDOEpochVariant._accrueManagementFee ctx s = ContractResult.success () t) :
    ∃ (nav newPending newFees : Uint256) (u : ContractState), ∃ calls rd,
      IdleCDOEpochVariant._managedContractValue ctx s = ContractResult.success nav u ∧
      newPending.val = (s.readSlot IdleCDOEpochVariant.pendingManagementFees.slot).val +
        (if strategyEpochNumberAt s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot) == 0 then 0
         else nav.val * (s.readSlot IdleCDOEpochVariant.managementFee.slot).val *
           (s.blockTimestamp.val - (s.readSlot IdleCDOEpochVariant.latestHarvestBlock.slot).val) /
           3153600000000) ∧
      newFees.val = (s.readSlot IdleCDOEpochVariant.unclaimedFees.slot).val +
        (if strategyEpochNumberAt s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot) == 0 then 0
         else nav.val * (s.readSlot IdleCDOEpochVariant.managementFee.slot).val *
           (s.blockTimestamp.val - (s.readSlot IdleCDOEpochVariant.latestHarvestBlock.slot).val) /
           3153600000000) ∧
      t = (((withCallsRd s calls rd).writeSlot IdleCDOEpochVariant.pendingManagementFees.slot newPending)
        |>.writeSlot IdleCDOEpochVariant.unclaimedFees.slot newFees
        |>.writeSlot IdleCDOEpochVariant.latestHarvestBlock.slot s.blockTimestamp) := by
  unfold IdleCDOEpochVariant._accrueManagementFee at h
  peel nav s1 h1
  have hnav := h1
  obtain ⟨calls, rd, rfl⟩ := stopEpoch_managedValue_state ctx h1
  peel now s2 h2
  obtain ⟨rfl, rfl⟩ := blockTimestamp_inv h2
  peel last s3 h3
  obtain ⟨rfl, rfl⟩ := getStorage_inv h3
  peel elapsed s4 h4
  obtain ⟨helapsed, rfl⟩ := subU_success.mp h4
  have he := (safeSubU_some helapsed).2
  peel accrued s5 h5
  obtain ⟨⟨calls2, rd2, rfl⟩, hfee⟩ := stopEpoch_calculateManagementFee_success _ _ _ _ _ h5
  peel pending s6 h6
  obtain ⟨rfl, rfl⟩ := getStorage_inv h6
  peel newPending s7 h7
  obtain ⟨hp, rfl⟩ := addU_success.mp h7
  have hpn := (safeAddU_some hp).1
  peel writePending s8 h8
  have ht := setStorage_inv h8
  subst s8
  peel fees s9 h9
  obtain ⟨rfl, rfl⟩ := getStorage_inv h9
  peel newFees s10 h10
  obtain ⟨hnew, rfl⟩ := addU_success.mp h10
  have hn := (safeAddU_some hnew).1
  peel writeFees s11 h11
  have ht := setStorage_inv h11
  subst s11
  have ht := setStorage_inv h
  subst t
  refine ⟨nav, newPending, newFees, withCallsRd s calls rd, calls2, rd2, hnav, ?_, ?_, rfl⟩
  · rw [hpn, hfee, he]; rfl
  · rw [hn, hfee, he]
    rw [ContractState.readSlot_writeSlot_other _ (by decide : IdleCDOEpochVariant.unclaimedFees.slot ≠ IdleCDOEpochVariant.pendingManagementFees.slot)]
    rfl

/-- The generated NotAllowed gate succeeds exactly when its condition is false. -/
theorem stopEpoch_checkNotAllowed_success (b : Bool) (s t : ContractState)
    (h : IdleCDOEpochVariant._checkNotAllowed b s = ContractResult.success () t) :
    b = false ∧ t = s := by
  cases b <;> simp [IdleCDOEpochVariant._checkNotAllowed, Verity.pure, Pure.pure,
    Contracts.revertCustomError, Verity.require] at h ⊢
  exact h.symm

/-- Owner-or-manager authorization preserves the state except for returndata
cleared by its generated view hop. -/
theorem stopEpoch_authorize_state (s t : ContractState)
    (h : IdleCDOEpochVariant._checkOnlyOwnerOrManager s = ContractResult.success () t) :
    ∃ rd, t = { s with returndata := rd } := by
  unfold IdleCDOEpochVariant._checkOnlyOwnerOrManager at h
  peel sender s1 h1
  obtain ⟨rfl, rfl⟩ := msgSender_inv h1
  peel owner s2 h2
  change getStorageAddr _ _ = _ at h2
  obtain ⟨rfl, rfl⟩ := getStorageAddr_inv h2
  split at h
  · peel strategy s3 h3
    obtain ⟨rfl, rfl⟩ := getStorageAddr_inv h3
    peel manager s4 h4
    simp only [IdleCDOEpochVariant._strategyManager, IdleCreditVault.manager,
      Contract.hopCallView, getStorageAddr, Verity.bind, Bind.bind,
      Verity.pure, Pure.pure] at h4
    by_cases heq : s3.thisAddress = s3.readAddrSlot IdleCDOEpochVariant.strategy.slot <;>
      simp [heq, ContractState.enterHop] at h4 <;>
      obtain ⟨_, rfl⟩ := h4 <;>
      obtain ⟨_, rfl⟩ := stopEpoch_checkNotAllowed_success _ _ _ h <;>
      first | exact ⟨[], rfl⟩ | exact ⟨[], by rw [← heq]⟩
  · obtain ⟨_, rfl⟩ := pure_success.mp h
    exact ⟨_, rfl⟩

/-- The programmable-mode guard is empty in the mission's non-programmable scope. -/
theorem stopEpoch_mode_success (s : ContractState)
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0) :
    IdleCDOEpochVariant._checkProgrammableBorrowerMode s = ContractResult.success () s := by
  simp [IdleCDOEpochVariant._checkProgrammableBorrowerMode, getStorage,
    Verity.bind, Bind.bind, Pure.pure, Verity.pure, hpb]

/-- The stop-entry pending-instant read returns the parked strategy liability. -/
theorem stopEpoch_pendingInstant_success (s t : ContractState) (v : Uint256)
    (hne : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (h : IdleCDOEpochVariant._pendingInstant s = ContractResult.success v t) :
    v = s.storageWords (.contractSlot
      (s.readAddrSlot IdleCDOEpochVariant.strategy.slot).toNat IdleCreditVault.pendingInstantWithdraws.slot) ∧
      t = { s with returndata := [] } := by
  simp only [IdleCDOEpochVariant._pendingInstant,
    IdleCDOEpochVariant._strategyPendingInstantWithdraws, bind_assoc_c, pure_bind_c] at h
  peel strategy s1 h1
  obtain ⟨rfl, rfl⟩ := getStorageAddr_inv h1
  peel pending post0 h2
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  obtain ⟨post, hp, rfl⟩ := (hopCallView_success hne).mp h2
  change getStorage _ _ = _ at hp
  obtain ⟨rfl, rfl⟩ := getStorage_inv hp
  exact ⟨rfl, rfl⟩

set_option maxRecDepth 10000 in
/-- Every successful generated stop starts from a running epoch whose end
has been reached, including the borrower-default catch outcome. -/
theorem stopEpoch_entry_success (ctx : Contracts.ExecutableCallContext)
    (apr interest loss : Uint256) (s t : ContractState)
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr interest loss s = ContractResult.success () t) :
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 ∧
      (s.readSlot IdleCDOEpochVariant.epochEndDate.slot).val ≤ s.blockTimestamp.val := by
  unfold IdleCDOEpochVariant._stopEpoch at h
  peel auth s1 h1
  obtain ⟨rd, rfl⟩ := stopEpoch_authorize_state _ _ h1
  peel mode s2 h2
  rw [stopEpoch_mode_success { s with returndata := rd } hpb] at h2
  cases h2
  peel strategy s3 h3
  obtain ⟨rfl, rfl⟩ := getStorageAddr_inv h3
  peel pendingFees s4 h4
  obtain ⟨rfl, rfl⟩ := getStorage_inv h4
  peel running s5 h5
  obtain ⟨rfl, rfl⟩ := getStorage_inv h5
  peel now s6 h6
  obtain ⟨rfl, rfl⟩ := blockTimestamp_inv h6
  peel endDate s7 h7
  obtain ⟨rfl, rfl⟩ := getStorage_inv h7
  split at h
  · exact absurd h revertCustomError_not_success
  · rename_i hg
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hg
    exact ⟨hg.1, Nat.le_of_not_lt hg.2⟩

/-- Reading the strategy's unscaled APR through `_getUnscaledApr` returns the parked
strategy slot and clears `returndata`. -/
theorem stopEpoch_getUnscaledApr_success (strat : Address) (s t : ContractState) (v : Uint256)
    (hne : s.thisAddress ≠ strat)
    (h : IdleCDOEpochVariant._getUnscaledApr strat s = ContractResult.success v t) :
    v = s.storageWords (.contractSlot strat.toNat IdleCreditVault.unscaledApr.slot) ∧
      t = { s with returndata := [] } := by
  simp only [IdleCDOEpochVariant._getUnscaledApr, IdleCDOEpochVariant._strategyUnscaledApr,
    bind_assoc_c, pure_bind_c] at h
  peel apr post0 hhop
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  obtain ⟨post, hp, rfl⟩ := (hopCallView_success hne).mp hhop
  change getStorage _ _ = _ at hp
  obtain ⟨rfl, rfl⟩ := getStorage_inv hp
  exact ⟨rfl, rfl⟩

/-- Pure pre-state evaluation of `_isSingleTrancheFixedRate(strat)`. -/
def isSingleTrancheFixedRateValue (s : ContractState) (strat : Address) : Bool :=
  if s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot != 0 ||
     s.readSlot IdleCDOEpochVariant.isAYSActive.slot != 0 ||
     s.readSlot IdleCDOEpochVariant.isBBDepositEnabled.slot != 0 then
    false
  else if supplyAt s (s.readAddrSlot IdleCDOEpochVariant.BBTranche.slot) != 0 then
    false
  else
    s.storageWords (.contractSlot strat.toNat IdleCreditVault.unscaledApr.slot) != 0

@[simp] theorem isSingleTrancheFixedRateValue_withCallsRd (s : ContractState) (c r) (strat : Address) :
    isSingleTrancheFixedRateValue (withCallsRd s c r) strat = isSingleTrancheFixedRateValue s strat := rfl

theorem stopEpoch_isSingleTrancheFixedRate_success (strat : Address) (s t : ContractState) (v : Bool)
    (hne : s.thisAddress ≠ strat)
    (h : IdleCDOEpochVariant._isSingleTrancheFixedRate strat s = ContractResult.success v t) :
    v = isSingleTrancheFixedRateValue s strat ∧ Frame s t := by
  unfold IdleCDOEpochVariant._isSingleTrancheFixedRate at h
  unfold isSingleTrancheFixedRateValue
  peel pb s1 h1
  obtain ⟨rfl, hs1⟩ := getStorage_inv h1
  subst s1
  peel ays s2 h2
  obtain ⟨rfl, hs2⟩ := getStorage_inv h2
  subst s2
  peel bbEn s3 h3
  obtain ⟨rfl, hs3⟩ := getStorage_inv h3
  subst s3
  split at h
  · rename_i hc
    rw [if_pos hc]
    obtain ⟨rfl, ht⟩ := pure_success.mp h
    subst t
    exact ⟨rfl, s.calls, s.returndata, rfl⟩
  · rename_i hc
    rw [if_neg hc]
    peel bb s4 h4
    obtain ⟨rfl, hs4⟩ := getStorageAddr_inv h4
    subst s4
    peel bbSup s5 h5
    obtain ⟨hsup, c5, r5, hs5⟩ := trancheSupply_inv h5
    subst s5
    rw [hsup] at h
    split at h
    · rename_i hbb
      rw [if_pos hbb]
      obtain ⟨rfl, ht⟩ := pure_success.mp h
      subst t
      exact ⟨rfl, c5, r5, rfl⟩
    · rename_i hbb
      rw [if_neg hbb]
      peel unscaled s6 h6
      obtain ⟨hun, hs6⟩ := stopEpoch_getUnscaledApr_success strat (withCallsRd s c5 r5) s6 unscaled hne h6
      subst s6
      obtain ⟨rfl, ht⟩ := pure_success.mp h
      subst t
      rw [hun]
      exact ⟨rfl, c5, [], rfl⟩

set_option maxRecDepth 10000 in
/-- A successful override on the generated stop body enforces the source's
regime-dependent interest lower bound (`expectedEpochInterest` for single-tranche
fixed-rate vaults, `pendingWithdrawFees` otherwise) and preserves the current
unscaled APR, before any settlement or default outcome. -/
theorem stopEpoch_overrideGuard_success (ctx : Contracts.ExecutableCallContext)
    (apr interest loss : Uint256) (s t : ContractState)
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (hne : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (hi : interest > 1)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr interest loss s = ContractResult.success () t) :
    (if isSingleTrancheFixedRateValue s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot) then
      s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot
     else
      s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot).val ≤ interest.val ∧
    apr = s.storageWords (.contractSlot
      (s.readAddrSlot IdleCDOEpochVariant.strategy.slot).toNat IdleCreditVault.unscaledApr.slot) := by
  unfold IdleCDOEpochVariant._stopEpoch at h
  peel auth s1 h1
  obtain ⟨rd, hs1⟩ := stopEpoch_authorize_state _ _ h1
  subst s1
  peel mode s2 h2
  rw [stopEpoch_mode_success { s with returndata := rd } hpb] at h2
  cases h2
  peel strategy s3 h3
  obtain ⟨rfl, hs3⟩ := getStorageAddr_inv h3
  subst s3
  peel pendingFees s4 h4
  obtain ⟨rfl, hs4⟩ := getStorage_inv h4
  subst s4
  peel running s5 h5
  obtain ⟨rfl, hs5⟩ := getStorage_inv h5
  subst s5
  peel now s6 h6
  obtain ⟨rfl, hs6⟩ := blockTimestamp_inv h6
  subst s6
  peel endDate s7 h7
  obtain ⟨rfl, hs7⟩ := getStorage_inv h7
  subst s7
  split at h
  · exact absurd h revertCustomError_not_success
  · peel pending s8 h8
    obtain ⟨_, hs8⟩ := stopEpoch_pendingInstant_success _ _ _ hne h8
    subst s8
    peel gate s9 h9
    obtain ⟨_, hs9⟩ := stopEpoch_checkNotAllowed_success _ _ _ h9
    subst s9
    simp -zeta only [hi, if_true] at h
    peel sf s10 h10
    obtain ⟨hsf, c10, r10, hs10⟩ := stopEpoch_isSingleTrancheFixedRate_success _ { s with returndata := [] } s10 sf hne h10
    subst s10
    change sf = isSingleTrancheFixedRateValue s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot) at hsf
    rw [hsf] at h
    have hw10 : withCallsRd { s with returndata := [] } c10 r10 = withCallsRd s c10 r10 := rfl
    rw [hw10] at h
    by_cases hfix : isSingleTrancheFixedRateValue s (s.readAddrSlot IdleCDOEpochVariant.strategy.slot) = true
    · rw [if_pos hfix]
      simp -zeta only [hfix, if_true] at h
      peel exp s11 h11
      obtain ⟨rfl, hs11⟩ := getStorage_inv h11
      subst s11
      peel u12 s12 h12
      obtain ⟨_, hs12⟩ := pure_success.mp h12
      subst s12
      change (if interest < s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot then
          Contracts.revertCustomError "NotAllowed" [] >>= _
        else
          IdleCDOEpochVariant._getUnscaledApr (s.readAddrSlot IdleCDOEpochVariant.strategy.slot) >>= fun currentApr =>
            IdleCDOEpochVariant._checkNotAllowed (apr != currentApr) >>= _)
        (withCallsRd s c10 r10) = ContractResult.success () t at h
      split at h
      · peel rev s13 hrev
        exact absurd hrev revertCustomError_not_success
      · rename_i hlt
        peel cur s13 h13
        obtain ⟨hcur, hs13⟩ := stopEpoch_getUnscaledApr_success _ (withCallsRd s c10 r10) _ _ hne h13
        subst s13
        peel gate2 s14 h14
        have hc := (stopEpoch_checkNotAllowed_success _ _ _ h14).1
        rw [bne_eq_false_iff_eq] at hc
        exact ⟨Nat.le_of_not_lt hlt, hc.trans hcur⟩
    · rw [if_neg hfix]
      simp -zeta only [hfix, Bool.false_eq_true, if_false] at h
      peel u11 s11 h11
      obtain ⟨_, hs11⟩ := pure_success.mp h11
      subst s11
      change (if interest < s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot then
          Contracts.revertCustomError "NotAllowed" [] >>= _
        else
          IdleCDOEpochVariant._getUnscaledApr (s.readAddrSlot IdleCDOEpochVariant.strategy.slot) >>= fun currentApr =>
            IdleCDOEpochVariant._checkNotAllowed (apr != currentApr) >>= _)
        (withCallsRd s c10 r10) = ContractResult.success () t at h
      split at h
      · peel rev s12 hrev
        exact absurd hrev revertCustomError_not_success
      · rename_i hlt
        peel cur s12 h12
        obtain ⟨hcur, hs12⟩ := stopEpoch_getUnscaledApr_success _ (withCallsRd s c10 r10) _ _ hne h12
        subst s12
        peel gate2 s13 h13
        have hc := (stopEpoch_checkNotAllowed_success _ _ _ h13).1
        rw [bne_eq_false_iff_eq] at hc
        exact ⟨Nat.le_of_not_lt hlt, hc.trans hcur⟩

set_option maxRecDepth 10000 in
/-- The generated close sentinel forbids a simultaneous registered-loss input. -/
theorem stopEpoch_closeGuard_success (ctx : Contracts.ExecutableCallContext)
    (apr loss : Uint256) (s t : ContractState)
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (hne : s.thisAddress ≠ s.readAddrSlot IdleCDOEpochVariant.strategy.slot)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 1 loss s = ContractResult.success () t) :
    loss = 0 := by
  unfold IdleCDOEpochVariant._stopEpoch at h
  peel auth s1 h1
  obtain ⟨rd, rfl⟩ := stopEpoch_authorize_state _ _ h1
  peel mode s2 h2
  rw [stopEpoch_mode_success { s with returndata := rd } hpb] at h2
  cases h2
  peel strategy s3 h3
  obtain ⟨rfl, rfl⟩ := getStorageAddr_inv h3
  peel pendingFees s4 h4
  obtain ⟨rfl, rfl⟩ := getStorage_inv h4
  peel running s5 h5
  obtain ⟨rfl, rfl⟩ := getStorage_inv h5
  peel now s6 h6
  obtain ⟨rfl, rfl⟩ := blockTimestamp_inv h6
  peel endDate s7 h7
  obtain ⟨rfl, rfl⟩ := getStorage_inv h7
  split at h
  · exact absurd h revertCustomError_not_success
  · peel pending s8 h8
    obtain ⟨_, rfl⟩ := stopEpoch_pendingInstant_success _ _ _ hne h8
    peel gate s9 h9
    obtain ⟨_, rfl⟩ := stopEpoch_checkNotAllowed_success _ _ _ h9
    simp -zeta only [show ¬ ((1 : Uint256) > 1) from fun hlt => Nat.lt_irrefl _ hlt,
      if_false, beq_self_eq_true, if_true] at h
    peel skip s10 h10
    obtain ⟨_, rfl⟩ := pure_success.mp h10
    peel beforeStop s11 h11
    change ContractResult.success 0 _ = _ at h11
    cases h11
    peel skim s12 h12
    by_cases hl : loss = 0
    · exact hl
    · have hne0 : (loss != 0) = true := bne_iff_ne.mpr hl
      rw [if_pos hne0] at h
      peel gate2 s13 h13
      have hc := (stopEpoch_checkNotAllowed_success _ _ _ h13).1
      exact absurd hc (by decide)

/-- A successful duration update writes exactly the requested epoch parameters,
with only authorization returndata bookkeeping in addition. -/
theorem stopEpoch_setEpochParams_success (duration buffer : Uint256) (s t : ContractState)
    (h : IdleCDOEpochVariant.setEpochParams duration buffer s = ContractResult.success () t) :
    ∃ rd, t = ({ s with returndata := rd }.writeSlot IdleCDOEpochVariant.epochDuration.slot duration
      |>.writeSlot IdleCDOEpochVariant.bufferPeriod.slot buffer) := by
  unfold IdleCDOEpochVariant.setEpochParams at h
  peel auth s1 h1
  obtain ⟨rd, rfl⟩ := stopEpoch_authorize_state _ _ h1
  peel defaulted s2 h2
  obtain ⟨rfl, rfl⟩ := getStorage_inv h2
  peel running s3 h3
  obtain ⟨rfl, rfl⟩ := getStorage_inv h3
  peel current s4 h4
  obtain ⟨rfl, rfl⟩ := getStorage_inv h4
  peel gate s5 h5
  obtain ⟨_, rfl⟩ := stopEpoch_checkNotAllowed_success _ _ _ h5
  peel writeDuration s6 h6
  have ht := setStorage_inv h6
  subst s6
  have ht := setStorage_inv h
  subst t
  exact ⟨rd, rfl⟩

/-- A successful duration update keeps the caller's wiring invariant. -/
theorem stopEpoch_setEpochParams_frame (strat tok : Address) (keep : Nat → Prop)
    (duration buffer : Uint256)
    (hd : ¬ keep IdleCDOEpochVariant.epochDuration.slot)
    (hb : ¬ keep IdleCDOEpochVariant.bufferPeriod.slot) :
    Hoare (cdoFrm strat tok keep) (IdleCDOEpochVariant.setEpochParams duration buffer) := by
  intro s v t hI h
  obtain ⟨rd, rfl⟩ := stopEpoch_setEpochParams_success _ _ _ _ h
  have hzero := cdo_withCallsRd s s.calls rd hI
  have hI0 : (cdoFrm strat tok keep).I { s with returndata := rd } := hzero.2
  have hfirst := cdo_writeSlot IdleCDOEpochVariant.epochDuration.slot duration hd (by decide)
    { s with returndata := rd } hI0
  have hsecond := cdo_writeSlot IdleCDOEpochVariant.bufferPeriod.slot buffer hb (by decide)
    ({ s with returndata := rd }.writeSlot IdleCDOEpochVariant.epochDuration.slot duration) hfirst.2
  exact ⟨(cdoFrm strat tok keep).trans hzero.1
    ((cdoFrm strat tok keep).trans hfirst.1 hsecond.1), hsecond.2⟩

/-- Exact composition of the generated duration wrapper. A close/default
outcome is unchanged; otherwise the requested duration is installed before
the generated scaled-APR update. -/
theorem stopEpoch_duration_success (ctx : Contracts.ExecutableCallContext)
    (apr interest duration loss : Uint256) (s t : ContractState)
    (h : IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s =
      ContractResult.success () t) :
    ∃ u, IdleCDOEpochVariant._stopEpoch ctx apr interest loss s = ContractResult.success () u ∧
      ((¬ (interest ≠ 1 ∧ u.readSlot IdleCDOEpochVariant.defaulted.slot = 0)) ∧ t = u ∨
       (interest ≠ 1 ∧ u.readSlot IdleCDOEpochVariant.defaulted.slot = 0) ∧
        ∃ rd, IdleCDOEpochVariant._setScaledApr ctx apr
          ({ u with returndata := rd }.writeSlot IdleCDOEpochVariant.epochDuration.slot duration
            |>.writeSlot IdleCDOEpochVariant.bufferPeriod.slot
              (u.readSlot IdleCDOEpochVariant.bufferPeriod.slot)) = ContractResult.success () t) := by
  unfold IdleCDOEpochVariant.stopEpochWithDuration at h
  peel stopped u hu
  refine ⟨u, hu, ?_⟩
  peel defaulted u1 h1
  obtain ⟨rfl, rfl⟩ := getStorage_inv h1
  split at h
  · rename_i hg
    peel buffer u2 h2
    obtain ⟨rfl, rfl⟩ := getStorage_inv h2
    peel params u3 h3
    obtain ⟨rd, rfl⟩ := stopEpoch_setEpochParams_success _ _ _ _ h3
    peel scaled u4 h4
    change (Verity.pure () : Contract Unit) _ = _ at h
    obtain ⟨_, rfl⟩ := pure_success.mp h
    refine Or.inr ⟨?_, rd, h4⟩
    simpa only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] using hg
  · rename_i hg
    peel skipped u2 h2
    obtain ⟨_, rfl⟩ := pure_success.mp h2
    change (Verity.pure () : Contract Unit) _ = _ at h
    obtain ⟨_, rfl⟩ := pure_success.mp h
    refine Or.inl ⟨?_, rfl⟩
    simpa only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] using hg

/-- Duration wrapping preserves any stop frame that permits the two epoch
parameter writes.

The `hstop` premise is a frame for the generated `_stopEpoch` over `cdoFrm`,
and it is **not discharged anywhere in this branch**: the composed stop frame
is open (see the `StopFrame.lean` module docstring). Note also that the
composed frame a follow-up will prove is over `StopFrame.stopFrm`, whose
invariant is strictly stronger than `cdoFrm`'s, so it will not discharge this
premise directly; `Steps.stopEpoch_duration_frame_stop` is the same statement
restated over `stopFrm` for that purpose. -/
theorem stopEpoch_duration_frame (ctx : Contracts.ExecutableCallContext)
    (strat tok : Address) (keep : Nat → Prop) (apr interest duration loss : Uint256)
    (hd : ¬ keep IdleCDOEpochVariant.epochDuration.slot)
    (hb : ¬ keep IdleCDOEpochVariant.bufferPeriod.slot)
    (hstop : Hoare (cdoFrm strat tok keep) (IdleCDOEpochVariant._stopEpoch ctx apr interest loss)) :
    Hoare (cdoFrm strat tok keep)
      (IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss) := by
  intro s v t hI h
  obtain ⟨u, hu, halt | hupdate⟩ := stopEpoch_duration_success ctx apr interest duration loss s t h
  · obtain ⟨_, rfl⟩ := halt
    exact hstop s () _ hI hu
  · have hs := hstop s () u hI hu
    obtain ⟨_, rd, hscaled⟩ := hupdate
    have hzero := cdo_withCallsRd u u.calls rd hs.2
    have hfirst := cdo_writeSlot IdleCDOEpochVariant.epochDuration.slot duration hd (by decide)
      { u with returndata := rd } hzero.2
    have hsecond := cdo_writeSlot IdleCDOEpochVariant.bufferPeriod.slot
      (u.readSlot IdleCDOEpochVariant.bufferPeriod.slot) hb (by decide)
      ({ u with returndata := rd }.writeSlot IdleCDOEpochVariant.epochDuration.slot duration) hfirst.2
    have ha := stopEpoch_setScaledApr_frame ctx strat tok keep apr _ () t hsecond.2 hscaled
    exact ⟨(cdoFrm strat tok keep).trans hs.1
      ((cdoFrm strat tok keep).trans hzero.1 ((cdoFrm strat tok keep).trans hfirst.1
        ((cdoFrm strat tok keep).trans hsecond.1 ha.1))), ha.2⟩

/-- On a non-close, non-default outcome, the duration wrapper's final epoch
parameters and parked strategy APR are explicit in the stop result.

Both premises are undischarged obligations, not facts established here: the
successful intermediate `_stopEpoch` result `hstop` is assumed, and the
`CdoInv strat tok u` premise is about the **post-stop** state `u`, which only
a frame for `_stopEpoch` can supply from the pre-state invariant. That
composed frame is open (see the `StopFrame.lean` module docstring), so the
statement below is conditional on it. -/
theorem stopEpoch_duration_post (ctx : Contracts.ExecutableCallContext)
    (strat tok : Address) (apr interest duration loss : Uint256) (s u t : ContractState)
    (hstop : IdleCDOEpochVariant._stopEpoch ctx apr interest loss s = ContractResult.success () u)
    (hI : CdoInv strat tok u)
    (hactive : interest ≠ 1 ∧ u.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (h : IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s =
      ContractResult.success () t) :
    t.readSlot IdleCDOEpochVariant.epochDuration.slot = duration ∧
    t.readSlot IdleCDOEpochVariant.bufferPeriod.slot = u.readSlot IdleCDOEpochVariant.bufferPeriod.slot ∧
    t.storageWords (.contractSlot strat.toNat IdleCreditVault.unscaledApr.slot) = apr ∧
    (t.storageWords (.contractSlot strat.toNat IdleCreditVault.lastApr.slot)).val =
      (if duration = 0 then apr.val else apr.val *
        (duration.val + (u.readSlot IdleCDOEpochVariant.bufferPeriod.slot).val) / duration.val) := by
  obtain ⟨u', hu, halt | hupdate⟩ := stopEpoch_duration_success ctx apr interest duration loss s t h
  · rw [hstop] at hu
    cases hu
    exact (halt.1 hactive).elim
  · rw [hstop] at hu
    cases hu
    obtain ⟨_, rd, hscaled⟩ := hupdate
    let w := ({ u with returndata := rd }.writeSlot IdleCDOEpochVariant.epochDuration.slot duration
      |>.writeSlot IdleCDOEpochVariant.bufferPeriod.slot (u.readSlot IdleCDOEpochVariant.bufferPeriod.slot))
    change IdleCDOEpochVariant._setScaledApr ctx apr w = ContractResult.success () t at hscaled
    have hzero := cdo_withCallsRd (strat := strat) (tok := tok) (keep := fun _ => False)
      u u.calls rd hI
    have hfirst := cdo_writeSlot IdleCDOEpochVariant.epochDuration.slot duration (by simp) (by decide)
      { u with returndata := rd } hzero.2
    have hsecond := cdo_writeSlot IdleCDOEpochVariant.bufferPeriod.slot
      (u.readSlot IdleCDOEpochVariant.bufferPeriod.slot) (by simp) (by decide)
      ({ u with returndata := rd }.writeSlot IdleCDOEpochVariant.epochDuration.slot duration) hfirst.2
    have hf := stopEpoch_setScaledApr_frame ctx strat tok (fun _ => True) apr w () t hsecond.2 hscaled
    have hv := stopEpoch_setScaledApr_success ctx strat tok apr w t hsecond.2 hscaled
    have hd : w.readSlot IdleCDOEpochVariant.epochDuration.slot = duration := by
      dsimp only [w]
      rw [ContractState.readSlot_writeSlot_other _ (by decide), ContractState.readSlot_writeSlot_same]
    have hb : w.readSlot IdleCDOEpochVariant.bufferPeriod.slot =
        u.readSlot IdleCDOEpochVariant.bufferPeriod.slot := by
      dsimp only [w]
      rw [ContractState.readSlot_writeSlot_same]
    refine ⟨(hf.1.keep_eq _ (Or.inl trivial)).trans hd,
      (hf.1.keep_eq _ (Or.inl trivial)).trans hb, hv.1, ?_⟩
    simpa only [hd, hb] using hv.2

/-- Per-user APR0 settlement is a strategy-frame operation on its user mapping. -/
theorem stopEpoch_settleApr0_frame (x user : Address) :
    Hoare (StepsStrategy.stratFrm x) (IdleCreditVault._settleApr0 user) := by
  simp -zeta only [IdleCreditVault._settleApr0, IdleCreditVault.structMember, IdleCreditVault.setStructMember]
  repeat' first | apply_assumption | hoare_jp | hoare_step
  all_goals exact StepsStrategy.stratFrm_writeMapChain _

/-- A user with no open APR0 principal is unchanged by the generated settlement. -/
theorem stopEpoch_settleApr0_noPrincipal_success (user : Address) (s : ContractState)
    (hp : s.readMapChain 219 [user.toNat] 0 = 0) :
    IdleCreditVault._settleApr0 user s = ContractResult.success () s := by
  simp [IdleCreditVault._settleApr0, IdleCreditVault.structMember, Contracts.structMemberAt, Contracts.StorageKey.toWord,
    Contracts.StorageWord.fromWord, Verity.bind, Bind.bind, Pure.pure, Verity.pure, hp]

/-- An APR0 request in the current or a later epoch is not settled early. -/
theorem stopEpoch_settleApr0_notMature_success (user : Address) (s : ContractState)
    (he : (s.readSlot IdleCreditVault.epochNumber.slot).val ≤
      (s.readMapChain 219 [user.toNat] 1).val) :
    IdleCreditVault._settleApr0 user s = ContractResult.success () s := by
  by_cases hp : s.readMapChain 219 [user.toNat] 0 = 0
  · exact stopEpoch_settleApr0_noPrincipal_success user s hp
  · simp [IdleCreditVault._settleApr0, IdleCreditVault.structMember, Contracts.structMemberAt, Contracts.StorageKey.toWord,
      Contracts.StorageWord.fromWord, getStorage, Verity.bind, Bind.bind, Pure.pure,
      Verity.pure, hp, show s.readMapChain 219 [user.toNat] 1 ≥
        s.readSlot IdleCreditVault.epochNumber.slot from he]

/-- Mature APR0 principal at a zero recorded rate is moved into settled
principal, with the open principal and its epoch cleared exactly. -/
theorem stopEpoch_settleApr0_zeroRate_success (user : Address) (s t : ContractState)
    (hp : s.readMapChain 219 [user.toNat] 0 ≠ 0)
    (he : (s.readMapChain 219 [user.toNat] 1).val <
      (s.readSlot IdleCreditVault.epochNumber.slot).val)
    (hr : s.readMapUint IdleCreditVault.apr0RateByEpoch.slot
      (s.readMapChain 219 [user.toNat] 1) = 0)
    (h : IdleCreditVault._settleApr0 user s = ContractResult.success () t) :
    ∃ settled : Uint256,
      settled.val = (s.readMapChain 219 [user.toNat] 2).val +
        (s.readMapChain 219 [user.toNat] 0).val ∧
      t = ((s.writeMapChain 219 [user.toNat] 2 settled).writeMapChain 219 [user.toNat] 0 0
        |>.writeMapChain 219 [user.toNat] 1 0) := by
  unfold IdleCreditVault._settleApr0 at h
  peel principal s1 h1
  change ContractResult.success (s.readMapChain 219 [user.toNat] 0) s =
    ContractResult.success principal s1 at h1
  cases h1
  split at h
  · rename_i hz
    exact (hp (by simpa using hz)).elim
  · peel reqEpoch s2 h2
    change ContractResult.success (s.readMapChain 219 [user.toNat] 1) s =
      ContractResult.success reqEpoch s2 at h2
    cases h2
    peel epoch s3 h3
    obtain ⟨rfl, hs3⟩ := getStorage_inv h3
    subst s3
    split at h
    · rename_i hn
      exact (Nat.not_le_of_lt he hn).elim
    · peel oldSettled s4 h4
      change ContractResult.success (s.readMapChain 219 [user.toNat] 2) s =
        ContractResult.success oldSettled s4 at h4
      cases h4
      peel settled s5 h5
      obtain ⟨ha, hs5⟩ := addU_success.mp h5
      subst s5
      peel writeSettled s6 h6
      change ContractResult.success () (s.writeMapChain 219 [user.toNat] 2 settled) =
        ContractResult.success writeSettled s6 at h6
      cases h6
      peel rate s7 h7
      obtain ⟨rfl, rfl⟩ := getMappingUint_inv h7
      have hr' : (s.writeMapChain 219 [user.toNat] 2 settled).readMapUint
          IdleCreditVault.apr0RateByEpoch.slot (s.readMapChain 219 [user.toNat] 1) = 0 := by
        simpa [ContractState.readMapUint, ContractState.storageMapUint,
          ContractState.writeMapChain, ContractState.withStorageWords] using hr
      simp only [hr', bne_self_eq_false, Bool.false_eq_true, if_false] at h
      peel skipped ss hs
      obtain ⟨_, rfl⟩ := pure_success.mp hs
      peel clearPrincipal s8 h8
      change ContractResult.success ()
        ((s.writeMapChain 219 [user.toNat] 2 settled).writeMapChain 219 [user.toNat] 0 0) =
        ContractResult.success clearPrincipal s8 at h8
      cases h8
      change ContractResult.success () _ = ContractResult.success () t at h
      cases h
      exact ⟨settled, (safeAddU_some ha).1, rfl⟩

/-- Mature APR0 principal at a nonzero recorded rate receives exactly the
source's floor-divided interest before the open request is cleared. -/
theorem stopEpoch_settleApr0_withRate_success (user : Address) (s t : ContractState)
    (hp : s.readMapChain 219 [user.toNat] 0 ≠ 0)
    (he : (s.readMapChain 219 [user.toNat] 1).val <
      (s.readSlot IdleCreditVault.epochNumber.slot).val)
    (hr : s.readMapUint IdleCreditVault.apr0RateByEpoch.slot
      (s.readMapChain 219 [user.toNat] 1) ≠ 0)
    (h : IdleCreditVault._settleApr0 user s = ContractResult.success () t) :
    ∃ settled settledInterest : Uint256,
      settled.val = (s.readMapChain 219 [user.toNat] 2).val +
        (s.readMapChain 219 [user.toNat] 0).val ∧
      settledInterest.val = (s.readMapChain 219 [user.toNat] 3).val +
        (s.readMapChain 219 [user.toNat] 0).val *
          (s.readMapUint IdleCreditVault.apr0RateByEpoch.slot
            (s.readMapChain 219 [user.toNat] 1)).val / 1000000000000000000 ∧
      t = (((s.writeMapChain 219 [user.toNat] 2 settled).writeMapChain 219 [user.toNat] 3 settledInterest) |>.writeMapChain 219 [user.toNat] 0 0 |>.writeMapChain 219 [user.toNat] 1 0) := by
  unfold IdleCreditVault._settleApr0 at h
  peel principal s1 h1
  change ContractResult.success (s.readMapChain 219 [user.toNat] 0) s =
    ContractResult.success principal s1 at h1
  cases h1
  split at h
  · rename_i hz
    exact (hp (by simpa using hz)).elim
  · peel reqEpoch s2 h2
    change ContractResult.success (s.readMapChain 219 [user.toNat] 1) s =
      ContractResult.success reqEpoch s2 at h2
    cases h2
    peel epoch s3 h3
    obtain ⟨rfl, hs3⟩ := getStorage_inv h3
    subst s3
    split at h
    · rename_i hn
      exact (Nat.not_le_of_lt he hn).elim
    · peel oldSettled s4 h4
      change ContractResult.success (s.readMapChain 219 [user.toNat] 2) s =
        ContractResult.success oldSettled s4 at h4
      cases h4
      peel settled s5 h5
      obtain ⟨ha, hs5⟩ := addU_success.mp h5
      subst s5
      peel writeSettled s6 h6
      change ContractResult.success () (s.writeMapChain 219 [user.toNat] 2 settled) =
        ContractResult.success writeSettled s6 at h6
      cases h6
      peel rate s7 h7
      obtain ⟨rfl, rfl⟩ := getMappingUint_inv h7
      have hrword : (s.writeMapChain 219 [user.toNat] 2 settled).readMapUint
          IdleCreditVault.apr0RateByEpoch.slot (s.readMapChain 219 [user.toNat] 1) =
          s.readMapUint IdleCreditVault.apr0RateByEpoch.slot (s.readMapChain 219 [user.toNat] 1) := by
        simp [ContractState.readMapUint, ContractState.storageMapUint,
          ContractState.writeMapChain, ContractState.withStorageWords]
      simp only [hrword, bne_iff_ne] at h
      rw [if_pos hr] at h
      peel prod s8 h8
      obtain ⟨hm, rfl⟩ := mulU_success.mp h8
      peel interest s9 h9
      obtain ⟨hd, rfl⟩ := divU_success.mp h9
      peel oldInterest s10 h10
      change ContractResult.success
        ((s.writeMapChain 219 [user.toNat] 2 settled).readMapChain 219 [user.toNat] 3)
        (s.writeMapChain 219 [user.toNat] 2 settled) = ContractResult.success oldInterest s10 at h10
      have hread : (s.writeMapChain 219 [user.toNat] 2 settled).readMapChain 219 [user.toNat] 3 =
          s.readMapChain 219 [user.toNat] 3 := by simp
      rw [hread] at h10
      cases h10
      peel settledInterest s11 h11
      obtain ⟨hb, rfl⟩ := addU_success.mp h11
      peel writeInterest s12 h12
      change ContractResult.success ()
        ((s.writeMapChain 219 [user.toNat] 2 settled).writeMapChain 219 [user.toNat] 3 settledInterest) =
        ContractResult.success writeInterest s12 at h12
      cases h12
      peel clearPrincipal s13 h13
      change ContractResult.success ()
        (((s.writeMapChain 219 [user.toNat] 2 settled).writeMapChain 219 [user.toNat] 3 settledInterest) |>.writeMapChain 219 [user.toNat] 0 0) = ContractResult.success clearPrincipal s13 at h13
      cases h13
      change ContractResult.success () _ = ContractResult.success () t at h
      cases h
      refine ⟨settled, settledInterest, (safeAddU_some ha).1, ?_, rfl⟩
      rw [(safeAddU_some hb).1, (safeDivU_some hd).2, (safeMulU_some hm).1]
      rfl

/-- Explicit postvalues of all four APR0 user words on a mature request,
including a zero rate. The integer quotient is taken before interest is added. -/
theorem stopEpoch_settleApr0_mature_success (user : Address) (s t : ContractState)
    (hp : s.readMapChain 219 [user.toNat] 0 ≠ 0)
    (he : (s.readMapChain 219 [user.toNat] 1).val <
      (s.readSlot IdleCreditVault.epochNumber.slot).val)
    (h : IdleCreditVault._settleApr0 user s = ContractResult.success () t) :
    t.readMapChain 219 [user.toNat] 0 = 0 ∧
    t.readMapChain 219 [user.toNat] 1 = 0 ∧
    (t.readMapChain 219 [user.toNat] 2).val = (s.readMapChain 219 [user.toNat] 2).val +
      (s.readMapChain 219 [user.toNat] 0).val ∧
    (t.readMapChain 219 [user.toNat] 3).val = (s.readMapChain 219 [user.toNat] 3).val +
      (s.readMapChain 219 [user.toNat] 0).val *
        (s.readMapUint IdleCreditVault.apr0RateByEpoch.slot
          (s.readMapChain 219 [user.toNat] 1)).val / 1000000000000000000 := by
  by_cases hr : s.readMapUint IdleCreditVault.apr0RateByEpoch.slot (s.readMapChain 219 [user.toNat] 1) = 0
  · obtain ⟨settled, hv, rfl⟩ := stopEpoch_settleApr0_zeroRate_success user s t hp he hr h
    simp [hv, hr]
  · obtain ⟨settled, settledInterest, hpv, hiv, rfl⟩ :=
      stopEpoch_settleApr0_withRate_success user s t hp he hr h
    simp [hpv, hiv]

/-- Every successful APR0 user settlement preserves all scalar strategy slots,
including aggregate principal, pending withdrawals and the epoch counter. -/
theorem stopEpoch_settleApr0_slot_frame (user : Address) (s t : ContractState)
    (h : IdleCreditVault._settleApr0 user s = ContractResult.success () t) :
    ∀ n, t.readSlot n = s.readSlot n := by
  by_cases hp : s.readMapChain 219 [user.toNat] 0 = 0
  · rw [stopEpoch_settleApr0_noPrincipal_success user s hp] at h
    cases h
    exact fun _ => rfl
  · by_cases he : (s.readSlot IdleCreditVault.epochNumber.slot).val ≤
        (s.readMapChain 219 [user.toNat] 1).val
    · rw [stopEpoch_settleApr0_notMature_success user s he] at h
      cases h
      exact fun _ => rfl
    · have hm := Nat.lt_of_not_ge he
      by_cases hr : s.readMapUint IdleCreditVault.apr0RateByEpoch.slot (s.readMapChain 219 [user.toNat] 1) = 0
      · obtain ⟨settled, _, rfl⟩ := stopEpoch_settleApr0_zeroRate_success user s t hp hm hr h
        intro n
        simp
      · obtain ⟨settled, settledInterest, _, _, rfl⟩ :=
          stopEpoch_settleApr0_withRate_success user s t hp hm hr h
        intro n
        simp

/-- Dispatch primitive inversions by syntactic operation name, avoiding
unfolding unrelated generated calls during unification. -/
elab "stop_hs_head " suffix:str : tactic => Lean.Elab.Tactic.withMainContext do
  let hId ← Lean.Elab.Tactic.getFVarId (Lean.mkIdent `hs)
  let ty ← hId.getType
  let lhs := ty.getArg! 1 3
  let some head := lhs.getAppFn.constName? | throwError "nonconstant primitive head"
  unless head.toString.endsWith suffix.getString do
    throwError "different primitive head: {head}"

/-- Split a free generated condition using kernel-checked rewrites, without
running the general split tactic's simplifier over the remaining body. -/
elab "stop_split_h" : tactic => Lean.Elab.Tactic.withMainContext do
  let hName := Lean.mkIdent `h
  Lean.Elab.Tactic.evalTactic (← `(tactic| try dsimp -zeta only at $hName:ident))
  let hId ← Lean.Elab.Tactic.getFVarId hName
  let ty ← hId.getType
  let some e := ty.find? (fun e => e.isIte && !(e.getArg! 1 5).hasLooseBVars)
    | throwError "no free conditional in h"
  let cond ← Lean.Elab.Term.exprToSyntax (e.getArg! 1 5)
  Lean.Elab.Tactic.evalTactic (← `(tactic| (by_cases hbranch : $cond <;>
    first | rw [if_pos hbranch] at $hName:ident | rw [if_neg hbranch] at $hName:ident)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
/-- Every successful generated APR0 preparation clears aggregate APR0 principal,
including calls that start with no principal or accrue no APR0 interest. -/
theorem stopEpoch_prepare_principalCleared_success (ctx : Contracts.ExecutableCallContext)
    (interest : Uint256) (s t : ContractState) (v : Uint256 × Uint256)
    (h : IdleCreditVault.prepareStopEpochWithApr0 ctx interest s = ContractResult.success v t) :
    t.readSlot IdleCreditVault.apr0TotalPrincipal.slot = 0 := by
  simp -zeta only [IdleCreditVault.prepareStopEpochWithApr0, pair_bind_pure,
    IdleCreditVault.prepareStopEpochWithApr0Resolved, Bool.false_or,
    IdleCreditVault._cdoPendingWithdrawFees, IdleCreditVault._cdoGetContractValue,
    IdleCreditVault._cdoExpectedEpochInterest, IdleCreditVault._cdoFee,
    bind_assoc_c, pure_bind_c, Bool.decide_eq_true] at h
  peel auth s1 h1
  have ha := stopEpoch_onlyCdo_state _ _ _ h1
  subst s1
  repeat' first
    | (peel next st hs
       first
       | (stop_hs_head "getStorage"; obtain ⟨hv, he⟩ := getStorage_inv hs; subst st; subst next)
       | (stop_hs_head "getStorageAddr"; obtain ⟨hv, he⟩ := getStorageAddr_inv hs; subst st; subst next)
       | (stop_hs_head "setStorage"; have he := setStorage_inv hs; subst st)
       | (stop_hs_head "setMappingUint"; have he := setMappingUint_inv hs; subst st)
       | (stop_hs_head "addPanic"; obtain ⟨hv, he⟩ := addU_success.mp hs; subst st; clear hv)
       | (stop_hs_head "subPanic"; obtain ⟨hv, he⟩ := subU_success.mp hs; subst st; clear hv)
       | (stop_hs_head "mulPanic"; obtain ⟨hv, he⟩ := mulU_success.mp hs; subst st; clear hv)
       | (stop_hs_head "divPanic"; obtain ⟨hv, he⟩ := divU_success.mp hs; subst st; clear hv)
       | (stop_hs_head "pure"; obtain ⟨hv, he⟩ := pure_success.mp hs; subst st; subst next)
       | (stop_hs_head "revertCustomError"; exact absurd hs revertCustomError_not_success)
       | (stop_hs_head "externalStaticCallContractWordsTo"; obtain ⟨calls, rd, he⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hs; subst st)
       all_goals try clear hs)
    | stop_split_h
  all_goals
    obtain ⟨_, rfl⟩ := pure_success.mp h
    simp_all [withCallsRd_readSlot, ContractState.readSlot_writeSlot_same, beq_iff_eq]

/-- The generated preparation hop clears the strategy's parked aggregate APR0
principal, for every successful principal/no-principal preparation path. -/
theorem stopEpoch_prepare_principalCleared_hop (ctx : Contracts.ExecutableCallContext)
    (strat tok : Address) (interest : Uint256) (s t : ContractState) (v : Uint256 × Uint256)
    (hI : CdoInv strat tok s)
    (h : IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx strat interest s =
      ContractResult.success v t) :
    t.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 := by
  simp only [IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0,
    IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved] at h
  peel pair r hpair
  rcases pair with ⟨expected, fees⟩
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  obtain ⟨post, hp, rfl⟩ := (hopCall_success hI.this_ne_strat).mp hpair
  have hv := stopEpoch_prepare_principalCleared_success ctx interest _ _ _ (by
    simpa only [IdleCreditVault.prepareStopEpochWithApr0, pair_bind_pure] using hp)
  rw [ContractState.exitHop_contractSlot_callee]
  exact hv

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
/-- Preparation changes no scalar strategy slot except aggregate APR0 principal
and the pending withdrawal liability. -/
theorem stopEpoch_prepare_slot_frame (ctx : Contracts.ExecutableCallContext)
    (interest : Uint256) (s t : ContractState) (v : Uint256 × Uint256)
    (h : IdleCreditVault.prepareStopEpochWithApr0 ctx interest s = ContractResult.success v t)
    (n : Nat) (hp : n ≠ IdleCreditVault.apr0TotalPrincipal.slot)
    (hw : n ≠ IdleCreditVault.pendingWithdraws.slot) : t.readSlot n = s.readSlot n := by
  have hmap (a : ContractState) (m : Nat) (k w : Uint256) :
      (a.writeMapUint m k w).readSlot n = a.readSlot n := by simp [ContractState.readSlot]
  simp -zeta only [IdleCreditVault.prepareStopEpochWithApr0, pair_bind_pure,
    IdleCreditVault.prepareStopEpochWithApr0Resolved, Bool.false_or,
    IdleCreditVault._cdoPendingWithdrawFees, IdleCreditVault._cdoGetContractValue,
    IdleCreditVault._cdoExpectedEpochInterest, IdleCreditVault._cdoFee,
    bind_assoc_c, pure_bind_c, Bool.decide_eq_true] at h
  peel auth s1 h1
  have ha := stopEpoch_onlyCdo_state _ _ _ h1
  subst s1
  repeat' first
    | (peel next st hs
       first
       | (stop_hs_head "getStorage"; obtain ⟨hv, he⟩ := getStorage_inv hs; subst st; subst next)
       | (stop_hs_head "getStorageAddr"; obtain ⟨hv, he⟩ := getStorageAddr_inv hs; subst st; subst next)
       | (stop_hs_head "setStorage"; have he := setStorage_inv hs; subst st)
       | (stop_hs_head "setMappingUint"; have he := setMappingUint_inv hs; subst st)
       | (stop_hs_head "addPanic"; obtain ⟨hv, he⟩ := addU_success.mp hs; subst st; clear hv)
       | (stop_hs_head "subPanic"; obtain ⟨hv, he⟩ := subU_success.mp hs; subst st; clear hv)
       | (stop_hs_head "mulPanic"; obtain ⟨hv, he⟩ := mulU_success.mp hs; subst st; clear hv)
       | (stop_hs_head "divPanic"; obtain ⟨hv, he⟩ := divU_success.mp hs; subst st; clear hv)
       | (stop_hs_head "pure"; obtain ⟨hv, he⟩ := pure_success.mp hs; subst st; subst next)
       | (stop_hs_head "revertCustomError"; exact absurd hs revertCustomError_not_success)
       | (stop_hs_head "externalStaticCallContractWordsTo"; obtain ⟨calls, rd, he⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hs; subst st)
       all_goals try clear hs)
    | stop_split_h
  all_goals
    obtain ⟨_, rfl⟩ := pure_success.mp h
    simp_all [withCallsRd_readSlot, ContractState.readSlot_writeSlot_other, hmap, hp, hw]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
/-- With no expected interest and no override, generated preparation returns
unchanged fees and pending withdrawals, and clears any aggregate APR0 principal. -/
theorem stopEpoch_prepare_zeroExpected_success (base : Contracts.ExecutableCallContext)
    (cdo strat tok : Address) (interest : Uint256) (s t : ContractState) (v : Uint256 × Uint256)
    (hne : s.thisAddress ≠ cdo)
    (hcdo : s.readAddrSlot IdleCreditVault.idleCDO.slot = cdo)
    (hi : ¬ interest > 1)
    (hz : s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.expectedEpochInterest.slot) = 0)
    (h : IdleCreditVault.prepareStopEpochWithApr0
      (base.withLinks (Links.paretoLinks cdo strat tok)) interest s = ContractResult.success v t) :
    v = (0, s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.pendingWithdrawFees.slot)) ∧
    t.readSlot IdleCreditVault.pendingWithdraws.slot = s.readSlot IdleCreditVault.pendingWithdraws.slot ∧
    t.readSlot IdleCreditVault.apr0TotalPrincipal.slot = 0 ∧
    ∀ key, key ≠ .slot IdleCreditVault.apr0TotalPrincipal.slot →
      t.storageWords key = s.storageWords key := by
  simp -zeta only [IdleCreditVault.prepareStopEpochWithApr0, pair_bind_pure,
    IdleCreditVault.prepareStopEpochWithApr0Resolved, Bool.false_or,
    IdleCreditVault._cdoPendingWithdrawFees, IdleCreditVault._cdoGetContractValue,
    IdleCreditVault._cdoExpectedEpochInterest, IdleCreditVault._cdoFee,
    bind_assoc_c, pure_bind_c, Bool.decide_eq_true] at h
  peel auth s1 h1
  have ha := stopEpoch_onlyCdo_state _ _ _ h1
  subst s1
  peel cd s2 h2
  obtain ⟨hcd, he2⟩ := getStorageAddr_inv h2
  subst s2
  rw [hcdo] at hcd
  subst cd
  peel fees s3 h3
  have hfees := StepsLinks.cdoWordField_read_withLinks base (strat := strat) (tok := tok)
    (fld := IdleCDOEpochVariant.pendingWithdrawFees) (fun w => rfl)
    (by simp [Links.paretoLinks, Links.cdoLinks]) hne h3
  subst fees
  obtain ⟨calls3, rd3, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ h3
  peel tvl s4 h4
  obtain ⟨calls4, rd4, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ h4
  simp only [decide_eq_true_eq] at h
  rw [if_neg hi] at h
  peel expected s5 h5
  have hne' : (withCallsRd (withCallsRd s calls3 rd3) calls4 rd4).thisAddress ≠ cdo := hne
  have hexp := StepsLinks.cdoWordField_read_withLinks base (strat := strat) (tok := tok)
    (fld := IdleCDOEpochVariant.expectedEpochInterest) (fun w => rfl)
    (Links.paretoLinks_expectedEpochInterest cdo strat tok) hne' h5
  have he0 : expected = 0 := hexp.trans hz
  subst expected
  obtain ⟨calls5, rd5, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ h5
  have hpne : IdleCreditVault.pendingWithdraws.slot ≠ IdleCreditVault.apr0TotalPrincipal.slot := by decide
  repeat' first
    | (peel next st hs
       first
       | (stop_hs_head "getStorage"; obtain ⟨hv, he⟩ := getStorage_inv hs; subst st; subst next)
       | (stop_hs_head "getStorageAddr"; obtain ⟨hv, he⟩ := getStorageAddr_inv hs; subst st; subst next)
       | (stop_hs_head "setStorage"; have he := setStorage_inv hs; subst st)
       | (stop_hs_head "setMappingUint"; have he := setMappingUint_inv hs; subst st)
       | (stop_hs_head "addPanic"; obtain ⟨hv, he⟩ := addU_success.mp hs; subst st; clear hv)
       | (stop_hs_head "subPanic"; obtain ⟨hv, he⟩ := subU_success.mp hs; subst st; clear hv)
       | (stop_hs_head "mulPanic"; obtain ⟨hv, he⟩ := mulU_success.mp hs; subst st; clear hv)
       | (stop_hs_head "divPanic"; obtain ⟨hv, he⟩ := divU_success.mp hs; subst st; clear hv)
       | (stop_hs_head "pure"; obtain ⟨hv, he⟩ := pure_success.mp hs; subst st; subst next)
       | (stop_hs_head "revertCustomError"; exact absurd hs revertCustomError_not_success)
       | (stop_hs_head "externalStaticCallContractWordsTo"; obtain ⟨calls, rd, he⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hs; subst st)
       all_goals try clear hs)
    | stop_split_h
  all_goals
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    simp_all [withCallsRd_readSlot, ContractState.readSlot_writeSlot_other, ContractState.readSlot_writeSlot_same, hpne, beq_iff_eq]
  all_goals
    intro key hk
    simp [ContractState.writeSlot, hk]

/-- The zero-expected-interest preparation path as observed from the actual
CDO-to-strategy hop, including pending liability and aggregate principal. -/
theorem stopEpoch_prepare_zeroExpected_hop (base : Contracts.ExecutableCallContext)
    (strat tok : Address) (interest : Uint256) (s t : ContractState) (v : Uint256 × Uint256)
    (hI : CdoInv strat tok s)
    (hcdo : wordToAddress (s.storageWords (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))) =
      s.thisAddress)
    (hi : ¬ interest > 1)
    (hz : s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot = 0)
    (h : IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0
      (base.withLinks (Links.paretoLinks s.thisAddress strat tok)) strat interest s =
      ContractResult.success v t) :
    v = (0, s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) ∧
    t.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) =
      s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) ∧
    t.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 := by
  simp only [IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0,
    IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved] at h
  peel pair r hpair
  rcases pair with ⟨expected, fees⟩
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  obtain ⟨post, hp, rfl⟩ := (hopCall_success hI.this_ne_strat).mp hpair
  have hne : (s.enterHop s.thisAddress strat).thisAddress ≠ s.thisAddress := hI.this_ne_strat.symm
  have hc : (s.enterHop s.thisAddress strat).readAddrSlot IdleCreditVault.idleCDO.slot = s.thisAddress := hcdo
  have hz' : (s.enterHop s.thisAddress strat).storageWords
      (.contractSlot s.thisAddress.toNat IdleCDOEpochVariant.expectedEpochInterest.slot) = 0 := by
    simpa [ContractState.enterHop, ContractState.switchSlotWorld,
      ContractState.withStorageWords, ContractState.readSlot, ContractState.storage] using hz
  have hv := stopEpoch_prepare_zeroExpected_success base s.thisAddress strat tok interest
    (s.enterHop s.thisAddress strat) post (expected, fees) hne hc hi hz' (by
      simpa only [IdleCreditVault.prepareStopEpochWithApr0, pair_bind_pure] using hp)
  refine ⟨?_, ?_, ?_⟩
  · simpa [ContractState.enterHop, ContractState.switchSlotWorld,
      ContractState.withStorageWords, ContractState.readSlot, ContractState.storage] using hv.1
  · rw [ContractState.exitHop_contractSlot_callee]
    exact hv.2.1
  · rw [ContractState.exitHop_contractSlot_callee]
    exact hv.2.2.1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
/-- APR0 allocation conserves the override interest between the returned active
interest and the increase in the pending withdrawal liability. -/
theorem stopEpoch_prepare_override_conservation (ctx : Contracts.ExecutableCallContext)
    (interest : Uint256) (s t : ContractState) (v : Uint256 × Uint256)
    (hi : interest > 1)
    (h : IdleCreditVault.prepareStopEpochWithApr0 ctx interest s = ContractResult.success v t) :
    v.1.val + (t.readSlot IdleCreditVault.pendingWithdraws.slot).val =
      interest.val + (s.readSlot IdleCreditVault.pendingWithdraws.slot).val := by
  have hmap (a : ContractState) (m : Nat) (k w : Uint256) :
      (a.writeMapUint m k w).readSlot IdleCreditVault.pendingWithdraws.slot =
        a.readSlot IdleCreditVault.pendingWithdraws.slot := by simp [ContractState.readSlot]
  have hpne : IdleCreditVault.pendingWithdraws.slot ≠ IdleCreditVault.apr0TotalPrincipal.slot := by decide
  simp -zeta only [IdleCreditVault.prepareStopEpochWithApr0, pair_bind_pure,
    IdleCreditVault.prepareStopEpochWithApr0Resolved, Bool.false_or,
    IdleCreditVault._cdoPendingWithdrawFees, IdleCreditVault._cdoGetContractValue,
    IdleCreditVault._cdoExpectedEpochInterest, IdleCreditVault._cdoFee,
    bind_assoc_c, pure_bind_c, Bool.decide_eq_true] at h
  peel auth s1 h1
  have ha := stopEpoch_onlyCdo_state _ _ _ h1
  subst s1
  repeat' first
    | (peel next st hs
       first
       | (stop_hs_head "getStorage"; obtain ⟨hv, he⟩ := getStorage_inv hs; subst st; subst next)
       | (stop_hs_head "getStorageAddr"; obtain ⟨hv, he⟩ := getStorageAddr_inv hs; subst st; subst next)
       | (stop_hs_head "setStorage"; have he := setStorage_inv hs; subst st)
       | (stop_hs_head "setMappingUint"; have he := setMappingUint_inv hs; subst st)
       | (stop_hs_head "addPanic"; obtain ⟨hv, he⟩ := addU_success.mp hs; subst st; have hNat := (safeAddU_some hv).1; clear hv)
       | (stop_hs_head "subPanic"; obtain ⟨hv, he⟩ := subU_success.mp hs; subst st; have hNat := safeSubU_some hv; clear hv)
       | (stop_hs_head "mulPanic"; obtain ⟨hv, he⟩ := mulU_success.mp hs; subst st; clear hv)
       | (stop_hs_head "divPanic"; obtain ⟨hv, he⟩ := divU_success.mp hs; subst st; clear hv)
       | (stop_hs_head "pure"; obtain ⟨hv, he⟩ := pure_success.mp hs; subst st; subst next)
       | (stop_hs_head "revertCustomError"; exact absurd hs revertCustomError_not_success)
       | (stop_hs_head "externalStaticCallContractWordsTo"; obtain ⟨calls, rd, he⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hs; subst st)
       all_goals try clear hs)
    | stop_split_h
  all_goals
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    simp_all [withCallsRd_readSlot, ContractState.readSlot_writeSlot_other,
      ContractState.readSlot_writeSlot_same, hmap, hpne, beq_iff_eq]
  all_goals omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
/-- For faithful CDO callbacks, preparation conserves expected/override interest
between active interest returned to the CDO and the pending withdrawal liability,
with or without aggregate APR0 principal and on every allocation branch. -/
theorem stopEpoch_prepare_interest_conservation (base : Contracts.ExecutableCallContext)
    (cdo strat tok : Address) (interest : Uint256) (s t : ContractState) (v : Uint256 × Uint256)
    (hne : s.thisAddress ≠ cdo)
    (hcdo : s.readAddrSlot IdleCreditVault.idleCDO.slot = cdo)
    (h : IdleCreditVault.prepareStopEpochWithApr0
      (base.withLinks (Links.paretoLinks cdo strat tok)) interest s = ContractResult.success v t) :
    v.1.val + (t.readSlot IdleCreditVault.pendingWithdraws.slot).val =
      (if interest > 1 then interest.val else
        (s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.expectedEpochInterest.slot)).val) +
      (s.readSlot IdleCreditVault.pendingWithdraws.slot).val := by
  by_cases hi : interest > 1
  · simpa only [if_pos hi] using stopEpoch_prepare_override_conservation _ interest s t v hi h
  · rw [if_neg hi]
    have hmap (a : ContractState) (m : Nat) (k w : Uint256) :
        (a.writeMapUint m k w).readSlot IdleCreditVault.pendingWithdraws.slot =
          a.readSlot IdleCreditVault.pendingWithdraws.slot := by simp [ContractState.readSlot]
    simp -zeta only [IdleCreditVault.prepareStopEpochWithApr0, pair_bind_pure,
      IdleCreditVault.prepareStopEpochWithApr0Resolved, Bool.false_or,
      IdleCreditVault._cdoPendingWithdrawFees, IdleCreditVault._cdoGetContractValue,
      IdleCreditVault._cdoExpectedEpochInterest, IdleCreditVault._cdoFee,
      bind_assoc_c, pure_bind_c, Bool.decide_eq_true] at h
    peel auth s1 h1
    have ha := stopEpoch_onlyCdo_state _ _ _ h1
    subst s1
    peel cd s2 h2
    obtain ⟨hcd, he2⟩ := getStorageAddr_inv h2
    subst s2
    rw [hcdo] at hcd
    subst cd
    peel fees s3 h3
    have hfees := StepsLinks.cdoWordField_read_withLinks base (strat := strat) (tok := tok)
      (fld := IdleCDOEpochVariant.pendingWithdrawFees) (fun w => rfl)
      (by simp [Links.paretoLinks, Links.cdoLinks]) hne h3
    subst fees
    obtain ⟨calls3, rd3, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ h3
    peel tvl s4 h4
    obtain ⟨calls4, rd4, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ h4
    simp only [decide_eq_true_eq] at h
    rw [if_neg hi] at h
    peel expected s5 h5
    have hne' : (withCallsRd (withCallsRd s calls3 rd3) calls4 rd4).thisAddress ≠ cdo := hne
    have hexp := StepsLinks.cdoWordField_read_withLinks base (strat := strat) (tok := tok)
      (fld := IdleCDOEpochVariant.expectedEpochInterest) (fun w => rfl)
      (Links.paretoLinks_expectedEpochInterest cdo strat tok) hne' h5
    subst expected
    obtain ⟨calls5, rd5, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ h5
    have hpne : IdleCreditVault.pendingWithdraws.slot ≠ IdleCreditVault.apr0TotalPrincipal.slot := by decide
    repeat' first
      | (peel next st hs
         first
         | (stop_hs_head "getStorage"; obtain ⟨hv, he⟩ := getStorage_inv hs; subst st; subst next)
         | (stop_hs_head "getStorageAddr"; obtain ⟨hv, he⟩ := getStorageAddr_inv hs; subst st; subst next)
         | (stop_hs_head "setStorage"; have he := setStorage_inv hs; subst st)
         | (stop_hs_head "setMappingUint"; have he := setMappingUint_inv hs; subst st)
         | (stop_hs_head "addPanic"; obtain ⟨hv, he⟩ := addU_success.mp hs; subst st; have hNat := (safeAddU_some hv).1; clear hv)
         | (stop_hs_head "subPanic"; obtain ⟨hv, he⟩ := subU_success.mp hs; subst st; have hNat := safeSubU_some hv; clear hv)
         | (stop_hs_head "mulPanic"; obtain ⟨hv, he⟩ := mulU_success.mp hs; subst st; clear hv)
         | (stop_hs_head "divPanic"; obtain ⟨hv, he⟩ := divU_success.mp hs; subst st; clear hv)
         | (stop_hs_head "pure"; obtain ⟨hv, he⟩ := pure_success.mp hs; subst st; subst next)
         | (stop_hs_head "revertCustomError"; exact absurd hs revertCustomError_not_success)
         | (stop_hs_head "externalStaticCallContractWordsTo"; obtain ⟨calls, rd, he⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hs; subst st)
         all_goals try clear hs)
      | stop_split_h
    all_goals
      obtain ⟨rfl, rfl⟩ := pure_success.mp h
      simp_all [withCallsRd_readSlot, ContractState.readSlot_writeSlot_other,
        ContractState.readSlot_writeSlot_same, hmap, hpne, beq_iff_eq]
    all_goals omega


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
/-- The generated preparation rate is unchanged when no pending interest is
added; otherwise it is the exact floor-divided pending-interest allocation per
unit of the pre-state APR0 principal. -/
theorem stopEpoch_prepare_rate_success (ctx : Contracts.ExecutableCallContext)
    (interest : Uint256) (s t : ContractState) (v : Uint256 × Uint256)
    (h : IdleCreditVault.prepareStopEpochWithApr0 ctx interest s = ContractResult.success v t) :
    (t.readMapUint IdleCreditVault.apr0RateByEpoch.slot (s.readSlot IdleCreditVault.epochNumber.slot)).val =
      (if (t.readSlot IdleCreditVault.pendingWithdraws.slot).val =
          (s.readSlot IdleCreditVault.pendingWithdraws.slot).val then
        (s.readMapUint IdleCreditVault.apr0RateByEpoch.slot (s.readSlot IdleCreditVault.epochNumber.slot)).val
      else ((t.readSlot IdleCreditVault.pendingWithdraws.slot).val -
        (s.readSlot IdleCreditVault.pendingWithdraws.slot).val) * 1000000000000000000 /
        (s.readSlot IdleCreditVault.apr0TotalPrincipal.slot).val) := by
  have hmapSlot (a : ContractState) (m n : Nat) (k w : Uint256) :
      (a.writeMapUint m k w).readSlot n = a.readSlot n := by simp [ContractState.readSlot]
  have hslotRate (a : ContractState) (n : Nat) (w k : Uint256) :
      (a.writeSlot n w).readMapUint IdleCreditVault.apr0RateByEpoch.slot k =
        a.readMapUint IdleCreditVault.apr0RateByEpoch.slot k := by
    simp [ContractState.readMapUint, ContractState.storageMapUint, ContractState.writeSlot]
  have hcallsRate (a : ContractState) (calls : List ExternalCall) (rd : List Nat) (k : Uint256) :
      (withCallsRd a calls rd).readMapUint IdleCreditVault.apr0RateByEpoch.slot k =
        a.readMapUint IdleCreditVault.apr0RateByEpoch.slot k := rfl
  have hzero (w : Uint256) : w.val = 0 ↔ w = 0 := by
    constructor
    · intro he
      exact Verity.Core.Uint256.ext he
    · intro he
      rw [he]
      rfl
  have hpne : IdleCreditVault.pendingWithdraws.slot ≠ IdleCreditVault.apr0TotalPrincipal.slot := by decide
  have hepne : IdleCreditVault.epochNumber.slot ≠ IdleCreditVault.pendingWithdraws.slot := by decide
  have heane : IdleCreditVault.epochNumber.slot ≠ IdleCreditVault.apr0TotalPrincipal.slot := by decide
  have hscale : (1000000000000000000 : Uint256).val = 1000000000000000000 := by decide
  simp -zeta only [IdleCreditVault.prepareStopEpochWithApr0, pair_bind_pure,
    IdleCreditVault.prepareStopEpochWithApr0Resolved, Bool.false_or,
    IdleCreditVault._cdoPendingWithdrawFees, IdleCreditVault._cdoGetContractValue,
    IdleCreditVault._cdoExpectedEpochInterest, IdleCreditVault._cdoFee,
    bind_assoc_c, pure_bind_c, Bool.decide_eq_true] at h
  peel auth s1 h1
  have ha := stopEpoch_onlyCdo_state _ _ _ h1
  subst s1
  repeat' first
    | (peel next st hs
       first
       | (stop_hs_head "getStorage"; obtain ⟨hv, he⟩ := getStorage_inv hs; subst st; subst next)
       | (stop_hs_head "getStorageAddr"; obtain ⟨hv, he⟩ := getStorageAddr_inv hs; subst st; subst next)
       | (stop_hs_head "setStorage"; have he := setStorage_inv hs; subst st)
       | (stop_hs_head "setMappingUint"; have he := setMappingUint_inv hs; subst st)
       | (stop_hs_head "addPanic"; obtain ⟨hv, he⟩ := addU_success.mp hs; subst st; have hNat := (safeAddU_some hv).1; clear hv)
       | (stop_hs_head "subPanic"; obtain ⟨hv, he⟩ := subU_success.mp hs; subst st; have hNat := safeSubU_some hv; clear hv)
       | (stop_hs_head "mulPanic"; obtain ⟨hv, he⟩ := mulU_success.mp hs; subst st; have hNat := (safeMulU_some hv).1; clear hv)
       | (stop_hs_head "divPanic"; obtain ⟨hv, he⟩ := divU_success.mp hs; subst st; have hNat := (safeDivU_some hv).2; clear hv)
       | (stop_hs_head "pure"; obtain ⟨hv, he⟩ := pure_success.mp hs; subst st; subst next)
       | (stop_hs_head "revertCustomError"; exact absurd hs revertCustomError_not_success)
       | (stop_hs_head "externalStaticCallContractWordsTo"; obtain ⟨calls, rd, he⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hs; subst st)
       all_goals try clear hs)
    | stop_split_h
  all_goals
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    simp_all [withCallsRd_readSlot, ContractState.readSlot_writeSlot_other,
      ContractState.readSlot_writeSlot_same, ContractState.readMapUint_writeMapUint_same,
      hmapSlot, hslotRate, hcallsRate, hpne, hepne, heane, hscale, ← hzero, beq_iff_eq]
  all_goals omega

end ParetoCreditVault.Audit.Verity.Source.Steps
