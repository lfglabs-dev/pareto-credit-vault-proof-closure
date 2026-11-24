import ParetoCreditVault.Audit.Verity.Source.Steps.StopCompose
import ParetoCreditVault.Audit.Verity.Source.Steps.EpochOps

/-!
Explicit storage effects for the normal cash stop segments: full pending funding,
fee-receiver/owner cash splitting, and accounting with fees capped by available
interest. The factor lemmas identify these prefixes of the literal generated
segments in `StopCompose`; the success lemmas compute their complete storage
post-states up to events, calls and returndata.
-/
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.StepsCdo

/-- Cash fee paid to the fee receiver, with the generated integer rounding. -/
def stopFeeReceiverValue (s : ContractState) (amount : Uint256) : Uint256 :=
  EVM.Uint256.div (EVM.Uint256.mul amount (s.readSlot IdleCDOEpochVariant.feeSplit.slot))
    IdleCDOEpochVariant.FULL_ALLOC

/-- Both transfers made by the cash fee channel. -/
def stopTransferFeeState (s : ContractState) (amount : Uint256) : ContractState :=
  let received := stopFeeReceiverValue s amount
  let first := underlyingsToState s (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot) received
  underlyingsToState first (s.readAddrSlot IdleCDOEpochVariant._owner.slot)
    (EVM.Uint256.sub amount received)

set_option maxHeartbeats 1000000 in
theorem stopFeeReceiverAmount_value {amount : Uint256} {s t : ContractState} {v : Uint256}
    (h : IdleCDOEpochVariant._feeReceiverAmount amount s = .success v t) :
    v = stopFeeReceiverValue s amount ∧ t = s := by
  simp only [IdleCDOEpochVariant._feeReceiverAmount] at h
  request_run
  exact ⟨rfl, rfl⟩

set_option maxHeartbeats 1000000 in
theorem stopTransferFee_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {amount : Uint256} {s t : ContractState}
    (hI : StopInv strat tok aa s)
    (h : IdleCDOEpochVariant._transferFeeUnderlyings ctx amount s = .success () t) :
    Jrnl (stopTransferFeeState s amount) t := by
  unfold IdleCDOEpochVariant._transferFeeUnderlyings at h
  peel received s1 hreceived
  obtain ⟨hr, hs1⟩ := stopFeeReceiverAmount_value hreceived
  subst s1
  subst received
  gaddrK receiver hreceiver
  subst hreceiver
  peel ignored u hfirst
  have hf := stop_transferUnderlyings_frame (strat := strat) (tok := tok) (aa := aa)
    ctx (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot) (stopFeeReceiverValue s amount)
    s ignored u hI hfirst
  have hne : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot := by
    rw [show s.readAddrSlot tokenAddrSlot = tok from hI.base.tok_eq]
    exact hI.base.this_ne_tok
  have hj : Jrnl (underlyingsToState s
      (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot) (stopFeeReceiverValue s amount)) u :=
    transferUnderlyings_success (ctx := ctx) hne hfirst
  simp only [IdleCDOEpochVariant.owner, bind_assoc_c, pure_bind_c] at h
  gaddrK owner howner
  have ho : owner = s.readAddrSlot IdleCDOEpochVariant._owner.slot :=
    howner.trans (hf.1.addr_eq _)
  subst ho
  peel rest sr hr
  obtain ⟨harith, hsr⟩ := subU_success.mp hr
  subst sr
  have hrest := request_sub_value harith
  subst rest
  have hne' : u.thisAddress ≠ u.readAddrSlot tokenAddrSlot := by
    rw [hf.1.this_eq, hf.1.addr_eq]
    exact hne
  have hx := transferUnderlyings_success (ctx := ctx) hne' h
  change u = withJ _ u.events u.calls u.returndata at hj
  rw [hj, underlyingsToState_withJ] at hx
  exact hx.of_withJ

open ParetoCreditVault.Audit.Verity.Source.Strategy

/-- Full pending funding in strategy coordinates; the pending basis is cleared
before its underlying is moved from the CDO to the strategy. -/
def stopCollectFullState (s : ContractState) : ContractState :=
  let amount := s.readSlot IdleCreditVault.pendingWithdraws.slot
  let u := s.writeSlot IdleCreditVault.pendingWithdraws.slot 0
  if amount != 0 then
    hopEffect u (s.readAddrSlot IdleCreditVault.underlyingToken.slot)
      (fun w => erc20TransferFromState w (s.readAddrSlot IdleCreditVault.idleCDO.slot)
        s.thisAddress amount)
  else u

set_option maxHeartbeats 1500000 in
theorem stopCollectFull_success {ctx : Contracts.ExecutableCallContext} {s t : ContractState}
    (hne : s.thisAddress ≠ s.readAddrSlot IdleCreditVault.underlyingToken.slot)
    (h : IdleCreditVault.collectWithdrawFunds ctx
      (s.readSlot IdleCreditVault.pendingWithdraws.slot) s = .success () t) :
    Jrnl (stopCollectFullState s) t := by
  unfold IdleCreditVault.collectWithdrawFunds at h
  peel ignored s1 hown
  have hs1 := stopEpoch_onlyCdo_state _ _ _ hown
  subst s1
  peel basis s2 hb
  obtain ⟨hv, hs2⟩ := getStorage_inv hb
  subst s2
  subst basis
  rw [if_neg (show ¬ (s.readSlot IdleCreditVault.pendingWithdraws.slot <
    s.readSlot IdleCreditVault.pendingWithdraws.slot) from Nat.lt_irrefl _)] at h
  peel rest s3 hr
  obtain ⟨hs, hs3⟩ := subU_success.mp hr
  subst s3
  have hz : rest = 0 := by
    apply Verity.Core.Uint256.ext
    simpa using (safeSubU_some hs).2
  subst rest
  peel ignored2 s4 hw
  have hs4 := setStorage_inv hw
  subst s4
  unfold stopCollectFullState
  split at h
  · rename_i hpos
    rw [if_pos hpos]
    gaddrK token htoken
    gaddrK cdo hcdo
    peel self s5 hself
    obtain ⟨hv, hs5⟩ := contractAddress_inv hself
    subst s5
    subst self
    simp only [readAddrSlot_writeSlot] at htoken hcdo
    subst token
    subst cdo
    unfold IdleCreditVault._safeTransferFrom at h
    obtain ⟨ok, u, hhop, hreq⟩ := bindM_success.mp h
    obtain ⟨-, heq⟩ := require_inv hreq
    subst u
    exact hopCall_effect (by simpa using hne)
      (fun u t v hb => (erc20_transferFrom_success hb).2) hhop
  · rename_i hz
    rw [if_neg hz]
    obtain ⟨-, heq⟩ := pure_success.mp h
    subst t
    exact Jrnl.refl _

/-- Full pending funding in the CDO's world. -/
def stopCollectFullHopState (s : ContractState) (strat : Address) : ContractState :=
  hopEffect s strat stopCollectFullState

set_option maxHeartbeats 1500000 in
theorem stopCollectFullHop_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {s t : ContractState}
    (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : IdleCDOEpochVariant._strategyCollectWithdrawFunds ctx strat
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) s =
      .success () t) : Jrnl (stopCollectFullHopState s strat) t := by
  change Contract.hopCall strat (IdleCreditVault.collectWithdrawFunds ctx
    (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot))) s =
      .success () t at h
  apply hopCall_effect' hI.base.this_ne_strat ?_ h
  intro u v hc
  have hc' : IdleCreditVault.collectWithdrawFunds ctx
      ((s.enterHop s.thisAddress strat).readSlot IdleCreditVault.pendingWithdraws.slot)
      (s.enterHop s.thisAddress strat) = .success () u := by
    cases v
    simpa only [ContractState.enterHop_readSlot] using hc
  exact stopCollectFull_success (by simpa [stratTok, ContractState.readAddrSlot, ContractState.storageAddr,
    ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords] using hUT) hc'

/-- The two generated payment calls on the normal cash funding segment. -/
def stopCashPay (ctx : Contracts.ExecutableCallContext) (strat : Address)
    (pending pendingFees : Uint256) : Contract Unit := do
  IdleCDOEpochVariant._strategyCollectWithdrawFunds ctx strat pending
  IdleCDOEpochVariant._transferFeeUnderlyings ctx pendingFees

/-- Pure storage effect of the payments when the full pending basis is funded. -/
def stopCashPayState (s : ContractState) (strat : Address) (pendingFees : Uint256) : ContractState :=
  stopTransferFeeState (stopCollectFullHopState s strat) pendingFees

/-- The generated performance-fee charge on the epoch's net interest, in excess of
the management fees accrued since the epoch opened. -/
def stopPerfCharge (gross pendingFees : Uint256) : Contract Unit := do
  let interest ← Verity.Stdlib.Math.SubPanic.subPanic gross pendingFees
  let unclaimed ← getStorage IdleCDOEpochVariant.unclaimedFees
  let opening ← getStorage IdleCDOEpochVariant.openingUnclaimedFees
  let mgmt ← Verity.Stdlib.Math.SubPanic.subPanic unclaimed opening
  let perf ← IdleCDOEpochVariant._performanceFee interest mgmt
  let next ← Verity.Stdlib.Math.AddPanic.addPanic unclaimed perf
  setStorage IdleCDOEpochVariant.unclaimedFees next

/-- Performance fee charged by `stopPerfCharge`. -/
def stopPerfFeeValue (s : ContractState) (gross pendingFees : Uint256) : Uint256 :=
  performanceFeeValue s (EVM.Uint256.sub gross pendingFees)
    (EVM.Uint256.sub (s.readSlot IdleCDOEpochVariant.unclaimedFees.slot)
      (s.readSlot IdleCDOEpochVariant.openingUnclaimedFees.slot))

/-- Storage effect of the performance-fee charge. -/
def stopPerfChargeState (s : ContractState) (gross pendingFees : Uint256) : ContractState :=
  s.writeSlot IdleCDOEpochVariant.unclaimedFees.slot
    (EVM.Uint256.add (s.readSlot IdleCDOEpochVariant.unclaimedFees.slot)
      (stopPerfFeeValue s gross pendingFees))

set_option maxHeartbeats 1000000 in
theorem stopPerfCharge_success {gross pendingFees : Uint256} {s t : ContractState} {u : Unit}
    (h : stopPerfCharge gross pendingFees s = .success u t) :
    t = stopPerfChargeState s gross pendingFees := by
  unfold stopPerfCharge at h
  peel interest s1 hi
  obtain ⟨hia, hs1⟩ := subU_success.mp hi
  subst s1
  have hiv := request_sub_value hia
  subst interest
  peel unclaimed s2 hu
  obtain ⟨huv, hs2⟩ := getStorage_inv hu
  subst s2
  subst unclaimed
  peel opening s3 ho
  obtain ⟨hov, hs3⟩ := getStorage_inv ho
  subst s3
  subst opening
  peel mgmt s4 hm
  obtain ⟨hma, hs4⟩ := subU_success.mp hm
  subst s4
  have hmv := request_sub_value hma
  subst mgmt
  peel perf s5 hp
  obtain ⟨hpv, hs5⟩ := performanceFee_value hp
  subst s5
  subst perf
  peel next s6 hn
  obtain ⟨hna, hs6⟩ := addU_success.mp hn
  subst s6
  have hnv := request_add_value hna
  subst next
  exact setStorage_inv h

theorem stopPerfFeeValue_withJ (s : ContractState) e c r (gross pendingFees : Uint256) :
    stopPerfFeeValue (withJ s e c r) gross pendingFees = stopPerfFeeValue s gross pendingFees := by
  simp only [stopPerfFeeValue, performanceFeeValue, withJ_readSlot]

theorem stopPerfChargeState_withJ (s : ContractState) e c r (gross pendingFees : Uint256) :
    stopPerfChargeState (withJ s e c r) gross pendingFees =
      withJ (stopPerfChargeState s gross pendingFees) e c r := by
  simp only [stopPerfChargeState, stopPerfFeeValue_withJ, withJ_readSlot, writeSlot_withJ]

theorem stopPerfCharge_jrnl {gross pendingFees : Uint256} {X s t : ContractState}
    (hs : Jrnl X s) (h : stopPerfCharge gross pendingFees s = .success () t) :
    Jrnl (stopPerfChargeState X gross pendingFees) t := by
  obtain ⟨e, c, r, rfl⟩ := hs.exists'
  rw [stopPerfCharge_success h, stopPerfChargeState_withJ]
  exact jrnl_withJ _ _ _ _

theorem stopPerfChargeState_readSlot (s : ContractState) (gross pendingFees : Uint256) (n : Nat)
    (hn : n ≠ IdleCDOEpochVariant.unclaimedFees.slot) :
    (stopPerfChargeState s gross pendingFees).readSlot n = s.readSlot n := by
  unfold stopPerfChargeState
  exact ContractState.readSlot_writeSlot_other _ hn _

theorem stopPerfChargeState_readAddrSlot (s : ContractState) (gross pendingFees : Uint256) (n : Nat) :
    (stopPerfChargeState s gross pendingFees).readAddrSlot n = s.readAddrSlot n :=
  readAddrSlot_writeSlot _ _ _ _

@[simp] theorem stopPerfChargeState_thisAddress (s : ContractState) (gross pendingFees : Uint256) :
    (stopPerfChargeState s gross pendingFees).thisAddress = s.thisAddress := rfl

theorem stopPerfCharge_frame {strat tok aa : Address} (gross pendingFees : Uint256) :
    Hoare (stopFrm strat tok aa stopKeep) (stopPerfCharge gross pendingFees) := by
  unfold stopPerfCharge
  repeat' (first
    | exact stop_performanceFee_frame _ _
    | stop_slot
    | apply_assumption
    | hoare_jp
    | hoare_step)

/-- The generated normal cash funding segment: payments, then the performance charge. -/
def stopCashFunding (ctx : Contracts.ExecutableCallContext) (strat : Address)
    (pending pendingFees gross : Uint256) : Contract Unit := do
  stopCashPay ctx strat pending pendingFees
  stopPerfCharge gross pendingFees

/-- Pure storage effect of that segment when its full pending basis is funded. -/
def stopCashFundingState (s : ContractState) (strat : Address)
    (pendingFees gross : Uint256) : ContractState :=
  stopPerfChargeState (stopCashPayState s strat pendingFees) gross pendingFees

set_option maxHeartbeats 1500000 in
theorem stopS5_cash_factor (ctx : Contracts.ExecutableCallContext) (apr : Uint256)
    (strat : Address) (pendingFees expected borrowed gross pending : Uint256) :
    stopS5 ctx apr false strat pendingFees expected borrowed gross false pending 0 0 =
      (stopCashFunding ctx strat pending pendingFees gross >>= fun _ =>
        stopS6 ctx apr false strat pendingFees expected borrowed gross false 0) := by
  simp only [stopS5, stopCashFunding, stopCashPay, stopPerfCharge, Bool.false_and, Bool.false_eq_true,
    if_false, pure_bind_c, bind_assoc_c]

set_option maxHeartbeats 1500000 in
theorem stopCashPay_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {s t : ContractState} {pendingFees : Uint256}
    (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : stopCashPay ctx strat
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) pendingFees s =
      .success () t) : Jrnl (stopCashPayState s strat pendingFees) t := by
  unfold stopCashPay at h
  peel ignored u hc
  cases ignored
  have hf := stop_collect_frame ctx
    (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) strat
    ⟨s, hI, hI.base.strat_eq.symm⟩ s () u hI hc
  have hj := stopCollectFullHop_success hI hUT hc
  have hx := stopTransferFee_success hf.2 h
  obtain ⟨e, c, r, heq⟩ := hj.exists'
  rw [heq] at hx
  unfold stopTransferFeeState at hx
  simp only [stopFeeReceiverValue, withJ_readSlot, withJ_readAddrSlot,
    underlyingsToState_withJ] at hx
  exact hx.of_withJ

theorem stopCashPay_frame {strat tok aa : Address} (ctx : Contracts.ExecutableCallContext)
    (strategy : Address) (pending pendingFees : Uint256)
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ strategy = s.readAddrSlot strategySlot) :
    Hoare (stopFrm strat tok aa stopKeep) (stopCashPay ctx strategy pending pendingFees) := by
  unfold stopCashPay
  exact Hoare.bind' (stop_collect_frame ctx pending strategy ha)
    (fun _ => stop_transferFeeUnderlyings_frame ctx pendingFees)

theorem stopCashFunding_frame {strat tok aa : Address} (ctx : Contracts.ExecutableCallContext)
    (strategy : Address) (pending pendingFees gross : Uint256)
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ strategy = s.readAddrSlot strategySlot) :
    Hoare (stopFrm strat tok aa stopKeep) (stopCashFunding ctx strategy pending pendingFees gross) := by
  unfold stopCashFunding
  exact Hoare.bind' (stopCashPay_frame ctx strategy pending pendingFees ha)
    (fun _ => stopPerfCharge_frame gross pendingFees)

theorem stopCashFunding_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {s t : ContractState} {pendingFees gross : Uint256}
    (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : stopCashFunding ctx strat
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) pendingFees gross s =
      .success () t) : Jrnl (stopCashFundingState s strat pendingFees gross) t := by
  unfold stopCashFunding at h
  peel ignored u hpay
  cases ignored
  exact stopPerfCharge_jrnl (stopCashPay_success hI hUT hpay) h

/-- Cash transfers leave every CDO scalar slot untouched. -/
theorem stopUnderlyingsTo_readSlot (s : ContractState) (dst : Address) (amount : Uint256)
    (hne : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot) (n : Nat) :
    (underlyingsToState s dst amount).readSlot n = s.readSlot n := by
  unfold underlyingsToState
  split
  · rfl
  · exact hopEffect_readSlot
      (fun heq => hne (Verity.Core.Address.toNat_injective _ _ heq))
      (erc20Move_ownWorld _ _ _ _) n

theorem stopUnderlyingsTo_readAddrSlot (s : ContractState) (dst : Address) (amount : Uint256)
    (hne : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot) (n : Nat) :
    (underlyingsToState s dst amount).readAddrSlot n = s.readAddrSlot n := by
  unfold underlyingsToState
  split
  · rfl
  · exact hopEffect_readAddrSlot
      (fun heq => hne (Verity.Core.Address.toNat_injective _ _ heq))
      (erc20Move_ownWorld _ _ _ _) n

theorem stopUnderlyingsTo_thisAddress (s : ContractState) (dst : Address) (amount : Uint256) :
    (underlyingsToState s dst amount).thisAddress = s.thisAddress := by
  unfold underlyingsToState
  split <;> rfl

theorem stopTransferFeeState_readSlot (s : ContractState) (amount : Uint256)
    (hne : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot) (n : Nat) :
    (stopTransferFeeState s amount).readSlot n = s.readSlot n := by
  let u := underlyingsToState s (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot)
    (stopFeeReceiverValue s amount)
  have hne' : u.thisAddress ≠ u.readAddrSlot tokenAddrSlot := by
    rw [stopUnderlyingsTo_thisAddress, stopUnderlyingsTo_readAddrSlot s _ _ hne]
    exact hne
  exact (stopUnderlyingsTo_readSlot u _ _ hne' n).trans
    (stopUnderlyingsTo_readSlot s _ _ hne n)

theorem stopJrnl_readSlot {s t : ContractState} (h : Jrnl s t) (n : Nat) :
    t.readSlot n = s.readSlot n := by
  obtain ⟨e, c, r, rfl⟩ := h.exists'
  rfl

/-- The generated checked available-interest calculation. -/
def stopCashAvailability (gross pendingFees : Uint256) : Contract Uint256 :=
  if gross > pendingFees then Verity.Stdlib.Math.SubPanic.subPanic gross pendingFees
  else Pure.pure 0

/-- Normal cash accounting segment, cut immediately before the finish segment. -/
def stopCashAccounting (ctx : Contracts.ExecutableCallContext) (gross pendingFees : Uint256) :
    Contract Uint256 := do
  let _ ← IdleCDOEpochVariant._updateAccounting ctx
  let initialFees ← getStorage IdleCDOEpochVariant.unclaimedFees
  let available ← stopCashAvailability gross pendingFees
  let fees := if initialFees > available then available else initialFees
  IdleCDOEpochVariant._transferFeeUnderlyings ctx fees
  let allFees ← getStorage IdleCDOEpochVariant.unclaimedFees
  let remaining ← Verity.Stdlib.Math.SubPanic.subPanic allFees fees
  setStorage IdleCDOEpochVariant.unclaimedFees remaining
  Pure.pure fees

/-- Available cash interest after reserving withdrawal fees. -/
def stopCashAvailable (gross pendingFees : Uint256) : Uint256 :=
  if gross > pendingFees then EVM.Uint256.sub gross pendingFees else 0

/-- Cash performance fees capped by available interest. -/
def stopCashFees (s : ContractState) (strat tok : Address) (gross pendingFees : Uint256) : Uint256 :=
  let u := updateAccountingState sdEpoch s strat tok
  let available := stopCashAvailable gross pendingFees
  let fees := u.readSlot IdleCDOEpochVariant.unclaimedFees.slot
  if fees > available then available else fees

/-- The accounting writes and cash fee split, including the remaining unclaimed fees. -/
def stopCashAccountingState (s : ContractState) (strat tok : Address)
    (gross pendingFees : Uint256) : ContractState :=
  let u := updateAccountingState sdEpoch s strat tok
  let fees := stopCashFees s strat tok gross pendingFees
  (stopTransferFeeState u fees).writeSlot IdleCDOEpochVariant.unclaimedFees.slot
    (EVM.Uint256.sub (u.readSlot IdleCDOEpochVariant.unclaimedFees.slot) fees)

set_option maxHeartbeats 1500000 in
theorem stopS6_cash_factor (ctx : Contracts.ExecutableCallContext) (apr : Uint256)
    (strat : Address) (pendingFees expected borrowed gross : Uint256) :
    stopS6 ctx apr false strat pendingFees expected borrowed gross false 0 =
      (stopCashAccounting ctx gross pendingFees >>= fun fees =>
        stopS7 ctx apr false strat pendingFees expected borrowed gross false 0 fees) := by
  simp only [stopS6, stopCashAccounting, stopCashAvailability, Bool.false_eq_true, if_false,
    pure_bind_c, bind_assoc_c, ite_bind_c]
  congr 1
  funext accounting
  congr 1
  funext initialFees
  by_cases hgt : gross > pendingFees
  · simp only [if_pos hgt]
    congr 1
    funext available
    by_cases hcap : initialFees > available
    · simp only [if_pos hcap]
    · simp only [if_neg hcap]
  · simp only [if_neg hgt]
    by_cases hcap : initialFees > 0
    · simp only [if_pos hcap]
    · simp only [if_neg hcap]

set_option maxHeartbeats 1000000 in
theorem stopCashAvailable_success {gross pendingFees : Uint256} {s t : ContractState} {v : Uint256}
    (h : (if gross > pendingFees then Verity.Stdlib.Math.SubPanic.subPanic gross pendingFees
      else (Pure.pure 0 : Contract Uint256)) s = .success v t) :
    v = stopCashAvailable gross pendingFees ∧ t = s := by
  unfold stopCashAvailable
  split at h
  · rename_i hgt
    rw [if_pos hgt]
    obtain ⟨ha, heq⟩ := subU_success.mp h
    exact ⟨request_sub_value ha, heq⟩
  · rename_i hle
    rw [if_neg hle]
    obtain ⟨hv, heq⟩ := pure_success.mp h
    exact ⟨hv.symm, heq.symm⟩

set_option maxHeartbeats 2000000 in
theorem stopCashAccounting_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {gross pendingFees : Uint256} {s t : ContractState} {fees : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok)
    (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (h : stopCashAccounting ctx gross pendingFees s = .success fees t) :
    fees = stopCashFees s strat tok gross pendingFees ∧
      Jrnl (stopCashAccountingState s strat tok gross pendingFees) t := by
  unfold stopCashAccountingState stopCashFees
  dsimp only
  generalize hX : updateAccountingState sdEpoch s strat tok = X
  unfold stopCashAccounting at h
  peel accounting u hacct
  have hj := (epochUpdateAccounting_success href hI.base.this_ne_strat
    hI.base.this_ne_tok hI.base.tok_ne_strat.symm hST hI.base.tok_eq hacct).2.2
  rw [hX] at hj
  have hf := stop_updateAccounting_frame (strat := strat) (tok := tok) (aa := aa)
    ctx s accounting u hI hacct
  peel initialFees s1 hfees
  obtain ⟨hInitial, hs1⟩ := getStorage_inv hfees
  subst s1
  subst initialFees
  peel available s2 havailable
  have havailable' := havailable
  unfold stopCashAvailability at havailable'
  obtain ⟨hav, hs2⟩ := stopCashAvailable_success havailable'
  subst s2
  subst available
  try dsimp only at h
  peel ignored v htransfer
  cases ignored
  have hx := stopTransferFee_success hf.2 htransfer
  have hne : u.thisAddress ≠ u.readAddrSlot tokenAddrSlot := by
    rw [show u.readAddrSlot tokenAddrSlot = tok from hf.2.base.tok_eq]
    exact hf.2.base.this_ne_tok
  have hscalar := (stopJrnl_readSlot hx IdleCDOEpochVariant.unclaimedFees.slot).trans
    (stopTransferFeeState_readSlot u _ hne IdleCDOEpochVariant.unclaimedFees.slot)
  peel allFees s3 hall
  obtain ⟨hallV, hs3⟩ := getStorage_inv hall
  subst s3
  rw [hscalar] at hallV
  subst allFees
  peel remaining s4 hremaining
  obtain ⟨harith, hs4⟩ := subU_success.mp hremaining
  subst s4
  have hrem := request_sub_value harith
  subst remaining
  peel written s5 hwrite
  have hs5 := setStorage_inv hwrite
  subst s5
  obtain ⟨hfeesRet, ht⟩ := pure_success.mp h
  subst t
  subst fees
  have hout := hx.write IdleCDOEpochVariant.unclaimedFees.slot
    (EVM.Uint256.sub (u.readSlot IdleCDOEpochVariant.unclaimedFees.slot)
      (if u.readSlot IdleCDOEpochVariant.unclaimedFees.slot > stopCashAvailable gross pendingFees then
        stopCashAvailable gross pendingFees else u.readSlot IdleCDOEpochVariant.unclaimedFees.slot))
  obtain ⟨e, c, r, hu⟩ := hj.exists'
  rw [hu] at hout ⊢
  simp only [withJ_readSlot, stopTransferFeeState, stopFeeReceiverValue,
    withJ_readAddrSlot, underlyingsToState_withJ, writeSlot_withJ] at hout
  exact ⟨rfl, hout.of_withJ⟩

theorem stopTransferFeeState_withJ (s : ContractState) e c r (amount : Uint256) :
    stopTransferFeeState (withJ s e c r) amount = withJ (stopTransferFeeState s amount) e c r := by
  simp only [stopTransferFeeState, stopFeeReceiverValue, withJ_readSlot,
    withJ_readAddrSlot, underlyingsToState_withJ]

theorem stopCashFees_withJ (s : ContractState) e c r (strat tok : Address)
    (gross pendingFees : Uint256) :
    stopCashFees (withJ s e c r) strat tok gross pendingFees =
      stopCashFees s strat tok gross pendingFees := by
  unfold stopCashFees
  rw [updateAccountingState_withJ sdEpoch sdEpoch_withJ]
  generalize updateAccountingState sdEpoch s strat tok = u
  simp only [withJ_readSlot]

theorem stopCashAccountingState_withJ (s : ContractState) e c r (strat tok : Address)
    (gross pendingFees : Uint256) :
    stopCashAccountingState (withJ s e c r) strat tok gross pendingFees =
      withJ (stopCashAccountingState s strat tok gross pendingFees) e c r := by
  unfold stopCashAccountingState
  rw [updateAccountingState_withJ sdEpoch sdEpoch_withJ, stopCashFees_withJ]
  generalize updateAccountingState sdEpoch s strat tok = u
  simp only [withJ_readSlot, stopTransferFeeState_withJ, writeSlot_withJ]

/-- The generated normal cash settlement, ending immediately before S7. -/
def stopCashSettlement (ctx : Contracts.ExecutableCallContext) (strat : Address)
    (pending pendingFees gross : Uint256) : Contract Uint256 := do
  stopCashFunding ctx strat pending pendingFees gross
  stopCashAccounting ctx gross pendingFees

def stopCashSettlementState (s : ContractState) (strat tok : Address)
    (pendingFees gross : Uint256) : ContractState :=
  stopCashAccountingState (stopCashFundingState s strat pendingFees gross) strat tok gross pendingFees

set_option maxHeartbeats 1000000 in
theorem stopS5_cash_settlement_factor (ctx : Contracts.ExecutableCallContext) (apr : Uint256)
    (strat : Address) (pendingFees expected borrowed gross pending : Uint256) :
    stopS5 ctx apr false strat pendingFees expected borrowed gross false pending 0 0 =
      (stopCashSettlement ctx strat pending pendingFees gross >>= fun fees =>
        stopS7 ctx apr false strat pendingFees expected borrowed gross false 0 fees) := by
  rw [stopS5_cash_factor]
  simp only [stopS6_cash_factor, stopCashSettlement, bind_assoc_c]

set_option maxHeartbeats 1000000 in
theorem stopCashSettlement_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {pendingFees gross : Uint256} {s t : ContractState} {fees : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok)
    (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : stopCashSettlement ctx strat
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) pendingFees gross s =
      .success fees t) :
    fees = stopCashFees (stopCashFundingState s strat pendingFees gross) strat tok gross pendingFees ∧
      Jrnl (stopCashSettlementState s strat tok pendingFees gross) t := by
  unfold stopCashSettlement at h
  peel ignored u hfunding
  cases ignored
  have hj := stopCashFunding_success hI hUT hfunding
  have hf := stopCashFunding_frame ctx strat
    (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) pendingFees gross
    ⟨s, hI, hI.base.strat_eq.symm⟩ s () u hI hfunding
  have href' : RefinesPareto ctx u.thisAddress strat tok := by
    rw [hf.1.this_eq]
    exact href
  have hST' : u.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat :=
    (hf.1.addr_eq _).trans hST
  obtain ⟨hfees, hout⟩ := stopCashAccounting_success href' hf.2 hST' h
  obtain ⟨e, c, r, hu⟩ := hj.exists'
  rw [hu, stopCashFees_withJ] at hfees
  rw [hu, stopCashAccountingState_withJ] at hout
  exact ⟨hfees, hout.of_withJ⟩

end ParetoCreditVault.Audit.Verity.Source.Steps
