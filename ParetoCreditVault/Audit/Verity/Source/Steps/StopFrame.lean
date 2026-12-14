import ParetoCreditVault.Audit.Verity.Source.Steps.StopEpoch

/-!
Per-call frames for the generated epoch stop.

`StopEpoch.lean` characterises the individual generated helpers of
`IdleCDOEpochVariant._stopEpoch`. This module adds **one frame per generated
call that `_stopEpoch` makes** — authorization, the entry guards, the strategy
and token hops, the tranche traffic, both accounting routines, unpausing and
the borrower-default outcome — each stated against the explicitly listed stop
write set `stopKeep`: a successful *call* changes no CDO scalar slot outside
`stopKeep`, no CDO address slot, not the CDO's own address and neither of the
strategy's two parked token address fields.

**These per-call frames are not composed here.** A frame for `_stopEpoch`
itself — `Hoare (stopFrm strat tok aa stopKeep) (_stopEpoch ctx apr interest
loss)`, and its per-path specialisations — is **open**, and is the obligation
a follow-up mission takes on. Every *leaf* of that goal is discharged by a
lemma below; what is missing is the walk over the composed body. Nothing in
this module states anything about `_stopEpoch` as a whole.

The frames are stated over `stopFrm`, which is `StepsCdo.cdoFrm` with the
AA-tranche wiring added to the invariant. The extra wiring is needed only
for the minted-interest fee branch, whose generated
`_mintSharesAtCurrPrice` performs a *mutable* hop into the AA tranche; the
remaining tranche traffic is view hops. Since no call of `_stopEpoch` writes
an address slot, `cdoFrm`'s relation already transports the extra invariant,
so every `cdoFrm` frame lemma lifts (`stop_of_cdo`).
-/

namespace ParetoCreditVault.Audit.Verity.Source.Steps

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.StepsCdo
open ParetoCreditVault.Audit.Verity.Source.Strategy

/-! ## 1. Monotonicity of the CDO frame in its kept-slot set -/

/-- Keeping fewer slots is a weaker frame. -/
theorem cdoFrm_mono {strat tok : Address} {keep keep' : Nat → Prop}
    (hm : ∀ n, keep' n → keep n) {α : Type} {c : Contract α}
    (h : Hoare (cdoFrm strat tok keep) c) : Hoare (cdoFrm strat tok keep') c := by
  intro s v t hI h'
  obtain ⟨hR, -⟩ := h s v t hI h'
  have hR' : CdoRel strat keep' s t :=
    ⟨fun n hn => hR.keep_eq n (hn.imp (hm n) id), hR.addr_eq, hR.this_eq, hR.tok1, hR.tok2⟩
  exact step_of_rel hI hR'

/-! ## 2. Bodies that only touch the running contract's own (plain) world -/

/-- `t` changes no parked key at all: every write landed in the running
contract's own slot/mapping world. This is the shape of the generated
tranche-token bodies, which have no hops of their own. -/
def PlainOnly (s t : ContractState) : Prop :=
  (∀ c n, t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n)) ∧
    (∀ c k, t.storageWords (.scoped c k) = s.storageWords (.scoped c k))

def plainFrm : Frm where
  R := PlainOnly
  I := fun _ => True
  refl := fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  trans := fun h1 h2 => ⟨fun c n => (h2.1 c n).trans (h1.1 c n),
    fun c k => (h2.2 c k).trans (h1.2 c k)⟩

theorem plainOnly_keyAgree {A : Nat → Prop} {s t : ContractState} (h : PlainOnly s t) :
    KeyAgree A s t := keyAgree_of_parked h.1 h.2

theorem plain_writeSlot (n : Nat) (v : Uint256) :
    ∀ s, plainFrm.I s → plainFrm.R s (s.writeSlot n v) ∧ plainFrm.I (s.writeSlot n v) :=
  fun s _ => ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, trivial⟩

theorem plain_mapState (n : Nat) (k : Address) (v : Uint256) :
    ∀ s, plainFrm.I s → plainFrm.R s (mapState s n k v) ∧ plainFrm.I (mapState s n k v) :=
  fun s _ => ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, trivial⟩

theorem plain_withEvent : ∀ s e, plainFrm.I s → plainFrm.R s (withEvent s e) ∧
    plainFrm.I (withEvent s e) :=
  fun s e _ => ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, trivial⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
/-- The generated ERC-20 mint of the tranche token writes only its own supply
slot and balance mapping. -/
theorem tranche_mint_plain (account : Address) (amount : Uint256) :
    Hoare plainFrm (Tokens.IdleCDOTranche.mint account amount) := by
  simp -zeta only [Tokens.IdleCDOTranche.mint, Tokens.IdleCDOTranche._mint,
    Tokens.IdleCDOTranche._beforeTokenTransfer, Tokens.IdleCDOTranche._afterTokenTransfer,
    Contracts.emit]
  repeat' (first
    | exact plain_writeSlot _ _
    | exact plain_mapState _ _ _
    | exact plain_withEvent
    | hoare_jp
    | hoare_step)

/-! ## 3. The stop frame: the CDO frame with AA-tranche wiring -/

/-- Scope/wiring facts of the stop: the CDO invariant of `StepsCdo`, plus the
AA tranche being a contract distinct from the CDO itself and from the bound
strategy. The AA tranche is the only contract the generated stop performs a
*mutable* hop into besides the strategy and the underlying token. -/
structure StopInv (strat tok aa : Address) (s : ContractState) : Prop where
  base : CdoInv strat tok s
  aa_eq : s.readAddrSlot IdleCDOEpochVariant.AATranche.slot = aa
  this_ne_aa : s.thisAddress ≠ aa
  aa_ne_strat : aa ≠ strat

/-- The stop frame. Its relation is exactly `StepsCdo.CdoRel`, so every frame
lemma already proved over `cdoFrm` lifts through `stop_of_cdo`. -/
def stopFrm (strat tok aa : Address) (keep : Nat → Prop) : Frm where
  R := CdoRel strat keep
  I := StopInv strat tok aa
  refl := (cdoFrm strat tok keep).refl
  trans := (cdoFrm strat tok keep).trans

theorem stopInv_of_rel {strat tok aa : Address} {keep : Nat → Prop} {s t : ContractState}
    (hI : StopInv strat tok aa s) (hR : CdoRel strat keep s t) : StopInv strat tok aa t where
  base := inv_of_rel hI.base hR
  aa_eq := by rw [hR.addr_eq]; exact hI.aa_eq
  this_ne_aa := by rw [hR.this_eq]; exact hI.this_ne_aa
  aa_ne_strat := hI.aa_ne_strat

theorem stop_step_of_rel {strat tok aa : Address} {keep : Nat → Prop} {s t : ContractState}
    (hI : (stopFrm strat tok aa keep).I s) (hR : CdoRel strat keep s t) :
    (stopFrm strat tok aa keep).R s t ∧ (stopFrm strat tok aa keep).I t :=
  ⟨hR, stopInv_of_rel hI hR⟩

/-- Every CDO frame fact is a stop frame fact. -/
theorem stop_of_cdo {strat tok aa : Address} {keep : Nat → Prop} {α : Type} {c : Contract α}
    (h : Hoare (cdoFrm strat tok keep) c) : Hoare (stopFrm strat tok aa keep) c := by
  intro s v t hI h'
  obtain ⟨hR, -⟩ := h s v t hI.base h'
  exact stop_step_of_rel hI hR

theorem stop_writeSlot {strat tok aa : Address} {keep : Nat → Prop} (n : Nat) (v : Uint256)
    (hn : ¬ keep n) (hpb : n ≠ pbSlot) :
    ∀ s, (stopFrm strat tok aa keep).I s → (stopFrm strat tok aa keep).R s (s.writeSlot n v) ∧
      (stopFrm strat tok aa keep).I (s.writeSlot n v) :=
  fun s hI => stop_step_of_rel hI (cdo_writeSlot n v hn hpb s hI.base).1

theorem stop_withEvent {strat tok aa : Address} {keep : Nat → Prop} :
    ∀ s e, (stopFrm strat tok aa keep).I s → (stopFrm strat tok aa keep).R s (withEvent s e) ∧
      (stopFrm strat tok aa keep).I (withEvent s e) :=
  fun s e hI => stop_step_of_rel hI (cdo_withEvent s e hI.base).1

theorem stop_withCallsRd {strat tok aa : Address} {keep : Nat → Prop} :
    ∀ s c r, (stopFrm strat tok aa keep).I s →
      (stopFrm strat tok aa keep).R s (withCallsRd s c r) ∧
      (stopFrm strat tok aa keep).I (withCallsRd s c r) :=
  fun s c r hI => stop_step_of_rel hI (cdo_withCallsRd s c r hI.base).1

theorem stop_viewRet {strat tok aa : Address} {keep : Nat → Prop} :
    ∀ s t, (stopFrm strat tok aa keep).I s → (stopFrm strat tok aa keep).R s (viewRet s t) ∧
      (stopFrm strat tok aa keep).I (viewRet s t) :=
  fun s t hI => stop_step_of_rel hI (cdo_viewRet s t hI.base).1

/-- Mutable hop into the bound strategy, with the target read from the
strategy address slot in an invariant state. -/
theorem stop_hop_strategy {strat tok aa : Address} {keep : Nat → Prop} {α : Type}
    {body : Contract α} {a : Address}
    (ha : ∃ s, (stopFrm strat tok aa keep).I s ∧ a = s.readAddrSlot strategySlot)
    (hb : ∀ x, Hoare (StepsStrategy.stratFrm x) body) :
    Hoare (stopFrm strat tok aa keep) (Contract.hopCall a body) := by
  obtain ⟨s0, hI0, rfl⟩ := ha
  rw [hI0.base.strat_eq]
  exact stop_of_cdo (cdo_hop_strategy hb)

/-- Mutable hop into the underlying token, with the target read from the token
address slot in an invariant state. -/
theorem stop_hop_token {strat tok aa : Address} {keep : Nat → Prop} {α : Type}
    {body : Contract α} {a : Address}
    (ha : ∃ s, (stopFrm strat tok aa keep).I s ∧ a = s.readAddrSlot tokenSlot)
    (hb : Hoare StepsStrategy.mapFrm body) :
    Hoare (stopFrm strat tok aa keep) (Contract.hopCall a body) := by
  obtain ⟨s0, hI0, rfl⟩ := ha
  refine stop_of_cdo (cdo_hop_token hb ⟨s0, hI0.base, rfl⟩)

/-- Mutable hop into the AA tranche. The callee body touches no parked key,
and the tranche is neither the CDO nor the strategy, so the CDO's own slots
and the strategy's parked token fields are untouched. -/
theorem stop_hop_tranche {strat tok aa : Address} {keep : Nat → Prop} {α : Type}
    {body : Contract α} {a : Address}
    (ha : ∃ s, (stopFrm strat tok aa keep).I s ∧
      a = s.readAddrSlot IdleCDOEpochVariant.AATranche.slot)
    (hb : Hoare plainFrm body) :
    Hoare (stopFrm strat tok aa keep) (Contract.hopCall a body) := by
  obtain ⟨s0, hI0, rfl⟩ := ha
  rw [hI0.aa_eq]
  intro s v r hI h
  have hne : s.thisAddress ≠ aa := hI.this_ne_aa
  obtain ⟨t, ht, rfl⟩ := (hopCall_success hne).mp h
  obtain ⟨hpl, -⟩ := hb _ _ _ trivial ht
  have hplain := hopCall_plain (A := fun c => c ≠ s.thisAddress.toNat) (callee := aa)
    (fun hc => hc rfl) (plainOnly_keyAgree hpl)
  have hk : KeyAgree (fun c => c ≠ strat.toNat) s (s.exitHop t s.thisAddress aa) :=
    hopCall_keyAgree hne
      (fun e => hI.base.this_ne_strat (Verity.Core.Address.toNat_injective _ _ e))
      (fun e => hI.aa_ne_strat (Verity.Core.Address.toNat_injective _ _ e)) ht
      (plainOnly_keyAgree hpl) rfl
  refine stop_step_of_rel hI ⟨fun n _ => hplain (.slot n) trivial, fun n => ?_, rfl, ?_, ?_⟩
  · show wordToAddress _ = wordToAddress _
    rw [hplain (.addr n) rfl]
  · unfold stratTok; rw [hk _ (by simp [Fixed])]
  · unfold stratTok; rw [hk _ (by simp [Fixed])]

/-- Same-address CALL of the generated `tryCall (selfCall ...)`. -/
theorem stop_selfCall {strat tok aa : Address} {keep : Nat → Prop} {α : Type}
    {body : Contract α} (hb : Hoare (stopFrm strat tok aa keep) body) :
    Hoare (stopFrm strat tok aa keep) (Contract.selfCall body) := by
  refine Hoare.selfCall' hb ?_ ?_
  · intro s hI
    have hR : CdoRel strat keep s
        { s with sender := s.thisAddress, msgValue := 0, returndata := [] } :=
      ⟨fun _ _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩
    exact ⟨stopInv_of_rel hI hR, hR⟩
  · intro s t hI hR hIt
    have hR2 : CdoRel strat keep t
        { t with sender := s.sender, thisAddress := s.thisAddress, msgValue := s.msgValue } :=
      ⟨fun _ _ => rfl, fun _ => rfl, hR.this_eq.symm, rfl, rfl⟩
    exact ⟨(stopFrm strat tok aa keep).trans hR hR2, stopInv_of_rel hIt hR2⟩

/-- Reading `isProgrammableBorrower` under the scope invariant yields `0`. -/
theorem stop_bind_pb0 {strat tok aa : Address} {keep : Nat → Prop} {β : Type}
    {k : Uint256 → Contract β} (hk : Hoare (stopFrm strat tok aa keep) (k 0)) :
    Hoare (stopFrm strat tok aa keep)
      (getStorage IdleCDOEpochVariant.isProgrammableBorrower >>= k) := by
  intro s v t hI h
  obtain ⟨a, s1, h1, h2⟩ := bindM_success.mp h
  obtain ⟨rfl, e⟩ := getStorage_inv h1
  subst s1
  rw [show s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 from hI.base.pb0] at h2
  exact hk _ _ _ hI h2

/-- Non-programmable scope: the programmable-borrower branch of a generated
`isProgrammableBorrower` guard is unreachable. -/
theorem stop_bind_pb0_skip {strat tok aa : Address} {keep : Nat → Prop} {β : Type}
    {yes : Uint256 → Contract β} {no : Contract β}
    (hno : Hoare (stopFrm strat tok aa keep) no) :
    Hoare (stopFrm strat tok aa keep)
      (getStorage IdleCDOEpochVariant.isProgrammableBorrower >>=
        fun pb => if (pb != 0) = true then yes pb else no) := by
  refine stop_bind_pb0 ?_
  simpa using hno

/-! ## 4. The stop write set -/

/-- The kept-slot set the per-call frames below are stated against. Its
complement is the union of the write sets of the generated calls
`_stopEpoch` makes: accounting (`unclaimedFees`, `latestHarvestBlock`, the two
NAVs, the two saved prices, the pause and request flags, `skipDefaultCheck`),
interest settlement (`expectedEpochInterest`, `pendingWithdrawFees`,
`lastEpochInterest`, `lastEpochApr`), epoch bookkeeping (`isEpochRunning`, the
two instant flags, `epochDuration`, `epochEndDate`), the default sentinel and
the APR split ratio written by the minted-interest fee branch.

This list is read off the generated body and is what the per-call frames are
proved against; that `_stopEpoch` as a whole writes nothing outside it is
**not** proved here (it needs the open composed frame, see the module
docstring). -/
def stopKeep (n : Nat) : Prop := n ∉
  [IdleCDOEpochVariant.unclaimedFees.slot, IdleCDOEpochVariant.pendingManagementFees.slot,
   IdleCDOEpochVariant.latestHarvestBlock.slot,
   IdleCDOEpochVariant.lastNAVAA.slot, IdleCDOEpochVariant.lastNAVBB.slot,
   IdleCDOEpochVariant.priceAA.slot, IdleCDOEpochVariant.priceBB.slot,
   IdleCDOEpochVariant._paused.slot, IdleCDOEpochVariant.allowAAWithdrawRequest.slot,
   IdleCDOEpochVariant.allowBBWithdrawRequest.slot, IdleCDOEpochVariant.skipDefaultCheck.slot,
   IdleCDOEpochVariant.expectedEpochInterest.slot, IdleCDOEpochVariant.pendingWithdrawFees.slot,
   IdleCDOEpochVariant.lastEpochInterest.slot, IdleCDOEpochVariant.lastEpochApr.slot,
   IdleCDOEpochVariant.isEpochRunning.slot, IdleCDOEpochVariant.allowInstantWithdraw.slot,
   IdleCDOEpochVariant.disableInstantWithdraw.slot, IdleCDOEpochVariant.epochDuration.slot,
   IdleCDOEpochVariant.epochEndDate.slot, IdleCDOEpochVariant.defaulted.slot,
   IdleCDOEpochVariant.trancheAPRSplitRatio.slot, IdleCDOEpochVariant.managementFee.slot]

/-- The accounting write set is contained in the stop write set. -/
theorem stopKeep_le_accounting : ∀ n, stopKeep n → stopAccountingKeep n := by
  intro n hn
  simp only [stopKeep, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  simp only [stopAccountingKeep, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1,
    hn.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2.1,
    hn.2.2.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2.2.2.1,
    hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- `stopKeep` excludes none of the slots the frame rules need to be free. -/
macro "stop_slot" : tactic =>
  `(tactic| first
    | (apply stop_writeSlot <;> simp [stopKeep] <;> decide)
    | exact stop_withEvent
    | exact stop_withCallsRd
    | exact stop_viewRet)

set_option hygiene false in
/-- Close a mutable-hop goal left by `hoare_step`'s address bind, using the
recorded fact `ha` that the target was read from a wiring address slot. -/
macro "stop_hop" : tactic =>
  `(tactic| first
    | exact stop_hop_token (by assumption) (StepsStrategy.erc20_transfer_mapOnly _ _)
    | exact stop_hop_token (by assumption) (StepsStrategy.erc20_transferFrom_mapOnly _ _ _)
    | exact stop_hop_tranche (by assumption) (tranche_mint_plain _ _)
    | exact stop_hop_strategy (by assumption)
        (fun x => StepsStrategy.collectWithdrawFunds_frame x _ _)
    | exact stop_hop_strategy (by assumption)
        (fun x => StepsStrategy.mintStrategyTokens_frame x _)
    | exact stop_hop_strategy (by assumption)
        (fun x => StepsStrategy.burnStrategyTokens_frame x _)
    | exact stop_hop_strategy (by assumption) (fun x => StepsStrategy.deposit_frame x _ _)
    | exact stop_hop_strategy (by assumption)
        (fun x => StepsStrategy.setAprsWithBuffer_frame x _ _ _ _)
    | exact stop_hop_strategy (by assumption)
        (fun x => StepsStrategy.prepareStopEpochWithApr0Resolved_frame x _ _ _)
    | exact stop_hop_strategy (by assumption)
        (fun x => StepsStrategy.prepareStopEpochWithApr0_frame x _ _))

/-! ## 5. Sub-frames of the generated stop body -/

section
variable {strat tok aa : Address}

/-- The generated NotAllowed gate is a pure read. -/
theorem stop_checkNotAllowed_frame (b : Bool) :
    Hoare (stopFrm strat tok aa stopKeep) (IdleCDOEpochVariant._checkNotAllowed b) :=
  Hoare.stateless fun _ _ _ h => (stopEpoch_checkNotAllowed_success _ _ _ h).2

/-- Owner-or-manager authorization only clears returndata. -/
theorem stop_authorize_frame :
    Hoare (stopFrm strat tok aa stopKeep) IdleCDOEpochVariant._checkOnlyOwnerOrManager := by
  intro s v t hI h
  obtain ⟨rd, rfl⟩ := stopEpoch_authorize_state _ _ h
  exact stop_withCallsRd s s.calls rd hI

/-- The programmable-mode guard is empty in the non-programmable scope. -/
theorem stop_mode_frame :
    Hoare (stopFrm strat tok aa stopKeep)
      IdleCDOEpochVariant._checkProgrammableBorrowerMode := by
  intro s v t hI h
  rw [stopEpoch_mode_success s hI.base.pb0] at h
  cases h
  exact ⟨(stopFrm strat tok aa stopKeep).refl s, hI⟩

/-- The instant-withdrawal entry read is a view hop. -/
theorem stop_pendingInstant_frame :
    Hoare (stopFrm strat tok aa stopKeep) IdleCDOEpochVariant._pendingInstant := by
  simp -zeta only [IdleCDOEpochVariant._pendingInstant,
    IdleCDOEpochVariant._strategyPendingInstantWithdraws]
  repeat' (first | exact stop_viewRet | hoare_step)

/-- The generated pre-stop hook is a constant. -/
theorem stop_beforeStop_frame (b : Bool) :
    Hoare (stopFrm strat tok aa stopKeep) (IdleCDOEpochVariant._beforeStopEpoch b) := by
  simp -zeta only [IdleCDOEpochVariant._beforeStopEpoch]
  repeat' hoare_step

/-- The generated strategy view hops used by the stop. -/
theorem stop_stratPending_frame (a : Address) :
    Hoare (stopFrm strat tok aa stopKeep)
      (IdleCDOEpochVariant._strategyPendingWithdraws a) := by
  simp -zeta only [IdleCDOEpochVariant._strategyPendingWithdraws]
  repeat' (first | exact stop_viewRet | hoare_step)

theorem stop_stratUnscaled_frame (a : Address) :
    Hoare (stopFrm strat tok aa stopKeep)
      (IdleCDOEpochVariant._strategyUnscaledApr a) := by
  simp -zeta only [IdleCDOEpochVariant._strategyUnscaledApr]
  repeat' (first | exact stop_viewRet | hoare_step)

theorem stop_stratMaxApr_frame (a : Address) :
    Hoare (stopFrm strat tok aa stopKeep) (IdleCDOEpochVariant._strategyMaxApr a) := by
  simp -zeta only [IdleCDOEpochVariant._strategyMaxApr]
  repeat' (first | exact stop_viewRet | hoare_step)

theorem stop_stratApr0TotalPrincipal_frame (a : Address) :
    Hoare (stopFrm strat tok aa stopKeep) (IdleCDOEpochVariant._strategyApr0TotalPrincipal a) := by
  simp -zeta only [IdleCDOEpochVariant._strategyApr0TotalPrincipal]
  repeat' (first | exact stop_viewRet | hoare_step)

theorem stop_getUnscaledApr_frame (a : Address) :
    Hoare (stopFrm strat tok aa stopKeep) (IdleCDOEpochVariant._getUnscaledApr a) := by
  simp -zeta only [IdleCDOEpochVariant._getUnscaledApr]
  repeat' (first | exact stop_stratUnscaled_frame _ | hoare_step)

theorem stop_isSingleTrancheFixedRate_frame (a : Address) :
    Hoare (stopFrm strat tok aa stopKeep) (IdleCDOEpochVariant._isSingleTrancheFixedRate a) := by
  simp -zeta only [IdleCDOEpochVariant._isSingleTrancheFixedRate,
    IdleCDOEpochVariant._trancheSupply]
  repeat' (first
    | exact stop_getUnscaledApr_frame _
    | exact stop_viewRet
    | hoare_jp
    | hoare_step)

theorem stop_stratBorrower_frame (a : Address) :
    Hoare (stopFrm strat tok aa stopKeep) (IdleCDOEpochVariant._strategyBorrower a) := by
  simp -zeta only [IdleCDOEpochVariant._strategyBorrower]
  repeat' (first | exact stop_viewRet | hoare_step)

theorem stop_borrower_frame :
    Hoare (stopFrm strat tok aa stopKeep) IdleCDOEpochVariant._borrower := by
  simp -zeta only [IdleCDOEpochVariant._borrower]
  repeat' (first | exact stop_stratBorrower_frame _ | exact stop_viewRet | hoare_step)

/-- The loss-adjusted withdrawal preview is a view hop into the strategy. -/
theorem stop_preview_frame (ctx : Contracts.ExecutableCallContext) (a : Address)
    (loss : Uint256) :
    Hoare (stopFrm strat tok aa stopKeep)
      (IdleCDOEpochVariant._strategyPreviewLossAdjustedWithdrawFunds ctx a loss) := by
  simp -zeta only [IdleCDOEpochVariant._strategyPreviewLossAdjustedWithdrawFunds]
  repeat' (first | exact stop_viewRet | hoare_step)

/-- The contract's own token balance is a static call. -/
theorem stop_contractTokenBalance_frame (ctx : Contracts.ExecutableCallContext) (a : Address) :
    Hoare (stopFrm strat tok aa stopKeep)
      (IdleCDOEpochVariant._contractTokenBalance ctx a) := by
  simp -zeta only [IdleCDOEpochVariant._contractTokenBalance]
  repeat' (first | exact stop_withCallsRd | hoare_step)

theorem stop_owner_frame :
    Hoare (stopFrm strat tok aa stopKeep) IdleCDOEpochVariant.owner := by
  simp -zeta only [IdleCDOEpochVariant.owner]
  repeat' hoare_step

/-- Branch elimination: an `if` whose generated condition is decidably false
in the mission's non-programmable scope. -/
theorem stop_ite_false {F : Frm} {α : Type} {c : Prop} [Decidable c] {a b : Contract α}
    (hc : ¬ c) (hb : Hoare F b) : Hoare F (if c then a else b) := by
  rw [if_neg hc]; exact hb

/-- Drop an `if` whose condition `simp` refutes outright; fails (and lets the
surrounding `first` backtrack to the two-branch rule) when it cannot. -/
macro "stop_false_ite" : tactic =>
  `(tactic| (refine stop_ite_false ?_ ?_; on_goal 1 => (simp; done)))

/-- Interest scaling reads storage and does checked arithmetic only. -/
theorem stop_calcInterestWithApr_frame (amount apr : Uint256) :
    Hoare (stopFrm strat tok aa stopKeep)
      (IdleCDOEpochVariant._calcInterestWithApr amount apr) := by
  simp -zeta only [IdleCDOEpochVariant._calcInterestWithApr]
  repeat' hoare_step

end

/-! ## 6. Transfers, tranche shares and accounting -/

section
variable {strat tok aa : Address}

/-- Paying underlyings out is a mutable hop into the underlying token. -/
theorem stop_transferUnderlyings_frame (ctx : Contracts.ExecutableCallContext)
    (dest : Address) (amount : Uint256) :
    Hoare (stopFrm strat tok aa stopKeep)
      (IdleCDOEpochVariant._transferUnderlyings ctx dest amount) := by
  simp -zeta only [IdleCDOEpochVariant._transferUnderlyings, IdleCDOEpochVariant._safeTransfer]
  repeat' (first | stop_hop | apply_assumption | hoare_jp | hoare_step)

/-- Pulling underlyings in is a mutable hop into the underlying token. -/
theorem stop_transferUnderlyingsFrom_frame (ctx : Contracts.ExecutableCallContext)
    (src dst : Address) (amount : Uint256) :
    Hoare (stopFrm strat tok aa stopKeep)
      (IdleCDOEpochVariant._transferUnderlyingsFrom ctx src dst amount) := by
  simp -zeta only [IdleCDOEpochVariant._transferUnderlyingsFrom,
    IdleCDOEpochVariant._safeTransferFrom]
  repeat' (first | stop_hop | apply_assumption | hoare_jp | hoare_step)

/-- The fee payout splits the amount and pays both receivers through the
underlying token. -/
theorem stop_transferFeeUnderlyings_frame (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) :
    Hoare (stopFrm strat tok aa stopKeep)
      (IdleCDOEpochVariant._transferFeeUnderlyings ctx amount) := by
  simp -zeta only [IdleCDOEpochVariant._transferFeeUnderlyings, IdleCDOEpochVariant.owner]
  repeat' (first
    | exact stop_of_cdo (stopEpoch_feeReceiverAmount_frame _ _ _ _)
    | exact stop_transferUnderlyings_frame _ _ _
    | stop_hop
    | apply_assumption
    | hoare_jp
    | hoare_step)

/-- Skimming donated assets reads the contract's token balance and forwards it. -/
theorem stop_skim_frame (ctx : Contracts.ExecutableCallContext) :
    Hoare (stopFrm strat tok aa stopKeep) (IdleCDOEpochVariant._skimDonatedAssets ctx) := by
  simp -zeta only [IdleCDOEpochVariant._skimDonatedAssets,
    IdleCDOEpochVariant._contractTokenBalance]
  repeat' (first
    | exact stop_transferUnderlyings_frame _ _ _
    | exact stop_withCallsRd
    | stop_hop
    | apply_assumption
    | hoare_jp
    | hoare_step)

/-- The self CALL that pulls the epoch's funds from the borrower. -/
theorem stop_getFunds_frame (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (stopFrm strat tok aa stopKeep)
      (IdleCDOEpochVariant.getFundsFromBorrower ctx amount) := by
  simp -zeta only [IdleCDOEpochVariant.getFundsFromBorrower]
  repeat' (first
    | exact stop_checkNotAllowed_frame _
    | exact stop_borrower_frame
    | exact stop_transferUnderlyingsFrom_frame _ _ _ _
    | hoare_step)

/-- Minting tranche shares hops into the AA tranche and updates one saved NAV. -/
theorem stop_mintShares_frame (ctx : Contracts.ExecutableCallContext) (dest : Address)
    (shares underlyings : Uint256) (t0 : Address)
    (ht : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧
      t0 = s.readAddrSlot IdleCDOEpochVariant.AATranche.slot) :
    Hoare (stopFrm strat tok aa stopKeep)
      (IdleCDOEpochVariant._mintShares ctx t0 dest shares underlyings) := by
  simp -zeta only [IdleCDOEpochVariant._mintShares, IdleCDOEpochVariant._trancheMint]
  refine Hoare.bind' (stop_hop_tranche ht (tranche_mint_plain _ _)) (fun _ => ?_)
  repeat' (first | stop_slot | stop_hop | apply_assumption | hoare_jp | hoare_step)

/-- Tranche price reads are view hops and pure arithmetic. -/
theorem stop_tranchePrice_frame (t0 : Address) :
    Hoare (stopFrm strat tok aa stopKeep) (IdleCDOEpochVariant._tranchePrice t0) := by
  simp -zeta only [IdleCDOEpochVariant._tranchePrice, IdleCDOEpochVariant._trancheSupply]
  repeat' (first | exact stop_viewRet | hoare_step)

theorem stop_virtualPriceView_frame (ctx : Contracts.ExecutableCallContext) (t0 : Address) :
    Hoare (stopFrm strat tok aa stopKeep) (IdleCDOEpochVariant.virtualPrice ctx t0) := by
  simp -zeta only [IdleCDOEpochVariant.virtualPrice, IdleCDOEpochVariant._lastSavedNAV]
  repeat' (first
    | exact stop_of_cdo (stopEpoch_managedValue_frame _ _ _ _)
    | exact stop_of_cdo (stopEpoch_calculateManagementFee_frame _ _ _ _ _)
    | exact stop_of_cdo (stopEpoch_virtualPrice_frame _ _ _ _ _ _ _ _)
    | hoare_jp
    | hoare_step)

theorem stop_virtualBalance_frame (ctx : Contracts.ExecutableCallContext) (t0 : Address) (inst : Bool) :
    Hoare (stopFrm strat tok aa stopKeep) (IdleCDOEpochVariant._virtualBalance ctx t0 inst) := by
  simp -zeta only [IdleCDOEpochVariant._virtualBalance, IdleCDOEpochVariant._trancheSupply]
  repeat' (first
    | exact stop_virtualPriceView_frame _ _
    | exact stop_tranchePrice_frame _
    | exact stop_viewRet
    | hoare_step)

theorem stop_getAARatio_frame (ctx : Contracts.ExecutableCallContext) (inst : Bool) :
    Hoare (stopFrm strat tok aa stopKeep) (IdleCDOEpochVariant._getAARatio ctx inst) := by
  simp -zeta only [IdleCDOEpochVariant._getAARatio, IdleCDOEpochVariant._lastSavedNAV]
  repeat' (first
    | exact stop_virtualBalance_frame _ _ _
    | apply_assumption
    | hoare_jp
    | hoare_step)

/-- The AYS split update writes only the APR split ratio. -/
theorem stop_updateSplitRatio_frame (ratio : Uint256) :
    Hoare (stopFrm strat tok aa stopKeep) (IdleCDOEpochVariant._updateSplitRatio ratio) := by
  simp -zeta only [IdleCDOEpochVariant._updateSplitRatio]
  repeat' (first | stop_slot | stop_hop | apply_assumption | hoare_jp | hoare_step)

theorem stop_mintSharesAtCurrPrice_frame (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) (dest t0 : Address)
    (ht : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧
      t0 = s.readAddrSlot IdleCDOEpochVariant.AATranche.slot) :
    Hoare (stopFrm strat tok aa stopKeep)
      (IdleCDOEpochVariant._mintSharesAtCurrPrice ctx amount dest t0) := by
  simp -zeta only [IdleCDOEpochVariant._mintSharesAtCurrPrice,
    IdleCDOEpochVariant._trancheSupply, IdleCDOEpochVariant._lastSavedNAV]
  repeat' (first
    | exact stop_tranchePrice_frame _
    | exact stop_mintShares_frame _ _ _ _ _ (by assumption)
    | exact stop_viewRet
    | stop_hop
    | apply_assumption
    | hoare_jp
    | hoare_step)

/-- Management-fee accrual and the accounting routine, lifted from the
`StopEpoch` accounting frame. -/
theorem stop_accrue_frame (ctx : Contracts.ExecutableCallContext) :
    Hoare (stopFrm strat tok aa stopKeep) (IdleCDOEpochVariant._accrueManagementFee ctx) :=
  stop_of_cdo (cdoFrm_mono stopKeep_le_accounting (stopEpoch_accrue_frame ctx strat tok))

theorem stop_updateAccounting_frame (ctx : Contracts.ExecutableCallContext) :
    Hoare (stopFrm strat tok aa stopKeep) (IdleCDOEpochVariant._updateAccounting ctx) :=
  stop_of_cdo (cdoFrm_mono stopKeep_le_accounting
    (stopEpoch_updateAccounting_frame ctx strat tok))

theorem stop_forceUpdateAccounting_frame (ctx : Contracts.ExecutableCallContext) :
    Hoare (stopFrm strat tok aa stopKeep)
      (IdleCDOEpochVariant._forceUpdateAccounting ctx) := by
  simp -zeta only [IdleCDOEpochVariant._forceUpdateAccounting]
  repeat' (first
    | exact stop_updateAccounting_frame _
    | stop_slot
    | apply_assumption
    | hoare_jp
    | hoare_step)

/-- Unpausing writes only the pause flag. -/
theorem stop_unpause_frame :
    Hoare (stopFrm strat tok aa stopKeep) IdleCDOEpochVariant._unpause := by
  simp -zeta only [IdleCDOEpochVariant._unpause, IdleCDOEpochVariant._msgSender, Contracts.emit]
  repeat' (first | stop_slot | stop_hop | apply_assumption | hoare_jp | hoare_step)

/-- The borrower-default outcome writes only the default sentinel, the epoch
flag, the two request flags and the pause flag. -/
theorem stop_handleDefault_frame (ctx : Contracts.ExecutableCallContext) (funds : Uint256) :
    Hoare (stopFrm strat tok aa stopKeep)
      (IdleCDOEpochVariant._handleBorrowerDefault ctx funds) := by
  simp -zeta only [IdleCDOEpochVariant._handleBorrowerDefault, IdleCDOEpochVariant.paused,
    IdleCDOEpochVariant._pause, IdleCDOEpochVariant._msgSender, Contracts.emit]
  repeat' (first
    | exact stop_borrower_frame
    | stop_slot
    | apply_assumption
    | apply stop_bind_pb0_skip
    | hoare_jp
    | hoare_step)

end

/-! ## 7. Wrapper frames for the generated strategy calls of the stop -/

section
variable {strat tok aa : Address}

theorem stop_prepareResolved_frame (ctx : Contracts.ExecutableCallContext) (i : Uint256) (resolved : Bool) (a : Address)
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ a = s.readAddrSlot strategySlot) :
    Hoare (stopFrm strat tok aa stopKeep)
      (IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved ctx a i resolved) := by
  obtain ⟨s0, hI0, rfl⟩ := ha
  rw [hI0.base.strat_eq]
  exact stop_of_cdo (stopEpoch_prepareResolved_frame strat tok stopKeep ctx i resolved)

theorem stop_prepare_frame (ctx : Contracts.ExecutableCallContext) (i : Uint256) (a : Address)
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ a = s.readAddrSlot strategySlot) :
    Hoare (stopFrm strat tok aa stopKeep)
      (IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx a i) :=
  stop_prepareResolved_frame ctx i false a ha

theorem stop_collect_frame (ctx : Contracts.ExecutableCallContext) (amt : Uint256) (a : Address)
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ a = s.readAddrSlot strategySlot) :
    Hoare (stopFrm strat tok aa stopKeep)
      (IdleCDOEpochVariant._strategyCollectWithdrawFunds ctx a amt) := by
  obtain ⟨s0, hI0, rfl⟩ := ha
  rw [hI0.base.strat_eq]
  exact stop_of_cdo (stopEpoch_fundPending_frame ctx strat tok stopKeep amt)

theorem stop_mintStrategy_frame (ctx : Contracts.ExecutableCallContext) (amt : Uint256)
    (a : Address)
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ a = s.readAddrSlot strategySlot) :
    Hoare (stopFrm strat tok aa stopKeep)
      (IdleCDOEpochVariant._strategyMintStrategyTokens ctx a amt) := by
  simp -zeta only [IdleCDOEpochVariant._strategyMintStrategyTokens]
  exact stop_hop_strategy ha (fun x => StepsStrategy.mintStrategyTokens_frame x amt)

theorem stop_burnStrategy_frame (ctx : Contracts.ExecutableCallContext) (amt : Uint256)
    (a : Address)
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ a = s.readAddrSlot strategySlot) :
    Hoare (stopFrm strat tok aa stopKeep)
      (IdleCDOEpochVariant._strategyBurnStrategyTokens ctx a amt) := by
  simp -zeta only [IdleCDOEpochVariant._strategyBurnStrategyTokens]
  exact stop_hop_strategy ha (fun x => StepsStrategy.burnStrategyTokens_frame x amt)

theorem stop_stratDeposit_frame (ctx : Contracts.ExecutableCallContext) (amt : Uint256)
    (a : Address)
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ a = s.readAddrSlot strategySlot) :
    Hoare (stopFrm strat tok aa stopKeep)
      (IdleCDOEpochVariant._strategyDeposit ctx a amt) := by
  simp -zeta only [IdleCDOEpochVariant._strategyDeposit]
  repeat' (first
    | exact stop_hop_strategy ha (fun x => StepsStrategy.deposit_frame x ctx amt)
    | hoare_step)

theorem stop_depositInStrategy_frame (ctx : Contracts.ExecutableCallContext) (amt : Uint256) :
    Hoare (stopFrm strat tok aa stopKeep)
      (IdleCDOEpochVariant._depositInStrategy ctx amt) := by
  simp -zeta only [IdleCDOEpochVariant._depositInStrategy]
  repeat' (first
    | exact stop_stratDeposit_frame _ _ _ (by assumption)
    | hoare_step)

end


/-! ## 8. The duration wrapper, restated over the stop frame -/

set_option maxHeartbeats 1000000 in
/-- `stopEpoch_duration_frame` restated over `stopFrm`.

The original premise is a frame for `_stopEpoch` over `cdoFrm`, but the
composed frame a follow-up mission will prove is over `stopFrm`, whose
invariant is strictly stronger (it adds the AA-tranche wiring). A
`stopFrm` frame therefore does **not** discharge the `cdoFrm` premise
directly, so this variant is the one that will compose. Both are still
conditional on that composed frame, which is open: this theorem asserts
nothing about `_stopEpoch` itself. -/
theorem stopEpoch_duration_frame_stop (ctx : Contracts.ExecutableCallContext)
    (strat tok aa : Address) (keep : Nat → Prop) (apr interest duration loss : Uint256)
    (hd : ¬ keep IdleCDOEpochVariant.epochDuration.slot)
    (hb : ¬ keep IdleCDOEpochVariant.bufferPeriod.slot)
    (hstop : Hoare (stopFrm strat tok aa keep)
      (IdleCDOEpochVariant._stopEpoch ctx apr interest loss)) :
    Hoare (stopFrm strat tok aa keep)
      (IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss) := by
  intro s v t hI h
  obtain ⟨u, hu, halt | hupdate⟩ :=
    stopEpoch_duration_success ctx apr interest duration loss s t h
  · obtain ⟨-, rfl⟩ := halt
    exact hstop s () _ hI hu
  · have hs := hstop s () u hI hu
    obtain ⟨-, rd, hscaled⟩ := hupdate
    have hzero := stop_withCallsRd (strat := strat) (tok := tok) (aa := aa) (keep := keep)
      u u.calls rd hs.2
    have hfirst := stop_writeSlot (strat := strat) (tok := tok) (aa := aa) (keep := keep)
      IdleCDOEpochVariant.epochDuration.slot duration hd (by decide)
      { u with returndata := rd } hzero.2
    have hsecond := stop_writeSlot (strat := strat) (tok := tok) (aa := aa) (keep := keep)
      IdleCDOEpochVariant.bufferPeriod.slot
      (u.readSlot IdleCDOEpochVariant.bufferPeriod.slot) hb (by decide)
      ({ u with returndata := rd }.writeSlot IdleCDOEpochVariant.epochDuration.slot duration)
      hfirst.2
    have ha := stop_of_cdo (aa := aa)
      (stopEpoch_setScaledApr_frame ctx strat tok keep apr) _ () t hsecond.2 hscaled
    exact ⟨(stopFrm strat tok aa keep).trans hs.1
      ((stopFrm strat tok aa keep).trans hzero.1
        ((stopFrm strat tok aa keep).trans hfirst.1
          ((stopFrm strat tok aa keep).trans hsecond.1 ha.1))), ha.2⟩

end ParetoCreditVault.Audit.Verity.Source.Steps
