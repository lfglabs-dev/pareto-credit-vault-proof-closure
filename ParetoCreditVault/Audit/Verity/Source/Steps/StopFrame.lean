import ParetoCreditVault.Audit.Verity.Source.Steps.StopEpoch

/-!
Frame family for the generated epoch stop.

`StopEpoch.lean` characterises the individual generated helpers of
`IdleCDOEpochVariant._stopEpoch`. This module composes them into one
storage frame for the whole generated body, on every path (normal,
close-pool sentinel, override, registered loss and the borrower-default
catch outcome): outside the explicitly listed stop write set `stopKeep`,
`_stopEpoch` changes no CDO scalar slot, no CDO address slot and neither of
the strategy's two parked token address fields.

The frame is stated over `stopFrm`, which is `StepsCdo.cdoFrm` with the
AA-tranche wiring added to the invariant. The extra wiring is needed only
for the minted-interest fee branch, whose generated
`_mintSharesAtCurrPrice` performs a *mutable* hop into the AA tranche; the
remaining tranche traffic is view hops. Since `_stopEpoch` writes no
address slot, `cdoFrm`'s relation already transports the extra invariant,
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

/-! ## 4. The stop write set -/

/-- Every CDO scalar slot the generated `_stopEpoch` can leave unchanged, on
every path. Its complement is the stop write set: accounting (`unclaimedFees`,
`latestHarvestBlock`, the two NAVs, the two saved prices, the pause and
request flags, `skipDefaultCheck`), interest settlement
(`expectedEpochInterest`, `pendingWithdrawFees`, `lastEpochInterest`,
`lastEpochApr`), epoch bookkeeping (`isEpochRunning`, the two instant flags,
`epochDuration`, `epochEndDate`), the default sentinel and the APR split
ratio written by the minted-interest fee branch. -/
def stopKeep (n : Nat) : Prop := n ∉
  [IdleCDOEpochVariant.unclaimedFees.slot, IdleCDOEpochVariant.latestHarvestBlock.slot,
   IdleCDOEpochVariant.lastNAVAA.slot, IdleCDOEpochVariant.lastNAVBB.slot,
   IdleCDOEpochVariant.priceAA.slot, IdleCDOEpochVariant.priceBB.slot,
   IdleCDOEpochVariant._paused.slot, IdleCDOEpochVariant.allowAAWithdrawRequest.slot,
   IdleCDOEpochVariant.allowBBWithdrawRequest.slot, IdleCDOEpochVariant.skipDefaultCheck.slot,
   IdleCDOEpochVariant.expectedEpochInterest.slot, IdleCDOEpochVariant.pendingWithdrawFees.slot,
   IdleCDOEpochVariant.lastEpochInterest.slot, IdleCDOEpochVariant.lastEpochApr.slot,
   IdleCDOEpochVariant.isEpochRunning.slot, IdleCDOEpochVariant.allowInstantWithdraw.slot,
   IdleCDOEpochVariant.disableInstantWithdraw.slot, IdleCDOEpochVariant.epochDuration.slot,
   IdleCDOEpochVariant.epochEndDate.slot, IdleCDOEpochVariant.defaulted.slot,
   IdleCDOEpochVariant.trancheAPRSplitRatio.slot]

/-- The accounting write set is contained in the stop write set. -/
theorem stopKeep_le_accounting : ∀ n, stopKeep n → stopAccountingKeep n := by
  intro n hn
  simp only [stopKeep, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  simp only [stopAccountingKeep, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1,
    hn.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2.2.1⟩

/-- `stopKeep` excludes none of the slots the frame rules need to be free. -/
macro "stop_slot" : tactic =>
  `(tactic| first
    | (apply stop_writeSlot <;> first | (simp [stopKeep]; decide) | decide)
    | exact stop_withEvent
    | exact stop_withCallsRd
    | exact stop_viewRet)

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
theorem stop_stratPending_frame :
    Hoare (stopFrm strat tok aa stopKeep)
      (IdleCDOEpochVariant._strategyPendingWithdraws strat) := by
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

/-- Interest scaling reads storage and does checked arithmetic only. -/
theorem stop_calcInterestWithApr_frame (amount apr : Uint256) :
    Hoare (stopFrm strat tok aa stopKeep)
      (IdleCDOEpochVariant._calcInterestWithApr amount apr) := by
  simp -zeta only [IdleCDOEpochVariant._calcInterestWithApr]
  repeat' hoare_step

end

end ParetoCreditVault.Audit.Verity.Source.Steps
