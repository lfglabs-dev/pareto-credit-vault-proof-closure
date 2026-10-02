import ParetoCreditVault.Audit.Verity.Source.InvariantEpochFreshRunning
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossCollect
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossScopeValues

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unnecessarySimpa false

/-- Intermediate strategy clause only; the transaction boundary remains strict. -/
def ActiveLossPriceEpochsRelaxed (s : ContractState) : Prop :=
  ∀ e : Uint256, s.readMapUint 230 e ≠ 0 → e.val ≤ (s.readSlot 216).val

theorem ActiveLossPriceEpochs.relaxed {s : ContractState} (hi : ActiveLossPriceEpochs s) :
    ActiveLossPriceEpochsRelaxed s := fun e h => Nat.le_of_lt (hi e h)

theorem ActiveLossPriceEpochsRelaxed.transport {s t : ContractState} (hi : ActiveLossPriceEpochsRelaxed s)
    (hm : ∀ e, t.readMapUint 230 e = s.readMapUint 230 e)
    (he : (s.readSlot 216).val ≤ (t.readSlot 216).val) : ActiveLossPriceEpochsRelaxed t := by
  intro e hn
  exact (hi e (by simpa only [hm e] using hn)).trans he

theorem lossCollectBasis_relaxed {s : ContractState} (hi : ActiveLossPriceEpochsRelaxed s) (amount : Uint256) :
    ActiveLossPriceEpochsRelaxed (lossCollectBasisState s amount) := by
  unfold lossCollectBasisState
  dsimp only
  split
  · unfold lossRecoveryCommitState
    intro e hn
    by_cases he : e = s.readSlot 216
    · subst e
      simpa [ContractState.readSlot,ContractState.storage,ContractState.writeSlot,ContractState.writeMapUint,
        IdleCreditVault.pendingWithdraws,IdleCreditVault.epochNumber] using Nat.le_refl (s.readSlot 216).val
    · have hm : ((s.writeSlot IdleCreditVault.pendingWithdraws.slot 0).writeMapUint
          IdleCreditVault.lossRecoveryPriceByEpoch.slot (s.readSlot IdleCreditVault.epochNumber.slot) (EVM.Uint256.div (EVM.Uint256.mul amount IdleCreditVault.RECOVERY_FULL) (s.readSlot IdleCreditVault.pendingWithdraws.slot))).readMapUint 230 e = s.readMapUint 230 e := by
        simp [ContractState.readMapUint,ContractState.storageMapUint,ContractState.writeMapUint,ContractState.writeSlot,
          IdleCreditVault.lossRecoveryPriceByEpoch,IdleCreditVault.epochNumber,he]
      rw [hm] at hn
      simpa [ContractState.readSlot,ContractState.storage,ContractState.writeSlot,ContractState.writeMapUint,
        IdleCreditVault.pendingWithdraws] using hi e hn
  · intro e hn
    exact hi e hn

theorem lossTransfer_lossMap (s : ContractState) (amount e : Uint256) :
    (lossTransferState s amount).readMapUint 230 e = s.readMapUint 230 e := by
  unfold lossTransferState
  split
  · apply hopEffect_sw (.mapUint 230 e) (by simp [OwnAlias]) trivial
    apply erc20TransferFromState_sw <;> simp [toInner]
  · rfl

theorem lossCollect_preserves_relaxed (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    {s t : ContractState} (hUT : s.thisAddress ≠ s.readAddrSlot IdleCreditVault.underlyingToken.slot)
    (hi : ActiveLossPriceEpochsRelaxed s)
    (h : IdleCreditVault.collectWithdrawFunds ctx amount s = .success () t) : ActiveLossPriceEpochsRelaxed t := by
  have hj := lossCollect_success hUT h
  have hb := lossCollectBasis_relaxed hi amount
  have hut : (lossCollectBasisState s amount).thisAddress ≠ (lossCollectBasisState s amount).readAddrSlot IdleCreditVault.underlyingToken.slot := by
    unfold lossCollectBasisState
    dsimp only
    split <;> exact hUT
  have ht : ActiveLossPriceEpochsRelaxed (lossCollectState s amount) := by
    unfold lossCollectState
    exact hb.transport (lossTransfer_lossMap _ _) (by rw [StopValuesSupport.lossTransfer_readSlot _ _ hut])
  exact ht.transport (fun e => congrFun hj.sw (.mapUint 230 e)) (by change (_ : Uint256).val ≤ (t.storageWords (.slot 216)).val; rw [hj.sw]; exact Nat.le_refl _)

/-- Deposit preserves the loss maps and cannot wrap the epoch counter on a
successful generated execution. -/
def epochLossFrm : Frm where
  R := fun s t => (∀ e : Uint256, t.readMapUint 230 e = s.readMapUint 230 e) ∧
    (s.readSlot 216).val ≤ (t.readSlot 216).val
  I := fun _ => True
  refl := fun _ => ⟨fun _ => rfl,Nat.le_refl _⟩
  trans := fun h1 h2 => ⟨fun e => (h2.1 e).trans (h1.1 e),h1.2.trans h2.2⟩

theorem epochLoss_write (f : StorageSlot Uint256) (v : Uint256) (hf : f.slot ≠ 216) :
    Hoare epochLossFrm (setStorage f v) := by
  intro s u t _ h
  obtain rfl := setStorage_inv h
  refine ⟨⟨fun _ => rfl,?_⟩,trivial⟩
  rw [ContractState.readSlot_writeSlot_other _ (Ne.symm hf)]

theorem epochLoss_map (n : Nat) (a : Address) (v : Uint256) :
    ∀ s, epochLossFrm.I s → epochLossFrm.R s (mapState s n a v) ∧ epochLossFrm.I (mapState s n a v) :=
  fun _ _ => ⟨⟨fun _ => rfl,Nat.le_refl _⟩,trivial⟩

theorem epochLoss_view : ∀ s t, epochLossFrm.I s →
    epochLossFrm.R s (viewRet s t) ∧ epochLossFrm.I (viewRet s t) :=
  fun _ _ _ => ⟨⟨fun _ => rfl,Nat.le_refl _⟩,trivial⟩

theorem epochLoss_calls : ∀ s c rd, epochLossFrm.I s →
    epochLossFrm.R s (withCallsRd s c rd) ∧ epochLossFrm.I (withCallsRd s c rd) :=
  fun _ _ _ _ => ⟨⟨fun _ => rfl,Nat.le_refl _⟩,trivial⟩

theorem epochLoss_event : ∀ s e, epochLossFrm.I s →
    epochLossFrm.R s (withEvent s e) ∧ epochLossFrm.I (withEvent s e) :=
  fun _ _ _ => ⟨⟨fun _ => rfl,Nat.le_refl _⟩,trivial⟩

theorem epochLoss_tokenHop {a : Address} {α : Type} {body : Contract α}
    (hb : Hoare mapFrm body) : Hoare epochLossFrm (Contract.hopCall a body) := by
  intro s v t _ h
  by_cases he : s.thisAddress = a
  · unfold Contract.hopCall at h
    rw [if_pos he] at h
    obtain ⟨q,hq,rfl⟩ := selfCall_success.mp h
    have hm := (hb _ _ _ trivial hq).1
    exact ⟨⟨fun e => hm.1 (.mapUint 230 e) (by simp [IsMapKey]),by change (s.readSlot 216).val ≤ (q.readSlot 216).val; rw [mapOnly_readSlot hm 216]; exact Nat.le_refl _⟩,trivial⟩
  · obtain ⟨q,hq,rfl⟩ := (hopCall_success he).mp h
    have hm := (hb _ _ _ trivial hq).1
    have hp := hopCall_plain (A := fun c => c ≠ s.thisAddress.toNat) (fun e => e rfl) (mapOnly_keyAgree hm)
    exact ⟨⟨fun e => hp (.mapUint 230 e) (by simp [Plain,StorageKey.isPlainNonSlot]),by change (s.storageWords (.slot 216)).val ≤ ((s.exitHop q s.thisAddress a).storageWords (.slot 216)).val; rw [hp (.slot 216) trivial]⟩,trivial⟩

theorem epochLoss_increment {α : Type} (k : Unit → Contract α) (hk : ∀ u, Hoare epochLossFrm (k u)) :
    Hoare epochLossFrm (do
      let old ← getStorage IdleCreditVault.epochNumber
      let next ← Verity.Stdlib.Math.addPanic old 1
      let u ← setStorage IdleCreditVault.epochNumber next
      k u) := by
  intro s v t _ h
  peel old u hg
  obtain ⟨hv,hu⟩ := getStorage_inv hg
  subst u
  peel next q ha
  obtain ⟨hadd,hq⟩ := addU_success.mp ha
  subst q
  peel u r hw
  cases u
  obtain rfl := setStorage_inv hw
  have hr := (hk () _ _ _ trivial h).1
  have hvadd := (safeAddU_some hadd).1
  refine ⟨⟨fun e => hr.1 e,?_⟩,trivial⟩
  apply Nat.le_trans (m := next.val)
  · rw [hvadd,hv]
    exact Nat.le_add_right _ _
  · exact hr.2

theorem deposit_epochLoss_frame (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare epochLossFrm (IdleCreditVault.deposit ctx amount) := by
  simp only [IdleCreditVault.deposit,IdleCreditVault._onlyIdleCDO,IdleCreditVault._safeTransferFrom,
    IdleCreditVault._mint,IdleCreditVault._beforeTokenTransfer,IdleCreditVault._afterTokenTransfer,
    IdleCreditVault._cdoIsEpochRunning,Contracts.emit]
  repeat' (first
    | (apply epochLoss_increment; intro)
    | (apply epochLoss_write; decide)
    | exact epochLoss_map _ _ _
    | exact epochLoss_view
    | exact epochLoss_calls
    | exact epochLoss_event
    | exact epochLoss_tokenHop (erc20_transferFrom_mapOnly _ _ _)
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | apply_assumption
    | hoare_step)

/-- Strictness follows once a successful later boundary advances the counter. -/
theorem ActiveLossPriceEpochsRelaxed.strict_after_advance {s t : ContractState}
    (hi : ActiveLossPriceEpochsRelaxed s)
    (hm : ∀ e, t.readMapUint 230 e = s.readMapUint 230 e)
    (he : (s.readSlot 216).val < (t.readSlot 216).val) : ActiveLossPriceEpochs t := by
  intro e hn
  exact (hi e (by simpa only [hm e] using hn)).trans_lt he

namespace LossEpochCollectionWitness
open Steps.Witness

def before := (({ defaultState with thisAddress := strat, sender := cdo }).writeAddrSlot IdleCreditVault.idleCDO.slot cdo).writeAddrSlot IdleCreditVault.underlyingToken.slot tok

theorem before_loss : ActiveLossPriceEpochs before := by
  intro e hn
  have hz : before.readMapUint 230 e = 0 := rfl
  exact False.elim (hn hz)

theorem simultaneous_nonvacuous : ∃ s t q v,
    s.thisAddress ≠ s.readAddrSlot IdleCreditVault.underlyingToken.slot ∧
    ActiveLossPriceEpochs s ∧ ActiveLossPriceEpochsRelaxed s ∧
    epochLossFrm.I s ∧
    IdleCreditVault.collectWithdrawFunds ctx 0 s = .success () t ∧
    IdleCreditVault.deposit ctx 0 s = .success v q ∧
    ActiveLossPriceEpochsRelaxed t ∧ epochLossFrm.R s q ∧ epochLossFrm.I q := by
  have hc : okB ((IdleCreditVault.collectWithdrawFunds ctx 0).run before) = true := by decide +kernel
  have hd : okB ((IdleCreditVault.deposit ctx 0).run before) = true := by decide +kernel
  obtain ⟨u,t,hu⟩ := ok_of_okB hc
  cases u
  obtain ⟨v,q,hq⟩ := ok_of_okB hd
  have hcs := run_success_iff.mp hu
  have hds := run_success_iff.mp hq
  have hut : before.thisAddress ≠ before.readAddrSlot IdleCreditVault.underlyingToken.slot := by decide +kernel
  exact ⟨before,t,q,v,hut,before_loss,before_loss.relaxed,trivial,hcs,hds,
    lossCollect_preserves_relaxed ctx 0 hut before_loss.relaxed hcs,
    (deposit_epochLoss_frame ctx 0 _ _ _ trivial hds).1,
    (deposit_epochLoss_frame ctx 0 _ _ _ trivial hds).2⟩

def runningBefore := Links.writeKey (before.writeSlot 216 1) (.contractSlot cdo.toNat 286) 1
def advanced := Interest1Stop.Episode.runPost (IdleCreditVault.deposit ctx 0) runningBefore

theorem strict_advance_nonvacuous : ∃ s t v,
    ActiveLossPriceEpochsRelaxed s ∧ epochLossFrm.I s ∧
    IdleCreditVault.deposit ctx 0 s = .success v t ∧
    epochLossFrm.R s t ∧
    (∀ e, t.readMapUint 230 e = s.readMapUint 230 e) ∧
    (s.readSlot 216).val < (t.readSlot 216).val ∧ ActiveLossPriceEpochs t := by
  have hok : okB ((IdleCreditVault.deposit ctx 0).run runningBefore) = true := by decide +kernel
  obtain ⟨v,h⟩ := Interest1Stop.Episode.runPost_success _ _ hok
  have hi : ActiveLossPriceEpochsRelaxed runningBefore := by
    intro e hn
    exact False.elim (hn rfl)
  have hf := (deposit_epochLoss_frame ctx 0 _ _ _ trivial h).1
  have he : (runningBefore.readSlot 216).val < (advanced.readSlot 216).val := by decide +kernel
  exact ⟨runningBefore,advanced,v,hi,trivial,h,hf,hf.1,he,hi.strict_after_advance hf.1 he⟩
end LossEpochCollectionWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant

