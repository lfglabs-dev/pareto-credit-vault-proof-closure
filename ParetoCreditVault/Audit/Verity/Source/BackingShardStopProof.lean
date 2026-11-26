import ParetoCreditVault.Audit.Verity.Source.BackingShardStop
import ParetoCreditVault.Audit.Verity.Source.BackingShardAccounting
import ParetoCreditVault.Audit.Verity.Source.BackingShardWriteOff
import ParetoCreditVault.Audit.Verity.Source.BackingStartWords

/-!
Gen-2 Backing, start proof (B5) conditional on the accounting shard
`UpdateAccountingBackingNe` (`hacc`). The walk's statement is `StartFromAcc`;
`backingStart_proved_of'` composes it with `backingStart_of_ne`.
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingShardStopProof
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.BackingDefs
open Steps StepsCdo Invariant BackingStartWords

/-- `BackingInv` transported along `Pending.backingFrame` (copy of
`BackingShardDeploy.backingInv_of_frame`, kept local to avoid that import). -/
theorem backingInv_of_frame {s t : ContractState} (hR : Pending.backingFrame.R s t)
    (hb : BackingInv s) : BackingInv t := by
  obtain ⟨hthis, haa, hbb, huf, hpm, hsb, hsa, hsbb, hfr, how⟩ := hR
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hpm, huf]; exact hb.fees_le
  · rw [haa, hbb, huf, hpm, hsb]; exact hb.backing
  · intro hz; rw [haa]; exact hb.navAA_zero (hsa ▸ hz)
  · intro hz; rw [hbb]; exact hb.navBB_zero (hsbb ▸ hz)
  · rw [hfr, hthis]; exact hb.feeReceiver_ne
  · rw [how, hthis]; exact hb.owner_ne

/-- Target of `backingStart_ne_of`. -/
def StartFromAcc : Prop :=
  BackingShardAccounting.UpdateAccountingBackingNe → BackingShardStart.BackingStartNe

theorem backingStart_proved_of' (H : StartFromAcc)
    (hacc : BackingShardAccounting.UpdateAccountingBackingNe) : Pending.BackingStart :=
  BackingShardStart.backingStart_of_ne (H hacc)

theorem backingFrame_of_b {strat tok aa bb : Address} {u t : ContractState}
    (hw : CdoWired strat tok aa bb u) (hc : CdoRel strat keepB u t) (hbw : BWords u t) :
    Pending.backingFrame.R u t := by
  have hk (n : Nat) (hn : keepB n) : t.readSlot n = u.readSlot n := hc.keep_eq n (Or.inl hn)
  have hsup (tr : Address) : Price1Proof.supplyOf t tr = Price1Proof.supplyOf u tr := by
    unfold Price1Proof.supplyOf
    rw [hc.this_eq]
    by_cases he : u.thisAddress = tr
    · rw [if_pos he, if_pos he]; exact hk 2 (by unfold keepB; decide)
    · rw [if_neg he, if_neg he]; exact hbw.foreignSupply _ (natne (Ne.symm he))
  refine ⟨hc.this_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hc.addr_eq _, hc.addr_eq _⟩
  · show (t.readSlot 222).val = (u.readSlot 222).val
    rw [hk 222 (by unfold keepB; decide)]
  · show (t.readSlot 223).val = (u.readSlot 223).val
    rw [hk 223 (by unfold keepB; decide)]
  · show (t.readSlot 225).val = (u.readSlot 225).val
    rw [hk 225 (by unfold keepB; decide)]
  · show (t.readSlot 243).val = (u.readSlot 243).val
    rw [hk 243 (by unfold keepB; decide)]
  · show (t.storageWords (.scoped (t.readAddrSlot 213).toNat (.map 101 t.thisAddress))).val =
      (u.storageWords (.scoped (u.readAddrSlot 213).toNat (.map 101 u.thisAddress))).val
    rw [hc.addr_eq, hc.this_eq,
      hbw.foreignBal _ (by rw [hw.stratTok_eq]; exact natne hw.ne_strat.symm)]
  · show Price1Proof.supplyOf t (t.readAddrSlot 214) = Price1Proof.supplyOf u (u.readAddrSlot 214)
    rw [hc.addr_eq]; exact hsup _
  · show Price1Proof.supplyOf t (t.readAddrSlot 215) = Price1Proof.supplyOf u (u.readAddrSlot 215)
    rw [hc.addr_eq]; exact hsup _

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- B5 walk: `startEpoch` preserves `BackingInv`, given the accounting shard. -/
theorem backingStart_ne_of : StartFromAcc := by
  intro hacc ctx s t hD hab href hb h
  have hw := hD.cdo
  unfold IdleCDOEpochVariant.startEpoch at h
  peel auth s1 hauth
  have hI1 := (_checkOnlyOwnerOrManager_frame _ _ Invariant.lifecycleKeep s auth s1
    (Invariant.deployment_cdoFrm hD _) hauth).2
  obtain ⟨rd, rfl⟩ := stopEpoch_authorize_state s s1 (by cases auth; exact hauth)
  peel ed s2 h2
  obtain ⟨rfl, hs⟩ := getStorage_inv h2; subst s2
  peel df s3 h3
  obtain ⟨rfl, hs⟩ := getStorage_inv h3; subst s3
  split at h
  · peel u s4 h4
    exact absurd h4 revertCustomError_not_success
  peel now s4 h4
  obtain ⟨rfl, hs⟩ := blockTimestamp_inv h4; subst s4
  peel ee s5 h5
  obtain ⟨rfl, hs⟩ := getStorage_inv h5; subst s5
  peel bp s6 h6
  obtain ⟨rfl, hs⟩ := getStorage_inv h6; subst s6
  peel be s7 h7
  obtain ⟨_, hs⟩ := addU_success.mp h7; subst s7
  peel guard s8 h8
  obtain ⟨_, hs⟩ := Interest1Start.checkNotAllowed_inv h8; subst s8
  repeat peelu
  peel mode s9 h9
  rw [stopEpoch_mode_success { s with returndata := rd } hD.programmable_zero] at h9
  cases h9
  peel sk s10 hsk
  have hs := skim_success (s := withJ s s.events s.calls rd) href
    (hw.withJ' (e := s.events) (c := s.calls) (r := rd)) (by exact hsk)
  rw [skimState_withJ] at hs
  have hI10 := (_skimDonatedAssets_frame _ _ Invariant.lifecycleKeep ctx _ _ _ hI1 hsk).2
  peel b u haccStep
  have hIu := (Invariant.cdo_inner_accounting_epoch_frame _ _ ctx _ _ _ hI10 haccStep).2
  have hjS : Jrnl (skimState s (tokenOf s)) s10 := hs.of_withJ
  have hkS : AddrKeep s s10 := (keep_underlyingsTo s _ _ (by
    change s.thisAddress.toNat ≠ (s.readAddrSlot 207).toNat
    rw [hw.tok_eq]; exact natne hw.ne_tok)).of_jrnl hjS
  have hwS := hw.of_keep hkS
  have hBS := BackingShardWriteOff.backingInv_of_jrnl
    (BackingShardWriteOff.backingInv_skimState hw hb) hjS
  have hcash : s10.storageWords (.scoped (tokenOf s).toNat (.map 0 s10.thisAddress)) = 0 := by
    rw [hjS.sw, hkS.this_eq]; exact Pending.skim_cash_word hw hb
  have hrefS : RefinesPareto ctx s10.thisAddress (strategyOf s) (tokenOf s) := by
    rw [hkS.this_eq]; exact href
  obtain ⟨hBU, -, -, -⟩ := hacc hrefS hwS hab hBS hcash haccStep
  obtain ⟨-, -, hjU⟩ := epochUpdateAccounting_success hrefS hwS.ne_strat hwS.ne_tok
    hwS.strat_ne_tok hwS.stratTok_eq hwS.tok_eq haccStep
  have hkU : AddrKeep s10 u := (keep_updateAccounting sdEpoch keep_sdEpoch s10 _ _).of_jrnl hjU
  have hwU := hwS.of_keep hkU
  have finish {tail : Contract Unit} (ht : tail u = .success () t)
      (hf : Hoare (bFrm (strategyOf s) (tokenOf s)) tail) : BackingInv t := by
    obtain ⟨⟨hc, hbw⟩, -⟩ := Hoare.apply' hf hIu ht
    exact backingInv_of_frame (backingFrame_of_b hwU hc hbw) hBU
  refine finish h ?_
  clear finish h haccStep hIu hI10 hsk hI1 hD href hs hjS hkS hwS hBS hcash hrefS hBU hjU hkU hwU hw hb
  clear * -
  simp only [IdleCDOEpochVariant._strategyTotEpochDeposits,
    IdleCDOEpochVariant._strategySendInterestAndDeposits, IdleCDOEpochVariant._pendingInstant,
    IdleCDOEpochVariant._strategyPendingInstantWithdraws,IdleCDOEpochVariant._contractTokenBalance,
    IdleCDOEpochVariant._strategyPendingWithdraws, IdleCDOEpochVariant._strategyCollectInstantWithdrawFunds,
    IdleCDOEpochVariant._transferUnderlyings, IdleCDOEpochVariant._safeTransfer,
    IdleCDOEpochVariant._strategyReserveDefaultRecovery,IdleCDOEpochVariant.sendFundsToBorrower,
    IdleCDOEpochVariant._borrower, IdleCDOEpochVariant._strategyBorrower,
    IdleCDOEpochVariant._checkNotAllowed, IdleCDOEpochVariant._handleBorrowerDefault,
    IdleCDOEpochVariant.paused,IdleCDOEpochVariant._pause,IdleCDOEpochVariant._msgSender,
    IdleCDOEpochVariant._startEpochProgrammableBorrower]
  repeat' b_tail_step

theorem backingStart_proved_of (hacc : BackingShardAccounting.UpdateAccountingBackingNe) :
    Pending.BackingStart :=
  backingStart_proved_of' backingStart_ne_of hacc

#print axioms backingStart_ne_of
#print axioms backingStart_proved_of

end ParetoCreditVault.Audit.Verity.Source.BackingShardStopProof
