import ParetoCreditVault.Audit.Verity.Source.Steps.StopFundedWitness
import ParetoCreditVault.Audit.Verity.Source.BackingShardStop
import ParetoCreditVault.Audit.Verity.Source.BackingStopWalk

/-!
Gen-2 Backing, stop shard (B6):
1. Concrete witness (`wstate`) showing why `BackingStopNe` cannot be derived from
   `UpdateAccountingBackingNe` (at the `_updateAccounting` call of `stopCashAccounting`,
   CDO cash is nonzero and `BackingInv` does not yet hold, yet the full `stopEpoch`
   re-establishes `BackingInv` after the final strategy deposit).
2. Complete proof of `BackingShardStop.BackingStopNe` and `Pending.BackingStop`
   (`stopEpoch` and `stopEpochWithDuration`) via `BackingAccountingCash`,
   `BackingStopSteps`, and `BackingStopWalk`.
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingShardStopEpochProof
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.Steps
open Steps.StopWitness Steps.StopFundedWitness

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

/-- The funded stop world with a nonempty AA tranche (supply 100 for navAA 100). -/
def wstate : ContractState :=
  fundedState.writeContractSlot aaAddr.toNat Tokens.IdleCDOTranche._totalSupply.slot 100

def invB (s : ContractState) : Bool :=
  decide (BackingDefs.pendingMgmtFeesOf s ≤ BackingDefs.unclaimedFeesOf s) &&
  decide (BackingDefs.navAAOf s + BackingDefs.navBBOf s +
    (BackingDefs.unclaimedFeesOf s - BackingDefs.pendingMgmtFeesOf s) ≤ BackingDefs.stratBalOf s) &&
  decide ((Price1Proof.supplyOf s (s.readAddrSlot IdleCDOCreditVault.AATranche.slot)).val = 0 →
    BackingDefs.navAAOf s = 0) &&
  decide ((Price1Proof.supplyOf s (s.readAddrSlot IdleCDOCreditVault.BBTranche.slot)).val = 0 →
    BackingDefs.navBBOf s = 0) &&
  decide (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot ≠ s.thisAddress) &&
  decide (s.readAddrSlot IdleCDOEpochVariant._owner.slot ≠ s.thisAddress)

def wEntry := runStagePost stopNormalEntry wstate
def wPrep := runStagePost (stopNormalPreparation ctx stratAddr) wEntry
def wAccrual := runStagePost (stopNormalAccrual ctx stratAddr 100 10) wPrep
def wPulled := runStagePost (stopNormalPull ctx 100 20) wAccrual
/-- State at the `_updateAccounting` call of `stopCashAccounting`. -/
def wFunded := runStagePost (stopCashFunding ctx stratAddr 20 10 100) wPulled

theorem entry_check : runStageCheck stopNormalEntry stratAddr wstate = true := by decide +kernel
theorem prep_check : runStageCheck (stopNormalPreparation ctx stratAddr)
    (⟨0, 100, 10, 20, false⟩ : StopPreparationPacket) wEntry = true := by decide +kernel
theorem accrual_check : runStageCheck (stopNormalAccrual ctx stratAddr 100 10) (20, 0) wPrep = true := by
  decide +kernel
theorem pull_check : runStageCheck (stopNormalPull ctx 100 20) () wAccrual = true := by decide +kernel
theorem funding_check : runStageCheck (stopCashFunding ctx stratAddr 20 10 100) () wPulled = true := by
  decide +kernel

/-- The entry world satisfies `BackingInv` and the wiring/distinctness facts. -/
theorem wstate_inv : invB wstate = true := by decide +kernel

theorem wstate_wiring :
    wstate.readAddrSlot 212 = stratAddr ∧ wstate.readAddrSlot 213 = stratAddr ∧
    wstate.readAddrSlot 207 = tokAddr ∧ wstate.readAddrSlot 214 = aaAddr ∧
    wstate.readAddrSlot 215 = bbAddr ∧ aaAddr ≠ bbAddr ∧
    wstate.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by decide +kernel

/-- At the accounting call both `UpdateAccountingBackingNe` premises fail:
CDO cash is 90 and `navAA + (unclaimedFees - pendingMgmtFees) = 109 > 100 = stratBal`. -/
theorem acct_entry_cash : BackingDefs.tokenBalOf wFunded = 90 := by decide +kernel
theorem acct_entry_not_backed : invB wFunded = false := by decide +kernel
theorem acct_entry_values :
    BackingDefs.navAAOf wFunded = 100 ∧ BackingDefs.unclaimedFeesOf wFunded = 9 ∧
    BackingDefs.pendingMgmtFeesOf wFunded = 0 ∧ BackingDefs.stratBalOf wFunded = 100 := by
  decide +kernel

/-- Yet the full public `stopEpoch` succeeds and ends backed (navAA 181 = stratBal 181). -/
def finalOk {α : Type} : ContractResult α → Bool
  | .success _ t => invB t
  | .revert _ _ => false

theorem stop_backed : finalOk (IdleCDOEpochVariant.stopEpoch ctx 7 0 wstate) = true := by
  decide +kernel


/-! ### B6 proof: local copies (carry-form word lemmas and `core_gne` from the
accounting shard 0c7ad023; `backingInv_of_frame` from the start shard). -/

theorem mod_eq : Core.Uint256.modulus = 2 ^ 256 := rfl

theorem w_lt (a : Uint256) : a.val < 2 ^ 256 := mod_eq ▸ a.isLt

theorem w_add (a b : Uint256) :
    ∃ k, k ≤ 1 ∧ (EVM.Uint256.add a b).val + k * 2 ^ 256 = a.val + b.val := by
  have ha := w_lt a
  have hb := w_lt b
  show ∃ k, k ≤ 1 ∧ (Core.Uint256.add a b).val + k * 2 ^ 256 = a.val + b.val
  unfold Core.Uint256.add
  rw [Core.Uint256.val_ofNat, mod_eq]
  by_cases h : a.val + b.val < 2 ^ 256
  · exact ⟨0, by omega, by rw [Nat.mod_eq_of_lt h]; omega⟩
  · refine ⟨1, le_refl _, ?_⟩
    have e : a.val + b.val = (a.val + b.val - 2 ^ 256) + 2 ^ 256 := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

theorem w_sub (a b : Uint256) :
    ∃ k, k ≤ 1 ∧ (EVM.Uint256.sub a b).val + b.val = a.val + k * 2 ^ 256 := by
  have ha := w_lt a
  have hb := w_lt b
  show ∃ k, k ≤ 1 ∧ (Core.Uint256.sub a b).val + b.val = a.val + k * 2 ^ 256
  unfold Core.Uint256.sub
  split
  · rename_i h
    rw [Core.Uint256.val_ofNat, mod_eq, Nat.mod_eq_of_lt (by omega)]
    exact ⟨0, by omega, by omega⟩
  · rename_i h
    rw [Core.Uint256.val_ofNat, mod_eq, Nat.mod_eq_of_lt (by omega)]
    exact ⟨1, le_refl _, by omega⟩

/-- Gain/fee split conservation: if neither new tranche NAV overflows when
scaled by `ONE_TRANCHE_TOKEN`, the AA and BB NAVs sum to the contract NAV. -/
theorem core_gne (lA lB nav mf bp bf : Uint256)
    (hA : (EVM.Uint256.add lA (EVM.Uint256.sub (EVM.Uint256.sub
        (EVM.Uint256.add (EVM.Uint256.sub nav (EVM.Uint256.add lA lB)) mf) bp)
        (EVM.Uint256.sub mf bf))).val * 1000000000000000000 < 2 ^ 256)
    (hB : (EVM.Uint256.add lB (EVM.Uint256.sub bp bf)).val * 1000000000000000000 < 2 ^ 256) :
    (EVM.Uint256.add lA (EVM.Uint256.sub (EVM.Uint256.sub
        (EVM.Uint256.add (EVM.Uint256.sub nav (EVM.Uint256.add lA lB)) mf) bp)
        (EVM.Uint256.sub mf bf))).val + (EVM.Uint256.add lB (EVM.Uint256.sub bp bf)).val = nav.val := by
  have h1 := w_lt lA; have h2 := w_lt lB; have h3 := w_lt nav
  obtain ⟨k1, hk1, e1⟩ := w_add lA lB
  obtain ⟨k2, hk2, e2⟩ := w_sub nav (EVM.Uint256.add lA lB)
  obtain ⟨k3, hk3, e3⟩ := w_add (EVM.Uint256.sub nav (EVM.Uint256.add lA lB)) mf
  obtain ⟨k4, hk4, e4⟩ := w_sub (EVM.Uint256.add (EVM.Uint256.sub nav (EVM.Uint256.add lA lB)) mf) bp
  obtain ⟨k5, hk5, e5⟩ := w_sub mf bf
  obtain ⟨k6, hk6, e6⟩ := w_sub (EVM.Uint256.sub
        (EVM.Uint256.add (EVM.Uint256.sub nav (EVM.Uint256.add lA lB)) mf) bp) (EVM.Uint256.sub mf bf)
  obtain ⟨k7, hk7, e7⟩ := w_add lA (EVM.Uint256.sub (EVM.Uint256.sub
        (EVM.Uint256.add (EVM.Uint256.sub nav (EVM.Uint256.add lA lB)) mf) bp) (EVM.Uint256.sub mf bf))
  obtain ⟨k8, hk8, e8⟩ := w_sub bp bf
  obtain ⟨k9, hk9, e9⟩ := w_add lB (EVM.Uint256.sub bp bf)
  generalize (EVM.Uint256.add lA (EVM.Uint256.sub (EVM.Uint256.sub
        (EVM.Uint256.add (EVM.Uint256.sub nav (EVM.Uint256.add lA lB)) mf) bp)
        (EVM.Uint256.sub mf bf))).val = A at *
  generalize (EVM.Uint256.add lB (EVM.Uint256.sub bp bf)).val = B at *
  generalize (EVM.Uint256.sub (EVM.Uint256.sub
        (EVM.Uint256.add (EVM.Uint256.sub nav (EVM.Uint256.add lA lB)) mf) bp)
        (EVM.Uint256.sub mf bf)).val = x6 at *
  generalize (EVM.Uint256.sub (EVM.Uint256.add (EVM.Uint256.sub nav (EVM.Uint256.add lA lB)) mf) bp).val = x4 at *
  generalize (EVM.Uint256.add (EVM.Uint256.sub nav (EVM.Uint256.add lA lB)) mf).val = x3 at *
  generalize (EVM.Uint256.sub nav (EVM.Uint256.add lA lB)).val = x2 at *
  generalize (EVM.Uint256.add lA lB).val = x1 at *
  generalize (EVM.Uint256.sub mf bf).val = x5 at *
  generalize (EVM.Uint256.sub bp bf).val = x8 at *
  omega


/-- `BackingInv` transported along `Pending.backingFrame` (copy of
`BackingShardDeploy.backingInv_of_frame`, kept local to avoid that import). -/
theorem backingInv_of_frame {s t : ContractState} (hR : Pending.backingFrame.R s t)
    (hb : BackingDefs.BackingInv s) : BackingDefs.BackingInv t := by
  obtain ⟨hthis, haa, hbb, huf, hpm, hsb, hsa, hsbb, hfr, how⟩ := hR
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hpm, huf]; exact hb.fees_le
  · rw [haa, hbb, huf, hpm, hsb]; exact hb.backing
  · intro hz; rw [haa]; exact hb.navAA_zero (hsa ▸ hz)
  · intro hz; rw [hbb]; exact hb.navBB_zero (hsbb ▸ hz)
  · rw [hfr, hthis]; exact hb.feeReceiver_ne
  · rw [how, hthis]; exact hb.owner_ne


/-! ### Gen-2 Backing B6 obligations (`stopEpoch` and `stopEpochWithDuration`) -/

theorem stopEpoch_internal_backing {ctx : Contracts.ExecutableCallContext}
    {apr interest loss : Uint256} {s t : ContractState}
    (hD : Invariant.DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (Invariant.strategyOf s) (Invariant.tokenOf s))
    (hb : BackingDefs.BackingInv s)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr interest loss s = .success () t) :
    BackingDefs.BackingInv t ∧
      (t.readSlot IdleCDOEpochVariant.defaulted.slot = 0 →
        BackingStopSteps.StopW (Invariant.strategyOf s) (Invariant.tokenOf s)
          (Invariant.aaOf s) (Invariant.bbOf s) t) :=
  BackingStopWalk.stopEpoch_internal_backing hD href hb h

theorem backingStop_ne : BackingShardStop.BackingStopNe :=
  BackingStopWalk.backingStop_ne

theorem backingStop_proved : Pending.BackingStop :=
  BackingShardStop.backingStop_of_ne backingStop_ne

end ParetoCreditVault.Audit.Verity.Source.BackingShardStopEpochProof
