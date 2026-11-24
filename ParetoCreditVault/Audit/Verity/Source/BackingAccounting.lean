import ParetoCreditVault.Audit.Verity.Source.BackingDefs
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

end ParetoCreditVault.Audit.Verity.Source.BackingAccounting
