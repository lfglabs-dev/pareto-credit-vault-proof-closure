import ParetoCreditVault.Audit.Spec.Predicates

/-!
LOSS-1 arithmetic on the independent domain (`Nat`, source units of
`Audit/Spec/Units`). Pinned source: IdleCreditVault.sol L440-460
`previewLossAdjustedWithdrawFunds` (`pendingLoss = L * Q / (A + Q)`,
`activeLoss = L - pendingLoss`) and IdleCDOCreditVault.sol L330-332
(BB-first waterfall: junior NAV absorbs the active loss first).
`collectWithdrawFunds` L417 stores
`lossRecoveryPrice = funded * 1e18 / pendingBasis` and reverts if that
word is 0.

This module imports only `Audit/Spec/Predicates`. No theorem here claims
LOSS-1 of any implementation. Kernel `decide` / `rfl` on Nat equalities
only (APR0-1 `Apr0Arithmetic` pattern).
-/

namespace ParetoCreditVault.Audit.Spec.LossArithmetic
open ParetoCreditVault.Audit.Spec
open ParetoCreditVault.Audit.Spec.Units

def pendingLoss (loss pendingQ activeA : Nat) : Nat :=
  loss * pendingQ / (activeA + pendingQ)

def activeLoss (loss pendingQ activeA : Nat) : Nat :=
  loss - pendingLoss loss pendingQ activeA

def bbFirst (lastNAVBB activeL : Nat) : Nat :=
  min lastNAVBB activeL

def aaRemainder (lastNAVBB activeL : Nat) : Nat :=
  activeL - min lastNAVBB activeL

def recoveryPrice (funded pendingBasis : Nat) : Nat :=
  funded * recoveryFull / pendingBasis

theorem pending_split_w1 :
    pendingLoss 100 300 700 = 30 := by
  decide

theorem remainder_w1 :
    pendingLoss 100 300 700 + activeLoss 100 300 700 = 100 := by
  decide

theorem explicit_loss_w1 :
    ExplicitLossAllocation 100 300 700 30 70 :=
  ⟨Nat.succ_pos _, by decide, by decide⟩

theorem pending_zero_all_active :
    ExplicitLossAllocation 50 0 1000 0 50 :=
  ⟨Nat.succ_pos _, by decide, by decide⟩

theorem residue_floor :
    pendingLoss 10 1 2 = 3 ∧ activeLoss 10 1 2 = 7 := by
  decide

theorem bb_first_absorbed :
    bbFirst 40 30 = 30 ∧ aaRemainder 40 30 = 0 := by
  decide

theorem bb_first_overflow :
    bbFirst 40 70 = 40 ∧ aaRemainder 40 70 = 30 := by
  decide

theorem bb_aa_sum :
    bbFirst 40 70 + aaRemainder 40 70 = 70 := by
  decide

theorem recovery_price_w1 :
    recoveryPrice 270 300 = 900000000000000000 := by
  decide

theorem recovery_price_zero :
    recoveryPrice 0 300 = 0 := by
  decide

theorem aa_only_absorbs_all :
    bbFirst 0 70 = 0 ∧ aaRemainder 0 70 = 70 := by
  decide

end ParetoCreditVault.Audit.Spec.LossArithmetic
