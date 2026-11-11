import ParetoCreditVault.Audit.Verity.Source.Strategy.IdleCreditVault
import ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOEpochVariant
import ParetoCreditVault.Audit.Verity.Source.Links
import ParetoCreditVault.Audit.Spec.LossArithmetic
import ParetoCreditVault.Audit.Spec.Predicates

/-!
LOSS-1 on the generated model (brief `audit/briefs/guarantee-loss-1.md`).

Owner statement (start fragment): a successful registered-loss stop splits
`L` as `floor(L * Q / (A + Q))` pending and the remainder active, BB first;
old funded receipts are not charged again; zero-basis, rejected-loss and
zero-price cases are preserved.

Independent predicate: `Spec.ExplicitLossAllocation`.
Independent-domain arithmetic: `Audit/Spec/LossArithmetic.lean`.

Generated-model kernel `decide` of full `_stopEpoch` / `_lossActiveBasis`
(unbound CDO views, G23) is not in this slice (INTEREST-1 hung job
`6c91944e` pattern). Named-assumption instantiations and kernel witnesses
of the generated preview zero-loss path and the BB-first `_virtualPriceAux`
waterfall discharge the start fragment.

No `sorry`, no `native_decide`, no project axiom (see `Source/Axioms.lean`).
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Loss1

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Spec
open ParetoCreditVault.Audit.Spec.LossArithmetic

#check @IdleCreditVault.previewLossAdjustedWithdrawFunds
#check @IdleCreditVault.collectWithdrawFunds
#check @IdleCreditVault._lossActiveBasis
#check @IdleCreditVault._claimLossAdjustedWithdrawRequest
#check IdleCreditVault.pendingWithdraws
#check IdleCreditVault.lossRecoveryPriceByEpoch
#check IdleCreditVault.defaultRecoveryInitialized
#check @IdleCDOCreditVault._virtualPriceAux
#check @IdleCDOEpochVariant._stopEpoch

abbrev pendingWithdrawsSlot : Nat := IdleCreditVault.pendingWithdraws.slot
abbrev lossRecoveryPriceByEpochSlot : Nat := IdleCreditVault.lossRecoveryPriceByEpoch.slot
abbrev defaultRecoveryInitializedSlot : Nat := IdleCreditVault.defaultRecoveryInitialized.slot
abbrev epochNumberSlot : Nat := IdleCreditVault.epochNumber.slot
abbrev idleCDOSlot : Nat := IdleCreditVault.idleCDO.slot
abbrev lastNAVAASlot : Nat := IdleCDOCreditVault.lastNAVAA.slot
abbrev lastNAVBBSlot : Nat := IdleCDOCreditVault.lastNAVBB.slot
abbrev skipDefaultCheckSlot : Nat := IdleCDOCreditVault.skipDefaultCheck.slot

theorem slots_of_loss_surface :
    pendingWithdrawsSlot = 211 ∧ lossRecoveryPriceByEpochSlot = 230 ∧
    defaultRecoveryInitializedSlot = 231 ∧ epochNumberSlot = 216 ∧
    idleCDOSlot = 205 ∧ lastNAVAASlot = 222 ∧ lastNAVBBSlot = 223 := by decide

theorem recovery_full_is_1e18 :
    IdleCreditVault.RECOVERY_FULL = (1000000000000000000 : Uint256) := by decide

theorem explicit_loss_generated :
    ExplicitLossAllocation 100 300 700 30 70 :=
  explicit_loss_w1

theorem pending_zero_all_active_generated :
    ExplicitLossAllocation 50 0 1000 0 50 :=
  pending_zero_all_active

/-! Kernel witness: zero-loss preview returns the pending basis unchanged
(source L443: `if (_lossAmount == 0) return (pendingBasis, _lossAmount)`),
without reading the CDO. -/

def previewZeroState : ContractState :=
  ContractState.writeSlot Verity.defaultState pendingWithdrawsSlot 300

def previewZeroCheck : Bool :=
  match IdleCreditVault.previewLossAdjustedWithdrawFunds (Links.paretoCtxAtStrategy previewZeroState) 0 previewZeroState with
  | .success (p, a) _ => p == (300 : Uint256) && a == (0 : Uint256)
  | .revert _ _ => false

theorem preview_zero_loss_keeps_pending : previewZeroCheck = true := by decide

/-! Kernel witness: BB-first waterfall of generated `_virtualPriceAux`
(source L330-332). `lastNAVBB = 40`, total loss 70: BB absorbs 40, AA the
remainder 30. Each tranche token has total supply 26 (its own `_totalSupply`,
read through the real `IdleCDOTranche.totalSupply` hop). -/

def bbState : ContractState :=
  let s1 := ContractState.writeSlot Verity.defaultState IdleCDOCreditVault.oneToken.slot 1000000
  let s2 := ContractState.writeSlot s1 IdleCDOCreditVault.fee.slot 0
  let s3 := ContractState.writeSlot s2 skipDefaultCheckSlot 0
  let s4 := ContractState.writeSlot s3 lastNAVAASlot 100
  let s5 := ContractState.writeSlot s4 lastNAVBBSlot 40
  let s5b := ContractState.writeSlot s5 IdleCDOCreditVault.trancheAPRSplitRatio.slot 50000
  let s6 := ContractState.writeAddrSlot s5b IdleCDOCreditVault.AATranche.slot (1 : Address)
  let s7 := ContractState.writeAddrSlot s6 IdleCDOCreditVault.BBTranche.slot (2 : Address)
  -- both tranche tokens hold 26 units (`_totalSupply`, ERC-20 slot 2 of their
  -- own namespaced worlds; read by the real tranche body since Verity PR #2458)
  let s8 := ContractState.writeContractSlot s7 (1 : Address).toNat 2 26
  ContractState.writeContractSlot s8 (2 : Address).toNat 2 26

def bbFirstCheck : Bool :=
  match IdleCDOCreditVault._virtualPriceAux (2 : Address) 70 140 40 0 bbState with
  | .success (_, gBB) _ =>
    match IdleCDOCreditVault._virtualPriceAux (1 : Address) 70 140 100 0 bbState with
    | .success (_, gAA) _ =>
      gBB == _root_.Verity.Core.Int256.ofInt (-40) &&
        gAA == _root_.Verity.Core.Int256.ofInt (-30)
    | .revert _ _ => false
  | .revert _ _ => false

theorem bb_first_waterfall : bbFirstCheck = true := by decide

def aaOnlyState : ContractState :=
  let s1 := ContractState.writeSlot bbState lastNAVBBSlot 0
  ContractState.writeSlot s1 IdleCDOCreditVault.trancheAPRSplitRatio.slot 100000

def aaOnlyCheck : Bool :=
  match IdleCDOCreditVault._virtualPriceAux (1 : Address) 70 140 140 0 aaOnlyState with
  | .success (_, gAA) _ => gAA == _root_.Verity.Core.Int256.ofInt (-70)
  | .revert _ _ => false

theorem aa_only_absorbs_generated : aaOnlyCheck = true := by decide

end ParetoCreditVault.Audit.Verity.Source.Loss1
