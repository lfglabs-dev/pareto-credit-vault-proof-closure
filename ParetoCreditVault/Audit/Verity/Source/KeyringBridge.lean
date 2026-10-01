import ParetoCreditVault.Audit.Verity.Source.KeyringDeposit
import ParetoCreditVault.Audit.Verity.Source.KeyringEpochDeposit
import ParetoCreditVault.Audit.Verity.Source.KeyringRequest
import ParetoCreditVault.Audit.Verity.Source.Steps.Projections

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

namespace ParetoCreditVault.Audit.Verity.Source.KeyringBridge
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Strategy Steps

/-! Accounting-summary bridge: successful oracle-aware entries satisfy the legacy
post-state specification on the original state. Journal and returndata are
abstracted by `Jrnl`; no keyring-zero hypothesis is needed. -/

theorem epochDeposit_success (base : Contracts.ExecutableCallContext)
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts) {strat tok aa bb tr : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (htr : s.thisAddress ≠ tr)
    (h : Cdo.IdleCDOEpochVariantKeyring._deposit (Keyring.context base allowed fails) amount tr s = .success v t) :
    s.readSlot pausedSlot = 0 ∧ v = epochDepositReturn s strat tok tr amount ∧
      Jrnl (epochDepositState s strat tok tr amount) t :=
  (Keyring.epochDeposit_success base allowed fails href hw htr h).2

theorem epochDepositAA_success (base : Contracts.ExecutableCallContext)
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts) {strat tok aa bb : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : Cdo.IdleCDOEpochVariantKeyring.depositAA (Keyring.context base allowed fails) amount s = .success v t) :
    s.readSlot pausedSlot = 0 ∧ v = epochDepositReturn s strat tok aa amount ∧
      Jrnl (epochDepositState s strat tok aa amount) t :=
  (Keyring.epochDepositAA_success base allowed fails href hw h).2

theorem epochDepositBB_success (base : Contracts.ExecutableCallContext)
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts) {strat tok aa bb : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : Cdo.IdleCDOEpochVariantKeyring.depositBB (Keyring.context base allowed fails) amount s = .success v t) :
    s.readSlot IdleCDOEpochVariant.isBBDepositEnabled.slot ≠ 0 ∧ s.readSlot pausedSlot = 0 ∧
      v = epochDepositReturn s strat tok bb amount ∧ Jrnl (epochDepositState s strat tok bb amount) t :=
  (Keyring.epochDepositBB_success base allowed fails href hw h).2

theorem depositDuringEpoch_success (base : Contracts.ExecutableCallContext)
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts) {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : Cdo.IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context base allowed fails) amount tr s = .success v t) :
    (tr = aa ∨ tr = bb) ∧ ddGateBad s tr = false ∧ (amount ≠ 0 → supplyAt s tr ≠ 0) ∧
    v = ddReturn s strat tok tr amount ∧ Jrnl (ddState s strat tok tr amount) t :=
  (Keyring.depositDuringEpoch_success base allowed fails href hw h).2

theorem cdo_requestWithdraw_success (base : Contracts.ExecutableCallContext)
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts) {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : Cdo.IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context base allowed fails) amount tr s = .success v t) :
    (tr = aa ∨ tr = bb) ∧ withdrawAllowed s tr ∧
    v = requestWithdrawReturn s strat tok tr amount ∧
    Jrnl (requestWithdrawState s strat tok tr amount) t ∧
    (¬ instantTaken (epochPrelude s strat tok) strat →
      reqAdjustmentChecked (epochPrelude s strat tok) strat
        (reqUnderlyings (epochPrelude s strat tok) tr amount) tr) :=
  (Keyring.cdo_requestWithdraw_success base allowed fails href hw h).2

/-- A summary consumer may observe the return and every persistent state field.
Its result must be stable under the journal abstraction used by both families. -/
def SummaryConsumer (P : Uint256 → ContractState → Prop) : Prop :=
  ∀ v X t, Jrnl X t → P v X → P v t

theorem epochDepositAA_transfer (base : Contracts.ExecutableCallContext)
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb tr : Address} {amount v : Uint256} {s t : ContractState}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.depositAA (Keyring.context base allowed fails) amount s = .success v t)
    (P : Uint256 → ContractState → Prop) (hc : SummaryConsumer P)
    (hp : P (epochDepositReturn s strat tok aa amount) (epochDepositState s strat tok aa amount)) : P v t := by
  have hs := (epochDepositAA_success base allowed fails href hw h).2
  obtain ⟨hv, hj⟩ := hs
  exact hc v _ t hj (hv.symm ▸ hp)

theorem epochDepositBB_transfer (base : Contracts.ExecutableCallContext)
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb tr : Address} {amount v : Uint256} {s t : ContractState}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.depositBB (Keyring.context base allowed fails) amount s = .success v t)
    (P : Uint256 → ContractState → Prop) (hc : SummaryConsumer P)
    (hp : P (epochDepositReturn s strat tok bb amount) (epochDepositState s strat tok bb amount)) : P v t := by
  have hs := (epochDepositBB_success base allowed fails href hw h).2.2
  obtain ⟨hv, hj⟩ := hs
  exact hc v _ t hj (hv.symm ▸ hp)

theorem depositDuringEpoch_transfer (base : Contracts.ExecutableCallContext)
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb tr : Address} {amount v : Uint256} {s t : ContractState}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context base allowed fails) amount tr s = .success v t)
    (P : Uint256 → ContractState → Prop) (hc : SummaryConsumer P)
    (hp : P (ddReturn s strat tok tr amount) (ddState s strat tok tr amount)) : P v t := by
  have hs := (depositDuringEpoch_success base allowed fails href hw h).2.2.2
  obtain ⟨hv, hj⟩ := hs
  exact hc v _ t hj (hv.symm ▸ hp)

theorem cdo_requestWithdraw_transfer (base : Contracts.ExecutableCallContext)
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb tr : Address} {amount v : Uint256} {s t : ContractState}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context base allowed fails) amount tr s = .success v t)
    (P : Uint256 → ContractState → Prop) (hc : SummaryConsumer P)
    (hp : P (requestWithdrawReturn s strat tok tr amount) (requestWithdrawState s strat tok tr amount)) : P v t := by
  have hs := (cdo_requestWithdraw_success base allowed fails href hw h).2.2
  obtain ⟨hv, hj⟩ := hs
  exact hc v _ t hj.1 (hv.symm ▸ hp)

theorem depositAA_transfer (base : Contracts.ExecutableCallContext)
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount v : Uint256} {s t : ContractState}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOCreditVault.depositAA (Keyring.context base allowed fails) amount s = .success v t)
    (P : Uint256 → ContractState → Prop) (hc : SummaryConsumer P)
    (hp : P (depositReturn s strat tok aa amount) (depositState s strat tok aa amount)) : P v t := by
  obtain ⟨hv, hj⟩ := (Steps.depositAA_success (Keyring.context_refines href allowed fails) hw h)
  exact hc v _ t hj (hv.symm ▸ hp)

theorem depositBB_transfer (base : Contracts.ExecutableCallContext)
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount v : Uint256} {s t : ContractState}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOCreditVault.depositBB (Keyring.context base allowed fails) amount s = .success v t)
    (P : Uint256 → ContractState → Prop) (hc : SummaryConsumer P)
    (hp : P (depositReturn s strat tok bb amount) (depositState s strat tok bb amount)) : P v t := by
  obtain ⟨hv, hj⟩ := (Steps.depositBB_success (Keyring.context_refines href allowed fails) hw h).2
  exact hc v _ t hj (hv.symm ▸ hp)


end ParetoCreditVault.Audit.Verity.Source.KeyringBridge
