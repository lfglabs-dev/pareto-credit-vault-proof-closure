import ParetoCreditVault.Audit.Verity.Source.Pending
import ParetoCreditVault.Audit.Verity.Source.InvariantWitnesses
import ParetoCreditVault.Audit.Verity.Source.Deployment
import ParetoCreditVault.Audit.Verity.Source.LinksInitialization

/-!
A-P2 CDO token backing: per-entry-point obligations for `BackingDefs.BackingInv`,
stated on the `Pending.FeeFloor*` pattern (one `Prop` per public entry point,
discharged by a `*_proved` theorem in a `BackingShard*` file).

Domain of every obligation: `DeploymentWiring s` (generated CDO/strategy/token
wiring) and `RefinesPareto ctx` (the pinned link environment). Base-plane
entry points carry `keyring = 0`; the keyring-gated plane is a second conjunct.

Operator-approved premises (SPEC-CHANGES §9). Each is exactly the hypothesis
violated by a kernel-checked counterexample to the unpremised statement, which
is kept below as `*Unpremised` and refuted in its `BackingShard*` file.

* `aa ≠ bb`: a field of `Steps.CdoWired` (`aa_ne_bb`), hence of
  `DeploymentWiring`. It excludes the aliased-tranche witnesses of B0/B5/B6.
* B2 deposit: `StratBalLeSupply s`, the CDO strategy-token balance is at most
  the strategy-token supply (`BackingShardDeposit.baseCE_not_premise`).
* B3 `requestWithdraw`: `RecoveryOpenOrInstant s`, default recovery not
  finalized (strategy slot 225 word zero, as the model's `getStorage
  defaultRecoveryFinalized` reads it) or `epochDuration = 0`.
* B3 requests and claims: `Invariant.CdoDoesNotRequestItself s` (`sender ≠ thisAddress`),
  implied by `InvFacts.cdo_no_receipts`.
* B7 `finalizeDefault`: `0 < supplyAA` (option (b)), implied by
  `G5Price.APNonempty` in `G5PriceDomain`. The former premise
  `0 < supplyAA ∨ 0 < supplyBB` is refuted by
  `BackingShardFinalize.backingFinalize_false`.
-/

namespace ParetoCreditVault.Audit.Verity.Source.Pending
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.Invariant
open BackingDefs

/-- B1 (`Deployment.run`): the generated deployment establishes `BackingInv`
in the CDO frame entered by the owner. -/
def BackingDeploy : Prop :=
  ∀ {cdo strategy token aa bb owner manager borrower fund : Address}
    {decimals apr limit split : Uint256} {name : String} {s t : ContractState} {v : Unit},
    Deployment.Fresh s → owner ≠ strategy → owner ≠ cdo → cdo ≠ strategy → cdo ≠ zeroAddress →
    Deployment.run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t →
    BackingInv (t.enterHop owner cdo)

/-- B2 premise: the CDO strategy-token balance is at most the strategy-token supply. -/
def StratBalLeSupply (s : ContractState) : Prop :=
  stratBalOf s ≤ (s.storageWords (.contractSlot
    (s.readAddrSlot IdleCDOCreditVault.strategyToken.slot).toNat 103)).val

/-- B3 `requestWithdraw` premise: default recovery not finalized, or a zero-duration epoch. -/
def RecoveryOpenOrInstant (s : ContractState) : Prop :=
  s.storageWords (.contractSlot (strategyOf s).toNat 225) = 0 ∨
    s.readSlot IdleCDOEpochVariant.epochDuration.slot = 0

/-- B2 as first stated, without `StratBalLeSupply` (refuted). -/
def BackingDepositUnpremised : Prop :=
  (∀ {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {s t : ContractState} {v : Uint256},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) →
    s.readAddrSlot keyringSlot = zeroAddress → BackingInv s →
    IdleCDOEpochVariant.depositAA ctx amount s = .success v t → BackingInv t) ∧
  (∀ {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {s t : ContractState} {v : Uint256},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) →
    s.readAddrSlot keyringSlot = zeroAddress → BackingInv s →
    IdleCDOEpochVariant.depositBB ctx amount s = .success v t → BackingInv t) ∧
  (∀ {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {tr : Address}
    {s t : ContractState} {v : Uint256},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) →
    s.readAddrSlot keyringSlot = zeroAddress → BackingInv s →
    IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t → BackingInv t) ∧
  (∀ {ctx : Contracts.ExecutableCallContext} {allowed : Keyring.Allowed} {fails : Keyring.Reverts}
    {amount : Uint256} {s t : ContractState} {v : Uint256},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) → BackingInv s →
    IdleCDOEpochVariantKeyring.depositAA (Keyring.context ctx allowed fails) amount s = .success v t →
    BackingInv t) ∧
  (∀ {ctx : Contracts.ExecutableCallContext} {allowed : Keyring.Allowed} {fails : Keyring.Reverts}
    {amount : Uint256} {s t : ContractState} {v : Uint256},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) → BackingInv s →
    IdleCDOEpochVariantKeyring.depositBB (Keyring.context ctx allowed fails) amount s = .success v t →
    BackingInv t) ∧
  (∀ {ctx : Contracts.ExecutableCallContext} {allowed : Keyring.Allowed} {fails : Keyring.Reverts}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) → BackingInv s →
    IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s =
      .success v t →
    BackingInv t)

/-- B2 (`depositAA` / `depositBB` / `depositDuringEpoch`, base and keyring planes),
under `StratBalLeSupply`. -/
def BackingDeposit : Prop :=
  (∀ {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {s t : ContractState} {v : Uint256},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) →
    s.readAddrSlot keyringSlot = zeroAddress → StratBalLeSupply s → BackingInv s →
    IdleCDOEpochVariant.depositAA ctx amount s = .success v t → BackingInv t) ∧
  (∀ {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {s t : ContractState} {v : Uint256},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) →
    s.readAddrSlot keyringSlot = zeroAddress → StratBalLeSupply s → BackingInv s →
    IdleCDOEpochVariant.depositBB ctx amount s = .success v t → BackingInv t) ∧
  (∀ {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {tr : Address}
    {s t : ContractState} {v : Uint256},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) →
    s.readAddrSlot keyringSlot = zeroAddress → StratBalLeSupply s → BackingInv s →
    IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t → BackingInv t) ∧
  (∀ {ctx : Contracts.ExecutableCallContext} {allowed : Keyring.Allowed} {fails : Keyring.Reverts}
    {amount : Uint256} {s t : ContractState} {v : Uint256},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) →
    StratBalLeSupply s → BackingInv s →
    IdleCDOEpochVariantKeyring.depositAA (Keyring.context ctx allowed fails) amount s = .success v t →
    BackingInv t) ∧
  (∀ {ctx : Contracts.ExecutableCallContext} {allowed : Keyring.Allowed} {fails : Keyring.Reverts}
    {amount : Uint256} {s t : ContractState} {v : Uint256},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) →
    StratBalLeSupply s → BackingInv s →
    IdleCDOEpochVariantKeyring.depositBB (Keyring.context ctx allowed fails) amount s = .success v t →
    BackingInv t) ∧
  (∀ {ctx : Contracts.ExecutableCallContext} {allowed : Keyring.Allowed} {fails : Keyring.Reverts}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) →
    StratBalLeSupply s → BackingInv s →
    IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s =
      .success v t →
    BackingInv t)

/-- B3 as first stated, without premises (refuted). -/
def BackingRequestUnpremised : Prop :=
  (∀ {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {tr : Address}
    {s t : ContractState} {v : Uint256},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) →
    s.readAddrSlot keyringSlot = zeroAddress → BackingInv s →
    IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t → BackingInv t) ∧
  (∀ {ctx : Contracts.ExecutableCallContext} {allowed : Keyring.Allowed} {fails : Keyring.Reverts}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) → BackingInv s →
    IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s =
      .success v t →
    BackingInv t) ∧
  (∀ {ctx : Contracts.ExecutableCallContext} {s t : ContractState},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) → BackingInv s →
    IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success () t → BackingInv t) ∧
  (∀ {ctx : Contracts.ExecutableCallContext} {s t : ContractState},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) → BackingInv s →
    IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success () t → BackingInv t)

/-- B3 (`requestWithdraw` base and keyring planes, `claimWithdrawRequest`,
`claimInstantWithdrawRequest`), under `RecoveryOpenOrInstant` ∧ `CdoDoesNotRequestItself`
(requests) and `CdoDoesNotRequestItself` (claims). -/
def BackingRequest : Prop :=
  (∀ {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {tr : Address}
    {s t : ContractState} {v : Uint256},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) →
    s.readAddrSlot keyringSlot = zeroAddress → RecoveryOpenOrInstant s → CdoDoesNotRequestItself s →
    BackingInv s →
    IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t → BackingInv t) ∧
  (∀ {ctx : Contracts.ExecutableCallContext} {allowed : Keyring.Allowed} {fails : Keyring.Reverts}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) → RecoveryOpenOrInstant s →
    CdoDoesNotRequestItself s → BackingInv s →
    IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s =
      .success v t →
    BackingInv t) ∧
  (∀ {ctx : Contracts.ExecutableCallContext} {s t : ContractState},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) →
    CdoDoesNotRequestItself s → BackingInv s →
    IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success () t → BackingInv t) ∧
  (∀ {ctx : Contracts.ExecutableCallContext} {s t : ContractState},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) →
    CdoDoesNotRequestItself s → BackingInv s →
    IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success () t → BackingInv t)

/-- B4 (`writeOffDeposit`). -/
def BackingWriteOff : Prop :=
  ∀ {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {tr : Address} {s t : ContractState},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) → BackingInv s →
    IdleCDOEpochVariant.writeOffDeposit ctx amount tr s = .success () t → BackingInv t

/-- B5 (`startEpoch`, including the caught borrower-default branch). -/
def BackingStart : Prop :=
  ∀ {ctx : Contracts.ExecutableCallContext} {s t : ContractState},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) → BackingInv s →
    IdleCDOEpochVariant.startEpoch ctx s = .success () t → BackingInv t

/-- B6 (`stopEpoch` / `stopEpochWithDuration`, with the `_stopEpoch`
performance-fee charge). -/
def BackingStop : Prop :=
  (∀ {ctx : Contracts.ExecutableCallContext} {apr interest : Uint256} {s t : ContractState},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) → BackingInv s →
    IdleCDOEpochVariant.stopEpoch ctx apr interest s = .success () t → BackingInv t) ∧
  (∀ {ctx : Contracts.ExecutableCallContext} {apr interest duration loss : Uint256}
    {s t : ContractState},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) → BackingInv s →
    IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success () t →
    BackingInv t)

/-- B7 as first stated, with the weaker nonempty-tranche premise (refuted). -/
def BackingFinalizeUnpremised : Prop :=
  ∀ {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {source : Address} {s t : ContractState},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) → BackingInv s →
    (0 < (Price1Proof.supplyOf s (aaOf s)).val ∨ 0 < (Price1Proof.supplyOf s (bbOf s)).val) →
    IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t → BackingInv t

/-- B7 (`finalizeDefault`) under the live-AA premise `0 < supplyAA`, option (b)
of SPEC-CHANGES §9 (implied by `G5Price.APNonempty`). -/
def BackingFinalize : Prop :=
  ∀ {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {source : Address} {s t : ContractState},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) → BackingInv s →
    0 < (Price1Proof.supplyOf s (aaOf s)).val →
    IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t → BackingInv t

/-- Every observation read by `BackingInv`. -/
def backingFrame : Frm where
  R := fun s t =>
    t.thisAddress = s.thisAddress ∧
    navAAOf t = navAAOf s ∧ navBBOf t = navBBOf s ∧
    unclaimedFeesOf t = unclaimedFeesOf s ∧ pendingMgmtFeesOf t = pendingMgmtFeesOf s ∧
    stratBalOf t = stratBalOf s ∧
    Price1Proof.supplyOf t (t.readAddrSlot IdleCDOCreditVault.AATranche.slot) =
      Price1Proof.supplyOf s (s.readAddrSlot IdleCDOCreditVault.AATranche.slot) ∧
    Price1Proof.supplyOf t (t.readAddrSlot IdleCDOCreditVault.BBTranche.slot) =
      Price1Proof.supplyOf s (s.readAddrSlot IdleCDOCreditVault.BBTranche.slot) ∧
    t.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot =
      s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot ∧
    t.readAddrSlot IdleCDOEpochVariant._owner.slot = s.readAddrSlot IdleCDOEpochVariant._owner.slot
  I := fun _ => True
  refl := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  trans := fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ =>
    ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7,
      b8.trans a8, b9.trans a9, b10.trans a10⟩

/-- B8 (remaining entry points): an entry point with a proved
`Hoare backingFrame` preserves `BackingInv`. -/
def BackingPreserve : Prop :=
  ∀ {α : Type} {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {value : α}
    (entry : Contracts.ExecutableCallContext → Contract α),
    Hoare backingFrame (entry ctx) → BackingInv s → entry ctx s = .success value t → BackingInv t

/-- All A-P2 backing obligations (B0 = `BackingAccounting`). -/
def BackingAll : Prop :=
  BackingAccounting ∧ BackingDeploy ∧ BackingDeposit ∧ BackingRequest ∧ BackingWriteOff ∧
    BackingStart ∧ BackingStop ∧ BackingFinalize ∧ BackingPreserve

/-- The approved B7 premise strengthens the unpremised one. -/
theorem backingFinalize_premise_of_apNonempty {s : ContractState}
    (h : 0 < (Price1Proof.supplyOf s (aaOf s)).val) :
    0 < (Price1Proof.supplyOf s (aaOf s)).val ∨ 0 < (Price1Proof.supplyOf s (bbOf s)).val :=
  Or.inl h

end ParetoCreditVault.Audit.Verity.Source.Pending
