import ParetoCreditVault.Audit.Verity.Source.InvLedger
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochPublicTrace

/-!
# `InvFacts_step` skeleton (INV-1 adoption)

INV-1's internal invariant is `LedgerInv s := InvFacts s ∧
NoFutureNormalReceipts s` (controller decision; field 22 unchanged).

One obligation per `EpochPublicStep` constructor; the docstring names the
INV-1 track that supplies it (I-a stop, I-b requests/claims, I-c finalize,
I-d ledger/frames/deposits). `InvFacts_step` is proved from the obligations;
at adoption each field is filled by the track's preservation theorem, which
discharges A-INV-FACTS together with `InvFactsDeploy.run_InvFacts`.
-/

namespace ParetoCreditVault.Audit.Verity.Source.InvLedger
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Invariant
open ParetoCreditVault.Audit.Verity.Source.InvInterface
open Cdo Strategy Steps

/-- INV-1 internal invariant (track I-d view). -/
def LedgerInv (s : ContractState) : Prop := InvFacts s ∧ NoFutureNormalReceipts s

theorem LedgerInv.facts {s : ContractState} (h : LedgerInv s) : InvFacts s := h.1

structure InvFactsStepObligations : Prop where
  /-- I-d (setters/scalar frames). -/
  scalar : ∀ {s t} (e : EpochScalarEntry) (v : e.resultType) (policy : e.EpisodeScope) (success : e.body s = .success v t),
    LedgerInv s → LedgerInv t
  /-- I-d (controls; ledger part: InvLedger.controlFrame_preserves_PendingLedger). -/
  control : ∀ {s t} (e : EpochControlEntry) (success : e.body s = .success () t),
    LedgerInv s → LedgerInv t
  /-- I-d (startEpoch frame). -/
  start : ∀ {s t} (ctx : Contracts.ExecutableCallContext) (success : IdleCDOEpochVariant.startEpoch ctx s = .success () t),
    LedgerInv s → LedgerInv t
  /-- I-a (stopEpoch full ClosureInvD + boundary ledger; bucket proviso via normalReceipt_zero_of_noFuture). -/
  stop : ∀ {s t} (ctx : Contracts.ExecutableCallContext) (apr interest : Uint256) (success : IdleCDOEpochVariant.stopEpoch ctx apr interest s = .success () t),
    LedgerInv s → LedgerInv t
  /-- I-a (stopEpochWithDuration, same boundary). -/
  duration : ∀ {s t} (ctx : Contracts.ExecutableCallContext) (apr interest duration loss : Uint256) (success : IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success () t),
    LedgerInv s → LedgerInv t
  /-- I-d (getInstantWithdrawFunds frame; 211 untouched). -/
  instant : ∀ {s t} (ctx : Contracts.ExecutableCallContext) (success : IdleCDOEpochVariant.getInstantWithdrawFunds ctx s = .success () t),
    LedgerInv s → LedgerInv t
  /-- I-c (finalizeDefault; ledger vacuous after default). -/
  finalize : ∀ {s t} (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (source : Address) (refines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (success : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success () t),
    LedgerInv s → LedgerInv t
  /-- I-c/I-d (writeOffDeposit). -/
  writeOff : ∀ {s t} (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (tr : Address) (refines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (success : IdleCDOEpochVariant.writeOffDeposit ctx amount tr s = .success () t),
    LedgerInv s → LedgerInv t
  /-- I-d (borrower transfer frame). -/
  getFunds : ∀ {s t} (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (success : IdleCDOEpochVariant.getFundsFromBorrower ctx amount s = .success () t),
    LedgerInv s → LedgerInv t
  /-- I-d (borrower transfer frame). -/
  sendFunds : ∀ {s t} (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (success : IdleCDOEpochVariant.sendFundsToBorrower ctx amount s = .success () t),
    LedgerInv s → LedgerInv t
  /-- I-d (updateAccounting frame). -/
  accounting : ∀ {s t} (ctx : Contracts.ExecutableCallContext) (success : IdleCDOEpochVariant.updateAccounting ctx s = .success () t),
    LedgerInv s → LedgerInv t
  /-- I-b (CDO normal claims). -/
  claim : ∀ {s t} (ctx : Contracts.ExecutableCallContext) (success : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success () t),
    LedgerInv s → LedgerInv t
  /-- I-b (instant claims frame on 211). -/
  instantClaim : ∀ {s t} (ctx : Contracts.ExecutableCallContext) (success : IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success () t),
    LedgerInv s → LedgerInv t
  /-- I-d (keyring deposits). -/
  aa : ∀ {s t} (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts) (amount : Uint256) (v : Uint256) (refines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (success : IdleCDOEpochVariantKeyring.depositAA (Keyring.context ctx allowed fails) amount s = .success v t),
    LedgerInv s → LedgerInv t
  /-- I-d (keyring deposits). -/
  bb : ∀ {s t} (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts) (amount : Uint256) (v : Uint256) (refines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (success : IdleCDOEpochVariantKeyring.depositBB (Keyring.context ctx allowed fails) amount s = .success v t),
    LedgerInv s → LedgerInv t
  /-- I-d (keyring deposits). -/
  during : ∀ {s t} (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts) (amount : Uint256) (tr : Address) (v : Uint256) (refines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (success : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t),
    LedgerInv s → LedgerInv t
  /-- I-b (CDO requestWithdraw; ledger via InvLedger.pendingLedger_of_delta). -/
  request : ∀ {s t} (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts) (amount : Uint256) (tr : Address) (v : Uint256) (refines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (success : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t),
    LedgerInv s → LedgerInv t
  /-- I-d (historical deposit lifts). -/
  legacyAA : ∀ {s t} (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (v : Uint256) (refines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (success : IdleCDOEpochVariant.depositAA ctx amount s = .success v t),
    LedgerInv s → LedgerInv t
  /-- I-d (historical deposit lifts). -/
  legacyBB : ∀ {s t} (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (v : Uint256) (refines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (success : IdleCDOEpochVariant.depositBB ctx amount s = .success v t),
    LedgerInv s → LedgerInv t
  /-- I-d (historical deposit lifts). -/
  legacyDuring : ∀ {s t} (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (tr : Address) (v : Uint256) (refines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (success : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t),
    LedgerInv s → LedgerInv t
  /-- I-b (CDO requestWithdraw, legacy context). -/
  legacyRequest : ∀ {s t} (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (tr : Address) (v : Uint256) (refines : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (success : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t),
    LedgerInv s → LedgerInv t
  /-- I-b/I-d (strategy financial entries: mint/burn/deposit/collect). -/
  strategyFinancial : ∀ {s q} (e : StrategyEpochEntry) (caller : Address) (v : e.resultType) (success : e.body (strategyEntryState s caller) = .success v q),
    LedgerInv s → LedgerInv (s.exitHop q s.thisAddress (strategyOf s))
  /-- I-d (strategy setters). -/
  strategyScalar : ∀ {s q} (e : StrategyScalarEntry) (caller : Address) (v : e.resultType) (policy : e.EpisodeScope) (success : e.body (strategyEntryState s caller) = .success v q),
    LedgerInv s → LedgerInv (s.exitHop q s.thisAddress (strategyOf s))
  /-- I-b (strategy requestWithdraw/requestInstantWithdraw; ledger via pendingLedger_of_delta). -/
  strategyRequest : ∀ {s q} (e : StrategyRequestEntry) (caller : Address) (v : e.resultType) (success : e.body (strategyEntryState s caller) = .success v q),
    LedgerInv s → LedgerInv (s.exitHop q s.thisAddress (strategyOf s))
  /-- I-d (view frame). -/
  strategySupply : ∀ {s q} (caller : Address) (v : Uint256) (success : IdleCreditVault.totalSupply (strategyEntryState s caller) = .success v q),
    LedgerInv s → LedgerInv (s.exitHop q s.thisAddress (strategyOf s))
  /-- I-d (tranche entries). -/
  tranche : ∀ {s q} (e : TrancheEpochEntry) (caller tr : Address) (v : e.resultType) (target : tr = aaOf s ∨ tr = bbOf s) (success : e.body (trancheEntryState s tr caller) = .success v q),
    LedgerInv s → LedgerInv (s.exitHop q s.thisAddress tr)

theorem InvFacts_step (obl : InvFactsStepObligations) {s t : ContractState}
    (hi : LedgerInv s) (step : EpochPublicStep s t) : LedgerInv t := by
  cases step with
  | scalar a0 a1 a2 a3 => exact obl.scalar a0 a1 a2 a3 hi
  | control a0 a1 => exact obl.control a0 a1 hi
  | start a0 a1 => exact obl.start a0 a1 hi
  | stop a0 a1 a2 a3 => exact obl.stop a0 a1 a2 a3 hi
  | duration a0 a1 a2 a3 a4 a5 => exact obl.duration a0 a1 a2 a3 a4 a5 hi
  | instant a0 a1 => exact obl.instant a0 a1 hi
  | finalize a0 a1 a2 a3 a4 => exact obl.finalize a0 a1 a2 a3 a4 hi
  | writeOff a0 a1 a2 a3 a4 => exact obl.writeOff a0 a1 a2 a3 a4 hi
  | getFunds a0 a1 a2 => exact obl.getFunds a0 a1 a2 hi
  | sendFunds a0 a1 a2 => exact obl.sendFunds a0 a1 a2 hi
  | accounting a0 a1 => exact obl.accounting a0 a1 hi
  | claim a0 a1 => exact obl.claim a0 a1 hi
  | instantClaim a0 a1 => exact obl.instantClaim a0 a1 hi
  | aa a0 a1 a2 a3 a4 a5 a6 => exact obl.aa a0 a1 a2 a3 a4 a5 a6 hi
  | bb a0 a1 a2 a3 a4 a5 a6 => exact obl.bb a0 a1 a2 a3 a4 a5 a6 hi
  | during a0 a1 a2 a3 a4 a5 a6 a7 => exact obl.during a0 a1 a2 a3 a4 a5 a6 a7 hi
  | request a0 a1 a2 a3 a4 a5 a6 a7 => exact obl.request a0 a1 a2 a3 a4 a5 a6 a7 hi
  | legacyAA a0 a1 a2 a3 a4 => exact obl.legacyAA a0 a1 a2 a3 a4 hi
  | legacyBB a0 a1 a2 a3 a4 => exact obl.legacyBB a0 a1 a2 a3 a4 hi
  | legacyDuring a0 a1 a2 a3 a4 a5 => exact obl.legacyDuring a0 a1 a2 a3 a4 a5 hi
  | legacyRequest a0 a1 a2 a3 a4 a5 => exact obl.legacyRequest a0 a1 a2 a3 a4 a5 hi
  | strategyFinancial a0 a1 a2 a3 => exact obl.strategyFinancial a0 a1 a2 a3 hi
  | strategyScalar a0 a1 a2 a3 a4 => exact obl.strategyScalar a0 a1 a2 a3 a4 hi
  | strategyRequest a0 a1 a2 a3 => exact obl.strategyRequest a0 a1 a2 a3 hi
  | strategySupply a0 a1 a2 => exact obl.strategySupply a0 a1 a2 hi
  | tranche a0 a1 a2 a3 a4 a5 => exact obl.tranche a0 a1 a2 a3 a4 a5 hi

/-- `InvFacts` along any public step from a `LedgerInv` state. -/
theorem InvFacts_step_facts (obl : InvFactsStepObligations) {s t : ContractState}
    (hi : LedgerInv s) (step : EpochPublicStep s t) : InvFacts t :=
  (InvFacts_step obl hi step).1

end ParetoCreditVault.Audit.Verity.Source.InvLedger
