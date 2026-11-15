import ParetoCreditVault.Audit.Verity.Source.G2Loss
import ParetoCreditVault.Audit.Verity.Source.InvariantLossStopFull

/-! The non-default cash registered-loss variant, under A-INV-FACTS.
A-M3b2-9 is an explicit generated borrower-pull premise;
public success alone also includes the default catch, which does not burn.
No unconditional natural-number BB debit is inferred from repricing. -/
namespace ParetoCreditVault.Audit.Verity.Source.G2LossFrames
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.InvInterface
open ParetoCreditVault.Audit.Verity.Source.Invariant
open ParetoCreditVault.Audit.Verity.Source.Loss1Full
open Cdo Strategy Steps StepsCdo

/-- Exact post-burn NAV and prices from the generated accounting summary. -/
def CashRepriced (s t : ContractState) (apr loss : Uint256) : Prop :=
  let strat := strategyOf s
  let tok := tokenOf s
  let burned := cashRepricingInput s strat tok apr loss
  t.readSlot IdleCDOEpochVariant.lastNAVAA.slot = uaNewNavAA burned strat tok ∧
  t.readSlot IdleCDOEpochVariant.lastNAVBB.slot = uaNewNavBB burned strat tok ∧
  t.readSlot IdleCDOEpochVariant.priceAA.slot =
    (if uaShutdown burned strat tok && uaNav burned strat tok == 0 then 0 else (uaAA burned strat tok).1) ∧
  t.readSlot IdleCDOEpochVariant.priceBB.slot = (uaBB burned strat tok).1

/-- Zero override/zero APR0, successful borrower pull: complete generated
cash stop preserves every receipt word and reprices after the actual burn.
The pull premise is the merged source-derived selector for the try-success
continuation, universally over harmless journal changes. -/
theorem cash_receipts_repricing (s : ContractState) (hi : InvFacts s)
    {ctx : Contracts.ExecutableCallContext} {apr loss : Uint256} {t : ContractState}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hprincipal : s.storageWords (.contractSlot (strategyOf s).toNat
      IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hcash : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hpull : StopLossCashPullReady ctx s (strategyOf s) (tokenOf s) loss)
    (hactive : (stopLossPreviewValue (stopLossCashPrefixState s (strategyOf s) (tokenOf s))
      (strategyOf s) (tokenOf s) loss).2 ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :
    (∀ n keys offset, t.storageWords (.scoped (strategyOf s).toNat (.mapChain n keys offset)) =
      s.storageWords (.scoped (strategyOf s).toNat (.mapChain n keys offset))) ∧
    CashRepriced s t apr loss ∧ LossPriceEpochs t := by
  have hI := deployment_stopInv hi.deployment
  have hUT : strategyOf s ≠ stratTok s (strategyOf s) IdleCreditVault.underlyingToken.slot := by
    change strategyOf s ≠ wordToAddress (s.storageWords (.scoped (strategyOf s).toNat (.addr 204)))
    rw [hi.deployment.cdo.strat_tok]
    exact hi.deployment.cdo.strat_ne_tok
  have hL : loss ≠ 0 := by
    intro h0
    subst h0
    apply hactive
    simp [stopLossPreviewValue, lossPreviewValue]
  exact ⟨fun n keys offset => cash_receipts href hI hi.deployment.cdo.stratTok_eq
    hi.deployment.cdo.strat_cdo hUT hprincipal hcash hL hpull n keys offset h,
    cash_repricing href hI hi.deployment.cdo.stratTok_eq hi.deployment.cdo.strat_cdo
      hUT hprincipal hcash hpull hactive h,
    full_stopEpoch_preserves_LossPriceEpochs ctx apr 0 loss hi.deployment hi.loss_price_epochs href h⟩

/-- Public duration stops preserve the source-derived completed-epoch
classification, including nonzero APR0, override and default catch branches. -/
theorem public_loss_price_epochs (s : ContractState) (hi : InvFacts s)
    {ctx : Contracts.ExecutableCallContext} {apr interest duration loss : Uint256} {t : ContractState}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success () t) :
    LossPriceEpochs t :=
  stopEpochWithDuration_preserves_LossPriceEpochs ctx apr interest duration loss
    hi.deployment hi.loss_price_epochs href h

end ParetoCreditVault.Audit.Verity.Source.G2LossFrames
