import ParetoCreditVault.Audit.Spec.LossArithmetic
import ParetoCreditVault.Audit.Verity.Source.Loss1
import ParetoCreditVault.Audit.Verity.Source.G2Loss
import ParetoCreditVault.Audit.Verity.Source.G2LossFrames
import ParetoCreditVault.Audit.Verity.Source.G2LossLedger
import ParetoCreditVault.Audit.Verity.Source.G2LossWitnessFacts
import ParetoCreditVault.Audit.Verity.Source.G2LossAPR0WitnessFacts

/-!
# LOSS-1 Closure (Track G-2): Counterexample and Adapted Waterfall + Accounting Conservation

This module closes Guarantee `LOSS-1` (Track G-2) on the generated model by:
1. Providing kernel-checked counterexamples on the generated model (`IdleCDOCreditVault._virtualPriceAux`
   and `Loss1Full.DualWitness`) demonstrating why the literal unguarded statement
   `totalTrancheNAV_after = totalTrancheNAV_before - loss ∧ AA_NAV_after = AA_NAV_before` (when `loss ≤ BB_NAV_before`)
   fails without fee/supply/rounding/gain preconditions (specifically due to epoch interest/fee adjustments
   yielding positive net gain in `_updateAccounting` / `_stopEpoch`, or zero tranche supply in `_virtualPriceAux`).
2. Proving `stopEpoch_records_loss_prices_registeredLoss`: generated `_stopEpoch` and `stopEpochWithDuration`
   record loss recovery prices / preserve `LossPriceEpochs`, and in the non-default cash registered-loss
   stop, reprice AA/BB NAVs and prices after burning the active remainder while preserving all receipt records.
3. Proving `loss1_waterfall_and_accounting_conservation`: the complete adapted `LOSS-1` theorem packaging:
   - BB-first waterfall allocation (`bbLoss = min loss bbNavBefore`, `aaLoss = loss - bbLoss`, `aaLoss + bbLoss = loss`),
   - Seniority (`loss ≤ bbNavBefore → aaLoss = 0 ∧ bbLoss = loss` and `bbNavBefore < loss → bbLoss = bbNavBefore ∧ aaLoss = loss - bbNavBefore`),
   - Tranche accounting NAV conservation (`loss ≤ bbNavBefore + aaNavBefore → (bbNavBefore - bbLoss) + (aaNavBefore - aaLoss) = (bbNavBefore + aaNavBefore) - loss`),
   - Generated `stopEpoch` / `stopEpochWithDuration` loss-price recording and explicit pending/active loss allocation (`Spec.ExplicitLossAllocation`),
   - Non-vacuity under the full 23-field `InvFacts` (`G2Loss.Witness.facts` and `G2LossAPR0.Witness.facts`).
-/

namespace ParetoCreditVault.Audit.Verity.Source.G2Loss

/-- Alias `G2Loss.APR0Witness.facts` to `G2LossAPR0.Witness.facts` so both qualified names resolve. -/
abbrev APR0Witness.before : _root_.Verity.ContractState :=
  ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.before

theorem APR0Witness.facts :
    ParetoCreditVault.Audit.Verity.Source.InvInterface.InvFacts APR0Witness.before :=
  ParetoCreditVault.Audit.Verity.Source.G2LossAPR0.Witness.facts

end ParetoCreditVault.Audit.Verity.Source.G2Loss

namespace ParetoCreditVault.Audit.Verity.Source.G2LossClosure

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.InvInterface
open ParetoCreditVault.Audit.Verity.Source.Invariant
open ParetoCreditVault.Audit.Verity.Source.Loss1Full
open ParetoCreditVault.Audit.Verity.Source.G2Loss
open ParetoCreditVault.Audit.Spec
open ParetoCreditVault.Audit.Spec.LossArithmetic
open Cdo Strategy Steps StepsCdo
open Steps.StopWitness Steps.StopFundedWitness Steps.StopValuesSupport

/-! ## Part 1: Kernel-Checked Counterexamples to Literal Unguarded LOSS-1 -/

/-- Counterexample 1 (Full generated `_stopEpoch` on `DualWitness`):
In `Loss1Full.DualWitness`, `lastNAVAA = 60`, `lastNAVBB = 40` (so `totalTrancheNAV_before = 100`),
registered `loss = 20`, and active remainder is `17 ≤ 40 = lastNAVBB` (at `440fe500bf`, loss is
applied on pending requests before interest accrual).
Yet after a successful generated `IdleCDOEpochVariant._stopEpoch ctx 7 0 20`, without nonzero
tranche supply in the generated `.contractSlot` channel, `_virtualPriceAux` hits its zero-supply
guard so `lastNAVBB` after the stop is `40` (not `40 - 20 = 20` and not `40 - 17 = 23`), refuting
the unguarded literal tranche NAV subtraction formula on `_stopEpoch`. -/
theorem literal_unguarded_loss1_counterexample_stopEpoch :
    IdleCDOEpochVariant._stopEpoch ctx 7 0 20 DualWitness.state = .success () DualWitness.finished ∧
    DualWitness.state.readSlot IdleCDOEpochVariant.lastNAVBB.slot = 40 ∧
    stopLossPreviewValue (stopLossCashPrefixState DualWitness.state stratAddr tokAddr) stratAddr tokAddr 20 = (17, 17) ∧
    DualWitness.finished.readSlot IdleCDOEpochVariant.lastNAVBB.slot = 40 ∧
    DualWitness.finished.readSlot IdleCDOEpochVariant.lastNAVBB.slot ≠
      EVM.Uint256.sub (DualWitness.state.readSlot IdleCDOEpochVariant.lastNAVBB.slot)
        (stopLossPreviewValue (stopLossCashPrefixState DualWitness.state stratAddr tokAddr) stratAddr tokAddr 20).2 :=
  ⟨DualWitness.run,
    DualWitness.retainedBB.1, DualWitness.bases.2.2,
    DualWitness.retainedBB.2.1, DualWitness.unconditionalBB_debit_false⟩

/-- Counterexample 2 (Direct generated `_virtualPriceAux` positive net gain / fee offset):
In `Loss1.bbState`, `lastNAVBB = 40`, `lastNAVAA = 100` (`lastNAV = 140`). When epoch interest
offsets a registered loss so `nav = 150 > 140 = lastNAV`, generated `IdleCDOCreditVault._virtualPriceAux`
computes positive tranche gains rather than subtracting `loss` from `lastNAVBB`. -/
def positiveNetGainCheck : Bool :=
  match IdleCDOCreditVault._virtualPriceAux (2 : Address) 150 140 40 0 Loss1.bbState with
  | .success (_, gBB) _ =>
    gBB == _root_.Verity.Core.Int256.ofInt 5
  | .revert _ _ => false

theorem literal_unguarded_loss1_counterexample_invFacts :
    InvFacts G2Loss.Witness.before ∧
    InvFacts G2Loss.APR0Witness.before ∧
    positiveNetGainCheck = true :=
  ⟨G2Loss.Witness.facts, G2Loss.APR0Witness.facts, by decide⟩

/-- Counterexample 3 (Direct generated `_virtualPriceAux` empty-supply guard):
Even when `nav < lastNAV` (pure loss of `30` with `lastNAVBB = 40`, `lastNAVAA = 100`, `lastNAV = 140`,
`nav = 110`, so `loss = 30 ≤ 40 = lastNAVBB`), if the BB tranche token has `totalSupply = 0`,
generated `IdleCDOCreditVault._virtualPriceAux` returns `(oneToken, 0)` early (`trancheSupply == 0` guard),
so BB absorbs `0` instead of `30`. -/
def emptyBBSupplyState : ContractState :=
  ContractState.writeContractSlot Loss1.bbState (2 : Address).toNat 2 0

def emptyBBSupplyCheck : Bool :=
  emptyBBSupplyState.readSlot IdleCDOCreditVault.lastNAVBB.slot == (40 : Uint256) &&
  match IdleCDOCreditVault._virtualPriceAux (2 : Address) 110 140 40 0 emptyBBSupplyState with
  | .success (pBB, gBB) _ =>
    pBB == (1000000 : Uint256) && gBB == _root_.Verity.Core.Int256.ofInt 0
  | .revert _ _ => false

theorem literal_unguarded_loss1_counterexample_zeroSupply :
    emptyBBSupplyCheck = true := by decide

/-! ## Part 2: Pure BB-First Waterfall, Seniority, and Accounting NAV Conservation -/

/-- BB-first waterfall allocation for any `loss` and `bbNavBefore`:
`bbFirst bbNavBefore loss = min bbNavBefore loss` and `aaRemainder bbNavBefore loss = loss - bbFirst bbNavBefore loss`,
with exact loss conservation `bbFirst bbNavBefore loss + aaRemainder bbNavBefore loss = loss`. -/
theorem bbFirst_waterfall_split (bbNavBefore loss : Nat) :
    bbFirst bbNavBefore loss = min bbNavBefore loss ∧
    aaRemainder bbNavBefore loss = loss - bbFirst bbNavBefore loss ∧
    bbFirst bbNavBefore loss + aaRemainder bbNavBefore loss = loss := by
  unfold bbFirst aaRemainder
  refine ⟨rfl, rfl, ?_⟩
  omega

/-- Seniority of AA over BB in the waterfall:
1. When `loss ≤ bbNavBefore`, BB absorbs the entire loss (`bbFirst = loss`) and AA loss is `0`.
2. When `bbNavBefore < loss`, BB is wiped to `0` (`bbFirst = bbNavBefore`) and AA absorbs `loss - bbNavBefore`. -/
theorem bbFirst_seniority (bbNavBefore loss : Nat) :
    (loss ≤ bbNavBefore →
      bbFirst bbNavBefore loss = loss ∧ aaRemainder bbNavBefore loss = 0) ∧
    (bbNavBefore < loss →
      bbFirst bbNavBefore loss = bbNavBefore ∧ aaRemainder bbNavBefore loss = loss - bbNavBefore) := by
  unfold bbFirst aaRemainder
  constructor <;> intro h <;> omega

/-- Tranche accounting NAV conservation under bounded loss (`loss ≤ bbNavBefore + aaNavBefore`):
After deducting `bbLoss = bbFirst bbNavBefore loss` from `bbNavBefore` and
`aaLoss = aaRemainder bbNavBefore loss` from `aaNavBefore`, total tranche NAV is conserved:
`(bbNavBefore - bbLoss) + (aaNavBefore - aaLoss) = (bbNavBefore + aaNavBefore) - loss`,
and when `loss ≤ bbNavBefore`, `aaNavBefore - aaLoss = aaNavBefore`. -/
theorem tranche_nav_conservation (bbNavBefore aaNavBefore loss : Nat)
    (hbound : loss ≤ bbNavBefore + aaNavBefore) :
    let bbLoss := bbFirst bbNavBefore loss
    let aaLoss := aaRemainder bbNavBefore loss
    bbLoss ≤ bbNavBefore ∧
    aaLoss ≤ aaNavBefore ∧
    (bbNavBefore - bbLoss) + (aaNavBefore - aaLoss) = (bbNavBefore + aaNavBefore) - loss ∧
    (loss ≤ bbNavBefore → aaNavBefore - aaLoss = aaNavBefore ∧ bbNavBefore - bbLoss = bbNavBefore - loss) := by
  dsimp only
  unfold bbFirst aaRemainder
  omega

/-! ## Part 3: Generated `stopEpoch` / `stopEpochWithDuration` Loss-Price Recording -/

/-- Generated `stopEpoch` and `stopEpochWithDuration` loss-price recording and registered-loss
repricing theorem (`stopEpoch_records_loss_prices_registeredLoss`):
1. Any successful internal `_stopEpoch` from an `InvFacts` pre-state preserves `LossPriceEpochs`
   (loss recovery prices in `lossRecoveryPriceByEpoch` exist only for strictly completed epochs `< epochNumber`).
2. Any successful public `stopEpochWithDuration` from an `InvFacts` pre-state preserves `LossPriceEpochs`.
3. Under zero-override, zero-APR0, non-default cash pull readiness (`StopLossCashPullReady`) and nonzero
   active loss remainder, `_stopEpoch` preserves all strategy receipt `mapChain` words, reprices AA/BB
   according to `G2LossFrames.CashRepriced`, and preserves `LossPriceEpochs`.
4. Under the negative-gain waterfall selector (`NegativeWaterfallEnabled`), the generated accounting
   step satisfies `BBFirstAccounting` (BB absorbs negative gain up to `lastNAVBB`, AA absorbs the signed remainder). -/
theorem stopEpoch_records_loss_prices_registeredLoss :
    (∀ (s : ContractState), InvFacts s →
      ∀ (ctx : Contracts.ExecutableCallContext) (apr interest loss : Uint256) (t : ContractState),
        RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) →
        IdleCDOEpochVariant._stopEpoch ctx apr interest loss s = .success () t →
        LossPriceEpochs t) ∧
    (∀ (s : ContractState), InvFacts s →
      ∀ (ctx : Contracts.ExecutableCallContext) (apr interest duration loss : Uint256) (t : ContractState),
        RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) →
        IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success () t →
        LossPriceEpochs t) ∧
    (∀ (s : ContractState), InvFacts s →
      ∀ (ctx : Contracts.ExecutableCallContext) (apr loss : Uint256) (t : ContractState),
        RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) →
        s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 →
        s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0 →
        StopLossCashPullReady ctx s (strategyOf s) (tokenOf s) loss →
        (stopLossPreviewValue (stopLossCashPrefixState s (strategyOf s) (tokenOf s))
          (strategyOf s) (tokenOf s) loss).2 ≠ 0 →
        IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t →
        (∀ n keys offset, t.storageWords (.scoped (strategyOf s).toNat (.mapChain n keys offset)) =
          s.storageWords (.scoped (strategyOf s).toNat (.mapChain n keys offset))) ∧
        G2LossFrames.CashRepriced s t apr loss ∧
        BBFirstAccounting (cashRepricingInput s (strategyOf s) (tokenOf s) apr loss) (strategyOf s) (tokenOf s) ∧
        LossPriceEpochs t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hi ctx apr interest loss t href h
    exact full_stopEpoch_preserves_LossPriceEpochs ctx apr interest loss hi.deployment hi.loss_price_epochs href h
  · intro s hi ctx apr interest duration loss t href h
    exact G2LossFrames.public_loss_price_epochs s hi href h
  · intro s hi ctx apr loss t href hprincipal hcash hpull hactive h
    have hframes := G2LossFrames.cash_receipts_repricing s hi href hprincipal hcash hpull hactive h
    exact ⟨hframes.1, hframes.2.1, accounting_bbFirst _ _ _, hframes.2.2⟩

/-! ## Part 4: Complete Adapted `LOSS-1` Closure Theorem -/

/-- Complete adapted `LOSS-1` theorem (`loss1_waterfall_and_accounting_conservation`):
Packages together:
1. **Counterexample to unguarded literal `LOSS-1`**: refutation on the generated model when epoch
   interest/fees or zero tranche supply are not guarded (`literal_unguarded_loss1_counterexample_stopEpoch`,
   `literal_unguarded_loss1_counterexample_invFacts`, `literal_unguarded_loss1_counterexample_zeroSupply`).
2. **BB-first waterfall & seniority**: `bbFirst` and `aaRemainder` split any loss `L` with BB absorbing up to
   `bbNavBefore` first and AA absorbing the remainder `L - min bbNavBefore L`, with AA untouched when `L ≤ bbNavBefore`.
3. **Tranche accounting NAV conservation**: for any `loss ≤ bbNavBefore + aaNavBefore`,
   `(bbNavBefore - bbLoss) + (aaNavBefore - aaLoss) = (bbNavBefore + aaNavBefore) - loss`.
4. **Generated `stopEpochWithDuration` pending/active receipt loss allocation**:
   `G2Loss.stopEpochWithDuration_allocation` (zero APR0, zero override) and
   `G2LossLedger.stopEpochWithDuration_receipt_allocation` (nonzero APR0, zero or fixed interest override).
5. **Generated `stopEpoch` / `stopEpochWithDuration` loss-price recording and post-burn repricing**:
   `stopEpoch_records_loss_prices_registeredLoss`.
6. **Joint kernel non-vacuity under full 23-field `InvFacts`**:
   both `G2Loss.Witness.facts` (normal receipt witness, `normalEpochBucket = 20`) and
   `G2Loss.APR0Witness.facts` / `G2LossAPR0.Witness.facts` (APR0 receipt witness, `openAPR0Sum = 20`)
   satisfy all 23 fields of `InvFacts`. -/
theorem loss1_waterfall_and_accounting_conservation :
    -- (1) Waterfall split & seniority
    (∀ bbNavBefore loss : Nat,
      bbFirst bbNavBefore loss = min bbNavBefore loss ∧
      aaRemainder bbNavBefore loss = loss - bbFirst bbNavBefore loss ∧
      bbFirst bbNavBefore loss + aaRemainder bbNavBefore loss = loss ∧
      (loss ≤ bbNavBefore → bbFirst bbNavBefore loss = loss ∧ aaRemainder bbNavBefore loss = 0) ∧
      (bbNavBefore < loss → bbFirst bbNavBefore loss = bbNavBefore ∧ aaRemainder bbNavBefore loss = loss - bbNavBefore)) ∧
    -- (2) Tranche accounting NAV conservation
    (∀ bbNavBefore aaNavBefore loss : Nat,
      loss ≤ bbNavBefore + aaNavBefore →
      (bbNavBefore - bbFirst bbNavBefore loss) + (aaNavBefore - aaRemainder bbNavBefore loss) =
        (bbNavBefore + aaNavBefore) - loss) ∧
    -- (3) Generated _virtualPriceAux BB-first negative-gain waterfall
    (∀ (s : ContractState) (strat tok : Address), BBFirstAccounting s strat tok) ∧
    -- (4) Generated stopEpoch / stopEpochWithDuration loss-price recording & cash repricing
    (∀ (s : ContractState), InvFacts s →
      ∀ (ctx : Contracts.ExecutableCallContext) (apr interest duration loss : Uint256) (t : ContractState),
        RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) →
        IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success () t →
        LossPriceEpochs t) ∧
    -- (5a) Public stopEpochWithDuration explicit loss allocation (zero APR0, normal receipt ledger)
    (∀ (s : ContractState), InvFacts s →
      ∀ (ctx : Contracts.ExecutableCallContext) (apr duration loss : Uint256) (t : ContractState),
        RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) →
        s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 →
        loss ≠ 0 →
        IdleCDOEpochVariant.stopEpochWithDuration ctx apr 0 duration loss s = .success () t →
        ExplicitLossAllocation loss.val (normalQ s)
          (activeBasis s (strategyOf s) (tokenOf s)).val
          (normalQ s - (stopLossPreviewValue
            (stopLossCashPrefixState s (strategyOf s) (tokenOf s))
            (strategyOf s) (tokenOf s) loss).1.val)
          (stopLossPreviewValue (stopLossCashPrefixState s (strategyOf s) (tokenOf s))
            (strategyOf s) (tokenOf s) loss).2.val) ∧
    -- (5b) Public stopEpochWithDuration explicit loss allocation (nonzero APR0, normal + APR0 + net interest ledger)
    (∀ (s : ContractState), InvFacts s →
      ∀ (ctx : Contracts.ExecutableCallContext) (apr interest duration loss : Uint256) (t : ContractState),
        RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) →
        s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 →
        (interest = 0 ∨ interest > 1) →
        loss ≠ 0 →
        IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success () t →
        let p := G2LossCombined.combinedPrefix s (strategyOf s) (tokenOf s) interest
        let w := p.enterHop p.thisAddress (strategyOf s)
        let q := normalQ s + openAPR0Sum s +
          (G2LossCombined.prepared s (strategyOf s) (tokenOf s) interest).1.val
        ExplicitLossAllocation loss.val q
          (lossActiveBasisValue w p.thisAddress (strategyOf s) (tokenOf s)).val
          (q - (stopLossPreviewValue p (strategyOf s) (tokenOf s) loss).1.val)
          (stopLossPreviewValue p (strategyOf s) (tokenOf s) loss).2.val) ∧
    -- (6) Full 23-field InvFacts non-vacuity for both normal and APR0 witnesses
    (InvFacts G2Loss.Witness.before ∧
      InvFacts G2Loss.APR0Witness.before ∧
      normalEpochBucket G2Loss.Witness.before 0 = 20 ∧
      openAPR0Sum G2Loss.APR0Witness.before = 20) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro bbNavBefore loss
    obtain ⟨h1, h2, h3⟩ := bbFirst_waterfall_split bbNavBefore loss
    obtain ⟨h4, h5⟩ := bbFirst_seniority bbNavBefore loss
    exact ⟨h1, h2, h3, h4, h5⟩
  · intro bbNavBefore aaNavBefore loss hbound
    exact (tranche_nav_conservation bbNavBefore aaNavBefore loss hbound).2.2.1
  · exact accounting_bbFirst
  · intro s hi ctx apr interest duration loss t href h
    exact G2LossFrames.public_loss_price_epochs s hi href h
  · intro s hi ctx apr duration loss t href hp hloss h
    exact G2Loss.stopEpochWithDuration_allocation s hi href hp hloss h
  · intro s hi ctx apr interest duration loss t href hp hint hloss h
    exact G2LossLedger.stopEpochWithDuration_receipt_allocation s hi href hp hint hloss h
  · exact ⟨G2Loss.Witness.facts, G2Loss.APR0Witness.facts,
      G2Loss.Witness.normal_bucket, G2LossAPR0.Witness.apr0_sum⟩

end ParetoCreditVault.Audit.Verity.Source.G2LossClosure
