import ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOEpochVariant
import ParetoCreditVault.Audit.Verity.Source.Gate1ParityCdo
import ParetoCreditVault.Audit.Verity.Source.Links
import ParetoCreditVault.Audit.Spec.Predicates

/-!
INTEREST-1 on the generated model (brief `audit/briefs/guarantee-interest-1.md`).

Owner statement (start fragment): the start of an epoch records
`pendingFees + max(calcInterest(NAV) + signedAdjustment, 0)` and clears the
adjustment, with the specified APR scaling, duration, signed adjustment and
rounding (division order preserved). The independent predicate is
`Spec.CorrectEpochInterest` over `Spec.Units.calcInterestWithApr`
(`Audit/Spec/Predicates.lean`, `Audit/Spec/Units.lean`).

 1. THEOREMS (all states, generated model). `calcInterestWithApr_faithful`:
   the generated `IdleCDOEpochVariant._calcInterestWithApr` (source L807-809)
   returns exactly `Spec.Units.calcInterestWithApr amount apr epochDuration`
   whenever the two intermediate products fit in a word (otherwise it reverts
   with the Solidity 0.8 overflow panic, which is not modelled here):
   `apr / 100` is truncated before the multiplications and the division by
   `365 days * ONE_TRANCHE_TOKEN` comes last. `calcInterest_faithful`: the
   generated `_calcInterest` (L800-802) applies that formula to the strategy's
   `lastApr` word read through the bound view hop (`child_getStrategyApr`, the
   epoch variant's re-elaboration of Gate-1 lemma 2).

 2. WITNESSES (kernel evaluation of `_calcInterestWithApr` only).
    `calc_witness` / `calc_witness_truncation`: `2e12 * 10% * 30 days =
    16438356164`, unchanged under `apr + 99` (truncation first). Dividing by
    the year before multiplying by the duration would give `16435872000`.

 3. Independent-domain start formula (`Spec.CorrectEpochInterest`):
    `start_formula_positive_adjustment`, `start_formula_clamped_negative`,
    `start_formula_small_negative` instantiate the pinned
    `pendingFees + max(calcInterest + signedAdjustment, 0)` with adjustment
    cleared, on the same numbers as the intended startEpoch witnesses W1-W3.
    Kernel evaluation of the FULL generated `startEpoch` (source L233-304) is
    not in this module: Spark job `6c91944e` on `1c91d1c` spent >34 min /
    ~21 GiB RSS inside `by decide` on that body with no exit (brief).

No `sorry`, no `native_decide`, no project axiom (see `Source/Axioms.lean`).
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Interest1

open _root_.Verity
open _root_.Verity.Stdlib.Math
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo

/-! ### Signature probes (build-log only) -/

#check @IdleCDOEpochVariant._calcInterestWithApr
#check @IdleCDOEpochVariant._calcInterest
#check @IdleCDOEpochVariant._getStrategyApr
#check @IdleCDOEpochVariant.getContractValue
#check @IdleCDOEpochVariant.startEpoch
#check @IdleCDOEpochVariant.ONE_TRANCHE_TOKEN
#check @IdleCDOEpochVariant.interestForOverUnderPerformance

/-! ### Slots and observations -/

/-- `epochDuration` (slot 287). -/
abbrev epochDurationSlot : Nat := IdleCDOEpochVariant.epochDuration.slot
/-- `expectedEpochInterest` (slot 289). -/
abbrev expectedEpochInterestSlot : Nat := IdleCDOEpochVariant.expectedEpochInterest.slot
/-- `pendingWithdrawFees` (slot 294). -/
abbrev pendingWithdrawFeesSlot : Nat := IdleCDOEpochVariant.pendingWithdrawFees.slot
/-- `interestForOverUnderPerformance` (slot 300, an `int256` stored as its
two's-complement word). -/
abbrev adjustmentSlot : Nat := IdleCDOEpochVariant.interestForOverUnderPerformance.slot
/-- `isEpochRunning` (slot 286). -/
abbrev isEpochRunningSlot : Nat := IdleCDOEpochVariant.isEpochRunning.slot
/-- `epochEndDate` (slot 290). -/
abbrev epochEndDateSlot : Nat := IdleCDOEpochVariant.epochEndDate.slot
/-- `allowInstantWithdraw` (slot 296). -/
abbrev allowInstantWithdrawSlot : Nat := IdleCDOEpochVariant.allowInstantWithdraw.slot
/-- The CDO's `strategy` address slot (212). -/
abbrev strategySlot : Nat := IdleCDOEpochVariant.strategy.slot

example : epochDurationSlot = 287 ∧ expectedEpochInterestSlot = 289 ∧
    pendingWithdrawFeesSlot = 294 ∧ adjustmentSlot = 300 ∧ isEpochRunningSlot = 286 ∧
    epochEndDateSlot = 290 ∧ allowInstantWithdrawSlot = 296 ∧ strategySlot = 212 := by decide

/-- The signed adjustment of a state: the slot-300 word read as an `int256`. -/
def adjustmentOf (s : ContractState) : Int :=
  (Verity.Core.Int256.ofUint256 (s.readSlot adjustmentSlot)).toInt

/-- The model's own NAV reading (`getContractValue`, L125-128) on a state. The
two token balance reads are `deferred` sites (Verity PR #2441), answered by
the faithful responder `Links.paretoCtxAtCdo s` (ERC-20 model at `token`,
strategy `balanceOf` at `strategyToken`). -/
def navOf (s : ContractState) : Nat :=
  match IdleCDOEpochVariant.getContractValue (Links.paretoCtxAtCdo s) s with
  | .success v _ => v.val
  | .revert _ _ => 0

/-- The model's own APR reading (`_getStrategyApr`, the view hop into the
generated strategy's `getApr`) on a state. -/
def aprOf (s : ContractState) : Nat :=
  match IdleCDOEpochVariant._getStrategyApr s with
  | .success v _ => v.val
  | .revert _ _ => 0

/-- `Spec.CorrectEpochInterest` for a pre-state `s` and a post-state `s'`,
instantiated with the model's own readings of `s`. -/
abbrev InterestSpec (s s' : ContractState) : Prop :=
  ParetoCreditVault.Audit.Spec.CorrectEpochInterest
    (s.readSlot pendingWithdrawFeesSlot).val (navOf s) (aprOf s)
    (s.readSlot epochDurationSlot).val (adjustmentOf s)
    (s'.readSlot expectedEpochInterestSlot).val (adjustmentOf s')

/-! ### 1. Theorems: APR scaling, duration, rounding and division order -/

/-- Success path of the generated checked division (`Panic(0x12)` otherwise). -/
theorem divPanic_run_of_ne (a b : Uint256) (hb : b.val ≠ 0) (st : ContractState) :
    (divPanic a b : Contract Uint256) st = ContractResult.success (a / b) st := by
  have e : (divPanic a b : Contract Uint256) =
      requireSomeUint (safeDiv a b) "Panic(0x12): division by zero" := rfl
  have hs : safeDiv a b = some (a / b) := by
    unfold safeDiv
    exact if_neg hb
  rw [e, hs]
  rfl

/-- Success path of the generated checked multiplication (`Panic(0x11)` otherwise). -/
theorem mulPanic_run_of_le (a b : Uint256) (h : a.val * b.val ≤ Verity.Core.MAX_UINT256)
    (st : ContractState) :
    (mulPanic a b : Contract Uint256) st = ContractResult.success (a * b) st := by
  have e : (mulPanic a b : Contract Uint256) =
      requireSomeUint (safeMul a b) "Panic(0x11): arithmetic overflow" := rfl
  have hs : safeMul a b = some (a * b) := by
    unfold safeMul
    exact if_neg (Nat.not_lt.mpr h)
  rw [e, hs]
  rfl

/-- Word division is exact Nat floor division for a nonzero divisor. -/
theorem div_val (x y : Uint256) (hy : y.val ≠ 0) : (x / y).val = x.val / y.val := by
  have e : x / y = Verity.Core.Uint256.div x y := rfl
  rw [e]
  unfold Verity.Core.Uint256.div
  rw [if_neg hy, Verity.Core.Uint256.val_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)

/-- The generated `_calcInterestWithApr` (L807-809) computes exactly the
independent `Spec.Units.calcInterestWithApr` on every state and every pair of
inputs whose two intermediate products fit in a word: `apr / 100` is
truncated BEFORE the multiplications and the division by
`365 days * ONE_TRANCHE_TOKEN` comes LAST. -/
theorem calcInterestWithApr_faithful (s : ContractState) (amount apr : Uint256)
    (h1 : amount.val * (apr.val / 100) ≤ Verity.Core.MAX_UINT256)
    (h2 : amount.val * (apr.val / 100) * (s.readSlot IdleCDOEpochVariant.epochDuration.slot).val
      ≤ Verity.Core.MAX_UINT256) :
    IdleCDOEpochVariant._calcInterestWithApr amount apr s =
      ContractResult.success
        (Verity.Core.Uint256.ofNat
          (ParetoCreditVault.Audit.Spec.Units.calcInterestWithApr amount.val apr.val
            (s.readSlot IdleCDOEpochVariant.epochDuration.slot).val)) s := by
  have h100 : (100 : Uint256).val = 100 := by decide
  have h100ne : (100 : Uint256).val ≠ 0 := by decide
  have hmax : Verity.Core.Uint256.modulus = Verity.Core.MAX_UINT256 + 1 :=
    Verity.Core.Uint256.max_uint256_succ_eq_modulus.symm
  have hlt : Verity.Core.MAX_UINT256 < Verity.Core.Uint256.modulus := by
    rw [hmax]
    exact Nat.lt_succ_self _
  have hq : (apr / 100).val = apr.val / 100 := by
    rw [div_val apr 100 h100ne, h100]
  have hp1' : amount.val * (apr / 100).val < Verity.Core.Uint256.modulus := by
    rw [hq]
    exact Nat.lt_of_le_of_lt h1 hlt
  have hp1 : (amount * (apr / 100)).val = amount.val * (apr.val / 100) := by
    rw [Verity.Core.Uint256.mul_eq_of_lt hp1', hq]
  have hp2' : (amount * (apr / 100)).val * (s.readSlot IdleCDOEpochVariant.epochDuration.slot).val <
      Verity.Core.Uint256.modulus := by
    rw [hp1]
    exact Nat.lt_of_le_of_lt h2 hlt
  have hp2 : (amount * (apr / 100) * s.readSlot IdleCDOEpochVariant.epochDuration.slot).val =
      amount.val * (apr.val / 100) * (s.readSlot IdleCDOEpochVariant.epochDuration.slot).val := by
    rw [Verity.Core.Uint256.mul_eq_of_lt hp2', hp1]
  have hden0 : ((31536000 : Uint256) * IdleCDOEpochVariant.ONE_TRANCHE_TOKEN).val ≠ 0 := by decide
  have hdenv : ((31536000 : Uint256) * IdleCDOEpochVariant.ONE_TRANCHE_TOKEN).val =
      31536000000000000000000000 := by decide
  have hy : ParetoCreditVault.Audit.Spec.Units.yearSeconds *
      ParetoCreditVault.Audit.Spec.Units.oneTrancheToken = 31536000000000000000000000 := by decide
  have hspec : ParetoCreditVault.Audit.Spec.Units.calcInterestWithApr amount.val apr.val
      (s.readSlot IdleCDOEpochVariant.epochDuration.slot).val =
      amount.val * (apr.val / 100) * (s.readSlot IdleCDOEpochVariant.epochDuration.slot).val /
        31536000000000000000000000 := by
    unfold ParetoCreditVault.Audit.Spec.Units.calcInterestWithApr
    rw [hy]
  have hdiv := divPanic_run_of_ne apr 100 h100ne s
  have hmul1 := mulPanic_run_of_le amount (apr / 100) (by rw [hq]; exact h1) s
  have hmul2 := mulPanic_run_of_le (amount * (apr / 100))
    (s.readSlot IdleCDOEpochVariant.epochDuration.slot) (by rw [hp1]; exact h2) s
  have hden := mulPanic_run_of_le (31536000 : Uint256) IdleCDOEpochVariant.ONE_TRANCHE_TOKEN
    (by decide) s
  have hdivF := divPanic_run_of_ne
    (amount * (apr / 100) * s.readSlot IdleCDOEpochVariant.epochDuration.slot)
    ((31536000 : Uint256) * IdleCDOEpochVariant.ONE_TRANCHE_TOKEN) hden0 s
  simp only [IdleCDOEpochVariant._calcInterestWithApr, _root_.Verity.bind, Bind.bind,
    _root_.Verity.pure, Pure.pure, getStorage, hdiv, hmul1, hmul2, hden, hdivF]
  congr 1
  apply Verity.Core.Uint256.ext
  rw [div_val _ _ hden0, hp2, hdenv, Verity.Core.Uint256.val_ofNat, hspec]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _)
    (Nat.lt_of_le_of_lt h2 hlt))).symm

/-- Gate-1 lemma 2 restated on the epoch variant's own re-elaborated
`_getStrategyApr`: the view hop returns the strategy's namespaced `lastApr`
word (slot 206) and leaves the CDO state unchanged except for the cleared
returndata. -/
theorem child_getStrategyApr (s : ContractState)
    (hne : s.thisAddress ≠ s.readAddrSlot strategySlot) :
    IdleCDOEpochVariant._getStrategyApr s =
      ContractResult.success
        (s.storageWords (.contractSlot (s.readAddrSlot strategySlot).toNat Gate1ParityCdo.lastAprSlot))
        { s with returndata := [] } := by
  have h := Gate1ParityCdo.hopCallView_getApr s (s.readAddrSlot strategySlot) hne
  simp only [IdleCDOEpochVariant._getStrategyApr, IdleCDOEpochVariant._strategyGetApr,
    getStorageAddr, _root_.Verity.bind, Bind.bind, _root_.Verity.pure, Pure.pure]
  simp [h]

/-- Clearing the returndata does not change a word slot. -/
theorem readSlot_returndata (s : ContractState) (n : Nat) :
    ({ s with returndata := [] } : ContractState).readSlot n = s.readSlot n := rfl

/-- The strategy's `lastApr` word as seen from the CDO state `s`. -/
abbrev strategyApr (s : ContractState) : Uint256 :=
  s.storageWords (.contractSlot (s.readAddrSlot strategySlot).toNat Gate1ParityCdo.lastAprSlot)

/-- The generated `_calcInterest` (L800-802) is the independent formula applied
to the strategy's live `lastApr` word, for every state whose strategy address
differs from the CDO's and every amount whose products fit in a word. -/
theorem calcInterest_faithful (s : ContractState) (amount : Uint256)
    (hne : s.thisAddress ≠ s.readAddrSlot strategySlot)
    (h1 : amount.val * ((strategyApr s).val / 100) ≤ Verity.Core.MAX_UINT256)
    (h2 : amount.val * ((strategyApr s).val / 100) *
      (s.readSlot IdleCDOEpochVariant.epochDuration.slot).val ≤ Verity.Core.MAX_UINT256) :
    IdleCDOEpochVariant._calcInterest amount s =
      ContractResult.success
        (Verity.Core.Uint256.ofNat
          (ParetoCreditVault.Audit.Spec.Units.calcInterestWithApr amount.val (strategyApr s).val
            (s.readSlot IdleCDOEpochVariant.epochDuration.slot).val))
        { s with returndata := [] } := by
  have hapr := child_getStrategyApr s hne
  have hcalc := calcInterestWithApr_faithful { s with returndata := [] } amount (strategyApr s) h1 h2
  simp only [IdleCDOEpochVariant._calcInterest, _root_.Verity.bind, Bind.bind,
    _root_.Verity.pure, Pure.pure, hapr, hcalc, readSlot_returndata]

/-! Kernel-evaluated witnesses of the arithmetic core: `2e12` underlying at
10% APR (`10e18`, i.e. `1e18` per percentage point) over a 30-day epoch. -/

/-- A state with `epochDuration = 30 days`. -/
def durationState : ContractState :=
  ContractState.writeSlot Verity.defaultState IdleCDOEpochVariant.epochDuration.slot 2592000

/-- `2e12 * (10e18 / 100) * 2592000 / (31536000 * 1e18) = 16438356164`. -/
def calcCheck : Bool :=
  match IdleCDOEpochVariant._calcInterestWithApr 2000000000000 10000000000000000000 durationState with
  | .success r _ => decide (r.val = 16438356164)
  | .revert _ _ => false

/-- The same with `apr + 99`: `apr / 100` is truncated before the
multiplications, so the result is unchanged. Dividing by the year before
multiplying by the duration would give `16435872000` instead. -/
def calcCheckTruncation : Bool :=
  match IdleCDOEpochVariant._calcInterestWithApr 2000000000000 10000000000000000099 durationState with
  | .success r _ => decide (r.val = 16438356164)
  | .revert _ _ => false

theorem calc_witness : calcCheck = true := by decide
theorem calc_witness_truncation : calcCheckTruncation = true := by decide

/-! ### 3. Independent-domain start formula (`Spec.CorrectEpochInterest`)

The numbers match the intended generated-model witnesses W1-W3 of the
predecessor commit `1c91d1c` (NAV `2e12`, APR `10e18`, 30-day epoch, fees
777). Kernel evaluation of the full generated `startEpoch` is not in this
module (see the module docstring). -/

/-- W1 numbers: positive adjustment `+12345`; recorded expected interest is
`777 + (16438356164 + 12345)`. -/
theorem expected_w1 :
    ParetoCreditVault.Audit.Spec.startEpochExpectedInterest
      777 2000000000000 10000000000000000000 2592000 12345 = 16438369286 := by
  decide

theorem start_formula_positive_adjustment :
    ParetoCreditVault.Audit.Spec.CorrectEpochInterest
      777 2000000000000 10000000000000000000 2592000 12345
      16438369286 0 :=
  ⟨expected_w1, rfl⟩

/-- W2 numbers: adjustment `-1e11` (larger than the interest); recorded
expected interest is the pending fees `777` (clamp to 0). -/
theorem expected_w2 :
    ParetoCreditVault.Audit.Spec.startEpochExpectedInterest
      777 2000000000000 10000000000000000000 2592000 (-100000000000) = 777 := by
  decide

theorem start_formula_clamped_negative :
    ParetoCreditVault.Audit.Spec.CorrectEpochInterest
      777 2000000000000 10000000000000000000 2592000 (-100000000000)
      777 0 :=
  ⟨expected_w2, rfl⟩

/-- W3 numbers: small negative adjustment `-1000`; recorded expected interest
is `777 + 16438356164 - 1000`. -/
theorem expected_w3 :
    ParetoCreditVault.Audit.Spec.startEpochExpectedInterest
      777 2000000000000 10000000000000000000 2592000 (-1000) = 16438355941 := by
  decide

theorem start_formula_small_negative :
    ParetoCreditVault.Audit.Spec.CorrectEpochInterest
      777 2000000000000 10000000000000000000 2592000 (-1000)
      16438355941 0 :=
  ⟨expected_w3, rfl⟩

end ParetoCreditVault.Audit.Verity.Source.Interest1
