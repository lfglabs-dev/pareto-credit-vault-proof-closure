import ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOEpochVariant
import ParetoCreditVault.Audit.Verity.Source.Gate1ParityCdo
import ParetoCreditVault.Audit.Spec.Predicates

/-!
INTEREST-1 on the generated model (brief `audit/briefs/guarantee-interest-1.md`).

Owner statement (start fragment): the start of an epoch records
`pendingFees + max(calcInterest(NAV) + signedAdjustment, 0)` and clears the
adjustment, with the specified APR scaling, duration, signed adjustment and
rounding (division order preserved). The independent predicate is
`Spec.CorrectEpochInterest` over `Spec.Units.calcInterestWithApr`
(`Audit/Spec/Predicates.lean`, `Audit/Spec/Units.lean`).

1. THEOREMS (all states). `calcInterestWithApr_faithful`: the generated
   `IdleCDOEpochVariant._calcInterestWithApr` (source L807-809) returns exactly
   `Spec.Units.calcInterestWithApr amount apr epochDuration` whenever the two
   intermediate products fit in a word (otherwise it reverts with the
   Solidity 0.8 overflow panic, which is not modelled here): `apr / 100` is
   truncated before the multiplications and the division by
   `365 days * ONE_TRANCHE_TOKEN` comes last. `calcInterest_faithful`: the
   generated `_calcInterest` (L800-802) applies that formula to the strategy's
   `lastApr` word read through the bound view hop (`child_getStrategyApr`, the
   epoch variant's re-elaboration of Gate-1 lemma 2).

2. WITNESSES (kernel evaluation of the FULL generated `startEpoch`, source
   L233-304, including the strategy hops, the ERC-20 hops and the borrower
   `try`/`catch`). On four concrete pre-states the run succeeds and the
   post-state satisfies `Spec.CorrectEpochInterest` instantiated with the
   model's own pre-state readings (`getContractValue`, `_getStrategyApr`,
   `pendingWithdrawFees`, `epochDuration`, the two's-complement adjustment
   word) and the post-state `expectedEpochInterest` / adjustment words:
   W1 positive adjustment, W2 negative adjustment larger than the interest
   (clamped to 0, pending fees still due), W3 small negative adjustment,
   W4 = W1 with underlyings kept through the skim so that the borrower branch
   runs. `meets_spec_of_check` lifts each Bool witness to
   `∃ s', startEpoch.run w = success () s' ∧ Spec.CorrectEpochInterest ...`.

Model artifacts used by the witnesses (recorded in the brief, not assumed
away): the CDO's `_erc20BalanceOf` (`IERC20Upgradeable`, unbound) is the
deterministic oracle stub `name.length + args`, the `IIdleCreditVaultState`
getters are stubs, the strategy's own ERC-20 calls are stubs, and (G24) the
strategy's `idleCDO` address slot aliases the CDO's `weth` address slot.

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

/-- The model's own NAV reading (`getContractValue`, L125-128) on a state. -/
def navOf (s : ContractState) : Nat :=
  match IdleCDOEpochVariant.getContractValue s with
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

/-! ### 2. Witnesses on the full generated `startEpoch` -/

/-- The executable call context (deterministic oracle stub for the unbound
interfaces). -/
def ctx : Contracts.ExecutableCallContext := Contracts.ExecutableCallContext.stub

/-- The CDO's address. `getContractValue` reads the unbound
`IERC20Upgradeable.balanceOf` stub `27 + thisAddress` twice, so with
`unclaimedFees = 54` the NAV is exactly `2e12`. -/
def cdo : Address := 1000000000000
/-- The strategy's address. -/
def strat : Address := 7

/-- Common pre-state: owner 9 is the caller; strategy 7, strategy token 3,
underlying 4, fee receiver 5; `weth` (address slot 205, aliased by the
strategy's `idleCDO`, G24) = the CDO; `unclaimedFees = 54`; 30-day epoch,
5-day buffer, no previous epoch (`epochEndDate = 0`), one year elapsed;
`instantWithdrawDelay = 3 days`; `lastEpochInterest = 1000`;
`pendingWithdrawFees = 777`; the strategy's `lastApr = 10e18` (10%) and
`pendingInstantWithdraws = 1e6`; no underlyings in the CDO. -/
def base : ContractState :=
  let s1 := ContractState.writeAddrSlot Verity.defaultState 101 (9 : Address)
  let s2 := ContractState.writeAddrSlot s1 IdleCDOEpochVariant.strategy.slot strat
  let s3 := ContractState.writeAddrSlot s2 213 (3 : Address)
  let s4 := ContractState.writeAddrSlot s3 207 (4 : Address)
  let s5 := ContractState.writeAddrSlot s4 228 (5 : Address)
  let s6 := ContractState.writeAddrSlot s5 205 cdo
  let s7 := ContractState.writeSlot s6 225 54
  let s8 := ContractState.writeSlot s7 IdleCDOEpochVariant.epochDuration.slot 2592000
  let s9 := ContractState.writeSlot s8 IdleCDOEpochVariant.bufferPeriod.slot 432000
  let s10 := ContractState.writeSlot s9 IdleCDOEpochVariant.instantWithdrawDelay.slot 259200
  let s11 := ContractState.writeSlot s10 IdleCDOEpochVariant.lastEpochInterest.slot 1000
  let s12 := ContractState.writeSlot s11 IdleCDOEpochVariant.pendingWithdrawFees.slot 777
  let s13 := ContractState.writeContractSlot s12 7 Gate1ParityCdo.lastAprSlot 10000000000000000000
  let s14 := ContractState.writeContractSlot s13 7 212 1000000
  { s14 with sender := (9 : Address), thisAddress := cdo, blockTimestamp := 31536000 }

/-- W1: adjustment `+12345`. -/
def w1 : ContractState := ContractState.writeSlot base adjustmentSlot 12345
/-- W2: adjustment `-1e11` (two's complement), larger than the interest. -/
def w2 : ContractState :=
  ContractState.writeSlot base adjustmentSlot
    115792089237316195423570985008687907853269984665640564039457584007813129639936
/-- W3: adjustment `-1000`. -/
def w3 : ContractState :=
  ContractState.writeSlot base adjustmentSlot
    115792089237316195423570985008687907853269984665640564039457584007913129638936
/-- W4: W1 with 1000 underlyings in the CDO and the fee receiver set to the
CDO itself, so that the skim (L242) is a self-transfer and the borrower branch
(L290-303: `collectInstantWithdrawFunds`, `try sendFundsToBorrower`) runs. -/
def w4 : ContractState :=
  ContractState.writeMap (ContractState.writeAddrSlot w1 228 cdo) 0 cdo 1000

/-- The Bool form of `InterestSpec`. -/
def specHolds (s s' : ContractState) : Bool :=
  decide ((s'.readSlot expectedEpochInterestSlot).val =
      ParetoCreditVault.Audit.Spec.startEpochExpectedInterest
        (s.readSlot pendingWithdrawFeesSlot).val (navOf s) (aprOf s)
        (s.readSlot epochDurationSlot).val (adjustmentOf s)) &&
  decide (adjustmentOf s' = 0)

/-- Epoch bookkeeping of the same run: `isEpochRunning = 1` and
`epochEndDate = now + epochDuration` (L244, L266). -/
def bookkeepingHolds (s s' : ContractState) : Bool :=
  decide ((s'.readSlot isEpochRunningSlot).val = 1) &&
  decide ((s'.readSlot epochEndDateSlot).val =
    s.blockTimestamp.val + (s.readSlot epochDurationSlot).val)

/-- The generated `startEpoch` run on `s` succeeds and its post-state
satisfies the start formula and the bookkeeping checks. -/
def runCheck (s : ContractState) : Bool :=
  match (IdleCDOEpochVariant.startEpoch ctx).run s with
  | .success () s' => specHolds s s' && bookkeepingHolds s s'
  | .revert _ _ => false

/-- Build-log diagnostics of a witness run. -/
def describe (label : String) (s : ContractState) : String :=
  match (IdleCDOEpochVariant.startEpoch ctx).run s with
  | .success () s' =>
      s!"{label}: success; pre nav={navOf s} apr={aprOf s} fees={(s.readSlot pendingWithdrawFeesSlot).val} adj={adjustmentOf s} duration={(s.readSlot epochDurationSlot).val}; post expected={(s'.readSlot expectedEpochInterestSlot).val} adj={adjustmentOf s'} running={(s'.readSlot isEpochRunningSlot).val} endDate={(s'.readSlot epochEndDateSlot).val} allowInstant={(s'.readSlot allowInstantWithdrawSlot).val} balCdo={(s'.readMap 0 cdo).val} balBorrower30={(s'.readMap 0 (30 : Address)).val}; spec={specHolds s s'} bookkeeping={bookkeepingHolds s s'}"
  | .revert msg _ => s!"{label}: revert {msg}"

#eval describe "W1" w1
#eval describe "W2" w2
#eval describe "W3" w3
#eval describe "W4" w4

theorem w1_check : runCheck w1 = true := by decide
theorem w2_check : runCheck w2 = true := by decide
theorem w3_check : runCheck w3 = true := by decide
theorem w4_check : runCheck w4 = true := by decide

theorem specHolds_sound {s s' : ContractState} (h : specHolds s s' = true) : InterestSpec s s' := by
  unfold specHolds at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold InterestSpec ParetoCreditVault.Audit.Spec.CorrectEpochInterest
  exact h

/-- A Bool witness lifts to the existential statement of the start fragment. -/
theorem meets_spec_of_check {s : ContractState} (h : runCheck s = true) :
    ∃ s', (IdleCDOEpochVariant.startEpoch ctx).run s = ContractResult.success () s' ∧
      InterestSpec s s' := by
  unfold runCheck at h
  revert h
  match hr : (IdleCDOEpochVariant.startEpoch ctx).run s with
  | .success () s' =>
    intro h
    change (specHolds s s' && bookkeepingHolds s s') = true at h
    simp only [Bool.and_eq_true] at h
    exact ⟨s', hr, specHolds_sound h.1⟩
  | .revert _ _ =>
    intro h
    change false = true at h
    exact absurd h Bool.false_ne_true

theorem w1_meets_spec :
    ∃ s', (IdleCDOEpochVariant.startEpoch ctx).run w1 = ContractResult.success () s' ∧
      InterestSpec w1 s' := meets_spec_of_check w1_check
theorem w2_meets_spec :
    ∃ s', (IdleCDOEpochVariant.startEpoch ctx).run w2 = ContractResult.success () s' ∧
      InterestSpec w2 s' := meets_spec_of_check w2_check
theorem w3_meets_spec :
    ∃ s', (IdleCDOEpochVariant.startEpoch ctx).run w3 = ContractResult.success () s' ∧
      InterestSpec w3 s' := meets_spec_of_check w3_check
theorem w4_meets_spec :
    ∃ s', (IdleCDOEpochVariant.startEpoch ctx).run w4 = ContractResult.success () s' ∧
      InterestSpec w4 s' := meets_spec_of_check w4_check

/-- The start fragment of INTEREST-1 holds on the generated `startEpoch` for
the four witnesses (positive adjustment, clamped negative adjustment with the
pending fees still due, small negative adjustment, borrower-funding branch). -/
theorem start_records_expected_interest_on_witnesses :
    (∃ s', (IdleCDOEpochVariant.startEpoch ctx).run w1 = ContractResult.success () s' ∧ InterestSpec w1 s') ∧
    (∃ s', (IdleCDOEpochVariant.startEpoch ctx).run w2 = ContractResult.success () s' ∧ InterestSpec w2 s') ∧
    (∃ s', (IdleCDOEpochVariant.startEpoch ctx).run w3 = ContractResult.success () s' ∧ InterestSpec w3 s') ∧
    (∃ s', (IdleCDOEpochVariant.startEpoch ctx).run w4 = ContractResult.success () s' ∧ InterestSpec w4 s') :=
  ⟨w1_meets_spec, w2_meets_spec, w3_meets_spec, w4_meets_spec⟩

end ParetoCreditVault.Audit.Verity.Source.Interest1
