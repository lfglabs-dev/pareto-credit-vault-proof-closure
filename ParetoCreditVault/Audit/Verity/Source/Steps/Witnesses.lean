import ParetoCreditVault.Audit.Verity.Source.Steps.EpochDepositFrame

/-!
Non-vacuity witnesses for the success theorems of the Steps track (M3a): for each entry point a
concrete pre-state, on which the hypotheses of the success theorem hold (deployment wiring,
`RefinesPareto` for the faithful responder `Links.paretoCtx`, caller conditions) and the
generated body succeeds. Each success is a kernel evaluation (`decide`) of the generated model,
the pattern of `Source/Price1.lean`; the theorems then apply the general success theorems.
-/
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace ParetoCreditVault.Audit.Verity.Source.Steps.Witness
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Common.Exec

abbrev cdo : Address := (7 : Address)
abbrev strat : Address := (3 : Address)
abbrev tok : Address := (4 : Address)
abbrev user : Address := (9 : Address)
abbrev aa : Address := (1 : Address)
abbrev bb : Address := (2 : Address)
abbrev borrower : Address := (11 : Address)

/-- The faithful call context of the deployment. -/
abbrev ctx : Contracts.ExecutableCallContext := Links.paretoCtx cdo strat tok

def okB {α : Type} : ContractResult α → Bool
  | .success _ _ => true
  | .revert _ _ => false

theorem ok_of_okB {α : Type} {r : ContractResult α} (h : okB r = true) : ∃ v t, r = .success v t := by
  rcases r with ⟨v, t⟩ | ⟨m, t⟩
  · exact ⟨v, t, rfl⟩
  · simp [okB] at h

/-! ### Strategy witnesses (part 1) -/

/-- The strategy at `strat`, called by the CDO, with a running epoch (`epochEndDate` parked in
the CDO's world) and a funded CDO account. -/
def stratBase : ContractState :=
  let s1 := ContractState.writeAddrSlot Verity.defaultState IdleCreditVault.idleCDO.slot cdo
  let s2 := ContractState.writeAddrSlot s1 IdleCreditVault.token.slot tok
  let s3 := { s2 with thisAddress := strat, sender := cdo }
  let s4 := s3.writeSlot IdleCreditVault.unscaledApr.slot 5
  let s5 := Links.writeKey s4 (.map 101 cdo) 1000
  let s6 := s5.writeSlot 103 1000
  Links.writeKey s6 (.contractSlot cdo.toNat 290) 100

def stratWdCheck : Bool := okB ((IdleCreditVault.requestWithdraw ctx 10 user 10).run stratBase)
theorem stratWdCheck_true : stratWdCheck = true := by decide

/-- Non-vacuity of `strategy_requestWithdraw_success`. -/
theorem strategy_requestWithdraw_witness :
    ∃ v t, (IdleCreditVault.requestWithdraw ctx 10 user 10).run stratBase = .success v t ∧
      RefinesPareto ctx cdo strat tok ∧ stratBase.sender = cdo ∧ stratBase.thisAddress ≠ cdo := by
  obtain ⟨v, t, h⟩ := ok_of_okB stratWdCheck_true
  exact ⟨v, t, h, pareto_refines cdo strat tok, rfl, by decide⟩

def stratInstantCheck : Bool := okB ((IdleCreditVault.requestInstantWithdraw ctx 10 user).run stratBase)
theorem stratInstantCheck_true : stratInstantCheck = true := by decide

/-- Non-vacuity of `requestInstantWithdraw_success`. -/
theorem requestInstantWithdraw_witness :
    ∃ v t, (IdleCreditVault.requestInstantWithdraw ctx 10 user).run stratBase = .success v t := by
  obtain ⟨v, t, h⟩ := ok_of_okB stratInstantCheck_true
  exact ⟨v, t, h⟩

/-! ### CDO witnesses -/

/-- A CDO executing at `cdo`, wired to the strategy (= strategy token), the underlying and the
tranches; the depositor `user` holds and has approved underlying. -/
def cdoBase : ContractState :=
  let s0 := { Verity.defaultState with thisAddress := cdo, sender := user, blockTimestamp := 1000 }
  let s1 := s0.writeAddrSlot IdleCDOEpochVariant.AATranche.slot aa
  let s2 := s1.writeAddrSlot IdleCDOEpochVariant.BBTranche.slot bb
  let s3 := s2.writeAddrSlot IdleCDOEpochVariant.strategy.slot strat
  let s4 := s3.writeAddrSlot IdleCDOEpochVariant.strategyToken.slot strat
  let s5 := s4.writeAddrSlot IdleCDOEpochVariant.token.slot tok
  let s6 := s5.writeSlot IdleCDOEpochVariant.oneToken.slot 1000000
  let s7 := s6.writeSlot IdleCDOEpochVariant.fee.slot 10000
  let s8 := s7.writeSlot IdleCDOEpochVariant.trancheAPRSplitRatio.slot 100000
  let s9 := s8.writeSlot IdleCDOEpochVariant.priceAA.slot 1000000
  let s10 := s9.writeSlot IdleCDOEpochVariant.priceBB.slot 1000000
  let s11 := s10.writeSlot IdleCDOEpochVariant.isBBDepositEnabled.slot 1
  let t1 := Links.writeKey s11 (.scoped tok.toNat (.map 0 user)) 100000000
  let t2 := Links.writeKey t1 (.scoped tok.toNat (.map2 1 user cdo)) 100000000
  let t3 := Links.writeKey t2 (.scoped tok.toNat (.map2 1 cdo strat)) 100000000
  let g1 := Links.writeScopedAddr t3 strat 205 cdo
  let g2 := Links.writeScopedAddr g1 strat 204 tok
  let m1 := Links.writeScopedAddr g2 aa 5 cdo
  Links.writeScopedAddr m1 bb 5 cdo

theorem cdoBase_wired : CdoWired strat tok aa bb cdoBase :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def depAACheck : Bool := okB ((IdleCDOCreditVault.depositAA ctx 1000000).run cdoBase)
theorem depAACheck_true : depAACheck = true := by decide +kernel

/-- Non-vacuity of `depositAA_success`. -/
theorem depositAA_witness :
    ∃ v t, IdleCDOCreditVault.depositAA ctx 1000000 cdoBase = .success v t ∧
      RefinesPareto ctx cdoBase.thisAddress strat tok ∧ CdoWired strat tok aa bb cdoBase := by
  obtain ⟨v, t, h⟩ := ok_of_okB depAACheck_true
  exact ⟨v, t, run_success_iff.mp h, pareto_refines cdo strat tok, cdoBase_wired⟩

def depBBCheck : Bool := okB ((IdleCDOCreditVault.depositBB ctx 1000000).run cdoBase)
theorem depBBCheck_true : depBBCheck = true := by decide +kernel

/-- Non-vacuity of `depositBB_success`. -/
theorem depositBB_witness :
    ∃ v t, IdleCDOCreditVault.depositBB ctx 1000000 cdoBase = .success v t ∧
      RefinesPareto ctx cdoBase.thisAddress strat tok ∧ CdoWired strat tok aa bb cdoBase := by
  obtain ⟨v, t, h⟩ := ok_of_okB depBBCheck_true
  exact ⟨v, t, run_success_iff.mp h, pareto_refines cdo strat tok, cdoBase_wired⟩

/-- Epoch-variant CDO with a running epoch, a funded strategy and an AA holder. -/
def epochBase : ContractState :=
  let e1 := cdoBase.writeSlot IdleCDOEpochVariant.allowAAWithdrawRequest.slot 1
  let e2 := e1.writeSlot IdleCDOEpochVariant.allowBBWithdrawRequest.slot 1
  let e3 := e2.writeSlot IdleCDOEpochVariant.epochDuration.slot 100000
  let e4 := e3.writeSlot IdleCDOEpochVariant.bufferPeriod.slot 1000
  let e5 := e4.writeSlot IdleCDOEpochVariant.epochEndDate.slot 100000
  let e6 := e5.writeSlot IdleCDOEpochVariant.isEpochRunning.slot 1
  let n1 := Links.writeKey e6 (.scoped strat.toNat (.map 101 cdo)) 1000000000
  let n2 := Links.writeKey n1 (.contractSlot strat.toNat 103) 1000000000
  let n3 := n2.writeSlot IdleCDOEpochVariant.lastNAVAA.slot 1000000000
  let n4 := n3.writeContractSlot aa.toNat 2 1000000000
  let n5 := Links.writeKey n4 (.scoped aa.toNat (.map 0 user)) 1000000000
  let z1 := n5.writeContractSlot strat.toNat IdleCreditVault.lastApr.slot 5
  z1.writeContractSlot strat.toNat IdleCreditVault.unscaledApr.slot 5

theorem epochBase_wired : CdoWired strat tok aa bb epochBase :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem epochBase_keyring : epochBase.readAddrSlot keyringSlot = zeroAddress := by decide +kernel

def reqNormalCheck : Bool := okB ((IdleCDOEpochVariant.requestWithdraw ctx 500000000 aa).run epochBase)
theorem reqNormalCheck_true : reqNormalCheck = true := by decide +kernel

/-- Non-vacuity of `cdo_requestWithdraw_success` (normal, non-instant branch). -/
theorem cdo_requestWithdraw_witness :
    ∃ v t, IdleCDOEpochVariant.requestWithdraw ctx 500000000 aa epochBase = .success v t ∧
      ¬ instantTaken (epochPrelude epochBase strat tok) strat ∧
      RefinesPareto ctx epochBase.thisAddress strat tok ∧ CdoWired strat tok aa bb epochBase ∧
      epochBase.readAddrSlot keyringSlot = zeroAddress := by
  obtain ⟨v, t, h⟩ := ok_of_okB reqNormalCheck_true
  exact ⟨v, t, run_success_iff.mp h, by decide +kernel, pareto_refines cdo strat tok, epochBase_wired, epochBase_keyring⟩

/-- The instant-withdrawal branch: the last epoch APR exceeds the current one. -/
def epochInstant : ContractState :=
  (epochBase.writeSlot IdleCDOEpochVariant.lastEpochApr.slot 10).writeSlot
    IdleCDOEpochVariant.instantWithdrawAprDelta.slot 0

theorem epochInstant_wired : CdoWired strat tok aa bb epochInstant :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def reqInstantCheck : Bool := okB ((IdleCDOEpochVariant.requestWithdraw ctx 500000000 aa).run epochInstant)
theorem reqInstantCheck_true : reqInstantCheck = true := by decide +kernel

/-- Non-vacuity of `cdo_requestWithdraw_success` (instant branch). -/
theorem cdo_requestWithdraw_instant_witness :
    ∃ v t, IdleCDOEpochVariant.requestWithdraw ctx 500000000 aa epochInstant = .success v t ∧
      RefinesPareto ctx epochInstant.thisAddress strat tok ∧ CdoWired strat tok aa bb epochInstant ∧
      epochInstant.readAddrSlot keyringSlot = zeroAddress := by
  obtain ⟨v, t, h⟩ := ok_of_okB reqInstantCheck_true
  exact ⟨v, t, run_success_iff.mp h, pareto_refines cdo strat tok, epochInstant_wired, by decide +kernel⟩

/-- Mid-epoch deposit state: as `epochBase`, single-tranche AA-only (`isBBDepositEnabled = 0`)
with a borrower configured in the strategy. -/
def epochDD : ContractState :=
  (Links.writeScopedAddr epochBase strat 207 borrower).writeSlot
    IdleCDOEpochVariant.isBBDepositEnabled.slot 0

theorem epochDD_wired : CdoWired strat tok aa bb epochDD :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def ddCheck : Bool := okB ((IdleCDOEpochVariant.depositDuringEpoch ctx 1000000 aa).run epochDD)
theorem ddCheck_true : ddCheck = true := by decide +kernel

/-- Non-vacuity of `depositDuringEpoch_success`. -/
theorem depositDuringEpoch_witness :
    ∃ v t, IdleCDOEpochVariant.depositDuringEpoch ctx 1000000 aa epochDD = .success v t ∧
      RefinesPareto ctx epochDD.thisAddress strat tok ∧ CdoWired strat tok aa bb epochDD ∧
      epochDD.readAddrSlot keyringSlot = zeroAddress := by
  obtain ⟨v, t, h⟩ := ok_of_okB ddCheck_true
  exact ⟨v, t, run_success_iff.mp h, pareto_refines cdo strat tok, epochDD_wired, by decide +kernel⟩


/-! ### Witness: signed adjustment addition succeeds on negative stored adjustment (G28 resolved)

Solidity (`IdleCDOEpochVariant` L784) executes `interestForOverUnderPerformance += diff` in
checked `int256`. With G28 resolved, the generated model adds `(toInt256 adjustment)` and `diff`
with `addPanic` on `Int256` and stores `(toUint256 adjustmentNext)`, so `requestWithdraw` succeeds
both when the stored adjustment is `0` and when it is `-1` (`2^256 - 1`) and `diff = 25 > 0`. -/

/-- A state whose withdraw request produces `diff = 25 > 0` (AA holds half of the interest). -/
def wrapOk : ContractState :=
  let e1 := epochBase.writeSlot IdleCDOEpochVariant.trancheAPRSplitRatio.slot 50000
  let z1 := e1.writeContractSlot strat.toNat IdleCreditVault.lastApr.slot 3153600000000000
  let z2 := z1.writeContractSlot strat.toNat IdleCreditVault.unscaledApr.slot 3153600000000000
  let z3 := z2.writeContractSlot aa.toNat 2 1000000000000000000000
  Links.writeKey z3 (.scoped aa.toNat (.map 0 user)) 1000000000000000000000

/-- The same state with the adjustment already at `-1`. -/
def wrapNeg : ContractState :=
  wrapOk.writeSlot IdleCDOEpochVariant.interestForOverUnderPerformance.slot
    (Core.Uint256.ofNat (2 ^ 256 - 1))

def wrapOkCheck : Bool := okB ((IdleCDOEpochVariant.requestWithdraw ctx 500000000000000000000 aa).run wrapOk)
def wrapNegCheck : Bool := okB ((IdleCDOEpochVariant.requestWithdraw ctx 500000000000000000000 aa).run wrapNeg)

/-- Kernel-checked confirmation that both states succeed under signed `int256` addition (G28 resolved). -/
theorem requestWithdraw_adjustment_wrap_finding :
    wrapOkCheck = true ∧ wrapNegCheck = true ∧
    Core.Int256.safeAdd (Core.Int256.mk (Core.Uint256.ofNat (2 ^ 256 - 1))) (Core.Int256.mk 25) ≠ none := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end ParetoCreditVault.Audit.Verity.Source.Steps.Witness
