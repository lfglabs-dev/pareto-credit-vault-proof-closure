import ParetoCreditVault.Audit.Verity.Source.Steps.StopOverrideMint
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

/-- Literal generated APR0 pending/rate commit continuation. -/
def apr0Commit (_principal _adjPendingWithdrawFees _apr0NetInterest _expInterest : Uint256)
    (_ : PUnit) : Contract (Uint256 × Uint256) :=
          have __do_jp := fun y => do
            setStorage IdleCreditVault.apr0TotalPrincipal 0
            Pure.pure (_expInterest, _adjPendingWithdrawFees);
          if (_apr0NetInterest != 0) = true then do
            let _pendingWithdraws ←
              getStorage IdleCreditVault.pendingWithdraws
            let next ← Stdlib.Math.addPanic _pendingWithdraws _apr0NetInterest
            setStorage IdleCreditVault.pendingWithdraws next
            let _epochNumber ←
              getStorage IdleCreditVault.epochNumber
            let rateProd ← Stdlib.Math.mulPanic _apr0NetInterest 1000000000000000000
            let rate ← Stdlib.Math.divPanic rateProd _principal
            let y ←
              setMappingUint IdleCreditVault.apr0RateByEpoch
                  _epochNumber rate
            __do_jp y
          else do
            let y ← Pure.pure ()
            __do_jp y

/-- Literal generated APR0 allocation continuation. -/
def apr0Allocate (x : Contracts.ExecutableCallContext) (cdo : Address)
    (_principal _tvl _pendingFees _adjPendingWithdrawFees _expInterest : Uint256) : Contract (Uint256 × Uint256) :=
        have _apr0NetInterest := 0;
        have __do_jp := apr0Commit _principal;
        if (decide (_expInterest > 1) && decide (_expInterest > _pendingFees)) = true then do
          let _interestNetOfFees ← Stdlib.Math.subPanic _expInterest _pendingFees
          let _totalPrincipalForSplit ← Stdlib.Math.addPanic _tvl _principal
          if (_totalPrincipalForSplit != 0) = true then do
              let prod ← Stdlib.Math.mulPanic _interestNetOfFees _principal
              let _apr0InterestGross ← Stdlib.Math.divPanic prod _totalPrincipalForSplit
              if (_apr0InterestGross != 0) = true then do
                  let _fee ← IdleCreditVault._cdoFee x cdo
                  let feeProd ← Stdlib.Math.mulPanic _apr0InterestGross _fee
                  let _apr0Fee ←
                    Stdlib.Math.divPanic feeProd
                        IdleCreditVault.FULL_ALLOC
                  let net ← Stdlib.Math.subPanic _apr0InterestGross _apr0Fee
                  let adj ← Stdlib.Math.addPanic _adjPendingWithdrawFees _apr0Fee
                  let exp ← Stdlib.Math.subPanic _expInterest net
                  have _apr0NetInterest : Uint256 := net
                  have _adjPendingWithdrawFees : Uint256 := adj
                  have _expInterest : Uint256 := exp
                  let y ← Pure.pure PUnit.unit
                  __do_jp _adjPendingWithdrawFees _apr0NetInterest _expInterest y
                else do
                  let y ← Pure.pure ()
                  __do_jp _adjPendingWithdrawFees _apr0NetInterest _expInterest y
            else do
              let y ← Pure.pure ()
              __do_jp _adjPendingWithdrawFees _apr0NetInterest _expInterest y
        else do
          let y ← Pure.pure ()
          __do_jp _adjPendingWithdrawFees _apr0NetInterest _expInterest y

def apr0Entry : Contracts.ExecutableCallContext → Uint256 → Contract (Uint256 × Uint256) :=
fun x _interest => do
  IdleCreditVault._onlyIdleCDO
  let cdo ← getStorageAddr IdleCreditVault.idleCDO
  let _pendingFees ← IdleCreditVault._cdoPendingWithdrawFees x cdo
  let _tvl ← IdleCreditVault._cdoGetContractValue x cdo
  have _expInterest : Uint256 := _interest
  have __do_jp : Uint256 → PUnit.{1} → Contract (Uint256 × Uint256) := fun _expInterest _y =>
    have _adjPendingWithdrawFees := _pendingFees;
    do
    let _principal ← getStorage IdleCreditVault.apr0TotalPrincipal
    have __do_jp : Uint256 → Uint256 → Unit → Contract (Uint256 × Uint256) :=
      fun _adjPendingWithdrawFees _expInterest _y => do
      let _unscaledApr ← getStorage IdleCreditVault.unscaledApr
      have __do_jp : Uint256 → Uint256 → Unit → Contract (Uint256 × Uint256) :=
        fun _adjPendingWithdrawFees _expInterest _y =>
        apr0Allocate x cdo _principal _tvl _pendingFees _adjPendingWithdrawFees _expInterest
      if (_unscaledApr != 0) = true then do
          let y ← Contracts.revertCustomError "NotAllowed" []
          __do_jp _adjPendingWithdrawFees _expInterest y
        else do
          let y ← Pure.pure ()
          __do_jp _adjPendingWithdrawFees _expInterest y
    if (_principal == 0) = true then Pure.pure (_expInterest, _adjPendingWithdrawFees)
      else do
        let y ← Pure.pure ()
        __do_jp _adjPendingWithdrawFees _expInterest y
  if _interest > 1 then
      have _expInterest := _interest;
      do
      let y ← Pure.pure PUnit.unit
      __do_jp _expInterest y
    else do
      let expected ← IdleCreditVault._cdoExpectedEpochInterest x cdo
      have _expInterest : Uint256 := expected
      let y ← Pure.pure PUnit.unit
      __do_jp _expInterest y


theorem apr0Prepare_segments (ctx : Contracts.ExecutableCallContext) (interest : Uint256) :
    IdleCreditVault.prepareStopEpochWithApr0 ctx interest = apr0Entry ctx interest := by
  unfold IdleCreditVault.prepareStopEpochWithApr0
  have hid : (fun p : Uint256 × Uint256 =>
      match p with | (a, b) => (Pure.pure (a, b) : Contract (Uint256 × Uint256))) =
      (fun p => (Pure.pure p : Contract (Uint256 × Uint256))) := by
    funext p
    cases p
    rfl
  rw [hid]
  have hright (c : Contract (Uint256 × Uint256)) :
      (c >>= fun p => Pure.pure p) = c := by
    funext s
    simp only [Verity.bind, Bind.bind]
    cases c s <;> rfl
  rw [hright]
  simp only [IdleCreditVault.prepareStopEpochWithApr0Resolved, apr0Entry,
    apr0Allocate, apr0Commit, Bool.false_or, decide_eq_true_eq]

end ParetoCreditVault.Audit.Verity.Source.Steps
