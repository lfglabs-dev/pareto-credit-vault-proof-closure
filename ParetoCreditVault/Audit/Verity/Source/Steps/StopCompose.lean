import ParetoCreditVault.Audit.Verity.Source.Steps.StopFrame
import Lean
import ParetoCreditVault.Audit.Verity.Source.Steps.RequestCommon

/-!
Literal segments of the elaborated generated `_stopEpoch` body. Each definition
retains the generated join points. Continuations refer to the next segment;
`stopEpoch_segments` checks the complete unfolding against the generated model.
No generated definition is changed.
-/
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.StepsCdo

def stopS7 : Contracts.ExecutableCallContext →
  Verity.Uint256 →
    Bool →
      Verity.Address →
        Verity.Uint256 →
          Verity.Uint256 →
            Verity.Uint256 → Verity.Uint256 → Bool → Verity.Uint256 → Verity.Uint256 → Verity.Contract Unit :=
fun x _newApr _isRequestingAllFunds _strategy _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest
    _mintInterest _lossAmount _fees =>
  have _totalFees := _fees;
  have __do_jp := fun _totalFees y =>
    have netInterest := 0;
    have __do_jp := fun netInterest y => do
      Verity.setStorage IdleCDOEpochVariant.lastEpochInterest netInterest
      have __do_jp : Unit → Verity.Contract Unit := fun y => do
        let unscaled ← IdleCDOEpochVariant._getUnscaledApr _strategy
        Verity.setStorage IdleCDOEpochVariant.lastEpochApr unscaled
        IdleCDOEpochVariant._setScaledApr x _newApr
        Verity.setStorage IdleCDOEpochVariant.isEpochRunning 0
        Verity.setStorage IdleCDOEpochVariant.expectedEpochInterest 0
        Verity.setStorage IdleCDOEpochVariant.pendingWithdrawFees 0
        let _skipDefaultCheck ←
          Verity.getStorage IdleCDOEpochVariant.skipDefaultCheck
        have __do_jp : Unit → Verity.Contract Unit := fun y =>
          have __do_jp := fun y =>
            have __do_jp := fun y => do
              let accrued ← Verity.Stdlib.Math.SubPanic.subPanic _expectedInterest _totBorrowed
              Contracts.emit "AccrueInterest"
                  [Contracts.EventArg.word (Pure.pure accrued), Contracts.EventArg.word (Pure.pure _totalFees)]
              if (_lossAmount != 0) = Bool.true then do
                  IdleCDOEpochVariant._strategyBurnStrategyTokens x _strategy
                      _lossAmount
                  IdleCDOEpochVariant._forceUpdateAccounting x
                else Pure.pure ();
            if _isRequestingAllFunds = Bool.true then do
              Verity.setStorage IdleCDOEpochVariant.disableInstantWithdraw 1
              Verity.setStorage IdleCDOEpochVariant.epochDuration 0
              Verity.setStorage IdleCDOEpochVariant.epochEndDate 0
              let y ← Verity.setStorage IdleCDOEpochVariant.managementFee 0
              __do_jp y
            else do
              let y ← Pure.pure ()
              __do_jp y;
          if _isRequestingAllFunds = Bool.true then do
            let y ←
              Verity.setStorage IdleCDOEpochVariant.allowInstantWithdraw 1
            __do_jp y
          else do
            let y ←
              Verity.setStorage IdleCDOEpochVariant.allowInstantWithdraw 0
            __do_jp y
        if (_skipDefaultCheck == 0) = Bool.true then do
            IdleCDOEpochVariant._unpause
            Verity.setStorage IdleCDOEpochVariant.allowAAWithdrawRequest 1
            let y ←
              Verity.setStorage IdleCDOEpochVariant.allowBBWithdrawRequest 1
            __do_jp y
          else do
            let y ← Pure.pure ()
            __do_jp y
      if _mintInterest = Bool.true then do
          let y ← IdleCDOEpochVariant._depositInStrategy x 0
          __do_jp y
        else do
          let y ← IdleCDOEpochVariant._depositInStrategy x netInterest
          __do_jp y;
    if _grossInterest > _totalFees then do
      let n ← Verity.Stdlib.Math.SubPanic.subPanic _grossInterest _totalFees
      have netInterest : Verity.Uint256 := n
      let y ← Pure.pure PUnit.unit
      __do_jp netInterest y
    else
      have netInterest := 0;
      do
      let y ← Pure.pure PUnit.unit
      __do_jp netInterest y;
  if _mintInterest = Bool.true then
    have _totalFees := _fees;
    do
    let y ← Pure.pure PUnit.unit
    __do_jp _totalFees y
  else do
    let t ← Verity.Stdlib.Math.AddPanic.addPanic _fees _pendingWithdrawFees
    have _totalFees : Verity.Uint256 := t
    let y ← Pure.pure PUnit.unit
    __do_jp _totalFees y
def stopS6 : Contracts.ExecutableCallContext →
  Verity.Uint256 →
    Bool →
      Verity.Address →
        Verity.Uint256 →
          Verity.Uint256 → Verity.Uint256 → Verity.Uint256 → Bool → Verity.Uint256 → Verity.Contract Unit :=
fun x _newApr _isRequestingAllFunds _strategy _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest
    _mintInterest _lossAmount =>
  do
  let _ ← IdleCDOEpochVariant._updateAccounting x
  let _fees0 ← Verity.getStorage IdleCDOEpochVariant.unclaimedFees
  have _fees : Verity.Uint256 := _fees0
  have __do_jp : Verity.Uint256 → Unit → Verity.Contract Unit := fun _fees y => do
    let _unclaimedFees1 ← Verity.getStorage IdleCDOEpochVariant.unclaimedFees
    let remainingFees ← Verity.Stdlib.Math.SubPanic.subPanic _unclaimedFees1 _fees
    Verity.setStorage IdleCDOEpochVariant.unclaimedFees remainingFees
    stopS7 x _newApr _isRequestingAllFunds _strategy _pendingWithdrawFees
        _expectedInterest _totBorrowed _grossInterest _mintInterest _lossAmount _fees
  if _mintInterest = Bool.true then
      if (_fees != 0) = Bool.true then do
        let feeReceiverAmount ← IdleCDOEpochVariant._feeReceiverAmount _fees
        let _feeReceiver ←
          Verity.getStorageAddr IdleCDOEpochVariant.feeReceiver
        let _AATranche ← Verity.getStorageAddr IdleCDOEpochVariant.AATranche
        have __do_jp : PUnit.{1} → Verity.Contract Unit := fun y => do
          let _owner ← IdleCDOEpochVariant.owner
          let ownerAmount ← Verity.Stdlib.Math.SubPanic.subPanic _fees feeReceiverAmount
          let _ ←
            IdleCDOEpochVariant._mintSharesAtCurrPrice x ownerAmount _owner
                _AATranche
          let ratio ← IdleCDOEpochVariant._getAARatio x Bool.true
          let y ← IdleCDOEpochVariant._updateSplitRatio ratio
          __do_jp _fees y
        if (feeReceiverAmount != 0) = Bool.true then do
            let _ ←
              IdleCDOEpochVariant._mintSharesAtCurrPrice x feeReceiverAmount
                  _feeReceiver _AATranche
            let y ← Pure.pure PUnit.unit
            __do_jp y
          else do
            let y ← Pure.pure ()
            __do_jp y
      else do
        let y ← Pure.pure ()
        __do_jp _fees y
    else
      have _availableForFees := 0;
      have __do_jp := fun _availableForFees _fees y =>
        have __do_jp := fun _fees y => do
          let y ← IdleCDOEpochVariant._transferFeeUnderlyings x _fees
          __do_jp _fees y;
        if _fees > _availableForFees then
          have _fees := _availableForFees;
          do
          let y ← Pure.pure PUnit.unit
          __do_jp _fees y
        else do
          let y ← Pure.pure ()
          __do_jp _fees y;
      if _grossInterest > _pendingWithdrawFees then do
        let a ← Verity.Stdlib.Math.SubPanic.subPanic _grossInterest _pendingWithdrawFees
        have _availableForFees : Verity.Uint256 := a
        let y ← Pure.pure PUnit.unit
        __do_jp _availableForFees _fees y
      else
        have _availableForFees := 0;
        do
        let y ← Pure.pure PUnit.unit
        __do_jp _availableForFees _fees y
def stopS5 : Contracts.ExecutableCallContext →
  Verity.Uint256 →
    Bool →
      Verity.Address →
        Verity.Uint256 →
          Verity.Uint256 →
            Verity.Uint256 →
              Verity.Uint256 → Bool → Verity.Uint256 → Verity.Uint256 → Verity.Uint256 → Verity.Contract Unit :=
fun x _newApr _isRequestingAllFunds _strategy _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest
    _mintInterest _pendingWithdraws _lossAmount _isProgrammableBorrower =>
  do
  IdleCDOEpochVariant._strategyCollectWithdrawFunds x _strategy
      _pendingWithdraws
  have __do_jp : Unit → Verity.Contract Unit := fun y =>
    have __do_jp := fun y =>
      have __do_jp := fun y => do
        let _interestForPerf ← Verity.Stdlib.Math.SubPanic.subPanic _grossInterest _pendingWithdrawFees
        let _unclaimedForPerf ← Verity.getStorage IdleCDOEpochVariant.unclaimedFees
        let _openingFees ← Verity.getStorage IdleCDOEpochVariant.openingUnclaimedFees
        let _epochMgmtFees ← Verity.Stdlib.Math.SubPanic.subPanic _unclaimedForPerf _openingFees
        let _perfFees ← IdleCDOEpochVariant._performanceFee _interestForPerf _epochMgmtFees
        let _nextUnclaimedFees ← Verity.Stdlib.Math.AddPanic.addPanic _unclaimedForPerf _perfFees
        Verity.setStorage IdleCDOEpochVariant.unclaimedFees _nextUnclaimedFees
        have __do_jp : Unit → Verity.Contract Unit := fun y =>
          stopS6 x _newApr _isRequestingAllFunds _strategy
            _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest _mintInterest _lossAmount
        if _mintInterest = Bool.true then
          have __do_jp := fun y => do
            let _unclaimedFees0 ←
              Verity.getStorage IdleCDOEpochVariant.unclaimedFees
            let withFees ← Verity.Stdlib.Math.AddPanic.addPanic _unclaimedFees0 _pendingWithdrawFees
            let y ←
              Verity.setStorage IdleCDOEpochVariant.unclaimedFees withFees
            __do_jp y;
          if (_grossInterest != 0) = Bool.true then do
            let y ←
              IdleCDOEpochVariant._strategyMintStrategyTokens x _strategy
                  _grossInterest
            __do_jp y
          else do
            let y ← Pure.pure ()
            __do_jp y
        else do
          let y ← Pure.pure ()
          __do_jp y;
      if _isRequestingAllFunds = Bool.true then do
        let y ←
          IdleCDOEpochVariant._transferUnderlyings x _strategy _totBorrowed
        __do_jp y
      else do
        let y ← Pure.pure ()
        __do_jp y;
    if _mintInterest = Bool.true then do
      let y ← Pure.pure ()
      __do_jp y
    else do
      let y ←
        IdleCDOEpochVariant._transferFeeUnderlyings x _pendingWithdrawFees
      __do_jp y
  if (_mintInterest && _isProgrammableBorrower != 0) = Bool.true then do
      let b ← IdleCDOEpochVariant._borrower
      let y ← IdleCDOEpochVariant._borrowerSettleBorrowerInterest x b
      __do_jp y
    else do
      let y ← Pure.pure ()
      __do_jp y
def stopS4 : Contracts.ExecutableCallContext →
  Verity.Uint256 →
    Bool →
      Verity.Address →
        Verity.Uint256 →
          Verity.Uint256 →
            Verity.Uint256 →
              Verity.Uint256 →
                Bool →
                  Verity.Uint256 →
                    Verity.Uint256 → Verity.Uint256 → Verity.Uint256 → Verity.Uint256 → Verity.Contract Unit :=
fun x _newApr _isRequestingAllFunds _strategy _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest
    _mintInterest _amountToPullFromBorrower _pendingWithdraws _lossAmount _isProgrammableBorrower toPull =>
  (IdleCDOEpochVariant.getFundsFromBorrower x toPull).selfCall.tryWith
    (fun x_1 =>
      stopS5 x _newApr _isRequestingAllFunds _strategy _pendingWithdrawFees
        _expectedInterest _totBorrowed _grossInterest _mintInterest _pendingWithdraws _lossAmount
        _isProgrammableBorrower)
    fun x_1 => do
    let requested ← Verity.Stdlib.Math.AddPanic.addPanic _amountToPullFromBorrower _pendingWithdraws
    IdleCDOEpochVariant._handleBorrowerDefault x requested
def stopS3 : Contracts.ExecutableCallContext →
  Verity.Uint256 →
    Bool →
      Verity.Address →
        Verity.Uint256 →
          Verity.Uint256 →
            Verity.Uint256 →
              Verity.Uint256 → Bool → Verity.Uint256 → Verity.Uint256 → Verity.Uint256 → Verity.Contract Unit :=
fun x _newApr _isRequestingAllFunds _strategy _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest
    _mintInterest _amountToPullFromBorrower _pendingWithdraws _lossAmount =>
  do
  let _isProgrammableBorrower ←
    Verity.getStorage IdleCDOEpochVariant.isProgrammableBorrower
  have borrowerDefaulted : ℕ := 0
  have __do_jp : ℕ → Unit → Verity.Contract Unit := fun borrowerDefaulted y => do
    let toPull ← Verity.Stdlib.Math.AddPanic.addPanic _amountToPullFromBorrower _pendingWithdraws
    if (borrowerDefaulted != 0) = Bool.true then Pure.pure ()
      else
        stopS4 x _newApr _isRequestingAllFunds _strategy
          _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest _mintInterest _amountToPullFromBorrower
          _pendingWithdraws _lossAmount _isProgrammableBorrower toPull
  if (_isProgrammableBorrower != 0) = Bool.true then do
      let b ← IdleCDOEpochVariant._borrower
      let requested ← Verity.Stdlib.Math.AddPanic.addPanic _amountToPullFromBorrower _pendingWithdraws
      let ok ←
        IdleCDOEpochVariant._borrowerOnStopEpoch x b requested
            _isRequestingAllFunds
      if ok = Bool.true then do
          let y ← Pure.pure ()
          __do_jp borrowerDefaulted y
        else do
          IdleCDOEpochVariant._handleBorrowerDefault x requested
          have borrowerDefaulted : ℕ := 1
          let y ← Pure.pure PUnit.unit
          __do_jp borrowerDefaulted y
    else do
      let y ← Pure.pure ()
      __do_jp borrowerDefaulted y
def stopS2 : Contracts.ExecutableCallContext →
  Verity.Uint256 →
    Verity.Uint256 →
      Bool →
        Verity.Address →
          Verity.Uint256 →
            Verity.Uint256 →
              Verity.Uint256 →
                Verity.Uint256 →
                  Verity.Uint256 → Bool → Verity.Uint256 → Verity.Uint256 → PUnit.{1} → Verity.Contract Unit :=
fun x _newApr _lossAmount0 _isRequestingAllFunds _strategy _interest _pendingWithdrawFees _expectedInterest _totBorrowed
    _grossInterest _mintInterest _amountToPullFromBorrower _pendingWithdraws y => do
  IdleCDOEpochVariant._accrueManagementFee x
  Verity.setStorage IdleCDOEpochVariant.expectedEpochInterest _grossInterest
  Verity.setStorage IdleCDOEpochVariant.pendingWithdrawFees
      _pendingWithdrawFees
  let __discr ←
    IdleCDOEpochVariant._strategyPreviewLossAdjustedWithdrawFunds x
        _strategy _lossAmount0
  match __discr with
    | (pendingToFund, activeLoss) =>
      have _pendingWithdraws := pendingToFund;
      have _lossAmount := activeLoss;
      stopS3 x _newApr _isRequestingAllFunds _strategy
        _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest _mintInterest _amountToPullFromBorrower
        _pendingWithdraws _lossAmount
def stopS1 : Contracts.ExecutableCallContext →
  Verity.Uint256 → Verity.Uint256 → Verity.Uint256 → Bool → Verity.Address → Verity.Uint256 → Verity.Contract Unit :=
fun x _newApr _interest0 _lossAmount0 _isRequestingAllFunds _strategy _pendingWithdrawFees => do
  let beforeStop ← IdleCDOEpochVariant._beforeStopEpoch _isRequestingAllFunds
  have _totBorrowed : Verity.Uint256 := beforeStop
  IdleCDOEpochVariant._skimDonatedAssets x
  have __do_jp : Unit → Verity.Contract Unit := fun y => do
    let resolved ← IdleCDOEpochVariant._resolveStopEpochInterest _interest0
    have _interest : Verity.Uint256 := resolved
    have __do_jp_cap : Unit → Verity.Contract Unit := fun y => do
      let _isProg2 ← Verity.getStorage IdleCDOEpochVariant.isProgrammableBorrower
      let __discr ←
        IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved x _strategy
            _interest (_isProg2 != 0)
      match __discr with
        | (prepared, adjustedFees) =>
          have _expectedInterest := prepared;
          have _pendingWithdrawFees := adjustedFees;
          do
          let _pendingWithdraws0 ←
            IdleCDOEpochVariant._strategyPendingWithdraws _strategy
          have _pendingWithdraws : Verity.Uint256 := _pendingWithdraws0
          have _grossInterest : Verity.Uint256 := _expectedInterest
          have __do_jp : Verity.Uint256 → Verity.Uint256 → Verity.Uint256 → PUnit.{1} → Verity.Contract Unit :=
            fun _expectedInterest _pendingWithdraws _totBorrowed y => do
            let _isInterestMinted ←
              Verity.getStorage IdleCDOEpochVariant.isInterestMinted
            have _mintInterest : Bool := _isInterestMinted != 0 && _isRequestingAllFunds == Bool.false
            have _amountToPullFromBorrower : Verity.Uint256 := _expectedInterest
            have __do_jp : Verity.Uint256 → Verity.Uint256 → PUnit.{1} → Verity.Contract Unit :=
              stopS2 x _newApr _lossAmount0 _isRequestingAllFunds _strategy
                _interest _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest _mintInterest
            if _mintInterest = Bool.true then
                have _amountToPullFromBorrower := 0;
                do
                let y ← Pure.pure PUnit.unit
                __do_jp _amountToPullFromBorrower _pendingWithdraws y
              else do
                let y ← Pure.pure ()
                __do_jp _amountToPullFromBorrower _pendingWithdraws y
          if _isRequestingAllFunds = Bool.true then do
              let _strategyToken ←
                Verity.getStorageAddr IdleCDOEpochVariant.strategyToken
              let strategyTokenBalance ←
                IdleCDOEpochVariant._contractTokenBalance x _strategyToken
              let tb ← Verity.Stdlib.Math.AddPanic.addPanic _totBorrowed strategyTokenBalance
              have _totBorrowed : Verity.Uint256 := tb
              let ei ← Verity.Stdlib.Math.AddPanic.addPanic _expectedInterest _totBorrowed
              have _expectedInterest : Verity.Uint256 := ei
              let y ← Pure.pure PUnit.unit
              __do_jp _expectedInterest _pendingWithdraws _totBorrowed y
            else do
              let y ← Pure.pure ()
              __do_jp _expectedInterest _pendingWithdraws _totBorrowed y
    if (_isRequestingAllFunds == Bool.false && Decidable.decide (_interest > 1)) = Bool.true then do
      let _maxApr ← IdleCDOEpochVariant._strategyMaxApr _strategy
      if (_maxApr != 0) = Bool.true then do
          let contractValue ← IdleCDOEpochVariant.getContractValue x
          let apr0Principal ← IdleCDOEpochVariant._strategyApr0TotalPrincipal _strategy
          let capBase ← Verity.Stdlib.Math.AddPanic.addPanic contractValue apr0Principal
          let cap ← IdleCDOEpochVariant._calcInterestWithApr capBase _maxApr
          let capWithFees ← Verity.Stdlib.Math.AddPanic.addPanic cap _pendingWithdrawFees
          let y ← IdleCDOEpochVariant._checkNotAllowed (Decidable.decide (_interest > capWithFees))
          __do_jp_cap y
        else do
          let y ← Pure.pure ()
          __do_jp_cap y
    else do
      let y ← Pure.pure ()
      __do_jp_cap y
  if (_lossAmount0 != 0) = Bool.true then do
    IdleCDOEpochVariant._checkNotAllowed (_interest0 != 0)
    let singleFixedLoss ← IdleCDOEpochVariant._isSingleTrancheFixedRate _strategy
    if singleFixedLoss = Bool.true then do
      let y ← Pure.pure ()
      __do_jp y
    else do
      let y ← Verity.setStorage IdleCDOEpochVariant.expectedEpochInterest _pendingWithdrawFees
      __do_jp y
  else do
    let y ← Pure.pure ()
    __do_jp y
def stopS0 : Contracts.ExecutableCallContext →
  Verity.Uint256 → Verity.Uint256 → Verity.Uint256 → Verity.Contract Unit :=
fun x _newApr _interest0 _lossAmount0 => do
  IdleCDOEpochVariant._checkOnlyOwnerOrManager
  have _isRequestingAllFunds : Bool := _interest0 == 1
  IdleCDOEpochVariant._checkProgrammableBorrowerMode
  let _strategy ← Verity.getStorageAddr IdleCDOEpochVariant.strategy
  let _pendingWithdrawFees0 ←
    Verity.getStorage IdleCDOEpochVariant.pendingWithdrawFees
  have _pendingWithdrawFees : Verity.Uint256 := _pendingWithdrawFees0
  let _isEpochRunning ← Verity.getStorage IdleCDOEpochVariant.isEpochRunning
  let now ← Verity.blockTimestamp
  let _epochEndDate ← Verity.getStorage IdleCDOEpochVariant.epochEndDate
  have __do_jp : Verity.Uint256 → Unit → Verity.Contract Unit := fun _pendingWithdrawFees y =>
    have __do_jp := fun _pendingWithdrawFees y =>
      have _totBorrowed := 0;
      stopS1 x _newApr _interest0 _lossAmount0 _isRequestingAllFunds
        _strategy _pendingWithdrawFees;
    if _interest0 > 1 then do
      let singleFixed ← IdleCDOEpochVariant._isSingleTrancheFixedRate _strategy
      have minOverrideInterest : Verity.Uint256 := _pendingWithdrawFees
      have __do_jp_1 : Verity.Uint256 → PUnit.{1} → Verity.Contract Unit := fun minOverrideInterest y =>
        if _interest0 < minOverrideInterest then do
          let y ← Contracts.revertCustomError "NotAllowed" []
          __do_jp _pendingWithdrawFees y
        else do
          let currentApr ← IdleCDOEpochVariant._getUnscaledApr _strategy
          let y ← IdleCDOEpochVariant._checkNotAllowed (_newApr != currentApr)
          __do_jp _pendingWithdrawFees y
      if singleFixed = Bool.true then do
        let _expectedEpochInterest0 ← Verity.getStorage IdleCDOEpochVariant.expectedEpochInterest
        have minOverrideInterest : Verity.Uint256 := _expectedEpochInterest0
        let y ← Pure.pure PUnit.unit
        __do_jp_1 minOverrideInterest y
      else do
        let y ← Pure.pure ()
        __do_jp_1 minOverrideInterest y
    else do
      let y ← Pure.pure ()
      __do_jp _pendingWithdrawFees y
  if (_isEpochRunning == 0 || Decidable.decide (now < _epochEndDate)) = Bool.true then do
      let y ← Contracts.revertCustomError "NotAllowed" []
      __do_jp _pendingWithdrawFees y
    else do
      let pendingInstant ← IdleCDOEpochVariant._pendingInstant
      let y ← IdleCDOEpochVariant._checkNotAllowed (pendingInstant != 0)
      __do_jp _pendingWithdrawFees y


set_option maxRecDepth 10000 in
/-- The segment composition is definitionally the generated function. -/
theorem stopEpoch_segments (ctx : Contracts.ExecutableCallContext)
    (apr interest loss : Uint256) :
    IdleCDOEpochVariant._stopEpoch ctx apr interest loss = stopS0 ctx apr interest loss := by
  rfl

open Lean Meta Elab Tactic
elab "stop_zeta_scalar" : tactic => do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let args := target.getAppArgs
  let c := args.back!.consumeMData
  unless c.isLet do throwError "no scalar let"
  let vt ← whnf (← inferType c.letValue!)
  if vt.isForall then throwError "function let"
  let newC := c.letBody!.instantiate1 c.letValue!
  let newT := mkAppN target.getAppFn (args.set! (args.size - 1) newC)
  let goal ← getMainGoal
  let goal ← goal.replaceTargetDefEq newT
  replaceMainGoal [goal]

private partial def stopHead (e : Expr) : Expr :=
  match e with
  | .app f _ => stopHead f
  | .mdata _ a => stopHead a
  | _ => e
set_option hygiene false in
/-- Handle one top-level join point of a `Hoare` goal: lift it to a local
definition `jp`, prove its body once (first goal, `jp` unfolded), and use the
resulting hypothesis at its call sites (second goal, `jp` opaque). -/
macro "stop_jp_strict" : tactic => `(tactic| (lift_lets; extract_lets jp; first
  | (refine ParetoCreditVault.Audit.Common.Exec.Hoare.jp1 (j := jp) ?_ ?_; (on_goal 2 => (intro hjp; clear_value jp)); (on_goal 1 => (intro _; dsimp -zeta only [jp])))
  | (refine ParetoCreditVault.Audit.Common.Exec.Hoare.jp2 (j := jp) ?_ ?_; (on_goal 2 => (intro hjp; clear_value jp)); (on_goal 1 => (intro _ _; dsimp -zeta only [jp])))
  | (refine ParetoCreditVault.Audit.Common.Exec.Hoare.jp3 (j := jp) ?_ ?_; (on_goal 2 => (intro hjp; clear_value jp)); (on_goal 1 => (intro _ _ _; dsimp -zeta only [jp])))
  | (refine ParetoCreditVault.Audit.Common.Exec.Hoare.jp4 (j := jp) ?_ ?_; (on_goal 2 => (intro hjp; clear_value jp)); (on_goal 1 => (intro _ _ _ _; dsimp -zeta only [jp])))
  | (refine ParetoCreditVault.Audit.Common.Exec.Hoare.jp5 (j := jp) ?_ ?_; (on_goal 2 => (intro hjp; clear_value jp)); (on_goal 1 => (intro _ _ _ _ _; dsimp -zeta only [jp])))))




elab "stop_guarded_jp" : tactic => do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := target.getAppArgs.back!.consumeMData
  unless c.isLet do throwError "no join"
  let t ← inferType c.letValue!
  unless t.isForall do throwError "scalar let"
  evalTactic (← `(tactic| stop_jp_strict))

elab "stop_structural" : tactic => do
  let target ← getMainTarget
  unless target.getAppFn.isConstOf ``Hoare do throwError "not Hoare"
  let c := target.getAppArgs.back!.consumeMData
  let h := stopHead c
  unless h.isConst do throwError "not application"
  if h.constName! == ``Bind.bind || h.constName! == ``Verity.bind then
    let bound := c.getAppArgs[c.getAppArgs.size - 2]!
    if (stopHead bound).isConstOf ``Verity.getStorageAddr then
      evalTactic (← `(tactic| refine Hoare.bindAddr _ (fun a ha => ?_)))
    else
      let bt ← inferType bound
      if bt.getAppArgs.size > 0 && bt.getAppArgs.back!.getAppFn.isConstOf ``Prod then
        evalTactic (← `(tactic| refine Hoare.bind' ?_ (fun ⟨p, q⟩ => ?_)))
      else
        evalTactic (← `(tactic| refine Hoare.bind' ?_ (fun _ => ?_)))
  else if h.constName! == ``ite then
    evalTactic (← `(tactic| refine Hoare.ite' ?_ ?_))
  else throwError "not structural"

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem stopS7_frame {strat tok aa : Address}
    (x : Contracts.ExecutableCallContext)
    (_newApr : Verity.Uint256)
    (_isRequestingAllFunds : Bool)
    (_strategy : Verity.Address)
    (_pendingWithdrawFees : Verity.Uint256)
    (_expectedInterest : Verity.Uint256)
    (_totBorrowed : Verity.Uint256)
    (_grossInterest : Verity.Uint256)
    (_mintInterest : Bool)
    (_lossAmount : Verity.Uint256)
    (_fees : Verity.Uint256)
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ _strategy = s.readAddrSlot strategySlot) :
    Hoare (stopFrm strat tok aa stopKeep) (stopS7 x _newApr _isRequestingAllFunds _strategy _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest _mintInterest _lossAmount _fees) := by
  simp -zeta only [stopS7]
  repeat' (first
    | stop_zeta_scalar
    | stop_guarded_jp
    | stop_structural
    | exact stop_depositInStrategy_frame _ _
    | exact stop_getUnscaledApr_frame _
    | exact stop_of_cdo (stopEpoch_setScaledApr_frame _ _ _ _ _)
    | exact stop_unpause_frame
    | exact stop_burnStrategy_frame _ _ _ ha
    | exact stop_forceUpdateAccounting_frame _
    | stop_slot
    | apply_assumption
    | hoare_step)


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
theorem stopS6_frame {strat tok aa : Address}
    (x : Contracts.ExecutableCallContext)
    (_newApr : Verity.Uint256)
    (_isRequestingAllFunds : Bool)
    (_strategy : Verity.Address)
    (_pendingWithdrawFees : Verity.Uint256)
    (_expectedInterest : Verity.Uint256)
    (_totBorrowed : Verity.Uint256)
    (_grossInterest : Verity.Uint256)
    (_mintInterest : Bool)
    (_lossAmount : Verity.Uint256)
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ _strategy = s.readAddrSlot strategySlot) :
    Hoare (stopFrm strat tok aa stopKeep) (stopS6 x _newApr _isRequestingAllFunds _strategy _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest _mintInterest _lossAmount) := by
  simp -zeta only [stopS6]
  repeat' (first
    | stop_zeta_scalar
    | stop_guarded_jp
    | stop_structural
    | (apply stopS7_frame; exact ha)
    | exact stop_updateAccounting_frame _
    | exact stop_of_cdo (stopEpoch_feeReceiverAmount_frame _ _ _ _)
    | exact stop_mintSharesAtCurrPrice_frame _ _ _ _ (by assumption)
    | exact stop_owner_frame
    | exact stop_getAARatio_frame _ _
    | exact stop_updateSplitRatio_frame _
    | exact stop_transferFeeUnderlyings_frame _ _
    | stop_slot
    | apply_assumption
    | hoare_step)


theorem stop_performanceFee_frame {strat tok aa : Address} (interest management : Uint256) :
    Hoare (stopFrm strat tok aa stopKeep) (IdleCDOEpochVariant._performanceFee interest management) := by
  apply stop_of_cdo
  simp -zeta only [IdleCDOEpochVariant._performanceFee]
  repeat' (first | hoare_jp | hoare_step)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem stopS5_frame {strat tok aa : Address}
    (x : Contracts.ExecutableCallContext)
    (_newApr : Verity.Uint256)
    (_isRequestingAllFunds : Bool)
    (_strategy : Verity.Address)
    (_pendingWithdrawFees : Verity.Uint256)
    (_expectedInterest : Verity.Uint256)
    (_totBorrowed : Verity.Uint256)
    (_grossInterest : Verity.Uint256)
    (_mintInterest : Bool)
    (_pendingWithdraws : Verity.Uint256)
    (_lossAmount : Verity.Uint256)
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ _strategy = s.readAddrSlot strategySlot)
    : Hoare (stopFrm strat tok aa stopKeep) (stopS5 x _newApr _isRequestingAllFunds _strategy _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest _mintInterest _pendingWithdraws _lossAmount 0) := by
  simp -zeta only [stopS5]
  simp -zeta only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  repeat' (first
    | stop_zeta_scalar
    | stop_guarded_jp
    | stop_structural
    | (apply stopS6_frame; exact ha)
    | exact stop_performanceFee_frame _ _
    | exact stop_collect_frame _ _ _ ha
    | exact stop_transferFeeUnderlyings_frame _ _
    | exact stop_transferUnderlyings_frame _ _ _
    | exact stop_mintStrategy_frame _ _ _ ha
    | stop_slot
    | apply_assumption
    | hoare_step)


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem stopS4_frame {strat tok aa : Address}
    (x : Contracts.ExecutableCallContext)
    (_newApr : Verity.Uint256)
    (_isRequestingAllFunds : Bool)
    (_strategy : Verity.Address)
    (_pendingWithdrawFees : Verity.Uint256)
    (_expectedInterest : Verity.Uint256)
    (_totBorrowed : Verity.Uint256)
    (_grossInterest : Verity.Uint256)
    (_mintInterest : Bool)
    (_amountToPullFromBorrower : Verity.Uint256)
    (_pendingWithdraws : Verity.Uint256)
    (_lossAmount : Verity.Uint256)
    (toPull : Verity.Uint256)
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ _strategy = s.readAddrSlot strategySlot)
    : Hoare (stopFrm strat tok aa stopKeep) (stopS4 x _newApr _isRequestingAllFunds _strategy _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest _mintInterest _amountToPullFromBorrower _pendingWithdraws _lossAmount 0 toPull) := by
  simp -zeta only [stopS4]
  repeat' (first
    | stop_zeta_scalar
    | stop_guarded_jp
    | stop_structural
    | (apply stopS5_frame; exact ha)
    | exact stop_selfCall (stop_getFunds_frame _ _)
    | exact stop_handleDefault_frame _ _
    | (refine Hoare.tryWith' ?_ (fun _ => ?_) (fun _ => ?_))
    | stop_slot
    | apply_assumption
    | hoare_step)


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem stopS3_frame {strat tok aa : Address}
    (x : Contracts.ExecutableCallContext)
    (_newApr : Verity.Uint256)
    (_isRequestingAllFunds : Bool)
    (_strategy : Verity.Address)
    (_pendingWithdrawFees : Verity.Uint256)
    (_expectedInterest : Verity.Uint256)
    (_totBorrowed : Verity.Uint256)
    (_grossInterest : Verity.Uint256)
    (_mintInterest : Bool)
    (_amountToPullFromBorrower : Verity.Uint256)
    (_pendingWithdraws : Verity.Uint256)
    (_lossAmount : Verity.Uint256)
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ _strategy = s.readAddrSlot strategySlot)
    : Hoare (stopFrm strat tok aa stopKeep) (stopS3 x _newApr _isRequestingAllFunds _strategy _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest _mintInterest _amountToPullFromBorrower _pendingWithdraws _lossAmount) := by
  simp -zeta only [stopS3]
  apply stop_bind_pb0
  simp -zeta only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  repeat' (first
    | stop_zeta_scalar
    | stop_guarded_jp
    | stop_structural
    | (apply stopS4_frame; exact ha)
    | stop_slot
    | apply_assumption
    | hoare_step)


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem stopS2_frame {strat tok aa : Address}
    (x : Contracts.ExecutableCallContext)
    (_newApr : Verity.Uint256)
    (_lossAmount0 : Verity.Uint256)
    (_isRequestingAllFunds : Bool)
    (_strategy : Verity.Address)
    (_interest : Verity.Uint256)
    (_pendingWithdrawFees : Verity.Uint256)
    (_expectedInterest : Verity.Uint256)
    (_totBorrowed : Verity.Uint256)
    (_grossInterest : Verity.Uint256)
    (_mintInterest : Bool)
    (_amountToPullFromBorrower : Verity.Uint256)
    (_pendingWithdraws : Verity.Uint256)
    (y : PUnit.{1})
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ _strategy = s.readAddrSlot strategySlot)
    : Hoare (stopFrm strat tok aa stopKeep) (stopS2 x _newApr _lossAmount0 _isRequestingAllFunds _strategy _interest _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest _mintInterest _amountToPullFromBorrower _pendingWithdraws y) := by
  simp -zeta only [stopS2]
  repeat' (first
    | stop_zeta_scalar
    | stop_guarded_jp
    | stop_structural
    | (apply stopS3_frame; exact ha)
    | exact stop_stratMaxApr_frame _
    | exact stop_of_cdo (stopEpoch_contractValue_frame _ _ _ _)
    | exact stop_calcInterestWithApr_frame _ _
    | exact stop_checkNotAllowed_frame _
    | exact stop_accrue_frame _
    | exact stop_preview_frame _ _ _
    | stop_slot
    | apply_assumption
    | hoare_step)


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem stopS1_frame {strat tok aa : Address}
    (x : Contracts.ExecutableCallContext)
    (_newApr : Verity.Uint256)
    (_interest0 : Verity.Uint256)
    (_lossAmount0 : Verity.Uint256)
    (_isRequestingAllFunds : Bool)
    (_strategy : Verity.Address)
    (_pendingWithdrawFees : Verity.Uint256)
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ _strategy = s.readAddrSlot strategySlot)
    : Hoare (stopFrm strat tok aa stopKeep) (stopS1 x _newApr _interest0 _lossAmount0 _isRequestingAllFunds _strategy _pendingWithdrawFees) := by
  simp -zeta only [stopS1]
  repeat' (first
    | stop_zeta_scalar
    | stop_guarded_jp
    | stop_structural
    | (apply stopS2_frame; exact ha)
    | exact stop_beforeStop_frame _
    | exact stop_skim_frame _
    | exact stop_isSingleTrancheFixedRate_frame _
    | exact stop_of_cdo (stopEpoch_resolveInterest_frame _ _ _ _)
    | exact stop_stratMaxApr_frame _
    | exact stop_of_cdo (stopEpoch_contractValue_frame _ _ _ _)
    | exact stop_stratApr0TotalPrincipal_frame _
    | exact stop_calcInterestWithApr_frame _ _
    | exact stop_checkNotAllowed_frame _
    | exact stop_prepareResolved_frame _ _ _ _ ha
    | exact stop_prepare_frame _ _ _ ha
    | exact stop_stratPending_frame _
    | exact stop_contractTokenBalance_frame _ _
    | stop_slot
    | apply_assumption
    | hoare_step)


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem stopS0_frame {strat tok aa : Address}
    (x : Contracts.ExecutableCallContext)
    (_newApr : Verity.Uint256)
    (_interest0 : Verity.Uint256)
    (_lossAmount0 : Verity.Uint256)
    : Hoare (stopFrm strat tok aa stopKeep) (stopS0 x _newApr _interest0 _lossAmount0) := by
  simp -zeta only [stopS0]
  repeat' (first
    | stop_zeta_scalar
    | stop_guarded_jp
    | stop_structural
    | (apply stopS1_frame; assumption)
    | exact stop_authorize_frame
    | exact stop_mode_frame
    | exact stop_pendingInstant_frame
    | exact stop_isSingleTrancheFixedRate_frame _
    | exact stop_getUnscaledApr_frame _
    | exact stop_checkNotAllowed_frame _
    | stop_slot
    | apply_assumption
    | hoare_step)


/-- The composed frame of the generated stop in the named scope/wiring invariant. -/
theorem stopEpoch_frame (ctx : Contracts.ExecutableCallContext) (strat tok aa : Address)
    (apr interest loss : Uint256) :
    Hoare (stopFrm strat tok aa stopKeep) (IdleCDOEpochVariant._stopEpoch ctx apr interest loss) := by
  rw [stopEpoch_segments]
  exact stopS0_frame ctx apr interest loss

set_option maxHeartbeats 1000000 in
/-- The duration wrapper preserves the same frame; its buffer-period write writes back
exactly the value read, so that kept slot needs no write-set relaxation. -/
theorem stopEpochWithDuration_frame (ctx : Contracts.ExecutableCallContext)
    (strat tok aa : Address) (apr interest duration loss : Uint256) :
    Hoare (stopFrm strat tok aa stopKeep)
      (IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss) := by
  have hstop := stopEpoch_frame ctx strat tok aa apr interest loss
  intro s v t hI h
  obtain ⟨u, hu, halt | hupdate⟩ :=
    stopEpoch_duration_success ctx apr interest duration loss s t h
  · obtain ⟨-, rfl⟩ := halt
    exact hstop s () _ hI hu
  · have hs := hstop s () u hI hu
    obtain ⟨-, rd, hscaled⟩ := hupdate
    have hzero := stop_withCallsRd (strat := strat) (tok := tok) (aa := aa) (keep := stopKeep)
      u u.calls rd hs.2
    have hfirst := stop_writeSlot (strat := strat) (tok := tok) (aa := aa) (keep := stopKeep)
      IdleCDOEpochVariant.epochDuration.slot duration (by simp [stopKeep]) (by decide)
      { u with returndata := rd } hzero.2
    let s2 := ({ u with returndata := rd }.writeSlot IdleCDOEpochVariant.epochDuration.slot duration)
    have hread : s2.readSlot IdleCDOEpochVariant.bufferPeriod.slot =
        u.readSlot IdleCDOEpochVariant.bufferPeriod.slot := by
      simp [s2, ContractState.readSlot, ContractState.writeSlot, ContractState.storage,
        show IdleCDOEpochVariant.bufferPeriod.slot ≠ IdleCDOEpochVariant.epochDuration.slot by decide]
    have heq : s2.writeSlot IdleCDOEpochVariant.bufferPeriod.slot
        (u.readSlot IdleCDOEpochVariant.bufferPeriod.slot) = s2 := by
      rw [← hread, request_writeSlot_self]
    have hsecond : (stopFrm strat tok aa stopKeep).R s2
        (s2.writeSlot IdleCDOEpochVariant.bufferPeriod.slot
          (u.readSlot IdleCDOEpochVariant.bufferPeriod.slot)) ∧
        (stopFrm strat tok aa stopKeep).I
        (s2.writeSlot IdleCDOEpochVariant.bufferPeriod.slot
          (u.readSlot IdleCDOEpochVariant.bufferPeriod.slot)) := by
      rw [heq]
      exact ⟨(stopFrm strat tok aa stopKeep).refl s2, hfirst.2⟩
    have ha := stop_of_cdo (aa := aa)
      (stopEpoch_setScaledApr_frame ctx strat tok stopKeep apr) _ () t hsecond.2 hscaled
    exact ⟨(stopFrm strat tok aa stopKeep).trans hs.1
      ((stopFrm strat tok aa stopKeep).trans hzero.1
        ((stopFrm strat tok aa stopKeep).trans hfirst.1
          ((stopFrm strat tok aa stopKeep).trans hsecond.1 ha.1))), ha.2⟩

end ParetoCreditVault.Audit.Verity.Source.Steps
