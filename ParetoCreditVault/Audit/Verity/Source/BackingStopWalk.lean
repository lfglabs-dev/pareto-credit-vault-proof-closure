import ParetoCreditVault.Audit.Verity.Source.BackingStopSteps
import ParetoCreditVault.Audit.Verity.Source.Steps.StopCompose

/-!
Gen-2 Backing B6 walk over the literal generated segments `Steps.stopS7 .. Steps.stopS0`,
discharging `BackingShardStop.BackingStopNe` and `Pending.BackingStop` (`stopEpoch` and
`stopEpochWithDuration`).

Each nested `have __do_jp` join point in `stopS0..stopS7` is extracted into an opaque local
variable (`h_extract_jp` + `clear_value`) so proof size and elaboration time stay linear in
the segment size.
-/

set_option maxRecDepth 16384
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace ParetoCreditVault.Audit.Verity.Source.BackingStopWalk
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.StepsCdo
open ParetoCreditVault.Audit.Verity.Source.BackingDefs
open ParetoCreditVault.Audit.Verity.Source.BackingAccountingCash
open ParetoCreditVault.Audit.Verity.Source.BackingStopSteps
open ParetoCreditVault.Audit.Verity.Source.BackingShardWriteOff

/-! ### 1. Opaque join-point extraction tactics for `h : c s = .success v t` -/

open Lean Meta Elab Tactic

/-- Apply a `Contract` to a state without exposing a 2-argument `(fun x => let jp := ...; ...) a st`
redex that would zeta-reduce `jp`. -/
private def runC {α : Type} (c : Contract α) (s : ContractState) : ContractResult α := c s

private theorem bindM_success_runC {α β : Type} {m : Contract α} {f : α → Contract β}
    {s t : ContractState} {v : β}
    (h : (m >>= f) s = .success v t) :
    ∃ a st, m s = .success a st ∧ runC (f a) st = .success v t :=
  bindM_success.mp h

private theorem ite_app_pos {α : Type} {c : Prop} [Decidable c] {a b : Contract α}
    {s : ContractState} {r : ContractResult α} (hc : c)
    (h : (if c then a else b) s = r) : runC a s = r := by
  rw [if_pos hc] at h; exact h

private theorem ite_app_neg {α : Type} {c : Prop} [Decidable c] {a b : Contract α}
    {s : ContractState} {r : ContractResult α} (hc : ¬c)
    (h : (if c then a else b) s = r) : runC b s = r := by
  rw [if_neg hc] at h; exact h

/-- Head-beta-reduce `(fun x => body) arg` without ever zeta-reducing `let`/`have`. -/
private partial def betaNoZeta (e : Expr) : Expr :=
  match e.consumeMData with
  | .app f a =>
    match betaNoZeta f with
    | .lam _ _ b _ => betaNoZeta (b.instantiate1 a)
    | f' => .app f' a
  | e' => e'

/-- Unwrap `runC c s` to `(betaNoZeta c) s` (or head-beta `c` in `c s`) without zeta-reducing `let`/`have`. -/
elab "h_beta" : tactic => withMainContext do
  let hId ← getFVarId (mkIdent `h)
  let ty := (← instantiateMVars (← hId.getType)).consumeMData
  let some (_, lhs, rhs) := ty.eq? | return
  let lhs0 := lhs.consumeMData
  let newLhs :=
    if lhs0.isAppOfArity ``runC 3 then
      let args := lhs0.getAppArgs
      mkApp (betaNoZeta args[1]!) args[2]!
    else if lhs0.isApp then
      mkApp (betaNoZeta lhs0.appFn!) lhs0.appArg!
    else
      betaNoZeta lhs0
  if newLhs == lhs then return
  let newTy ← mkEq newLhs rhs
  let goal ← getMainGoal
  let goal ← goal.replaceLocalDeclDefEq hId newTy
  replaceMainGoal [goal]

set_option hygiene false in
local macro "peel " a:ident st:ident ha:ident : tactic =>
  `(tactic| (obtain ⟨$a, $st, $ha, h⟩ := bindM_success_runC h; h_beta))

set_option hygiene false in
local macro "peelu" : tactic =>
  `(tactic| (obtain ⟨_, _, hu, h⟩ := bindM_success_runC h
             obtain ⟨-, rfl⟩ := ParetoCreditVault.Audit.Common.Exec.pure_success.mp hu
             h_beta))

/-- Reduce a top-level scalar `let`/`have` on the `Contract` expression in `h : c s = .success v t`
(no-op if the head is already reduced or is a function join point). -/
elab "h_zeta_scalar" : tactic => withMainContext do
  let hId ← getFVarId (mkIdent `h)
  let ty := (← instantiateMVars (← hId.getType)).consumeMData
  let some (_, lhs, rhs) := ty.eq? | return
  let lhs := betaNoZeta lhs
  unless lhs.isApp do return
  let c := lhs.appFn!.consumeMData
  let st := lhs.appArg!
  unless c.isLet do return
  let vt ← whnf (← inferType c.letValue!)
  if vt.isForall then return
  let newLhs := mkApp (c.letBody!.instantiate1 c.letValue!) st
  let newTy ← mkEq newLhs rhs
  let goal ← getMainGoal
  let goal ← goal.replaceLocalDeclDefEq hId newTy
  replaceMainGoal [goal]

/-- Extract a top-level `let`/`have` on the `Contract` expression in `h : c s = .success v t`
into a local definition `name`, replacing its body occurrence with `name` without zeta-reducing. -/
elab "h_extract_jp " name:ident : tactic => withMainContext do
  let hId ← getFVarId (mkIdent `h)
  let ty := (← instantiateMVars (← hId.getType)).consumeMData
  let some (_, lhs, rhs) := ty.eq? | throwError "h is not an equality: {ty}"
  let lhs := betaNoZeta lhs
  unless lhs.isApp do throwError "LHS is not an application: {lhs}"
  let c := lhs.appFn!.consumeMData
  let st := lhs.appArg!
  unless c.isLet do throwError "LHS contract is not a let: {c}"
  let goal ← getMainGoal
  let goal ← goal.define name.getId c.letType! c.letValue!
  let (jpFVar, goal) ← goal.intro1P
  let goal ← goal.withContext do
    let newLhs := mkApp (c.letBody!.instantiate1 (mkFVar jpFVar)) st
    let newTy ← mkEq newLhs rhs
    let goal ← goal.assert `h newTy (mkFVar hId)
    let (_, goal) ← goal.intro1P
    goal.tryClear hId
  replaceMainGoal [goal]

/-! ### 2. `BackFrame` view helpers -/

private def backFrm : Frm where
  R := BackFrame
  I := fun _ => True
  refl := BackFrame.refl
  trans := BackFrame.trans

private theorem back_viewRet : ∀ s t, backFrm.I s → backFrm.R s (viewRet s t) ∧ backFrm.I (viewRet s t) :=
  fun _ _ _ => ⟨BackFrame.of_viewRet, trivial⟩

private theorem back_calls : ∀ s c r, backFrm.I s → backFrm.R s (withCallsRd s c r) ∧ backFrm.I (withCallsRd s c r) :=
  fun _ _ _ _ => ⟨BackFrame.of_withCallsRd _ _, trivial⟩

private theorem back_event : ∀ s e, backFrm.I s → backFrm.R s (withEvent s e) ∧ backFrm.I (withEvent s e) :=
  fun _ _ _ => ⟨BackFrame.of_withEvent _, trivial⟩

private theorem back_stratUnscaled (a : Address) : Hoare backFrm (IdleCDOEpochVariant._strategyUnscaledApr a) := by
  simp -zeta only [IdleCDOEpochVariant._strategyUnscaledApr]
  repeat' (first | exact back_viewRet | hoare_step)

private theorem back_getUnscaledApr (a : Address) : Hoare backFrm (IdleCDOEpochVariant._getUnscaledApr a) := by
  simp -zeta only [IdleCDOEpochVariant._getUnscaledApr]
  repeat' (first | exact back_stratUnscaled a | hoare_step)

private theorem back_isSingleTrancheFixedRate (a : Address) :
    Hoare backFrm (IdleCDOEpochVariant._isSingleTrancheFixedRate a) := by
  simp -zeta only [IdleCDOEpochVariant._isSingleTrancheFixedRate,
    IdleCDOEpochVariant._trancheSupply]
  repeat' (first
    | exact back_getUnscaledApr _
    | exact back_viewRet
    | exact back_calls
    | hoare_jp
    | hoare_step)

private theorem back_stratApr0TotalPrincipal (a : Address) :
    Hoare backFrm (IdleCDOEpochVariant._strategyApr0TotalPrincipal a) := by
  simp -zeta only [IdleCDOEpochVariant._strategyApr0TotalPrincipal]
  repeat' (first | exact back_viewRet | hoare_step)

private theorem depositInStrategy_effect {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {v : Unit} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : StopW strat tok aa bb s)
    (hnoWrap : stratBalOf s + amount.val ≤ Core.MAX_UINT256)
    (h : IdleCDOEpochVariant._depositInStrategy ctx amount s = .success v t) :
    StopW strat tok aa bb t ∧
      t.thisAddress = s.thisAddress ∧
      (∀ n, t.readAddrSlot n = s.readAddrSlot n) ∧
      navAAOf t = navAAOf s ∧ navBBOf t = navBBOf s ∧
      unclaimedFeesOf t = unclaimedFeesOf s ∧ pendingMgmtFeesOf t = pendingMgmtFeesOf s ∧
      SupplyZeroImpliesNavZero t = SupplyZeroImpliesNavZero s ∧
      stratBalOf t = stratBalOf s + amount.val ∧
      amount.val ≤ tokenBalOf s ∧
      tokenBalOf t = tokenBalOf s - amount.val := by
  unfold IdleCDOEpochVariant._depositInStrategy at h
  peel st s1 h1
  obtain ⟨hst, hs1⟩ := getStorageAddr_inv h1
  subst s1
  have hstEq : st = strat := hst.trans hw.wired.strat_eq
  rw [hstEq] at h
  peel sh s2 h2
  obtain ⟨-, rfl⟩ := pure_success.mp h
  exact strategyDeposit_effect href hw hnoWrap h2

private theorem back_stratPending (a : Address) : Hoare backFrm (IdleCDOEpochVariant._strategyPendingWithdraws a) := by
  simp -zeta only [IdleCDOEpochVariant._strategyPendingWithdraws]
  repeat' (first | exact back_viewRet | hoare_step)

private theorem back_stratMaxApr (a : Address) : Hoare backFrm (IdleCDOEpochVariant._strategyMaxApr a) := by
  simp -zeta only [IdleCDOEpochVariant._strategyMaxApr]
  repeat' (first | exact back_viewRet | hoare_step)

private theorem back_pendingInstant : Hoare backFrm IdleCDOEpochVariant._pendingInstant := by
  simp -zeta only [IdleCDOEpochVariant._pendingInstant, IdleCDOEpochVariant._strategyPendingInstantWithdraws]
  repeat' (first | exact back_viewRet | hoare_step)

private theorem back_preview (ctx : Contracts.ExecutableCallContext) (a : Address) (loss : Uint256) :
    Hoare backFrm (IdleCDOEpochVariant._strategyPreviewLossAdjustedWithdrawFunds ctx a loss) := by
  simp -zeta only [IdleCDOEpochVariant._strategyPreviewLossAdjustedWithdrawFunds]
  repeat' (first | exact back_viewRet | hoare_step)

private theorem back_contractValue (ctx : Contracts.ExecutableCallContext) :
    Hoare backFrm (IdleCDOEpochVariant.getContractValue ctx) := by
  simp -zeta only [IdleCDOEpochVariant.getContractValue, IdleCDOEpochVariant._erc20BalanceOf]
  repeat' (first | exact back_calls | hoare_step)

private theorem back_calcInterestWithApr (amount apr : Uint256) :
    Hoare backFrm (IdleCDOEpochVariant._calcInterestWithApr amount apr) := by
  simp -zeta only [IdleCDOEpochVariant._calcInterestWithApr]
  repeat' hoare_step

private theorem back_emit_accrue (a b : Uint256) :
    Hoare backFrm (Contracts.emit "AccrueInterest"
      [Contracts.EventArg.word (Pure.pure a), Contracts.EventArg.word (Pure.pure b)]) := by
  simp -zeta only [Contracts.emit]
  repeat' (first | exact back_event | hoare_step)

/-- Writing `unclaimedFees` (slot 225) preserves `StopW`, `SupplyZeroImpliesNavZero`,
`tokenBalOf`, `stratBalOf`, `navAAOf`, `navBBOf`, `pendingMgmtFeesOf`, `feeReceiver`, `_owner`. -/
private theorem writeUnclaimedFees_frame {strat tok aa bb : Address} {s : ContractState} (v : Uint256)
    (hw : StopW strat tok aa bb s) :
    StopW strat tok aa bb (s.writeSlot IdleCDOEpochVariant.unclaimedFees.slot v) ∧
    (s.writeSlot IdleCDOEpochVariant.unclaimedFees.slot v).thisAddress = s.thisAddress ∧
    (∀ n, (s.writeSlot IdleCDOEpochVariant.unclaimedFees.slot v).readAddrSlot n = s.readAddrSlot n) ∧
    navAAOf (s.writeSlot IdleCDOEpochVariant.unclaimedFees.slot v) = navAAOf s ∧
    navBBOf (s.writeSlot IdleCDOEpochVariant.unclaimedFees.slot v) = navBBOf s ∧
    unclaimedFeesOf (s.writeSlot IdleCDOEpochVariant.unclaimedFees.slot v) = v.val ∧
    pendingMgmtFeesOf (s.writeSlot IdleCDOEpochVariant.unclaimedFees.slot v) = pendingMgmtFeesOf s ∧
    stratBalOf (s.writeSlot IdleCDOEpochVariant.unclaimedFees.slot v) = stratBalOf s ∧
    tokenBalOf (s.writeSlot IdleCDOEpochVariant.unclaimedFees.slot v) = tokenBalOf s ∧
    SupplyZeroImpliesNavZero (s.writeSlot IdleCDOEpochVariant.unclaimedFees.slot v) =
      SupplyZeroImpliesNavZero s := by
  have hk := AddrKeep.writeSlot s IdleCDOEpochVariant.unclaimedFees.slot v
  have hsup (a : Address) :
      Price1Proof.supplyOf (s.writeSlot IdleCDOEpochVariant.unclaimedFees.slot v) a =
        Price1Proof.supplyOf s a := by
    unfold Price1Proof.supplyOf
    rw [ContractState.thisAddress_writeSlot]
    split
    · exact ContractState.readSlot_writeSlot_other s (by decide) v
    · simp [ContractState.storageWords_writeSlot]
  have haddr (n : Nat) :
      (s.writeSlot IdleCDOEpochVariant.unclaimedFees.slot v).readAddrSlot n = s.readAddrSlot n := by
    simp [ContractState.readAddrSlot, ContractState.storageAddr, ContractState.writeSlot]
  have hAA : navAAOf (s.writeSlot IdleCDOEpochVariant.unclaimedFees.slot v) = navAAOf s :=
    congrArg Core.Uint256.val (ContractState.readSlot_writeSlot_other s (by decide) v)
  have hBB : navBBOf (s.writeSlot IdleCDOEpochVariant.unclaimedFees.slot v) = navBBOf s :=
    congrArg Core.Uint256.val (ContractState.readSlot_writeSlot_other s (by decide) v)
  refine ⟨hw.of_keep hk (ContractState.readSlot_writeSlot_other s (by decide) v), rfl, haddr, hAA, hBB,
    congrArg Core.Uint256.val (ContractState.readSlot_writeSlot_same s IdleCDOEpochVariant.unclaimedFees.slot v),
    congrArg Core.Uint256.val (ContractState.readSlot_writeSlot_other s (by decide) v),
    by simp [stratBalOf, ContractState.readAddrSlot, ContractState.storageAddr, ContractState.writeSlot],
    by simp [tokenBalOf, ContractState.readAddrSlot, ContractState.storageAddr, ContractState.writeSlot], ?_⟩
  unfold SupplyZeroImpliesNavZero
  rw [haddr, haddr, hsup, hsup, hAA, hBB]

/-- `_handleBorrowerDefault` sets `defaulted = 1` (hence `≠ 0`). -/
private theorem handleBorrowerDefault_defaulted {ctx : Contracts.ExecutableCallContext}
    {funds : Uint256} {s t : ContractState}
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (h : IdleCDOEpochVariant._handleBorrowerDefault ctx funds s = .success () t) :
    t.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0 := by
  have htail : ∀ s4, s4.readSlot IdleCDOEpochVariant.defaulted.slot = 1 →
      (do
        Verity.setStorage IdleCDOEpochVariant.isEpochRunning 0
        Verity.setStorage IdleCDOEpochVariant.allowAAWithdrawRequest 0
        Verity.setStorage IdleCDOEpochVariant.allowBBWithdrawRequest 0
        Contracts.emit "BorrowerDefault" [Contracts.EventArg.word (Pure.pure funds)]) s4 = .success () t →
      t.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0 := by
    intro s4 hd4 h'
    have h := h'; clear h'
    peel u1 a1 ha1; obtain rfl := setStorage_inv ha1
    peel u2 a2 ha2; obtain rfl := setStorage_inv ha2
    peel u3 a3 ha3; obtain rfl := setStorage_inv ha3
    simp only [Contracts.emit, bind_assoc_c, pure_bind_c] at h
    peel ar a4 ha4
    have ha4' : a4.storageWords = (((s4.writeSlot IdleCDOEpochVariant.isEpochRunning.slot 0).writeSlot
        IdleCDOEpochVariant.allowAAWithdrawRequest.slot 0).writeSlot
        IdleCDOEpochVariant.allowBBWithdrawRequest.slot 0).storageWords := by
      simp [List.mapM, List.mapM.loop, Contracts.EventArg.toWord, Verity.bind, Bind.bind,
        Verity.pure, Pure.pure] at ha4
      rw [← ha4.2]
    simp [emitEvent] at h
    rw [← h]
    show a4.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0
    have h1' : a4.readSlot IdleCDOEpochVariant.defaulted.slot = 1 := by
      have hmid : (((s4.writeSlot IdleCDOEpochVariant.isEpochRunning.slot 0).writeSlot
          IdleCDOEpochVariant.allowAAWithdrawRequest.slot 0).writeSlot
          IdleCDOEpochVariant.allowBBWithdrawRequest.slot 0).readSlot
          IdleCDOEpochVariant.defaulted.slot = 1 := by
        rw [ContractState.readSlot_writeSlot_other _ (by decide),
          ContractState.readSlot_writeSlot_other _ (by decide),
          ContractState.readSlot_writeSlot_other _ (by decide)]
        exact hd4
      simpa only [ContractState.readSlot, ContractState.storage, ha4'] using hmid
    rw [h1']; decide
  simp only [IdleCDOEpochVariant._handleBorrowerDefault] at h
  peel u1 s1 h1; obtain rfl := setStorage_inv h1
  peel pb s2 h2; obtain ⟨rfl, hs2⟩ := getStorage_inv h2; subst s2
  have hp : (s.writeSlot IdleCDOEpochVariant.defaulted.slot 1).readSlot
      IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by
    rw [ContractState.readSlot_writeSlot_other _ (by decide)]; exact hpb
  rw [hp] at h
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure_bind_c] at h
  peel p s3 h3
  have hs3 : s3 = s.writeSlot IdleCDOEpochVariant.defaulted.slot 1 := by
    unfold IdleCDOEpochVariant.paused at h3
    obtain ⟨v, a1, ha1, h3'⟩ := bindM_success.mp h3
    obtain ⟨rfl, rfl⟩ := getStorage_inv ha1
    exact (pure_success.mp h3').2.symm
  subst hs3
  have hd1 : (s.writeSlot IdleCDOEpochVariant.defaulted.slot 1).readSlot
      IdleCDOEpochVariant.defaulted.slot = 1 :=
    ContractState.readSlot_writeSlot_same _ _ _
  split at h
  · exact htail _ hd1 h
  · peel up s4 h4
    have hd4 : s4.readSlot IdleCDOEpochVariant.defaulted.slot = 1 := by
      have h := h4; clear h4
      simp only [IdleCDOEpochVariant._pause, IdleCDOEpochVariant._msgSender, Contracts.emit,
        if_true, bind_assoc_c, pure_bind_c] at h
      peel p' a1 ha1; obtain ⟨rfl, ha1'⟩ := getStorage_inv ha1; subst a1
      peel r' a2 ha2; obtain ⟨-, ha2'⟩ := require_inv ha2; subst a2
      peel w' a3 ha3; obtain rfl := setStorage_inv ha3
      peel sn a4 ha4; obtain ⟨rfl, ha4'⟩ := msgSender_inv ha4; subst a4
      peel ar a5 ha5
      have ha5' : a5.storageWords =
          ((s.writeSlot IdleCDOEpochVariant.defaulted.slot 1).writeSlot
            IdleCDOEpochVariant._paused.slot 1).storageWords := by
        simp [List.mapM, List.mapM.loop, Contracts.EventArg.toWord, Verity.bind, Bind.bind,
          Verity.pure, Pure.pure] at ha5
        rw [← ha5.2]
      simp [emitEvent] at h
      rw [← h]
      show a5.readSlot IdleCDOEpochVariant.defaulted.slot = 1
      have hmid : ((s.writeSlot IdleCDOEpochVariant.defaulted.slot 1).writeSlot
          IdleCDOEpochVariant._paused.slot 1).readSlot IdleCDOEpochVariant.defaulted.slot = 1 := by
        rw [ContractState.readSlot_writeSlot_other _ (by decide)]; exact hd1
      simpa only [ContractState.readSlot, ContractState.storage, ha5'] using hmid
    exact htail s4 hd4 h

/-! ### 3. Segment walk `stopS7 .. stopS0` -/

/-- `stopS7` establishes `BackingInv` and preserves `StopW` from a post-settlement `CashInv` state. -/
theorem stopS7_backing {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb _strategy : Address}
    {_newApr _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest _lossAmount _fees : Uint256}
    {_isRequestingAllFunds _mintInterest : Bool}
    {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok)
    (hw : StopW strat tok aa bb s) (hstrat : _strategy = strat)
    (hc : CashInv s)
    (hnoWrap : stratBalOf s + tokenBalOf s ≤ Core.MAX_UINT256)
    (hCash : (_mintInterest = true → tokenBalOf s = 0) ∧
      (_mintInterest = false →
        _pendingWithdrawFees.val + _fees.val ≤ _grossInterest.val ∧
        tokenBalOf s = _grossInterest.val - _pendingWithdrawFees.val - _fees.val))
    (h : stopS7 ctx _newApr _isRequestingAllFunds _strategy _pendingWithdrawFees
      _expectedInterest _totBorrowed _grossInterest _mintInterest _lossAmount _fees s = .success () t) :
    BackingInv t ∧ StopW strat tok aa bb t := by
  subst _strategy
  simp -zeta only [stopS7] at h
  try h_zeta_scalar
  h_extract_jp jpTot
  have hjpTot : ∀ totF,
      (_mintInterest = false → totF.val = _fees.val + _pendingWithdrawFees.val) →
      jpTot totF PUnit.unit s = .success () t → BackingInv t ∧ StopW strat tok aa bb t := by
    intro totF htot h
    dsimp -zeta only [jpTot] at h
    h_zeta_scalar
    h_extract_jp jpNet
    have hjpNet : ∀ netInt,
        (_mintInterest = false → netInt.val = tokenBalOf s) →
        jpNet netInt PUnit.unit s = .success () t → BackingInv t ∧ StopW strat tok aa bb t := by
      intro netInt hnet h
      dsimp -zeta only [jpNet] at h
      peel u1 s1 h1; obtain rfl := setStorage_inv h1
      have hf1 := BackFrame.of_writeSlot (s := s) IdleCDOEpochVariant.lastEpochInterest.slot netInt
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hw1 := hf1.stopW hw
      have href1 : RefinesPareto ctx (s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot netInt).thisAddress strat tok := href
      h_extract_jp jpPostDep
      have hjpPostDep : ∀ sD,
          RefinesPareto ctx sD.thisAddress strat tok →
          StopW strat tok aa bb sD → BackingInv sD → tokenBalOf sD = 0 →
          jpPostDep PUnit.unit sD = .success () t → BackingInv t ∧ StopW strat tok aa bb t := by
        intro sD hrefD hwD hbD hcashD h
        dsimp -zeta only [jpPostDep] at h
        peel unsc s2 h2; have hf2 := (back_getUnscaledApr strat _ _ _ trivial h2).1
        peel u3 s3 h3; obtain rfl := setStorage_inv h3
        have hf3 := hf2.trans (BackFrame.of_writeSlot IdleCDOEpochVariant.lastEpochApr.slot unsc
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        peel u4 s4 h4; have hf4 := hf3.trans (setScaledApr_backFrame (hf3.stopW hwD) h4)
        peel u5 s5 h5; obtain rfl := setStorage_inv h5
        peel u6 s6 h6; obtain rfl := setStorage_inv h6
        peel u7 s7 h7; obtain rfl := setStorage_inv h7
        have hf7 := ((hf4.trans (BackFrame.of_writeSlot IdleCDOEpochVariant.isEpochRunning.slot 0
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans
          (BackFrame.of_writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot 0
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans
          (BackFrame.of_writeSlot IdleCDOEpochVariant.pendingWithdrawFees.slot 0
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        peel sk s8 h8; obtain ⟨rfl, hs8⟩ := getStorage_inv h8; subst s8
        h_extract_jp jpUnp
        have hjpUnp : ∀ sU, BackFrame sD sU → jpUnp () sU = .success () t →
            BackingInv t ∧ StopW strat tok aa bb t := by
          intro sU hfU h
          dsimp -zeta only [jpUnp] at h
          h_extract_jp jpInst
          have hjpInst : ∀ sI, BackFrame sD sI → jpInst () sI = .success () t →
              BackingInv t ∧ StopW strat tok aa bb t := by
            intro sI hfI h
            dsimp -zeta only [jpInst] at h
            h_extract_jp jpLoss
            have hjpLoss : ∀ sL, BackFrame sD sL → jpLoss () sL = .success () t →
                BackingInv t ∧ StopW strat tok aa bb t := by
              intro sL hfL h
              dsimp -zeta only [jpLoss] at h
              peel acc sA hA; obtain ⟨-, hsA⟩ := subU_success.mp hA; subst sA
              peel em sE hE
              have hfE := hfL.trans (back_emit_accrue acc totF _ _ _ trivial hE).1
              have hwE := hfE.stopW hwD
              have hbE := hfE.backingInv hbD
              have hcashE : tokenBalOf sE = 0 := hfE.tokBal_eq.trans hcashD
              have hrefE : RefinesPareto ctx sE.thisAddress strat tok := by rw [hfE.this_eq]; exact hrefD
              split at h
              · peel u sB hB
                obtain ⟨hwB, htB, haB, htokB, hszB⟩ := strategyBurnTokens_effect hwE hB
                have hrefB : RefinesPareto ctx sB.thisAddress strat tok := by rw [htB]; exact hrefE
                have hfrB : sB.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot ≠ sB.thisAddress := by
                  rw [haB, htB]; exact hbE.feeReceiver_ne
                have hownB : sB.readAddrSlot IdleCDOEpochVariant._owner.slot ≠ sB.thisAddress := by
                  rw [haB, htB]; exact hbE.owner_ne
                exact forceUpdateAccounting_backing_of_cashZero hrefB hwB (hszB.symm ▸ hbE.supplyZero)
                  hfrB hownB (htokB.trans hcashE) h
              · obtain ⟨-, rfl⟩ := pure_success.mp h
                exact ⟨hbE, hwE⟩
            clear_value jpLoss
            split at h
            · peel a1 r1 hr1; obtain rfl := setStorage_inv hr1
              peel a2 r2 hr2; obtain rfl := setStorage_inv hr2
              peel a3 r3 hr3; obtain rfl := setStorage_inv hr3
              peel a4 r4 hr4; obtain rfl := setStorage_inv hr4
              exact hjpLoss _ ((((hfI.trans (BackFrame.of_writeSlot _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans
                (BackFrame.of_writeSlot _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans
                (BackFrame.of_writeSlot _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans
                (BackFrame.of_writeSlot _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) h
            · peelu; exact hjpLoss _ hfI h
          clear_value jpInst
          split at h
          · peel a1 r1 hr1; obtain rfl := setStorage_inv hr1
            exact hjpInst _ (hfU.trans (BackFrame.of_writeSlot _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) h
          · peel a1 r1 hr1; obtain rfl := setStorage_inv hr1
            exact hjpInst _ (hfU.trans (BackFrame.of_writeSlot _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) h
        clear_value jpUnp
        split at h
        · peel a1 r1 hr1; have hf1' := hf7.trans (unpause_backFrame hr1)
          peel a2 r2 hr2; obtain rfl := setStorage_inv hr2
          peel a3 r3 hr3; obtain rfl := setStorage_inv hr3
          exact hjpUnp _ ((hf1'.trans (BackFrame.of_writeSlot _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans
            (BackFrame.of_writeSlot _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) h
        · peelu; exact hjpUnp _ hf7 h
      clear_value jpPostDep
      by_cases hm : _mintInterest = true
      · rw [if_pos hm] at h
        peel dep s2 h2
        have hnw0 : stratBalOf (s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot netInt) + (0 : Uint256).val ≤ Core.MAX_UINT256 := by
          have hlt : (s.storageWords (.scoped (s.readAddrSlot 213).toNat (.map 101 s.thisAddress))).val < 2 ^ 256 :=
            (s.storageWords _).isLt
          have hm2 : Core.MAX_UINT256 = 2 ^ 256 - 1 := by decide
          rw [hf1.stratBal_eq, show (0 : Uint256).val = 0 from rfl, hm2]
          show (s.storageWords (.scoped (s.readAddrSlot 213).toNat (.map 101 s.thisAddress))).val + 0 ≤ _
          omega
        obtain ⟨hw2, ht2, ha2, hA2, hB2, huf2, hpm2, hsz2, hsb2, _, htb2⟩ :=
          depositInStrategy_effect href1 hw1 hnw0 h2
        have hcash0 : tokenBalOf s = 0 := hCash.1 hm
        have hb2 : BackingInv s2 := by
          refine ⟨by rw [hpm2, huf2, hf1.pmf_eq, hf1.uf_eq]; exact hc.fees_le, ?_, ?_, ?_, ?_⟩
          · rw [hA2, hB2, huf2, hpm2, hsb2, hf1.navAA_eq, hf1.navBB_eq, hf1.uf_eq, hf1.pmf_eq, hf1.stratBal_eq]
            have := hc.backing; rw [hcash0] at this; omega
          · rw [hsz2]; unfold SupplyZeroImpliesNavZero
            rw [hf1.supAA_eq, hf1.supBB_eq, hf1.navAA_eq, hf1.navBB_eq]; exact hc.supplyZero
          · rw [ha2, ht2, hf1.addr_eq, hf1.this_eq]; exact hc.feeReceiver_ne
          · rw [ha2, ht2, hf1.addr_eq, hf1.this_eq]; exact hc.owner_ne
        have hcash2 : tokenBalOf s2 = 0 := by rw [htb2, hf1.tokBal_eq, hcash0]; rfl
        exact hjpPostDep s2 (by rw [ht2]; exact href1) hw2 hb2 hcash2 h
      · rw [if_neg hm] at h
        have hmf : _mintInterest = false := Bool.eq_false_iff.mpr hm
        have hne := hnet hmf
        peel dep s2 h2
        have hnw : stratBalOf (s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot netInt) + netInt.val ≤ Core.MAX_UINT256 := by
          rw [hf1.stratBal_eq, hne]; exact hnoWrap
        obtain ⟨hw2, ht2, ha2, hA2, hB2, huf2, hpm2, hsz2, hsb2, _, htb2⟩ :=
          depositInStrategy_effect href1 hw1 hnw h2
        have hb2 : BackingInv s2 := by
          refine ⟨by rw [hpm2, huf2, hf1.pmf_eq, hf1.uf_eq]; exact hc.fees_le, ?_, ?_, ?_, ?_⟩
          · rw [hA2, hB2, huf2, hpm2, hsb2, hf1.navAA_eq, hf1.navBB_eq, hf1.uf_eq, hf1.pmf_eq, hf1.stratBal_eq, hne]
            exact hc.backing
          · rw [hsz2]; unfold SupplyZeroImpliesNavZero
            rw [hf1.supAA_eq, hf1.supBB_eq, hf1.navAA_eq, hf1.navBB_eq]; exact hc.supplyZero
          · rw [ha2, ht2, hf1.addr_eq, hf1.this_eq]; exact hc.feeReceiver_ne
          · rw [ha2, ht2, hf1.addr_eq, hf1.this_eq]; exact hc.owner_ne
        have hcash2 : tokenBalOf s2 = 0 := by rw [htb2, hf1.tokBal_eq, hne]; omega
        exact hjpPostDep s2 (by rw [ht2]; exact href1) hw2 hb2 hcash2 h
    clear_value jpNet
    split at h
    · peel n s1 h1; obtain ⟨hs, hs1⟩ := subU_success.mp h1; subst s1
      h_zeta_scalar; peelu
      exact hjpNet n (fun hmf => by
        have hv := (safeSubU_some hs).2; have ht := htot hmf; have hc' := hCash.2 hmf; omega) h
    · rename_i hng
      h_zeta_scalar; peelu
      exact hjpNet 0 (fun hmf => by
        have ht := htot hmf; have hc' := hCash.2 hmf
        have hle : _grossInterest.val ≤ totF.val := Nat.le_of_not_lt hng
        show (0 : Uint256).val = tokenBalOf s; simp only [Core.Uint256.val_zero]; omega) h
  clear_value jpTot
  by_cases hm : _mintInterest = true
  · rw [if_pos hm] at h
    h_zeta_scalar; peelu
    exact hjpTot _fees (fun hmf => by rw [hm] at hmf; cases hmf) h
  · rw [if_neg hm] at h
    peel tf s1 h1; obtain ⟨ha, hs1⟩ := addU_success.mp h1; subst s1
    h_zeta_scalar; peelu
    exact hjpTot tf (fun _ => (safeAddU_some ha).1) h

/-- `stopS6` runs `_updateAccounting`, settles fees (minting AA shares or transferring cash),
updates `unclaimedFees`, and hands off to `stopS7_backing`. -/
theorem stopS6_backing {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb _strategy : Address}
    {_newApr _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest _lossAmount : Uint256}
    {_isRequestingAllFunds _mintInterest : Bool}
    {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok)
    (hw : StopW strat tok aa bb s) (hstrat : _strategy = strat)
    (hsz : SupplyZeroImpliesNavZero s)
    (hfr : s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot ≠ s.thisAddress)
    (hown : s.readAddrSlot IdleCDOEpochVariant._owner.slot ≠ s.thisAddress)
    (hCashPre : (_mintInterest = true → tokenBalOf s = 0) ∧
      (_mintInterest = false →
        _pendingWithdrawFees.val ≤ _grossInterest.val ∧
        tokenBalOf s = _grossInterest.val - _pendingWithdrawFees.val))
    (h : stopS6 ctx _newApr _isRequestingAllFunds _strategy _pendingWithdrawFees
      _expectedInterest _totBorrowed _grossInterest _mintInterest _lossAmount s = .success () t) :
    BackingInv t ∧ StopW strat tok aa bb t := by
  subst _strategy
  simp -zeta only [stopS6] at h
  peel acc s1 hacc
  obtain ⟨hc1, hpm1, htok1, hsb1, hnw1, hk1⟩ := updateAccounting_cash_core href hw.wired hw.wired.aa_ne_bb
    hsz hfr hown hacc
  have hpb1 : s1.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot =
      s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot := by
    obtain ⟨-, -, hjU⟩ := epochUpdateAccounting_success href hw.wired.ne_strat hw.wired.ne_tok
      hw.wired.strat_ne_tok hw.wired.stratTok_eq hw.wired.tok_eq hacc
    rw [stopJrnl_readSlot hjU, readSlot_eq_sw, readSlot_eq_sw]
    exact updateAccounting_sw sdEpoch sdEpoch_sw _ strat tok _ (by unfold AccW; decide)
  have hw1 := hw.of_keep hk1 hpb1
  have href1 : RefinesPareto ctx s1.thisAddress strat tok := by rw [hk1.this_eq]; exact href
  peel fees0 s2 hf0; obtain ⟨hf0v, hs2⟩ := getStorage_inv hf0; subst s2
  h_zeta_scalar
  h_extract_jp jpSettle
  have hjpSettle : ∀ fPaid sJ,
      RefinesPareto ctx sJ.thisAddress strat tok →
      StopW strat tok aa bb sJ →
      pendingMgmtFeesOf sJ = 0 →
      fPaid.val ≤ unclaimedFeesOf sJ →
      navAAOf sJ + navBBOf sJ + (unclaimedFeesOf sJ - fPaid.val) ≤ stratBalOf sJ + tokenBalOf sJ →
      SupplyZeroImpliesNavZero sJ →
      sJ.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot ≠ sJ.thisAddress →
      sJ.readAddrSlot IdleCDOEpochVariant._owner.slot ≠ sJ.thisAddress →
      stratBalOf sJ + tokenBalOf sJ ≤ Core.MAX_UINT256 →
      ((_mintInterest = true → tokenBalOf sJ = 0) ∧
        (_mintInterest = false →
          _pendingWithdrawFees.val + fPaid.val ≤ _grossInterest.val ∧
          tokenBalOf sJ = _grossInterest.val - _pendingWithdrawFees.val - fPaid.val)) →
      jpSettle fPaid () sJ = .success () t → BackingInv t ∧ StopW strat tok aa bb t := by
    intro fPaid sJ hrefJ hwJ hpmJ hleJ hbJ hszJ hfrJ hownJ hnwJ hCashJ h
    dsimp -zeta only [jpSettle] at h
    peel uf1 s3 h3; obtain ⟨rfl, hs3⟩ := getStorage_inv h3; subst s3
    peel rem s4 h4; obtain ⟨hsub, hs4⟩ := subU_success.mp h4; subst s4
    peel u5 s5 h5; obtain rfl := setStorage_inv h5
    obtain ⟨hw5, ht5, ha5, hA5, hB5, huf5, hpm5, hsb5, htb5, hsz5⟩ := writeUnclaimedFees_frame rem hwJ
    have hremVal : rem.val = unclaimedFeesOf sJ - fPaid.val := (safeSubU_some hsub).2
    have hc5 : CashInv (sJ.writeSlot IdleCDOEpochVariant.unclaimedFees.slot rem) := by
      refine ⟨by rw [hpm5, hpmJ]; exact Nat.zero_le _, ?_, ?_, ?_, ?_⟩
      · rw [hA5, hB5, huf5, hpm5, hsb5, htb5, hpmJ, hremVal]; simpa only [Nat.sub_zero] using hbJ
      · rw [hsz5]; exact hszJ
      · rw [ha5, ht5]; exact hfrJ
      · rw [ha5, ht5]; exact hownJ
    exact stopS7_backing (by rw [ht5]; exact hrefJ) hw5 rfl hc5
      (by rw [hsb5, htb5]; exact hnwJ)
      ⟨fun hm => by rw [htb5]; exact hCashJ.1 hm,
       fun hmf => by rw [htb5]; exact hCashJ.2 hmf⟩ h
  clear_value jpSettle
  by_cases hm : _mintInterest = true
  · rw [if_pos hm] at h
    have hcash1 : tokenBalOf s1 = 0 := htok1.trans (hCashPre.1 hm)
    by_cases hfne : (fees0 != 0) = true
    · rw [if_pos hfne] at h
      peel frAmt s3 h3; obtain ⟨-, hs3⟩ := stopFeeReceiverAmount_value h3; subst s3
      peel fr s4 h4; obtain ⟨rfl, hs4⟩ := getStorageAddr_inv h4; subst s4
      peel aaTr s5 h5; obtain ⟨haa', hs5⟩ := getStorageAddr_inv h5; subst s5
      have haaEq : aaTr = aa := haa'.trans hw1.wired.aa_eq
      subst aaTr
      h_extract_jp jpMint2
      have hjpMint2 : ∀ sM,
          RefinesPareto ctx sM.thisAddress strat tok →
          StopW strat tok aa bb sM →
          navAAOf sM = navAAOf s1 + (if (frAmt != 0) = true then frAmt.val else 0) →
          navBBOf sM = navBBOf s1 →
          unclaimedFeesOf sM = unclaimedFeesOf s1 →
          pendingMgmtFeesOf sM = 0 →
          stratBalOf sM = stratBalOf s1 →
          tokenBalOf sM = 0 →
          Price1Proof.supplyOf sM bb = Price1Proof.supplyOf s1 bb →
          sM.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot ≠ sM.thisAddress →
          sM.readAddrSlot IdleCDOEpochVariant._owner.slot ≠ sM.thisAddress →
          jpMint2 PUnit.unit sM = .success () t → BackingInv t ∧ StopW strat tok aa bb t := by
        intro sM hrefM hwM hA_eq hB_eq huf_eq hpm_eq hsb_eq htb_eq hsupB_eq hfrM hownM h
        dsimp -zeta only [jpMint2] at h
        unfold IdleCDOEpochVariant.owner at h
        peel ow s6 h6; obtain ⟨rfl, hs6⟩ := getStorageAddr_inv h6; subst s6
        peel owAmt s7 h7; obtain ⟨hsub, hs7⟩ := subU_success.mp h7; subst s7
        obtain ⟨hfrLe, howVal⟩ := safeSubU_some hsub
        peel ms2 s8 h8
        obtain ⟨hw8, ht8, ha8, hA8, hB8, huf8, hpm8, hsb8, htb8, hposA8, hsupB8⟩ :=
          mintSharesAtCurrPrice_aa_effect hwM (by rw [haaEq] at h8; exact h8)
        peel rat s9 h9
        obtain ⟨-, c9, r9, rfl⟩ := getAARatio_instant_value h9
        have hf9 := BackFrame.of_withCallsRd (s := s8) c9 r9
        peel u10 s10 h10
        have hf10 := hf9.trans (updateSplitRatio_backFrame h10)
        have hw10 := hf10.stopW hw8
        have hsz10 : SupplyZeroImpliesNavZero s10 := by
          unfold SupplyZeroImpliesNavZero
          constructor
          · intro h0
            rw [hf10.supAA_eq, show s8.readAddrSlot IdleCDOCreditVault.AATranche.slot = aa from hw8.wired.aa_eq] at h0
            omega
          · intro h0
            rw [hf10.supBB_eq, show s8.readAddrSlot IdleCDOCreditVault.BBTranche.slot = bb from hw8.wired.bb_eq,
              hsupB8, hsupB_eq] at h0
            rw [hf10.navBB_eq, hB8, hB_eq]
            exact hc1.supplyZero.2 (by
              rw [show s1.readAddrSlot IdleCDOCreditVault.BBTranche.slot = bb from hw1.wired.bb_eq]; exact h0)
        have hfrSum : (if (frAmt != 0) = true then frAmt.val else 0) = frAmt.val := by
          by_cases hz : (frAmt != 0) = true
          · rw [if_pos hz]
          · rw [if_neg hz]
            have : frAmt = 0 := by simpa [bne_iff_ne] using hz
            rw [this]; rfl
        have hb10 : navAAOf s10 + navBBOf s10 + (unclaimedFeesOf s10 - fees0.val) ≤ stratBalOf s10 + tokenBalOf s10 := by
          rw [hf10.navAA_eq, hf10.navBB_eq, hf10.uf_eq, hf10.stratBal_eq, hf10.tokBal_eq,
            hA8, hB8, huf8, hsb8, htb8, hA_eq, hB_eq, huf_eq, hsb_eq, htb_eq, hfrSum, howVal]
          have h1b := hc1.backing
          rw [hpm1, hcash1] at h1b
          have hf0e : fees0.val = unclaimedFeesOf s1 := congrArg Core.Uint256.val hf0v
          omega
        exact hjpSettle fees0 s10 (by rw [hf10.this_eq, ht8]; exact hrefM) hw10
          (by rw [hf10.pmf_eq, hpm8, hpm_eq])
          (by rw [hf10.uf_eq, huf8, huf_eq]; have : fees0.val = unclaimedFeesOf s1 := congrArg Core.Uint256.val hf0v; omega)
          hb10 hsz10
          (by rw [hf10.addr_eq, hf10.this_eq, ha8, ht8]; exact hfrM)
          (by rw [hf10.addr_eq, hf10.this_eq, ha8, ht8]; exact hownM)
          (by rw [hf10.stratBal_eq, hf10.tokBal_eq, hsb8, htb8, hsb_eq, htb_eq]; rw [hcash1] at hnw1; exact hnw1)
          ⟨fun _ => by rw [hf10.tokBal_eq, htb8, htb_eq],
           fun hmf => by rw [hm] at hmf; cases hmf⟩ h
      clear_value jpMint2
      by_cases hfrz : (frAmt != 0) = true
      · rw [if_pos hfrz] at h
        peel ms1 sM hM1
        obtain ⟨hwM, htM, haM, hAM, hBM, hufM, hpmM, hsbM, htbM, _, hsupBM⟩ :=
          mintSharesAtCurrPrice_aa_effect hw1 (by rw [haaEq] at hM1; exact hM1)
        peelu
        exact hjpMint2 sM (by rw [htM]; exact href1) hwM
          (by rw [if_pos hfrz]; exact hAM) hBM hufM (hpmM.trans hpm1) hsbM
          (htbM.trans hcash1) hsupBM
          (by rw [haM, htM]; exact hc1.feeReceiver_ne)
          (by rw [haM, htM]; exact hc1.owner_ne) h
      · rw [if_neg hfrz] at h
        peelu
        exact hjpMint2 s1 href1 hw1 (by rw [if_neg hfrz]; omega) rfl rfl hpm1 rfl hcash1 rfl
          hc1.feeReceiver_ne hc1.owner_ne h
    · rw [if_neg hfne] at h
      peelu
      have hf0z : fees0.val = 0 := by
        have : fees0 = 0 := by simpa [bne_iff_ne] using hfne
        rw [this]; rfl
      exact hjpSettle fees0 s1 href1 hw1 hpm1 (by omega)
        (by have := hc1.backing; rw [hpm1] at this; omega)
        hc1.supplyZero hc1.feeReceiver_ne hc1.owner_ne hnw1
        ⟨fun _ => hcash1, fun hmf => by rw [hm] at hmf; cases hmf⟩ h
  · replace h := ite_app_neg hm h; h_beta
    have hmf : _mintInterest = false := Bool.eq_false_iff.mpr hm
    obtain ⟨hpwLe, hcashPre⟩ := hCashPre.2 hmf
    have hcash1 : tokenBalOf s1 = _grossInterest.val - _pendingWithdrawFees.val :=
      htok1.trans hcashPre
    h_zeta_scalar
    h_extract_jp jpAvail
    have hjpAvail : ∀ avail, avail.val = _grossInterest.val - _pendingWithdrawFees.val →
        jpAvail avail fees0 PUnit.unit s1 = .success () t → BackingInv t ∧ StopW strat tok aa bb t := by
      intro avail hav h
      dsimp -zeta only [jpAvail] at h
      h_extract_jp jpPay
      have hjpPay : ∀ fPaid,
          fPaid.val ≤ unclaimedFeesOf s1 → fPaid.val ≤ avail.val →
          jpPay fPaid PUnit.unit s1 = .success () t → BackingInv t ∧ StopW strat tok aa bb t := by
        intro fPaid hleU hleA h
        dsimp -zeta only [jpPay] at h
        peel tr s3 h3
        obtain ⟨hw3, ht3, ha3, hA3, hB3, huf3, hpm3, hsb3, hsz3, hle3, htb3⟩ :=
          transferFeeUnderlyings_effect hw1 hc1.feeReceiver_ne hc1.owner_ne h3
        exact hjpSettle fPaid s3 (by rw [ht3]; exact href1) hw3 (hpm3.trans hpm1)
          (by rw [huf3]; omega)
          (by rw [hA3, hB3, huf3, hsb3, htb3]; have := hc1.backing; rw [hpm1] at this; omega)
          (hsz3.symm ▸ hc1.supplyZero)
          (by rw [ha3, ht3]; exact hc1.feeReceiver_ne)
          (by rw [ha3, ht3]; exact hc1.owner_ne)
          (by rw [hsb3, htb3]; omega)
          ⟨fun hmt => (by rw [hmf] at hmt; cases hmt),
           fun _ => ⟨by omega, by rw [htb3, hcash1]⟩⟩ h
      clear_value jpPay
      have hf0e : fees0.val = unclaimedFeesOf s1 := congrArg Core.Uint256.val hf0v
      by_cases hgt : fees0 > avail
      · rw [if_pos hgt] at h
        h_zeta_scalar; peelu
        have hgt' : avail.val < fees0.val := hgt
        exact hjpPay avail (by omega) (le_refl _) h
      · rw [if_neg hgt] at h
        peelu
        have hle' : fees0.val ≤ avail.val := Nat.le_of_not_lt hgt
        exact hjpPay fees0 (by omega) hle' h
    clear_value jpAvail
    by_cases hg : _grossInterest > _pendingWithdrawFees
    · rw [if_pos hg] at h
      peel av s3 h3; obtain ⟨hsub, hs3⟩ := subU_success.mp h3; subst s3
      h_zeta_scalar; peelu
      exact hjpAvail av (safeSubU_some hsub).2 h
    · rw [if_neg hg] at h
      h_zeta_scalar; peelu
      have hle : _grossInterest.val ≤ _pendingWithdrawFees.val := Nat.le_of_not_lt hg
      exact hjpAvail 0 (by show (0 : Uint256).val = _; simp only [Core.Uint256.val_zero]; omega) h

/-- `stopS5` collects pending withdrawals, transfers cash fees & closing principal, books
performance fees, optionally mints strategy tokens, and hands off to `stopS6_backing`. -/
theorem stopS5_backing {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb _strategy : Address}
    {_newApr _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest
      _pendingWithdraws _lossAmount _amountToPullFromBorrower : Uint256}
    {_isRequestingAllFunds _mintInterest : Bool}
    {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok)
    (hw : StopW strat tok aa bb s) (hstrat : _strategy = strat)
    (hsz : SupplyZeroImpliesNavZero s)
    (hfr : s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot ≠ s.thisAddress)
    (hown : s.readAddrSlot IdleCDOEpochVariant._owner.slot ≠ s.thisAddress)
    (htok : tokenBalOf s = _amountToPullFromBorrower.val + _pendingWithdraws.val)
    (hRel : (_mintInterest = true → _isRequestingAllFunds = false ∧ _amountToPullFromBorrower = 0) ∧
      (_mintInterest = false →
        _amountToPullFromBorrower.val = _grossInterest.val + (if _isRequestingAllFunds = true then _totBorrowed.val else 0)))
    (h : stopS5 ctx _newApr _isRequestingAllFunds _strategy _pendingWithdrawFees
      _expectedInterest _totBorrowed _grossInterest _mintInterest _pendingWithdraws _lossAmount 0 s = .success () t) :
    BackingInv t ∧ StopW strat tok aa bb t := by
  subst _strategy
  simp -zeta only [stopS5] at h
  peel u1 s1 h1
  obtain ⟨hw1, ht1, ha1, -, -, -, -, -, hsz1, _, htb1⟩ := collectWithdrawFunds_effect hw h1
  have htok1 : tokenBalOf s1 = _amountToPullFromBorrower.val := by rw [htb1, htok]; omega
  have href1 : RefinesPareto ctx s1.thisAddress strat tok := by rw [ht1]; exact href
  have hfr1 : s1.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot ≠ s1.thisAddress := by
    rw [ha1, ht1]; exact hfr
  have hown1 : s1.readAddrSlot IdleCDOEpochVariant._owner.slot ≠ s1.thisAddress := by
    rw [ha1, ht1]; exact hown
  have hsz1' : SupplyZeroImpliesNavZero s1 := hsz1.symm ▸ hsz
  h_extract_jp jpS5A
  have hjpS5A : jpS5A () s1 = .success () t → BackingInv t ∧ StopW strat tok aa bb t := by
    intro h
    dsimp -zeta only [jpS5A] at h
    h_extract_jp jpClose
    have hjpClose : ∀ sC,
        RefinesPareto ctx sC.thisAddress strat tok →
        StopW strat tok aa bb sC →
        SupplyZeroImpliesNavZero sC →
        sC.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot ≠ sC.thisAddress →
        sC.readAddrSlot IdleCDOEpochVariant._owner.slot ≠ sC.thisAddress →
        ((_mintInterest = true → tokenBalOf sC = 0) ∧
          (_mintInterest = false →
            tokenBalOf sC = _amountToPullFromBorrower.val - _pendingWithdrawFees.val ∧
            _pendingWithdrawFees.val ≤ _amountToPullFromBorrower.val)) →
        jpClose () sC = .success () t → BackingInv t ∧ StopW strat tok aa bb t := by
      intro sC hrefC hwC hszC hfrC hownC hCashC h
      dsimp -zeta only [jpClose] at h
      h_extract_jp jpPerf
      have hjpPerf : ∀ sP,
          RefinesPareto ctx sP.thisAddress strat tok →
          StopW strat tok aa bb sP →
          SupplyZeroImpliesNavZero sP →
          sP.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot ≠ sP.thisAddress →
          sP.readAddrSlot IdleCDOEpochVariant._owner.slot ≠ sP.thisAddress →
          ((_mintInterest = true → tokenBalOf sP = 0) ∧
            (_mintInterest = false →
              _pendingWithdrawFees.val ≤ _grossInterest.val →
              tokenBalOf sP = _grossInterest.val - _pendingWithdrawFees.val)) →
          jpPerf () sP = .success () t → BackingInv t ∧ StopW strat tok aa bb t := by
        intro sP hrefP hwP hszP hfrP hownP hCashP h
        dsimp -zeta only [jpPerf] at h
        peel ip s2 h2; obtain ⟨hsubP, hs2⟩ := subU_success.mp h2; subst s2
        have hpwLe : _pendingWithdrawFees.val ≤ _grossInterest.val := (safeSubU_some hsubP).1
        peel uf s3 h3; obtain ⟨rfl, hs3⟩ := getStorage_inv h3; subst s3
        peel op s4 h4; obtain ⟨rfl, hs4⟩ := getStorage_inv h4; subst s4
        peel em s5 h5; obtain ⟨-, hs5⟩ := subU_success.mp h5; subst s5
        peel pf s6 h6; obtain ⟨-, hs6⟩ := BackingStop.performanceFee_success h6; subst s6
        peel nu s7 h7; obtain ⟨-, hs7⟩ := addU_success.mp h7; subst s7
        peel wu s8 h8; obtain rfl := setStorage_inv h8
        obtain ⟨hw8, ht8, ha8, -, -, -, -, -, htb8, hsz8⟩ := writeUnclaimedFees_frame nu hwP
        have href8 : RefinesPareto ctx (sP.writeSlot IdleCDOEpochVariant.unclaimedFees.slot nu).thisAddress strat tok := hrefP
        have hfr8 : (sP.writeSlot IdleCDOEpochVariant.unclaimedFees.slot nu).readAddrSlot IdleCDOEpochVariant.feeReceiver.slot ≠
            (sP.writeSlot IdleCDOEpochVariant.unclaimedFees.slot nu).thisAddress := by rw [ha8, ht8]; exact hfrP
        have hown8 : (sP.writeSlot IdleCDOEpochVariant.unclaimedFees.slot nu).readAddrSlot IdleCDOEpochVariant._owner.slot ≠
            (sP.writeSlot IdleCDOEpochVariant.unclaimedFees.slot nu).thisAddress := by rw [ha8, ht8]; exact hownP
        have hsz8' : SupplyZeroImpliesNavZero (sP.writeSlot IdleCDOEpochVariant.unclaimedFees.slot nu) := hsz8.symm ▸ hszP
        h_extract_jp jpS6
        have hjpS6 : ∀ s6,
            RefinesPareto ctx s6.thisAddress strat tok →
            StopW strat tok aa bb s6 →
            SupplyZeroImpliesNavZero s6 →
            s6.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot ≠ s6.thisAddress →
            s6.readAddrSlot IdleCDOEpochVariant._owner.slot ≠ s6.thisAddress →
            ((_mintInterest = true → tokenBalOf s6 = 0) ∧
              (_mintInterest = false →
                _pendingWithdrawFees.val ≤ _grossInterest.val ∧
                tokenBalOf s6 = _grossInterest.val - _pendingWithdrawFees.val)) →
            jpS6 () s6 = .success () t → BackingInv t ∧ StopW strat tok aa bb t := by
          intro s6 href6 hw6 hsz6 hfr6 hown6 hCash6 h
          dsimp -zeta only [jpS6] at h
          exact stopS6_backing href6 hw6 rfl hsz6 hfr6 hown6 hCash6 h
        clear_value jpS6
        by_cases hm : _mintInterest = true
        · replace h := ite_app_pos hm h; h_beta
          h_extract_jp jpAddPwf
          have hjpAddPwf : ∀ sM,
              RefinesPareto ctx sM.thisAddress strat tok →
              StopW strat tok aa bb sM →
              SupplyZeroImpliesNavZero sM →
              sM.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot ≠ sM.thisAddress →
              sM.readAddrSlot IdleCDOEpochVariant._owner.slot ≠ sM.thisAddress →
              tokenBalOf sM = 0 →
              jpAddPwf () sM = .success () t → BackingInv t ∧ StopW strat tok aa bb t := by
            intro sM hrefM hwM hszM hfrM hownM htbM h
            dsimp -zeta only [jpAddPwf] at h
            peel u0 s9 h9; obtain ⟨rfl, hs9⟩ := getStorage_inv h9; subst s9
            peel wf s10 h10; obtain ⟨-, hs10⟩ := addU_success.mp h10; subst s10
            peel wu2 s11 h11; obtain rfl := setStorage_inv h11
            obtain ⟨hw11, ht11, ha11, -, -, -, -, -, htb11, hsz11⟩ := writeUnclaimedFees_frame wf hwM
            exact hjpS6 _ (by rw [ht11]; exact hrefM) hw11 (hsz11.symm ▸ hszM)
              (by rw [ha11, ht11]; exact hfrM) (by rw [ha11, ht11]; exact hownM)
              ⟨fun _ => htb11.trans htbM, fun hmf => by rw [hm] at hmf; cases hmf⟩ h
          clear_value jpAddPwf
          by_cases hg : (_grossInterest != 0) = true
          · rw [if_pos hg] at h
            peel sm sM hM
            obtain ⟨hwM, htM, haM, -, -, -, -, htbM, hszM⟩ := strategyMintTokens_effect hw8 hM
            exact hjpAddPwf sM (by rw [htM]; exact href8) hwM (hszM.symm ▸ hsz8')
              (by rw [haM, htM]; exact hfr8) (by rw [haM, htM]; exact hown8)
              (htbM.trans (htb8.trans (hCashP.1 hm))) h
          · rw [if_neg hg] at h
            peelu
            exact hjpAddPwf _ href8 hw8 hsz8' hfr8 hown8 (htb8.trans (hCashP.1 hm)) h
        · rw [if_neg hm] at h
          have hmf : _mintInterest = false := Bool.eq_false_iff.mpr hm
          peelu
          exact hjpS6 _ href8 hw8 hsz8' hfr8 hown8
            ⟨fun hmt => (by rw [hmf] at hmt; cases hmt),
             fun _ => ⟨hpwLe, htb8.trans (hCashP.2 hmf hpwLe)⟩⟩ h
      clear_value jpPerf
      by_cases hcl : _isRequestingAllFunds = true
      · rw [if_pos hcl] at h
        peel tr s2 h2
        obtain ⟨hw2, ht2, ha2, -, -, -, -, -, hsz2, _, htb2⟩ :=
          transferUnderlyings_effect hwC hwC.wired.ne_strat.symm h2
        exact hjpPerf s2 (by rw [ht2]; exact hrefC) hw2 (hsz2.symm ▸ hszC)
          (by rw [ha2, ht2]; exact hfrC) (by rw [ha2, ht2]; exact hownC)
          ⟨fun hm => (by have := (hRel.1 hm).1; rw [hcl] at this; cases this),
           fun hmf hpwLe => (by
             have hr := hRel.2 hmf; rw [if_pos hcl] at hr
             have hc' := hCashC.2 hmf; rw [htb2, hc'.1, hr]; omega)⟩ h
      · rw [if_neg hcl] at h
        peelu
        exact hjpPerf sC hrefC hwC hszC hfrC hownC
          ⟨hCashC.1, fun hmf _ => (by
            have hr := hRel.2 hmf; rw [if_neg hcl] at hr
            have hc' := hCashC.2 hmf; rw [hc'.1, hr]; omega)⟩ h
    clear_value jpClose
    by_cases hm : _mintInterest = true
    · rw [if_pos hm] at h
      peelu
      have ha0 := (hRel.1 hm).2
      exact hjpClose s1 href1 hw1 hsz1' hfr1 hown1
        ⟨fun _ => by rw [htok1, ha0]; rfl, fun hmf => by rw [hm] at hmf; cases hmf⟩ h
    · rw [if_neg hm] at h
      have hmf : _mintInterest = false := Bool.eq_false_iff.mpr hm
      peel tr s2 h2
      obtain ⟨hw2, ht2, ha2, -, -, -, -, -, hsz2, hle2, htb2⟩ :=
        transferFeeUnderlyings_effect hw1 hfr1 hown1 h2
      exact hjpClose s2 (by rw [ht2]; exact href1) hw2 (hsz2.symm ▸ hsz1')
        (by rw [ha2, ht2]; exact hfr1) (by rw [ha2, ht2]; exact hown1)
        ⟨fun hmt => (by rw [hmf] at hmt; cases hmt),
         fun _ => ⟨by rw [htb2, htok1], by rw [← htok1]; exact hle2⟩⟩ h
  clear_value jpS5A
  simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
  peelu
  exact hjpS5A h

/-- `stopS4` handles the `tryWith` pull: success runs `stopS5_backing`, catch runs
`BackingStop.handleBorrowerDefault_backing` (and sets `defaulted ≠ 0`). -/
theorem stopS4_backing {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb _strategy : Address}
    {_newApr _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest
      _amountToPullFromBorrower _pendingWithdraws _lossAmount toPull : Uint256}
    {_isRequestingAllFunds _mintInterest : Bool}
    {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok)
    (hw : StopW strat tok aa bb s) (hstrat : _strategy = strat)
    (hb : BackingInv s) (hcash : tokenBalOf s = 0)
    (htoPull : toPull.val = _amountToPullFromBorrower.val + _pendingWithdraws.val)
    (hRel : (_mintInterest = true → _isRequestingAllFunds = false ∧ _amountToPullFromBorrower = 0) ∧
      (_mintInterest = false →
        _amountToPullFromBorrower.val = _grossInterest.val + (if _isRequestingAllFunds = true then _totBorrowed.val else 0)))
    (h : stopS4 ctx _newApr _isRequestingAllFunds _strategy _pendingWithdrawFees
      _expectedInterest _totBorrowed _grossInterest _mintInterest _amountToPullFromBorrower
      _pendingWithdraws _lossAmount 0 toPull s = .success () t) :
    BackingInv t ∧ (t.readSlot IdleCDOEpochVariant.defaulted.slot = 0 → StopW strat tok aa bb t) := by
  simp -zeta only [stopS4] at h
  rcases tryWith_success.mp h with ⟨u1, s1, hok, hcont⟩ | ⟨msg, s1, hrev, hcatch⟩
  · cases u1
    obtain ⟨hw1, ht1, ha1, -, -, -, -, -, hsz1, htb1⟩ := getFundsFromBorrower_effect hw hcash hok
    obtain ⟨hbT, hwT⟩ := stopS5_backing (by rw [ht1]; exact href) hw1 hstrat
      (hsz1.symm ▸ hb.supplyZero) (by rw [ha1, ht1]; exact hb.feeReceiver_ne)
      (by rw [ha1, ht1]; exact hb.owner_ne) (htb1.trans htoPull) hRel hcont
    exact ⟨hbT, fun _ => hwT⟩
  · have h := hcatch; clear hcatch
    peel req s2 hadd; obtain ⟨-, hs2⟩ := addU_success.mp hadd; subst s2
    obtain ⟨hbT, -⟩ := BackingStop.handleBorrowerDefault_backing hw.pb0 hb h
    have hdef := handleBorrowerDefault_defaulted hw.pb0 h
    exact ⟨hbT, fun h0 => absurd h0 hdef⟩

/-- `stopS3` skips the programmable-borrower branch (since `pb0`), computes `toPull`,
and hands off to `stopS4_backing`. -/
theorem stopS3_backing {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb _strategy : Address}
    {_newApr _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest
      _amountToPullFromBorrower _pendingWithdraws _lossAmount : Uint256}
    {_isRequestingAllFunds _mintInterest : Bool}
    {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok)
    (hw : StopW strat tok aa bb s) (hstrat : _strategy = strat)
    (hb : BackingInv s) (hcash : tokenBalOf s = 0)
    (hRel : (_mintInterest = true → _isRequestingAllFunds = false ∧ _amountToPullFromBorrower = 0) ∧
      (_mintInterest = false →
        _amountToPullFromBorrower.val = _grossInterest.val + (if _isRequestingAllFunds = true then _totBorrowed.val else 0)))
    (h : stopS3 ctx _newApr _isRequestingAllFunds _strategy _pendingWithdrawFees
      _expectedInterest _totBorrowed _grossInterest _mintInterest _amountToPullFromBorrower
      _pendingWithdraws _lossAmount s = .success () t) :
    BackingInv t ∧ (t.readSlot IdleCDOEpochVariant.defaulted.slot = 0 → StopW strat tok aa bb t) := by
  simp -zeta only [stopS3] at h
  peel pb s1 h1; obtain ⟨hpbv, hs1⟩ := getStorage_inv h1; subst s1
  rw [hw.pb0] at hpbv; subst pb
  h_zeta_scalar
  h_extract_jp jpS4
  have hjpS4 : jpS4 0 () s = .success () t →
      BackingInv t ∧ (t.readSlot IdleCDOEpochVariant.defaulted.slot = 0 → StopW strat tok aa bb t) := by
    intro h
    dsimp -zeta only [jpS4] at h
    peel toPull s2 h2; obtain ⟨hadd, hs2⟩ := addU_success.mp h2; subst s2
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    exact stopS4_backing href hw hstrat hb hcash (safeAddU_some hadd).1 hRel h
  clear_value jpS4
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  peelu
  exact hjpS4 h

/-- `stopS2` checks optional APR cap, accrues management fees, updates `expectedEpochInterest`
and `pendingWithdrawFees`, previews loss-adjusted withdrawals, and calls `stopS3_backing`. -/
theorem stopS2_backing {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb _strategy : Address}
    {_newApr _lossAmount0 _interest _pendingWithdrawFees _expectedInterest _totBorrowed
      _grossInterest _amountToPullFromBorrower _pendingWithdraws : Uint256}
    {_isRequestingAllFunds _mintInterest : Bool}
    {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok)
    (hw : StopW strat tok aa bb s) (hstrat : _strategy = strat)
    (hb : BackingInv s) (hcash : tokenBalOf s = 0)
    (hRel : (_mintInterest = true → _isRequestingAllFunds = false ∧ _amountToPullFromBorrower = 0) ∧
      (_mintInterest = false →
        _amountToPullFromBorrower.val = _grossInterest.val + (if _isRequestingAllFunds = true then _totBorrowed.val else 0)))
    (h : stopS2 ctx _newApr _lossAmount0 _isRequestingAllFunds _strategy _interest
      _pendingWithdrawFees _expectedInterest _totBorrowed _grossInterest _mintInterest
      _amountToPullFromBorrower _pendingWithdraws PUnit.unit s = .success () t) :
    BackingInv t ∧ (t.readSlot IdleCDOEpochVariant.defaulted.slot = 0 → StopW strat tok aa bb t) := by
  simp -zeta only [stopS2] at h
  peel u1 s1 h1
  obtain ⟨hb1, hw1, htb1⟩ := accrueManagementFee_stop hw hb h1
  have hcash1 : tokenBalOf s1 = 0 := htb1.trans hcash
  peel u2 s2 h2; obtain rfl := setStorage_inv h2
  peel u3 s3 h3; obtain rfl := setStorage_inv h3
  have hf3 := (BackFrame.of_writeSlot (s := s1) IdleCDOEpochVariant.expectedEpochInterest.slot _grossInterest
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (BackFrame.of_writeSlot IdleCDOEpochVariant.pendingWithdrawFees.slot _pendingWithdrawFees
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  peel pair s4 h4
  rcases pair with ⟨pendingToFund, activeLoss⟩
  have hf4 := hf3.trans (back_preview ctx _strategy _lossAmount0 _ _ _ trivial h4).1
  have href4 : RefinesPareto ctx s4.thisAddress strat tok := by
    have hthis1 : s1.thisAddress = s.thisAddress := by
      obtain ⟨-, -, -, -, -, -, -, -, -, rfl⟩ := stopEpoch_accrue_success ctx h1; rfl
    rw [hf4.this_eq, hthis1]; exact href
  exact stopS3_backing href4 (hf4.stopW hw1) hstrat (hf4.backingInv hb1)
    (hf4.tokBal_eq.trans hcash1) hRel h

/-- `stopS1` skims donated assets (establishing `tokenBalOf = 0`), prepares APR0 interest,
computes closing/minting parameters, and calls `stopS2_backing`. -/
theorem stopS1_backing {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb _strategy : Address}
    {_newApr _interest0 _lossAmount0 _pendingWithdrawFees : Uint256}
    {_isRequestingAllFunds : Bool}
    {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok)
    (hw : StopW strat tok aa bb s) (hstrat : _strategy = strat)
    (hb : BackingInv s)
    (h : stopS1 ctx _newApr _interest0 _lossAmount0 _isRequestingAllFunds _strategy
      _pendingWithdrawFees s = .success () t) :
    BackingInv t ∧ (t.readSlot IdleCDOEpochVariant.defaulted.slot = 0 → StopW strat tok aa bb t) := by
  subst _strategy
  simp -zeta only [stopS1] at h
  peel bs s1 h1
  unfold IdleCDOEpochVariant._beforeStopEpoch at h1
  obtain ⟨rfl, rfl⟩ := pure_success.mp h1
  h_zeta_scalar
  peel sk s2 h2
  have hjS := skim_success href hw.wired h2
  have hkS : AddrKeep s s2 := (keep_underlyingsTo s _ _ (by
    change s.thisAddress.toNat ≠ (s.readAddrSlot 207).toNat
    rw [hw.wired.tok_eq]; exact natne hw.wired.ne_tok)).of_jrnl hjS
  have hpbS : s2.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot =
      s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot := by
    rw [stopJrnl_readSlot hjS]
    unfold skimState
    rw [readSlot_eq_sw, readSlot_eq_sw]
    exact underlyingsTo_frame s _ _ (.slot _) (by simp [OwnAlias]) trivial (by simp)
  have hw2 := hw.of_keep hkS hpbS
  have hb2 : BackingInv s2 := backingInv_of_jrnl (backingInv_skimState hw.wired hb) hjS
  have hcash2 : tokenBalOf s2 = 0 := by
    show (s2.storageWords (.scoped (s2.readAddrSlot 207).toNat (.map 0 s2.thisAddress))).val = 0
    rw [hw2.wired.tok_eq, hjS.sw, hkS.this_eq]
    rw [Pending.skim_cash_word hw.wired hb]; rfl
  have href2 : RefinesPareto ctx s2.thisAddress strat tok := by rw [hkS.this_eq]; exact href
  h_extract_jp jpLoss
  have hjpLoss : ∀ sL, BackFrame s2 sL → jpLoss () sL = .success () t →
      BackingInv t ∧ (t.readSlot IdleCDOEpochVariant.defaulted.slot = 0 → StopW strat tok aa bb t) := by
    intro sL hfL h
    dsimp -zeta only [jpLoss] at h
    have hwL := hfL.stopW hw2
    peel res s3 h3
    rw [stopEpoch_resolveInterest_success _ sL hwL.pb0] at h3
    cases h3
    h_zeta_scalar
    h_extract_jp jpCap
    have hjpCap : ∀ sK, BackFrame sL sK → jpCap () sK = .success () t →
        BackingInv t ∧ (t.readSlot IdleCDOEpochVariant.defaulted.slot = 0 → StopW strat tok aa bb t) := by
      intro sK hfK h
      dsimp -zeta only [jpCap] at h
      have hfLK := hfL.trans hfK
      have hwK := hfLK.stopW hw2
      peel ip2 s4 h4; obtain ⟨rfl, hs4⟩ := getStorage_inv h4; subst s4
      peel pair s5 h5
      rcases pair with ⟨prepared, adjustedFees⟩
      have hf5 := hfLK.trans (prepareStopEpoch_backFrame hwK h5)
      h_zeta_scalar; h_zeta_scalar
      peel pw s6 h6
      have hf6 := hf5.trans (back_stratPending strat _ _ _ trivial h6).1
      h_zeta_scalar
      h_zeta_scalar
      h_extract_jp jpCloseCalc
      have hjpCloseCalc : ∀ expInt pw' totB sC, BackFrame s2 sC →
          expInt.val = prepared.val + (if _isRequestingAllFunds = true then totB.val else 0) →
          jpCloseCalc expInt pw' totB PUnit.unit sC = .success () t →
          BackingInv t ∧ (t.readSlot IdleCDOEpochVariant.defaulted.slot = 0 → StopW strat tok aa bb t) := by
        intro expInt pw' totB sC hfC hg h
        dsimp -zeta only [jpCloseCalc] at h
        peel im s7 h7; obtain ⟨rfl, hs7⟩ := getStorage_inv h7; subst s7
        h_zeta_scalar; h_zeta_scalar
        h_extract_jp jpS2
        have hrefC : RefinesPareto ctx sC.thisAddress strat tok := by rw [hfC.this_eq]; exact href2
        set mintInt : Bool := (sC.readSlot IdleCDOEpochVariant.isInterestMinted.slot != 0 && _isRequestingAllFunds == false)
        by_cases hm : mintInt = true
        · rw [if_pos hm] at h
          h_zeta_scalar; peelu
          dsimp -zeta only [jpS2] at h
          have hnotCl : _isRequestingAllFunds = false := by
            have : (_isRequestingAllFunds == false) = true := (Bool.and_eq_true _ _ |>.mp hm).2
            exact beq_iff_eq.mp this
          exact stopS2_backing hrefC (hfC.stopW hw2) rfl (hfC.backingInv hb2)
            (hfC.tokBal_eq.trans hcash2)
            ⟨fun _ => ⟨hnotCl, rfl⟩, fun hmf => (by dsimp only [mintInt] at hm; rw [hm] at hmf; cases hmf)⟩ h
        · rw [if_neg hm] at h
          peelu
          dsimp -zeta only [jpS2] at h
          exact stopS2_backing hrefC (hfC.stopW hw2) rfl (hfC.backingInv hb2)
            (hfC.tokBal_eq.trans hcash2)
            ⟨fun hmt => absurd hmt hm, fun _ => hg⟩ h
      clear_value jpCloseCalc
      by_cases hcl : _isRequestingAllFunds = true
      · rw [if_pos hcl] at h
        peel st s7 h7; obtain ⟨rfl, hs7⟩ := getStorageAddr_inv h7; subst s7
        peel sb s8 h8; obtain ⟨c8, r8, rfl⟩ := stopEpoch_contractBalance_state ctx _ h8
        have hf8 := hf6.trans (BackFrame.of_withCallsRd c8 r8)
        peel tb s9 h9; obtain ⟨-, hs9⟩ := addU_success.mp h9; subst s9
        h_zeta_scalar
        peel ei s10 h10; obtain ⟨hadd, hs10⟩ := addU_success.mp h10; subst s10
        h_zeta_scalar; peelu
        exact hjpCloseCalc ei pw tb _ hf8 (by rw [if_pos hcl]; exact (safeAddU_some hadd).1) h
      · rw [if_neg hcl] at h
        peelu
        exact hjpCloseCalc prepared pw 0 s6 hf6 (by rw [if_neg hcl]; omega) h
    clear_value jpCap
    split at h
    · peel ma s4 h4; have hf4 := (back_stratMaxApr strat _ _ _ trivial h4).1
      split at h
      · peel cv s5 h5; have hf5 := hf4.trans (back_contractValue ctx _ _ _ trivial h5).1
        peel ap0 s6 h6; have hf6 := hf5.trans (back_stratApr0TotalPrincipal strat _ _ _ trivial h6).1
        peel cb s7 h7; obtain ⟨-, hs7⟩ := addU_success.mp h7; subst s7
        peel cap s8 h8; have hf8 := hf6.trans (back_calcInterestWithApr cb ma _ _ _ trivial h8).1
        peel cwf s9 h9; obtain ⟨-, hs9⟩ := addU_success.mp h9; subst s9
        peel chk s10 h10; obtain ⟨-, hs10⟩ := stopEpoch_checkNotAllowed_success _ _ _ h10; subst s10
        exact hjpCap s8 hf8 h
      · peelu; exact hjpCap s4 hf4 h
    · peelu; exact hjpCap sL (BackFrame.refl sL) h
  clear_value jpLoss
  split at h
  · peel chk s3 h3; obtain ⟨-, hs3⟩ := stopEpoch_checkNotAllowed_success _ _ _ h3; subst s3
    peel sf s4 h4; have hf4 := (back_isSingleTrancheFixedRate strat _ _ _ trivial h4).1
    split at h
    · peelu; exact hjpLoss s4 hf4 h
    · peel w s5 h5; obtain rfl := setStorage_inv h5
      exact hjpLoss _ (hf4.trans (BackFrame.of_writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
        _pendingWithdrawFees (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) h
  · peelu
    exact hjpLoss s2 (BackFrame.refl s2) h

/-- `stopS0` checks authorization, mode, epoch running/end date, instant withdrawals, and
override bounds, then hands off to `stopS1_backing`. -/
theorem stopS0_backing {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address}
    {_newApr _interest0 _lossAmount0 : Uint256}
    {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok)
    (hw : StopW strat tok aa bb s) (hb : BackingInv s)
    (h : stopS0 ctx _newApr _interest0 _lossAmount0 s = .success () t) :
    BackingInv t ∧ (t.readSlot IdleCDOEpochVariant.defaulted.slot = 0 → StopW strat tok aa bb t) := by
  simp -zeta only [stopS0] at h
  peel auth s1 h1
  obtain ⟨rd, rfl⟩ := stopEpoch_authorize_state s s1 (by cases auth; exact h1)
  have hf1 : BackFrame s { s with returndata := rd } := BackFrame.of_storage rfl rfl
  have hw1 := hf1.stopW hw
  h_zeta_scalar
  peel mode s2 h2
  rw [stopEpoch_mode_success { s with returndata := rd } hw1.pb0] at h2
  cases h2
  peel st s3 h3; obtain ⟨hst, hs3⟩ := getStorageAddr_inv h3; subst s3
  have hstEq : st = strat := hst.trans hw1.wired.strat_eq
  peel pwf s4 h4; obtain ⟨rfl, hs4⟩ := getStorage_inv h4; subst s4
  h_zeta_scalar
  peel run s5 h5; obtain ⟨rfl, hs5⟩ := getStorage_inv h5; subst s5
  peel now s6 h6; obtain ⟨rfl, hs6⟩ := blockTimestamp_inv h6; subst s6
  peel eed s7 h7; obtain ⟨rfl, hs7⟩ := getStorage_inv h7; subst s7
  h_extract_jp jpGuard
  have hjpGuard : ∀ sG, BackFrame s sG →
      jpGuard ({ s with returndata := rd }.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) () sG = .success () t →
      BackingInv t ∧ (t.readSlot IdleCDOEpochVariant.defaulted.slot = 0 → StopW strat tok aa bb t) := by
    intro sG hfG h
    dsimp -zeta only [jpGuard] at h
    h_extract_jp jpS1
    have hjpS1 : ∀ sA, BackFrame s sA →
        jpS1 ({ s with returndata := rd }.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) () sA = .success () t →
        BackingInv t ∧ (t.readSlot IdleCDOEpochVariant.defaulted.slot = 0 → StopW strat tok aa bb t) := by
      intro sA hfA h
      dsimp -zeta only [jpS1] at h
      h_zeta_scalar
      have hrefA : RefinesPareto ctx sA.thisAddress strat tok := by rw [hfA.this_eq]; exact href
      exact stopS1_backing hrefA (hfA.stopW hw) hstEq (hfA.backingInv hb) h
    clear_value jpS1
    split at h
    · peel sf s8 h8
      have hf8 := hfG.trans (back_isSingleTrancheFixedRate st _ _ _ trivial h8).1
      h_zeta_scalar
      h_extract_jp jpMin
      have hjpMin : ∀ minOv sM, BackFrame s sM →
          jpMin minOv PUnit.unit sM = .success () t →
          BackingInv t ∧ (t.readSlot IdleCDOEpochVariant.defaulted.slot = 0 → StopW strat tok aa bb t) := by
        intro minOv sM hfM h
        dsimp -zeta only [jpMin] at h
        split at h
        · peel u s9 h9; exact absurd h9 revertCustomError_not_success
        · peel cur s9 h9
          have hf9 := hfM.trans (back_getUnscaledApr st _ _ _ trivial h9).1
          peel chk s10 h10; obtain ⟨-, hs10⟩ := stopEpoch_checkNotAllowed_success _ _ _ h10; subst s10
          exact hjpS1 s9 hf9 h
      clear_value jpMin
      split at h
      · peel ex s9 h9; obtain ⟨rfl, hs9⟩ := getStorage_inv h9; subst s9
        h_zeta_scalar; peelu
        exact hjpMin _ s8 hf8 h
      · peelu
        exact hjpMin _ s8 hf8 h
    · peelu
      exact hjpS1 sG hfG h
  clear_value jpGuard
  split at h
  · peel u s8 h8; exact absurd h8 revertCustomError_not_success
  · peel pi s8 h8; have hf8 := hf1.trans (back_pendingInstant _ _ _ trivial h8).1
    peel chk s9 h9; obtain ⟨-, hs9⟩ := stopEpoch_checkNotAllowed_success _ _ _ h9; subst s9
    exact hjpGuard s8 hf8 h

/-! ### 4. Public B6 theorems: `_stopEpoch`, `stopEpoch`, `stopEpochWithDuration` -/

theorem stopEpoch_internal_backing {ctx : Contracts.ExecutableCallContext}
    {apr interest loss : Uint256} {s t : ContractState}
    (hD : Invariant.DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (Invariant.strategyOf s) (Invariant.tokenOf s))
    (hb : BackingInv s)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr interest loss s = .success () t) :
    BackingInv t ∧
      (t.readSlot IdleCDOEpochVariant.defaulted.slot = 0 →
        StopW (Invariant.strategyOf s) (Invariant.tokenOf s) (Invariant.aaOf s) (Invariant.bbOf s) t) := by
  rw [stopEpoch_segments] at h
  exact stopS0_backing href (StopW.of_deployment hD) hb h

theorem backingStop_ne : BackingShardStop.BackingStopNe := by
  constructor
  · intro ctx apr interest s t hD _ href hb h
    exact (stopEpoch_internal_backing hD href hb
      (by simpa only [IdleCDOEpochVariant.stopEpoch] using h)).1
  · intro ctx apr interest duration loss s t hD _ href hb h
    obtain ⟨u, hu, hbr⟩ := stopEpoch_duration_success ctx apr interest duration loss s t h
    obtain ⟨hbu, hwu⟩ := stopEpoch_internal_backing hD href hb hu
    rcases hbr with halt | hupdate
    · obtain ⟨-, rfl⟩ := halt
      exact hbu
    · obtain ⟨⟨-, hdef0⟩, rd, hscaled⟩ := hupdate
      have hwU := hwu hdef0
      have hf0 : BackFrame u { u with returndata := rd } := BackFrame.of_storage rfl rfl
      have hf1 := hf0.trans (BackFrame.of_writeSlot IdleCDOEpochVariant.epochDuration.slot duration
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      have hf2 := hf1.trans (BackFrame.of_writeSlot IdleCDOEpochVariant.bufferPeriod.slot
        (u.readSlot IdleCDOEpochVariant.bufferPeriod.slot)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      have hf3 := hf2.trans (setScaledApr_backFrame (hf2.stopW hwU) hscaled)
      exact hf3.backingInv hbu

theorem backingStop_proved : Pending.BackingStop :=
  BackingShardStop.backingStop_of_ne backingStop_ne

end ParetoCreditVault.Audit.Verity.Source.BackingStopWalk
