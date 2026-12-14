import ParetoCreditVault.Audit.Verity.Source.Strategy.IdleCreditVault

/-!
Gate-1 parity (strategy half): the infrastructure lemmas of the former
hand-written `Audit/Verity/Gate1.lean` (deleted once all 16 lemmas were
re-proved here; statements recorded in `audit/briefs/closure-gate1-parity.md`)
that mention only the strategy, restated against the
`verity_contract`-generated definitions under `Audit/Verity/Source/Strategy/`.
Statements keep the Gate-1 shape (same hypotheses on the pre-state, same
rollback conclusions). The lemmas that mention `IdleCDOEpochVariant`
(Gate-1 numbers 12, 14, 15, 16) live in `Gate1ParityEpoch.lean` so that the
two halves build independently.

Naming: `Strategy.IdleCreditVault._setApr` etc. are the macro-generated
executable bodies; storage lenses are the generated `StorageSlot`s
(`IdleCreditVault.lastApr` = slot 206, `unscaledApr` = 217, `maxApr` = 221,
`idleCDO` = 205, `manager` = 208, `_owner` = 51). Functions whose body makes an
external call take the executable call context as their first argument
(`finalizeDefaultRecovery ctx ...`, `claimWithdrawRequest ctx ...`).

Lemma 2 (`live_cdo__getStrategyApr_is_external_getApr`) needs the CDO to
execute the strategy body in the same evolving world; since the Verity pin
`6cbcbd51` (G1 fix #2430) bound `linked_contracts` calls lower to
`Contract.hopCallView`, and lemma 2 lives in `Gate1ParityCdo.lean`.
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Gate1Parity

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source.Strategy

/-- Convenience: the generated storage lenses as plain slot numbers. -/
abbrev lastAprSlot : Nat := IdleCreditVault.lastApr.slot
abbrev unscaledAprSlot : Nat := IdleCreditVault.unscaledApr.slot
abbrev maxAprSlot : Nat := IdleCreditVault.maxApr.slot
abbrev apr0TotalPrincipalSlot : Nat := IdleCreditVault.apr0TotalPrincipal.slot
abbrev idleCDOSlot : Nat := IdleCreditVault.idleCDO.slot
abbrev managerSlot : Nat := IdleCreditVault.manager.slot
abbrev ownerSlot : Nat := IdleCreditVault._owner.slot

/-- The generated lenses sit at the solc 0.8.10 layout slots. -/
example : lastAprSlot = 206 ∧ unscaledAprSlot = 217 ∧ maxAprSlot = 221 ∧
    idleCDOSlot = 205 ∧ managerSlot = 208 ∧ ownerSlot = 51 := by
  decide

/-- Lemma 1: live `getApr` reads `lastApr`. -/
theorem live_getApr_reads_lastApr (s : ContractState) :
    IdleCreditVault.getApr s = ContractResult.success (s.readSlot lastAprSlot) s := by
  simp [IdleCreditVault.getApr, getStorage, _root_.Verity.pure, _root_.Verity.bind, Bind.bind, Pure.pure]

/-- Lemma 3: internal `_setApr` with the CDO set and an unauthorized caller reverts. -/
theorem setApr_rejected_caller (ctx : Contracts.ExecutableCallContext) (s : ContractState) (apr : Uint256)
    (hcdo : s.readAddrSlot idleCDOSlot ≠ zeroAddress)
    (hsender : s.sender ≠ s.readAddrSlot idleCDOSlot)
    (hmanager : s.sender ≠ s.readAddrSlot managerSlot) :
    IdleCreditVault._setApr ctx apr s = ContractResult.revert "NotAllowed()" s := by
  have hcdo0 : s.readAddrSlot idleCDOSlot ≠ 0 := hcdo
  simp [IdleCreditVault._setApr, msgSender, getStorageAddr, getStorage, setStorage, _root_.Verity.require, _root_.Verity.pure, _root_.Verity.bind, Bind.bind, Pure.pure, Contract.run, Contracts.revertCustomError, Contracts.formatCustomError, hcdo0, hsender, hmanager]

/-- Lemma 4: the same call under `Contract.run` restores the pre-state. -/
theorem setApr_rejected_caller_rolls_back (ctx : Contracts.ExecutableCallContext) (s : ContractState) (apr : Uint256)
    (hcdo : s.readAddrSlot idleCDOSlot ≠ zeroAddress)
    (hsender : s.sender ≠ s.readAddrSlot idleCDOSlot)
    (hmanager : s.sender ≠ s.readAddrSlot managerSlot) :
    (IdleCreditVault._setApr ctx apr).run s = ContractResult.revert "NotAllowed()" s := by
  simp [Contract.run, setApr_rejected_caller ctx s apr hcdo hsender hmanager]

/-- Lemma 5: with the CDO unset, an APR above a nonzero cap reverts (when the
unscaled APR / APR-zero principal switch guard does not fire first). -/
theorem setApr_above_cap (ctx : Contracts.ExecutableCallContext) (s : ContractState) (apr : Uint256)
    (hcdo : s.readAddrSlot idleCDOSlot = zeroAddress)
    (hapr0 : (s.readSlot apr0TotalPrincipalSlot).val = 0)
    (hcap : (s.readSlot maxAprSlot).val ≠ 0)
    (habove : (s.readSlot maxAprSlot).val < apr.val) :
    IdleCreditVault._setApr ctx apr s = ContractResult.revert "NotAllowed()" s := by
  have hapr0_0 : s.readSlot apr0TotalPrincipalSlot = 0 := _root_.Verity.Core.Uint256.ext hapr0
  have hcap0 : s.readSlot maxAprSlot ≠ 0 := fun h => hcap (by rw [h]; rfl)
  simp [IdleCreditVault._setApr, msgSender, getStorageAddr, getStorage, setStorage, _root_.Verity.require, _root_.Verity.pure, _root_.Verity.bind, Bind.bind, Pure.pure, Contract.run, Contracts.revertCustomError, Contracts.formatCustomError, hcdo, hapr0_0, hcap0, habove]

/-- Lemma 6. -/
theorem setApr_above_cap_rolls_back (ctx : Contracts.ExecutableCallContext) (s : ContractState) (apr : Uint256)
    (hcdo : s.readAddrSlot idleCDOSlot = zeroAddress)
    (hapr0 : (s.readSlot apr0TotalPrincipalSlot).val = 0)
    (hcap : (s.readSlot maxAprSlot).val ≠ 0)
    (habove : (s.readSlot maxAprSlot).val < apr.val) :
    (IdleCreditVault._setApr ctx apr).run s = ContractResult.revert "NotAllowed()" s := by
  simp [Contract.run, setApr_above_cap ctx s apr hcdo hapr0 hcap habove]

/-- A word-slot write does not move address slots or the sender. -/
private theorem readAddrSlot_writeSlot (s : ContractState) (n m : Nat) (v : Uint256) :
    (s.writeSlot n v).readAddrSlot m = s.readAddrSlot m := by
  simp [ContractState.readAddrSlot]

/-- Lemma 7: `setAprs` writes `unscaledApr` first; an authorization failure in
the inner `_setApr` rolls that write back under `Contract.run`. -/
theorem setAprs_auth_failure_rolls_back_unscaled (ctx : Contracts.ExecutableCallContext) (s : ContractState) (newUnscaled newApr : Uint256)
    (hcdo : s.readAddrSlot idleCDOSlot ≠ zeroAddress)
    (hsender : s.sender ≠ s.readAddrSlot idleCDOSlot)
    (hmanager : s.sender ≠ s.readAddrSlot managerSlot) :
    (IdleCreditVault.setAprs ctx newUnscaled newApr).run s = ContractResult.revert "NotAllowed()" s := by
  have hbody :=
    setApr_rejected_caller ctx (s.writeSlot unscaledAprSlot newUnscaled) newApr
      (by simpa [readAddrSlot_writeSlot] using hcdo)
      (by simpa [readAddrSlot_writeSlot] using hsender)
      (by simpa [readAddrSlot_writeSlot] using hmanager)
  simp [IdleCreditVault.setAprs, msgSender, getStorageAddr, getStorage, setStorage, _root_.Verity.require, _root_.Verity.pure, _root_.Verity.bind, Bind.bind, Pure.pure, Contract.run, Contracts.revertCustomError, Contracts.formatCustomError, hbody]

/-- Lemma 8: `setAprsWithBuffer` with a zero duration stores the unscaled APR
as `lastApr` (no scaling) when the CDO is unset, `apr0TotalPrincipal` is zero,
and the cap is disabled. -/
theorem setAprsWithBuffer_zero_duration_uses_unscaled (ctx : Contracts.ExecutableCallContext) (s : ContractState) (newUnscaled buffer : Uint256)
    (hcdo : s.readAddrSlot idleCDOSlot = zeroAddress)
    (hapr0 : (s.readSlot apr0TotalPrincipalSlot).val = 0)
    (hcap : (s.readSlot maxAprSlot).val = 0) :
    (IdleCreditVault.setAprsWithBuffer ctx newUnscaled 0 buffer).run s =
      ContractResult.success ()
        ((s.writeSlot unscaledAprSlot newUnscaled).writeSlot lastAprSlot newUnscaled) := by
  have hcdo' : (s.writeSlot unscaledAprSlot newUnscaled).readAddrSlot idleCDOSlot = zeroAddress := by
    simpa [readAddrSlot_writeSlot] using hcdo
  have hne_apr0 : apr0TotalPrincipalSlot ≠ unscaledAprSlot := by decide
  have hapr0' : ((s.writeSlot unscaledAprSlot newUnscaled).readSlot apr0TotalPrincipalSlot).val = 0 := by
    rw [ContractState.readSlot_writeSlot_other s hne_apr0]
    exact hapr0
  have hapr0_0 : (s.writeSlot unscaledAprSlot newUnscaled).readSlot apr0TotalPrincipalSlot = 0 := by
    exact _root_.Verity.Core.Uint256.ext hapr0'
  have hne : maxAprSlot ≠ unscaledAprSlot := by decide
  have hcap' : ((s.writeSlot unscaledAprSlot newUnscaled).readSlot maxAprSlot).val = 0 := by
    rw [ContractState.readSlot_writeSlot_other s hne]
    exact hcap
  have hcap0 : (s.writeSlot unscaledAprSlot newUnscaled).readSlot maxAprSlot = 0 := by
    exact _root_.Verity.Core.Uint256.ext hcap'
  simp [IdleCreditVault.setAprsWithBuffer, IdleCreditVault._setApr, msgSender, getStorageAddr, getStorage, setStorage, _root_.Verity.require, _root_.Verity.pure, _root_.Verity.bind, Bind.bind, Pure.pure, Contract.run, Contracts.revertCustomError, Contracts.formatCustomError, hcdo', hapr0_0, hcap0]

/-- Lemma 9: `setMaxApr` from a non-owner reverts through `onlyOwner` and
`Contract.run` restores the pre-state. -/
theorem setMaxApr_rejected_caller_rolls_back (s : ContractState) (newMax : Uint256)
    (howner : s.sender ≠ s.readAddrSlot ownerSlot) :
    (IdleCreditVault.setMaxApr newMax).run s = ContractResult.revert "Ownable: caller is not the owner" s := by
  simp [IdleCreditVault.setMaxApr, msgSender, getStorageAddr, getStorage, setStorage, _root_.Verity.require, _root_.Verity.pure, _root_.Verity.bind, Bind.bind, Pure.pure, Contract.run, Contracts.revertCustomError, Contracts.formatCustomError, howner, Ne.symm howner]

/-- Lemma 10: a late failure in a continuation rolls back the whole
transaction to the pre-call snapshot (Verity `Contract.run` semantics). -/
theorem late_transfer_failure_rolls_back_world
    (first : Contract Unit) (continuation : Unit → Contract Unit)
    (s middle attempted : ContractState) (reason : String)
    (hp : first s = ContractResult.success () middle)
    (hf : continuation () middle = ContractResult.revert reason attempted) :
    (_root_.Verity.bind first continuation).run s = ContractResult.revert reason s := by
  simp only [Contract.run, _root_.Verity.bind, hp, hf]

/-- Lemma 11: a failing `finalizeDefaultRecovery` (for instance in the late
`safeTransferFrom` of the recovered funds) leaves no trace under
`Contract.run`. -/
theorem finalizeDefaultRecovery_late_transfer_rolls_back
    (ctx : Contracts.ExecutableCallContext) (s attempted : ContractState)
    (recoveredAmount : Uint256) (recoverySource : Address) (reason : String)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recoveredAmount recoverySource s =
      ContractResult.revert reason attempted) :
    (IdleCreditVault.finalizeDefaultRecovery ctx recoveredAmount recoverySource).run s =
      ContractResult.revert reason s := by
  simp only [Contract.run, h]

/-- Lemma 13: a failing claim (any bucket, including a late payment) leaves no
trace under `Contract.run`. -/
theorem claimWithdrawRequest_failure_rolls_back
    (ctx : Contracts.ExecutableCallContext) (s attempted : ContractState)
    (user : Address) (reason : String)
    (h : IdleCreditVault.claimWithdrawRequest ctx user s = ContractResult.revert reason attempted) :
    (IdleCreditVault.claimWithdrawRequest ctx user).run s = ContractResult.revert reason s := by
  simp only [Contract.run, h]

end ParetoCreditVault.Audit.Verity.Source.Gate1Parity
