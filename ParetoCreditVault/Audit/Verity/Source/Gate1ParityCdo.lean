import ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOCreditVault

/-!
Gate-1 parity, lemma 2 (`live_cdo__getStrategyApr_is_external_getApr`), against
the generated `IdleCDOCreditVault`.

The hand-written Gate-1 model stated lemma 2 over the combined-world call
adapter (`enter`/`commit`): the CDO's `_getStrategyApr` is the strategy's
`getApr` executed at the strategy address in the same evolving world. On the
generated model the CDO's `IIdleCDOStrategy` is bound to the generated strategy
(`linked_contracts`, Verity pin `6cbcbd51`, G1 fix #2430), so
`_getStrategyApr` lowers to `Contract.hopCallView strategy IdleCreditVault.getApr`:
the callee body runs at `enterHop` (sender := the CDO, this := the strategy,
scalar slots of the strategy loaded from `StorageKey.contractSlot strategy`)
and, being a view hop, leaves the caller's storage untouched. The lemma below
pins exactly that: the result is the strategy's `lastApr` word (slot 206) in
the strategy's namespaced slot world, and the post-state is the pre-state with
the returndata cleared.

The Gate-1 name is kept verbatim (double underscore), hence the name-check
linter opt-out.
-/
set_option linter.unusedVariables false
set_option linter.style.nameCheck false

namespace ParetoCreditVault.Audit.Verity.Source.Gate1ParityCdo

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source

/-- The CDO's `strategy` address slot (IdleCDOStorage, slot 212). -/
abbrev strategySlot : Nat := Cdo.IdleCDOCreditVault.strategy.slot
/-- The strategy's `lastApr` word slot (slot 206). -/
abbrev lastAprSlot : Nat := Strategy.IdleCreditVault.lastApr.slot

example : strategySlot = 212 ∧ lastAprSlot = 206 := by decide

/-- The generated `getApr` at a hop entry reads the callee's namespaced
`lastApr` word and does not touch the entry state. -/
theorem getApr_at_hop_entry (s : ContractState) (callee : Address) :
    Strategy.IdleCreditVault.getApr (s.enterHop s.thisAddress callee) =
      ContractResult.success (s.storageWords (.contractSlot callee.toNat lastAprSlot))
        (s.enterHop s.thisAddress callee) := by
  simp [Strategy.IdleCreditVault.getApr, getStorage, _root_.Verity.pure, _root_.Verity.bind,
    Bind.bind, Pure.pure, ContractState.enterHop_readSlot]

/-- A distinct-address view hop into the generated `getApr` returns the
callee's namespaced `lastApr` word and keeps the caller state (returndata
cleared by the hop entry, journal and events unchanged by the read). -/
theorem hopCallView_getApr (s : ContractState) (callee : Address)
    (hne : s.thisAddress ≠ callee) :
    Contract.hopCallView callee Strategy.IdleCreditVault.getApr s =
      ContractResult.success (s.storageWords (.contractSlot callee.toNat lastAprSlot))
        { s with returndata := [] } := by
  rw [Contract.hopCallView_of_ne callee _ s hne, getApr_at_hop_entry s callee]
  rfl

/-- Lemma 2: the generated `_getStrategyApr` is the strategy's `getApr`
executed at the strategy address read from the CDO's `strategy` slot. -/
theorem live_cdo__getStrategyApr_is_external_getApr (s : ContractState)
    (hne : s.thisAddress ≠ s.readAddrSlot strategySlot) :
    Cdo.IdleCDOCreditVault._getStrategyApr s =
      ContractResult.success
        (s.storageWords (.contractSlot (s.readAddrSlot strategySlot).toNat lastAprSlot))
        { s with returndata := [] } := by
  have h := hopCallView_getApr s (s.readAddrSlot strategySlot) hne
  simp only [Cdo.IdleCDOCreditVault._getStrategyApr, Cdo.IdleCDOCreditVault._strategyGetApr,
    getStorageAddr, _root_.Verity.bind, Bind.bind, _root_.Verity.pure, Pure.pure]
  simp [h]

end ParetoCreditVault.Audit.Verity.Source.Gate1ParityCdo
