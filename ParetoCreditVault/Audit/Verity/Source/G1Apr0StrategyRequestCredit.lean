import ParetoCreditVault.Audit.Verity.Source.G1Apr0RequestCredit

set_option autoImplicit false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Invariant Apr0Full Steps Cdo Strategy
open ParetoCreditVault.Audit.Common.Exec

/-- Old settlement credit depends only on its receipt, epoch and rate words. -/
theorem settlement_credit_of_words {s q : ContractState} {u : Address}
    (hw : ∀ offset, q.readMapChain 219 [u.toNat] offset = s.readMapChain 219 [u.toNat] offset)
    (he : q.readSlot 216 = s.readSlot 216)
    (hr : ∀ e, q.readMapUint 220 e = s.readMapUint 220 e) :
    settledPrincipal (apr0SettledState q u) u = settledPrincipal (apr0SettledState s u) u ∧
    settledInterest (apr0SettledState q u) u = settledInterest (apr0SettledState s u) u := by
  simp only [apr0SettledState, hw, he, hr]
  split_ifs <;>
    simp [settledPrincipal, settledInterest, ContractState.readMapChain,
      ContractState.storageMapChain, ContractState.writeMapChain, ContractState.withStorageWords,
      show ∀ offset, q.storageWords (.mapChain 219 [u.toNat] offset) =
        s.storageWords (.mapChain 219 [u.toNat] offset) from hw]

/-- The strategy request pre-settlement balance/pending/stamp writes preserve
all old-episode credit inputs. -/
theorem moved_request_settlement_credit (s : ContractState) (amount burn : Uint256)
    (u : Address) (endDate : Uint256) :
    let moved := strategyMoveState s burn amount u
    let pending := if endDate == 0 then moved else
      moved.writeSlot 211 (EVM.Uint256.add (s.readSlot 211) amount)
    let stamped := mapState pending 215 u (s.readSlot 216)
    settledPrincipal (apr0SettledState stamped u) u = settledPrincipal (apr0SettledState s u) u ∧
    settledInterest (apr0SettledState stamped u) u = settledInterest (apr0SettledState s u) u := by
  dsimp only
  apply settlement_credit_of_words
  all_goals
    intros
    split <;> simp [strategyMoveState, mapState, ContractState.readMapChain,
      ContractState.storageMapChain, ContractState.readMapUint, ContractState.storageMapUint,
      ContractState.readSlot, ContractState.storage, ContractState.writeMap,
      ContractState.writeSlot, ContractState.withStorageWords]

/-- In APR0 mode a complete generated strategy request retains exactly the
old settlement's credits at the public strategy endpoint. Actual burn/mint
and pending updates are covered; this is not a replacement request body. -/
theorem generated_strategy_apr0_request_credit_frame {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount burn : Uint256} {u : Address}
    (hi : InvInterface.InvFacts s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hamount : amount ≠ 0)
    (hfinal : (strategyView s).readSlot 225 = 0)
    (hapr : (strategyView s).readSlot 217 = 0)
    (hend : s.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0)
    (hrequest : IdleCreditVault.requestWithdraw ctx amount u burn (strategyView s) = .success () t) :
    settledPrincipal t u = settledPrincipal (apr0SettledState (strategyView s) u) u ∧
    settledInterest t u = settledInterest (apr0SettledState (strategyView s) u) u := by
  have hout := strategy_requestWithdraw_success href amount u burn rfl
    hi.deployment.cdo.ne_strat.symm (run_success_iff.mpr hrequest)
  have hinit : (strategyView s).readSlot 231 ≠ 0 := hi.recovery_initialized
  have hend' : (strategyView s).storageWords (.contractSlot s.thisAddress.toNat 290) ≠ 0 := by
    simpa [strategyView, ContractState.enterHop, ContractState.switchSlotWorld,
      ContractState.withStorageWords, ContractState.readSlot, ContractState.storage,
      IdleCDOEpochVariant.epochEndDate] using hend
  have hinitEq : requestInitializedState (strategyView s) = strategyView s := by
    simp [requestInitializedState, hinit]
  have hstate : strategyWithdrawState (strategyView s) amount u burn
      ((strategyView s).storageWords (.contractSlot s.thisAddress.toNat 290)) =
      apr0RequestState
        (mapState ((strategyMoveState (strategyView s) burn amount u).writeSlot 211
          (EVM.Uint256.add ((strategyView s).readSlot 211) amount)) 215 u ((strategyView s).readSlot 216))
        amount u := by
    simp [strategyWithdrawState, hinitEq, hamount, hfinal, normalWithdrawState, hapr, hend']
  rw [hout, hstate]
  have h := apr0_request_settled_words
    (mapState ((strategyMoveState (strategyView s) burn amount u).writeSlot 211
      (EVM.Uint256.add ((strategyView s).readSlot 211) amount)) 215 u ((strategyView s).readSlot 216))
    amount u
  have hm := moved_request_settlement_credit (strategyView s) amount burn u
    ((strategyView s).storageWords (.contractSlot s.thisAddress.toNat 290))
  simp only [hend', beq_iff_eq, if_false] at hm
  exact ⟨h.1.trans hm.1, h.2.trans hm.2⟩

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
