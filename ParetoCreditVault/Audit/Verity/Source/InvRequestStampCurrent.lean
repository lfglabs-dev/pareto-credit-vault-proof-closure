import ParetoCreditVault.Audit.Verity.Source.InvClaimsStampSteps
import ParetoCreditVault.Audit.Verity.Source.InvRequestStampRange

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsStamp
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps APR0Closure
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem initialized_preserves_current (s : ContractState) (hi : ActiveStampCurrent s) :
    ActiveStampCurrent (requestInitializedState s) := by
  apply activeStampCurrent_of_frame hi
  · exact requestInitialized_readSlot s 216 (by decide) (by decide) (by decide) (by decide)
  · intro u; exact requestInitialized_readMapChain s 219 [u.toNat] 0
  · intro u; exact requestInitialized_readMapChain s 219 [u.toNat] 1
  · intro u; exact requestInitialized_readMap s 215 u

theorem normalWithdraw_epoch (s : ContractState) (amount principal endDate : Uint256) (user : Address) :
    (normalWithdrawState s amount user principal endDate).readSlot 216 = s.readSlot 216 := by
  unfold normalWithdrawState
  dsimp only
  split
  · rw [request_epoch]
    (try split_ifs) <;> simp [strategyMoveState,mapState_storageWords,ContractState.readSlot,ContractState.storage,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords]
  · (try split_ifs) <;> simp [strategyMoveState,mapState_storageWords,ContractState.readSlot,ContractState.storage,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords]

theorem normalWithdraw_marker (s : ContractState) (amount principal endDate : Uint256) (user : Address) :
    (normalWithdrawState s amount user principal endDate).readMap 215 user = s.readSlot 216 := by
  unfold normalWithdrawState
  dsimp only
  split
  · unfold apr0RequestState apr0SettledState
    dsimp only
    (try split_ifs) <;> (try split_ifs) <;> simp [strategyMoveState,mapState_storageWords,ContractState.readSlot,ContractState.storage,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords]
  · (try split_ifs) <;> simp [strategyMoveState,mapState_storageWords,ContractState.readSlot,ContractState.storage,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords]

theorem normalWithdraw_foreign (s : ContractState) (amount principal endDate : Uint256)
    (user u : Address) (hu : u ≠ user) :
    (normalWithdrawState s amount user principal endDate).readMapChain 219 [u.toNat] 0 =
      s.readMapChain 219 [u.toNat] 0 ∧
    (normalWithdrawState s amount user principal endDate).readMapChain 219 [u.toNat] 1 =
      s.readMapChain 219 [u.toNat] 1 ∧
    (normalWithdrawState s amount user principal endDate).readMap 215 u = s.readMap 215 u := by
  have hn := natne hu
  unfold normalWithdrawState
  dsimp only
  split
  · unfold apr0RequestState apr0SettledState
    dsimp only
    (try split_ifs) <;> simp [strategyMoveState,hn,hu,mapState_storageWords,ContractState.readSlot,ContractState.storage,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords]
  · (try split_ifs) <;> simp [strategyMoveState,hu,mapState_storageWords,ContractState.readSlot,ContractState.storage,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords]

theorem normalWithdraw_preserves_current (s : ContractState) (amount principal endDate : Uint256)
    (user : Address) (hi : ActiveStampCurrent s) :
    ActiveStampCurrent (normalWithdrawState s amount user principal endDate) := by
  intro u hp hs
  rw [normalWithdraw_epoch] at hs ⊢
  by_cases hu : u = user
  · subst u; exact normalWithdraw_marker s amount principal endDate user
  · obtain ⟨h0,h1,hl⟩ := normalWithdraw_foreign s amount principal endDate user u hu
    rw [h0] at hp
    rw [h1] at hs
    rw [hl]
    exact hi u hp hs

theorem strategyWithdraw_preserves_current (s : ContractState) (amount principal endDate : Uint256)
    (user : Address) (hi : ActiveStampCurrent s) :
    ActiveStampCurrent (strategyWithdrawState s amount user principal endDate) := by
  have hj := initialized_preserves_current s hi
  unfold strategyWithdrawState
  dsimp only
  split
  · exact hj
  · split
    · apply activeStampCurrent_of_frame hj
      · (try split_ifs) <;> simp [strategyMoveState,mapState_storageWords,ContractState.readSlot,ContractState.storage,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords]
      · intro u; (try split_ifs) <;> simp [strategyMoveState,mapState_storageWords,ContractState.readSlot,ContractState.storage,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords]
      · intro u; (try split_ifs) <;> simp [strategyMoveState,mapState_storageWords,ContractState.readSlot,ContractState.storage,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords]
      · intro u; (try split_ifs) <;> simp [strategyMoveState,mapState_storageWords,ContractState.readSlot,ContractState.storage,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords]
    · exact normalWithdraw_preserves_current _ amount principal endDate user hj

theorem requestWithdraw_preserves_current {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    (amount : Uint256) (user : Address) (principal : Uint256)
    {s t : ContractState} {v : Unit}
    (hi : ActiveStampCurrent s) (hcaller : s.sender = cdo) (hne : s.thisAddress ≠ cdo)
    (h : IdleCreditVault.requestWithdraw ctx amount user principal s = .success v t) :
    ActiveStampCurrent t := by
  have hj := strategy_requestWithdraw_success href amount user principal hcaller hne (run_success_iff.mpr h)
  have hp := strategyWithdraw_preserves_current s amount principal
    (s.storageWords (.contractSlot cdo.toNat 290)) user hi
  rw [hj]
  exact hp

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsStamp
