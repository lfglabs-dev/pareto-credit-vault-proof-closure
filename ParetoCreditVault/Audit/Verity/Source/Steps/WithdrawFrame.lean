import ParetoCreditVault.Audit.Verity.Source.Steps.WithdrawRequest
import ParetoCreditVault.Audit.Verity.Source.Steps.Apr0Frame

namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec

/-- Strategy-token movement changes the two balances and total supply. -/
theorem strategyMoveState_frame (s : ContractState) (burn mint : Uint256)
    (user : Address) (k : StorageKey)
    (hburn : k ≠ .map 101 s.sender) (hmint : k ≠ .map 101 user)
    (hsupply : k ≠ .slot 103) :
    (strategyMoveState s burn mint user).storageWords k = s.storageWords k := by
  dsimp only [strategyMoveState]
  rw [mapState_storageWords, ContractState.storageWords_writeMap, if_neg (by simpa using hmint),
    ContractState.storageWords_writeSlot, if_neg (by simpa using hsupply),
    mapState_storageWords, ContractState.storageWords_writeMap, if_neg (by simpa using hburn)]

/-- Potential writes of a successful normal or finalized strategy request,
including lazy initialization and APR-zero settlement. -/
def StrategyRequestWrites (s : ContractState) (user : Address) (k : StorageKey) : Prop :=
  k = .slot 211 ∨ k = .slot 218 ∨ k = .slot 231 ∨ k = .slot 214 ∨ k = .slot 103 ∨
  k = .map 101 s.sender ∨ k = .map 101 user ∨ k = .map 227 user ∨
  k = .map 215 user ∨ k = .map 209 user ∨
  k = .mapChain 226 [user.toNat, (s.readSlot 216).val] 0 ∨
  k = .mapChain 219 [user.toNat] 0 ∨ k = .mapChain 219 [user.toNat] 1 ∨
  k = .mapChain 219 [user.toNat] 2 ∨ k = .mapChain 219 [user.toNat] 3

/-- The explicit normal-request post-state preserves all other storage. -/
theorem normalWithdrawState_frame (s : ContractState) (amount : Uint256)
    (user : Address) (principal endDate : Uint256) (k : StorageKey)
    (hk : ¬ StrategyRequestWrites s user k) :
    (normalWithdrawState s amount user principal endDate).storageWords k = s.storageWords k := by
  simp only [StrategyRequestWrites, not_or] at hk
  rcases hk with ⟨h211, h218, h231, h214, h103, hburn, hmint, h227, h215, h209, h226, h0, h1, h2, h3⟩
  dsimp only [normalWithdrawState]
  split
  · rw [apr0RequestState_frame _ _ _ _ h218 h0 h1 h2 h3]
    rw [mapState_storageWords, ContractState.storageWords_writeMap, if_neg (by simpa using h215)]
    split
    · exact strategyMoveState_frame s principal amount user k hburn hmint h103
    · rw [ContractState.storageWords_writeSlot, if_neg (by simpa using h211)]
      exact strategyMoveState_frame s principal amount user k hburn hmint h103
  · rw [ContractState.storageWords_writeMapChain, if_neg h226,
        mapState_storageWords, ContractState.storageWords_writeMap, if_neg (by simpa using h209),
        mapState_storageWords, ContractState.storageWords_writeMap, if_neg (by simpa using h215)]
    split
    · exact strategyMoveState_frame s principal amount user k hburn hmint h103
    · rw [ContractState.storageWords_writeSlot, if_neg (by simpa using h211)]
      exact strategyMoveState_frame s principal amount user k hburn hmint h103

/-- The complete strategy-request post-state preserves all other storage. -/
theorem strategyWithdrawState_frame (s : ContractState) (amount : Uint256)
    (user : Address) (principal endDate : Uint256) (k : StorageKey)
    (hk : ¬ StrategyRequestWrites s user k) :
    (strategyWithdrawState s amount user principal endDate).storageWords k = s.storageWords k := by
  have hk' : ¬ StrategyRequestWrites (requestInitializedState s) user k := by
    simpa [StrategyRequestWrites] using hk
  have hi : (requestInitializedState s).storageWords k = s.storageWords k := by
    apply requestInitializedState_frame <;> intro he <;> apply hk <;> simp [StrategyRequestWrites, he]
  dsimp only [strategyWithdrawState]
  split
  · exact hi
  · split
    · rw [mapState_storageWords, ContractState.storageWords_writeMap,
          if_neg (by simpa using (show k ≠ .map 227 user from fun he => hk (by simp [StrategyRequestWrites, he])))]
      rw [strategyMoveState_frame]
      · exact hi
      all_goals intro he; apply hk'; simp [StrategyRequestWrites, he]
    · rw [normalWithdrawState_frame _ _ _ _ _ _ hk']
      exact hi

end ParetoCreditVault.Audit.Verity.Source.Steps
