import ParetoCreditVault.Audit.Verity.Source.InvClaimsStampClosure
import ParetoCreditVault.Audit.Verity.Source.InvariantLossEpochCollection

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsStamp
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps APR0Closure
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem depositModel_stamp_words (s : ContractState) (amount : Uint256) (u : Address) :
    (strategyDepositState s amount).storageWords (.mapChain 219 [u.toNat] 0) =
      s.storageWords (.mapChain 219 [u.toNat] 0) ∧
    (strategyDepositState s amount).storageWords (.mapChain 219 [u.toNat] 1) =
      s.storageWords (.mapChain 219 [u.toNat] 1) ∧
    (strategyDepositState s amount).storageWords (.map 215 u) = s.storageWords (.map 215 u) := by
  have h0 : (hopEffect s (s.readAddrSlot 204) (fun w =>
      erc20TransferFromState w s.sender s.thisAddress amount)).storageWords
      (.mapChain 219 [u.toNat] 0) = s.storageWords (.mapChain 219 [u.toNat] 0) := by
    apply hopEffect_sw (.mapChain 219 [u.toNat] 0) (by simp [OwnAlias]) (by simp [HopKey])
    apply erc20TransferFromState_sw <;> simp [toInner]
  have h1 : (hopEffect s (s.readAddrSlot 204) (fun w =>
      erc20TransferFromState w s.sender s.thisAddress amount)).storageWords
      (.mapChain 219 [u.toNat] 1) = s.storageWords (.mapChain 219 [u.toNat] 1) := by
    apply hopEffect_sw (.mapChain 219 [u.toNat] 1) (by simp [OwnAlias]) (by simp [HopKey])
    apply erc20TransferFromState_sw <;> simp [toInner]
  have hl : (hopEffect s (s.readAddrSlot 204) (fun w =>
      erc20TransferFromState w s.sender s.thisAddress amount)).storageWords
      (.map 215 u) = s.storageWords (.map 215 u) := by
    apply hopEffect_sw (.map 215 u) (by simp [OwnAlias]) (by simp [HopKey])
    apply erc20TransferFromState_sw <;> simp [toInner]
  unfold strategyDepositState
  dsimp only
  split <;> split <;>
    simp [strategyMint, mapState_storageWords,ContractState.storageWords_writeSlot,h0,h1,hl]

/-- A successful generated deposit cannot wrap the epoch. At an unchanged
counter it frames the clause; after an increase APR0StampRange excludes a
live old principal from the new current epoch. -/
theorem deposit_preserves_current {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {s t : ContractState} {amount v : Uint256}
    (href : RefinesPareto ctx cdo strat tok)
    (hcdo : s.readAddrSlot 205 = cdo) (hne : s.thisAddress ≠ cdo)
    (hut : s.thisAddress ≠ s.readAddrSlot 204)
    (hi : ActiveStampCurrent s) (hr : ActiveStampRange s)
    (h : IdleCreditVault.deposit ctx amount s = .success v t) : ActiveStampCurrent t := by
  have hj := (strategy_deposit_success href hcdo hne hut h).2.2
  have hm := (deposit_epochLoss_frame ctx amount s v t trivial h).1.2
  have hf (u : Address) := depositModel_stamp_words s amount u
  intro u hp hs
  change t.storageWords (.mapChain 219 [u.toNat] 0) ≠ 0 at hp
  change t.storageWords (.mapChain 219 [u.toNat] 1) = t.readSlot 216 at hs
  rw [hj.sw,(hf u).1] at hp
  rw [hj.sw,(hf u).2.1] at hs
  have hb := (hr u).1
  have hv := congrArg Core.Uint256.val hs
  have he : t.readSlot 216 = s.readSlot 216 := by
    apply Core.Uint256.ext
    change (s.storageWords (.mapChain 219 [u.toNat] 1)).val ≤ (s.readSlot 216).val at hb
    omega
  change t.storageWords (.map 215 u) = t.readSlot 216
  rw [hj.sw,(hf u).2.2,he]
  exact hi u hp (hs.trans he)

theorem strategy_deposit_preserves_StampCurrent {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : ClosureInvD s) (hstamp : StampCurrent s)
    (h : IdleCreditVault.deposit ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    StampCurrent (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hd := hi.1.1.1.1
  have wi := strategyTokenState_enter hd
  have hr : ActiveStampRange (s.enterHop s.thisAddress (strategyOf s)) := by
    intro u
    change ((s.enterHop s.thisAddress (strategyOf s)).storageWords (.mapChain 219 [u.toNat] 1)).val ≤
      ((s.enterHop s.thisAddress (strategyOf s)).storageWords (.slot 216)).val ∧ _
    dsimp only [ContractState.readMapChain,ContractState.storageMapChain]
    simp only [ClaimCore.enterHop_plainNonSlot s _ _ (.mapChain 219 [u.toNat] 1) rfl,
      ClaimCore.enterHop_plainNonSlot s _ _ (.mapChain 219 [u.toNat] 0) rfl,ClaimCore.enterHop_slot]
    exact hi.1.1.1.2.stamp_range u
  have hp := deposit_preserves_current href wi.cdo_eq
    (by rw [wi.this_eq]; exact hd.deployment.cdo.ne_strat.symm)
    (by rw [wi.this_eq,wi.underlying_eq]; exact hd.deployment.cdo.strat_ne_tok)
    (current_enter hstamp) hr h
  obtain ⟨hf,_⟩ := strategyTokenFrm_deposit s.thisAddress (strategyOf s) (tokenOf s) ctx amount
    _ _ _ wi h
  have hn := natne hd.deployment.cdo.ne_strat
  have ha : AddrKeep s (s.exitHop t s.thisAddress (strategyOf s)) := by
    have hh := AddrKeep.hop (f := fun _ => t) hn hf.addr
    exact ⟨rfl,rfl,hh.keys⟩
  exact current_exit hn
    (congrArg wordToAddress (ha.keys (.addr Cdo.IdleCDOEpochVariant.strategy.slot) trivial)) hp

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsStamp
