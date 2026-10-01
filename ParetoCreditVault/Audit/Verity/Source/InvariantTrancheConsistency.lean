import ParetoCreditVault.Audit.Verity.Source.InvariantRunning
import ParetoCreditVault.Audit.Verity.Source.Deployment

set_option Elab.async false

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open scoped BigOperators
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Both standard OZ tranche worlds use balances/supply slots 0/2. This
candidate is separate until all historical InvD laws have been lifted. -/
structure TrancheConsistency (s : ContractState) : Prop where
  aa : TokenConsistency s (aaOf s) 0 2
  bb : TokenConsistency s (bbOf s) 0 2

def TrancheInvD (s : ContractState) : Prop := InvD s ∧ TrancheConsistency s

theorem tranche_transfer_preserves_activeTokenConsistency {s t : ContractState}
    {dst : Address} {amount : Uint256} {v : Bool}
    (hi : ActiveTokenConsistency s 0 2)
    (h : Tokens.IdleCDOTranche.transfer dst amount s = .success v t) :
    ActiveTokenConsistency t 0 2 := by
  apply erc20_transfer_preserves_activeTokenConsistency hi
  simpa only [Tokens.IdleCDOTranche.transfer, Tokens.ERC20.transfer,
    Tokens.IdleCDOTranche._transfer, Tokens.ERC20._transfer,
    Tokens.IdleCDOTranche._beforeTokenTransfer, Tokens.ERC20._beforeTokenTransfer,
    Tokens.IdleCDOTranche._afterTokenTransfer, Tokens.ERC20._afterTokenTransfer,
    Tokens.IdleCDOTranche._balances, Tokens.ERC20._balances] using h

theorem tranche_transferFrom_preserves_activeTokenConsistency {s t : ContractState}
    {src dst : Address} {amount : Uint256} {v : Bool}
    (hi : ActiveTokenConsistency s 0 2)
    (h : Tokens.IdleCDOTranche.transferFrom src dst amount s = .success v t) :
    ActiveTokenConsistency t 0 2 := by
  apply erc20_transferFrom_preserves_activeTokenConsistency hi
  simpa only [Tokens.IdleCDOTranche.transferFrom, Tokens.ERC20.transferFrom,
    Tokens.IdleCDOTranche._transfer, Tokens.ERC20._transfer,
    Tokens.IdleCDOTranche._spendAllowance, Tokens.ERC20._spendAllowance,
    Tokens.IdleCDOTranche._approve, Tokens.ERC20._approve,
    Tokens.IdleCDOTranche._beforeTokenTransfer, Tokens.ERC20._beforeTokenTransfer,
    Tokens.IdleCDOTranche._afterTokenTransfer, Tokens.ERC20._afterTokenTransfer,
    Tokens.IdleCDOTranche._balances, Tokens.ERC20._balances,
    Tokens.IdleCDOTranche._allowances, Tokens.ERC20._allowances,
    Tokens.IdleCDOTranche.MAX_UINT256, Tokens.ERC20.MAX_UINT256] using h

theorem tranche_approve_preserves_activeTokenConsistency {s t : ContractState}
    {spender : Address} {amount : Uint256} {v : Bool}
    (hi : ActiveTokenConsistency s 0 2)
    (h : Tokens.IdleCDOTranche.approve spender amount s = .success v t) :
    ActiveTokenConsistency t 0 2 := by
  let F : Frm := {
    R := fun _ _ => True
    I := fun q => ActiveTokenConsistency q 0 2
    refl := fun _ => trivial
    trans := fun _ _ => trivial }
  have hp : Hoare F (Tokens.IdleCDOTranche.approve spender amount) := by
    simp only [Tokens.IdleCDOTranche.approve, Tokens.IdleCDOTranche._approve]
    repeat' hoare_step
    · intro q hq
      refine ⟨trivial, ?_⟩
      constructor
      · simpa [F,ContractState.readMap,ContractState.storageMap,
          ContractState.readSlot,ContractState.storage,ContractState.writeMap2,
          Tokens.IdleCDOTranche._allowances] using hq.balances_le_supply
      · exact ((q.writeMap2 1 q.sender spender amount).readSlot 2).isLt
    · intro q e hq
      refine ⟨trivial, ?_⟩
      constructor
      · simpa [withEvent,ContractState.readMap,ContractState.storageMap,
          ContractState.readSlot,ContractState.storage] using hq.balances_le_supply
      · exact ((withEvent q e).readSlot 2).isLt
  exact (hp s v t hi h).2

end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Deployment
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open InitializationFrame

/-- Full generated deployment establishes consistency in both tranche worlds,
without restricting the address-domain sum or assuming a post-state budget. -/
theorem run_trancheConsistency
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.TrancheConsistency (t.enterHop owner cdo) := by
  have hi : MapsZero s := ⟨fun n u => hfresh _, fun c n u => hfresh _⟩
  have hz := (run_maps cdo strategy token aa bb owner manager borrower fund decimals apr limit split name s v t hi h).2
  have ha : MapsZero (t.enterHop owner cdo) := maps_switch t _ _ hz
  exact ⟨tokenConsistency_of_zero_balances (fun u => maps_balance_zero _ ha _ _ u),
    tokenConsistency_of_zero_balances (fun u => maps_balance_zero _ ha _ _ u)⟩

theorem Witness.after_trancheConsistency : Invariant.TrancheConsistency Witness.after :=
  ⟨tokenConsistency_of_zero_balances (fun u => maps_balance_zero _ Witness.after_maps_zero _ _ u),
   tokenConsistency_of_zero_balances (fun u => maps_balance_zero _ Witness.after_maps_zero _ _ u)⟩
end ParetoCreditVault.Audit.Verity.Source.Deployment

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheWitness
open _root_.Verity
open scoped BigOperators
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def fresh : ContractState :=
  ({ Verity.defaultState with thisAddress := 1, sender := 7 }).writeAddrSlot 5 7

theorem fresh_consistent : ActiveTokenConsistency fresh 0 2 := by
  constructor
  · have hz (u : Address) : fresh.readMap 0 u = 0 := by
      simp [fresh,ContractState.readMap,ContractState.storageMap,
        ContractState.writeAddrSlot,Verity.defaultState]
    simp only [hz,Core.Uint256.val_zero,Finset.sum_const_zero,Nat.zero_le]
  · exact (fresh.readSlot 2).isLt

def minted := Deployment.resultState (Tokens.IdleCDOTranche.mint 5 2000) fresh

theorem mint_success : Tokens.IdleCDOTranche.mint 5 2000 fresh = .success () minted := by
  have hh : Steps.Witness.okB ((Tokens.IdleCDOTranche.mint 5 2000).run fresh) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hh
  have hr := run_success_iff.mp h
  have he : minted = t := by simp [minted,Deployment.resultState,hr]
  cases v
  simpa only [he] using hr

theorem minted_consistent : ActiveTokenConsistency minted 0 2 :=
  tranche_mint_preserves_activeTokenConsistency fresh_consistent mint_success

/-- Empty supply exercises both the sink mint and the checked subtraction. -/
theorem mint_nonvacuous : ∃ s t, ActiveTokenConsistency s 0 2 ∧
    s.sender = s.readAddrSlot 5 ∧ s.readSlot 2 = 0 ∧
    Tokens.IdleCDOTranche.mint 5 2000 s = .success () t ∧
    ActiveTokenConsistency t 0 2 ∧ t.readMap 0 1 = 1000 ∧ t.readMap 0 5 = 1000 :=
  ⟨fresh,minted,fresh_consistent,by decide +kernel,by decide +kernel,
    mint_success,minted_consistent,by decide +kernel,by decide +kernel⟩

def burned := Deployment.resultState (Tokens.IdleCDOTranche.burn 5 1) minted

theorem burn_success : Tokens.IdleCDOTranche.burn 5 1 minted = .success () burned := by
  have hh : Steps.Witness.okB ((Tokens.IdleCDOTranche.burn 5 1).run minted) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hh
  have hr := run_success_iff.mp h
  have he : burned = t := by simp [burned,Deployment.resultState,hr]
  cases v
  simpa only [he] using hr

theorem burn_nonvacuous : ∃ s t, ActiveTokenConsistency s 0 2 ∧
    s.sender = s.readAddrSlot 5 ∧
    Tokens.IdleCDOTranche.burn 5 1 s = .success () t ∧
    ActiveTokenConsistency t 0 2 ∧ t.readSlot 2 = 1999 :=
  ⟨minted,burned,minted_consistent,by decide +kernel,burn_success,
    tranche_burn_preserves_activeTokenConsistency minted_consistent burn_success,by decide +kernel⟩

def userState : ContractState := { minted with sender := 5 }

theorem user_consistent : ActiveTokenConsistency userState 0 2 := by
  constructor
  · simpa [userState,ContractState.readMap,ContractState.storageMap,
      ContractState.readSlot,ContractState.storage] using minted_consistent.balances_le_supply
  · exact (userState.readSlot 2).isLt

def transferred : ContractState := match Tokens.IdleCDOTranche.transfer 6 1 userState with
  | .success _ t => t | .revert _ _ => userState

theorem transfer_success : ∃ v, Tokens.IdleCDOTranche.transfer 6 1 userState = .success v transferred := by
  have hh : Steps.Witness.okB ((Tokens.IdleCDOTranche.transfer 6 1).run userState) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hh
  have hr := run_success_iff.mp h
  have he : transferred = t := by simp [transferred,hr]
  exact ⟨v,by simpa only [he] using hr⟩

theorem transfer_nonvacuous : ∃ s t v, ActiveTokenConsistency s 0 2 ∧
    Tokens.IdleCDOTranche.transfer 6 1 s = .success v t ∧
    ActiveTokenConsistency t 0 2 ∧ t.readMap 0 6 = 1 :=
by
  obtain ⟨v,h⟩ := transfer_success
  exact ⟨userState,transferred,v,user_consistent,h,
    tranche_transfer_preserves_activeTokenConsistency user_consistent h,by decide +kernel⟩

def approved : ContractState := match Tokens.IdleCDOTranche.approve 6 1 userState with
  | .success _ t => t | .revert _ _ => userState

theorem approve_success : ∃ v, Tokens.IdleCDOTranche.approve 6 1 userState = .success v approved := by
  have hh : Steps.Witness.okB ((Tokens.IdleCDOTranche.approve 6 1).run userState) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hh
  have hr := run_success_iff.mp h
  have he : approved = t := by simp [approved,hr]
  exact ⟨v,by simpa only [he] using hr⟩

theorem approved_consistent : ActiveTokenConsistency approved 0 2 := by
  obtain ⟨v,h⟩ := approve_success
  exact tranche_approve_preserves_activeTokenConsistency user_consistent h

theorem approve_nonvacuous : ∃ s t v, ActiveTokenConsistency s 0 2 ∧
    Tokens.IdleCDOTranche.approve 6 1 s = .success v t ∧
    ActiveTokenConsistency t 0 2 ∧ t.readMap2 1 5 6 = 1 :=
by
  obtain ⟨v,h⟩ := approve_success
  exact ⟨userState,approved,v,user_consistent,h,approved_consistent,by decide +kernel⟩

def spenderState : ContractState := { approved with sender := 6 }

theorem spender_consistent : ActiveTokenConsistency spenderState 0 2 := by
  constructor
  · simpa [spenderState,ContractState.readMap,ContractState.storageMap,
      ContractState.readSlot,ContractState.storage] using approved_consistent.balances_le_supply
  · exact (spenderState.readSlot 2).isLt

def transferredFrom : ContractState := match Tokens.IdleCDOTranche.transferFrom 5 6 1 spenderState with
  | .success _ t => t | .revert _ _ => spenderState

theorem transferFrom_success : ∃ v, Tokens.IdleCDOTranche.transferFrom 5 6 1 spenderState = .success v transferredFrom := by
  have hh : Steps.Witness.okB ((Tokens.IdleCDOTranche.transferFrom 5 6 1).run spenderState) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB hh
  have hr := run_success_iff.mp h
  have he : transferredFrom = t := by simp [transferredFrom,hr]
  exact ⟨v,by simpa only [he] using hr⟩

theorem transferFrom_nonvacuous : ∃ s t v, ActiveTokenConsistency s 0 2 ∧
    Tokens.IdleCDOTranche.transferFrom 5 6 1 s = .success v t ∧
    ActiveTokenConsistency t 0 2 ∧ t.readMap 0 6 = 1 ∧ t.readMap2 1 5 6 = 0 :=
by
  obtain ⟨v,h⟩ := transferFrom_success
  exact ⟨spenderState,transferredFrom,v,spender_consistent,h,
    tranche_transferFrom_preserves_activeTokenConsistency spender_consistent h,
    by decide +kernel,by decide +kernel⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheWitness

namespace ParetoCreditVault.Audit.Verity.Source.Deployment.Witness
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Initialization.Witness

theorem tranche_deployment_nonvacuous : ∃ s t v, Fresh s ∧
    program s = .success v t ∧ Invariant.TrancheConsistency (t.enterHop owner cdo) := by
  have hs := succeeds_true
  unfold succeeds at hs
  cases h : program fresh with
  | «revert» e t => simp [h] at hs
  | success v t =>
    exact ⟨fresh,t,v,fresh_storage_zero,h,
      run_trancheConsistency cdo strategy underlying aa bb owner manager borrower fund
        6 0 0 100000 "Borrower" fresh_storage_zero h⟩
end ParetoCreditVault.Audit.Verity.Source.Deployment.Witness

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Steps Cdo

theorem trancheConsistency_of_cdoShareFrame {s t : ContractState}
    (hi : InvD s) (ht : TrancheConsistency s) (hf : CdoShareFrame s t) :
    TrancheConsistency t := by
  have haa : aaOf t = aaOf s := congrArg wordToAddress
    (hf.addr.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
  have hbb : bbOf t = bbOf s := congrArg wordToAddress
    (hf.addr.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
  have hc (tr : Address) (hn : s.thisAddress ≠ tr) (hp : TokenConsistency s tr 0 2) :
      TokenConsistency t tr 0 2 := by
    constructor
    · have hm (u : Address) : t.storageWords (.scoped tr.toNat (.map 0 u)) =
          s.storageWords (.scoped tr.toNat (.map 0 u)) :=
        hf.maps _ _ (Steps.natne hn.symm) rfl (by simp)
      have hs := hf.slots tr.toNat 2 (Steps.natne hn.symm) (by decide +kernel)
      simpa only [hm,hs] using hp.balances_le_supply
    · exact (t.storageWords (.contractSlot tr.toNat 2)).isLt
  rw [show TrancheConsistency t ↔
      TokenConsistency t (aaOf t) 0 2 ∧ TokenConsistency t (bbOf t) 0 2 from
      ⟨fun h => ⟨h.aa,h.bb⟩,fun h => ⟨h.1,h.2⟩⟩,haa,hbb]
  exact ⟨hc _ hi.1.deployment.cdo.ne_aa ht.aa,hc _ hi.1.deployment.cdo.ne_bb ht.bb⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps
theorem mintStrategyTokens_preserves_TrancheInvD {s t : ContractState} {amount : Uint256} {v : Unit}
    (hi : TrancheInvD s)
    (h : IdleCreditVault.mintStrategyTokens amount
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    TrancheInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hd := mintStrategyTokens_preserves_DeployState hi.1.1 h
  have hj := (Steps.strategy_mintStrategyTokens_success h).2
  have hj' : Steps.Jrnl
      (Steps.strategyMint (s.enterHop s.thisAddress (strategyOf s))
        (s.enterHop s.thisAddress (strategyOf s)).sender amount) t := hj
  have ha := (Steps.keep_strategyMint _ _ _).of_jrnl hj'
  refine ⟨mintStrategyTokens_preserves_InvD hi.1 h,trancheConsistency_of_cdoShareFrame hi.1 hi.2 ?_⟩
  apply cdoShareFrame_of_strategyFrame (Steps.natne hi.1.1.deployment.cdo.ne_strat) ha
  intro k hn hm
  rw [hj'.sw]
  simp only [Steps.strategyMint, mapState_storageWords, ContractState.storageWords_writeMap]
  rw [if_neg (by simpa [ContractState.enterHop] using hm)]
  rw [ContractState.storageWords_writeSlot, if_neg (by simpa using hn)]

theorem burnStrategyTokens_preserves_TrancheInvD {s t : ContractState} {amount : Uint256} {v : Unit}
    (hi : TrancheInvD s)
    (h : IdleCreditVault.burnStrategyTokens amount
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    TrancheInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hd := burnStrategyTokens_preserves_DeployState hi.1.1 h
  have hj := (Steps.strategy_burnStrategyTokens_success h).2
  have ha' : Steps.AddrKeep (s.enterHop s.thisAddress (strategyOf s))
      (Steps.strategyBurn (s.enterHop s.thisAddress (strategyOf s))
        (s.enterHop s.thisAddress (strategyOf s)).sender amount) :=
    (Steps.AddrKeep.mapState _ _ _ _).trans (Steps.AddrKeep.writeSlot _ _ _)
  have ha := ha'.of_jrnl hj
  refine ⟨burnStrategyTokens_preserves_InvD hi.1 h,trancheConsistency_of_cdoShareFrame hi.1 hi.2 ?_⟩
  apply cdoShareFrame_of_strategyFrame (Steps.natne hi.1.1.deployment.cdo.ne_strat) ha
  intro k hn hm
  rw [hj.sw]
  simp only [Steps.strategyBurn, ContractState.storageWords_writeSlot]
  rw [if_neg (by simpa using hn)]
  rw [mapState_storageWords, ContractState.storageWords_writeMap, if_neg (by simpa [ContractState.enterHop] using hm)]


end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheWitness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem ordinary_TrancheInvD : TrancheInvD DepositNonvacuity.before := by
  refine ⟨DepositNonvacuity.before_InvD,?_,?_⟩
  · have ha : aaOf DepositNonvacuity.before = aa := by decide +kernel
    rw [ha]
    apply tokenConsistency_of_single_balance (addressIndex user) 1000000000
    · intro u
      have hu := address_eq_index u user
      have haa : aa.toNat = 1 := by decide +kernel
      have hbb : bb.toNat = 2 := by decide +kernel
      have hss : strat.toNat = 3 := by decide +kernel
      have htt : tok.toNat = 4 := by decide +kernel
      have hcc : cdo.toNat = 7 := by decide +kernel
      simp [DepositNonvacuity.before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
        Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,ContractState.writeSlot,
        ContractState.writeAddrSlot,ContractState.withStorageWords,Verity.defaultState,
        haa,hbb,hss,htt,hcc,hu]
      split <;> rfl
    · decide +kernel
  · have hb : bbOf DepositNonvacuity.before = bb := by decide +kernel
    rw [hb]
    apply Deployment.tokenConsistency_of_zero_balances
    intro u
    have haa : aa.toNat = 1 := by decide +kernel
    have hbb : bb.toNat = 2 := by decide +kernel
    have hss : strat.toNat = 3 := by decide +kernel
    have htt : tok.toNat = 4 := by decide +kernel
    have hcc : cdo.toNat = 7 := by decide +kernel
    simp [DepositNonvacuity.before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
      Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,ContractState.writeSlot,
      ContractState.writeAddrSlot,ContractState.withStorageWords,Verity.defaultState,
      haa,hbb,hss,htt,hcc]

theorem strategyMint_nonvacuous : ∃ s t v, TrancheInvD s ∧
    IdleCreditVault.mintStrategyTokens 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    TrancheInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨v,t,h⟩ := ok_of_okB strengthenedMint_succeeds
  have hr := run_success_iff.mp h
  exact ⟨DepositNonvacuity.before,t,v,ordinary_TrancheInvD,hr,
    mintStrategyTokens_preserves_TrancheInvD ordinary_TrancheInvD hr⟩

theorem strategyBurn_nonvacuous : ∃ s t v, TrancheInvD s ∧
    IdleCreditVault.burnStrategyTokens 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    TrancheInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨v,t,h⟩ := ok_of_okB strengthenedBurn_succeeds
  have hr := run_success_iff.mp h
  exact ⟨DepositNonvacuity.before,t,v,ordinary_TrancheInvD,hr,
    burnStrategyTokens_preserves_TrancheInvD ordinary_TrancheInvD hr⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheWitness

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheWitness
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source

theorem tranche_frame_nonvacuous : ∃ s t, InvD s ∧ TrancheConsistency s ∧
    CdoShareFrame s t ∧ TrancheConsistency t := by
  have hi := ordinary_TrancheInvD
  have hf : CdoShareFrame DepositNonvacuity.before DepositNonvacuity.before :=
    ⟨Steps.AddrKeep.refl _,fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  exact ⟨DepositNonvacuity.before,DepositNonvacuity.before,hi.1,hi.2,hf,
    trancheConsistency_of_cdoShareFrame hi.1 hi.2 hf⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.TrancheWitness
