import ParetoCreditVault.Audit.Verity.Source.InvFinalizeLedger
import ParetoCreditVault.Audit.Verity.Source.InvClaimsDefaultWitness

/-!
INV-1 track I-c, iteration 3, part (1): kernel certificate of the
`collected_backing` obstruction across the generated public `finalizeDefault`
(which calls the generated `IdleCreditVault.finalizeDefaultRecovery`).

Pre-state (`before`): the merged unfinalized default witness
`InvClaimsDefaultWitness.before false` with the user's 200 receipt moved to the
current-epoch instant channel and partially funded:
`229[1] = 200`, `228[user,1] = 200`, `210[user] = 200`, `212 = 40`,
held reserve `222 = 200`, strategy cash `400 = 200 + (200 - 40) + 40`.
All of `FinalizeInvD`, `RunningEndDate`, `PendingLedger` and
`CollectedInstantReserveBacking` hold. Recovery `0` from the owner.

Post-state: `222 = 0 + 160 + 200 = 360` (prefunded cash now inside the reserve),
`212`/`229` untouched, cash still `400`. `ReserveBound` holds (360 ≤ 400) but
`CollectedInstantReserveBacking` asks `360 + 160 ≤ 400`, which fails: the
clause counts the prefunded cash a second time once it is in `222`.
-/

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeCollectedCE
open _root_.Verity
open scoped BigOperators
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

abbrev base := InvClaimsDefaultWitness.before false

def before : ContractState :=
  let s := base.writeAddrSlot IdleCDOEpochVariant._owner.slot user
  let s := Links.writeKey s (.scoped strat.toNat (.map 209 user)) 0
  let s := Links.writeKey s (.scoped strat.toNat (.mapChain 226 [user.toNat,0] 0)) 0
  let s := Links.writeKey s (.scoped strat.toNat (.map 210 user)) 200
  let s := Links.writeKey s (.scoped strat.toNat (.mapChain 228 [user.toNat,1] 0)) 200
  let s := Links.writeKey s (.scoped strat.toNat (.mapUint 229 1)) 200
  let s := Links.writeKey s (.contractSlot strat.toNat 212) 40
  Links.writeKey s (.scoped tok.toNat (.map 0 strat)) 400

def result := (IdleCDOEpochVariant.finalizeDefault ctx 0 user).run before
def after := match result with | .success _ t => t | .revert _ t => t
attribute [local irreducible] after

theorem succeeds : okB result = true := by decide +kernel

theorem actual_success : IdleCDOEpochVariant.finalizeDefault ctx 0 user before = .success () after := by
  obtain ⟨v,t,h⟩ := ok_of_okB succeeds
  cases v
  have ht : after = t := by simp [after,h]
  simpa only [ht] using run_success_iff.mp h

theorem hs : strat.toNat = 3 := by decide +kernel
theorem ht : tok.toNat = 4 := by decide +kernel
theorem hu : user.toNat = 9 := by decide +kernel

/-- Exact observed words before and after the generated step. -/
theorem words :
    before.storageWords (.contractSlot strat.toNat 212) = 40 ∧
    before.storageWords (.contractSlot strat.toNat 216) = 1 ∧
    before.storageWords (.scoped strat.toNat (.mapUint 229 1)) = 200 ∧
    before.storageWords (.contractSlot strat.toNat 222) = 200 ∧
    before.storageWords (.contractSlot strat.toNat 225) = 0 ∧
    before.storageWords (.scoped tok.toNat (.map 0 strat)) = 400 ∧
    after.storageWords (.contractSlot strat.toNat 212) = 40 ∧
    after.storageWords (.contractSlot strat.toNat 216) = 1 ∧
    after.storageWords (.scoped strat.toNat (.mapUint 229 1)) = 200 ∧
    after.storageWords (.contractSlot strat.toNat 222) = 360 ∧
    after.storageWords (.contractSlot strat.toNat 225) = 1 ∧
    after.storageWords (.scoped tok.toNat (.map 0 strat)) = 400 := by
  decide +kernel

theorem before_strategy : strategyOf before = strat := by decide +kernel
theorem before_token : tokenOf before = tok := by decide +kernel
theorem after_strategy : strategyOf after = strat := by decide +kernel
theorem after_token : tokenOf after = tok := by decide +kernel


/-! ### The pre-state is in the full finalization domain -/

/-- Our writes touch only strategy receipt words, slot 212, strategy cash
and the CDO owner; every other key is the merged base value. -/
theorem key_base (k : StorageKey)
    (h1 : k ≠ .addr IdleCDOEpochVariant._owner.slot)
    (h2 : k ≠ .scoped strat.toNat (.map 209 user))
    (h3 : k ≠ .scoped strat.toNat (.mapChain 226 [user.toNat,0] 0))
    (h4 : k ≠ .scoped strat.toNat (.map 210 user))
    (h5 : k ≠ .scoped strat.toNat (.mapChain 228 [user.toNat,1] 0))
    (h6 : k ≠ .scoped strat.toNat (.mapUint 229 1))
    (h7 : k ≠ .contractSlot strat.toNat 212)
    (h8 : k ≠ .scoped tok.toNat (.map 0 strat)) :
    before.storageWords k = base.storageWords k := by
  simp only [before,Links.writeKey,ContractState.withStorageWords,ContractState.writeAddrSlot,
    h2,h3,h4,h5,h6,h7,h8,if_false]
  have : (k == StorageKey.addr IdleCDOEpochVariant._owner.slot) = false := by
    simpa using h1
  simp [this]


theorem ha : aa.toNat = 1 := by decide +kernel
theorem hb : bb.toNat = 2 := by decide +kernel
theorem hc : cdo.toNat = 7 := by decide +kernel

set_option hygiene false in
macro "kb" : tactic => `(tactic| (apply key_base <;> simp [hs,ht,hu,ha,hb,hc] <;> omega))

theorem base_InvD : InvD base := InvClaimsDefaultWitness.before_InvD false
theorem base_Closure : ClosureInvD base := InvClaimsDefaultWitness.before_ClosureInvD false
theorem base_strategy : strategyOf base = strat := by decide +kernel
theorem base_token : tokenOf base = tok := by decide +kernel

theorem underlying_le (u : Address) :
    (before.storageWords (.scoped tok.toNat (.map 0 u))).val ≤
      (base.storageWords (.scoped tok.toNat (.map 0 u))).val := by
  by_cases h : u = strat
  · subst u; decide +kernel
  · have hn := natne h
    rw [show before.storageWords (.scoped tok.toNat (.map 0 u)) =
      base.storageWords (.scoped tok.toNat (.map 0 u)) by
        apply key_base <;> simp [hs,ht,hu,h]]

theorem before_deploy : DeployState before := by
  have hB := base_InvD.1
  refine ⟨?_,?_,?_,?_,?_⟩
  · constructor
    · constructor <;> decide +kernel
    all_goals decide +kernel
  · rw [before_token]
    constructor
    · have hh := Finset.sum_le_sum (fun u (_ : u ∈ (Finset.univ : Finset (Fin (2^160)))) =>
        underlying_le (Core.Address.ofNat u.val))
      have hbs := hB.underlying.balances_le_supply
      rw [base_token] at hbs
      have he : before.storageWords (.contractSlot tok.toNat 2) =
          base.storageWords (.contractSlot tok.toNat 2) := by kb
      simpa only [Tokens.ERC20._balances,Tokens.ERC20._totalSupply,he,
        ContractState.readMap,ContractState.storageMap,ContractState.readSlot,
        ContractState.storage] using hh.trans hbs
    · exact (before.storageWords (.contractSlot tok.toNat 2)).isLt
  · rw [before_strategy]
    constructor
    · have hbs := hB.strategy.balances_le_supply
      rw [base_strategy] at hbs
      have he : before.storageWords (.contractSlot strat.toNat 103) =
          base.storageWords (.contractSlot strat.toNat 103) := by kb
      have hm (u : Address) : before.storageWords (.scoped strat.toNat (.map 101 u)) =
          base.storageWords (.scoped strat.toNat (.map 101 u)) := by kb
      simpa only [ERC20Upgradeable._balances,ERC20Upgradeable._totalSupply,he,hm,
        ContractState.readMap,ContractState.storageMap,ContractState.readSlot,
        ContractState.storage] using hbs
    · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel

theorem open_zero (u : Address) : openAPR0Principal before u = 0 := by
  have h0 := InvClaimsDefaultWitness.principal_zero false u
  rw [show strategyOf (InvClaimsDefaultWitness.before false) = strat by decide +kernel] at h0
  unfold openAPR0Principal
  rw [before_strategy, show before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) =
    base.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) by kb, h0]
  split <;> rfl

theorem stamp_zero (u : Address) :
    before.storageWords (.scoped (strategyOf before).toNat (.mapChain 219 [u.toNat] 1)) = 0 := by
  have h0 := InvClaimsDefaultWitness.stamp_zero false u
  rw [show strategyOf (InvClaimsDefaultWitness.before false) = strat by decide +kernel] at h0
  rw [before_strategy, show before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) =
    base.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) by kb, h0]

theorem no_orphans : NoOrphanReceipts before := by
  intro u
  by_cases h : u = user
  · subst u; unfold receiptShareBasis; decide +kernel
  · have hn := natne h
    have hB := base_InvD.2.no_orphans u
    unfold receiptShareBasis at hB ⊢
    rw [base_strategy] at hB
    rw [before_strategy]
    have e1 : before.storageWords (.scoped strat.toNat (.map 209 u)) =
        base.storageWords (.scoped strat.toNat (.map 209 u)) := by apply key_base <;> simp [hs,ht,hu,h]
    have e2 : before.storageWords (.scoped strat.toNat (.map 210 u)) =
        base.storageWords (.scoped strat.toNat (.map 210 u)) := by apply key_base <;> simp [hs,ht,hu,h]
    have e3 : before.storageWords (.scoped strat.toNat (.map 227 u)) =
        base.storageWords (.scoped strat.toNat (.map 227 u)) := by kb
    have e4 : before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) =
        base.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) := by kb
    have e5 : before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 2)) =
        base.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 2)) := by kb
    have e6 : before.storageWords (.scoped strat.toNat (.map ERC20Upgradeable._balances.slot u)) =
        base.storageWords (.scoped strat.toNat (.map ERC20Upgradeable._balances.slot u)) := by
      apply key_base <;> simp [hs,ht,hu,h,ERC20Upgradeable._balances]
    rw [e1,e2,e3,e4,e5,e6]; exact hB

/-- Base has no instant receipts anywhere (its 229 bucket is zero and equals the sum). -/
theorem base_instant_zero (u : Address) (e : Uint256) :
    base.storageWords (.scoped strat.toNat (.mapChain 228 [u.toNat, e.val] 0)) = 0 := by
  have hi := base_InvD.2.instant_epochs e
  rw [base_strategy] at hi
  have h229 : base.storageWords (.scoped strat.toNat (.mapUint 229 e)) = 0 := by
    simp [InvClaimsDefaultWitness.before,InvClaimsWitness.before,ClaimNonvacuity.before,
      CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,Links.writeKey,Links.writeScopedAddr,
      ContractState.writeContractSlot,ContractState.writeSlot,ContractState.writeAddrSlot,
      ContractState.withStorageWords,Verity.defaultState,hs,ht,hc,ha,hb]
  rw [h229] at hi
  have hall : ∀ i : Fin (2 ^ 160),
      (base.storageWords (.scoped strat.toNat
        (.mapChain 228 [(Core.Address.ofNat i.val).toNat, e.val] 0))).val = 0 := by
    intro i
    have h := Finset.sum_eq_zero_iff.mp (by
      unfold instantEpochBucket instantReceipt at hi; rw [base_strategy] at hi; exact hi.symm) i
      (Finset.mem_univ _)
    exact h
  have hz := hall (addressIndex u)
  rw [address_of_index] at hz
  exact Core.Uint256.ext hz

theorem instant_receipt (u : Fin (2 ^ 160)) (e : Uint256) :
    (instantReceipt before (Core.Address.ofNat u.val) e).val =
      if u = addressIndex user ∧ e = 1 then 200 else 0 := by
  unfold instantReceipt
  rw [before_strategy]
  have hidx := address_eq_index u user
  by_cases h : u = addressIndex user ∧ e = 1
  · obtain ⟨rfl, rfl⟩ := h
    rw [address_of_index]; decide +kernel
  · rw [if_neg h]
    have hk : before.storageWords (.scoped strat.toNat
        (.mapChain 228 [(Core.Address.ofNat u.val).toNat, e.val] 0)) =
        base.storageWords (.scoped strat.toNat
        (.mapChain 228 [(Core.Address.ofNat u.val).toNat, e.val] 0)) := by
      apply key_base <;> simp [hs,ht,hu]
      intro h1 h2
      apply h
      refine ⟨hidx.mp (Core.Address.toNat_injective _ _ (by simpa [hu] using h1)), ?_⟩
      exact Core.Uint256.ext (by simpa using h2)
    rw [hk, base_instant_zero]; rfl

theorem instant_epochs (e : Uint256) :
    (before.storageWords (.scoped (strategyOf before).toNat (.mapUint 229 e))).val =
      instantEpochBucket before e := by
  unfold instantEpochBucket
  simp_rw [instant_receipt]
  rw [before_strategy]
  by_cases he : e = 1
  · subst e; simp; decide +kernel
  · simp only [he, and_false, if_false, Finset.sum_const_zero]
    rw [show before.storageWords (.scoped strat.toNat (.mapUint 229 e)) =
      base.storageWords (.scoped strat.toNat (.mapUint 229 e)) by
        apply key_base <;> simp [hs,ht,hu,he]]
    have hi := base_InvD.2.instant_epochs e
    rw [base_strategy] at hi
    rw [hi]
    unfold instantEpochBucket instantReceipt
    rw [base_strategy]
    simp only [base_instant_zero, Core.Uint256.val_zero, Finset.sum_const_zero]

theorem before_InvD : InvD before := by
  apply InvD.ofPhase4
  · refine ⟨before_deploy,?_,?_,?_,?_,no_orphans,instant_epochs,?_,?_,?_,?_⟩
    · right; unfold Checkpoint; decide +kernel
    · left; decide +kernel
    · unfold FeeBound; decide +kernel
    · constructor
      · intro h; exact absurd h (by decide +kernel)
      · intro _; simp_rw [open_zero]; simp only [Finset.sum_const_zero]
        rw [before_strategy]; decide +kernel
    · unfold ReserveBound; rw [before_strategy, before_token]; decide +kernel
    · unfold CdoNoReceipts receiptShareBasis; decide +kernel
    · intro u; rw [stamp_zero u]; exact ⟨Nat.zero_le _, fun _ => rfl⟩
    · intro h; exact absurd h (by decide +kernel)
  · unfold RunningPaused; decide +kernel
  · decide +kernel

theorem before_ClosureInvD : ClosureInvD before := by
  have hB := base_Closure
  have hT : TrancheConsistency before := by
    have hm (c : Address) (h3 : c.toNat ≠ 3) (h4 : c.toNat ≠ 4) (u : Address) :
        before.storageWords (.scoped c.toNat (.map 0 u)) = base.storageWords (.scoped c.toNat (.map 0 u)) := by
      apply key_base <;> simp [hs,ht,h3,h4]
    have hsup (c : Address) (h3 : c.toNat ≠ 3) :
        before.storageWords (.contractSlot c.toNat 2) = base.storageWords (.contractSlot c.toNat 2) := by
      apply key_base <;> simp [hs,ht,h3]
    have haa : aaOf before = aa := by decide +kernel
    have hbb : bbOf before = bb := by decide +kernel
    have haa' : aaOf base = aa := by decide +kernel
    have hbb' : bbOf base = bb := by decide +kernel
    have hA := hB.1.1.2.aa.balances_le_supply
    have hBB := hB.1.1.2.bb.balances_le_supply
    rw [haa'] at hA; rw [hbb'] at hBB
    refine ⟨?_,?_⟩
    · rw [haa]; constructor
      · simpa only [ContractState.readMap,ContractState.storageMap,ContractState.readSlot,ContractState.storage,
          hm aa (by rw [ha]; decide) (by rw [ha]; decide),hsup aa (by rw [ha]; decide)] using hA
      · exact (before.storageWords (.contractSlot aa.toNat 2)).isLt
    · rw [hbb]; constructor
      · simpa only [ContractState.readMap,ContractState.storageMap,ContractState.readSlot,ContractState.storage,
          hm bb (by rw [hb]; decide) (by rw [hb]; decide),hsup bb (by rw [hb]; decide)] using hBB
      · exact (before.storageWords (.contractSlot bb.toNat 2)).isLt
  have hp : DefaultPhase before := by
    constructor <;> (try simp only [recoveryFinalized]) <;> decide +kernel
  refine ⟨⟨⟨before_InvD,hT⟩,hp⟩,?_⟩
  apply lossPriceEpochs_transport hB.2
  · intro e
    rw [before_strategy, base_strategy]
    kb
  · rw [before_strategy, base_strategy]; decide +kernel

/-- The clause fails after the generated finalization. -/
theorem after_not_collected : ¬ CollectedInstantReserveBacking after := by
  intro h
  have hb := (h (by rw [after_strategy]; decide +kernel)).2
  rw [after_strategy, after_token] at hb
  exact (by decide +kernel : ¬
    (after.storageWords (.contractSlot strat.toNat 222)).val +
      ((after.storageWords (.scoped strat.toNat
        (.mapUint 229 (after.storageWords (.contractSlot strat.toNat 216))))).val -
       (after.storageWords (.contractSlot strat.toNat 212)).val) ≤
    (after.storageWords (.scoped tok.toNat (.map 0 strat))).val) hb

/-- The reserve itself stays backed: the obstruction is not a cash shortfall. -/
theorem after_reserveBound : ReserveBound after := by
  unfold ReserveBound
  rw [after_strategy, after_token]
  decide +kernel

theorem before_collected : CollectedInstantReserveBacking before := by
  intro _
  rw [before_strategy, before_token]
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem before_selfAllowance : StrategySelfAllowanceZero before := by
  unfold StrategySelfAllowanceZero; decide +kernel

theorem before_RunningEndDate : RunningEndDate before := by
  intro h; exact absurd h (by decide +kernel)

theorem before_PendingLedger : InvInterface.PendingLedger before := by
  intro _ h; exact absurd h (by decide +kernel)

end ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeCollectedCE

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeCollectedCE
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Steps Steps.Witness

/-- Kernel certificate (task 1): a state in `FinalizeInvD` that also satisfies
`RunningEndDate`, `PendingLedger` and `CollectedInstantReserveBacking`, with a
partially funded current instant bucket (`229[216] = 200 > 212 = 40 ≠ 0`),
on which the generated public `finalizeDefault` succeeds, `ReserveBound`
holds afterwards, and `CollectedInstantReserveBacking` fails afterwards. -/
theorem collected_backing_not_preserved : ∃ s t,
    FinalizeInvD s ∧ RunningEndDate s ∧ InvInterface.PendingLedger s ∧
    CollectedInstantReserveBacking s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.storageWords (.contractSlot (strategyOf s).toNat 212) = 40 ∧
    s.storageWords (.scoped (strategyOf s).toNat
      (.mapUint 229 (s.storageWords (.contractSlot (strategyOf s).toNat 216)))) = 200 ∧
    IdleCDOEpochVariant.finalizeDefault ctx 0 user s = .success () t ∧
    ReserveBound t ∧ ¬ CollectedInstantReserveBacking t := by
  have href : RefinesPareto ctx before.thisAddress (strategyOf before) (tokenOf before) := by
    rw [before_strategy, before_token, show before.thisAddress = cdo by decide +kernel]
    exact pareto_refines _ _ _
  refine ⟨before, after, ⟨before_ClosureInvD, before_selfAllowance⟩, before_RunningEndDate,
    before_PendingLedger, before_collected, href, ?_, ?_, actual_success,
    after_reserveBound, after_not_collected⟩
  · rw [before_strategy]; exact words.1
  · rw [before_strategy, words.2.1]; exact words.2.2.1

end ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeCollectedCE
