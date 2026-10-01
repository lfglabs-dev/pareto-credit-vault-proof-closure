import ParetoCreditVault.Audit.Verity.Source.InvariantTrancheGlobal

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.LossCollectionBoundaryCE
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Storage-only pending-basis adjustment to an already checked funding
state. This is an admitted-domain obstruction, not a reachability claim. -/
def before := TrancheWitness.fundingBefore.writeContractSlot 3 211 2

theorem before_ClosureInvD : ClosureInvD before := by
  let s := TrancheWitness.fundingBefore
  have hi := DefaultPhaseWitness.funding_ClosureInvD
  have hw (k : StorageKey) (hk : k ≠ .contractSlot 3 211) : before.storageWords k = s.storageWords k := by
    simp [before,s,ContractState.writeContractSlot,hk]
  have ha : AddrKeep s before := by
    refine ⟨rfl,rfl,?_⟩
    intro k hk
    apply hw
    cases k <;> simp [Steps.IsAddrKey] at hk <;> simp
  have hroot (n : Nat) : before.readSlot n = s.readSlot n := hw (.slot n) (by simp)
  have hst : strategyOf before = strategyOf s := congrArg wordToAddress (hw (.addr 212) (by simp))
  have htok : tokenOf before = tokenOf s := congrArg wordToAddress (hw (.addr 207) (by simp))
  have haa : aaOf before = aaOf s := congrArg wordToAddress (hw (.addr 214) (by simp))
  have hbb : bbOf before = bbOf s := congrArg wordToAddress (hw (.addr 215) (by simp))
  have htc (token : Address) (balances supply : Nat) (hn : supply ≠ 211)
      (hp : TokenConsistency s token balances supply) : TokenConsistency before token balances supply := by
    constructor
    · have hm (u : Address) := hw (.scoped token.toNat (.map balances u)) (by simp)
      have hs := hw (.contractSlot token.toNat supply) (by simp [hn])
      simpa only [hs,hm] using hp.balances_le_supply
    · exact (before.storageWords (.contractSlot token.toNat supply)).isLt
  have hd : DeployState before := by
    refine ⟨deployment_of_keep hi.1.1.1.1.deployment ha (hroot _),?_,?_,?_,?_⟩
    · rw [htok]; exact htc _ _ _ (by decide +kernel) hi.1.1.1.1.underlying
    · rw [hst]; exact htc _ _ _ (by decide +kernel) hi.1.1.1.1.strategy
    · unfold RecoveryInitialized; rw [hst,hw _ (by simp [IdleCreditVault.defaultRecoveryInitialized])]
      exact hi.1.1.1.1.initialized
    · constructor
      · rw [htok,hst,ha.this_eq,hw _ (by simp)]; exact hi.1.1.1.1.allowances.underlying_to_strategy
      · rw [hst,ha.this_eq,hw _ (by simp)]; exact hi.1.1.1.1.allowances.shares_to_strategy
      · rw [htok,hst,ha.this_eq,hw _ (by simp)]; exact hi.1.1.1.1.allowances.no_reverse_underlying
  have hsupply (tr : Address) : Price1Proof.supplyOf before tr = Price1Proof.supplyOf s tr := by
    unfold Price1Proof.supplyOf
    rw [ha.this_eq]
    split
    · exact hroot _
    · exact hw _ (by simp [Tokens.IdleCDOTranche._totalSupply])
  have hp := CollectionClosure.InvD_of_inflow_frame hi.1.1.1.phase4 hd ha.this_eq hst htok haa hbb hroot hsupply
    (fun n hn _ => hw _ (by simp [hn]))
    (fun k hk h230 => hw _ (by simp))
    (by rw [hw _ (by simp)])
  have ho : InvD before := invD_of_phase4_addr_scalar hi.1.1.1 hp ha (hroot _) (hroot _)
  have ht : TrancheConsistency before := by
    constructor
    · rw [haa]; exact htc _ _ _ (by decide +kernel) hi.1.1.2.aa
    · rw [hbb]; exact htc _ _ _ (by decide +kernel) hi.1.1.2.bb
  have hphase : DefaultPhaseFrame s before := by
    have h225 := hw (.contractSlot (strategyOf s).toNat 225) (by simp)
    have h224 := hw (.contractSlot (strategyOf s).toNat 224) (by simp)
    have h216 := hw (.contractSlot (strategyOf s).toNat 216) (by simp)
    exact ⟨by simp only [recoveryFinalized,hst,h225],
      by rw [hst]; exact h216,by rw [hst]; exact h224,hroot _,hroot _,hroot _⟩
  refine ⟨⟨⟨ho,ht⟩,hi.1.2.transport hphase⟩,?_⟩
  apply lossPriceEpochs_transport hi.2
  · intro e; rw [hst]; exact hw _ (by simp)
  · rw [hst,hw _ (by simp)]

def entry := IdleCreditVault.collectWithdrawFunds ctx 1
def run := entry (before.enterHop before.thisAddress (strategyOf before))
def innerAfter := match run with | .success _ t => t | .revert _ t => t
def after := before.exitHop innerAfter before.thisAddress (strategyOf before)

theorem actual_success : entry (before.enterHop before.thisAddress (strategyOf before)) = .success () innerAfter := by
  have hok : okB run = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have ht : innerAfter = t := by simp [innerAfter,h]
  cases v
  simpa only [ht,run] using h

theorem broken_lossPriceEpochs : ¬ LossPriceEpochs after := by
  intro hi
  have hn : after.storageWords (.scoped (strategyOf after).toNat (.mapUint 230 0)) ≠ 0 := by decide +kernel
  have he : after.storageWords (.contractSlot (strategyOf after).toNat 216) = 0 := by decide +kernel
  have h := hi 0 hn
  rw [he] at h
  exact Nat.not_lt_zero _ h

theorem obstruction : ∃ s t v, ClosureInvD s ∧
    IdleCreditVault.collectWithdrawFunds ctx 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    ¬ LossPriceEpochs (s.exitHop t s.thisAddress (strategyOf s)) :=
  ⟨before,innerAfter,(),before_ClosureInvD,actual_success,broken_lossPriceEpochs⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.LossCollectionBoundaryCE
