import ParetoCreditVault.Audit.Verity.Source.G3RecoveryBacking
import ParetoCreditVault.Audit.Verity.Source.InvFinalizeCdoReserve
import ParetoCreditVault.Audit.Verity.Source.InvariantClosureControls

namespace ParetoCreditVault.Audit.Verity.Source.G3RecoveryClosure
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Invariant Invariant.CollectionClosure Invariant.DepositClosure InvInterface G3Recovery Strategy Steps ClaimCore Cdo
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Extensional receipt/invariant transport across the actual authorization and
skim prefix. Only underlying cash may change; strategy cash may not decrease. -/
theorem facts_of_skim_frame {s d : ContractState} (hi : InvFacts s)
    (hd : DeployState d) (ha : AddrKeep s d)
    (hs : ∀ n, d.readSlot n = s.readSlot n)
    (hc : ∀ c n, c ≠ s.thisAddress.toNat →
      d.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n))
    (hm : ∀ k, d.storageWords (.scoped (strategyOf s).toNat k) =
      s.storageWords (.scoped (strategyOf s).toNat k))
    (htr : TrancheConsistency d)
    (hcash : (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
      (d.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val) : InvFacts d := by
  have hadr (n : Nat) : d.readAddrSlot n = s.readAddrSlot n :=
    congrArg wordToAddress (ha.keys (.addr n) trivial)
  have hst : strategyOf d = strategyOf s := hadr _
  have ht : tokenOf d = tokenOf s := hadr _
  have haa : aaOf d = aaOf s := hadr _
  have hbb : bbOf d = bbOf s := hadr _
  have hcS (n : Nat) := hc (strategyOf s).toNat n (natne hi.deployment.cdo.ne_strat.symm)
  have hsupply (tr : Address) : Price1Proof.supplyOf d tr = Price1Proof.supplyOf s tr := by
    simp only [Price1Proof.supplyOf, ha.this_eq]
    split_ifs with he
    · exact hs _
    · exact hc _ _ (natne (Ne.symm he))
  have hp := CollectionClosure.InvD_of_inflow_frame hi.closureInvD.1.1.1.phase4 hd ha.this_eq hst ht haa hbb hs
    hsupply
    (fun n _ _ => hcS n) (fun k _ _ => hm k) hcash
  constructor
  · exact hd.deployment
  · exact hd.underlying
  · exact hd.strategy
  · exact htr
  · exact hd.initialized
  · exact hd.allowances
  · exact hp.2.aa
  · exact hp.2.bb
  · exact hp.2.fee
  · exact hp.2.apr0
  · exact hp.2.stamp_range
  · exact hp.2.closed_pool
  · exact hp.2.no_orphans
  · exact hp.2.instant_epochs
  · exact hp.2.reserve
  · exact hp.2.cdo_no_receipts
  · simpa only [RunningPaused, hs] using hi.running_paused
  · rw [haa,hbb]; exact hi.tranches_distinct
  · apply hi.default_phase.transport
    refine ⟨?_,?_,?_,hs _,hs _,hs _⟩
    · simp only [recoveryFinalized,hst,hcS]
    · rw [hst,hcS]
    · rw [hst,hcS]
  · simpa only [LossPriceEpochs, hst, hm, hcS] using hi.loss_price_epochs
  · simpa only [RunningEndDate, hs] using hi.running_end_date
  · simpa only [PendingLedger, normalEpochBucket, normalReceipt, openAPR0Sum,
      openAPR0Principal, hst, hs, hcS, hm] using hi.pending_ledger
  · intro hz hnon
    have hb := hi.collected_backing (by simpa only [hst, hcS] using hz)
      (by simpa only [hst, hcS] using hnon)
    constructor
    · simpa only [hst, hcS, hm] using hb.1
    · have hx : (d.storageWords (.contractSlot (strategyOf d).toNat 222)).val +
          ((d.storageWords (.scoped (strategyOf d).toNat
            (.mapUint 229 (d.storageWords (.contractSlot (strategyOf d).toNat 216))))).val -
            (d.storageWords (.contractSlot (strategyOf d).toNat 212)).val) ≤
          (d.storageWords (.scoped (tokenOf d).toNat (.map 0 (strategyOf d)))).val := by
        rw [hst, ht, hcS, hcS, hcS, hm]
        exact le_trans hb.2 hcash
      exact hx

/-- Actual public-finalization prefix, with all frozen facts preserved. -/
theorem finalize_prefix_facts {s a d : ContractState} {ctx : Contracts.ExecutableCallContext}
    (hi : InvFacts s) (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hA : Jrnl s a) (hS : Jrnl (skimState a (tokenOf s)) d)
    (hskim : IdleCDOEpochVariant._skimDonatedAssets ctx a = .success () d) :
    InvFacts d ∧ d.thisAddress = s.thisAddress ∧ strategyOf d = strategyOf s ∧
      tokenOf d = tokenOf s ∧
      (∀ n, d.readSlot n = s.readSlot n) ∧
      (∀ n, d.storageWords (.contractSlot (strategyOf s).toNat n) =
        s.storageWords (.contractSlot (strategyOf s).toNat n)) ∧
      (∀ k, d.storageWords (.scoped (strategyOf s).toNat k) =
        s.storageWords (.scoped (strategyOf s).toNat k)) := by
  have ha : AddrKeep s a := by
    obtain ⟨e,c,r,rfl⟩ := hA.exists'
    exact keep_withJ _ e c r
  have htrA : TrancheConsistency a := by
    obtain ⟨e,c,r,rfl⟩ := hA.exists'
    exact ⟨⟨hi.tranche_tokens.aa.balances_le_supply, (s.storageWords _).isLt⟩,
      ⟨hi.tranche_tokens.bb.balances_le_supply, (s.storageWords _).isLt⟩⟩
  have hiA : InvFacts a := facts_of_skim_frame hi
    (deployState_of_parkedKeep hi.closureInvD.1.1.1.1 ha (by simp [ContractState.readSlot, ContractState.storage, hA.sw])
      (by intro c n; rw [hA.sw]) (by intro c k; rw [hA.sw])) ha
    (by intro n; simp [ContractState.readSlot, ContractState.storage, hA.sw]) (by intro c n _; rw [hA.sw])
    (by intro k; rw [hA.sw]) htrA (by rw [hA.sw])
  have htA : tokenOf a = tokenOf s := by unfold tokenOf; simp [ContractState.readAddrSlot, ContractState.storageAddr, hA.sw]
  have hsA : strategyOf a = strategyOf s := by unfold strategyOf; simp [ContractState.readAddrSlot, ContractState.storageAddr, hA.sw]
  have hc := DepositClosure.cashFrm_epoch_skimDonatedAssets (tokenOf s) (strategyOf s) ctx a () d
    ⟨hiA.closureInvD.1.1.1.1,htA,hsA⟩ hskim
  have had : AddrKeep a d := hc.1.1
  have hsd : strategyOf d = strategyOf s := hc.2.2.2
  have htd : tokenOf d = tokenOf s := hc.2.2.1
  have hane : a.thisAddress ≠ a.readAddrSlot tokenAddrSlot := by
    change a.thisAddress ≠ tokenOf a
    exact hiA.deployment.cdo.ne_tok
  have hslots (n : Nat) : d.readSlot n = s.readSlot n := by
    rw [readSlot_eq_sw,hS.sw]
    unfold skimState
    rw [underlyingsTo_frame a _ _ (.slot n) (by simp [OwnAlias]) (by simp [WfKey]) (by simp)]
    rw [hA.sw]; rfl
  have hcontract (c n : Nat) (hne : c ≠ s.thisAddress.toNat) :
      d.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by
    rw [hS.sw,skimState_keep a _ _ hane
      (by simp [OwnAlias,ha.this_eq,hne]) (by simp [HopKey])
      (by intro x m; simp [toInner]; split <;> simp) ,hA.sw]
  have hm (k : StorageKey) : d.storageWords (.scoped (strategyOf s).toNat k) =
      s.storageWords (.scoped (strategyOf s).toNat k) := by
    have ht : a.readAddrSlot tokenAddrSlot = tokenOf s := htA
    rw [hS.sw,skimState_keep a _ _ hane
      (by simp [OwnAlias,ha.this_eq,natne hi.deployment.cdo.ne_strat.symm])
      (by simp [HopKey,ht,natne hi.deployment.cdo.strat_ne_tok])
      (by intro x n; simp [toInner,ht,natne hi.deployment.cdo.strat_ne_tok]),hA.sw]
  have htranche (tr : Address) (htok : tr ≠ tokenOf s) (hne : s.thisAddress ≠ tr) :
      TokenConsistency s tr 0 2 → TokenConsistency d tr 0 2 := by
    intro ht
    constructor
    · have hb (u : Address) : d.storageWords (.scoped tr.toNat (.map 0 u)) =
          s.storageWords (.scoped tr.toNat (.map 0 u)) := by
        have ht' : a.readAddrSlot tokenAddrSlot = tokenOf s := htA
        rw [hS.sw,skimState_keep a _ _ hane
          (by simp [OwnAlias,ha.this_eq,natne (Ne.symm hne)])
          (by simp [HopKey,ht',htok,StorageKey.isPlainNonSlot])
          (by intro x n; simp [toInner,ht',htok]),hA.sw]
      simpa only [hb,hcontract _ 2 (natne (Ne.symm hne))] using ht.balances_le_supply
    · exact (d.storageWords _).isLt
  have haa : aaOf d = aaOf s := by
    show wordToAddress (d.storageWords (.addr _)) = wordToAddress (s.storageWords (.addr _))
    rw [had.keys (.addr _) trivial, ha.keys (.addr _) trivial]
  have hbb : bbOf d = bbOf s := by
    show wordToAddress (d.storageWords (.addr _)) = wordToAddress (s.storageWords (.addr _))
    rw [had.keys (.addr _) trivial, ha.keys (.addr _) trivial]
  have htr : TrancheConsistency d := by
    constructor
    · rw [haa]
      exact htranche _ hi.deployment.tranche_fresh.1 hi.deployment.cdo.ne_aa hi.tranche_tokens.aa
    · rw [hbb]
      exact htranche _ hi.deployment.tranche_fresh.2.2.1 hi.deployment.cdo.ne_bb hi.tranche_tokens.bb
  have hcash : (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
      (d.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val := by
    simpa only [cashOf,ubal,hA.sw] using hc.1.2
  exact ⟨facts_of_skim_frame hi hc.2.1 (ha.trans had) hslots hcontract hm htr hcash,
    had.this_eq.trans ha.this_eq,hsd,htd,hslots,
    fun n => hcontract _ n (natne hi.deployment.cdo.ne_strat.symm),hm⟩

end ParetoCreditVault.Audit.Verity.Source.G3RecoveryClosure
