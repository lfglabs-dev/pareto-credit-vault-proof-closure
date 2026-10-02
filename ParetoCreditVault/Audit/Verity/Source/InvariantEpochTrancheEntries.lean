import ParetoCreditVault.Audit.Verity.Source.InvariantEpochStrategyRequests

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

inductive TrancheEpochEntry where
  | allowance (a : Address) (b : Address)
  | balance (a : Address)
  | decimals
  | supply
  | approve (a : Address) (v : Uint256)
  | transfer (a : Address) (v : Uint256)
  | transferFrom (a : Address) (b : Address) (v : Uint256)
  | increase (a : Address) (v : Uint256)
  | decrease (a : Address) (v : Uint256)
  | mint (a : Address) (v : Uint256)
  | burn (a : Address) (v : Uint256)

def TrancheEpochEntry.resultType : TrancheEpochEntry → Type
  | .allowance _ _ => Uint256
  | .balance _ => Uint256
  | .decimals => Uint256
  | .supply => Uint256
  | .approve _ _ => Bool
  | .transfer _ _ => Bool
  | .transferFrom _ _ _ => Bool
  | .increase _ _ => Bool
  | .decrease _ _ => Bool
  | .mint _ _ => Unit
  | .burn _ _ => Unit

def TrancheEpochEntry.body : (e : TrancheEpochEntry) → Contract e.resultType
  | .allowance a b => Tokens.IdleCDOTranche.allowance a b
  | .balance a => Tokens.IdleCDOTranche.balanceOf a
  | .decimals => Tokens.IdleCDOTranche.decimals
  | .supply => Tokens.IdleCDOTranche.totalSupply
  | .approve a v => Tokens.IdleCDOTranche.approve a v
  | .transfer a v => Tokens.IdleCDOTranche.transfer a v
  | .transferFrom a b v => Tokens.IdleCDOTranche.transferFrom a b v
  | .increase a v => Tokens.IdleCDOTranche.increaseAllowance a v
  | .decrease a v => Tokens.IdleCDOTranche.decreaseAllowance a v
  | .mint a v => Tokens.IdleCDOTranche.mint a v
  | .burn a v => Tokens.IdleCDOTranche.burn a v

theorem tranche_epoch_body_frame (e : TrancheEpochEntry) : Hoare plainFrm e.body := by
  cases e <;> simp -zeta only [TrancheEpochEntry.body,
    Tokens.IdleCDOTranche.allowance,
    Tokens.IdleCDOTranche.balanceOf,
    Tokens.IdleCDOTranche.decimals,
    Tokens.IdleCDOTranche.totalSupply,
    Tokens.IdleCDOTranche.approve,
    Tokens.IdleCDOTranche.transfer,
    Tokens.IdleCDOTranche.transferFrom,
    Tokens.IdleCDOTranche.increaseAllowance,
    Tokens.IdleCDOTranche.decreaseAllowance,
    Tokens.IdleCDOTranche.mint,
    Tokens.IdleCDOTranche.burn,
    Tokens.IdleCDOTranche._approve,
    Tokens.IdleCDOTranche._transfer,
    Tokens.IdleCDOTranche._spendAllowance,
    Tokens.IdleCDOTranche._beforeTokenTransfer,
    Tokens.IdleCDOTranche._afterTokenTransfer,
    Tokens.IdleCDOTranche._mint,
    Tokens.IdleCDOTranche._burn, Contracts.emit]
  all_goals repeat' (first
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)
  all_goals intros
  all_goals exact ⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,trivial⟩

theorem tranche_epoch_words (e : TrancheEpochEntry) (caller tr : Address)
    {s q : ContractState} {v : e.resultType} (hw : DeploymentWiring s)
    (htr : tr = aaOf s ∨ tr = bbOf s)
    (h : e.body (trancheEntryState s tr caller) = .success v q) (n : Nat) :
    (s.exitHop q s.thisAddress tr).readSlot n = s.readSlot n := by
  have hf := (tranche_epoch_body_frame e _ _ _ trivial h).1
  have hk : KeyAgree (fun c => c ≠ s.thisAddress.toNat) (s.enterHop s.thisAddress tr) q :=
    plainOnly_keyAgree hf
  exact hopCall_plain (A := fun c => c ≠ s.thisAddress.toNat) (fun e => e rfl) hk (.slot n) trivial

theorem tranche_epoch_preserves_RunningEndDate (e : TrancheEpochEntry) (caller tr : Address)
    {s q : ContractState} {v : e.resultType} (hw : DeploymentWiring s)
    (htr : tr = aaOf s ∨ tr = bbOf s) (hi : RunningEndDate s)
    (h : e.body (trancheEntryState s tr caller) = .success v q) :
    RunningEndDate (s.exitHop q s.thisAddress tr) :=
  RunningEndDate.transport hi (tranche_epoch_words e caller tr hw htr h _)
    (tranche_epoch_words e caller tr hw htr h _)

namespace EpochTrancheWitness
open Steps.Witness

def funded (s : ContractState) (tr : Address) : ContractState :=
  let s := Links.writeKey s (.scoped tr.toNat (.map 0 user)) 10
  let s := Links.writeKey s (.scoped tr.toNat (.map2 1 user user)) 2
  Links.writeKey s (.scoped tr.toNat (.map2 1 user (10 : Address))) 2

def before := funded (funded (EpochEndWitness.before.writeContractSlot bb.toNat 2 10) aa) bb

def tranche (isBB : Bool) : Address := if isBB then bb else aa

def caller : TrancheEpochEntry → Address
  | .allowance _ _ => user
  | .balance _ => user
  | .decimals => user
  | .supply => user
  | .approve _ _ => user
  | .transfer _ _ => user
  | .transferFrom _ _ _ => user
  | .increase _ _ => user
  | .decrease _ _ => user
  | .mint _ _ => cdo
  | .burn _ _ => cdo

def entries : List TrancheEpochEntry :=
  [.allowance user (10 : Address),
   .balance user,
   .decimals,
   .supply,
   .approve (10 : Address) 1,
   .transfer (10 : Address) 1,
   .transferFrom user (10 : Address) 1,
   .increase (10 : Address) 1,
   .decrease (10 : Address) 1,
   .mint user 1,
   .burn user 1]

theorem before_wiring : DeploymentWiring before := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem tranche_choice (isBB : Bool) : tranche isBB = aaOf before ∨ tranche isBB = bbOf before := by
  cases isBB
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)

theorem entries_nonvacuous (isBB : Bool) : ∀ e ∈ entries,
    ∃ (s q : ContractState) (v : e.resultType) (a tr : Address),
    DeploymentWiring s ∧ (tr = aaOf s ∨ tr = bbOf s) ∧ RunningEndDate s ∧
    Hoare plainFrm e.body ∧ e.body (trancheEntryState s tr a) = .success v q ∧
    RunningEndDate (s.exitHop q s.thisAddress tr) := by
  have hok : entries.all (fun e => okB (e.body.run (trancheEntryState before (tranche isBB) (caller e)))) = true := by
    cases isBB <;> decide +kernel
  intro e he
  have heok := List.all_eq_true.mp hok e he
  obtain ⟨v,q,hr⟩ := ok_of_okB heok
  have h := run_success_iff.mp hr
  have hi : RunningEndDate before := RunningEndDate.of_stopped (by decide +kernel)
  exact ⟨before,q,v,caller e,tranche isBB,before_wiring,tranche_choice isBB,hi,
    tranche_epoch_body_frame e,h,
    tranche_epoch_preserves_RunningEndDate e (caller e) (tranche isBB) before_wiring (tranche_choice isBB) hi h⟩

end EpochTrancheWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
