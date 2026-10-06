import ParetoCreditVault.Audit.Verity.Source.G1Apr0Fresh

set_option autoImplicit false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Apr0Full Steps Cdo Strategy

/-- Generated settlement does not write any APR0 rate key. -/
theorem generated_settlement_rate_frame {s t : ContractState} {u : Address}
    (hcall : IdleCreditVault._settleApr0 u s = .success () t) (e : Uint256) :
    t.readMapUint 220 e = s.readMapUint 220 e := by
  rw [settleApr0_success u hcall]
  exact apr0SettledState_frame s u (.mapUint 220 e)
    (by simp) (by simp) (by simp) (by simp)

/-- The original generated APR0 request, including implicit settlement, frames
all historical rates. This is a helper result, not a public CDO entry frame. -/
theorem generated_request_rate_frame {s t : ContractState} {u : Address} {amount : Uint256}
    (hcall : IdleCreditVault._requestWithdrawApr0 amount u s = .success () t) (e : Uint256) :
    t.readMapUint 220 e = s.readMapUint 220 e := by
  rw [requestWithdrawApr0_success amount u hcall]
  exact apr0RequestState_frame s amount u (.mapUint 220 e)
    (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Settlement of a different account preserves the user's past principal and
stamp. Their values need not be zero or current. -/
theorem generated_other_settlement_account_frame {s t : ContractState} {u other : Address}
    (hne : u ≠ other)
    (hcall : IdleCreditVault._settleApr0 u s = .success () t) :
    ∀ offset, t.readMapChain 219 [other.toNat] offset = s.readMapChain 219 [other.toNat] offset := by
  rw [settleApr0_success u hcall]
  intro offset
  apply apr0SettledState_frame
  all_goals
    intro hk
    have hn : other.toNat = u.toNat := by
      have hh := congrArg (fun k => match k with
        | StorageKey.mapChain _ keys _ => keys.headD 0
        | _ => 0) hk
      simpa using hh
    exact hne (Core.Address.ext hn.symm)

/-- The full generated public strategy request frames every APR0 rate and
the current epoch, including initialization, default and APR0 branches. -/
theorem generated_public_strategy_request_history_frame {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount principalAmount : Uint256} {u : Address}
    (hi : InvInterface.InvFacts s)
    (href : RefinesPareto ctx s.thisAddress (Invariant.strategyOf s) (Invariant.tokenOf s))
    (hcall : IdleCreditVault.requestWithdraw ctx amount u principalAmount
      (strategyView s) = .success () t) :
    (∀ e : Uint256, t.readMapUint 220 e = (strategyView s).readMapUint 220 e) ∧
      epoch t = epoch (strategyView s) := by
  have hframe := strategy_requestWithdraw_frame (s := strategyView s)
    href amount u principalAmount rfl hi.deployment.cdo.ne_strat.symm
    (ParetoCreditVault.Audit.Common.Exec.run_success_iff.mpr hcall)
  constructor
  · intro e
    exact hframe (.mapUint 220 e) (by simp [StrategyRequestWrites])
  · exact hframe (.slot 216) (by simp [StrategyRequestWrites])

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
