import ParetoCreditVault.Audit.Verity.Source.G1Apr0History

set_option autoImplicit false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Invariant Apr0Full

/-- Finite successful generated public control history. This is one component
of the required arbitrary public history, not its replacement. -/
inductive PublicControlHistory : ContractState → ContractState → Prop where
  | refl (s : ContractState) : PublicControlHistory s s
  | step {s m t : ContractState} (entry : EpochControlEntry)
      (call : entry.body s = .success () m)
      (rest : PublicControlHistory m t) : PublicControlHistory s t

/-- Every strategy receipt offset survives a real generated public control. -/
theorem public_control_account_frame (entry : EpochControlEntry)
    {s t : ContractState} (hcall : entry.body s = .success () t)
    (u : Address) (offset : Nat) :
    (strategyView t).readMapChain 219 [u.toNat] offset =
      (strategyView s).readMapChain 219 [u.toNat] offset := by
  have h := (epoch_control_body_frame entry s () t trivial hcall).1
  have hs : strategyOf t = strategyOf s :=
    congrArg wordToAddress (h.addr.keys (.addr 212) trivial)
  simp only [strategyView, ContractState.enterHop_readMapChain]
  rw [hs]
  exact h.maps _ _

/-- All rates, all users' receipt words and the strategy epoch survive any
finite history of the four generated public control entries. -/
theorem public_control_history_frames {s t : ContractState}
    (h : PublicControlHistory s t) :
    (∀ e : Uint256, (strategyView t).readMapUint 220 e = (strategyView s).readMapUint 220 e) ∧
    (∀ u : Address, ∀ offset : Nat,
      (strategyView t).readMapChain 219 [u.toNat] offset =
        (strategyView s).readMapChain 219 [u.toNat] offset) ∧
    epoch (strategyView t) = epoch (strategyView s) := by
  induction h with
  | refl => exact ⟨fun _ => rfl, fun _ _ => rfl, rfl⟩
  | step entry call rest ih =>
    have hf := controlFrame_strategy_history
      (epoch_control_body_frame entry _ () _ trivial call).1
    exact ⟨fun e => (ih.1 e).trans (hf.1 e),
      fun u offset => (ih.2.1 u offset).trans (public_control_account_frame entry call u offset),
      ih.2.2.trans hf.2⟩

/-- Freshness is preserved along the same actual finite public histories. -/
theorem public_control_history_fresh {s t : ContractState}
    (h : PublicControlHistory s t) (hf : Apr0RateFresh s) : Apr0RateFresh t := by
  induction h with
  | refl => exact hf
  | step entry call rest ih =>
    exact ih (public_control_preserves_Apr0RateFresh entry hf call)

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
