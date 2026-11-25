import ParetoCreditVault.Audit.Verity.Source.BackingPending
import ParetoCreditVault.Audit.Verity.Source.BackingDeploy

/-!
A-P2 backing: discharges `Pending.BackingDeploy` (B1) from
`BackingDeploy.run_backingInv` and `Pending.BackingPreserve` (B8) by
transporting every `BackingInv` field along `backingFrame.R`.
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingShardDeploy
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open BackingDefs

theorem backingDeploy_proved : Pending.BackingDeploy := by
  intro cdo strategy token aa bb owner manager borrower fund decimals apr limit split name s t v
    hfresh howner hocdo hcs hc0 h
  exact BackingDeploy.run_backingInv cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh howner hocdo hcs hc0 h

theorem backingInv_of_frame {s t : ContractState} (hR : Pending.backingFrame.R s t)
    (hb : BackingInv s) : BackingInv t := by
  obtain ⟨hthis, haa, hbb, huf, hpm, hsb, hsa, hsbb, hfr, how⟩ := hR
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hpm, huf]; exact hb.fees_le
  · rw [haa, hbb, huf, hpm, hsb]; exact hb.backing
  · intro hz; rw [haa]; exact hb.navAA_zero (hsa ▸ hz)
  · intro hz; rw [hbb]; exact hb.navBB_zero (hsbb ▸ hz)
  · rw [hfr, hthis]; exact hb.feeReceiver_ne
  · rw [how, hthis]; exact hb.owner_ne

theorem backingPreserve_proved : Pending.BackingPreserve := by
  intro α ctx s t value entry hH hb h
  exact backingInv_of_frame (hH s value t trivial h).1 hb

end ParetoCreditVault.Audit.Verity.Source.BackingShardDeploy
