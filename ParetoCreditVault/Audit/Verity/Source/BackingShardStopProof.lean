import ParetoCreditVault.Audit.Verity.Source.BackingShardStop
import ParetoCreditVault.Audit.Verity.Source.BackingShardAccounting

/-!
Gen-2 Backing, start/stop proofs (B5/B6) conditional on the accounting shard
`UpdateAccountingBackingNe` (`hacc`). The statements of the two walks are
`StartFromAcc` / `StopFromAcc`; the `_proved_of` bridges compose them with
`backingStart_of_ne` / `backingStop_of_ne`.
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingShardStopProof
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.BackingDefs

/-- `BackingInv` transported along `Pending.backingFrame` (copy of
`BackingShardDeploy.backingInv_of_frame`, kept local to avoid that import). -/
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

/-- Target of `backingStart_ne_of`. -/
def StartFromAcc : Prop :=
  BackingShardAccounting.UpdateAccountingBackingNe → BackingShardStart.BackingStartNe

/-- Target of `backingStop_ne_of`. -/
def StopFromAcc : Prop :=
  BackingShardAccounting.UpdateAccountingBackingNe → BackingShardStop.BackingStopNe

theorem backingStart_proved_of' (H : StartFromAcc)
    (hacc : BackingShardAccounting.UpdateAccountingBackingNe) : Pending.BackingStart :=
  BackingShardStart.backingStart_of_ne (H hacc)

theorem backingStop_proved_of' (H : StopFromAcc)
    (hacc : BackingShardAccounting.UpdateAccountingBackingNe) : Pending.BackingStop :=
  BackingShardStop.backingStop_of_ne (H hacc)

end ParetoCreditVault.Audit.Verity.Source.BackingShardStopProof
