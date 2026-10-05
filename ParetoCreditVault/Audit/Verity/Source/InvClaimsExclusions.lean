import ParetoCreditVault.Audit.Verity.Source.InvariantDefaultPhaseRequests

namespace ParetoCreditVault.Audit.Verity.Source.Invariant

theorem CurrentLossClaimCE.excluded_ClosureInvD : ¬ ClosureInvD CurrentLossClaimCE.before :=
  fun hi => CurrentLossClaimCE.excluded_lossPriceEpochs hi.2

theorem CurrentLossClaimPausedCE.excluded_ClosureInvD : ¬ ClosureInvD CurrentLossClaimPausedCE.before :=
  fun hi => CurrentLossClaimPausedCE.excluded_lossPriceEpochs hi.2

theorem DefaultedClosedClaimCE.excluded_ClosureInvD : ¬ ClosureInvD DefaultedClosedClaimCE.before :=
  fun hi => DefaultedClosedClaimCE.excluded_DefaultPhase hi.1.2

end ParetoCreditVault.Audit.Verity.Source.Invariant
