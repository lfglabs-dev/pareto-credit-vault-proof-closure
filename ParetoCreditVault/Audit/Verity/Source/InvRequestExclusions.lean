import ParetoCreditVault.Audit.Verity.Source.InvariantDefaultPhaseRequests
import ParetoCreditVault.Audit.Verity.Source.InvariantTrancheRequestUnderflowCE

namespace ParetoCreditVault.Audit.Verity.Source.Invariant

theorem TrancheRequestUnderflowCE.excluded_ClosureInvD :
    ¬ ClosureInvD TrancheRequestUnderflowCE.before :=
  fun hi => TrancheBurnUnderflowCE.excluded_trancheConsistency hi.1.1.2

end ParetoCreditVault.Audit.Verity.Source.Invariant
