import ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOEpochVariant
import ParetoCreditVault.Audit.Verity.Source.Strategy.IdleCreditVault
import ParetoCreditVault.Audit.Verity.Source.Tokens.IdleCDOTranche
import Compiler.CheckContract

/-!
`#check_contract` on every `verity_contract` of the Pareto source model: the
generated `CompilationModel` of each contract must compile through Verity's
compiler front end (selector computation and lowering). This is the
compilation-plane counterpart of the executable-plane build; both are required
by the closure brief ("`#check_contract` on every contract").
-/

namespace ParetoCreditVault.Audit.Verity.Source

-- CDO chain (parents first, then the two in-scope vault contracts).
#check_contract Cdo.Initializable
#check_contract Cdo.ContextUpgradeable
#check_contract Cdo.OwnableUpgradeable
#check_contract Cdo.PausableUpgradeable
#check_contract Cdo.ReentrancyGuardUpgradeable
#check_contract Cdo.GuardedLaunchUpgradable
#check_contract Cdo.IdleCDOStorage
#check_contract Cdo.IdleCDOCreditVault
#check_contract Cdo.IdleCDOEpochVariant

-- Strategy chain.
#check_contract Strategy.Initializable
#check_contract Strategy.ContextUpgradeable
#check_contract Strategy.OwnableUpgradeable
#check_contract Strategy.ERC20Upgradeable
#check_contract Strategy.ReentrancyGuardUpgradeable
#check_contract Strategy.IdleCreditVault

-- Tokens.
#check_contract Tokens.ERC20
#check_contract Tokens.IdleCDOTranche

end ParetoCreditVault.Audit.Verity.Source
