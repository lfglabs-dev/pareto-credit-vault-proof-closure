import Lake
open Lake DSL

package «pareto-credit-vault-proof-closure» where
  version := v!"0.1.0"

require verity from git
  "https://github.com/lfglabs-dev/verity.git"@"d16df1592c21ab04044f27fc7ea721d1fcd2341e"

@[default_target]
lean_lib ParetoCreditVault where
  globs := #[.submodules `ParetoCreditVault.Audit.Common,
    .submodules `ParetoCreditVault.Audit.Spec,
    .submodules `ParetoCreditVault.Audit.Verity]

lean_lib InfrastructureInspection where
  roots := #[`ParetoCreditVault.Audit.InfrastructureTrust]
