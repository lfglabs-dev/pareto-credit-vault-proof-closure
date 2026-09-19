import Lake
open Lake DSL

package «pareto-credit-vault-proof-closure» where
  version := v!"0.1.0"

require verity from git
  "https://github.com/lfglabs-dev/verity.git"@"8db0749759d5af733550429334c7d8ed2803a896"

@[default_target]
lean_lib ParetoCreditVault where
  globs := #[.submodules `ParetoCreditVault.Audit.Common,
    .submodules `ParetoCreditVault.Audit.Spec,
    .submodules `ParetoCreditVault.Audit.Verity]

lean_lib InfrastructureInspection where
  roots := #[`ParetoCreditVault.Audit.InfrastructureTrust]
