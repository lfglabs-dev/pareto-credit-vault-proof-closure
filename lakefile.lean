import Lake
open Lake DSL

package «pareto-credit-vault-proof-closure» where
  version := v!"0.1.0"

require verity from git
  "https://github.com/lfglabs-dev/verity.git"@"23a66760604f32e20dfbb64b51ffcd0c7b28735f"

input_dir solidityImportPilotSources where
  path := "reference/solidity"
  filter := .extension "sol"
  text := true

input_file solidityImportPilotRemappings where
  path := "reference/solidity/remappings.txt"
  text := true

@[default_target]
lean_lib ParetoCreditVault where
  needs := #[solidityImportPilotSources, solidityImportPilotRemappings]
  globs := #[.submodules `ParetoCreditVault.Audit.Common,
    .submodules `ParetoCreditVault.Audit.Spec,
    .submodules `ParetoCreditVault.Audit.Verity]

lean_lib InfrastructureInspection where
  roots := #[`ParetoCreditVault.Audit.InfrastructureTrust]
