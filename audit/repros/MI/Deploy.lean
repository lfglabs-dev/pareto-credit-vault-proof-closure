import Contracts.Common

open Verity hiding pure bind

-- Minimal deployment shape needed by IdleCDOCreditVault.sol L434-435.
verity_contract MITranche where
  storage

  constructor (name_ : String, symbol_ : String) := do
    pure ()

verity_contract MIDeploy where
  storage

  function internal _deployTranche (name_ : String, symbol_ : String) : Address := do
    let deployed ← new MITranche name_ symbol_
    return deployed
