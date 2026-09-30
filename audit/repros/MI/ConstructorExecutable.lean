import Contracts.Common

open Verity hiding pure bind

-- Ordinary constructors are in the compilation model but have no executable
-- definition at this pin. MI needs to run the generated tranche constructor.
verity_contract MIConstructorExecutable where
  storage
    minter : Address := slot 5
  constructor () := do
    let sender ← msgSender
    setStorageAddr minter sender

#check MIConstructorExecutable.constructor
