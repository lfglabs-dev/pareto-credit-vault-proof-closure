import Contracts.Common

open Verity hiding pure bind

-- IdleCDOCreditVault.sol L618-619: string(abi.encodePacked(a, b)).
verity_contract MIConcat where
  storage

  function internal pure _concat (a : String, b : String) : String := do
    return String.append a b
