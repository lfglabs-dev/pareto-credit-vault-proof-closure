import ParetoCreditVault.Audit.Verity.Source.SolidityImportPilot
import ParetoCreditVault.Audit.Verity.Source.Tokens.ERC20
import ParetoCreditVault.Audit.Verity.Source.Tokens.IdleCDOTranche
import ParetoCreditVault.Audit.Verity.Source.Cdo.OwnableUpgradeable
import ParetoCreditVault.Audit.Verity.Source.Cdo.PausableUpgradeable
import ParetoCreditVault.Audit.Verity.Source.Cdo.ReentrancyGuardUpgradeable

namespace ParetoCreditVault.Audit.Verity.Source.SolidityImportPilot
open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport
open Verity.Core

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem totalSupply_read (oracle : DenoteOracle) (world : Verity.ContractState) :
    erc20.totalSupply oracle world = some (world.readSlot 2) := by
  change some (Uint256.ofNat ((world.readSlot 2).val % Uint256.modulus)) =
    some (world.readSlot 2)
  congr 1
  apply Uint256.ext
  change (world.readSlot 2).val % Uint256.modulus % Uint256.modulus = (world.readSlot 2).val
  have h : (world.readSlot 2).val < Uint256.modulus := (world.readSlot 2).isLt
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h]

theorem balanceOf_read (oracle : DenoteOracle) (world : Verity.ContractState) (account : Address)
    (hcalldata : world.calldata = [account.val]) :
    erc20.balanceOf oracle world account =
      some (world.readSlot (wordNormalize (oracle.mappingSlot 0 account.val))) := by
  have ha : account.val < 2 ^ 160 := account.isLt
  have hw : account.val < Uint256.modulus := Nat.lt_of_lt_of_le ha (by decide)
  have hguard : evalExpr oracle erc20.model.fields
      { world, bindings := [("account", Word.toWord account)], «errors» := erc20.model.errors }
      (.lt (.calldataload (.literal 4)) (.literal (2 ^ 160))) = some 1 := by
    change some (boolWord (decide (world.calldata.getD 0 0 % Uint256.modulus < 2 ^ 160))) = _
    rw [hcalldata]
    simp [Nat.mod_eq_of_lt hw, boolWord]
    exact ha
  unfold erc20.balanceOf runFunction
  have hbody : functionBody erc20.model "balanceOf" =
    [.ite (.lt (.calldataload (.literal 4)) (.literal (2 ^ 160))) [] [.revertReturndata],
     .letVar "_verity_slice_tmp_0" (.structMember "_balances" (.param "account") "__solidity_value"),
     .returnValues [.localVar "_verity_slice_tmp_0"]] := rfl
  rw [hbody]
  simp only [execStmtList, execStmt, hguard, bne_iff_ne, ne_eq, Nat.one_ne_zero, not_false_eq_true, if_true]
  change some (Uint256.ofNat ((world.readSlot (wordNormalize (wordNormalize (oracle.mappingSlot 0 account.val)))).val % Uint256.modulus)) = _
  have hn (n : Nat) : wordNormalize (wordNormalize n) = wordNormalize n := Nat.mod_mod _ _
  rw [hn]
  congr 1
  apply Uint256.ext
  change (world.readSlot (wordNormalize (oracle.mappingSlot 0 account.val))).val % Uint256.modulus % Uint256.modulus = _
  have h : (world.readSlot (wordNormalize (oracle.mappingSlot 0 account.val))).val < Uint256.modulus :=
    (world.readSlot _).isLt
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h]

def ownerValue (world : Verity.ContractState) : Address :=
  Address.ofNat ((Uint256.and (Uint256.shr 0 (world.readSlot 51).val)
    (Uint256.ofNat (2 ^ 160 - 1))).val % Uint256.modulus)

theorem owner_read (oracle : DenoteOracle) (world : Verity.ContractState) :
    ownable.owner oracle world = some (ownerValue world) := rfl

def pausedValue (world : Verity.ContractState) : Bool :=
  (Uint256.and (Uint256.shr 0 (world.readSlot 51).val) (Uint256.ofNat 255)).val != 0

theorem paused_read (oracle : DenoteOracle) (world : Verity.ContractState) :
    pausable.paused oracle world = some (pausedValue world) := by
  change some ((boolWord (decide (boolWord (decide
    ((Uint256.and (Uint256.shr 0 (world.readSlot 51).val) (Uint256.ofNat 255)).val = 0)) = 0))) % Uint256.modulus != 0) = _
  unfold pausedValue boolWord
  split <;> simp_all [Uint256.modulus, UINT256_MODULUS]

theorem tranche_totalSupply_read (oracle : DenoteOracle) (world : Verity.ContractState) :
    tranche.totalSupply oracle world = erc20.totalSupply oracle world := rfl

theorem guard_entered_read (oracle : DenoteOracle) (world : Verity.ContractState) :
    reentrancy._reentrancyGuardEntered oracle world = some (world.readSlot 1 == (2 : Uint256)) := by
  change some ((boolWord (decide ((world.readSlot 1).val = 2))) % Uint256.modulus != 0) = _
  unfold boolWord
  have he : (world.readSlot 1 = (2 : Uint256)) ↔ (world.readSlot 1).val = 2 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; apply Uint256.ext; exact h
  split <;> simp_all [Uint256.modulus, UINT256_MODULUS]

def guardAfter (oracle : DenoteOracle) (world : Verity.ContractState) : StmtOutcome :=
  execStmtList oracle reentrancy.model.fields { world, bindings := [], «errors» := reentrancy.model.errors }
    (functionBody reentrancy.model "_nonReentrantAfter")

theorem guardAfter_exec (oracle : DenoteOracle) (world : Verity.ContractState) :
    guardAfter oracle world = .stop { world := world.writeSlots [1] 1, bindings := [], observedStop := true } := rfl

theorem guardAfter_storage (world : Verity.ContractState) :
    (world.writeSlots [1] (1 : Uint256)).readSlot 1 = 1 := by
  simp [Verity.ContractState.writeSlots, Verity.ContractState.readSlot,
    Verity.ContractState.storage]

theorem allowance_read (oracle : DenoteOracle) (world : Verity.ContractState) (owner spender : Address)
    (hcalldata : world.calldata = [owner.val, spender.val]) :
    erc20.allowance oracle world owner spender =
      some (world.readSlot (wordNormalize (oracle.mappingSlot (oracle.mappingSlot 1 owner.val) spender.val))) := by
  have hoa : owner.val < 2 ^ 160 := owner.isLt
  have hsa : spender.val < 2 ^ 160 := spender.isLt
  have ho : owner.val < Uint256.modulus := Nat.lt_of_lt_of_le owner.isLt (by decide)
  have hs : spender.val < Uint256.modulus := Nat.lt_of_lt_of_le spender.isLt (by decide)
  let initial : DenoteState := { world, bindings := [("owner", owner.val), ("spender", spender.val)], «errors» := erc20.model.errors }
  have hgo : evalExpr oracle erc20.model.fields initial
      (.lt (.calldataload (.literal 4)) (.literal (2 ^ 160))) = some 1 := by
    change some (boolWord (decide (world.calldata.getD 0 0 % Uint256.modulus < 2 ^ 160))) = _
    rw [hcalldata]
    simp [Nat.mod_eq_of_lt ho, boolWord]
    exact hoa
  have hgs : evalExpr oracle erc20.model.fields initial
      (.lt (.calldataload (.literal 36)) (.literal (2 ^ 160))) = some 1 := by
    change some (boolWord (decide (world.calldata.getD 1 0 % Uint256.modulus < 2 ^ 160))) = _
    rw [hcalldata]
    simp [Nat.mod_eq_of_lt hs, boolWord]
    exact hsa
  unfold erc20.allowance runFunction
  have hbody : functionBody erc20.model "allowance" =
    [.ite (.lt (.calldataload (.literal 4)) (.literal (2 ^ 160))) [] [.revertReturndata],
     .ite (.lt (.calldataload (.literal 36)) (.literal (2 ^ 160))) [] [.revertReturndata],
     .letVar "_verity_slice_tmp_0" (.structMember2 "_allowances" (.param "owner") (.param "spender") "__solidity_value"),
     .returnValues [.localVar "_verity_slice_tmp_0"]] := rfl
  rw [hbody]
  change ((match execStmtList oracle erc20.model.fields initial _ with
    | .stop state | .continue state | .return _ state => state.observedReturnWords
    | .revert | .revertWithData _ => none) |> (fun result => match result with
      | some [r] => some (Uint256.ofNat r)
      | _ => none)) = _
  simp only [execStmtList, execStmt, hgo, hgs, bne_iff_ne, ne_eq, Nat.one_ne_zero, not_false_eq_true, if_true]
  change some (Uint256.ofNat ((world.readSlot (wordNormalize (wordNormalize (oracle.mappingSlot (oracle.mappingSlot 1 owner.val) spender.val)))).val % Uint256.modulus)) = _
  have hn (n : Nat) : wordNormalize (wordNormalize n) = wordNormalize n := Nat.mod_mod _ _
  rw [hn]
  congr 1
  apply Uint256.ext
  change (world.readSlot _).val % Uint256.modulus % Uint256.modulus = _
  have h : (world.readSlot (wordNormalize (oracle.mappingSlot (oracle.mappingSlot 1 owner.val) spender.val))).val < Uint256.modulus := (world.readSlot _).isLt
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h]

/-! ## Bridge Theorems to the Handwritten `verity_contract` Audit Models

These theorems directly connect the `solidity_import` compiled models of the
vendored OpenZeppelin and Pareto contracts to the `verity_contract` models in
`ParetoCreditVault.Audit.Verity.Source.{Tokens, Cdo}` used across the audit proofs.
-/

theorem erc20_totalSupply_matches_verity_contract
    (oracle : DenoteOracle) (world : Verity.ContractState) :
    erc20.totalSupply oracle world =
      match (Tokens.ERC20.totalSupply).run world with
      | .success v _ => some v
      | .revert _ _ => none := by
  rw [totalSupply_read]
  rfl

theorem tranche_totalSupply_matches_verity_contract
    (oracle : DenoteOracle) (world : Verity.ContractState) :
    tranche.totalSupply oracle world =
      match (Tokens.IdleCDOTranche.totalSupply).run world with
      | .success v _ => some v
      | .revert _ _ => none := by
  rw [tranche_totalSupply_read, erc20_totalSupply_matches_verity_contract]
  rfl

theorem reentrancy_guard_entered_matches_verity_contract
    (oracle : DenoteOracle) (world : Verity.ContractState)
    (hslot : world.readSlot 1 = world.storage 151) :
    reentrancy._reentrancyGuardEntered oracle world =
      match (Cdo.ReentrancyGuardUpgradeable._reentrancyGuardEntered).run world with
      | .success v _ => some v
      | .revert _ _ => none := by
  rw [guard_entered_read, hslot]
  rfl

theorem ownable_owner_matches_verity_contract
    (oracle : DenoteOracle) (world : Verity.ContractState)
    (hslot : ownerValue world = world.storageAddr 101) :
    ownable.owner oracle world =
      match (Cdo.OwnableUpgradeable.owner).run world with
      | .success v _ => some v
      | .revert _ _ => none := by
  rw [owner_read, hslot]
  rfl

theorem pausable_paused_matches_verity_contract
    (oracle : DenoteOracle) (world : Verity.ContractState)
    (hslot : pausedValue world = (world.storage 51 != 0)) :
    pausable.paused oracle world =
      match (Cdo.PausableUpgradeable.paused).run world with
      | .success v _ => some v
      | .revert _ _ => none := by
  rw [paused_read, hslot]
  rfl

end ParetoCreditVault.Audit.Verity.Source.SolidityImportPilot

