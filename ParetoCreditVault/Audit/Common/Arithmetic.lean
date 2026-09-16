import Verity.Core

namespace ParetoCreditVault.Audit.Common.Arithmetic
open Verity

/-- Normalized Solidity panic classes; these strings are not ABI encodings. -/
def arithmeticPanic : String := "Panic(0x11)"
def divisionPanic : String := "Panic(0x12)"

def checked (error : String) (result : Option Uint256) : Contract Uint256 := fun s =>
  match result with
  | some value => .success value s
  | none => .revert error s

def add (a b : Uint256) : Contract Uint256 :=
  checked arithmeticPanic (Core.Uint256.checkedAdd a b)

def sub (a b : Uint256) : Contract Uint256 :=
  checked arithmeticPanic (Core.Uint256.checkedSub a b)

def mul (a b : Uint256) : Contract Uint256 :=
  checked arithmeticPanic (Core.Uint256.checkedMul a b)

/-- Reject division by zero before invoking the EVM word primitive. -/
def div (a b : Uint256) : Contract Uint256 := fun s =>
  if b.val = 0 then .revert divisionPanic s
  else .success (Core.Uint256.div a b) s

theorem add_success (a b : Uint256) (s : ContractState)
    (h : a.val + b.val < Core.Uint256.modulus) :
    add a b s = .success ⟨a.val + b.val, h⟩ s := by
  simp only [add, checked, Core.Uint256.checkedAdd, dif_pos h]

theorem add_overflow (a b : Uint256) (s : ContractState)
    (h : ¬ a.val + b.val < Core.Uint256.modulus) :
    add a b s = .revert arithmeticPanic s := by
  simp only [add, checked, Core.Uint256.checkedAdd, dif_neg h]

theorem mul_success (a b : Uint256) (s : ContractState)
    (h : a.val * b.val < Core.Uint256.modulus) :
    mul a b s = .success ⟨a.val * b.val, h⟩ s := by
  simp only [mul, checked, Core.Uint256.checkedMul, dif_pos h]

theorem mul_overflow (a b : Uint256) (s : ContractState)
    (h : ¬ a.val * b.val < Core.Uint256.modulus) :
    mul a b s = .revert arithmeticPanic s := by
  simp only [mul, checked, Core.Uint256.checkedMul, dif_neg h]

theorem sub_underflow (a b : Uint256) (s : ContractState)
    (h : ¬ b.val ≤ a.val) :
    sub a b s = .revert arithmeticPanic s := by
  simp only [sub, checked, Core.Uint256.checkedSub, if_neg h]

theorem div_zero (a b : Uint256) (s : ContractState) (h : b.val = 0) :
    div a b s = .revert divisionPanic s := by
  simp only [div, if_pos h]

end ParetoCreditVault.Audit.Common.Arithmetic
