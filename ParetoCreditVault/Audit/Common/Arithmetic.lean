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

theorem sub_success (a b : Uint256) (s : ContractState)
    (h : b.val ≤ a.val) :
    sub a b s = .success ⟨a.val - b.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩ s := by
  simp only [sub, checked, Core.Uint256.checkedSub, if_pos h]

theorem sub_underflow (a b : Uint256) (s : ContractState)
    (h : ¬ b.val ≤ a.val) :
    sub a b s = .revert arithmeticPanic s := by
  simp only [sub, checked, Core.Uint256.checkedSub, if_neg h]

theorem div_zero (a b : Uint256) (s : ContractState) (h : b.val = 0) :
    div a b s = .revert divisionPanic s := by
  simp only [div, if_pos h]

/-- Same-width uint/int reinterpretation is wrapping in Solidity 0.8. -/
def asInt256 (x : Uint256) : Int256 := _root_.Verity.Core.Int256.ofUint256 x
def asUint256 (x : Int256) : Uint256 := _root_.Verity.Core.Int256.toUint256 x

/-- Solidity 0.8 checked signed arithmetic. -/
def addInt (a b : Int256) : Contract Int256 := fun s =>
  let sum := _root_.Verity.Core.Int256.toInt a + _root_.Verity.Core.Int256.toInt b
  if sum < _root_.Verity.Core.Int256.minValue ∨ _root_.Verity.Core.Int256.maxValue < sum then
    ContractResult.revert arithmeticPanic s
  else
    ContractResult.success (_root_.Verity.Core.Int256.ofInt sum) s

def subInt (a b : Int256) : Contract Int256 := fun s =>
  let diff := _root_.Verity.Core.Int256.toInt a - _root_.Verity.Core.Int256.toInt b
  if diff < _root_.Verity.Core.Int256.minValue ∨ _root_.Verity.Core.Int256.maxValue < diff then
    ContractResult.revert arithmeticPanic s
  else
    ContractResult.success (_root_.Verity.Core.Int256.ofInt diff) s

def mulInt (a b : Int256) : Contract Int256 := fun s =>
  let prod := _root_.Verity.Core.Int256.toInt a * _root_.Verity.Core.Int256.toInt b
  if prod < _root_.Verity.Core.Int256.minValue ∨ _root_.Verity.Core.Int256.maxValue < prod then
    ContractResult.revert arithmeticPanic s
  else
    ContractResult.success (_root_.Verity.Core.Int256.ofInt prod) s

def divInt (a b : Int256) : Contract Int256 := fun s =>
  if _root_.Verity.Core.Int256.toInt b = 0 then ContractResult.revert divisionPanic s
  else
    let q := _root_.Verity.Core.Int256.toInt a / _root_.Verity.Core.Int256.toInt b
    if q < _root_.Verity.Core.Int256.minValue ∨ _root_.Verity.Core.Int256.maxValue < q then
      ContractResult.revert arithmeticPanic s
    else
      ContractResult.success (_root_.Verity.Core.Int256.ofInt q) s

end ParetoCreditVault.Audit.Common.Arithmetic
