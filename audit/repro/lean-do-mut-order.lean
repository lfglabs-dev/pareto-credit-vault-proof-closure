/-!
Minimal reproduction of the Lean 4 (v4.31.0) `do`-notation elaboration failure
hit while translating `IdleCreditVault.prepareStopEpochWithApr0`
(closure gap G19). No Verity import: plain `StateM`.

`r0` fails with
  type mismatch, result value has type Unit but is expected to have type Nat
at the `if` and at the last reassignment; `r2` differs from `r0` only by the
name of the third mutable (`_apr0NetInterest` -> `q`) and elaborates.
`r4` shows the workaround used in the translation: hoist the binds above the
reassignments.
-/
def step (n : Nat) : StateM Nat Nat := do
  modify (· + 1); return n + 1

def r0 (_interest _pendingFees g fee : Nat) : StateM Nat (Nat × Nat) := do
  let mut _expInterest := _interest
  let mut _adjPendingWithdrawFees := _pendingFees
  let mut _apr0NetInterest := 0
  if g != 0 then
    let n ← step fee
    _apr0NetInterest := n
    let a2 ← step _adjPendingWithdrawFees
    _adjPendingWithdrawFees := a2
    let e2 ← step _expInterest
    _expInterest := e2
  return (_expInterest, _adjPendingWithdrawFees)

def r2 (_interest _pendingFees g fee : Nat) : StateM Nat (Nat × Nat) := do
  let mut _expInterest := _interest
  let mut _adjPendingWithdrawFees := _pendingFees
  let mut q := 0
  if g != 0 then
    let n ← step fee
    q := n
    let a2 ← step _adjPendingWithdrawFees
    _adjPendingWithdrawFees := a2
    let e2 ← step _expInterest
    _expInterest := e2
  return (_expInterest, _adjPendingWithdrawFees)

def r4 (_interest _pendingFees g fee : Nat) : StateM Nat (Nat × Nat) := do
  let mut _expInterest := _interest
  let mut _adjPendingWithdrawFees := _pendingFees
  let mut _apr0NetInterest := 0
  if g != 0 then
    let n ← step fee
    let a2 ← step _adjPendingWithdrawFees
    let e2 ← step _expInterest
    _apr0NetInterest := n
    _adjPendingWithdrawFees := a2
    _expInterest := e2
  return (_expInterest, _adjPendingWithdrawFees)
