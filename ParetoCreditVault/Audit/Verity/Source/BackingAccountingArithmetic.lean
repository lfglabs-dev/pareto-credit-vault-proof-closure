import Std

namespace ParetoCreditVault.Audit.Verity.Source.BackingAccountingArithmetic

def managedBasis (balance fees : Nat) : Nat :=
  if balance > fees then balance - fees else 0

theorem managedBasis_floor {balance fees : Nat} (h : balance ≤ fees) :
    managedBasis balance fees = 0 := if_neg (by omega)

theorem accrued_at_seed (balance fees rate : Nat) :
    managedBasis balance fees * rate * (0 : Nat) / 3153600000000 = 0 := by simp

def juniorFee (aa bb fees : Nat) := fees * bb / (aa + bb)

theorem fee_split (aa bb fees : Nat) (h : 0 < aa + bb) :
    fees - juniorFee aa bb fees + juniorFee aa bb fees = fees := by
  have hb : bb ≤ aa + bb := by omega
  have ht := Nat.mul_le_mul_left fees hb
  have hu : fees * bb / (aa + bb) ≤ fees * (aa + bb) / (aa + bb) := Nat.div_le_div_right ht
  simp [Nat.mul_div_cancel _ h] at hu
  exact Nat.sub_add_cancel hu

def juniorPnL (aa bb fees ratio : Nat) (gain : Int) : Int :=
  if gain > 0 then ↑(gain.toNat * (100000 - ratio) / 100000)
  else if gain > (juniorFee aa bb fees : Int) - bb then gain
  else (juniorFee aa bb fees : Int) - bb

def savedDelta (supply own other : Nat) (senior skip : Bool) (nav fees ratio : Nat) : Int :=
  if supply = 0 then 0
  else if own = 0 then 0
  else
    let delta := (nav : Int) - ↑(own + other)
    if delta = 0 ∧ fees = 0 ∧ skip = false then 0
    else
      let gain := delta + fees
      let aa := if senior then own else other
      let bb := if senior then own + other - own else own
      let j := juniorPnL aa bb fees ratio gain
      (if own + other = own then gain else if senior then gain - j else j) -
        ↑(if senior then fees - juniorFee aa bb fees else juniorFee aa bb fees)

theorem zero_supply (own other nav fees ratio : Nat) (senior skip : Bool) :
    savedDelta 0 own other senior skip nav fees ratio = 0 := by simp [savedDelta]

theorem zero_saved (supply other nav fees ratio : Nat) (senior skip : Bool) :
    savedDelta supply 0 other senior skip nav fees ratio = 0 := by simp [savedDelta]

theorem recombine {aa bb sa sb : Nat} (nav fees ratio : Nat) (skip : Bool)
    (ha : sa = 0 → aa = 0) (hb : sb = 0 → bb = 0) (active : 0 < aa + bb) :
    (aa : Int) + savedDelta sa aa bb true skip nav fees ratio +
      (bb + savedDelta sb bb aa false skip nav fees ratio) = nav := by
  by_cases az : aa = 0
  · subst aa
    have b : bb ≠ 0 := by omega
    have s : sb ≠ 0 := by omega
    simp [savedDelta, juniorFee, b, s, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero b)]
    split <;> omega
  by_cases bz : bb = 0
  · subst bb
    have s : sa ≠ 0 := by omega
    simp [savedDelta, juniorFee, az, s]
    split <;> omega
  have a : sa ≠ 0 := by omega
  have b : sb ≠ 0 := by omega
  have hf := fee_split aa bb fees active
  simp [savedDelta, az, bz, a, b, Nat.add_comm bb aa]
  split <;> omega

theorem forced_seed_delta (own other supply ratio : Nat) (senior : Bool) :
    savedDelta supply own other senior true (own + other) 0 ratio = 0 := by
  cases senior <;> simp [savedDelta, juniorPnL, juniorFee]

theorem seed_recombination (balance bb sa sb ratio : Nat) (h : bb ≤ balance) :
    let aa := balance - bb
    (aa : Int) + savedDelta sa aa bb true true balance 0 ratio +
      (bb + savedDelta sb bb aa false true balance 0 ratio) = balance := by
  dsimp only
  have hab := Nat.sub_add_cancel h
  have hba : bb + (balance - bb) = balance := by omega
  have ha := forced_seed_delta (balance - bb) bb sa ratio true
  have hb := forced_seed_delta bb (balance - bb) sb ratio false
  rw [hab] at ha
  rw [hba] at hb
  rw [ha, hb]
  omega

theorem steps_performance_floor {delta rate : Nat} (h : delta * rate < 100000) :
    delta * rate / 100000 = 0 := Nat.div_eq_of_lt h

theorem empty_seed (sa sb nav fees ratio : Nat) (skip : Bool) :
    savedDelta sa 0 0 true skip nav fees ratio + savedDelta sb 0 0 false skip nav fees ratio = 0 := by
  simp [zero_saved]

theorem split_word_residue (aa bb nav fees : Nat) (junior : Int) (active : 0 < aa + bb) :
    let gain := (nav : Int) - ↑(aa + bb) + fees
    let jf := juniorFee aa bb fees
    let nextAA := ((aa : Int) + ((gain - junior) % (2^256) - ↑(fees - jf))) % (2^256)
    let nextBB := ((bb : Int) + (junior - ↑jf)) % (2^256)
    (nextAA + nextBB) % (2^256) = (nav : Int) % (2^256) := by
  dsimp only
  rw [Int.add_emod_emod, Int.emod_add_emod]
  have hf := fee_split aa bb fees active
  have he : (aa : Int) + ((((nav : Int) - ↑(aa + bb) + fees - junior) % (2^256)) -
      ↑(fees - juniorFee aa bb fees)) + (bb + (junior - ↑(juniorFee aa bb fees))) =
      (((nav : Int) - ↑(aa + bb) + fees - junior) % (2^256)) +
        ((aa : Int) + bb + junior - fees) := by omega
  rw [he, Int.emod_add_emod]
  congr 1
  omega

theorem scaled_sum_no_wrap {a b nav : Nat}
    (ha : a * 1000000000000000000 < 2^256) (hb : b * 1000000000000000000 < 2^256)
    (hn : nav < 2^256) (hm : (a + b) % 2^256 = nav % 2^256) : a + b = nav := by
  have h : a + b < 2^256 := by omega
  simpa [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt hn] using hm

end ParetoCreditVault.Audit.Verity.Source.BackingAccountingArithmetic
