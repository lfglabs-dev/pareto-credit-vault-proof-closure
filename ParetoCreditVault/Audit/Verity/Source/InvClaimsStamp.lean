import ParetoCreditVault.Audit.Verity.Source.InvClaimsStampCE
import ParetoCreditVault.Audit.Verity.Source.InvariantClosureDeployment

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source

/-- A live current-epoch APR0 principal has the matching withdrawal marker.
The equality is intentional: clearing an older claim resets its marker. -/
def StampCurrent (s : ContractState) : Prop := ∀ u : Address,
  s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 0)) ≠ 0 →
  s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 1)) =
    s.storageWords (.contractSlot (strategyOf s).toNat 216) →
  s.storageWords (.scoped (strategyOf s).toNat (.map 215 u)) =
    s.storageWords (.contractSlot (strategyOf s).toNat 216)

theorem stampCurrent_of_zero_principal {s : ContractState}
    (hz : ∀ u : Address,
      s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 0)) = 0) :
    StampCurrent s := by
  intro u hn _
  exact False.elim (hn (hz u))

/-- Strict epoch advancement makes every framed old stamp non-current.
APR0StampRange supplies the upper bound; no marker ordering is assumed. -/
theorem stampCurrent_of_epoch_advance {s t : ContractState}
    (hr : APR0StampRange s)
    (he : (s.storageWords (.contractSlot (strategyOf s).toNat 216)).val <
      (t.storageWords (.contractSlot (strategyOf t).toNat 216)).val)
    (hf : ∀ u : Address,
      t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [u.toNat] 1)) =
      s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 1))) :
    StampCurrent t := by
  intro u _ hc
  have hb := (hr u).1
  have hv := congrArg Core.Uint256.val ((hf u).symm.trans hc)
  omega

theorem stampCurrent_of_frame {s t : ContractState} (hi : StampCurrent s)
    (he : t.storageWords (.contractSlot (strategyOf t).toNat 216) =
      s.storageWords (.contractSlot (strategyOf s).toNat 216))
    (hp : ∀ u : Address,
      t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [u.toNat] 0)) =
      s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 0)))
    (hs : ∀ u : Address,
      t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [u.toNat] 1)) =
      s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 1)))
    (hl : ∀ u : Address,
      t.storageWords (.scoped (strategyOf t).toNat (.map 215 u)) =
      s.storageWords (.scoped (strategyOf s).toNat (.map 215 u))) :
    StampCurrent t := by
  intro u hn hc
  rw [hp u] at hn
  rw [hs u, he] at hc
  rw [hl u, he]
  exact hi u hn hc

/-- The old claim obstruction is excluded by the additional supporting clause.
This does not assert that every deployment trace satisfies the clause. -/
theorem InvClaimsStampCE.not_StampCurrent : ¬ StampCurrent InvClaimsStampCE.before := by
  intro hs
  have h := hs Steps.Witness.user (by decide +kernel) (by decide +kernel)
  have hn : InvClaimsStampCE.before.storageWords
      (.scoped (strategyOf InvClaimsStampCE.before).toNat (.map 215 Steps.Witness.user)) ≠
      InvClaimsStampCE.before.storageWords
        (.contractSlot (strategyOf InvClaimsStampCE.before).toNat 216) := by decide +kernel
  exact hn h

end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsStamp
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps

/-- The same clause in active strategy coordinates, for generated call summaries. -/
def ActiveStampCurrent (s : ContractState) : Prop := ∀ u : Address,
  s.readMapChain 219 [u.toNat] 0 ≠ 0 →
  s.readMapChain 219 [u.toNat] 1 = s.readSlot 216 →
  s.readMap 215 u = s.readSlot 216

/-- Solidity L326 rules out consuming live current-epoch principal in an open
pool. This is the missing step in the old candidate-weakness certificate. -/
theorem funded_open_principal_not_current
    {ctx : Contracts.ExecutableCallContext} {s t : ContractState}
    {user : Address} {amount : Uint256}
    (hf : FundedPost ctx s t user amount) (hi : ActiveStampCurrent s)
    (href : RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hopen : s.storageWords (.contractSlot (s.readAddrSlot 205).toNat
      Cdo.IdleCDOEpochVariant.epochEndDate.slot) ≠ 0)
    (hp : s.readMapChain 219 [user.toNat] 0 ≠ 0) :
    s.readMapChain 219 [user.toNat] 1 ≠ s.readSlot 216 := by
  intro hc
  have hl := hi user hp hc
  rcases hf.2 href hne with hz | ht
  · exact hopen hz
  · change s.readMap 215 user < s.readSlot 216 at ht
    rw [hl] at ht
    change (s.readSlot 216).val < (s.readSlot 216).val at ht
    omega

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsStamp

namespace ParetoCreditVault.Audit.Verity.Source.Deployment
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source InitializationFrame

/-- Every successful generated fresh deployment establishes the stamp clause;
the complete address domain has zero APR0 principal. -/
theorem run_StampCurrent
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.StampCurrent (t.enterHop owner cdo) := by
  have hi : MapsZero s := ⟨fun k hk => hfresh _, fun c k hk => hfresh _⟩
  have hz := (run_maps cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name s v t hi h).2
  have ha := maps_enter t owner cdo hz
  exact Invariant.stampCurrent_of_zero_principal
    (fun u => ha.2 _ (.mapChain 219 [u.toNat] 0) rfl)

theorem Witness.after_StampCurrent : Invariant.StampCurrent Witness.after :=
  Invariant.stampCurrent_of_zero_principal
    (fun u => Witness.after_maps_zero.2 _ (.mapChain 219 [u.toNat] 0) rfl)

end ParetoCreditVault.Audit.Verity.Source.Deployment
