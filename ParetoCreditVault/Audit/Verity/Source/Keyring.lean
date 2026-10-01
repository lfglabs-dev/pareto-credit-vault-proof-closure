import ParetoCreditVault.Audit.Verity.Source.Links
import ParetoCreditVault.Audit.Common.Exec

/-! Read-only, arbitrary keyring answers. The context supplies the answer;
no credential policy, positivity, or availability assumption is made. -/
namespace ParetoCreditVault.Audit.Verity.Source.Keyring

open _root_.Verity
open _root_.Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec

abbrev Allowed := Nat → Address → Bool
abbrev Reverts := Nat → Address → Bool

/-- ABI adapter for an opaque keyring. Both answers and failures are arbitrary.
The adapter has no state effects. -/
def credentialLink (allowed : Allowed) (fails : Reverts) : List Uint256 → Contract (List Uint256)
  | [policy, user] => fun s =>
      if fails policy.val (Verity.Core.Address.ofNat user.val) then
        .revert "keyring oracle reverted" s
      else
        .success [if allowed policy.val (Verity.Core.Address.ofNat user.val) then 1 else 0] s
  | _ => fun s => .revert "abi decode" s

/-- Register the STATICCALL site at every target; dispatch imposes no keyring
address restriction. Other links are left to the supplied deployment context. -/
def links (allowed : Allowed) (fails : Reverts) : Links.LinkTable
  | "IKeyring.checkCredential", _ => some (credentialLink allowed fails)
  | _, _ => none

def context (base : ExecutableCallContext) (allowed : Allowed)
    (fails : Reverts := fun _ _ => false) : ExecutableCallContext :=
  base.withViewLinks (links allowed fails)

/-- The oracle itself preserves the complete state, even on failure. -/
theorem credentialLink_frame (allowed : Allowed) (fails : Reverts)
    (args : List Uint256) (s : ContractState) :
    match credentialLink allowed fails args s with
    | .success _ t | .revert _ t => t = s := by
  cases args with
  | nil => rfl
  | cons p tail =>
    cases tail with
    | nil => rfl
    | cons u tail =>
      cases tail with
      | nil =>
          by_cases hf : fails p.val (Verity.Core.Address.ofNat u.val) = true
          · simp [credentialLink, hf]
          · simp [credentialLink, hf]
      | cons _ _ => rfl

/-- Independently of the oracle and its availability, the typed STATICCALL
preserves every channel except the call journal and returndata. -/
theorem static_frame (base : ExecutableCallContext) (allowed : Allowed) (fails : Reverts)
    (target : Address) (policy : Uint256) (user : Address) (sid : Nat)
    {s t : ContractState} {v : Bool}
    (h : externalStaticCallContractWordsTo "IKeyring.checkCredential" target
      [policy, user.toNat] (context base allowed fails).adversary 1 sid s = .success v t) :
    Frame s t :=
  staticCall_frame _ _ _ _ _ _ _ _ _ h

theorem address_roundtrip (a : Address) : Verity.Core.Address.ofNat a.toNat = a := by
  apply Verity.Core.Address.ext
  exact Nat.mod_eq_of_lt a.isLt

/-- Every admitted answer is the selected Boolean, for every state and target. -/
theorem oracle_result (base : ExecutableCallContext) (allowed : Allowed) (fails : Reverts)
    (target : Address) (policy : Uint256) (user : Address) (sid : Nat)
    (s : ContractState) (hf : fails policy.val user = false) :
    (context base allowed fails).adversary.result
      (linkedCallSite "IKeyring.checkCredential" [policy, user.toNat]
        1 .staticcall target.toNat 0 [] sid) s =
      .success [if allowed policy.val user then 1 else 0] := by
  have hp : Verity.Core.Uint256.ofNat policy.val = policy := by
    apply Verity.Core.Uint256.ext
    exact Nat.mod_eq_of_lt policy.isLt
  have hu : user.toNat % Verity.Core.Uint256.modulus = user.toNat := by
    apply Nat.mod_eq_of_lt
    calc
      user.toNat < Verity.Core.Address.modulus := user.isLt
      _ < Verity.Core.Uint256.modulus := by
        change 2 ^ 160 < 2 ^ 256
        exact Nat.pow_lt_pow_right (by decide) (by decide)
  by_cases hs : s.thisAddress = target
  all_goals
    simp [context, ExecutableCallContext.withViewLinks_adversary,
      Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withViewLinks,
      linkedCallSite, links, address_roundtrip, Contract.hopCallView,
      hp, hu, credentialLink, hf, hs]

/-- Failure is equally unconstrained: a reverting oracle returns no words. -/
theorem oracle_failure (base : ExecutableCallContext) (allowed : Allowed) (fails : Reverts)
    (target : Address) (policy : Uint256) (user : Address) (sid : Nat)
    (s : ContractState) (hf : fails policy.val user = true) :
    (context base allowed fails).adversary.result
      (linkedCallSite "IKeyring.checkCredential" [policy, user.toNat]
        1 .staticcall target.toNat 0 [] sid) s = .revert [] := by
  have hp : Verity.Core.Uint256.ofNat policy.val = policy := by
    apply Verity.Core.Uint256.ext
    exact Nat.mod_eq_of_lt policy.isLt
  have hu : user.toNat % Verity.Core.Uint256.modulus = user.toNat := by
    apply Nat.mod_eq_of_lt
    calc
      user.toNat < Verity.Core.Address.modulus := user.isLt
      _ < Verity.Core.Uint256.modulus := by
        change 2 ^ 160 < 2 ^ 256
        exact Nat.pow_lt_pow_right (by decide) (by decide)
  by_cases hs : s.thisAddress = target
  all_goals
    simp [context, ExecutableCallContext.withViewLinks_adversary,
      Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withViewLinks,
      linkedCallSite, links, address_roundtrip, Contract.hopCallView,
      hp, hu, credentialLink, hf, hs]

/-- A successful typed keyring call returns precisely the oracle's answer. -/
theorem static_answer (base : ExecutableCallContext) (allowed : Allowed) (fails : Reverts)
    (target : Address) (policy : Uint256) (user : Address) (sid : Nat)
    {s t : ContractState} {v : Bool} (hf : fails policy.val user = false)
    (h : externalStaticCallContractWordsTo "IKeyring.checkCredential" target
      [policy, user.toNat] (context base allowed fails).adversary 1 sid s = .success v t) :
    v = allowed policy.val user := by
  have hv := staticCall_value _ _ _ _ _ _ _ _ _ _
    (oracle_result base allowed fails target policy user sid s hf) h
  cases ha : allowed policy.val user
  · simpa [ha, ExternalResult.fromWords, ExternalResult.fromWord] using hv
  · have hone : ((1 : Uint256) != 0) = true := by decide
    simpa [ha, ExternalResult.fromWords, ExternalResult.fromWord, hone] using hv

/-- A keyring failure restores the caller's full snapshot. -/
theorem static_revert [inst : ExternalResult Bool] (base : ExecutableCallContext) (allowed : Allowed) (fails : Reverts)
    (target : Address) (policy : Uint256) (user : Address) (sid : Nat)
    (s : ContractState) (hf : fails policy.val user = true) :
    (externalStaticCallContractWordsTo (α := Bool) "IKeyring.checkCredential" target
      [policy, user.toNat] (context base allowed fails).adversary 1 sid).run s =
      .revert "external call failed" s := by
  simp only [externalStaticCallContractWordsTo, Contract.run, commonExternalCall_apply,
    oracle_failure base allowed fails target policy user sid s hf]

/-- Decoder-independent form for the instance literal emitted by the DSL.
Success discharges availability; the theorem never assumes the oracle is
available or that it answers true. -/
theorem typed_answer [inst : ExternalResult Bool]
    (hi : ∀ b : Bool, inst.fromWords [if b then (1 : Uint256) else 0] = b)
    (base : ExecutableCallContext) (allowed : Allowed) (fails : Reverts)
    (target : Address) (policy : Uint256) (user : Address) (sid : Nat)
    {s t : ContractState} {v : Bool}
    (h : externalStaticCallContractWordsTo "IKeyring.checkCredential" target
      [policy, user.toNat] (context base allowed fails).adversary 1 sid s = .success v t) :
    v = allowed policy.val user := by
  have hf : fails policy.val user = false := by
    cases he : fails policy.val user
    · rfl
    · have hr := static_revert (inst := inst) base allowed fails target policy user sid s he
      have hs := run_success_iff.mpr h
      rw [hr] at hs
      cases hs
  have hv := staticCall_value _ _ _ _ _ _ _ _ _ _
    (oracle_result base allowed fails target policy user sid s hf) h
  cases ha : allowed policy.val user
  · have hd : inst.fromWords [0] = false := by simpa using hi false
    simpa [ha, hd] using hv
  · have hd : inst.fromWords [1] = true := by simpa using hi true
    simpa [ha, hd] using hv

end ParetoCreditVault.Audit.Verity.Source.Keyring
