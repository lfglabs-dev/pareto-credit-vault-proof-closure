import ParetoCreditVault.Audit.Verity.Source.Keyring
import ParetoCreditVault.Audit.Verity.Source.Steps.RequestLinks

namespace ParetoCreditVault.Audit.Verity.Source.Keyring

open _root_.Verity
open _root_.Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Steps

/-- Adding the opaque keyring boundary preserves every existing deployment
link, both its returned words and its committing transition. -/
theorem context_refines {base : ExecutableCallContext} {cdo strat tok : Address}
    (href : RefinesPareto base cdo strat tok) (allowed : Allowed) (fails : Reverts) :
    RefinesPareto (context base allowed fails) cdo strat tok := by
  intro site s hregistered
  have hn : site.name ≠ "IKeyring.checkCredential" := by
    intro he
    simp [he, Links.paretoLinks, Links.cdoLinks, Links.tokenLinks] at hregistered
  obtain ⟨hr, ht⟩ := href site s hregistered
  constructor
  · rw [← hr]
    cases hk : site.kind <;>
      simp [context, ExecutableCallContext.withViewLinks_adversary,
        Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withViewLinks,
        links, hn, hk]
  · exact ht

end ParetoCreditVault.Audit.Verity.Source.Keyring
