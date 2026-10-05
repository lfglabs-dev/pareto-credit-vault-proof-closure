import ParetoCreditVault.Audit.Verity.Source.InvStop

open ParetoCreditVault.Audit.Verity.Source.Invariant

#print axioms ownDE_sub
#print axioms ownD_sub
#print axioms ownPb_sub
#print axioms stopWord_sub
#print axioms stopWords_mono
#print axioms stopWords_write
#print axioms stopWords_view
#print axioms stopWords_calls
#print axioms stopWords_event
#print axioms stopWords_hop
#print axioms stopWords_selfCall
#print axioms collect_stopWords
#print axioms de_of
#print axioms de_keep_post
#print axioms de_handler_post
#print axioms de_post_pb0
#print axioms stopS0_de_post
#print axioms stopEpoch_de_post
#print axioms stopEpoch_stopWords
#print axioms setScaledApr_stopWords
#print axioms DefaultPhase.of_stopWords
#print axioms stop_entry_DEPre
#print axioms stop_strategy_eq
#print axioms strategy_ne_this
#print axioms full_stopEpoch_preserves_DefaultPhase
#print axioms stopEpoch_preserves_DefaultPhase
#print axioms duration_tail_stopWords
#print axioms stopEpochWithDuration_preserves_DefaultPhase
#print axioms stopEpoch_phase_post
#print axioms stopEpochWithDuration_phase_post
#print axioms stopEpoch_EpochClosureInvD_of_tranche
#print axioms stopEpochWithDuration_EpochClosureInvD_of_tranche
#print axioms stop_phase_cash_duration_nonvacuous
