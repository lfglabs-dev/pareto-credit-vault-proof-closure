import ParetoCreditVault.Audit.Verity.Source.StepsLinks
import ParetoCreditVault.Audit.Verity.Source.Steps.Deposit

/-!
Axiom audit, track `Steps`. One `#print axioms` line per new theorem of this
track (add the imports it needs above). Every entry must list only
`propext`, `Classical.choice` and `Quot.sound`: no `sorryAx`, no
`Lean.ofReduceBool`, no project axiom. Only missions of this track edit
this file; `Source/Axioms.lean` keeps the entries that existed on
2026-09-29 and is not edited by track missions.
-/

namespace ParetoCreditVault.Audit.Verity.Source

#print axioms Steps.request_writeSlot_self
#print axioms Steps.request_writeSlot_overwrite
#print axioms Steps.request_frame_of_eq
#print axioms Steps.request_add_value
#print axioms Steps.request_getMappingN
#print axioms Steps.request_setMappingN
#print axioms Steps.requestInitialized_readSlot
#print axioms Steps.requestInitialized_readMap
#print axioms Steps.requestInitialized_readMapUint
#print axioms Steps.requestInitialized_readMapChain
#print axioms Steps.requestInitialized_sender
#print axioms Steps.instantRequestState_frame
#print axioms Steps.request_event_readMap
#print axioms Steps.request_calls_readMap
#print axioms Steps.request_event_readMapUint
#print axioms Steps.request_calls_readMapUint
#print axioms Steps.request_event_readMapChain
#print axioms Steps.request_calls_readMapChain
#print axioms Steps.request_map_readMap
#print axioms Steps.request_map_readMapUint
#print axioms Steps.request_map_readMapChain
#print axioms Steps.request_slot_readMap
#print axioms Steps.request_slot_readMapUint
#print axioms Steps.request_event_slot
#print axioms Steps.request_calls_slot
#print axioms Steps.request_event_map
#print axioms Steps.request_calls_map
#print axioms Steps.request_event_uint
#print axioms Steps.request_calls_uint
#print axioms Steps.request_event_chain
#print axioms Steps.request_calls_chain
#print axioms Steps.request_sub_add
#print axioms Steps.request_chain_readMapUint
#print axioms Steps.request_uint_readSlot
#print axioms Steps.request_writeSlot_keep
#print axioms Steps.requestInitialized_success
#print axioms Steps.requestInstantWithdraw_success
#print axioms Steps.requestInstantWithdraw_frame

end ParetoCreditVault.Audit.Verity.Source
