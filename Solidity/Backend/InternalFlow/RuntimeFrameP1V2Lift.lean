import Solidity.Backend.InternalFlow.RuntimeFrameP1LangV2Migration

/-! H121 producer support: guard against treating frozen-code lifting as a
payload or event producer. The exact canonical V2 observation is derived from
the actual lifted execution for every machine and code image. No new language,
admission restriction or complete P1/library producer is introduced. -/
namespace Solidity.Backend.InternalFlow.RuntimeFrame.P1LangV2
open Evm
open Solidity.Roadmap (Event Outcome Prefix)

/-- A journal prefix that was already present contributes no new events. -/
theorem eventsAfter_existing (self : Fin W) (calls : List CallRec) :
    eventsAfter self calls.length calls = [] := by
  simp only [eventsAfter,List.drop_length,List.filter_nil,List.map_nil,List.flatten_nil]


end Solidity.Backend.InternalFlow.RuntimeFrame.P1LangV2
