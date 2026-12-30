-- @audit-tag authorization
import CnLaw.Semantics.Constitution.StateInstitutions.Presidency.DecisionQueries
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

open CnLaw.Semantics.Constitution.Tests.Sources
namespace CnLaw.DecisionChecks
open CnLaw.Objects CnLaw.Organization CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.PresidentialDomesticPowers

private def verify (e : Edition) : Except Failure Bool := do
  let db ← decisionRegistry
  let modern := e == .amended2018 || e == .amended2004
  let active := if modern then `domestic.emergency else `domestic.martial
  let expired := if modern then `domestic.martial else `domestic.emergency
  if (domesticDecision db e expired).toOption.isSome then return false
  let npc : ObjectId := ⟨"cn-npc"⟩
  let sc : ObjectId := ⟨"cn-npcsc"⟩
  let checks := [(`domestic.promulgation,[[npc,sc]]),
    (`domestic.appointment,List.replicate 3 [npc] ++ List.replicate 4 [npc,sc]),
    (`domestic.award,[[sc],[sc]]),(`domestic.pardon,[[sc]]),(active,[[sc]]),
    (`domestic.war,[[npc,sc]]),(`domestic.mobilize,[[sc]])]
  for (action,bodies) in checks do
    let r ← domesticDecision db e action
    unless r.branches.map (fun b => b.routes.map (·.issuer)) == bodies do return false
    for b in r.branches do
      let g := b.governing
      unless g.issuers == [npc,sc] && g.holder == ⟨"cn.office.president"⟩ do return false
      let [target] := b.scope.targets | return false
      let member ← (← b.member.nominalHead).objectId
      let office := if action == `domestic.appointment then some member else none
      for route in b.routes do
        if action == `domestic.appointment && route.issuer == sc then
          for name in [`powers.congressInRecess3Binding,`powers.nominationForThisAppointmentBinding] do
            let required ← query route.source name
            unless route.conditions.any (fun node => node.node.start ≤ required.id && required.id ≤ node.id) do return false
        let yes := fun _ => FactStatus.established
        let check := fun a t o => b.assess g.holder route.issuer a t o 1 2 3 yes yes
        unless check g.action target office == .established && check g.action sc office == .negated &&
            check g.action target (some npc) == .negated && check sc target office == .negated do return false
        let statuses := [FactStatus.established,.negated,.undetermined]
        unless statuses.all (fun v => statuses.all fun w =>
            b.assess g.holder route.issuer g.action target office 1 2 3
              (fun c => if c.subject == 1 && c.authority.issuer == route.issuer then v else .negated)
              (fun c => if c.record == 2 && c.occasion == 3 && c.basis == g.basis then w else .negated)
                == v.and w) do return false
  return true

#guard HistoricalCorpus.supportedEditions.all fun e => (verify e).toOption == some true
end CnLaw.DecisionChecks
