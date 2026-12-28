import CnLaw.Kernel.Syntax.Query.SourceQueries.EffectCases
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«080-PresidentialDomesticPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«067-StandingCommitteePowers»

/-! The action-to-decision correspondence is a cross-provision legal
interpretation, not duplicated presidential author syntax. Actual competence
routes and their conditions are read from the selected Articles 58, 62 and
67; observations must still establish every applicable prerequisite. -/
namespace CnLaw.Semantics.Constitution.PresidentialDomesticPowers
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.EffectVerification
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def legislativeAuthority? (edition : Edition) : Option (List SourceDecisionAuthority) := do
  let [source] := LegislativePower.article58.nativeSourcesAt edition | none
  let [frame] ← source.predicateFrames? | none
  guard (((frame.scopedModalities ++ frame.modalityBinding?.toList).map (·.value)).eraseDups == [.power] &&
    frame.predicate == some LegislativePower.legislation.exercise &&
    frame.membersAt? .obj == some [LegislativePower.legislation.legislative])
  let actors ← (frame.memberBindingsAt? .nsubj).bind (List.mapM SourceBinding.reference?)
  return actors.map fun actor => ⟨actor,source.reading.source,frame,[],[]⟩

/-- Read only the selected three provisions once. The two numbered
authority models are independently derived from their actual source tree. -/
def prepareDomesticDecision? (edition : Edition)
    (requestedAction : Option ObjectId := none) : Option PreparedDecisionReading := do
  let [source] := article80.nativeSourcesAt edition | none
  let want := fun action => requestedAction.all (· == action)
  let law := if want domestic.promulgation then legislativeAuthority? edition else none
  let congress := if want domestic.appointment || want domestic.war then
    StateInstitution.powers.modelAt edition else none
  let committee := if requestedAction.isNone || (requestedAction.any fun action =>
      [domestic.appointment,domestic.award,domestic.pardon,domestic.martial,
        domestic.emergency,domestic.war,domestic.mobilize].contains action) then
    StandingCommitteePowers.powers.modelAt edition else none
  let policy : DecisionSourcePolicy := {
    mode := fun branch =>
      if branch.frame.predicate == some domestic.appointment then .owned [.nmod] else .direct
    authorized := fun branch member => do
      let action ← branch.frame.predicate
      let target ← member.headBinding.bind (·.value)
      if action == domestic.promulgation then
        guard (target == domestic.legalDocument)
        law
      else if action == domestic.appointment then
        let first ← numberedDecisionAuthorities? (← congress)
          ``StateInstitution.powers.choosePremier [target]
        let second ← numberedDecisionAuthorities? (← congress)
          ``StateInstitution.powers.chooseCabinet [target]
        let standing ← numberedDecisionAuthorities? (← committee)
          ``StandingCommitteePowers.powers.chooseCabinetNomineeBinding [target]
        return first ++ second ++ standing
      else if action == domestic.award then
        let kind ← if target == domestic.awardTarget then some StandingCommitteePowers.powers.nationalMedalBinding
          else if target == domestic.honoraryTitle then some StandingCommitteePowers.powers.honoraryTitleBinding else none
        numberedDecisionAuthorities? (← committee) ``StandingCommitteePowers.powers.decideAwardsBinding [kind]
      else if action == domestic.pardon then
        guard (target == domestic.pardonOrder)
        numberedDecisionAuthorities? (← committee) ``StandingCommitteePowers.powers.decideSpecialPardonBinding
          [StandingCommitteePowers.powers.specialPardonBinding]
      else if action == domestic.martial then
        guard (target == domestic.martialOrder)
        numberedDecisionAuthorities? (← committee) ``StandingCommitteePowers.powers.decideEmergencyStatusBinding
          [StandingCommitteePowers.powers.martialLawBinding]
      else if action == domestic.emergency then
        guard (target == domestic.emergencyStatus)
        numberedDecisionAuthorities? (← committee) ``StandingCommitteePowers.powers.decideEmergencyStatusBinding
          [StandingCommitteePowers.powers.emergencyStatusBinding]
      else if action == domestic.war then
        guard (target == domestic.warState)
        let first ← numberedDecisionAuthorities? (← congress) ``StateInstitution.powers.decideWar
          [StateInstitution.powers.warAndPeaceBinding]
        let second ← numberedDecisionAuthorities? (← committee) ``StandingCommitteePowers.powers.decideStateOfWarBinding
          [StandingCommitteePowers.powers.stateOfWarBinding]
        return first ++ second
      else if action == domestic.mobilize then
        guard (target == domestic.mobilizationOrder)
        numberedDecisionAuthorities? (← committee) ``StandingCommitteePowers.powers.decideMobilizationBinding
          [StandingCommitteePowers.powers.nationalMobilization2Binding,StandingCommitteePowers.powers.partialMobilization2Binding]
      else none }
  source.prepareDecisionReading? policy (requestedAction := requestedAction)

end CnLaw.Semantics.Constitution.PresidentialDomesticPowers
