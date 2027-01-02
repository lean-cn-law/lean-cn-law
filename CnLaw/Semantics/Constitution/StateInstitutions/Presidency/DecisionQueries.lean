import CnLaw.Kernel.Syntax.Tree.Decision
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«058-LegislativePower»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«067-StandingCommitteePowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«079-PresidentialElection»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«080-PresidentialDomesticPowers»
import CnLaw.Kernel.Syntax.Tree.Corpus
import CnLaw.Generated.Corpus.Constitution
import CnLaw.Kernel.Syntax.Tree.Audit
import CnLaw.Kernel.Syntax.Tree.Operations
import CnLaw.Kernel.Syntax.Tree.Powers
import CnLaw.Kernel.Syntax.Tree.Threshold

namespace CnLaw.Semantics.Constitution.PresidentialDomesticPowers
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open GeneralPrinciple RuleOfLaw CongressStatus LegislativePower StateInstitution StandingCommitteePowers PresidentialElection
private def inputs := [article1,article2,article5,article57,article58,article62,article67,article79,article80]

/-- A selected act and the distinct legal routes for its actual targets. -/
structure DomesticDecision (db : Registry Edition) where
  private mk ::
  source : Selected db (article80.key `domestic)
  branches : List (DecisionBranch source)

private def offices : List (Lean.Name × Lean.Name × Option Lean.Name) := [
  (`domestic.premierPost,`powers.premierBinding,none),
  (`domestic.vicePremierPost,`powers.vicePremierBinding,none),
  (`domestic.stateCouncillorPost,`powers.stateCouncillorBinding,none),
  (`domestic.ministerPost,`powers.ministerBinding,some `powers.ministerOffice),
  (`domestic.commissionDirectorPost,`powers.commissionDirectorBinding,some `powers.commissionDirectorOffice),
  (`domestic.auditorGeneralPost,`powers.auditorGeneralBinding,some `powers.auditorGeneralOffice),
  (`domestic.secretaryGeneralPost,`powers.secretaryGeneralBinding,some `powers.secretaryGeneralOffice)]

private def sameOffice {db : Registry Edition} {k : ProvisionId}
    (s : Selected db k) (target : ObjectId) (name : Lean.Name) : Except Failure Unit := do
  unless (← (← query s name).cursor.objectId) == target do throw .wrongSource

private def appointments {db : Registry Edition} {k : ProvisionId}
    (s : Selected db k) (p : Predication s) (b : DecisionBasis s) :
    Except Failure (List (DecisionBranch s)) := do
  let full ← db.atEdition (article62.key `powers) s.edition
  let standing ← db.atEdition (article67.key `powers) s.edition
  let f := (← query full `powers.items).cursor
  let c := (← query standing `powers.items).cursor
  let targets ← p.targets
  unless targets.length == offices.length do throw .wrongSource
  (targets.zip offices).mapM fun (t,localName,main,also) => do
    let head ← t.member.nominalHead
    unless head.id == (← query s localName).id do throw .wrongSource
    let role ← head.objectId
    sameOffice full role main
    let action := if main == `powers.premierBinding then `powers.choosePremier else `powers.chooseCabinet
    let first ← f.numberedGrant action [main]
    let mut grants := [first]
    if let some secondary := also then
      sameOffice standing role secondary
      grants := grants ++ [← c.numberedGrant `powers.chooseCabinetNomineeBinding [secondary]]
    b.bindTarget t true grants

private def committeeRoute (action : Lean.Name) :
    Option (Lean.Name × List (Lean.Name × List Lean.Name)) :=
  match action with
  | `domestic.award => some (`powers.decideAwardsBinding,
      [(`domestic.awardTarget,[`powers.nationalMedalBinding]),
       (`domestic.honoraryTitle,[`powers.honoraryTitleBinding])])
  | `domestic.pardon => some (`powers.decideSpecialPardonBinding,
      [(`domestic.pardonOrder,[`powers.specialPardonBinding])])
  | `domestic.martial => some (`powers.decideEmergencyStatusBinding,
      [(`domestic.martialOrder,[`powers.martialLawBinding])])
  | `domestic.emergency => some (`powers.decideEmergencyStatusBinding,
      [(`domestic.emergencyStatus,[`powers.entryIntoEmergencyBinding,`powers.emergencyStatusBinding])])
  | `domestic.war => some (`powers.decideStateOfWarBinding,
      [(`domestic.warState,[`powers.stateOfWarBinding])])
  | `domestic.mobilize => some (`powers.decideMobilizationBinding,
      [(`domestic.mobilizationOrder,[`powers.nationalMobilization2Binding,`powers.partialMobilization2Binding])])
  | _ => none

/-- Resolve only the provisions required by the requested decision.
The correspondence across provisions is an interpretation. Competence
and the occurrence of a decision remain independent evidence. -/
def domesticDecision (db : Registry Edition) (edition : Edition) (action : Lean.Name) :
    Except Failure (DomesticDecision db) := do
  let s ← db.atEdition (article80.key `domestic) edition
  let verb := (← query s action).cursor
  let p ← if action == `domestic.emergency then
      verb.reportedContent (← query s `domestic.enterStatus).cursor
    else verb.predication
  let b ← p.decisionBasis
  if action == `domestic.appointment then return ⟨s,← appointments s p b⟩
  let targets ← p.targets
  if action == `domestic.promulgation then
    let [t] := targets | throw .conflict
    unless t.member.id == (← query s `domestic.legalDocument).id do throw .wrongSource
    let l ← db.atEdition (article58.key `legislation) edition
    let f ← (← query l `legislation.exercise).cursor.predication
    unless (← f.object.nominalHead).id == (← query l `legislation.legislative).id do throw .wrongSource
    return ⟨s,[← b.bindTarget t false (← f.decisionGrants)]⟩
  let some (grant,links) := committeeRoute action | throw .missingField
  let standing ← db.atEdition (article67.key `powers) edition
  let c := (← query standing `powers.items).cursor
  unless targets.length == links.length do throw .wrongSource
  let branches ← (targets.zip links).mapM fun (t,name,required) => do
    unless (← t.member.nominalHead).id == (← query s name).id do throw .wrongSource
    let g ← c.numberedGrant grant required
    if action == `domestic.war then
      let full ← db.atEdition (article62.key `powers) edition
      let f := (← query full `powers.items).cursor
      return ← b.bindTarget t false [← f.numberedGrant `powers.decideWar [`powers.warAndPeaceBinding], g]
    b.bindTarget t false [g]
  return ⟨s,branches⟩

def decisionRegistry := (CnLaw.Syntax.Static.Corpus.registryFor CnLaw.Generated.Corpus.Constitution.archive CnLaw.Semantics.Constitution.articlePreparedWindows.referenceFor?) inputs
end CnLaw.Semantics.Constitution.PresidentialDomesticPowers
