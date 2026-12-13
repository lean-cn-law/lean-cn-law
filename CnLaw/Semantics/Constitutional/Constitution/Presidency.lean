import CnLaw.Semantics.Constitutional.Constitution.Personnel
import CnLaw.Semantics.Constitutional.Constitution.StandingCommitteeTerm

/-! Constitution 79–84. Article 79's electoral qualifications and term rule
are distinct. Article 80 predicates exercise on the applicable body's decision. -/
namespace CnLaw.Semantics.Constitution.Presidency
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.ComparisonConditions

def minimumAge : Bound := ⟨.ge,45,.count,⟨"candidate","completed years of age"⟩⟩

def candidate (prcCitizen voteRight standRight : FactStatus) (age : Option Nat) :=
  FactStatus.all [prcCitizen,voteRight,standRight,
    (age.map (fun a => FactStatus.ofBool (minimumAge.holds a))).getD .undetermined]

/-- Only the ceiling explicitly stated in Art. 79(3) of these anchored texts.
Absence of a ceiling in this paragraph supplies no blanket eligibility finding. -/
inductive Edition where | enacted1982 | amended2004 | amended2018 deriving DecidableEq, Repr
def consecutiveCeiling : Edition → Option Nat
  | .enacted1982 | .amended2004 => some 2
  | .amended2018 => none

def satisfiesExpressCeiling (e : Edition) (terms : Nat) :=
  (consecutiveCeiling e).map (fun n => decide (terms ≤ n))

abbrev sameTerm := StandingCommitteeTerm.sameTerm

inductive Act where
  | promulgate | appointOrRemove (office : Personnel.Office) | awardHonor | issuePardon
  | announceEmergency | announceWarState | issueMobilization
  deriving DecidableEq, Repr

/-- The evidence function concerns a competent, applicable decision *for this
act*, including its target. Art. 80 identifies possible decision-making organs;
competence for a particular decision must be established under the relevant provision. -/
def exercise (office : Personnel.Office) (act : Act) (issuer : OrgId)
    (applicableDecision : OrgId → Act → FactStatus) : FactStatus :=
  let listed := match act with
    | .appointOrRemove o => [Personnel.Office.premier,.vicePremier,.stateCouncillor,
        .minister,.commissionDirector,.auditorGeneral,.secretaryGeneral].contains o
    | _ => true
  (FactStatus.ofBool (office == .president && listed && (issuer == npcOrgId || issuer == npcscOrgId))).and
    (applicableDecision issuer act)
inductive ForeignAct where
  | representState | conductStateAffairs | receiveEnvoy | dispatchEnvoy | recallEnvoy
  | ratifyTreaty | abrogateTreaty | ratifyAgreement | abrogateAgreement
  deriving DecidableEq, Repr

/-- Art. 81. Representative capacity, foreign counterparty and importance must
be assessed for the particular object; the decision must relate to this act. -/
def foreignPower (office : Personnel.Office) (act : ForeignAct)
    (committeeDecision plenipotentiary concludedWithForeignState important : FactStatus) :=
  (FactStatus.ofBool (office == .president)).and <| match act with
    | .representState | .conductStateAffairs | .receiveEnvoy => .established
    | .dispatchEnvoy | .recallEnvoy => committeeDecision.and plenipotentiary
    | .ratifyTreaty | .abrogateTreaty => committeeDecision.and concludedWithForeignState
    | .ratifyAgreement | .abrogateAgreement => FactStatus.all [committeeDecision,concludedWithForeignState,important]

/-- Art. 82 distinguishes assistance from exercise of specific entrusted powers. -/
def assistsPresident (helper recipient : Personnel.Office) := helper == .vicePresident && recipient == .president

def entrustedExercise (office entrustingOffice : Personnel.Office) (entrusted withinPartialScope : FactStatus) :=
  FactStatus.all [.ofBool (office == .vicePresident && entrustingOffice == .president), entrusted, withinPartialScope]

/-- Art. 83 ties continuity to taking office, following election by the next NPC. -/
def continuesUntilInauguration (successorElectedByNextNpcAndInOffice : FactStatus) :=
  successorElectedByNextNpcAndInOffice.not

inductive VacancyStep where | viceSucceeds | electVice | electBoth | chairActsTemporarily
  deriving DecidableEq, Repr

/-- Art. 84. The temporary chair is the NPC Standing Committee chair.
The final input concerns the supplementary election for the joint vacancy. -/
def vacancyStep (step : VacancyStep) (presidentVacant viceVacant electionPending : FactStatus) :=
  match step with
  | .viceSucceeds => presidentVacant.and viceVacant.not
  | .electVice => viceVacant.and presidentVacant.not
  | .electBoth => presidentVacant.and viceVacant
  | .chairActsTemporarily => FactStatus.all [presidentVacant,viceVacant,electionPending]

end CnLaw.Semantics.Constitution.Presidency
