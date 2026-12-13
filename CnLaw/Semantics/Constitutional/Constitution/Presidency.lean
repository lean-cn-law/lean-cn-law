import CnLaw.Semantics.Constitutional.Constitution.Personnel
import CnLaw.Semantics.Constitutional.Constitution.StandingCommitteeTerm

/-! Constitution 79–80. Article 79's electoral qualifications and term rule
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
end CnLaw.Semantics.Constitution.Presidency
