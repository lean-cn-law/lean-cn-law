import CnLaw.Semantics.Constitutional.Constitution.StandingCommitteeTerm
import CnLaw.Semantics.Constitutional.Constitution.CommitteeLists

/-! Constitution 68–71, as amended in 2004 and 2018. Evidence refers to the
specified proposal, inquiry, report or material, as appropriate. -/
namespace CnLaw.Semantics.Constitution.CommitteeWork
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority StandingCommitteeTerm

inductive OfficerTask where | preside | convene | assist deriving DecidableEq, Repr
def officerTask (o : Office) : OfficerTask → Bool
  | .preside | .convene => o == .chair
  | .assist => o == .viceChair || o == .secretaryGeneral

def chairMeetingOffices : List Office := [.chair,.viceChair,.secretaryGeneral]
def chairMeetingWork (important daily : FactStatus) := important.and daily

/-- Article 69's two duties run from the Standing Committee to the NPC. -/
inductive Accountability where | beResponsible | reportWork deriving DecidableEq, Repr
def owes (actor recipient : OrgId) (_ : Accountability) :=
  actor == npcscOrgId && recipient == npcOrgId

inductive Specialty where
  | ethnic | law | constitutionAndLaw | finance | educationScienceCultureHealth | foreignAffairs | overseasChinese | other
  deriving DecidableEq, Repr
def establish (edition : CommitteeLists.Edition) (actor : OrgId) (s : Specialty)
    (needed : FactStatus) : FactStatus :=
  if actor != npcOrgId then .negated else
  match s with
  | .other => needed
  | .law => .ofBool (edition == .amended2004)
  | .constitutionAndLaw => .ofBool (edition == .amended2018)
  | _ => .established

def recessLeadership (leader : OrgId) (recess : FactStatus) :=
  (FactStatus.ofBool (leader == npcscOrgId)).and recess

inductive ProposalTask where | research | deliberate | draft deriving DecidableEq, Repr
/-- underLeadership concerns the regime of NPC and Standing Committee leadership
in Art. 70. No requirement for two separate signatures is inferred. -/
def committeeProposalTask (_ : ProposalTask) (related underLeadership : FactStatus) :=
  related.and underLeadership

def mayOrganizeInquiry (actor : OrgId) (deemsNecessary specificQuestion : FactStatus) :=
  FactStatus.all [.ofBool (actor == npcOrgId || actor == npcscOrgId), deemsNecessary, specificQuestion]

def inquiryResolution (actor : OrgId) (onThisCommissionReport corresponding : FactStatus) :=
  FactStatus.all [.ofBool (actor == npcOrgId || actor == npcscOrgId), onThisCommissionReport, corresponding]

inductive Supplier where | stateOrgan | socialGroup | citizen | other deriving DecidableEq, Repr
def owesMaterial (supplier : Supplier) (investigating related necessary forThisCommission : FactStatus) :=
  FactStatus.all [.ofBool (supplier != .other), investigating, related, necessary, forThisCommission]
end CnLaw.Semantics.Constitution.CommitteeWork
