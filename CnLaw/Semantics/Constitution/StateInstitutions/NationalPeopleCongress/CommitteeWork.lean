import CnLaw.Kernel.LawSource
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLists

/-! 2004及2018年宪法第68至71条，各项证据分别对应特定议案、调查、报告或材料。 -/
namespace CnLaw.Semantics.Constitution.CommitteeWork
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority StandingCommitteeTerm

/-! ## 形式化模型 -/

inductive OfficerTask where | preside | convene | assist deriving DecidableEq, Repr
def officerTask (o : Office) : OfficerTask → Bool
  | .preside | .convene => o == .chair
  | .assist => o == .viceChair || o == .secretaryGeneral

def chairMeetingOffices : List Office := [.chair,.viceChair,.secretaryGeneral]
def chairMeetingWork (important daily : FactStatus) := important.and daily

/-- 第69条规定常委会向全国人大负责并报告工作，两项义务的相对机关相同。 -/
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
/-- underLeadership 表示第70条所定全国人大及其常委会的领导关系，不能据此推定需要两份签署。 -/
def committeeProposalTask (_ : ProposalTask) (related underLeadership : FactStatus) :=
  related.and underLeadership

def mayOrganizeInquiry (actor : OrgId) (deemsNecessary specificQuestion : FactStatus) :=
  FactStatus.all [.ofBool (actor == npcOrgId || actor == npcscOrgId), deemsNecessary, specificQuestion]

def inquiryResolution (actor : OrgId) (onThisCommissionReport corresponding : FactStatus) :=
  FactStatus.all [.ofBool (actor == npcOrgId || actor == npcscOrgId), onThisCommissionReport, corresponding]

inductive Supplier where | stateOrgan | socialGroup | citizen | other deriving DecidableEq, Repr
def owesMaterial (supplier : Supplier) (investigating related necessary forThisCommission : FactStatus) :=
  FactStatus.all [.ofBool (supplier != .other), investigating, related, necessary, forThisCommission]

/-! ## 原文及模型期望 -/

def chairMeetingBinding : CnLaw.LawSource.ScopeBinding (Office) where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨68,0⟩,"2"⟩
  quotation := "委员长、副委员长、秘书长组成委员长会议，处理全国人民代表大会常务委员会的重要日常工作。"
  expected := chairMeetingOffices

end CnLaw.Semantics.Constitution.CommitteeWork
