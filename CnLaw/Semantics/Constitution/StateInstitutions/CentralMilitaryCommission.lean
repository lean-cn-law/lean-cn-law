import CnLaw.Kernel.LawSource
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLists
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm

/-! 宪法第93、94条的机关定位、组成、任期及负责关系。1982、2004和2018年正文相同。 -/
namespace CnLaw.Semantics.Constitution.CentralMilitaryCommission
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 形式化模型 -/

def leadershipHolder : CommitteeLists.OversightTarget := .militaryCommission

inductive Seat where | chair | viceChair | member deriving DecidableEq
inductive NumberSpecified where | one | several deriving DecidableEq

def composition : List (Seat × NumberSpecified) :=
  [(.chair,.one),(.viceChair,.several),(.member,.several)]

def responsibleOffice : Personnel.Office := .militaryChair
abbrev sameTerm := StandingCommitteeTerm.sameTerm

/-- 第94条明列两个负责对象；本条未规定报告工作的义务，其他法源另查。 -/
def answerableTo (office : Personnel.Office) : List OrgId :=
  if office == responsibleOffice then [npcOrgId,npcscOrgId] else []
inductive Duty where | responsibility | reporting deriving DecidableEq

/-- 限定为第94条明文的义务类型。其他法源中的义务另行核对。 -/
def expressDuties (office : Personnel.Office) (recipient : OrgId) : List Duty :=
  if (answerableTo office).contains recipient then [.responsibility] else []

/-! ## 原文及模型期望 -/

def compositionBinding : CnLaw.LawSource.ScopeBinding (Seat × NumberSpecified) where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨93,0⟩,"2"⟩
  quotation := "中央军事委员会由下列人员组成："
  expected := composition

def responsibilityBinding : CnLaw.LawSource.ScopeBinding OrgId where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨94,0⟩,"1"⟩
  quotation := "中央军事委员会主席对全国人民代表大会和全国人民代表大会常务委员会负责。"
  expected := answerableTo responsibleOffice

/-! ## 模型回归 -/
example : expressDuties .militaryChair npcOrgId = [.responsibility] := by decide
example : expressDuties .premier npcOrgId = [] := by decide

end CnLaw.Semantics.Constitution.CentralMilitaryCommission
