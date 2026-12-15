import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Personnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm
import CnLaw.Semantics.Shared.HeadResponsibility

/-!
# 地方各级人民政府性质、行政首长负责制与届期（第105、106条）

政府是本级权力机关的执行机关，同时是地方国家行政机关；两种性质不能
相互替代。负责制明确正职范围，不意味着副职或任一具体人员取得全部权限。
地方政府届期同本级人大届期相同，实际本级关系及届期另须事实证据。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans.GovernmentStatus

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Semantics.Constitution.LocalOrgans.Personnel

@[legal_model, legal_non_action] inductive Status where
  | executiveOfLocalCongress | localAdministration
  deriving DecidableEq, Repr

@[legal_model] def governmentStatus : LegalModel (List Status) :=
  ⟨localGovernmentClass.reading,[.executiveOfLocalCongress,.localAdministration]⟩

@[legal_model] def governmentStatusMapping : LegalModel.EnumerationMapping governmentStatus :=
  { entries := [("是地方各级国家权力机关的执行机关",[.executiveOfLocalCongress]),
    ("是地方各级国家行政机关",[.localAdministration])] }

@[norm_projection] def governmentStatusProjection : LegalModel.EnumerationProjection governmentStatus :=
  { relation := .composition, actor := "地方各级人民政府"
    prerequisites := [], decode := LegalModel.decodeCoveredClauses "，" governmentStatusMapping.decode,
    auditModelOmissions := true }

/-- 执行关系须具体核对本级人大，不把地方政府当作国家权力机关。 -/
@[legal_model] def executiveRelation (government congress : OrgType) (sameLevel : FactStatus) : FactStatus :=
  if government == localGovernmentType && congress == localCongressType then sameLevel else .undetermined

@[legal_model] def executiveRelationBinding : LegalModel (OrgType → OrgType → FactStatus → FactStatus) :=
  ⟨governmentStatus.reading,executiveRelation⟩

/-! ## 第105条第二款：六类行政首长负责制 -/

/-- 负责制仅明列省、市、县、区、乡、镇的行政首长；
不将此前任免条款中的副职名单直接作为负责制名单。 -/
@[legal_model] def responsibleOffices : LegalModel (List GovernmentOffice) :=
  ⟨{ source := constitutionFamily.source .amended2018 105 "2"
      "地方各级人民政府实行省长、市长、县长、区长、乡长、镇长负责制。"
     methods := [.literal,.systematic]
     conclusion := "地方各级政府实行六类正职行政首长负责制。"
     scopeNote := "只核明列职务；实际法定权限须另行核对。" },
   [.governor,.mayor,.countyHead,.districtHead,.townshipHead,.townHead]⟩

@[legal_model] def responsibleOfficesMapping : LegalModel.EnumerationMapping responsibleOffices :=
  { entries := [("省长",[.governor]),("市长",[.mayor]),("县长",[.countyHead]),
    ("区长",[.districtHead]),("乡长",[.townshipHead]),("镇长",[.townHead])] }

/-- 原文外围制度语法不是职位名称；必须先完整匹配，再解码名称槽位。
本解析函数不把匹配到文字等同于现实制度已经履行。 -/
@[legal_auxiliary "第105条名称槽位解析，制度关系与行为另有法源模型"]
def responsibleOfficeWords (text : String) : Option (List GovernmentOffice) := do
  let prefixed ← text.dropPrefix? "实行"
  let offices ← prefixed.toString.dropSuffix? "负责制"
  LegalModel.decodeCoveredClauses "、" responsibleOfficesMapping.decode offices.toString

@[norm_projection] def responsibleOfficesProjection : LegalModel.EnumerationProjection responsibleOffices :=
  { relation := .other, actor := "地方各级人民政府", prerequisites := []
    decode := responsibleOfficeWords,auditModelOmissions := true }

/-- 本款指定首长负责的机关类别与正职范围，复用通用关系结构。
不以此代替组织法的决策程序、具体职权或个人法律责任，也不认定实际任职。 -/
@[legal_model] def responsibilityPolicy :
    LegalModel (CnLaw.Semantics.Shared.HeadResponsibility.Policy OrgType GovernmentOffice) :=
  ⟨{ responsibleOffices.reading with
      conclusion := "地方各级政府实行本款明列正职的首长负责制度；制度指定关系与职位名单分开。"
      assumptions := ["本模型仅表达本款指定关系，不完整定义组织法中的首长负责制度。"]
      externalFacts := ["具体职务是否属于同一地方政府；实际任职与制度履行。"] },
    ⟨localGovernmentType,responsibleOffices.expected⟩⟩

@[legal_model] def responsibilityApplies (body : OrgType) (office : GovernmentOffice)
    (belongsToBody : FactStatus) : FactStatus :=
  CnLaw.Semantics.Shared.HeadResponsibility.applies responsibilityPolicy.expected body office belongsToBody

@[legal_model] def responsibilityAppliesBinding :
    LegalModel (OrgType → GovernmentOffice → FactStatus → FactStatus) :=
  ⟨responsibilityPolicy.reading,responsibilityApplies⟩

/-- “实行”是本款制度要求中的行为，不是省长名称的一部分。 -/
@[legal_model] def responsibilityAction : LegalModel
    (List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  ⟨responsibilityPolicy.reading,[.implement]⟩

@[legal_model] def responsibilityActionMapping : LegalModel.EnumerationMapping responsibilityAction :=
  { entries := [("实行",[.implement])] }

@[norm_projection] def responsibilityActionProjection : LegalModel.EnumerationProjection responsibilityAction :=
  { relation := .other,actor := "地方各级人民政府",prerequisites := []
    decode := fun text => do
      let _ ← responsibleOfficeWords text
      responsibilityActionMapping.decode "实行" }

/-- 制度词对应有具体机关及职务范围的关系，不映为一个没有内容的名称标签。 -/
@[legal_model] def responsibilityInstitution : LegalModel
    (List (CnLaw.Semantics.Shared.HeadResponsibility.Policy OrgType GovernmentOffice)) :=
  ⟨responsibilityPolicy.reading,[responsibilityPolicy.expected]⟩

@[legal_model] def responsibilityInstitutionMapping : LegalModel.EnumerationMapping responsibilityInstitution :=
  { entries := [("负责制",[responsibilityPolicy.expected])] }

@[norm_projection] def responsibilityInstitutionProjection : LegalModel.EnumerationProjection responsibilityInstitution :=
  { relation := .other,actor := "地方各级人民政府",prerequisites := []
    decode := fun text => do
      let offices ← responsibleOfficeWords text
      guard (decide (offices.Perm responsibilityPolicy.expected.principals))
      responsibilityInstitutionMapping.decode "负责制"
    variants := [(fun text => text.replace "负责制" "报告制度",none)] }

/-- 对本款每个指定首长均保留归属事实；未知不因职位名称正确而被补成肯定。 -/
example (office : GovernmentOffice) (belongs : FactStatus)
    (listed : office ∈ responsibleOffices.expected) :
    responsibilityApplies localGovernmentType office belongs = belongs := by
  exact CnLaw.Semantics.Shared.HeadResponsibility.listed_preserves_evidence _ _ _ listed

@[legal_model] def responsibilityActor : LegalModel (List OrgType) :=
  ⟨responsibleOffices.reading,[localGovernmentType]⟩

@[legal_model] def responsibilityActorMapping : LegalModel.EnumerationMapping responsibilityActor :=
  { entries := [("地方各级人民政府",[localGovernmentType])] }

@[legal_model, legal_organization_use] def responsibilityActorRefs :
    OrganizationReferences responsibilityActorMapping := ⟨fun kind => some (.organizationType kind)⟩

@[norm_projection] def responsibilityActorProjection : LegalModel.EnumerationProjection responsibilityActor :=
  { relation := .other
    focus := .subject "实行省长、市长、县长、区长、乡长、镇长负责制"
    prerequisites := [], decode := responsibilityActorMapping.decode }

/-! ## 第106条：本级人大届期一致 -/

/-- 该关系同时记录两类机关与本级限定；不是固定五年数值，
人大届期由适用版本下其他条文确定。 -/
@[legal_model, legal_non_action] inductive TermCorrespondence where
  | sameLevelCongress deriving DecidableEq, Repr

@[legal_model] def termCorrespondence : LegalModel (List TermCorrespondence) :=
  ⟨{ source := constitutionFamily.source .amended2018 106 "1"
      "地方各级人民政府每届任期同本级人民代表大会每届任期相同。"
     methods := [.literal,.systematic]
     conclusion := "地方各级政府每届任期与本级人大届期相同。"
     scopeNote := "本款不是对所有版本统一指定某个固定数字；本级关系与届期须另核。" },
    [.sameLevelCongress]⟩

@[legal_model] def termCorrespondenceMapping : LegalModel.EnumerationMapping termCorrespondence :=
  { entries := [("每届任期同本级人民代表大会每届任期相同",[.sameLevelCongress])] }

@[norm_projection] def termCorrespondenceProjection : LegalModel.EnumerationProjection termCorrespondence :=
  { relation := .other, actor := "地方各级人民政府"
    prerequisites := [], decode := termCorrespondenceMapping.decode }

@[legal_model] def termActor : LegalModel (List OrgType) :=
  ⟨termCorrespondence.reading,[localGovernmentType]⟩

@[legal_model] def termActorMapping : LegalModel.EnumerationMapping termActor :=
  { entries := [("地方各级人民政府",[localGovernmentType])] }

@[legal_model, legal_organization_use] def termActorRefs :
    OrganizationReferences termActorMapping := ⟨fun kind => some (.organizationType kind)⟩

@[norm_projection] def termActorProjection : LegalModel.EnumerationProjection termActor :=
  { relation := .other
    focus := .subject "每届任期同本级人民代表大会每届任期相同"
    prerequisites := [], decode := termActorMapping.decode }

@[legal_model] def termMatches (actor : OrgType) (sameLevel : FactStatus)
    (governmentTerm congressTerm : Nat) : FactStatus :=
  if actor == localGovernmentType && sameLevel == .established then
    FactStatus.ofBool (CnLaw.Semantics.Constitution.StandingCommitteeTerm.sameTerm governmentTerm congressTerm)
  else .undetermined

@[legal_model] def termMatchesBinding : LegalModel (OrgType → FactStatus → Nat → Nat → FactStatus) :=
  ⟨termCorrespondence.reading,termMatches⟩

example : termMatches localGovernmentType .established 5 5 = .established ∧
    termMatches localGovernmentType .undetermined 5 5 = .undetermined := by decide

end CnLaw.Semantics.Constitution.LocalOrgans.GovernmentStatus
