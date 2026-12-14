import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.AutonomousEconomyCulture
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Shared.OpenEnumeration

/-!
# 民族自治地方的组织、语言文字与扶助义务（第120—122条）

只形式化宪法上的组织权限和边界，不认定任何现实部队已经设立或具有
具体执法权限。执行职务的语言文字须依适用自治条例；国家扶助的方面为
开放列举，不凭「等」自动确认任意具体扶助措施。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans.AutonomousPublicAdministration

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Semantics.OrganizationAuthority

/-! ## 第120条：附条件的组织权限 -/

/-- 本条所称公安部队是独立的宪法组织类别指称，不能直接认作所有行政公安机关。 -/
@[legal_model] def autonomousPublicSecurityForceType : OrgType :=
  ⟨"prc.autonomous_area.public_security_force"⟩

@[legal_model] def publicSecurityForceClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 120 "1"
      "民族自治地方的自治机关依照国家的军事制度和当地的实际需要，经国务院批准，可以组织本地方维护社会治安的公安部队。"
     methods := [.literal,.systematic]
     conclusion := "本条公安部队限本地方维护社会治安的组织类别。"
     scopeNote := "不能推断实际设立、军队身份或个案执法权限。" },autonomousPublicSecurityForceType⟩

@[legal_model, legal_organization] def publicSecurityForceNames : IdentityNames publicSecurityForceClass :=
  ⟨["公安部队"],by decide,by decide,by decide,false,[]⟩

@[legal_versioned_model] def publicSecurityForceVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) =>
    ([autonomousPublicSecurityForceType] : List OrgType)) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 120 "1"
      publicSecurityForceClass.quotation (fun source => {publicSecurityForceClass.reading with source := source}) ()
  ] (projectionNames := ["","","","","","publicSecurityForceBinding"])

@[legal_model] def publicSecurityForceMapping : LegalModel.EnumerationMapping publicSecurityForceBinding :=
  ⟨[("公安部队",[autonomousPublicSecurityForceType])],by decide,by decide,by decide,by decide⟩

@[legal_model] def historicalForceMapping0 : LegalModel.EnumerationMapping publicSecurityForceVersions.case0 :=
  LegalModel.EnumerationMapping.rebind publicSecurityForceMapping rfl

@[legal_model] def historicalForceMapping1 : LegalModel.EnumerationMapping publicSecurityForceVersions.case1 :=
  LegalModel.EnumerationMapping.rebind publicSecurityForceMapping rfl

@[legal_model] def historicalForceMapping2 : LegalModel.EnumerationMapping publicSecurityForceVersions.case2 :=
  LegalModel.EnumerationMapping.rebind publicSecurityForceMapping rfl

@[legal_model] def historicalForceMapping3 : LegalModel.EnumerationMapping publicSecurityForceVersions.case3 :=
  LegalModel.EnumerationMapping.rebind publicSecurityForceMapping rfl

@[legal_model] def historicalForceMapping4 : LegalModel.EnumerationMapping publicSecurityForceVersions.case4 :=
  LegalModel.EnumerationMapping.rebind publicSecurityForceMapping rfl

@[norm_projection] def publicSecurityForceHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels publicSecurityForceVersions.rules

@[norm_projection] def publicSecurityForceProjection : LegalModel.EnumerationProjection publicSecurityForceBinding :=
  { relation := .permission, paragraphRelations := [.permission]
    actor := "民族自治地方的自治机关"
    prerequisites := ["依照国家的军事制度和当地的实际需要","经国务院批准"]
    decode := fun text => do
      let target ← text.dropPrefix? "组织本地方维护社会治安的"
      publicSecurityForceMapping.decode target.toString }

@[legal_model] def publicSecurityAuthorization (area : Unit) (actor : OrgType)
    (militarySystem localNeed localPublicOrder : FactStatus) (approver : Option OrgId)
    (approval : FactStatus) : FactStatus :=
  if (autonomousOrganTypes area).contains actor then
    FactStatus.all [militarySystem,localNeed,localPublicOrder,
      approver.map (fun id => FactStatus.ofBool (id == stateCouncilOrgId)) |>.getD .undetermined,approval]
  else .undetermined

@[legal_model] def publicSecurityAuthorizationBinding :
    LegalModel (Unit → OrgType → FactStatus → FactStatus → FactStatus → Option OrgId → FactStatus → FactStatus) :=
  ⟨publicSecurityForceBinding.reading,publicSecurityAuthorization⟩

/-! ## 第121条：语言文字的适用条件 -/

/-- 一种或几种语言文字均可，是否当地通用、是否依法执行职务及是否有
适用自治条例须分别确认。数量非零不自动证明可合法使用。 -/
@[legal_model] def languageUse (area : Unit) (actor : OrgType) (quantity : Nat)
    (executingDuty locallyCommon ordinancePermits : FactStatus) : FactStatus :=
  if (autonomousOrganTypes area).contains actor then
    FactStatus.all [.ofBool (quantity > 0), executingDuty,locallyCommon,ordinancePermits]
  else .undetermined

@[legal_versioned_model] def languageUseVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) => languageUse) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 121 "1"
      "民族自治地方的自治机关在执行职务的时候，依照本民族自治地方自治条例的规定，使用当地通用的一种或者几种语言文字。"
      (fun source => { source := source, methods := [.literal,.systematic]
                       conclusion := "执行职务时依本民族自治地方自治条例使用当地通用的一种或几种语言文字。"
                       scopeNote := "不能仅凭一种语言当地通用推出条例授权；现行抽取结构的条件字段未单列自治条例。" }) ()
  ] (projectionNames := ["","","","","","languageUseBinding"])

@[norm_projection] def languageUseHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels languageUseVersions.rules

/-! ## 第122条：国家扶助的开放列举与人才培养 -/

@[legal_model, legal_non_action] inductive SupportMeans where
  | finance | materials | technology | otherBasis deriving DecidableEq, Repr

@[legal_versioned_model] def supportMeansVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) =>
    ([SupportMeans.finance,.materials,.technology,.otherBasis] : List SupportMeans)) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 122 "1"
      "国家从财政、物资、技术等方面帮助各少数民族加速发展经济建设和文化建设事业。"
      (fun source => { source := source, methods := [.literal]
                       conclusion := "财物技术是明列扶助方面，等方面保留开放范围。"
                       scopeNote := "其他具体扶助措施须有适用依据；非本条自定金额或期限。" }) ()
  ] (projectionNames := ["","","","","","supportMeansBinding"])

@[legal_model] def supportMeansMapping : LegalModel.EnumerationMapping supportMeansBinding :=
  ⟨[("财政",[.finance]),("物资",[.materials]),("技术",[.technology]),("等方面",[.otherBasis])],
    by decide,by decide,by decide,by decide⟩

@[legal_model] def historicalSupportMapping0 : LegalModel.EnumerationMapping supportMeansVersions.case0 :=
  LegalModel.EnumerationMapping.rebind supportMeansMapping rfl

@[legal_model] def historicalSupportMapping1 : LegalModel.EnumerationMapping supportMeansVersions.case1 :=
  LegalModel.EnumerationMapping.rebind supportMeansMapping rfl

@[legal_model] def historicalSupportMapping2 : LegalModel.EnumerationMapping supportMeansVersions.case2 :=
  LegalModel.EnumerationMapping.rebind supportMeansMapping rfl

@[legal_model] def historicalSupportMapping3 : LegalModel.EnumerationMapping supportMeansVersions.case3 :=
  LegalModel.EnumerationMapping.rebind supportMeansMapping rfl

@[legal_model] def historicalSupportMapping4 : LegalModel.EnumerationMapping supportMeansVersions.case4 :=
  LegalModel.EnumerationMapping.rebind supportMeansMapping rfl

@[norm_projection] def supportMeansHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels supportMeansVersions.rules

@[norm_projection] def supportMeansProjection : LegalModel.EnumerationProjection supportMeansBinding :=
  { relation := .duty, paragraphRelations := [.duty], actor := "国家", prerequisites := []
    decode := fun text => do
      let body ← text.dropPrefix? "从"
      let means ← body.toString.dropSuffix? "帮助各少数民族加速发展经济建设和文化建设事业"
      let listed ← means.toString.dropSuffix? "等方面"
      let result ← LegalModel.decodeCoveredClauses "、" supportMeansMapping.decode listed.toString
      let residual ← supportMeansMapping.decode "等方面"
      return result ++ residual
    variants := [(fun t => t.replace "物资、" "",some false),
                 (fun t => t.replace "财政、物资" "物资、财政",some true),
                 (fun t => t.replace "等方面" "方面",none)]
    auditModelOmissions := true }

/-- 开放标记本身不是对任意具体事项的授权证据。 -/
@[legal_model] def supportMeansScope (means : SupportMeans) (additionalBasis : Option FactStatus) : FactStatus :=
  let residual : CnLaw.Semantics.ComparisonConditions.Residual _root_.Unit :=
    .explicit (fun _ => additionalBasis.getD .undetermined)
  residual.assess (.ofBool (means != .otherBasis)) ()

@[legal_model] def supportMeansScopeBinding : LegalModel (SupportMeans → Option FactStatus → FactStatus) :=
  ⟨supportMeansBinding.reading,supportMeansScope⟩

@[legal_model, legal_non_action] inductive Trainee where
  | cadre | professional | skilledWorker deriving DecidableEq, Repr

@[legal_versioned_model] def traineesVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) =>
    ([Trainee.cadre,.professional,.skilledWorker] : List Trainee)) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 122 "2"
      "国家帮助民族自治地方从当地民族中大量培养各级干部、各种专业人才和技术工人。"
      (fun source => { source := source, methods := [.literal]
                       conclusion := "国家帮助民族自治地方培养当地民族干部、专业人才与技术工人。"
                       scopeNote := "大量为待依法确定的数量要求，不直接指定人数。" }) ()
  ] (projectionNames := ["","","","","","traineesBinding"])

@[legal_model] def traineesMapping : LegalModel.EnumerationMapping traineesBinding :=
  ⟨[("各级干部",[.cadre]),("各种专业人才",[.professional]),("技术工人",[.skilledWorker])],
    by decide,by decide,by decide,by decide⟩

@[legal_model] def historicalTraineesMapping0 : LegalModel.EnumerationMapping traineesVersions.case0 :=
  LegalModel.EnumerationMapping.rebind traineesMapping rfl

@[legal_model] def historicalTraineesMapping1 : LegalModel.EnumerationMapping traineesVersions.case1 :=
  LegalModel.EnumerationMapping.rebind traineesMapping rfl

@[legal_model] def historicalTraineesMapping2 : LegalModel.EnumerationMapping traineesVersions.case2 :=
  LegalModel.EnumerationMapping.rebind traineesMapping rfl

@[legal_model] def historicalTraineesMapping3 : LegalModel.EnumerationMapping traineesVersions.case3 :=
  LegalModel.EnumerationMapping.rebind traineesMapping rfl

@[legal_model] def historicalTraineesMapping4 : LegalModel.EnumerationMapping traineesVersions.case4 :=
  LegalModel.EnumerationMapping.rebind traineesMapping rfl

@[norm_projection] def traineesHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels traineesVersions.rules

@[norm_projection] def traineesProjection : LegalModel.EnumerationProjection traineesBinding :=
  { relation := .duty, paragraphRelations := [.duty], actor := "国家", prerequisites := []
    decode := fun text => do
      let roles ← text.dropPrefix? "帮助民族自治地方从当地民族中大量培养"
      LegalModel.decodeCoveredClauses "、" traineesMapping.decode (roles.toString.replace "和" "、")
    variants := [(fun t => t.replace "各种专业人才和" "",some false)], auditModelOmissions := true }

example : publicSecurityAuthorization .autonomousCounty localGovernmentType .established .established
      .established none .established = .undetermined ∧
    languageUse .autonomousCounty localGovernmentType 1 .established .established .undetermined = .undetermined ∧
    supportMeansScope .otherBasis none = .undetermined := by decide

end CnLaw.Semantics.Constitution.LocalOrgans.AutonomousPublicAdministration
