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
  ] (namedProjections := [(.amended2018,"publicSecurityForceBinding")])

@[legal_model, legal_versioned_mapping publicSecurityForceVersions] def publicSecurityForceMapping : LegalModel.EnumerationMapping publicSecurityForceBinding :=
  { entries := [("民族自治地方的自治机关依照国家的军事制度和当地的实际需要，经国务院批准，可以组织本地方维护社会治安的公安部队",[autonomousPublicSecurityForceType])]
    termsPresent := by simp }

@[norm_projection] def publicSecurityForceHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels publicSecurityForceVersions.rules

@[norm_projection] def publicSecurityForceProjection : LegalModel.EnumerationProjection publicSecurityForceBinding :=
  { relation := .permission
    actor := "民族自治地方的自治机关"
    prerequisites := ["依照国家的军事制度和当地的实际需要","经国务院批准"]
    decode := fun text => do
      let target ← text.dropPrefix? "组织本地方维护社会治安的"
      publicSecurityForceMapping.decode ("民族自治地方的自治机关依照国家的军事制度和当地的实际需要，经国务院批准，可以组织本地方维护社会治安的" ++ target.toString) }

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

/-- 已核定自治县政府及国务院这一批准机关后，军事制度、当地需要、
本地方治安事项与批准事实仍须同时成立。对所有三态组合检查；
删除其中任一条件都会使本断言失败。 -/
example (military need publicOrder approved : FactStatus) :
    publicSecurityAuthorization .autonomousCounty localGovernmentType military need publicOrder
      (some stateCouncilOrgId) approved = FactStatus.all [military,need,publicOrder,approved] := by
  cases military <;> cases need <;> cases publicOrder <;> cases approved <;> decide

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
  ] (namedProjections := [(.amended2018,"languageUseBinding")])

/-- 穷尽执行职务、当地通用和自治条例允许三类证据，共二十七种组合。
本地通用与条例允许不能互相代替，前者确定而后者未知仍保持待定。
选取自治区人大这个已登记自治机关作主体；是否属于实际具体机关仍须核实。 -/
example : ∀ (duty common ordinance : FactStatus),
    languageUse .autonomousRegion localCongressType 1 duty common ordinance =
      FactStatus.all [duty,common,ordinance] := by
  intro duty common ordinance
  cases duty <;> cases common <;> cases ordinance <;> decide

/-- 一种与多种都可；零种不能满足“一种或者几种”，地域或机关超出法定范围
则本条不作许可结论。这里的未定不是对其他法律可能存在的许可作否定。 -/
example : languageUse .autonomousRegion localCongressType 2 .established .established .established = .established ∧
    languageUse .autonomousRegion localCongressType 0 .established .established .established = .negated ∧
    languageUse .province localCongressType 1 .established .established .established = .undetermined ∧
    languageUse .autonomousRegion localAuditType 1 .established .established .established = .undetermined := by decide

@[norm_projection] def languageUseHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels languageUseVersions.rules


/-- 将语言文字许可的适用前提分开登记。条例适用性不由当地通用事实推出。
本条真实 Norm 漏抽依自治条例的前提，故该前提仅有法源映射、没有通过的结构化投影。 -/
@[legal_model, legal_non_action] inductive LanguageUseRequirement where
  | executingDuty | locallyCommon | atLeastOne | applicableOrdinance
  deriving DecidableEq

@[legal_model] def languageUseStructuredRequirements : LegalModel (List LanguageUseRequirement) :=
  ⟨languageUseBinding.reading,[.executingDuty,.locallyCommon,.atLeastOne]⟩

@[legal_model] def languageUseStructuredMapping : LegalModel.EnumerationMapping languageUseStructuredRequirements :=
  { entries := [("在执行职务的时候",[.executingDuty]),
    ("使用当地通用的一种或者几种语言文字",[.locallyCommon,.atLeastOne])] }

@[norm_projection] def languageUseStructuredProjection : LegalModel.EnumerationProjection languageUseStructuredRequirements :=
  { relation := .permission,actor := "民族自治地方的自治机关",prerequisites := ["在执行职务的时候"]
    auditModelOmissions := true
    decode := fun text => do
      let phrase ← text.dropSuffix? "执行职务"
      let duty ← languageUseStructuredMapping.decode "在执行职务的时候"
      let languages ← languageUseStructuredMapping.decode phrase.toString
      return duty ++ languages }

@[legal_model] def languageUseOrdinanceRequirement : LegalModel (List LanguageUseRequirement) :=
  ⟨languageUseBinding.reading,[.applicableOrdinance]⟩

@[legal_model] def languageUseOrdinanceMapping : LegalModel.EnumerationMapping languageUseOrdinanceRequirement :=
  { entries := [("依照本民族自治地方自治条例的规定",[.applicableOrdinance])] }

/-- 自治机关的法定类别由第112条统一给出；本条语言许可不能外推到非自治机关。 -/
@[legal_model] def languageUseActors : LegalModel (List OrgType) :=
  ⟨{ (languageUseBinding.reading) with
      conclusion := "本条适用自治机关这一法定角色；第112条另给出各地域内的组成人大、政府类别。",
      scopeNote := "角色类别不冒充其组成人大或政府；实际是否属于该角色由法律模型另核。" },[autonomousOrganRoleType]⟩

@[legal_model] def languageUseActorsMapping : LegalModel.EnumerationMapping languageUseActors :=
  { entries := [("民族自治地方的自治机关",[autonomousOrganRoleType])] }

@[legal_model, legal_organization_use] def languageUseActorsRefs : OrganizationReferences languageUseActorsMapping :=
  ⟨fun org => some (.organizationType org)⟩

@[norm_projection] def languageUseActorsProjection : LegalModel.EnumerationProjection languageUseActors :=
  { relation := .permission,focus := .subject "使用当地通用的一种或者几种语言文字执行职务"
    prerequisites := ["在执行职务的时候"],decode := languageUseActorsMapping.decode }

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
  ] (namedProjections := [(.amended2018,"supportMeansBinding")])

@[legal_model, legal_versioned_mapping supportMeansVersions] def supportMeansMapping : LegalModel.EnumerationMapping supportMeansBinding :=
  { entries := [("国家从财政",[.finance]),("物资",[.materials]),("技术",[.technology]),("等方面帮助各少数民族加速发展经济建设和文化建设事业",[.otherBasis])] }

@[norm_projection] def supportMeansHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels supportMeansVersions.rules

@[norm_projection] def supportMeansProjection : LegalModel.EnumerationProjection supportMeansBinding :=
  { relation := .duty, actor := "国家", prerequisites := []
    decode := fun text => do
      let body ← text.dropPrefix? "从"
      let means ← body.toString.dropSuffix? "帮助各少数民族加速发展经济建设和文化建设事业"
      let listed ← means.toString.dropSuffix? "等方面"
      let result ← LegalModel.decodeCoveredClauses "、" (fun term => supportMeansMapping.decode (if term == "财政" then "国家从" ++ term else term)) listed.toString
      let residual ← supportMeansMapping.decode "等方面帮助各少数民族加速发展经济建设和文化建设事业"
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
  ] (namedProjections := [(.amended2018,"traineesBinding")])

@[legal_model, legal_versioned_mapping traineesVersions] def traineesMapping : LegalModel.EnumerationMapping traineesBinding :=
  { entries := [("国家帮助民族自治地方从当地民族中大量培养各级干部",[.cadre]),("各种专业人才",[.professional]),("和技术工人",[.skilledWorker])] }

@[norm_projection] def traineesHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels traineesVersions.rules

@[norm_projection] def traineesProjection : LegalModel.EnumerationProjection traineesBinding :=
  { relation := .duty, actor := "国家", prerequisites := []
    decode := fun text => do
      let roles ← text.dropPrefix? "帮助民族自治地方从当地民族中大量培养"
      LegalModel.decodeCoveredClauses "、" (fun term =>
        traineesMapping.decode (if term == "各级干部" then "国家帮助民族自治地方从当地民族中大量培养" ++ term
          else if term == "技术工人" then "和" ++ term else term)) (roles.toString.replace "和" "、")
    variants := [(fun t => t.replace "各种专业人才和" "",some false)], auditModelOmissions := true }

example : publicSecurityAuthorization .autonomousCounty localGovernmentType .established .established
      .established none .established = .undetermined ∧
    languageUse .autonomousCounty localGovernmentType 1 .established .established .undetermined = .undetermined ∧
    supportMeansScope .otherBasis none = .undetermined := by decide

end CnLaw.Semantics.Constitution.LocalOrgans.AutonomousPublicAdministration
