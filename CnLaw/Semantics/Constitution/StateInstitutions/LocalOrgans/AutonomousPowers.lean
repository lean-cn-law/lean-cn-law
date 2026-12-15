import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.AutonomousRepresentation

/-!
# 民族自治地方自治机关的职权依据（第115条，1982—2018年）
本条连接地方国家机关原有职权、依其他法律授予的自治权及地方执行国家规范。
三项并非互相替代。仅认定自治机关身份，不足以证明具体事项已经取得自治权。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans.AutonomousPowers

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.LocalOrgans

/-- 本条三类职权依据或职责范围。执行法律政策不等于获得制定或变更该法律的权限。 -/
@[legal_model, legal_action] inductive Function where
  | ordinaryLocalPowers | statutoryAutonomy | localImplementation
  deriving DecidableEq, Repr

@[legal_versioned_model] def functionsVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) =>
    ([Function.ordinaryLocalPowers,.statutoryAutonomy,.localImplementation] : List Function)) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 115 "1"
      "自治区、自治州、自治县的自治机关行使宪法第三章第五节规定的地方国家机关的职权，同时依照宪法、民族区域自治法和其他法律规定的权限行使自治权，根据本地方实际情况贯彻执行国家的法律、政策。"
      (fun source => { source := source, methods := [.literal,.systematic]
                       conclusion := "自治机关行使地方国家机关职权和依法取得的自治权，并据实际情况执行国家法律政策。"
                       scopeNote := "不根据自治机关身份推导任意事项的自治权限；另按事项及适用法核对。"
                       externalFacts := ["具体自治机关及所在自治区域","所主张事项的法定权限","执行规范与本地实际情况"] }) ()
  ] (namedProjections := [(.amended2018,"functionsBinding")])

@[legal_model, legal_versioned_mapping functionsVersions] def functionsMapping : LegalModel.EnumerationMapping functionsBinding :=
  { entries := [("行使宪法第三章第五节规定的地方国家机关的职权",[.ordinaryLocalPowers]),
    ("同时依照宪法、民族区域自治法和其他法律规定的权限行使自治权",[.statutoryAutonomy]),
    ("根据本地方实际情况贯彻执行国家的法律、政策",[.localImplementation])] }

/-- 三分句的实际抽取结构与模型中的三类事项比较；内部列举不使用逗号分隔。 -/
@[norm_projection] def functionsProjection : LegalModel.EnumerationProjection functionsBinding :=
  { relation := .authority
    actor := "自治区、自治州、自治县的自治机关"
    prerequisites := ["依照宪法、民族区域自治法和其他法律规定的权限"]
    decode := LegalModel.decodeCoveredClauses "，" functionsMapping.decode
    variants := [(fun s => s.replace "，根据本地方实际情况贯彻执行国家的法律、政策" "",some false)]
    auditModelOmissions := true }

/-- 三类职权不是新的通用动词：都须映射本条语境的共享动作。
自治权不是当然的转授权，不映成 delegatedAuthority；执行法律政策也不是制定法律。 -/
@[legal_model] def functionActions : LegalModel
    (Function → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  ⟨{ functionsBinding.reading with
      supporting := (functionsVersions.rules.filter (fun rule =>
        rule.reading.source != functionsBinding.reading.source)).map (fun rule =>
          ⟨rule.reading.source,.historicalText,"本条同文历史版本的动作解释，不作为历史Norm。"⟩) },
    fun
      | .ordinaryLocalPowers => [.exerciseAuthority]
      | .statutoryAutonomy => [.exerciseAuthority]
      | .localImplementation => [.implement]⟩

/-- 第112条已定义各自治地方人大与政府的共同角色；
这里以实际地域和机关类别的组合核对第115条的主体名单。 -/
@[legal_model] def functionActors : LegalModel (List (Unit × OrgType)) :=
  ⟨functionsBinding.reading,ethnicAutonomousAreas.flatMap (fun unit =>
    (autonomousOrganTypes unit).map (fun kind => (unit,kind)))⟩

@[legal_model] def functionActorsMapping : LegalModel.EnumerationMapping functionActors :=
  { entries := [("自治区、自治州、自治县的自治机关",
    [(.autonomousRegion,localCongressType),(.autonomousRegion,localGovernmentType),
     (.autonomousPrefecture,localCongressType),(.autonomousPrefecture,localGovernmentType),
     (.autonomousCounty,localCongressType),(.autonomousCounty,localGovernmentType)])] }

@[legal_model, legal_organization_use] def functionActorsRefs :
    OrganizationReferences functionActorsMapping := ⟨fun pair => some (.organizationType pair.2)⟩

@[norm_projection] def functionActorsProjection : LegalModel.EnumerationProjection functionActors :=
  { relation := .authority
    focus := .subject "行使宪法第三章第五节规定的地方国家机关的职权，同时依照宪法、民族区域自治法和其他法律规定的权限行使自治权，根据本地方实际情况贯彻执行国家的法律、政策"
    prerequisites := ["依照宪法、民族区域自治法和其他法律规定的权限"],
    decode := functionActorsMapping.decode,auditModelOmissions := true }

/-- 本条的必要证据分别对应不同分句；不得把普通地方职权的证明
当作自治权限，或把有一份国家规范当作已考虑本地实际情况。
这些是个案证据输入，不在此虚构配套法的适用版本、具体授权或现实事实。 -/
@[legal_model] structure FunctionEvidence where
  ordinaryPowerScope : FactStatus := .undetermined
  autonomyApplicableFramework : FactStatus := .undetermined
  autonomySpecificAuthority : FactStatus := .undetermined
  applicableNationalNorm : FactStatus := .undetermined
  localCircumstances : FactStatus := .undetermined

/-- 第一分句的第三章第五节权限、第二分句的适用法体系及事项权限、
第三分句的国家法律政策与本地实际条件分别消费证据。这里不展开所有被
援引法律的实体内容；证据未给出时未决，不以一句“依法”自动取得权限。 -/
@[legal_model] def functionBasis (area : Unit) (actor : OrgType) (function : Function)
    (evidence : FunctionEvidence) : FactStatus :=
  if (autonomousOrganTypes area).contains actor then
    match function with
    | .ordinaryLocalPowers => evidence.ordinaryPowerScope
    | .statutoryAutonomy => evidence.autonomyApplicableFramework.and evidence.autonomySpecificAuthority
    | .localImplementation => evidence.applicableNationalNorm.and evidence.localCircumstances
  else .undetermined

@[legal_model] def functionBasisBinding :
    LegalModel (Unit → OrgType → Function → FunctionEvidence → FactStatus) :=
  ⟨{ functionsBinding.reading with
      conclusion := "三项按各自依据及条件判断，普通职权、自治权和执行职责不可互相代替。"
      assumptions := ["适用法体系及具体权限须由对应版本、事项与外部法律模型核定。"]
      externalFacts := ["本级具体自治机关身份；第三章第五节范围内的事项依据；适用法体系及自治事项授权；应执行的国家法律政策与本地实际情况。"] },functionBasis⟩

/-- 一项一般回归覆盖五个不可丢弃的证据位置，其他证据可取任意三态。
少数正确示例不足以证明这些条件真的被使用；删除任一合取项应使本性质失败。 -/
theorem missing_basis_cannot_confirm (area : Unit) (actor : OrgType) (evidence : FunctionEvidence) :
    functionBasis area actor .ordinaryLocalPowers {evidence with ordinaryPowerScope := .undetermined} ≠ .established ∧
    functionBasis area actor .statutoryAutonomy {evidence with autonomyApplicableFramework := .undetermined} ≠ .established ∧
    functionBasis area actor .statutoryAutonomy {evidence with autonomySpecificAuthority := .undetermined} ≠ .established ∧
    functionBasis area actor .localImplementation {evidence with applicableNationalNorm := .undetermined} ≠ .established ∧
    functionBasis area actor .localImplementation {evidence with localCircumstances := .undetermined} ≠ .established := by
  by_cases scope : actor ∈ autonomousOrganTypes area
  · simp only [functionBasis,List.contains_iff_mem,scope, ↓reduceIte]
    exact ⟨by decide,
      (FactStatus.and_undetermined_not_established _).2,
      (FactStatus.and_undetermined_not_established _).1,
      (FactStatus.and_undetermined_not_established _).2,
      (FactStatus.and_undetermined_not_established _).1⟩
  · simp [functionBasis,scope]

/-- 已核实主体与本项所需全部证据时能够给出肯定，排除常量未决模型。 -/
example (area : Unit) (actor : OrgType) (function : Function)
    (scope : (autonomousOrganTypes area).contains actor = true) :
    functionBasis area actor function
      ⟨.established,.established,.established,.established,.established⟩ = .established := by
  have member : actor ∈ autonomousOrganTypes area := List.contains_iff_mem.mp scope
  cases function <;> simp [functionBasis,member,FactStatus.and]

/-! ## 独立历史正文见证：仅核引文，不声称旧版 Norm 已抽取。 -/

@[norm_projection] def functionsVersionsHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels functionsVersions.rules

end CnLaw.Semantics.Constitution.LocalOrgans.AutonomousPowers
