import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 监察及刑事案件的分工、配合与制约（第127条第二款、第140条）

监察机关办理职务违法和职务犯罪案件时，与审判、检察及执法部门
互相配合与制约。刑事案件中的法院、检察院和公安机关另有分工负责义务。
配合并不产生代行其他机关权力的授权，具体案件类别与权限须有独立证据。
-/
namespace CnLaw.Semantics.Constitution.InstitutionalCoordination

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Shared.ActionVocabulary

@[legal_model] def supervisionPartners : LegalModel (List OrgType) :=
  ⟨{ source := constitutionFamily.source .amended2018 127 "2"
      "监察机关办理职务违法和职务犯罪案件，应当与审判机关、检察机关、执法部门互相配合，互相制约。"
     methods := [.literal,.systematic]
     conclusion := "监察机关的互相配合、互相制约对象为审判机关、检察机关及执法部门。"
     scopeNote := "不等同于一般刑事案件的分工或将其他机关权限移转给监察机关。" },
   [peopleCourtType,peopleProcuratorateType,lawEnforcementType]⟩

@[legal_model] def supervisionPartnersMapping : LegalModel.EnumerationMapping supervisionPartners :=
  ⟨[("审判机关",[peopleCourtType]),("检察机关",[peopleProcuratorateType]),
    ("执法部门",[lawEnforcementType])],by decide,by decide,by decide,by decide⟩

@[legal_model, legal_organization_use] def supervisionPartnersRefs :
    OrganizationReferences supervisionPartnersMapping := ⟨fun kind => some (.organizationType kind)⟩

@[norm_projection] def supervisionPartnersProjection : LegalModel.EnumerationProjection supervisionPartners :=
  { relation := .duty, paragraphRelations := [.duty], actor := "监察机关"
    prerequisites := ["办理职务违法和职务犯罪案件"]
    decode := fun text => do
      let tail ← text.dropPrefix? "办理职务违法和职务犯罪案件，应当与"
      let parties ← tail.toString.dropSuffix? "互相配合，互相制约"
      LegalModel.decodeCoveredClauses "、" supervisionPartnersMapping.decode parties.toString
    auditModelOmissions := true }

@[legal_model] def supervisionDuties : LegalModel (List Action) :=
  ⟨supervisionPartners.reading,[.cooperate,.constrain]⟩

@[legal_model] def supervisionDutiesMapping : LegalModel.EnumerationMapping supervisionDuties :=
  ⟨[("互相配合",[.cooperate]),("互相制约",[.constrain])],by decide,by decide,by decide,by decide⟩

@[norm_projection] def supervisionDutiesProjection : LegalModel.EnumerationProjection supervisionDuties :=
  { relation := .duty, paragraphRelations := [.duty], actor := "监察机关"
    prerequisites := ["办理职务违法和职务犯罪案件"]
    decode := fun text => do
      let actions ← text.dropPrefix? "办理职务违法和职务犯罪案件，应当与审判机关、检察机关、执法部门"
      LegalModel.decodeCoveredClauses "，" supervisionDutiesMapping.decode actions.toString
    variants := [(fun t => t.replace "，互相制约" "",some false)], auditModelOmissions := true }

/-- 职务违法与职务犯罪属于两个案件类别，满足其一即可触发本款。 -/
@[legal_model] def supervisionCoordination (actor partner : OrgType) (action : Action)
    (dutyViolation dutyCrime : FactStatus) : FactStatus :=
  if actor == supervisionType && supervisionPartners.expected.contains partner &&
      supervisionDuties.expected.contains action
  then FactStatus.or dutyViolation dutyCrime else .undetermined

@[legal_model] def supervisionCoordinationBinding :
    LegalModel (OrgType → OrgType → Action → FactStatus → FactStatus → FactStatus) :=
  ⟨supervisionDuties.reading,supervisionCoordination⟩

/-- 监察机关是法定案件协调主体；国家级与地方身份由实际档案核实。 -/
@[legal_model] def supervisionCaseActor : LegalModel (List OrgType) :=
  ⟨supervisionPartners.reading,[supervisionType]⟩

@[legal_model] def supervisionCaseActorMapping : LegalModel.EnumerationMapping supervisionCaseActor :=
  ⟨[("监察机关",[supervisionType])],by decide,by decide,by decide,by decide⟩

@[legal_model, legal_organization_use] def supervisionCaseActorRefs : OrganizationReferences supervisionCaseActorMapping :=
  ⟨fun id => some (.organizationType id)⟩

@[norm_projection] def supervisionCaseActorProjection : LegalModel.EnumerationProjection supervisionCaseActor :=
  { relation := .duty, paragraphRelations := [.duty],
    focus := .subject "办理职务违法和职务犯罪案件，应当与审判机关、检察机关、执法部门互相配合，互相制约"
    prerequisites := ["办理职务违法和职务犯罪案件"], decode := supervisionCaseActorMapping.decode }

@[legal_model, legal_non_action] inductive SupervisionCaseScope where
  | dutyViolation | dutyCrime deriving DecidableEq

@[legal_model] def supervisionCaseScope : LegalModel (List SupervisionCaseScope) :=
  ⟨supervisionPartners.reading,[.dutyViolation,.dutyCrime]⟩

@[legal_model] def supervisionCaseScopeMapping : LegalModel.EnumerationMapping supervisionCaseScope :=
  ⟨[("办理职务违法和职务犯罪案件",[.dutyViolation,.dutyCrime])],by decide,by decide,by decide,by decide⟩

@[norm_projection] def supervisionCaseScopeProjection : LegalModel.EnumerationProjection supervisionCaseScope :=
  { relation := .duty, paragraphRelations := [.duty], actor := "监察机关",
    prerequisites := ["办理职务违法和职务犯罪案件"], decode := fun text => do
      let scope ← text.dropSuffix? "，应当与审判机关、检察机关、执法部门互相配合，互相制约"
      supervisionCaseScopeMapping.decode scope.toString, auditModelOmissions := true }

/-- “应当与”连接双方的配合、制约义务和三类对象，不是可自行选择履行的权能。 -/
@[legal_model] def supervisionRequiredPartners : LegalModel (List OrgType) :=
  ⟨supervisionPartners.reading,supervisionPartners.expected⟩

@[legal_model] def supervisionRequiredPartnersMapping : LegalModel.EnumerationMapping supervisionRequiredPartners :=
  ⟨[("应当与审判机关、检察机关、执法部门",[peopleCourtType,peopleProcuratorateType,lawEnforcementType])],
    by decide,by decide,by decide,by decide⟩

@[norm_projection] def supervisionRequiredPartnersProjection : LegalModel.EnumerationProjection supervisionRequiredPartners :=
  { relation := .duty, paragraphRelations := [.duty], actor := "监察机关"
    prerequisites := ["办理职务违法和职务犯罪案件"], decode := fun text => do
      let tail ← text.dropPrefix? "办理职务违法和职务犯罪案件，"
      let targets ← tail.toString.dropSuffix? "互相配合，互相制约"
      supervisionRequiredPartnersMapping.decode targets.toString }

/-! ## 第140条：办理刑事案件的三类机关及职责 -/

@[legal_model] def criminalCaseActors : LegalModel (List OrgType) :=
  ⟨{ source := constitutionFamily.source .amended2018 140 "1"
      "人民法院、人民检察院和公安机关办理刑事案件，应当分工负责，互相配合，互相制约，以保证准确有效地执行法律。"
     methods := [.literal,.systematic]
     conclusion := "三类机关办理刑事案件须分工负责、互相配合与互相制约，目的为准确有效执行法律。"
     scopeNote := "三类机关不同职权及管辖依据须另核，不由配合义务推导可互相代行权限。" },
   [peopleCourtType,peopleProcuratorateType,publicSecurityType]⟩

@[legal_model] def criminalCaseActorsMapping : LegalModel.EnumerationMapping criminalCaseActors :=
  ⟨[("人民法院",[peopleCourtType]),("人民检察院",[peopleProcuratorateType]),
    ("公安机关",[publicSecurityType])],by decide,by decide,by decide,by decide⟩

@[legal_model, legal_organization_use] def criminalCaseActorsRefs :
    OrganizationReferences criminalCaseActorsMapping := ⟨fun kind => some (.organizationType kind)⟩

@[legal_model] def criminalCaseDuties : LegalModel (List Action) :=
  ⟨criminalCaseActors.reading,[.divideResponsibility,.cooperate,.constrain]⟩

@[legal_model] def criminalCaseDutiesMapping : LegalModel.EnumerationMapping criminalCaseDuties :=
  ⟨[("分工负责",[.divideResponsibility]),("互相配合",[.cooperate]),("互相制约",[.constrain])],
    by decide,by decide,by decide,by decide⟩

/-- “以保证……”说明规范目的，不是据此任意扩大措施权限。 -/
@[legal_model] def enforcementPurpose : LegalModel Action :=
  ⟨criminalCaseActors.reading,.execute⟩

/-- 只核对适用机关及案件事实；不存在案件事实不能推定具体机关违反了义务。 -/
@[legal_model] def criminalCoordination (actor partner : OrgType) (action : Action)
    (criminalCase : FactStatus) : FactStatus :=
  if actor != partner && criminalCaseActors.expected.contains actor &&
      criminalCaseActors.expected.contains partner && criminalCaseDuties.expected.contains action
  then criminalCase else .undetermined

@[legal_model] def criminalCoordinationBinding : LegalModel (OrgType → OrgType → Action → FactStatus → FactStatus) :=
  ⟨criminalCaseDuties.reading,criminalCoordination⟩

/-! ### 各个实际抽取片段分别核验

第140条的抽取将四个义务或目的记录的引文交叠拆分。下列模型分别绑定
真实片段；机关、案件条件及法律目的保留，不能拼成一条虚构的抽取记录。
-/

@[legal_model] def divisionActors : LegalModel (List OrgType) :=
  ⟨{ criminalCaseActors.reading with
    source := constitutionFamily.source .amended2018 140 "1"
      "人民法院、人民检察院和公安机关办理刑事案件，应当分工负责" },
    criminalCaseActors.expected⟩

@[legal_model] def divisionActorsMapping : LegalModel.EnumerationMapping divisionActors :=
  ⟨[("人民法院、人民检察院和公安机关",[peopleCourtType,peopleProcuratorateType,publicSecurityType])],
    by decide,by decide,by decide,by decide⟩

@[legal_model, legal_organization_use] def divisionActorsRefs :
    OrganizationReferences divisionActorsMapping := ⟨fun id => some (.organizationType id)⟩

@[norm_projection] def divisionActorsProjection : LegalModel.EnumerationProjection divisionActors :=
  { relation := .duty, paragraphRelations := [.duty]
    focus := .subject "办理刑事案件时分工负责"
    prerequisites := ["办理刑事案件"]
    decode := divisionActorsMapping.decode, auditModelOmissions := true }

/-- 既有刑事案件配合义务区分分工、配合与制约；同一机关名单不意味着
三种义务可互换。 -/
@[legal_model] def divisionAction : LegalModel (List Action) :=
  ⟨divisionActors.reading,[.divideResponsibility]⟩

@[legal_model] def divisionActionMapping : LegalModel.EnumerationMapping divisionAction :=
  ⟨[("应当分工负责",[.divideResponsibility])],by decide,by decide,by decide,by decide⟩

@[norm_projection] def divisionActionProjection : LegalModel.EnumerationProjection divisionAction :=
  { relation := .duty, paragraphRelations := [.duty], actor := "人民法院、人民检察院和公安机关"
    prerequisites := ["办理刑事案件"]
    decode := fun text => do
      let action ← text.dropPrefix? "办理刑事案件时"
      divisionActionMapping.decode ("应当" ++ action.toString) }

/-- 办案条件采用已有法律条件概念，不能当作无条件职责。 -/
@[legal_model, legal_non_action] inductive CaseScope where
  | criminalCase deriving DecidableEq, Repr

@[legal_model] def coordinationScope : LegalModel (List CaseScope) :=
  ⟨divisionActors.reading,[.criminalCase]⟩

@[legal_model] def coordinationScopeMapping : LegalModel.EnumerationMapping coordinationScope :=
  ⟨[("办理刑事案件",[.criminalCase])],by decide,by decide,by decide,by decide⟩

@[norm_projection] def coordinationScopeProjection : LegalModel.EnumerationProjection coordinationScope :=
  { relation := .duty, paragraphRelations := [.duty], actor := "人民法院、人民检察院和公安机关"
    prerequisites := ["办理刑事案件"]
    decode := fun text => do
      let caseText ← text.dropSuffix? "时分工负责"
      coordinationScopeMapping.decode caseText.toString }

@[legal_model] def cooperateAction : LegalModel (List Action) :=
  ⟨{ criminalCaseDuties.reading with
     source := constitutionFamily.source .amended2018 140 "1" "互相配合，互相制约"
     supporting := [⟨criminalCaseActors.reading.source,.relatedProvision,"本款的完整机关范围与条件。 "⟩] },
    [.cooperate]⟩

@[legal_model] def cooperateActionMapping : LegalModel.EnumerationMapping cooperateAction :=
  ⟨[("互相配合",[.cooperate])],by decide,by decide,by decide,by decide⟩

@[norm_projection] def cooperateActionProjection : LegalModel.EnumerationProjection cooperateAction :=
  { relation := .duty, paragraphRelations := [.duty], actor := "人民法院、人民检察院和公安机关"
    prerequisites := ["办理刑事案件"], decode := fun text => do
      let action ← text.dropPrefix? "办理刑事案件时"
      cooperateActionMapping.decode action.toString }

@[legal_model] def constrainAction : LegalModel (List Action) :=
  ⟨{ criminalCaseDuties.reading with
     source := constitutionFamily.source .amended2018 140 "1" "互相制约，以保证准确有效地执行法律"
     supporting := [⟨criminalCaseActors.reading.source,.relatedProvision,"本款的完整机关范围与条件。 "⟩] },
    [.constrain]⟩

@[legal_model] def constrainActionMapping : LegalModel.EnumerationMapping constrainAction :=
  ⟨[("互相制约",[.constrain])],by decide,by decide,by decide,by decide⟩

@[norm_projection] def constrainActionProjection : LegalModel.EnumerationProjection constrainAction :=
  { relation := .duty, paragraphRelations := [.duty], actor := "人民法院、人民检察院和公安机关"
    prerequisites := ["办理刑事案件"], decode := fun text => do
      let action ← text.dropPrefix? "办理刑事案件时"
      constrainActionMapping.decode action.toString }

/-- 准确性与有效性属于执行法律的两个同时存在的规范目的，不是实际案件结果。 -/
@[legal_model, legal_non_action] inductive ExecutionGoal where
  | accurate | effective deriving DecidableEq, Repr

@[legal_model] def executionGoals : LegalModel (List ExecutionGoal) :=
  ⟨{ criminalCaseActors.reading with
     source := constitutionFamily.source .amended2018 140 "1" "以保证准确有效地执行法律"
     conclusion := "分工、配合和制约的目的是准确、有效执行法律。"
     scopeNote := "目的不等于判定具体行为合法或授予新职权。" },
    [.accurate,.effective]⟩

@[legal_model] def executionGoalsMapping : LegalModel.EnumerationMapping executionGoals :=
  ⟨[("以保证准确有效地执行法律",[.accurate,.effective])],by decide,by decide,by decide,by decide⟩

@[norm_projection] def executionGoalsProjection : LegalModel.EnumerationProjection executionGoals :=
  { relation := .purpose, paragraphRelations := [.purpose], actor := "人民法院、人民检察院和公安机关"
    prerequisites := ["办理刑事案件"], decode := fun text => executionGoalsMapping.decode ("以" ++ text),
    auditModelOmissions := true }

example : criminalCoordination peopleCourtType peopleProcuratorateType .constrain .established = .established ∧
    criminalCoordination peopleCourtType supervisionType .cooperate .established = .undetermined ∧
    supervisionCoordination supervisionType peopleCourtType .cooperate .established .negated = .established := by decide

end CnLaw.Semantics.Constitution.InstitutionalCoordination
