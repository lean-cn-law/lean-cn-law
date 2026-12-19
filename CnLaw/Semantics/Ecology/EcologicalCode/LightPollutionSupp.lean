import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》光污染防治补充规则（第668、1210条）

《中华人民共和国生态环境法典》2026-08-15 施行；全国法律目录标识 `cn_07_001`
（`CnLawNational.S.Ecology.S001`）。条文逐字取自仓库锚点
`lexifina/china-law@8cfb75cf5f3fb8a27e225d57c8d5203f5c9c90f` 的
`法律/生态环境法典/第0668条.md`、`第1210条.md`。

本模块是光污染防治补充专题。既有核心规则 `ecology-code-light-pollution` 已建模
第667条光污染定义、第669条规划预防义务、第670条光限值标准、第671条照明设施义务、
第672条外表面建筑材料义务和第673条分区管理义务；第668条监督管理职责配置未建模。
本模块只补充该核心专题未覆盖的可判定点：第668条生态环境主管部门统一监督管理、
县级以上人民政府有关部门职责范围内监督管理，以及第1210条光污染违法行为的责令改正
和罚款规则。第150条一般污染防治义务已由污染防治总则专题建模，不在本模块重复。
开放审查已覆盖的第102、106、107条不在本模块范围。

模型口径：所有输入事实使用三值 `FactStatus`（`.established` 证实、`.negated` 否定、
`.undetermined` 未核定），强 Kleene 联结词保持未定；未核定事实不推定为合规或违法。
机关身份、部门层级、职责范围与分工、违反本法规定的具体认定、“等”字开放列举、
“有效措施”“干扰他人正常生活、交通出行”以及实际责令改正与拒不改正事实均由外部
核定。第1210条罚款金额以整数分表示，1元 = 100分；不判断从轻、减轻、不予处罚或
其他法律责任。第668条只核法定监督管理职责配置，不创设条文之外的公权力，也不把
监督管理失职直接等同于行政处罚。第1210条四类处罚实施主管部门未设“等”字，按闭合
列举建模；其与第668条第2款“等有关部门”的衔接留待法学复核。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.LightPollutionSupp
open CnLaw CnLaw.Organization

/-! ## 共用三值逻辑引理 -/

@[legal_auxiliary "三值逻辑否定为证实的等价变换，供职责与处罚条件证明复用"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑否定为否定的等价变换，供职责与处罚条件证明复用"]
private theorem not_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑合取为否定当且仅当至少一项为否定"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取为证实当且仅当至少一项为证实"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取为否定当且仅当两项均为否定"]
private theorem or_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

/-! ## 第668条第1款：生态环境主管部门的统一监督管理 -/

@[legal_source] def art668p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 668, "1"⟩
  quotation := "国务院生态环境主管部门对全国光污染防治工作实施统一监督管理。地方人民政府生态环境主管部门对本行政区域光污染防治工作实施统一监督管理。"

@[legal_source] def art668p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 668, "2"⟩
  quotation := "县级以上人民政府住房城乡建设、交通运输等有关部门在各自职责范围内对光污染防治工作实施监督管理。"

/-- 同一机关在第668条第1款中的层级、地域范围和实际履行事实分别核定。 -/
@[legal_model] structure UnifiedSupervisionFacts where
  /-- 主体为国务院生态环境主管部门。 -/
  stateCouncilEcologyDepartment : FactStatus
  /-- 主体为地方人民政府生态环境主管部门。 -/
  localEcologyDepartment : FactStatus
  /-- 事项属于全国范围的光污染防治工作。 -/
  nationalScope : FactStatus
  /-- 事项属于主体本行政区域的光污染防治工作。 -/
  ownAdministrativeRegionScope : FactStatus
  /-- 已对全国光污染防治工作实施统一监督管理。 -/
  performsNationalUnifiedSupervision : FactStatus
  /-- 已对本行政区域光污染防治工作实施统一监督管理。 -/
  performsLocalUnifiedSupervision : FactStatus

@[legal_model] structure UnifiedSupervisionAssessment where
  /-- 国务院生态环境主管部门在全国范围统一监督管理职责的适用状态。 -/
  nationalApplies : FactStatus
  /-- 全国统一监督管理职责未履行的违反状态。 -/
  nationalBreach : FactStatus
  /-- 地方生态环境主管部门在本行政区域统一监督管理职责的适用状态。 -/
  localApplies : FactStatus
  /-- 本行政区域统一监督管理职责未履行的违反状态。 -/
  localBreach : FactStatus

/-- 第668条第1款：国务院生态环境主管部门对全国光污染防治工作实施统一监督管理；
地方人民政府生态环境主管部门对本行政区域光污染防治工作实施统一监督管理。两项职责
分别以机关层级和地域范围为适用前提，未履行仅在职责适用且履行被否定时成立。 -/
@[legal_model] def unifiedSupervision :
    LegalModel (UnifiedSupervisionFacts → UnifiedSupervisionAssessment) :=
  ⟨{ source := art668p1
     methods := [.literal, .systematic]
     supporting := [
       ⟨art668p2, .relatedProvision, "同条第2款另列县级以上人民政府有关部门在各自职责范围内的监督管理，与本款生态环境主管部门统一监督管理分列。"⟩]
     conclusion := "国务院生态环境主管部门在主体与全国范围均成立时负统一监督管理职责；地方人民政府生态环境主管部门在主体与本行政区域范围均成立时负统一监督管理职责。职责适用且履行被否定时成立未履行。"
     scopeNote := "仅核对第668条第1款生态环境主管部门的统一监督管理职责配置及其未履行状态，不判断特定机关的实际设立、三定方案、具体执法权限、层级管辖或行政处罚。国家与地方两项职责分别核定，同一事实输入若同时证实主体重合须复查证据。"
     externalFacts := ["主体是否为国务院生态环境主管部门或地方人民政府生态环境主管部门、事项是否在全国或本行政区域范围内、是否实际履行统一监督管理。"] },
   fun f =>
     let nationalDuty := f.stateCouncilEcologyDepartment.and f.nationalScope
     let localDuty := f.localEcologyDepartment.and f.ownAdministrativeRegionScope
     ⟨nationalDuty, nationalDuty.and f.performsNationalUnifiedSupervision.not,
       localDuty, localDuty.and f.performsLocalUnifiedSupervision.not⟩⟩

/-- 第668条第1款的适用与未履行条件：机关层级与地域范围同时证实才适用；适用且
履行确定否定时成立未履行；适用被否定或履行已证实时未履行为否定；其余未核定保持未定。 -/
theorem unifiedSupervision_iff (f : UnifiedSupervisionFacts) :
    ((unifiedSupervision.expected f).nationalApplies = .established ↔
      f.stateCouncilEcologyDepartment = .established ∧ f.nationalScope = .established) ∧
    ((unifiedSupervision.expected f).nationalBreach = .established ↔
      f.stateCouncilEcologyDepartment = .established ∧ f.nationalScope = .established ∧
      f.performsNationalUnifiedSupervision = .negated) ∧
    ((unifiedSupervision.expected f).nationalBreach = .negated ↔
      (f.stateCouncilEcologyDepartment = .negated ∨ f.nationalScope = .negated) ∨
      f.performsNationalUnifiedSupervision = .established) ∧
    ((unifiedSupervision.expected f).localApplies = .established ↔
      f.localEcologyDepartment = .established ∧
      f.ownAdministrativeRegionScope = .established) ∧
    ((unifiedSupervision.expected f).localBreach = .established ↔
      f.localEcologyDepartment = .established ∧
      f.ownAdministrativeRegionScope = .established ∧
      f.performsLocalUnifiedSupervision = .negated) ∧
    ((unifiedSupervision.expected f).localBreach = .negated ↔
      (f.localEcologyDepartment = .negated ∨
        f.ownAdministrativeRegionScope = .negated) ∨
      f.performsLocalUnifiedSupervision = .established) := by
  simp [unifiedSupervision, FactStatus.and_eq_established_iff, and_negated_iff,
    not_established_iff, not_negated_iff, and_assoc]

-- 国务院生态环境主管部门在全国范围未履行统一监督管理时成立违反；
-- 非生态环境主管部门或事项不在其地域范围时不适用；履行未核定时保持未定。
example :
    let f1 : UnifiedSupervisionFacts :=
      ⟨.established, .negated, .established, .negated, .negated, .negated⟩
    let f2 : UnifiedSupervisionFacts :=
      ⟨.negated, .established, .established, .established, .established, .established⟩
    let f3 : UnifiedSupervisionFacts :=
      ⟨.established, .negated, .established, .negated, .undetermined, .negated⟩
    (unifiedSupervision.expected f1).nationalApplies = .established ∧
    (unifiedSupervision.expected f1).nationalBreach = .established ∧
    (unifiedSupervision.expected f2).nationalApplies = .negated ∧
    (unifiedSupervision.expected f2).localApplies = .established ∧
    (unifiedSupervision.expected f2).localBreach = .negated ∧
    (unifiedSupervision.expected f3).nationalBreach = .undetermined := by
  decide

/-! ## 第668条第2款：县级以上人民政府有关部门在职责范围内的监督管理 -/

/-- 同一部门在第668条第2款中的层级、部门类别、职责范围与履行事实分别核定。 -/
@[legal_model] structure DepartmentSupervisionFacts where
  /-- 主体属于县级以上人民政府的有关部门。 -/
  countyOrHigherGovernmentDepartment : FactStatus
  /-- 主体为住房城乡建设主管部门。 -/
  housingUrbanRuralDepartment : FactStatus
  /-- 主体为交通运输主管部门。 -/
  transportDepartment : FactStatus
  /-- 主体为“等有关部门”涵盖的其他有关部门（开放列举部分）。 -/
  otherRelevantDepartment : FactStatus
  /-- 所核事项在该部门各自职责范围内。 -/
  withinDuties : FactStatus
  /-- 已对光污染防治工作实施监督管理。 -/
  performsSupervision : FactStatus

@[legal_model] structure DepartmentSupervisionAssessment where
  /-- 第668条第2款部门监督管理职责的适用状态。 -/
  applies : FactStatus
  /-- 部门监督管理职责未履行的违反状态。 -/
  breach : FactStatus

/-- 第668条第2款：县级以上人民政府住房城乡建设、交通运输等有关部门在各自职责范围内
对光污染防治工作实施监督管理。主体层级、部门类别与职责范围同时成立才适用；“等”字
开放部分由独立事实核定，不以明列两类部门封闭范围。 -/
@[legal_model] def departmentSupervision :
    LegalModel (DepartmentSupervisionFacts → DepartmentSupervisionAssessment) :=
  ⟨{ source := art668p2
     methods := [.literal, .systematic]
     supporting := [
       ⟨art668p1, .relatedProvision, "同条第1款规定生态环境主管部门统一监督管理，本款另列有关部门在各自职责范围内的监督管理。"⟩]
     conclusion := "县级以上人民政府住房城乡建设、交通运输等有关部门，在主体属于县级以上人民政府有关部门、属于明列或开放部门类别且事项在各自职责范围内时，负光污染防治监督管理职责；适用且未履行时成立未履行。"
     scopeNote := "仅核对第668条第2款部门监督管理职责配置及其未履行状态。县级以上包含县级；具体部门层级、机关身份、职责范围与分工、其他有关部门的范围均由外部核定；不判断行政处罚或具体执法程序。“等”字按开放列举由独立事实记录，不将其封闭于住房城乡建设、交通运输两类。"
     externalFacts := ["部门是否属于县级以上人民政府、是否属于住房城乡建设或交通运输主管部门或“等”字涵盖的其他有关部门、事项是否在各自职责范围内、是否实际实施监督管理。"] },
   fun f =>
     let departmentScope := f.housingUrbanRuralDepartment.or
       (f.transportDepartment.or f.otherRelevantDepartment)
     let applies := f.countyOrHigherGovernmentDepartment.and
       (departmentScope.and f.withinDuties)
     ⟨applies, applies.and f.performsSupervision.not⟩⟩

/-- 第668条第2款的适用与未履行条件：层级、部门类别和职责范围同时证实才适用；
适用且履行确定否定时成立未履行；部门类别全部否定、层级否定或职责范围否定时适用为否定。 -/
theorem departmentSupervision_iff (f : DepartmentSupervisionFacts) :
    ((departmentSupervision.expected f).applies = .established ↔
      f.countyOrHigherGovernmentDepartment = .established ∧
      (f.housingUrbanRuralDepartment = .established ∨
        f.transportDepartment = .established ∨
        f.otherRelevantDepartment = .established) ∧
      f.withinDuties = .established) ∧
    ((departmentSupervision.expected f).breach = .established ↔
      f.countyOrHigherGovernmentDepartment = .established ∧
      (f.housingUrbanRuralDepartment = .established ∨
        f.transportDepartment = .established ∨
        f.otherRelevantDepartment = .established) ∧
      f.withinDuties = .established ∧
      f.performsSupervision = .negated) ∧
    ((departmentSupervision.expected f).applies = .negated ↔
      f.countyOrHigherGovernmentDepartment = .negated ∨
      (f.housingUrbanRuralDepartment = .negated ∧
        f.transportDepartment = .negated ∧
        f.otherRelevantDepartment = .negated) ∨
      f.withinDuties = .negated) := by
  simp [departmentSupervision, FactStatus.and_eq_established_iff, and_negated_iff,
    or_established_iff, or_negated_iff, not_established_iff, and_assoc]

-- 明列部门与“等”字开放部门均适用；非县级以上、职责范围外或未实施监督分别判断；
-- 职责范围未核定时保持未定。
example :
    let f1 : DepartmentSupervisionFacts :=
      ⟨.established, .negated, .negated, .established, .established, .negated⟩
    let f2 : DepartmentSupervisionFacts :=
      ⟨.established, .established, .negated, .negated, .established, .established⟩
    let f3 : DepartmentSupervisionFacts :=
      ⟨.negated, .established, .negated, .negated, .established, .negated⟩
    let f4 : DepartmentSupervisionFacts :=
      ⟨.established, .established, .negated, .negated, .negated, .negated⟩
    (departmentSupervision.expected f1).applies = .established ∧
    (departmentSupervision.expected f1).breach = .established ∧
    (departmentSupervision.expected f2).applies = .established ∧
    (departmentSupervision.expected f2).breach = .negated ∧
    (departmentSupervision.expected f3).applies = .negated ∧
    (departmentSupervision.expected f3).breach = .negated ∧
    (departmentSupervision.expected f4).applies = .negated := by
  decide

/-! ## 第1210条：光污染违法行为的责令改正与罚款 -/

@[legal_model, legal_non_action] inductive EnforcementDepartment where
  | housingUrbanRural
  | ecology
  | transport
  | publicSecurityTraffic
  deriving DecidableEq, Repr

@[legal_source] def art1210 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 1210, "1"⟩
  quotation := "违反本法规定，广告屏、广告牌、灯箱、媒体立面墙、道路、体育场、施工场地等，未采取有效措施防止、减轻光污染，干扰他人正常生活、交通出行的，由住房城乡建设主管部门、生态环境主管部门、交通运输主管部门、公安机关交通管理部门按照职责分工责令改正；拒不改正的，处五千元以上五万元以下的罚款。"

/-- 第1210条明列的处罚实施主管部门。条文未设“等”字，模型按四类闭合列举。 -/
@[legal_model] def art1210EnforcementDepartments :
    LegalModel (List EnforcementDepartment) :=
  ⟨{ source := art1210
     methods := [.literal]
     conclusion := "第1210条明列四类责令改正和罚款实施主管部门：住房城乡建设主管部门、生态环境主管部门、交通运输主管部门、公安机关交通管理部门。"
     scopeNote := "仅登记第1210条明列的四类主管部门；条文未设“等”字，故未列部门不落入本条明文列举范围。具体机关层级、职责分工与所在行政区域由外部事实核定；不排除其他法律另有授权。"
     externalFacts := ["具体机关是否属于四类明列主管部门之一，以及按照职责分工是否具有相应职责。"] },
   [.housingUrbanRural, .ecology, .transport, .publicSecurityTraffic]⟩

@[legal_model] def art1210EnforcementDepartmentTerms :
    LegalModel.EnumerationMapping art1210EnforcementDepartments where
  entries := [("住房城乡建设主管部门", [.housingUrbanRural]),
    ("生态环境主管部门", [.ecology]),
    ("交通运输主管部门", [.transport]),
    ("公安机关交通管理部门", [.publicSecurityTraffic])]

/-- 四类明列主管部门为第1210条处罚实施主体的完整闭合集合。 -/
theorem art1210EnforcementDepartments_cover (d : EnforcementDepartment) :
    d ∈ art1210EnforcementDepartments.expected := by
  cases d <;> decide

/-- 第1210条处罚实施主体权限：属于四类明列主管部门之一且按照职责分工具有职责时
成立；输入 `none` 表示不属四类明列主管部门，未列部门在本条下确定不享有处罚实施权限。 -/
@[legal_model] def art1210AgencyAuthority :
    LegalModel (Option EnforcementDepartment → FactStatus → FactStatus) :=
  ⟨{ source := art1210
     methods := [.literal]
     conclusion := "第1210条处罚实施主体限于住房城乡建设、生态环境、交通运输、公安机关交通管理四类主管部门；属于四类之一且在该部门职责分工范围内时权限成立，不属四类之一时在本条下为否定。"
     scopeNote := "仅核对第1210条明列四类主管部门的处罚实施权限。具体机关层级、职责分工内容、案件管辖与行政机关内部权限划分由外部事实核定；“按照职责分工”不表示四个部门均须共同作出同一行为，也不判断实际是否已作出责令改正或处罚决定。"
     externalFacts := ["具体机关是否为四类明列主管部门之一、所核事项是否在其职责分工范围内。"] },
   fun dept withinDutyDivision =>
     match dept with
     | none => .negated
     | some _ => withinDutyDivision⟩

/-- 第1210条处罚实施权限的成立条件：属于四类明列主管部门之一且职责分工事实成立；
未列部门或职责分工否定时不成立。 -/
theorem art1210_agencyAuthority_iff (dept : Option EnforcementDepartment)
    (withinDutyDivision : FactStatus) :
    (art1210AgencyAuthority.expected dept withinDutyDivision = .established ↔
      ∃ d : EnforcementDepartment, dept = some d ∧
        withinDutyDivision = .established) ∧
    (art1210AgencyAuthority.expected dept withinDutyDivision = .negated ↔
      dept = none ∨ withinDutyDivision = .negated) := by
  cases dept with
  | none => simp [art1210AgencyAuthority]
  | some d => cases withinDutyDivision <;> simp [art1210AgencyAuthority]

/-- 公安机关交通管理部门是第1210条明列的处罚实施主体，权限仅取决于职责分工事实；
不由第668条各部门列举直接推定其一般监督管理职责。 -/
theorem art1210_publicSecurityTraffic_explicit (withinDutyDivision : FactStatus) :
    art1210AgencyAuthority.expected (some .publicSecurityTraffic) withinDutyDivision =
      withinDutyDivision := by
  rfl

-- 未列入四类主管部门时，即使职责分工成立，第1210条下权限仍为否定；
-- 公安机关交通管理部门在职责分工成立时权限成立。
example :
    art1210AgencyAuthority.expected none .established = .negated ∧
    art1210AgencyAuthority.expected (some .publicSecurityTraffic) .established =
      .established ∧
    art1210AgencyAuthority.expected (some .publicSecurityTraffic) .negated =
      .negated ∧
    art1210AgencyAuthority.expected (some .ecology) .undetermined = .undetermined := by
  decide

/-- 第1210条违法行为的同一事实输入。违反本法规定、场所范围、未采取有效措施、
干扰事实、职责分工以及实际责令改正和拒不改正分别核定。 -/
@[legal_model] structure Art1210Facts where
  /-- 行为违反本法规定（具体违反要件由外部或相关实体条款核定）。 -/
  violatesThisLaw : FactStatus
  /-- 场所属于广告屏、广告牌、灯箱、媒体立面墙、道路、体育场、施工场地等明列场所之一。 -/
  listedVenue : FactStatus
  /-- 场所属于“等”字涵盖的其他同类场所。 -/
  otherVenue : FactStatus
  /-- 未采取有效措施防止、减轻光污染。 -/
  failedEffectiveMeasures : FactStatus
  /-- 干扰他人正常生活。 -/
  interferesNormalLife : FactStatus
  /-- 干扰他人交通出行。 -/
  interferesTrafficTravel : FactStatus
  /-- 所核事项属于实施主管部门的职责分工范围。 -/
  withinDutyDivision : FactStatus
  /-- 已实际作出责令改正。 -/
  orderToCorrectIssued : FactStatus
  /-- 拒不改正。 -/
  refusesToCorrect : FactStatus

@[legal_model] structure Art1210Assessment where
  /-- 责令改正的法定触发状态（违法要件与处罚实施权限同时成立）。 -/
  orderCorrectionTriggered : FactStatus
  /-- 罚款的法定触发状态（责令改正触发、已作出责令改正且拒不改正）。 -/
  fineTriggered : FactStatus

/-- 第1210条：对明列或开放场所未采取有效措施防止、减轻光污染，干扰他人正常生活、
交通出行，违反本法规定的，由四类明列主管部门按照职责分工责令改正；拒不改正的，
处五千元以上五万元以下罚款。“违反本法规定”、场所范围、未采取有效措施、干扰事实、
部门权限与实际责令改正及拒不改正分别核验。 -/
@[legal_model] def art1210Penalty :
    LegalModel (Option EnforcementDepartment → Art1210Facts → Art1210Assessment) :=
  ⟨{ source := art1210
     methods := [.literal]
     supporting := [
       ⟨art668p1, .relatedProvision, "第668条第1款规定生态环境主管部门统一监督管理，为第1210条生态环境主管部门处罚实施主体的组织法背景。"⟩,
       ⟨art668p2, .relatedProvision, "第668条第2款规定县级以上人民政府住房城乡建设、交通运输等有关部门在各自职责范围内实施监督管理；第1210条明文另列公安机关交通管理部门，二者衔接留待法学复核。"⟩]
     conclusion := "违反本法规定，在明列七类或“等”字开放场所未采取有效措施防止、减轻光污染，干扰他人正常生活或交通出行，且由四类明列主管部门按职责分工实施时，触发责令改正；已作出责令改正且拒不改正的，触发五千元以上五万元以下罚款。"
     scopeNote := "仅核对第1210条责令改正与罚款的法定触发条件及罚款金额区间。罚款金额另由 art1210FineRange 检验。违反本法规定、场所范围、未采取有效措施、干扰他人正常生活或交通出行、职责分工、实际责令改正与拒不改正均由外部事实核定；“等”字场所开放范围不重复建类型化枚举。不判断从轻、减轻、不予处罚、听证、复议、诉讼或其他法律责任。"
     assumptions := ["“违反本法规定”作为独立事实核验，不从本条具体行为要件自动推定；责令改正与拒不改正分别取证，罚款触发要求二者同时成立。"]
     externalFacts := ["行为是否违反本法规定、场所是否属于七类明列或“等”字开放范围、是否未采取有效措施、是否干扰他人正常生活或交通出行、是否属于四类明列主管部门及职责分工、是否实际作出责令改正、是否拒不改正。"] },
   fun dept f =>
     let venue := f.listedVenue.or f.otherVenue
     let interference := f.interferesNormalLife.or f.interferesTrafficTravel
     let conduct := f.violatesThisLaw.and
       (venue.and (f.failedEffectiveMeasures.and interference))
     let orderTrigger := conduct.and
       (art1210AgencyAuthority.expected dept f.withinDutyDivision)
     let fineTrigger := orderTrigger.and
       (f.orderToCorrectIssued.and f.refusesToCorrect)
     ⟨orderTrigger, fineTrigger⟩⟩

/-- 第1210条责令改正与罚款触发条件的充要刻画：责令改正须违反本法规定、场所范围、
未采取有效措施、干扰事实与处罚实施权限均成立；罚款另须已作出责令改正且拒不改正。 -/
theorem art1210_penalty_iff (dept : Option EnforcementDepartment)
    (f : Art1210Facts) :
    ((art1210Penalty.expected dept f).orderCorrectionTriggered = .established ↔
      f.violatesThisLaw = .established ∧
      (f.listedVenue = .established ∨ f.otherVenue = .established) ∧
      f.failedEffectiveMeasures = .established ∧
      (f.interferesNormalLife = .established ∨
        f.interferesTrafficTravel = .established) ∧
      art1210AgencyAuthority.expected dept f.withinDutyDivision = .established) ∧
    ((art1210Penalty.expected dept f).fineTriggered = .established ↔
      f.violatesThisLaw = .established ∧
      (f.listedVenue = .established ∨ f.otherVenue = .established) ∧
      f.failedEffectiveMeasures = .established ∧
      (f.interferesNormalLife = .established ∨
        f.interferesTrafficTravel = .established) ∧
      art1210AgencyAuthority.expected dept f.withinDutyDivision = .established ∧
      f.orderToCorrectIssued = .established ∧
      f.refusesToCorrect = .established) ∧
    ((art1210Penalty.expected dept f).fineTriggered = .negated ↔
      (f.violatesThisLaw = .negated ∨
        (f.listedVenue = .negated ∧ f.otherVenue = .negated) ∨
        f.failedEffectiveMeasures = .negated ∨
        (f.interferesNormalLife = .negated ∧
          f.interferesTrafficTravel = .negated) ∨
        art1210AgencyAuthority.expected dept f.withinDutyDivision = .negated) ∨
      f.orderToCorrectIssued = .negated ∨ f.refusesToCorrect = .negated) := by
  simp [art1210Penalty, FactStatus.and_eq_established_iff, and_negated_iff,
    or_established_iff, or_negated_iff, and_assoc, or_assoc]

/-- 第1210条罚款金额区间：条文“五千元以上五万元以下”按整数分表示，
下端点 500000 分（5000元）与上端点 5000000 分（50000元）均包含在内。 -/
@[legal_model] def art1210FineRange : LegalModel (Nat → Bool) :=
  ⟨{ source := art1210
     methods := [.literal]
     conclusion := "第1210条对拒不改正的光污染违法行为设定五千元以上五万元以下罚款；按整数分计，区间为 500000 分以上 5000000 分以下，含两端。"
     scopeNote := "仅检验罚款金额是否落入第1210条法定区间，不判断是否应处罚、罚款基数、从轻减轻或不予处罚事由，也不将“五千元以上五万元以下”解释为按日连续处罚。"
     assumptions := ["金额统一以整数分（Nat）表示，1元 = 100分；“以上”“以下”包含本数。"]
     externalFacts := ["拟处罚款金额（整数分）。"] },
   fun amountFen => decide (500_000 ≤ amountFen ∧ amountFen ≤ 5_000_000)⟩

/-- 第1210条罚款金额区间的精确刻画。 -/
theorem art1210_fineRange_iff (n : Nat) :
    art1210FineRange.expected n = true ↔ 500_000 ≤ n ∧ n ≤ 5_000_000 := by
  simp [art1210FineRange]

/-- 第1210条罚款区间临界端点：以分为单位，499999分在下限外，
500000分与5000000分为闭端点，5000001分在上限外。 -/
theorem art1210_fineRange_edges :
    art1210FineRange.expected 499_999 = false ∧
    art1210FineRange.expected 500_000 = true ∧
    art1210FineRange.expected 5_000_000 = true ∧
    art1210FineRange.expected 5_000_001 = false := by
  decide

-- 场所开放部分、干扰生活或交通出行择一即可；未采取有效措施、违反本法规定与部门
-- 权限分别核定；已责令改正且拒不改正才触发罚款；实施机关不在四类之内则触发否定。
example :
    let f1 : Art1210Facts :=
      ⟨.established, .negated, .established, .established, .established,
        .negated, .established, .established, .established⟩
    let f2 : Art1210Facts :=
      ⟨.established, .established, .negated, .established, .negated,
        .established, .established, .negated, .established⟩
    let f3 : Art1210Facts :=
      ⟨.established, .established, .negated, .established, .negated,
        .established, .established, .established, .negated⟩
    (art1210Penalty.expected (some .ecology) f1).orderCorrectionTriggered =
      .established ∧
    (art1210Penalty.expected (some .ecology) f1).fineTriggered = .established ∧
    (art1210Penalty.expected (some .transport) f2).orderCorrectionTriggered =
      .established ∧
    (art1210Penalty.expected (some .transport) f2).fineTriggered = .negated ∧
    (art1210Penalty.expected (some .housingUrbanRural) f3).fineTriggered =
      .negated ∧
    (art1210Penalty.expected none f1).orderCorrectionTriggered = .negated ∧
    (art1210Penalty.expected none f1).fineTriggered = .negated := by
  decide

end CnLaw.Semantics.Ecology.EcologicalCode.LightPollutionSupp
