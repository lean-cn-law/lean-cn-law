import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》生态环境信息公开与公众参与

《中华人民共和国生态环境法典》自 2026-08-15 施行（`cn_07_001`）。本模块锚定
固定语料锚点 `lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`
（`_verify_new/src`）及仓内全国骨架 `CnLawNational/S/Ecology/S001`，建模
第 137 至 146 条中可判定的生态环境信息公开与公众参与规则，并衔接
第 1062 条第（七）项公职人员处分与第 1110 条企业信息公开处罚。

阅读导航：
- 第 137 条：公民、法人和其他组织获取信息、参与和监督的权利；主管部门公开信息、
  完善公众参与程序、提供便利的公权力职责；
- 第 138 条：国家与省级以上主管部门的发布职责，以及主管部门依法公开质量、监测、
  突发事件、许可、处罚等信息的职责；
- 第 139 条：主管部门协调沟通并保证公开信息准确一致的职责；
- 第 140 条：鼓励自愿公开，以及重点排污许可管理和法定企业及时、真实、准确、完整
  披露污染物排放信息、温室气体排放信息等生态环境信息的义务；
- 第 141 条：鼓励、引导公民、法人和其他组织按照依法、有序、自愿、便利原则参与；
- 第 143 条：编制规划、制定标准、开展环评等工作应依法采取听证、公开征求意见等方式；
- 第 144 条：鼓励公民、法人和其他组织监督生态环境保护公共事务；
- 第 145 条：公布举报渠道的公权力职责，以及举报污染破坏行为、举报公权力不履职的权利；
- 第 146 条：接受举报机关及时处理、保密、实名反馈职责，以及禁止单位打击报复举报人；
- 第 1062 条第（七）项：应当依法公开生态环境信息而未公开的公职人员处分；
- 第 1110 条：未公开或者不如实公开生态环境信息的责令改正、罚款与拒不改正后果。

统一建模口径：事实一律使用三值 `FactStatus`，未核实事实保持 `undetermined`，
不推定为成立或违法。公权力职责违反与私人义务违反分别输出；第 137、138、139、
143、145 条第 1 款、146 条第 1 款及第 1062 条第（七）项属于公权力或公职人员职责，
不转写为私人禁止。第 140 条第 2 款的“依法”与例外范围、第 1110 条“违反本法规定”
以及各项开放概念、法定情形、适用范围均由外部核定，不自行闭环列举。

第 140 条第 2 款未显式规定不予公开例外；“依法”是否把其他法律、法规、国家规定的
保密或不予公开情形并入本款存在两种待复核读法。本模块将两种读法并列建模为候选解释，
均标记为 `unverified`，不进入现行可接受规则集，并显式证明两者在特定案件上分歧。
第 51 条（现场检查保密）、第 90 条（专项规划环评公开例外）等仅作为相关法源背景，
不在本模块重复建模环评专题、排污许可专题或生态环境损害赔偿专题。

条文依据均逐字取自固定锚点第 137 至 146、1062、1110 条逐条正文；第 120 至 126 条
在该锚点中为突发生态环境事件应对条款，不属于本专题。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.InfoDisclosurePublicParticipation
open CnLaw CnLaw.Organization

/-! ## 共用三值逻辑引理 -/

@[legal_auxiliary "三值逻辑析取成立的等价式，与具体法条及事实内容无关"]
private theorem or_est (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取为否定状态的等价式，与具体法条及事实内容无关"]
private theorem or_neg (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated :=
  FactStatus.or_eq_negated_iff a b

@[legal_auxiliary "三值逻辑合取为否定状态的等价式，与具体法条及事实内容无关"]
private theorem and_neg (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定确证条件的等价式，与具体法条及事实内容无关"]
private theorem not_est (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑否定后为否定状态的等价式，与具体法条及事实内容无关"]
private theorem not_neg (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "有限三值事实清单任一项为否定即认定合取为否定"]
private theorem all_neg : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ v ∈ xs, v = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    rw [FactStatus.all, and_neg, all_neg xs]
    constructor
    · rintro (hx | ⟨v, hv, hneg⟩)
      · exact ⟨x, by simp, hx⟩
      · exact ⟨v, by simp [hv], hneg⟩
    · rintro ⟨v, hv, hneg⟩
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact Or.inl hneg
      · exact Or.inr ⟨v, hv', hneg⟩

@[legal_auxiliary "三值逻辑清单合规不成立的展开式，供公开义务违反证明复用"]
private theorem all_compliance_not_est (xs : List FactStatus) :
    (FactStatus.all xs).not = .established ↔ ∃ v ∈ xs, v = .negated := by
  rw [not_est, all_neg]

@[legal_auxiliary "三值条件义务合规式：前件不成立或后件成立时合规"]
private theorem implication_compliance_neg (condition outcome : FactStatus) :
    (condition.not.or outcome) = .negated ↔
      condition = .established ∧ outcome = .negated := by
  rw [or_neg, not_neg]

@[legal_auxiliary "布尔判定转三值事实的确证条件"]
private theorem ofBool_est (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> simp [FactStatus.ofBool]

@[legal_auxiliary "证明布尔判定为真"]
private theorem decide_true_of (p : Prop) [Decidable p] (h : p) : decide p = true := by
  simpa using h

@[legal_auxiliary "证明布尔判定为假"]
private theorem decide_false_of (p : Prop) [Decidable p] (h : ¬ p) : decide p = false := by
  simpa using h

/-! ## 第 137 条：获取信息、参与监督权利与主管部门职责 -/

@[legal_model, legal_non_action] inductive RightsHolder where
  | citizen
  | legalPerson
  | otherOrganization
  deriving DecidableEq

@[legal_model] def rightsHolders137 : LegalModel (List RightsHolder) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 137 "1"
        "公民、法人和其他组织依法享有获取生态环境信息、参与和监督生态环境保护的权利。"
     methods := [.literal]
     conclusion := "本款明列公民、法人和其他组织为获取生态环境信息、参与和监督生态环境保护的权利主体。"
     scopeNote := "只列本款三类权利主体；不把该列举扩大为任何主体均可无条件获取全部信息，也不以未列主体否定其他法源规定的权利。"
     externalFacts := ["具体主张者是否属于公民、法人或者其他组织。"] },
   [.citizen, .legalPerson, .otherOrganization]⟩

@[legal_model] def rightsHolders137Map : LegalModel.EnumerationMapping rightsHolders137 :=
  { entries := [("公民", [.citizen]),
                ("法人", [.legalPerson]),
                ("其他组织", [.otherOrganization])] }

@[legal_auxiliary "三值逻辑：按137条主体枚举求已确证权利主体是否存在，供权利与举报权模型复用"]
private def anyRightsHolder (status : RightsHolder → FactStatus) : FactStatus :=
  rightsHolders137.expected.foldr (fun h acc => (status h).or acc) .negated

@[legal_model] structure Art137Rights where
  accessEnvironmentalInformation : FactStatus
  participateAndSupervise : FactStatus

/-- 第137条第1款。`holder` 为实际主张者对各主体类别的核定状态，`lawful`
表示“依法”所需的具体法定条件与边界已满足。未核定即保持未定，不推定为享有。 -/
@[legal_model] def art137Rights :
    LegalModel ((RightsHolder → FactStatus) → FactStatus → Art137Rights) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 137 "1"
        "公民、法人和其他组织依法享有获取生态环境信息、参与和监督生态环境保护的权利。"
     methods := [.literal, .systematic]
     conclusion := "公民、法人和其他组织在依法范围内享有获取生态环境信息、参与和监督生态环境保护的权利；两项权利并列，不互相替代。"
     scopeNote := "只判断本款法定权利主体与“依法”条件的对应关系；不创设无条件的信息获取权，不以本款直接推出私法义务或禁止。"
     externalFacts := ["实际主张者属于哪一法定权利主体；具体权利行使的法定条件、范围与限制（“依法”）由外部核定。"] },
   fun holder lawful =>
     let scope := anyRightsHolder holder
     { accessEnvironmentalInformation := scope.and lawful
       participateAndSupervise := scope.and lawful }⟩

theorem art137Rights_iff (holder : RightsHolder → FactStatus) (lawful : FactStatus) :
    (art137Rights.expected holder lawful).accessEnvironmentalInformation = .established ↔
      (holder .citizen = .established ∨ holder .legalPerson = .established ∨
        holder .otherOrganization = .established) ∧ lawful = .established := by
  simp [art137Rights, anyRightsHolder, rightsHolders137, FactStatus.and_eq_established_iff,
    or_est, List.foldr]

@[legal_model] structure Art137DutyFacts where
  supervisingDepartment : FactStatus
  informationDisclosed : FactStatus
  participationProcedureImproved : FactStatus
  facilitationProvided : FactStatus

/-- 第137条第2款。公权力职责违反：主体属于负有生态环境保护监督管理职责的部门，
且依法公开生态环境信息、完善公众参与程序、为参与和监督提供便利中任一未履行。
成立仅表示部门职责违反，不是私人禁止。 -/
@[legal_model] def art137SupervisoryDutyBreach :
    LegalModel (Art137DutyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 137 "2"
        "负有生态环境保护监督管理职责的部门应当依法公开生态环境信息、完善公众参与程序，为公民、法人和其他组织参与和监督生态环境保护提供便利。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 137 "1"
          "公民、法人和其他组织依法享有获取生态环境信息、参与和监督生态环境保护的权利。",
          .relatedProvision, "第1款权利主体与第2款部门义务相互对应。"⟩]
     conclusion := "负有生态环境保护监督管理职责的部门须依法公开生态环境信息、完善公众参与程序并为权利主体参与和监督提供便利；任一未履行即公权力职责违反。"
     scopeNote := "只判断部门第2款职责是否违反，不将部门不作为转写为公民、法人或其他组织的私人禁止；不判断具体责任形式或诉讼资格。"
     externalFacts := ["主体是否属于负有生态环境保护监督管理职责的部门；信息是否依法公开；公众参与程序是否完善；参与和监督便利是否提供。"] },
   fun f =>
     let duties := f.informationDisclosed.and
       (f.participationProcedureImproved.and f.facilitationProvided)
     f.supervisingDepartment.and duties.not⟩

theorem art137SupervisoryDutyBreach_iff (f : Art137DutyFacts) :
    art137SupervisoryDutyBreach.expected f = .established ↔
      f.supervisingDepartment = .established ∧
        (f.informationDisclosed = .negated ∨
         f.participationProcedureImproved = .negated ∨
         f.facilitationProvided = .negated) := by
  simp only [art137SupervisoryDutyBreach]
  rw [FactStatus.and_eq_established_iff, not_est, and_neg, and_neg]

/-- 非主管部门不承担第137条第2款公权力职责；证明该输出不是私人禁止。 -/
theorem art137_department_only (f : Art137DutyFacts) :
    art137SupervisoryDutyBreach.expected
      { f with supervisingDepartment := .negated } = .negated := by
  rfl

/-! ## 第 138 条：生态环境信息发布与依法公开职责 -/

@[legal_model, legal_non_action] inductive DepartmentDisclosureCategory where
  | environmentalQuality
  | environmentalMonitoring
  | suddenEnvironmentalEvent
  | administrativeLicense
  | administrativePenalty
  deriving DecidableEq

@[legal_model] def departmentDisclosureCategories138 :
    LegalModel (List DepartmentDisclosureCategory) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 138 "2"
        "负有生态环境保护监督管理职责的部门应当依法公开生态环境质量、生态环境监测、突发生态环境事件以及生态环境行政许可、行政处罚等信息。"
     methods := [.literal]
     conclusion := "第138条第2款明列生态环境质量、生态环境监测、突发生态环境事件、行政许可、行政处罚五类公开事项，并以“等”保留其他依法应公开信息。"
     scopeNote := "只列本款明示事项；不封闭“等信息”的开放范围，也不把本款当成私人义务。"
     externalFacts := ["各明列事项是否属于该部门依法应公开范围；其他依法应公开信息的具体范围。"] },
   [.environmentalQuality, .environmentalMonitoring, .suddenEnvironmentalEvent,
    .administrativeLicense, .administrativePenalty]⟩

@[legal_model] def departmentDisclosureCategories138Map :
    LegalModel.EnumerationMapping departmentDisclosureCategories138 :=
  { entries := [("生态环境质量", [.environmentalQuality]),
                ("生态环境监测", [.environmentalMonitoring]),
                ("突发生态环境事件", [.suddenEnvironmentalEvent]),
                ("生态环境行政许可", [.administrativeLicense]),
                ("行政处罚", [.administrativePenalty])] }

@[legal_model] structure Art138ReleaseFacts where
  stateCouncilEcoDepartment : FactStatus
  nationalQualityReleased : FactStatus
  keySourceMonitoringReleased : FactStatus
  otherMajorInfoDue : FactStatus
  otherMajorInfoReleased : FactStatus
  provincialOrAboveEcoDepartment : FactStatus
  bulletinDue : FactStatus
  bulletinIssued : FactStatus

@[legal_model] structure Art138ReleaseAssessment where
  unifiedReleaseBreach : FactStatus
  periodicBulletinBreach : FactStatus

/-- 第138条第1款。国务院生态环境主管部门统一发布国家生态环境质量、重点污染源
监测信息及其他重大生态环境信息；省级以上人民政府生态环境主管部门定期发布
生态环境状况公报。两项发布职责分别输出；定期发布的期限未由本条固定，由外部核定。 -/
@[legal_model] def art138ReleaseDuties :
    LegalModel (Art138ReleaseFacts → Art138ReleaseAssessment) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 138 "1"
        "国务院生态环境主管部门统一发布国家生态环境质量、重点污染源监测信息及其他重大生态环境信息。省级以上人民政府生态环境主管部门定期发布生态环境状况公报。"
     methods := [.literal]
     conclusion := "国务院生态环境主管部门统一发布国家生态环境质量、重点污染源监测信息及其他重大生态环境信息；省级以上人民政府生态环境主管部门定期发布生态环境状况公报。未履行任一发布职责即公权力职责违反。"
     scopeNote := "只判断第1款两类发布职责；不自行补写“其他重大生态环境信息”清单或“定期”的具体周期，不将部门职责转写为私人禁止。"
     externalFacts := ["是否属于国务院生态环境主管部门或省级以上人民政府生态环境主管部门；三类国家信息是否发布；其他重大生态环境信息是否应由该部门发布及是否发布；公报发布周期是否届满及是否发布。"] },
   fun f =>
     let otherCompliance := f.otherMajorInfoDue.not.or f.otherMajorInfoReleased
     let unifiedCompliance := f.nationalQualityReleased.and
       (f.keySourceMonitoringReleased.and otherCompliance)
     let bulletinCompliance := f.bulletinDue.not.or f.bulletinIssued
     { unifiedReleaseBreach := f.stateCouncilEcoDepartment.and unifiedCompliance.not
       periodicBulletinBreach := f.provincialOrAboveEcoDepartment.and bulletinCompliance.not }⟩

theorem art138ReleaseDuties_iff (f : Art138ReleaseFacts) :
    ((art138ReleaseDuties.expected f).unifiedReleaseBreach = .established ↔
      f.stateCouncilEcoDepartment = .established ∧
        (f.nationalQualityReleased = .negated ∨
         f.keySourceMonitoringReleased = .negated ∨
         (f.otherMajorInfoDue = .established ∧ f.otherMajorInfoReleased = .negated))) ∧
    ((art138ReleaseDuties.expected f).periodicBulletinBreach = .established ↔
      f.provincialOrAboveEcoDepartment = .established ∧
        f.bulletinDue = .established ∧ f.bulletinIssued = .negated) := by
  constructor
  · simp only [art138ReleaseDuties]
    rw [FactStatus.and_eq_established_iff, not_est, and_neg, and_neg,
        implication_compliance_neg]
  · simp only [art138ReleaseDuties]
    rw [FactStatus.and_eq_established_iff, not_est, implication_compliance_neg]

@[legal_model] structure Art138DisclosureFacts where
  supervisingDepartment : FactStatus
  required : DepartmentDisclosureCategory → FactStatus
  disclosed : DepartmentDisclosureCategory → FactStatus
  otherInfoDue : FactStatus
  otherInfoDisclosed : FactStatus

/-- 第138条第2款。明列五类事项与开放“等信息”均按“依法应公开而未公开”认定；
某项不属于应公开范围时不构成违反。未核实的事项保持未定。 -/
@[legal_model] def art138DepartmentDisclosureBreach :
    LegalModel (Art138DisclosureFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 138 "2"
        "负有生态环境保护监督管理职责的部门应当依法公开生态环境质量、生态环境监测、突发生态环境事件以及生态环境行政许可、行政处罚等信息。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 138 "1"
          "国务院生态环境主管部门统一发布国家生态环境质量、重点污染源监测信息及其他重大生态环境信息。省级以上人民政府生态环境主管部门定期发布生态环境状况公报。",
          .relatedProvision, "第1款特别发布职责与第2款一般公开职责分别核定，不互相替代。"⟩]
     conclusion := "主管部门对明列五类信息及其他依法应公开信息，凡应公开而未公开即第2款公权力职责违反；明列清单不封闭“等信息”。"
     scopeNote := "只判断部门依法公开职责的违反，不把部门不作为转写为私人禁止；不决定具体公开方式、平台、时限或责任形式。"
     externalFacts := ["主体是否属于负有生态环境保护监督管理职责的部门；各明列事项是否属于该部门依法应公开范围且未公开；其他依法应公开信息是否应公开且未公开。"] },
   fun f =>
     let listedConditions := departmentDisclosureCategories138.expected.map fun c =>
       (f.required c).not.or (f.disclosed c)
     let otherCondition := f.otherInfoDue.not.or f.otherInfoDisclosed
     f.supervisingDepartment.and
       (FactStatus.all (listedConditions ++ [otherCondition])).not⟩

theorem art138DepartmentDisclosureBreach_iff (f : Art138DisclosureFacts) :
    art138DepartmentDisclosureBreach.expected f = .established ↔
      f.supervisingDepartment = .established ∧
        ((∃ c ∈ departmentDisclosureCategories138.expected,
            f.required c = .established ∧ f.disclosed c = .negated) ∨
         (f.otherInfoDue = .established ∧ f.otherInfoDisclosed = .negated)) := by
  simp only [art138DepartmentDisclosureBreach]
  rw [FactStatus.and_eq_established_iff, all_compliance_not_est]
  constructor
  · rintro ⟨hdept, hneg⟩
    obtain ⟨v, hv, hvneg⟩ := hneg
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
      exact ⟨hdept, Or.inl ⟨c, hc, (implication_compliance_neg _ _).mp hvneg⟩⟩
    · simp only [List.mem_singleton] at hv
      rw [hv] at hvneg
      exact ⟨hdept, Or.inr ((implication_compliance_neg _ _).mp hvneg)⟩
  · rintro ⟨hdept, h | h⟩
    · obtain ⟨c, hc, hcneg⟩ := h
      refine ⟨hdept, ?_⟩
      refine ⟨_, ?_, (implication_compliance_neg _ _).mpr hcneg⟩
      exact List.mem_append.mpr
        (Or.inl (List.mem_map.mpr ⟨c, hc, rfl⟩))
    · refine ⟨hdept, ?_⟩
      refine ⟨_, ?_, (implication_compliance_neg _ _).mpr h⟩
      exact List.mem_append.mpr (Or.inr (by simp))

/-! ## 第 139 条：协调沟通与公开信息准确一致 -/

@[legal_model] structure Art139Facts where
  supervisingDepartment : FactStatus
  coordinated : FactStatus
  accurate : FactStatus
  consistent : FactStatus

/-- 第139条。主管部门应加强协调沟通并保证公开信息准确一致；协调沟通与准确一致
分别作为义务要素核对，任一未履行即公权力职责违反。 -/
@[legal_model] def art139AccuracyBreach : LegalModel (Art139Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 139 "1"
        "负有生态环境保护监督管理职责的部门应当加强协调沟通，保证公开的生态环境信息准确一致。"
     methods := [.literal]
     conclusion := "负有生态环境保护监督管理职责的部门须加强协调沟通，并保证公开的生态环境信息准确、一致；任一要素未满足即职责违反。"
     scopeNote := "只判断第139条部门职责；不把“协调沟通”细化为固定会议、平台或频率，也不将其转写为私人禁止。"
     externalFacts := ["主体是否属于负有生态环境保护监督管理职责的部门；是否加强协调沟通；公开信息是否准确；公开信息是否一致。"] },
   fun f =>
     let compliance := f.coordinated.and (f.accurate.and f.consistent)
     f.supervisingDepartment.and compliance.not⟩

theorem art139AccuracyBreach_iff (f : Art139Facts) :
    art139AccuracyBreach.expected f = .established ↔
      f.supervisingDepartment = .established ∧
        (f.coordinated = .negated ∨ f.accurate = .negated ∨
         f.consistent = .negated) := by
  simp only [art139AccuracyBreach]
  rw [FactStatus.and_eq_established_iff, not_est, and_neg, and_neg]

/-! ## 第 140 条：自愿公开激励与企业依法披露义务 -/

@[legal_model, legal_non_action] inductive DiscloserKind where
  | enterprise
  | publicInstitution
  | otherProducerOperator
  deriving DecidableEq

@[legal_model] def voluntaryDisclosers140 : LegalModel (List DiscloserKind) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 140 "1"
        "国家鼓励企业事业单位和其他生产经营者自愿公开相关生态环境信息。"
     methods := [.literal]
     conclusion := "第140条第1款鼓励自愿公开的主体包括企业事业单位和其他生产经营者；“企业事业单位”分列企业与事业单位。"
     scopeNote := "只列鼓励自愿公开的主体类别；不将鼓励事项转为强制披露义务，也不为未自愿公开设定禁止或处罚。"
     externalFacts := ["主体是否属于企业、事业单位或其他生产经营者。"] },
   [.enterprise, .publicInstitution, .otherProducerOperator]⟩

@[legal_model] def voluntaryDisclosers140Map :
    LegalModel.EnumerationMapping voluntaryDisclosers140 :=
  { entries := [("企业事业单位", [.enterprise, .publicInstitution]),
                ("其他生产经营者", [.otherProducerOperator])] }

/-- 第140条第1款鼓励性规范。`established` 表示该主体属于国家鼓励、引导自愿公开的
范围；不表示其已负有强制披露义务，也不表示不公开即违法。 -/
@[legal_model] def art140VoluntaryDisclosure : LegalModel (DiscloserKind → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 140 "1"
        "国家鼓励企业事业单位和其他生产经营者自愿公开相关生态环境信息。"
     methods := [.literal]
     conclusion := "国家鼓励企业事业单位和其他生产经营者自愿公开相关生态环境信息；该款为鼓励性规范，不产生强制披露义务或对未公开的禁止。"
     scopeNote := "仅核主体是否落入鼓励范围，不把鼓励写成义务或私人禁止；强制披露仅由第2款及其他法源另行判断。"
     externalFacts := ["主体类别是否属于企业、事业单位或其他生产经营者；自愿公开的相关生态环境信息范围。"] },
   fun _ => .established⟩

theorem art140VoluntaryDisclosure_iff (k : DiscloserKind) :
    art140VoluntaryDisclosure.expected k = .established := by
  cases k <;> rfl

@[legal_model, legal_non_action] inductive EnterpriseDisclosureCategory where
  | pollutantDischargeInfo
  | greenhouseGasInfo
  deriving DecidableEq

@[legal_model] def enterpriseDisclosureCategories140 :
    LegalModel (List EnterpriseDisclosureCategory) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 140 "2"
        "实行排污许可重点管理和其他法定的应当披露生态环境信息的企业事业单位和其他生产经营者，应当依法及时、真实、准确、完整披露污染物排放信息、温室气体排放信息等生态环境信息。"
     methods := [.literal]
     conclusion := "第140条第2款明列污染物排放信息、温室气体排放信息两类应披露信息，并以“等”保留其他依法应披露生态环境信息。"
     scopeNote := "只列明示信息类别；不封闭“等生态环境信息”，不自行补充法定披露清单。"
     externalFacts := ["污染物排放信息、温室气体排放信息及其他依法应披露信息的具体范围。"] },
   [.pollutantDischargeInfo, .greenhouseGasInfo]⟩

@[legal_model] def enterpriseDisclosureCategories140Map :
    LegalModel.EnumerationMapping enterpriseDisclosureCategories140 :=
  { entries := [("污染物排放信息", [.pollutantDischargeInfo]),
                ("温室气体排放信息", [.greenhouseGasInfo])] }

@[legal_model] structure Art140MandatoryFacts where
  keyPermitManagement : FactStatus
  otherStatutorilyRequired : FactStatus
  pollutantDisclosed : FactStatus
  greenhouseGasDisclosed : FactStatus
  otherInfoRequired : FactStatus
  otherInfoDisclosed : FactStatus
  timely : FactStatus
  truthful : FactStatus
  accurate : FactStatus
  complete : FactStatus
  statutoryException : FactStatus

/-- 第140条第2款强制披露义务。`exceptionCovers` 是解释读法选择而非案件事实：
`false` 按本款文字不因其他法源不予公开情形直接免责；`true` 将“依法”读为并入
其他法律、法规、国家规定的不予公开例外。两读法并列保留，均待法学复核。 -/
@[legal_model] def art140MandatoryDisclosureBreach :
    LegalModel (Bool → Art140MandatoryFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 140 "2"
        "实行排污许可重点管理和其他法定的应当披露生态环境信息的企业事业单位和其他生产经营者，应当依法及时、真实、准确、完整披露污染物排放信息、温室气体排放信息等生态环境信息。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 51 "1"
          "负有生态环境保护监督管理职责的部门有权依法对污染环境、破坏生态等的企业事业单位和其他生产经营者以及生态环境技术服务机构等进行现场检查。被检查者应当如实反映情况，提供必要的资料。实施现场检查的部门及其工作人员应当为被检查者保守商业秘密、个人隐私和个人信息。",
          .relatedProvision, "第51条规定现场检查中的商业秘密、个人隐私和个人信息保密；是否及于第140条披露义务由外部核定。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 90 "1"
          "专项规划的编制机关对可能造成不良生态环境影响并直接涉及公众生态环境权益的规划，应当在该规划草案报送审批前，举行论证会、听证会，或者采取其他形式，征求有关单位、专家和公众对生态环境影响报告书草案的意见。但是，国家规定不予公开的情形除外。",
          .relatedProvision, "第90条为专项规划环评公开规定明确“国家规定不予公开的情形除外”；本案仅作例外解释背景，不重复建模环评。"⟩]
     conclusion := "实行排污许可重点管理和其他法定的应当披露生态环境信息的企业事业单位和其他生产经营者，须依法及时、真实、准确、完整披露污染物排放信息、温室气体排放信息等生态环境信息；任一法定信息未披露或任一质量要求不满足即义务违反。“依法”与不予公开例外范围保留两种待复核读法。"
     scopeNote := "只判断第140条第2款企业事业单位和其他生产经营者披露义务违反；不把主管部门职责或第1款鼓励写成私人禁止，不自行封闭“等生态环境信息”或“依法”的外延。`exceptionCovers` 只表示读法，不是事实输入。"
     assumptions := ["读法 false：第140条第2款未显式设不予公开例外，`statutoryException` 不直接阻却本款义务违反。读法 true：“依法”并入其他法源的不予公开例外，`statutoryException` 成立时本款义务不构成违反。"]
     externalFacts := ["主体是否实行排污许可重点管理或属于其他法定的应当披露生态环境信息的主体；污染物排放信息、温室气体排放信息及开放“等”信息是否应披露、已披露；披露是否及时、真实、准确、完整；是否存在其他法律、法规、国家规定的不予公开情形及其是否覆盖本案信息。"] },
   fun exceptionCovers f =>
     let inScope := f.keyPermitManagement.or f.otherStatutorilyRequired
     let contentCompliance := f.pollutantDisclosed.and
       (f.greenhouseGasDisclosed.and
         (f.otherInfoRequired.not.or f.otherInfoDisclosed))
     let qualityCompliance := f.timely.and
       (f.truthful.and (f.accurate.and f.complete))
     let baseCompliance := contentCompliance.and qualityCompliance
     let breach := match exceptionCovers with
       | false => baseCompliance.not
       | true => f.statutoryException.not.and baseCompliance.not
     inScope.and breach⟩

/-- 第140条第2款读法 false（按本款文字）：主体在范围内，且任一应披露信息未披露
或及时、真实、准确、完整任一质量要求未满足即违反。 -/
theorem art140MandatoryDisclosureBreach_literal_iff (f : Art140MandatoryFacts) :
    art140MandatoryDisclosureBreach.expected false f = .established ↔
      (f.keyPermitManagement = .established ∨
        f.otherStatutorilyRequired = .established) ∧
        (f.pollutantDisclosed = .negated ∨
         f.greenhouseGasDisclosed = .negated ∨
         (f.otherInfoRequired = .established ∧ f.otherInfoDisclosed = .negated) ∨
         f.timely = .negated ∨ f.truthful = .negated ∨
         f.accurate = .negated ∨ f.complete = .negated) := by
  simp only [art140MandatoryDisclosureBreach]
  rw [FactStatus.and_eq_established_iff, or_est, not_est, and_neg, and_neg,
      and_neg, and_neg, and_neg, and_neg, implication_compliance_neg]
  simp [or_assoc]

/-- 第140条第2款读法 true（并入法定不予公开例外）：除上述范围与披露瑕疵外，
还要求不存在覆盖本案的法定不予公开情形。 -/
theorem art140MandatoryDisclosureBreach_exception_iff (f : Art140MandatoryFacts) :
    art140MandatoryDisclosureBreach.expected true f = .established ↔
      (f.keyPermitManagement = .established ∨
        f.otherStatutorilyRequired = .established) ∧
        f.statutoryException = .negated ∧
        (f.pollutantDisclosed = .negated ∨
         f.greenhouseGasDisclosed = .negated ∨
         (f.otherInfoRequired = .established ∧ f.otherInfoDisclosed = .negated) ∨
         f.timely = .negated ∨ f.truthful = .negated ∨
         f.accurate = .negated ∨ f.complete = .negated) := by
  simp only [art140MandatoryDisclosureBreach]
  rw [FactStatus.and_eq_established_iff, or_est, FactStatus.and_eq_established_iff,
      not_est, not_est, and_neg, and_neg, and_neg, and_neg, and_neg, and_neg,
      implication_compliance_neg]
  simp [or_assoc]

/-- 合成对照事实：仅用于证明两种例外读法分歧，不是独立法律规则或真实个案。 -/
@[legal_auxiliary "合成对照事实，仅用于比较第140条第2款两种读法，不是独立法律规则"]
private def art140ExceptionWitness : Art140MandatoryFacts :=
  { keyPermitManagement := .established
    otherStatutorilyRequired := .negated
    pollutantDisclosed := .negated
    greenhouseGasDisclosed := .established
    otherInfoRequired := .negated
    otherInfoDisclosed := .established
    timely := .established
    truthful := .established
    accurate := .established
    complete := .established
    statutoryException := .established }

/-- 在同一案件事实下，不并入例外读法认定违反，并入例外读法认定不违反；
两读法并列保留，不指定优先解释。 -/
theorem art140ExceptionReadings_diverge :
    art140MandatoryDisclosureBreach.expected false art140ExceptionWitness = .established ∧
    art140MandatoryDisclosureBreach.expected true art140ExceptionWitness = .negated := by
  decide

/-- 第140条第2款“依法”与不予公开例外范围的两种候选解释，均未经有权解释确认。 -/
@[legal_model] def art140ExceptionCandidates :
    LegalModel (Bool → Interpretation.Candidate Art140MandatoryFacts) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 140 "2"
        "实行排污许可重点管理和其他法定的应当披露生态环境信息的企业事业单位和其他生产经营者，应当依法及时、真实、准确、完整披露污染物排放信息、温室气体排放信息等生态环境信息。"
     methods := [.literal, .systematic]
     conclusion := "第140条第2款“依法”是否并入其他法源的不予公开例外，存在按本款文字独立适用与例外并入两种候选读法。"
     scopeNote := "只比较不予公开例外是否阻却第140条第2款披露义务违反，不判断其他条款的例外范围或具体信息类别。"
     assumptions := ["候选状态均为 unverified，尚未获有权解释确认，不进入现行规则集。"]
     externalFacts := ["是否存在其他法律、法规、国家规定的不予公开情形及其是否覆盖争议信息。"] },
   fun exceptionCovers => {
     id := if exceptionCovers then "ecology-140-exception-aware" else "ecology-140-literal-no-exception"
     provisionId := "cn_07_001:2026-08-15:140.2"
     methods := if exceptionCovers then [.literal, .systematic] else [.literal]
     basis := { kind := .statutoryText
                sourceTitle := "中华人民共和国生态环境法典第一百四十条第二款"
                effectiveDate := some 20260815
                scopeNote := if exceptionCovers then
                  "将“依法”读为并入其他法源的不得公开情形。" else
                  "按第140条第2款文字独立适用，不因其他法源不予公开情形直接免责。" }
     status := .unverified
     applies := fun _ => True
     holds := fun f => art140MandatoryDisclosureBreach.expected exceptionCovers f = .established }⟩

theorem art140ExceptionCandidates_pending :
    (art140ExceptionCandidates.expected false).isCurrent = false ∧
    (art140ExceptionCandidates.expected true).isCurrent = false := by
  simp [art140ExceptionCandidates, Interpretation.Candidate.isCurrent,
    Interpretation.CandidateStatus.inCurrentRuleSet]

theorem art140ExceptionCandidates_metadata :
    (art140ExceptionCandidates.expected false).methods = [.literal] ∧
    (art140ExceptionCandidates.expected true).methods = [.literal, .systematic] ∧
    (art140ExceptionCandidates.expected false).basis.effectiveDate = some 20260815 ∧
    (art140ExceptionCandidates.expected true).basis.effectiveDate = some 20260815 ∧
    art140ExceptionCandidates.provision.article = ArticleId.ordinary 140 := by
  decide

/-! ## 第 141 条：公众参与的原则与鼓励引导 -/

@[legal_model, legal_non_action] inductive ParticipationPrinciple where
  | lawful
  | orderly
  | voluntary
  | convenient
  deriving DecidableEq

@[legal_model] def participationPrinciples141 : LegalModel (List ParticipationPrinciple) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 141 "1"
        "国家鼓励、引导公民、法人和其他组织按照依法、有序、自愿、便利的原则，参与生态环境保护。"
     methods := [.literal]
     conclusion := "第141条明列依法、有序、自愿、便利四项公众参与原则。"
     scopeNote := "只列本款四项原则；原则是引导与规范参与的准则，不单独转为私人制裁或禁止。" },
   [.lawful, .orderly, .voluntary, .convenient]⟩

@[legal_model] def participationPrinciples141Map :
    LegalModel.EnumerationMapping participationPrinciples141 :=
  { entries := [("依法", [.lawful]), ("有序", [.orderly]),
                ("自愿", [.voluntary]), ("便利", [.convenient])] }

/-- 第141条鼓励引导范围。`established` 表示该主体属于国家鼓励、引导参与的范围；
不表示未参与即违法，也不为参与附加行政许可条件。 -/
@[legal_model] def art141Encouragement : LegalModel (RightsHolder → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 141 "1"
        "国家鼓励、引导公民、法人和其他组织按照依法、有序、自愿、便利的原则，参与生态环境保护。"
     methods := [.literal]
     conclusion := "国家鼓励、引导公民、法人和其他组织按照四项原则参与生态环境保护；属鼓励引导性规范，不是强制参与义务或私人禁止。"
     scopeNote := "只确认三类主体均在鼓励引导范围内，不判断具体参与行为是否合乎四项原则或是否产生其他法律责任。"
     externalFacts := ["主体是否属于公民、法人或其他组织；具体参与行为及是否符合四项原则由外部核定。"] },
   fun _ => .established⟩

theorem art141Encouragement_iff (h : RightsHolder) :
    art141Encouragement.expected h = .established := by
  cases h <;> rfl

/-! ## 第 143 条：规划、标准与环评中的公众参与程序 -/

@[legal_model] structure Art143Facts where
  planningPreparation : FactStatus
  standardFormulation : FactStatus
  environmentalImpactAssessment : FactStatus
  otherWork : FactStatus
  lawfullyConducted : FactStatus
  hearingHeld : FactStatus
  publicCommentOpened : FactStatus
  otherLawfulMethod : FactStatus
  participationRightGuaranteed : FactStatus

/-- 第143条。编制规划、制定标准、开展环评等工作，须依法采取听证会、公开征求意见
等方式，并保障公众参与权利；四种工作类别与三种方式类别中“等”均保持开放外部核定。
举行听证会、公开征求意见、其他合法方式任一即可，不要求全部并用；但未依法进行、
未采取任一合法方式或未保障参与权利，均构成程序义务违反。 -/
@[legal_model] def art143ParticipationBreach :
    LegalModel (Art143Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 143 "1"
        "编制生态环境领域的规划、制定生态环境领域的标准、开展生态环境影响评价等工作，应当依法采取举行听证会、公开征求意见等方式，保障公众参与生态环境保护的权利。"
     methods := [.literal]
     conclusion := "规划编制、标准制定、环境影响评价及其他法定工作，须依法采取听证会、公开征求意见或其他合法方式，并保障公众参与权利；任一义务要素未满足即程序义务违反。"
     scopeNote := "只判断第143条公众参与程序义务；不判断规划、标准或环评的实体审批结论，不要求多种方式同时并用，也不把“等”封闭为仅限听证和公开征求意见。"
     externalFacts := ["是否属于编制规划、制定标准、开展环评或其他法定工作；是否依法进行；是否举行听证会、公开征求意见或采取其他合法方式；公众参与权利是否得到保障；“等”所涉其他工作或方式由外部核定。"] },
   fun f =>
     let activity := f.planningPreparation.or
       (f.standardFormulation.or
         (f.environmentalImpactAssessment.or f.otherWork))
     let methods := f.hearingHeld.or
       (f.publicCommentOpened.or f.otherLawfulMethod)
     let compliance := f.lawfullyConducted.and
       (methods.and f.participationRightGuaranteed)
     activity.and compliance.not⟩

theorem art143ParticipationBreach_iff (f : Art143Facts) :
    art143ParticipationBreach.expected f = .established ↔
      (f.planningPreparation = .established ∨
        f.standardFormulation = .established ∨
        f.environmentalImpactAssessment = .established ∨
        f.otherWork = .established) ∧
        (f.lawfullyConducted = .negated ∨
         (f.hearingHeld = .negated ∧ f.publicCommentOpened = .negated ∧
          f.otherLawfulMethod = .negated) ∨
         f.participationRightGuaranteed = .negated) := by
  simp only [art143ParticipationBreach]
  rw [FactStatus.and_eq_established_iff, not_est, or_est, or_est, or_est,
      and_neg, and_neg, or_neg, or_neg]

/-! ## 第 144 条：鼓励公众监督生态环境保护公共事务 -/

/-- 第144条鼓励监督范围。`established` 表示该主体属于国家鼓励监督的范围；
不表示未监督即违法。 -/
@[legal_model] def art144Encouragement : LegalModel (RightsHolder → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 144 "1"
        "国家鼓励公民、法人和其他组织对生态环境保护公共事务进行监督。"
     methods := [.literal]
     conclusion := "国家鼓励公民、法人和其他组织对生态环境保护公共事务进行监督；属鼓励性规范，不设强制监督义务或私人禁止。"
     scopeNote := "只确认三类主体属于鼓励监督范围；具体监督方式、渠道与法律责任由其他条款另行判断。"
     externalFacts := ["主体是否属于公民、法人或其他组织；具体监督事项与方式由外部核定。"] },
   fun _ => .established⟩

theorem art144Encouragement_iff (h : RightsHolder) :
    art144Encouragement.expected h = .established := by
  cases h <;> rfl

/-! ## 第 145 条：举报渠道职责与举报权利 -/

@[legal_model] structure Art145ChannelFacts where
  supervisingDepartment : FactStatus
  phonePublished : FactStatus
  emailPublished : FactStatus
  otherChannelPublished : FactStatus
  convenient : FactStatus

/-- 第145条第1款。主管部门公布举报电话、电子邮箱等高效便捷渠道，方便公众举报。
电话、电子邮箱及其他渠道为示例性并列方式，公布任一渠道且高效便捷即可；但主管部门
负有公布义务，未公布任何渠道或渠道不便捷即公权力职责违反。 -/
@[legal_model] def art145ChannelDutyBreach :
    LegalModel (Art145ChannelFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 145 "1"
        "负有生态环境保护监督管理职责的部门应当公布举报电话、电子邮箱等高效便捷的举报渠道，方便公众举报。"
     methods := [.literal]
     conclusion := "主管部门应公布举报电话、电子邮箱等高效便捷渠道；未公布任一渠道或渠道不高效便捷即职责违反。"
     scopeNote := "只判断第1款公权力职责；不将部门未公布渠道转写为私人禁止；不封闭“等高效便捷的举报渠道”，不要求电话与电子邮箱必须同时公布。"
     externalFacts := ["主体是否属于负有生态环境保护监督管理职责的部门；是否公布举报电话、电子邮箱或其他举报渠道；所公布渠道是否高效便捷。"] },
   fun f =>
     let channel := f.phonePublished.or
       (f.emailPublished.or f.otherChannelPublished)
     let compliance := channel.and f.convenient
     f.supervisingDepartment.and compliance.not⟩

theorem art145ChannelDutyBreach_iff (f : Art145ChannelFacts) :
    art145ChannelDutyBreach.expected f = .established ↔
      f.supervisingDepartment = .established ∧
        ((f.phonePublished = .negated ∧ f.emailPublished = .negated ∧
          f.otherChannelPublished = .negated) ∨
         f.convenient = .negated) := by
  simp only [art145ChannelDutyBreach]
  rw [FactStatus.and_eq_established_iff, not_est, and_neg, or_neg, or_neg]

@[legal_model, legal_non_action] inductive ReportableConduct where
  | pollutesEnvironment
  | damagesEcology
  deriving DecidableEq

@[legal_model] def reportableConducts145 : LegalModel (List ReportableConduct) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 145 "2"
        "公民、法人和其他组织发现任何单位和个人有污染环境、破坏生态等行为的，有权向负有生态环境保护监督管理职责的部门举报。"
     methods := [.literal]
     conclusion := "第145条第2款明列污染环境、破坏生态两类举报对象行为，并以“等”保留其他行为。"
     scopeNote := "只列明示两类行为；不封闭“等行为”，也不把举报权写成强制举报义务。" },
   [.pollutesEnvironment, .damagesEcology]⟩

@[legal_model] def reportableConducts145Map :
    LegalModel.EnumerationMapping reportableConducts145 :=
  { entries := [("污染环境", [.pollutesEnvironment]),
                ("破坏生态", [.damagesEcology])] }

/-- 第145条第2款举报权。`established` 表示在权利主体发现法定可举报行为时，
向主管部门举报的权利成立；该款未要求必须举报，不举报不产生违反。 -/
@[legal_model] def art145ReportRight :
    LegalModel ((RightsHolder → FactStatus) → (ReportableConduct → FactStatus) →
      FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 145 "2"
        "公民、法人和其他组织发现任何单位和个人有污染环境、破坏生态等行为的，有权向负有生态环境保护监督管理职责的部门举报。"
     methods := [.literal]
     conclusion := "公民、法人和其他组织发现污染环境、破坏生态等行为时，有权向负有生态环境保护监督管理职责的部门举报；举报资格以主体和发现法定可举报行为为前提。"
     scopeNote := "只判断举报权利的成立条件；举报是权利而非强制义务，不举报不构成违反，也不判断举报后处理程序。"
     externalFacts := ["举报人是否属于公民、法人或其他组织；是否发现污染环境、破坏生态或其他法定可举报行为。"] },
   fun holders conducts otherConduct =>
     let holderExists := anyRightsHolder holders
     let conductExists := reportableConducts145.expected.foldr
       (fun c acc => (conducts c).or acc) otherConduct
     holderExists.and conductExists⟩

theorem art145ReportRight_iff (holders : RightsHolder → FactStatus)
    (conducts : ReportableConduct → FactStatus) (otherConduct : FactStatus) :
    art145ReportRight.expected holders conducts otherConduct = .established ↔
      (holders .citizen = .established ∨ holders .legalPerson = .established ∨
        holders .otherOrganization = .established) ∧
        (conducts .pollutesEnvironment = .established ∨
         conducts .damagesEcology = .established ∨
         otherConduct = .established) := by
  simp [art145ReportRight, anyRightsHolder, rightsHolders137,
    reportableConducts145, FactStatus.and_eq_established_iff, or_est, List.foldr]

@[legal_model, legal_non_action] inductive OfficialReportRecipient where
  | superiorOrgan
  | supervisoryOrgan
  deriving DecidableEq

@[legal_model] def officialReportRecipients145 :
    LegalModel (List OfficialReportRecipient) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 145 "3"
        "公民、法人和其他组织发现地方各级人民政府或者负有生态环境保护监督管理职责的部门、机构不依法履行职责的，有权向其上级机关或者监察机关举报。"
     methods := [.literal]
     conclusion := "第145条第3款明列上级机关、监察机关两类受理举报对象。"
     scopeNote := "只列本款两类受理机关；不判断具体个案中何者为上级机关或监察机关，也不把受理机关限缩为单一机关。" },
   [.superiorOrgan, .supervisoryOrgan]⟩

@[legal_model] def officialReportRecipients145Map :
    LegalModel.EnumerationMapping officialReportRecipients145 :=
  { entries := [("上级机关", [.superiorOrgan]),
                ("监察机关", [.supervisoryOrgan])] }

/-- 第145条第3款对公权力不履职的举报权。`officialNonPerformance` 表示地方各级
人民政府或者负有生态环境保护监督管理职责的部门、机构不依法履行职责的事实。 -/
@[legal_model] def art145OfficialNonPerformanceReportRight :
    LegalModel ((RightsHolder → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 145 "3"
        "公民、法人和其他组织发现地方各级人民政府或者负有生态环境保护监督管理职责的部门、机构不依法履行职责的，有权向其上级机关或者监察机关举报。"
     methods := [.literal]
     conclusion := "公民、法人和其他组织发现地方各级人民政府或者负有生态环境保护监督管理职责的部门、机构不依法履行职责的，有权向上级机关或者监察机关举报。"
     scopeNote := "只判断举报权利成立条件；受理机关为上级机关或者监察机关，不把举报写成强制义务，也不判断具体机关归类和调查处理结果。"
     externalFacts := ["举报人是否属于公民、法人或其他组织；是否存在地方各级人民政府或者负有生态环境保护监督管理职责的部门、机构不依法履行职责的事实。"] },
   fun holders officialNonPerformance =>
     let holderExists := anyRightsHolder holders
     holderExists.and officialNonPerformance⟩

theorem art145OfficialNonPerformanceReportRight_iff
    (holders : RightsHolder → FactStatus) (officialNonPerformance : FactStatus) :
    art145OfficialNonPerformanceReportRight.expected holders officialNonPerformance =
        .established ↔
      (holders .citizen = .established ∨ holders .legalPerson = .established ∨
        holders .otherOrganization = .established) ∧
        officialNonPerformance = .established := by
  simp [art145OfficialNonPerformanceReportRight, anyRightsHolder, rightsHolders137,
    FactStatus.and_eq_established_iff, or_est, List.foldr]

/-! ## 第 146 条：举报处理、保密、反馈与禁止打击报复 -/

@[legal_model] structure Art146ReceivingFacts where
  receivingOrgan : FactStatus
  timelyHandled : FactStatus
  informantInfoConfidential : FactStatus
  realNameReport : FactStatus
  feedbackGiven : FactStatus

/-- 第146条第1款。接受举报的机关应及时处理并对举报人相关信息保密；对实名举报，
还应反馈处理结果等情况。匿名举报不触发反馈义务；及时处理与保密义务不因匿名而免除。 -/
@[legal_model] def art146ReceivingBreach :
    LegalModel (Art146ReceivingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 146 "1"
        "接受举报的机关应当及时处理并对举报人的相关信息予以保密；对实名举报的，应当反馈处理结果等情况。"
     methods := [.literal]
     conclusion := "接受举报的机关须及时处理并保密；对实名举报须反馈处理结果等情况。及时处理、保密或实名反馈任一义务未履行即机关职责违反。"
     scopeNote := "只判断接受举报机关的第1款职责；匿名举报不产生反馈义务，但仍享有及时处理与信息保密义务；不判断具体处理期限或反馈内容范围。"
     externalFacts := ["是否属于接受举报的机关；是否及时处理；是否对举报人相关信息保密；举报是否实名；是否反馈处理结果等情况。"] },
   fun f =>
     let baseCompliance := f.timelyHandled.and f.informantInfoConfidential
     let feedbackCompliance := f.realNameReport.not.or f.feedbackGiven
     f.receivingOrgan.and (baseCompliance.not.or feedbackCompliance.not)⟩

theorem art146ReceivingBreach_iff (f : Art146ReceivingFacts) :
    art146ReceivingBreach.expected f = .established ↔
      f.receivingOrgan = .established ∧
        ((f.timelyHandled = .negated ∨ f.informantInfoConfidential = .negated) ∨
         (f.realNameReport = .established ∧ f.feedbackGiven = .negated)) := by
  simp only [art146ReceivingBreach]
  rw [FactStatus.and_eq_established_iff, or_est, not_est, not_est,
      implication_compliance_neg, and_neg]

@[legal_model] structure Art146RetaliationFacts where
  informantReportedOwnUnit : FactStatus
  contractRetaliation : FactStatus
  otherRetaliation : FactStatus

/-- 第146条第2款。举报人举报所在单位时，该单位不得以解除、变更劳动合同、聘用合同
或其他方式打击报复。本条是明文私人禁止；仅在举报所在单位且发生打击报复时违反成立。 -/
@[legal_model] def art146RetaliationBreach :
    LegalModel (Art146RetaliationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 146 "2"
        "举报人举报所在单位的，该单位不得以解除、变更劳动合同、聘用合同，或者以其他方式对举报人进行打击报复。"
     methods := [.literal]
     conclusion := "举报人举报所在单位的，该单位不得以解除、变更劳动合同、聘用合同或者其他方式打击报复；该禁止仅在被举报单位实施打击报复行为时违反成立。"
     scopeNote := "只判断第2款私人禁止是否违反；不把第1款机关职责转为私人义务，不判断劳动合同、聘用合同效力或劳动法其他救济。"
     externalFacts := ["举报人是否举报其所在单位；是否存在解除、变更劳动合同、聘用合同形式的打击报复；是否存在其他方式的打击报复。"] },
   fun f =>
     let retaliation := f.contractRetaliation.or f.otherRetaliation
     f.informantReportedOwnUnit.and retaliation⟩

theorem art146RetaliationBreach_iff (f : Art146RetaliationFacts) :
    art146RetaliationBreach.expected f = .established ↔
      f.informantReportedOwnUnit = .established ∧
        (f.contractRetaliation = .established ∨
         f.otherRetaliation = .established) := by
  simp [art146RetaliationBreach, FactStatus.and_eq_established_iff, or_est]

/-! ## 第 1062 条第（七）项：应当依法公开而未公开的公职人员处分 -/

@[legal_model] structure Art1062Item7Facts where
  officialBody : FactStatus
  disclosureDutyEstablished : FactStatus
  failedToDisclose : FactStatus
  seriousConsequence : FactStatus

@[legal_model] structure Art1062Item7Outcome where
  disciplinaryActionTriggered : FactStatus
  aggravatedSanctionTriggered : FactStatus

/-- 第1062条第（七）项。地方各级人民政府、负有生态环境保护监督管理职责的部门、
机构有“应当依法公开生态环境信息而未公开”情形时，对负有责任的领导人员和直接责任
人员给予记过、记大过或者降级处分；造成严重后果的，给予撤职或者开除处分。本模型
只判断处分触发条件，不选择具体处分档次，也不把公职人员责任转写为私人禁止。 -/
@[legal_model] def art1062Item7Liability :
    LegalModel (Art1062Item7Facts → Art1062Item7Outcome) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 1062 "1.7"
        "（七）应当依法公开生态环境信息而未公开；"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 1062 "1"
          "地方各级人民政府、负有生态环境保护监督管理职责的部门、机构有下列情形之一的，对负有责任的领导人员和直接责任人员给予记过、记大过或者降级处分；造成严重后果的，给予撤职或者开除处分：",
          .relatedProvision, "第1062条引导句规定责任主体、处分种类与严重后果加重档次。"⟩]
     conclusion := "地方各级人民政府、负有生态环境保护监督管理职责的部门、机构应当依法公开生态环境信息而未公开的，触发对负有责任的领导人员和直接责任人员的处分；造成严重后果的，触发撤职或者开除的加重处分。"
     scopeNote := "只判断第（七）项处分触发条件；不判断具体处分档次选择、责任人员范围、公开信息范围或“严重后果”的实体标准，不把公职人员处分转写为私人禁止。"
     externalFacts := ["主体是否属于地方各级人民政府、负有生态环境保护监督管理职责的部门、机构；是否依法负有公开该生态环境信息的义务；是否未公开；是否造成严重后果。"] },
   fun f =>
     let misconduct := f.officialBody.and
       (f.disclosureDutyEstablished.and f.failedToDisclose)
     { disciplinaryActionTriggered := misconduct
       aggravatedSanctionTriggered := misconduct.and f.seriousConsequence }⟩

theorem art1062Item7_iff (f : Art1062Item7Facts) :
    ((art1062Item7Liability.expected f).disciplinaryActionTriggered = .established ↔
      f.officialBody = .established ∧
        f.disclosureDutyEstablished = .established ∧
        f.failedToDisclose = .established) ∧
    ((art1062Item7Liability.expected f).aggravatedSanctionTriggered = .established ↔
      f.officialBody = .established ∧
        f.disclosureDutyEstablished = .established ∧
        f.failedToDisclose = .established ∧
        f.seriousConsequence = .established) := by
  constructor
  · simp [art1062Item7Liability, FactStatus.and_eq_established_iff]
  · simp [art1062Item7Liability, FactStatus.and_eq_established_iff, and_assoc]

/-! ## 第 1110 条：未公开或者不如实公开的行政责任 -/

@[legal_model] structure Art1110Facts where
  coveredByDisclosureDuty : FactStatus
  pollutantInfoApplicable : FactStatus
  pollutantNotDisclosed : FactStatus
  pollutantNotTruthful : FactStatus
  greenhouseGasInfoApplicable : FactStatus
  greenhouseGasNotDisclosed : FactStatus
  greenhouseGasNotTruthful : FactStatus
  otherInfoDue : FactStatus
  otherInfoFailing : FactStatus
  refusedToCorrect : FactStatus

/-- 第1110条违反前提。违反本法规定，且污染物排放信息、温室气体排放信息或其他
依法应公开的生态环境信息存在未向社会公开或者不如实公开的情形。信息类别“等”与
“违反本法规定”的具体义务来源均保留外部核定，不自行扩张或限缩。 -/
@[legal_model] def art1110Violation : LegalModel (Art1110Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 1110 "1"
        "违反本法规定，未向社会公开或者不如实公开污染物排放信息、温室气体排放信息等生态环境信息的，由负有生态环境保护监督管理职责的部门、机构按照职责分工责令改正，处二万元以上二十万元以下的罚款；拒不改正的，责令限制生产、停产整治，并公告上述生态环境信息。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 140 "2"
          "实行排污许可重点管理和其他法定的应当披露生态环境信息的企业事业单位和其他生产经营者，应当依法及时、真实、准确、完整披露污染物排放信息、温室气体排放信息等生态环境信息。",
          .relatedProvision, "第140条第2款为企业披露义务来源之一；“违反本法规定”的具体义务来源须外部核定为第140条、第185条或其他本法规定。"⟩]
     conclusion := "违反本法规定，未向社会公开或者不如实公开污染物排放信息、温室气体排放信息等生态环境信息的，构成第1110条责任前提；明列类别与开放“等”信息分别按适用范围核定。"
     scopeNote := "只判断第1110条违反前提；不把“违反本法规定”自行限缩为第140条或不实扩张至所有信息瑕疵，不判断主管机关职责分工或具体个案处罚。"
     externalFacts := ["是否属于本法规定负有公开义务的主体与信息范围；污染物排放信息、温室气体排放信息及其他依法应公开信息是否适用；是否存在未向社会公开或者不如实公开；具体违反本法哪一公开义务由外部核定。"] },
   fun f =>
     let pollutantViolation := f.pollutantInfoApplicable.and
       (f.pollutantNotDisclosed.or f.pollutantNotTruthful)
     let greenhouseGasViolation := f.greenhouseGasInfoApplicable.and
       (f.greenhouseGasNotDisclosed.or f.greenhouseGasNotTruthful)
     let otherViolation := f.otherInfoDue.and f.otherInfoFailing
     f.coveredByDisclosureDuty.and
       (pollutantViolation.or (greenhouseGasViolation.or otherViolation))⟩

theorem art1110Violation_iff (f : Art1110Facts) :
    art1110Violation.expected f = .established ↔
      f.coveredByDisclosureDuty = .established ∧
        ((f.pollutantInfoApplicable = .established ∧
            (f.pollutantNotDisclosed = .established ∨
             f.pollutantNotTruthful = .established)) ∨
         (f.greenhouseGasInfoApplicable = .established ∧
            (f.greenhouseGasNotDisclosed = .established ∨
             f.greenhouseGasNotTruthful = .established)) ∨
         (f.otherInfoDue = .established ∧ f.otherInfoFailing = .established)) := by
  simp [art1110Violation, FactStatus.and_eq_established_iff, or_est]

/-- 第1110条罚款金额合法性。仅针对已成立的第1110条违反，检验拟罚金额是否在
“二万元以上二十万元以下”换算的分区间 `[2,000,000, 20,000,000]` 内（含两端）。
不决定个案具体裁量金额、减免或并罚。 -/
@[legal_model] def art1110Fine : LegalModel (Art1110Facts → Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 1110 "1"
        "违反本法规定，未向社会公开或者不如实公开污染物排放信息、温室气体排放信息等生态环境信息的，由负有生态环境保护监督管理职责的部门、机构按照职责分工责令改正，处二万元以上二十万元以下的罚款；拒不改正的，责令限制生产、停产整治，并公告上述生态环境信息。"
     methods := [.literal]
     conclusion := "对成立的第1110条违反，拟处罚款在二万元以上二十万元以下（含本数）范围内为合法；违反未成立或金额越界则不合法，违反未核实时保持未定。"
     scopeNote := "只检验单笔罚款是否落入法定幅度的整数分区间，不判断主管机关、责令改正程序、从轻减轻、并罚或具体金额裁量。"
     assumptions := ["罚款金额以人民币分的整数 Nat 表示；一万元等于 1,000,000 分，二万元等于 2,000,000 分，二十万元等于 20,000,000 分。"]
     externalFacts := ["第1110条违反是否成立；拟处罚款金额（分）。"] },
   fun f amount =>
     let inRange := FactStatus.ofBool
       (decide (2000000 ≤ amount ∧ amount ≤ 20000000))
     (art1110Violation.expected f).and inRange⟩

theorem art1110Fine_iff (f : Art1110Facts) (amount : Nat) :
    art1110Fine.expected f amount = .established ↔
      art1110Violation.expected f = .established ∧
        2000000 ≤ amount ∧ amount ≤ 20000000 := by
  simp [art1110Fine, FactStatus.and_eq_established_iff, ofBool_est]

@[legal_model] structure Art1110RefusalOutcome where
  restrictionOrSuspensionOrder : FactStatus
  announcementRequired : FactStatus

/-- 第1110条拒不改正后果。违反成立且拒不改正的，责令限制生产、停产整治，并公告
上述生态环境信息；两项法定后果同时触发。 -/
@[legal_model] def art1110RefusalMeasures :
    LegalModel (Art1110Facts → Art1110RefusalOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 1110 "1"
        "违反本法规定，未向社会公开或者不如实公开污染物排放信息、温室气体排放信息等生态环境信息的，由负有生态环境保护监督管理职责的部门、机构按照职责分工责令改正，处二万元以上二十万元以下的罚款；拒不改正的，责令限制生产、停产整治，并公告上述生态环境信息。"
     methods := [.literal]
     conclusion := "违反成立且拒不改正的，同时触发责令限制生产、停产整治与公告上述生态环境信息两项后果。"
     scopeNote := "只判断拒不改正后果的触发条件；不选择限制生产或停产整治的具体方式，不判断公告范围、期限与执行程序。"
     externalFacts := ["第1110条违反是否成立；是否拒不改正。"] },
   fun f =>
     let refusal := (art1110Violation.expected f).and f.refusedToCorrect
     { restrictionOrSuspensionOrder := refusal
       announcementRequired := refusal }⟩

theorem art1110RefusalMeasures_iff (f : Art1110Facts) :
    ((art1110RefusalMeasures.expected f).restrictionOrSuspensionOrder = .established ↔
      art1110Violation.expected f = .established ∧ f.refusedToCorrect = .established) ∧
    ((art1110RefusalMeasures.expected f).announcementRequired = .established ↔
      art1110Violation.expected f = .established ∧ f.refusedToCorrect = .established) := by
  simp [art1110RefusalMeasures, FactStatus.and_eq_established_iff]

/-- 合成对照事实：仅用于验证第1110条罚款区间端点，不是独立法律规则或真实个案。 -/
@[legal_auxiliary "合成对照事实，仅用于验证第1110条罚款区间端点，不是独立法律规则"]
private def art1110Witness : Art1110Facts :=
  { coveredByDisclosureDuty := .established
    pollutantInfoApplicable := .established
    pollutantNotDisclosed := .established
    pollutantNotTruthful := .negated
    greenhouseGasInfoApplicable := .negated
    greenhouseGasNotDisclosed := .negated
    greenhouseGasNotTruthful := .negated
    otherInfoDue := .negated
    otherInfoFailing := .negated
    refusedToCorrect := .established }

/-- 第1110条罚款区间端点：1,999,999 分在区间外，2,000,000 分与 20,000,000 分
在区间内，20,000,001 分在区间外。 -/
theorem art1110Fine_boundaries :
    art1110Fine.expected art1110Witness 1999999 = .negated ∧
    art1110Fine.expected art1110Witness 2000000 = .established ∧
    art1110Fine.expected art1110Witness 20000000 = .established ∧
    art1110Fine.expected art1110Witness 20000001 = .negated := by
  decide

/-- 全部实质模型的主法源条号定位核对，防止模型绑定到相邻条号。 -/
theorem articleMetadata_iff :
    rightsHolders137.provision.article = ArticleId.ordinary 137 ∧
    art137Rights.provision.article = ArticleId.ordinary 137 ∧
    art137SupervisoryDutyBreach.provision.article = ArticleId.ordinary 137 ∧
    departmentDisclosureCategories138.provision.article = ArticleId.ordinary 138 ∧
    art138ReleaseDuties.provision.article = ArticleId.ordinary 138 ∧
    art138DepartmentDisclosureBreach.provision.article = ArticleId.ordinary 138 ∧
    art139AccuracyBreach.provision.article = ArticleId.ordinary 139 ∧
    voluntaryDisclosers140.provision.article = ArticleId.ordinary 140 ∧
    art140VoluntaryDisclosure.provision.article = ArticleId.ordinary 140 ∧
    enterpriseDisclosureCategories140.provision.article = ArticleId.ordinary 140 ∧
    art140MandatoryDisclosureBreach.provision.article = ArticleId.ordinary 140 ∧
    art140ExceptionCandidates.provision.article = ArticleId.ordinary 140 ∧
    participationPrinciples141.provision.article = ArticleId.ordinary 141 ∧
    art141Encouragement.provision.article = ArticleId.ordinary 141 ∧
    art143ParticipationBreach.provision.article = ArticleId.ordinary 143 ∧
    art144Encouragement.provision.article = ArticleId.ordinary 144 ∧
    art145ChannelDutyBreach.provision.article = ArticleId.ordinary 145 ∧
    reportableConducts145.provision.article = ArticleId.ordinary 145 ∧
    art145ReportRight.provision.article = ArticleId.ordinary 145 ∧
    officialReportRecipients145.provision.article = ArticleId.ordinary 145 ∧
    art145OfficialNonPerformanceReportRight.provision.article = ArticleId.ordinary 145 ∧
    art146ReceivingBreach.provision.article = ArticleId.ordinary 146 ∧
    art146RetaliationBreach.provision.article = ArticleId.ordinary 146 ∧
    art1062Item7Liability.provision.article = ArticleId.ordinary 1062 ∧
    art1110Violation.provision.article = ArticleId.ordinary 1110 ∧
    art1110Fine.provision.article = ArticleId.ordinary 1110 ∧
    art1110RefusalMeasures.provision.article = ArticleId.ordinary 1110 := by
  decide

end CnLaw.Semantics.Ecology.EcologicalCode.InfoDisclosurePublicParticipation
