import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 义务教育法第15至17条 学校设置规划、建设与寄宿入学保障
2018-12-29 第二次修正并施行。2026-12-30 核对教育部法律文本和主席令第二十二号。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202110/t20211029_575949.html
https://www.12371.cn/2018/12/30/ARTI1546152150414330.shtml

按规划任务、居民区、学校项目和县域寄宿安排分别核实。缺口不直接推出第52条的处理或处分。
-/

namespace CnLaw.Semantics.Administrative.CompulsoryEducation.PlanningAndConstruction
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive SchoolDuty where
  | planning
  | concurrent
  | construction
  | boarding
  deriving Repr, DecidableEq

@[legal_model] def planningClause : LegalModel (List SchoolDuty) :=
  ⟨{ source := .inEdition ⟨"cn_04_008", "2018-12-29"⟩ (ArticleId.ordinary 15) "1"
       "县级以上地方人民政府根据本行政区域内居住的适龄儿童、少年的数量和分布状况等因素，按照国家有关规定，制定、调整学校设置规划。"
     methods := [.literal]
     conclusion := "县级以上地方政府应当按国家有关规定制定、调整学校设置规划，考虑本行政区域内居住的适龄儿童、少年的数量、分布等因素。"
     scopeNote := "就一次应当制定或调整的工作判断，不设统一调整周期。" },
    [.planning]⟩

@[legal_model] def planningMapping : LegalModel.EnumerationMapping planningClause :=
  planningClause.mapSingleExplicit
    "县级以上地方人民政府根据本行政区域内居住的适龄儿童、少年的数量和分布状况等因素，按照国家有关规定，制定、调整学校设置规划" [.planning]

@[norm_projection] def planningProjection :
    LegalModel.EnumerationProjection planningClause :=
  planningMapping.statement .duty "县级以上地方人民政府"
    (decode := planningMapping.decodeExact
      "制定、调整学校设置规划"
      "县级以上地方人民政府根据本行政区域内居住的适龄儿童、少年的数量和分布状况等因素，按照国家有关规定，制定、调整学校设置规划")
    (prerequisites := ["根据本行政区域内居住的适龄儿童、少年的数量和分布状况等因素，按照国家有关规定"])
    (wrongActors := ["乡镇人民政府"])

@[legal_model] def concurrentClause : LegalModel (List SchoolDuty) :=
  ⟨{ source := .inEdition ⟨"cn_04_008", "2018-12-29"⟩ (ArticleId.ordinary 15) "1"
       "新建居民区需要设置学校的，应当与居民区的建设同步进行。"
     methods := [.literal]
     conclusion := "新建居民区有设校需要时，设校应与居民区建设同步进行。"
     scopeNote := "本句未指定全部责任主体。须另核具体分工与同步事实。" },
    [.concurrent]⟩

@[legal_model] def concurrentMapping : LegalModel.EnumerationMapping concurrentClause :=
  concurrentClause.mapSingleExplicit
    "新建居民区需要设置学校的，应当与居民区的建设同步进行" [.concurrent]

@[norm_projection] def concurrentProjection :
    LegalModel.EnumerationProjection concurrentClause :=
  concurrentMapping.statement .duty "新建居民区需要设置学校的相关主体"
    (decode := concurrentMapping.decodeExact
      "应当与居民区的建设同步进行"
      "新建居民区需要设置学校的，应当与居民区的建设同步进行")
    (prerequisites := ["新建居民区需要设置学校"])
    (wrongActors := ["居民个人"])

@[legal_model] def constructionClause : LegalModel (List SchoolDuty) :=
  ⟨{ source := .inEdition ⟨"cn_04_008", "2018-12-29"⟩ (ArticleId.ordinary 16) "1"
       "学校建设，应当符合国家规定的办学标准，适应教育教学需要；应当符合国家规定的选址要求和建设标准，确保学生和教职工安全。"
     methods := [.literal]
     conclusion := "学校建设的办学标准、教学需要、选址、建设标准及学生和教职工安全要求须分别满足。"
     scopeNote := "按同一学校项目查证，不以没有事故推定安全有保障。" },
    [.construction]⟩

@[legal_model] def constructionMapping : LegalModel.EnumerationMapping constructionClause :=
  constructionClause.mapSingleExplicit
    "学校建设，应当符合国家规定的办学标准，适应教育教学需要；应当符合国家规定的选址要求和建设标准，确保学生和教职工安全" [.construction]

@[norm_projection] def constructionProjection :
    LegalModel.EnumerationProjection constructionClause :=
  constructionMapping.statement .duty "学校建设主体"
    (decode := constructionMapping.decodeExact
      "应当符合国家规定的办学标准，适应教育教学需要；应当符合国家规定的选址要求和建设标准，确保学生和教职工安全"
      "学校建设，应当符合国家规定的办学标准，适应教育教学需要；应当符合国家规定的选址要求和建设标准，确保学生和教职工安全")
    (wrongActors := ["学生个人"])

@[legal_model] def boardingClause : LegalModel (List SchoolDuty) :=
  ⟨{ source := .inEdition ⟨"cn_04_008", "2018-12-29"⟩ (ArticleId.ordinary 17) "1"
       "县级人民政府根据需要设置寄宿制学校，保障居住分散的适龄儿童、少年入学接受义务教育。"
     methods := [.literal]
     conclusion := "县级政府按需要设置寄宿制学校，保障居住分散的适龄儿童、少年入学接受义务教育。"
     scopeNote := "核实设置需要和入学保障，不从分散居住直接推定必须寄宿。" },
    [.boarding]⟩

@[legal_model] def boardingMapping : LegalModel.EnumerationMapping boardingClause :=
  boardingClause.mapSingleExplicit
    "县级人民政府根据需要设置寄宿制学校，保障居住分散的适龄儿童、少年入学接受义务教育" [.boarding]

@[norm_projection] def boardingProjection :
    LegalModel.EnumerationProjection boardingClause :=
  boardingMapping.statement .duty "县级人民政府"
    (decode := boardingMapping.decodeExact
      "根据需要设置寄宿制学校，保障居住分散的适龄儿童、少年入学接受义务教育"
      "县级人民政府根据需要设置寄宿制学校，保障居住分散的适龄儿童、少年入学接受义务教育")
    (prerequisites := ["根据需要"])
    (wrongActors := ["乡镇人民政府"])

example :
    [planningClause.expected, concurrentClause.expected, constructionClause.expected,
     boardingClause.expected].flatten =
     [.planning, .concurrent, .construction, .boarding] := rfl

/-! ## 第15条 规划任务和新建居民区的同步要求 -/

@[legal_model] structure PlanEvidence where
  taskPerformed : FactStatus
  residentCount : FactStatus
  distribution : FactStatus
  otherFactors : FactStatus
  nationalRules : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def planningGap : LegalModel (FactStatus → PlanEvidence → FactStatus) :=
  ⟨{ source := planningClause.reading.source
     methods := [.literal]
     conclusion := "县级以上地方政府未履行所查规划任务、遗漏必要因素或不符合国家有关规定，均构成规划工作的缺口。"
     scopeNote := "就已经确定须制定或须调整的一次任务查证。已制定旧规划不证明已作本次应作的调整。"
     externalFacts := ["是否县级以上地方政府，是否已完成本次应制定或调整的工作。",
       "是否考虑本区域居住的适龄儿童、少年的数量、分布和其他适用因素，是否符合国家有关规定。无其他应考虑因素须经核实才记为满足。"] },
    fun gov p => gov.and (p.taskPerformed.and (p.residentCount.and
      (p.distribution.and (p.otherFactors.and p.nationalRules)))).not⟩

theorem planning_gap_iff (g : FactStatus) (p : PlanEvidence) :
    planningGap.expected g p = .established ↔ g = .established ∧
      (p.taskPerformed = .negated ∨ p.residentCount = .negated ∨
       p.distribution = .negated ∨ p.otherFactors = .negated ∨ p.nationalRules = .negated) := by
  simp only [planningGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem planning_gap_excluded (g : FactStatus) (p : PlanEvidence) :
    planningGap.expected g p = .negated ↔ g = .negated ∨
      (p.taskPerformed = .established ∧ p.residentCount = .established ∧
       p.distribution = .established ∧ p.otherFactors = .established ∧
       p.nationalRules = .established) := by
  simp only [planningGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem plan_file_boundaries :
    let p : PlanEvidence := ⟨.established, .established, .undetermined, .established, .established⟩
    planningGap.expected .established p = .undetermined ∧
    planningGap.expected .established { p with distribution := .negated } = .established ∧
    planningGap.expected .established { p with taskPerformed := .negated } = .established ∧
    planningGap.expected .negated { p with taskPerformed := .negated } = .negated := by decide

@[legal_model] def concurrentGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := concurrentClause.reading.source
     methods := [.literal]
     conclusion := "新建居民区需要设校且责任主体未与居民区建设同步设校，存在本句的履行缺口。"
     scopeNote := "只判断该主体在该项目上的同步义务。同步性须查项目事实，不自设天数或单凭最终建成认定。"
     externalFacts := ["主体是否负有该项目同步设校职责、是否新建居民区、是否需要设校、设校是否与居民区建设同步进行。"] },
    fun actor newlyBuilt need inStep => (actor.and (newlyBuilt.and need)).and inStep.not⟩

theorem concurrent_gap_iff (a n r s : FactStatus) :
    (concurrentGap.expected a n r s = .established ↔
      (a = .established ∧ n = .established ∧ r = .established) ∧ s = .negated) ∧
    (concurrentGap.expected a n r s = .negated ↔
      (a = .negated ∨ n = .negated ∨ r = .negated) ∨ s = .established) := by
  simp only [concurrentGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem plan_does_not_prove_concurrency :
    planningGap.expected .established
      ⟨.established, .established, .established, .established, .established⟩ = .negated ∧
    concurrentGap.expected .established .established .established .negated = .established ∧
    concurrentGap.expected .established .established .undetermined .negated = .undetermined ∧
    concurrentGap.expected .established .negated .established .negated = .negated ∧
    concurrentGap.expected .undetermined .established .established .negated = .undetermined :=
  by decide

/-! ## 第16条 同一建设项目的标准、需要与安全 -/

@[legal_model] structure Works where
  operatingStandard : FactStatus
  teachingNeeds : FactStatus
  siting : FactStatus
  buildingStandard : FactStatus
  studentSafety : FactStatus
  staffSafety : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def constructionGap : LegalModel (FactStatus → Works → FactStatus) :=
  ⟨{ source := constructionClause.reading.source
     methods := [.literal]
     conclusion := "学校建设未满足任一法定要求，都存在相应的建设缺口。"
     scopeNote := "将学生安全与教职工安全分别核查。选址和建设标准以适用的国家规定为据，不由事故有无反推。"
     externalFacts := ["所查是否为学校建设，是否符合国家规定的办学标准、选址要求和建设标准，是否适应教育教学需要。",
       "项目是否确保学生安全、教职工安全。"] },
    fun schoolWorks w => schoolWorks.and ((w.operatingStandard.and w.teachingNeeds).and
      ((w.siting.and w.buildingStandard).and (w.studentSafety.and w.staffSafety))).not⟩

theorem construction_gap_iff (s : FactStatus) (w : Works) :
    constructionGap.expected s w = .established ↔ s = .established ∧
      ((w.operatingStandard = .negated ∨ w.teachingNeeds = .negated) ∨
       (w.siting = .negated ∨ w.buildingStandard = .negated) ∨
       (w.studentSafety = .negated ∨ w.staffSafety = .negated)) := by
  simp only [constructionGap, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem construction_gap_excluded (s : FactStatus) (w : Works) :
    constructionGap.expected s w = .negated ↔ s = .negated ∨
      ((w.operatingStandard = .established ∧ w.teachingNeeds = .established) ∧
       (w.siting = .established ∧ w.buildingStandard = .established) ∧
       (w.studentSafety = .established ∧ w.staffSafety = .established)) := by
  simp only [constructionGap, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

theorem safety_and_location :
    let w : Works :=
      ⟨.established, .established, .established, .established, .established, .undetermined⟩
    constructionGap.expected .established w = .undetermined ∧
    constructionGap.expected .established { w with staffSafety := .negated } = .established ∧
    constructionGap.expected .established { w with siting := .negated } = .established ∧
    constructionGap.expected .established { w with staffSafety := .established } = .negated :=
  by decide

theorem in_step_but_unsuitable :
    concurrentGap.expected .established .established .established .established = .negated ∧
    constructionGap.expected .established
      ⟨.established, .negated, .established, .established, .established, .established⟩ =
      .established := by decide

/-! ## 第17条 按需设置与服务对象的实际入学保障 -/

@[legal_model] def boardingGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := boardingClause.reading.source
     methods := [.literal]
     conclusion := "县级政府有设置寄宿制学校的需要而未设置，存在设置缺口。"
     scopeNote := "在县域内核实需要和相应设置。不得从一处居民区需要学校推定需要寄宿制学校。"
     externalFacts := ["是否为县级人民政府、是否需要设置寄宿制学校、是否已相应设置。"] },
    fun county needed provided => (county.and needed).and provided.not⟩

theorem boarding_gap_iff (c n p : FactStatus) :
    (boardingGap.expected c n p = .established ↔
      (c = .established ∧ n = .established) ∧ p = .negated) ∧
    (boardingGap.expected c n p = .negated ↔
      (c = .negated ∨ n = .negated) ∨ p = .established) := by
  simp only [boardingGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] def accessGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := boardingClause.reading.source
     methods := [.literal]
     conclusion := "在需要设置寄宿制学校的县域，另查居住分散的适龄儿童、少年入学接受义务教育是否有保障。"
     scopeNote := "限于本条寄宿安排的保障目标，不据此判断一般入学保障义务，也不要求学生一律寄宿。"
     externalFacts := ["县级政府身份、县域寄宿设校需要、所查对象是否适龄、居住是否分散、入学接受义务教育是否有保障。"] },
    fun county needed age dispersed secured =>
      ((county.and needed).and (age.and dispersed)).and secured.not⟩

theorem access_gap_iff (c n a d s : FactStatus) :
    (accessGap.expected c n a d s = .established ↔
      ((c = .established ∧ n = .established) ∧ a = .established ∧ d = .established) ∧
      s = .negated) ∧
    (accessGap.expected c n a d s = .negated ↔
      ((c = .negated ∨ n = .negated) ∨ a = .negated ∨ d = .negated) ∨
      s = .established) := by
  simp only [accessGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem boarding_not_access :
    boardingGap.expected .established .established .established = .negated ∧
    accessGap.expected .established .established .established .established .negated =
      .established ∧
    accessGap.expected .established .established .established .established .undetermined =
      .undetermined ∧
    accessGap.expected .established .established .established .negated .negated = .negated :=
  by decide

theorem distinct_needs :
    concurrentGap.expected .established .established .established .negated = .established ∧
    boardingGap.expected .established .negated .negated = .negated ∧
    boardingGap.expected .established .undetermined .negated = .undetermined ∧
    boardingGap.expected .negated .established .negated = .negated := by decide

theorem school_works_sources :
    let ref (n : Nat) : LawSource.Provision :=
      ⟨.registered "cn_04_008", "2018-12-29", ArticleId.ordinary n, "1"⟩
    [planningClause.reading, concurrentClause.reading, constructionClause.reading,
     boardingClause.reading].map (·.source.provision) = [ref 15, ref 15, ref 16, ref 17] := rfl

end CnLaw.Semantics.Administrative.CompulsoryEducation.PlanningAndConstruction
