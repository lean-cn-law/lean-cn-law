import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 残疾人保障法第28、29条 特教师资、特殊教育津贴与资源保障
2018-10-26 修正并施行。2026-12-30 核对国家市场监督管理总局公布的法律文本和主席令第十六号。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_e9c44b3164b84489b5c315e27753dc24.html
https://www.12371.cn/2018/10/26/ARTI1540564763120540.shtml

第28条第1款的登记记录将两句合在一起。国家的师资工作与普通师范院校的教学分别建模，另查个人津贴权和政府有关部门对具体资源的组织与扶持。
-/

namespace CnLaw.Semantics.Social.DisabilityEducation.SpecialEducationSupport
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive SupportRule where
  | training
  | allowance
  deriving Repr, DecidableEq

@[legal_model] def trainingClause : LegalModel (List SupportRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_004", "2018-10-26"⟩ (ArticleId.ordinary 28) "1"
       "国家有计划地举办各级各类特殊教育师范院校、专业，在普通师范院校附设特殊教育班，培养、培训特殊教育师资。普通师范院校开设特殊教育课程或者讲授有关内容，使普通教师掌握必要的特殊教育知识。"
     methods := [.literal]
     conclusion := "国家有计划地举办特殊教育师范院校、专业，附设特殊教育班，培养培训师资。普通师范院校以开课或讲授有关内容让普通教师掌握必要知识。"
     scopeNote := "本款的登记主锚点取首句主体。第二句的普通师范院校单列判断，不将其义务转交国家。" },
    [.training]⟩

@[legal_model] def trainingMapping : LegalModel.EnumerationMapping trainingClause :=
  trainingClause.mapSingleExplicit
    "国家有计划地举办各级各类特殊教育师范院校、专业，在普通师范院校附设特殊教育班，培养、培训特殊教育师资。普通师范院校开设特殊教育课程或者讲授有关内容，使普通教师掌握必要的特殊教育知识" [.training]

@[norm_projection] def trainingProjection :
    LegalModel.EnumerationProjection trainingClause :=
  trainingMapping.statement .duty "国家"
    (decode := trainingMapping.decodeExact
      "有计划地举办各级各类特殊教育师范院校、专业，在普通师范院校附设特殊教育班，培养、培训特殊教育师资；普通师范院校开设特殊教育课程或者讲授有关内容，使普通教师掌握必要的特殊教育知识"
      "国家有计划地举办各级各类特殊教育师范院校、专业，在普通师范院校附设特殊教育班，培养、培训特殊教育师资。普通师范院校开设特殊教育课程或者讲授有关内容，使普通教师掌握必要的特殊教育知识")
    (wrongActors := ["学生家长"])

@[legal_model] def allowanceClause : LegalModel (List SupportRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_004", "2018-10-26"⟩ (ArticleId.ordinary 28) "2"
       "特殊教育教师和手语翻译，享受特殊教育津贴。"
     methods := [.literal]
     conclusion := "特殊教育教师和手语翻译各自享受特殊教育津贴。"
     scopeNote := "限定本款列明的主体，不计算金额，不以兼任或已经实际领取为条件。" },
    [.allowance]⟩

@[legal_model] def allowanceMapping : LegalModel.EnumerationMapping allowanceClause :=
  allowanceClause.mapSingleExplicit
    "特殊教育教师和手语翻译，享受特殊教育津贴" [.allowance]

@[norm_projection] def allowanceProjection :
    LegalModel.EnumerationProjection allowanceClause :=
  allowanceMapping.statement .right "特殊教育教师和手语翻译"
    (decode := allowanceMapping.decodeExact
      "享受特殊教育津贴"
      "特殊教育教师和手语翻译，享受特殊教育津贴")
    (wrongActors := ["仅负责教材印刷的企业"])

/-- 构造器区分按对象收集的证据字段。各项事实指向同一对象和同一环节，不能由记录格式推断工作有无落实。 -/
@[legal_model, legal_non_action] inductive ResourceWork where
  | language (braille signLanguage research application : FactStatus)
  | book (specialTextbook writing publishing : FactStatus)
  | equipment (teachingAid otherAid development production supply : FactStatus)
  deriving Repr, DecidableEq

/-- 每个条文列明的对象与对应环节取一个单项样本。样本中其余选择置否只为隔离该项，
实际核查允许不同工作同时存在或证据未明。 -/
@[legal_model] def supportClause : LegalModel (List ResourceWork) :=
  ⟨{ source := .inEdition ⟨"cn_06_004", "2018-10-26"⟩ (ArticleId.ordinary 29) "1"
       "政府有关部门应当组织和扶持盲文、手语的研究和应用，特殊教育教材的编写和出版，特殊教育教学用具及其他辅助用品的研制、生产和供应。"
     methods := [.literal]
     conclusion := "政府有关部门对盲文和手语研究应用、特殊教育教材编写出版、教学用具和其他辅助用品研制生产供应负有组织和扶持义务。"
     scopeNote := "对同一项工作核实组织和扶持，不能用一类资源的成果替代另一类。" },
    [.language .established .negated .established .negated,
     .language .established .negated .negated .established,
     .language .negated .established .established .negated,
     .language .negated .established .negated .established,
     .book .established .established .negated,
     .book .established .negated .established,
     .equipment .established .negated .established .negated .negated,
     .equipment .established .negated .negated .established .negated,
     .equipment .established .negated .negated .negated .established,
     .equipment .negated .established .established .negated .negated,
     .equipment .negated .established .negated .established .negated,
     .equipment .negated .established .negated .negated .established]⟩

@[legal_model] def supportMapping : LegalModel.EnumerationMapping supportClause :=
  supportClause.mapSingleExplicit
    "政府有关部门应当组织和扶持盲文、手语的研究和应用，特殊教育教材的编写和出版，特殊教育教学用具及其他辅助用品的研制、生产和供应" [.language .established .negated .established .negated,
     .language .established .negated .negated .established,
     .language .negated .established .established .negated,
     .language .negated .established .negated .established,
     .book .established .established .negated,
     .book .established .negated .established,
     .equipment .established .negated .established .negated .negated,
     .equipment .established .negated .negated .established .negated,
     .equipment .established .negated .negated .negated .established,
     .equipment .negated .established .established .negated .negated,
     .equipment .negated .established .negated .established .negated,
     .equipment .negated .established .negated .negated .established]

@[norm_projection] def supportProjection :
    LegalModel.EnumerationProjection supportClause :=
  supportMapping.statement .duty "政府有关部门"
    (decode := supportMapping.decodeExact
      "组织和扶持盲文、手语的研究和应用，特殊教育教材的编写和出版，特殊教育教学用具及其他辅助用品的研制、生产和供应"
      "政府有关部门应当组织和扶持盲文、手语的研究和应用，特殊教育教材的编写和出版，特殊教育教学用具及其他辅助用品的研制、生产和供应")
    (wrongActors := ["学生个人"])

example :
    [trainingClause.expected, allowanceClause.expected].flatten =
     [.training, .allowance] := rfl

/-! ## 第28条第1款 两个主体各自的工作 -/

@[legal_model] structure TeacherPreparation where
  planned : FactStatus
  colleges : FactStatus
  programs : FactStatus
  attachedClasses : FactStatus
  preparation : FactStatus
  training : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def preparationGap : LegalModel (FactStatus → TeacherPreparation → FactStatus) :=
  ⟨{ source := trainingClause.reading.source
     methods := [.literal]
     conclusion := "国家的特殊教育师资工作须有计划，涵盖师范院校、专业、附设班和师资培养培训。"
     scopeNote := "按国家层面核实各级各类安排，不要求一所普通师范院校承担全部工作。"
     externalFacts := ["国家主体、是否有计划地举办各级各类特殊教育师范院校和专业、是否在普通师范院校附设特殊教育班。",
       "是否培养、培训特殊教育师资。"] },
    fun state p => state.and (p.planned.and ((p.colleges.and p.programs).and
      (p.attachedClasses.and (p.preparation.and p.training)))).not⟩

theorem preparation_gap_iff (s : FactStatus) (p : TeacherPreparation) :
    preparationGap.expected s p = .established ↔ s = .established ∧
      (p.planned = .negated ∨ (p.colleges = .negated ∨ p.programs = .negated) ∨
       p.attachedClasses = .negated ∨ p.preparation = .negated ∨ p.training = .negated) := by
  simp only [preparationGap, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem preparation_gap_excluded (s : FactStatus) (p : TeacherPreparation) :
    preparationGap.expected s p = .negated ↔ s = .negated ∨
      (p.planned = .established ∧ (p.colleges = .established ∧ p.programs = .established) ∧
       p.attachedClasses = .established ∧ p.preparation = .established ∧
       p.training = .established) := by
  simp only [preparationGap, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

theorem colleges_not_training :
    let p : TeacherPreparation :=
      ⟨.established, .established, .established, .established, .established, .negated⟩
    preparationGap.expected .established p = .established ∧
    preparationGap.expected .established { p with training := .undetermined } = .undetermined ∧
    preparationGap.expected .negated p = .negated := by decide

@[legal_model] def collegeGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := trainingClause.reading.source
     methods := [.literal]
     conclusion := "普通师范院校须开设特殊教育课程或者讲授有关内容，使普通教师掌握必要的特殊教育知识。"
     scopeNote := "仅就本款第二句核查教学途径及掌握情况。《残疾人教育条例》第44条对师范专业另有设课要求。"
     externalFacts := ["是否为普通师范院校、是否开设特殊教育课程、是否讲授有关内容、普通教师是否掌握必要的特殊教育知识。"] },
    fun college course instruction knowledge =>
      college.and ((course.or instruction).and knowledge).not⟩

theorem college_gap_iff (c u i k : FactStatus) :
    (collegeGap.expected c u i k = .established ↔ c = .established ∧
      ((u = .negated ∧ i = .negated) ∨ k = .negated)) ∧
    (collegeGap.expected c u i k = .negated ↔ c = .negated ∨
      ((u = .established ∨ i = .established) ∧ k = .established)) := by
  simp only [collegeGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem instruction_and_knowledge :
    collegeGap.expected .established .negated .established .established = .negated ∧
    collegeGap.expected .established .established .negated .undetermined = .undetermined ∧
    collegeGap.expected .established .established .established .negated = .established ∧
    collegeGap.expected .established .negated .negated .established = .established := by decide

/-! ## 第28条第2款 个人津贴权 -/

@[legal_model] def allowanceRight : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := allowanceClause.reading.source
     methods := [.literal]
     conclusion := "同一人是特殊教育教师或手语翻译，即在本款特殊教育津贴权的主体范围内。"
     scopeNote := "并列的两类人各自享有权利。不判断实际给付、兼任时的计算或其他规范规定的待遇。"
     externalFacts := ["个人的特殊教育教师身份、手语翻译身份，均须另查。"] },
    fun teacher interpreter => teacher.or interpreter⟩

theorem allowance_right_iff (t i : FactStatus) :
    (allowanceRight.expected t i = .established ↔ t = .established ∨ i = .established) ∧
    (allowanceRight.expected t i = .negated ↔ t = .negated ∧ i = .negated) := by
  simp only [allowanceRight, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, iff_self, and_self]

theorem interpreter_alone :
    allowanceRight.expected .negated .established = .established ∧
    allowanceRight.expected .established .undetermined = .established ∧
    allowanceRight.expected .negated .undetermined = .undetermined ∧
    allowanceRight.expected .negated .negated = .negated := by decide

/-! ## 第29条 一项工作的对象、环节与组织扶持 -/

@[legal_model] def workScope : LegalModel (ResourceWork → FactStatus) :=
  ⟨{ source := supportClause.reading.source
     methods := [.literal]
     conclusion := "盲文、手语对应研究和应用，特殊教育教材对应编写和出版，特殊教育教学用具和其他辅助用品对应研制、生产和供应。"
     scopeNote := "析取只识别单项工作是否属于本条，并非完成其中一项即可替代其他工作。"
     externalFacts := ["核实所查对象是盲文、手语、特殊教育教材、特殊教育教学用具或其他辅助用品中的哪一类及相应工作环节。"] },
    fun w => match w with
      | .language b s r a => (b.or s).and (r.or a)
      | .book t w p => t.and (w.or p)
      | .equipment t o d p s => (t.or o).and (d.or (p.or s))⟩

theorem language_scope_iff (b s r a : FactStatus) :
    (workScope.expected (.language b s r a) = .established ↔
      (b = .established ∨ s = .established) ∧ (r = .established ∨ a = .established)) ∧
    (workScope.expected (.language b s r a) = .negated ↔
      (b = .negated ∧ s = .negated) ∨ (r = .negated ∧ a = .negated)) := by
  simp only [workScope, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

theorem book_scope_iff (t w p : FactStatus) :
    (workScope.expected (.book t w p) = .established ↔
      t = .established ∧ (w = .established ∨ p = .established)) ∧
    (workScope.expected (.book t w p) = .negated ↔
      t = .negated ∨ (w = .negated ∧ p = .negated)) := by
  simp only [workScope, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

theorem equipment_scope_iff (t o d p s : FactStatus) :
    (workScope.expected (.equipment t o d p s) = .established ↔
      (t = .established ∨ o = .established) ∧
      (d = .established ∨ p = .established ∨ s = .established)) ∧
    (workScope.expected (.equipment t o d p s) = .negated ↔
      (t = .negated ∧ o = .negated) ∨
      (d = .negated ∧ p = .negated ∧ s = .negated)) := by
  simp only [workScope, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def supportGap :
    LegalModel (FactStatus → ResourceWork → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := supportClause.reading.source
     methods := [.literal]
     conclusion := "政府有关部门对所查工作未组织或未扶持，均构成该项缺口。"
     scopeNote := "逐项核实部门职责及组织和扶持的实际工作，不要求政府部门直接代为生产。"
     externalFacts := ["是否为该工作的政府有关部门、资源种类及工作环节、该部门是否予以组织及扶持。"] },
    fun dept w organized supported =>
      (dept.and (workScope.expected w)).and (organized.and supported).not⟩

theorem support_gap_iff (d : FactStatus) (w : ResourceWork) (o s : FactStatus) :
    (supportGap.expected d w o s = .established ↔
      (d = .established ∧ workScope.expected w = .established) ∧
      (o = .negated ∨ s = .negated)) ∧
    (supportGap.expected d w o s = .negated ↔
      (d = .negated ∨ workScope.expected w = .negated) ∨
      (o = .established ∧ s = .established)) := by
  simp only [supportGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem writing_not_publishing :
    let writing := ResourceWork.book .established .established .negated
    let publication := ResourceWork.book .established .negated .established
    supportGap.expected .established writing .established .established = .negated ∧
    supportGap.expected .established publication .established .negated = .established ∧
    supportGap.expected .established publication .established .undetermined = .undetermined ∧
    supportGap.expected .negated publication .negated .negated = .negated := by decide

theorem supply_and_application :
    let supply := ResourceWork.equipment .negated .established .negated .negated .established
    let application := ResourceWork.language .negated .established .negated .established
    supportClause.expected.length = 12 ∧
    supportClause.expected.all (fun w => workScope.expected w == .established) = true ∧
    supportGap.expected .established supply .negated .established = .established ∧
    supportGap.expected .established application .established .established = .negated ∧
    workScope.expected (.language .established .negated .negated .negated) = .negated :=
  by decide

theorem special_education_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_06_004", "2018-10-26", ArticleId.ordinary n, p⟩
    [trainingClause.reading, allowanceClause.reading, supportClause.reading].map
      (·.source.provision) = [ref 28 "1", ref 28 "2", ref 29 "1"] := rfl

end CnLaw.Semantics.Social.DisabilityEducation.SpecialEducationSupport
