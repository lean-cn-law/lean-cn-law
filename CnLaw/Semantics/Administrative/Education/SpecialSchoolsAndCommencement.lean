import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 教育法第84至86条 规定权限和施行日期
2021-04-29 第三次修正，修正决定自 2021-04-30 施行。2026-12-30 核对教育部公布文本。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html
https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html

按同一份拟直接依据相应条款作出的规定核对。第一项为事项范围，第二项为范围内的不符。
不判断个案审批、办学许可或文件效力。日期只核对两个起点，不作个案选法。
-/

namespace CnLaw.Semantics.Administrative.Education.SpecialSchoolsAndCommencement
open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_model] def military :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 84) "1"
       "军事学校教育由中央军事委员会根据本法的原则规定。"
     methods := [.literal]
     conclusion := "军事学校教育由中央军事委员会根据教育法的原则规定。"
     scopeNote := "仅审查对军事学校教育作出的规定。普通学校设置军事课程不能直接证明学校性质。"
     assumptions := ["对象为同一项规定，制定机关和是否根据本法原则分别核实。"]
     externalFacts := ["军事学校教育性质、制定机关是否为中央军事委员会、是否根据本法原则。"] },
    fun militaryEducation centralMilitaryCommission followsPrinciples =>
      (militaryEducation,
       militaryEducation.and (centralMilitaryCommission.not.or followsPrinciples.not))⟩

theorem military_test (school cmc principles : FactStatus) :
    (military.expected school cmc principles).1 = school ∧
    ((military.expected school cmc principles).2 = .established ↔
      school = .established ∧ (cmc = .negated ∨ principles = .negated)) ∧
    ((military.expected school cmc principles).2 = .negated ↔
      school = .negated ∨ (cmc = .established ∧ principles = .established)) := by
  simp only [military, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem authority_alone_insufficient :
    military.expected .established .established .negated = (.established, .established) ∧
    military.expected .established .established .undetermined = (.established, .undetermined) ∧
    military.expected .negated .negated .negated = (.negated, .negated) :=
  ⟨rfl, rfl, rfl⟩

@[legal_model] def religious :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 84) "2"
       "宗教学校教育由国务院另行规定。"
     methods := [.literal]
     conclusion := "宗教学校教育由国务院另行规定，核对制定机关和另行规定两项要求。"
     scopeNote := "不据此限定另行规定的具体文件形式，也不评价一般性的宗教知识教学。"
     assumptions := ["核查直接依据本款作出的规定，不把配套实施文件视作本款规定。"]
     externalFacts := ["宗教学校教育性质、制定机关是否为国务院、是否另行规定。"] },
    fun religiousEducation stateCouncil separateRule =>
      (religiousEducation, religiousEducation.and (stateCouncil.not.or separateRule.not))⟩

theorem religious_test (school council separateRule : FactStatus) :
    (religious.expected school council separateRule).1 = school ∧
    ((religious.expected school council separateRule).2 = .established ↔
      school = .established ∧ (council = .negated ∨ separateRule = .negated)) ∧
    ((religious.expected school council separateRule).2 = .negated ↔
      school = .negated ∨ (council = .established ∧ separateRule = .established)) := by
  simp only [religious, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem separate_rule_matters :
    religious.expected .established .established .negated = (.established, .established) ∧
    religious.expected .established .undetermined .established = (.established, .undetermined) ∧
    religious.expected .undetermined .negated .established = (.undetermined, .undetermined) :=
  ⟨rfl, rfl, rfl⟩

@[legal_model] structure SchoolOperation where
  overseasOrganization : FactStatus
  overseasIndividual : FactStatus
  inChina : FactStatus
  runningSchool : FactStatus
  jointOperation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def measures :
    LegalModel (SchoolOperation → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 85) "1"
       "境外的组织和个人在中国境内办学和合作办学的办法，由国务院规定。"
     methods := [.literal]
     conclusion := "境外组织或个人在中国境内办学或合作办学的办法由国务院规定。"
     scopeNote := "核对本条所指办法的制定权限，不授予办学资格，不评价具体项目的审批和管理权限。"
     assumptions := ["同一办学活动的主体、地点和活动类型分别核实。核查对象为拟直接依本条制定的办法。"]
     externalFacts := ["境外组织或个人身份、中国境内地点、办学或合作办学事实、国务院制定与否。"] },
    fun op stateCouncil =>
      let actor := op.overseasOrganization.or op.overseasIndividual
      let activity := op.runningSchool.or op.jointOperation
      let scope := actor.and (op.inChina.and activity)
      (scope, scope.and stateCouncil.not)⟩

theorem measures_scope (op : SchoolOperation) (council : FactStatus) :
    ((measures.expected op council).1 = .established ↔
      (op.overseasOrganization = .established ∨ op.overseasIndividual = .established) ∧
      op.inChina = .established ∧
      (op.runningSchool = .established ∨ op.jointOperation = .established)) ∧
    ((measures.expected op council).1 = .negated ↔
      (op.overseasOrganization = .negated ∧ op.overseasIndividual = .negated) ∨
      op.inChina = .negated ∨
      (op.runningSchool = .negated ∧ op.jointOperation = .negated)) := by
  simp only [measures, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

theorem measures_mismatch (op : SchoolOperation) (council : FactStatus) :
    ((measures.expected op council).2 = .established ↔
      (measures.expected op council).1 = .established ∧ council = .negated) ∧
    ((measures.expected op council).2 = .negated ↔
      (measures.expected op council).1 = .negated ∨ council = .established) := by
  simp only [measures, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem activity_and_territory :
    measures.expected ⟨.negated, .established, .established, .established, .negated⟩
      .negated = (.established, .established) ∧
    measures.expected ⟨.established, .negated, .established, .negated, .established⟩
      .undetermined = (.established, .undetermined) ∧
    measures.expected ⟨.established, .negated, .negated, .negated, .established⟩
      .negated = (.negated, .negated) ∧
    measures.expected ⟨.established, .negated, .established, .negated, .negated⟩
      .negated = (.negated, .negated) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- 第二个起点来自第三次修正决定。两个输出只问给定日是否已到达相应日期。 -/
@[legal_model] def commencement : LegalModel (Option Ymd → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 86) "1"
       "本法自1995年9月1日起施行。"
     methods := [.literal]
     conclusion := "检验是否已到达教育法原始施行日，另对照第三次修正决定的施行日。"
     scopeNote := "第86条只给出第一个起点。第二个起点取自2021年修改教育法的决定末段。"
     assumptions := ["按公历日含当日比较，不推断历次版本的适用区间、溯及力或个案适用法。"]
     externalFacts := ["核对日及其有效性。第三次修正决定自2021年4月30日起施行。"] },
    fun day =>
      match day with
      | none => (.undetermined, .undetermined)
      | some d =>
        if d.valid then
          (.ofBool (Ymd.le ⟨1995, 9, 1⟩ d), .ofBool (Ymd.le ⟨2021, 4, 30⟩ d))
        else (.undetermined, .undetermined)⟩

theorem valid_date (d : Ymd) (h : d.valid = true) :
    ((commencement.expected (some d)).1 = .established ↔ Ymd.le ⟨1995, 9, 1⟩ d = true) ∧
    ((commencement.expected (some d)).2 = .established ↔ Ymd.le ⟨2021, 4, 30⟩ d = true) := by
  simp only [commencement, h, ite_true, FactStatus.ofBool_eq_established_iff, iff_self, and_self]

/-- 有效日未到某一起点时，该项确定为否。两个起点分别核对。 -/
theorem valid_date_before (d : Ymd) (h : d.valid = true) :
    ((commencement.expected (some d)).1 = .negated ↔ Ymd.le ⟨1995, 9, 1⟩ d = false) ∧
    ((commencement.expected (some d)).2 = .negated ↔ Ymd.le ⟨2021, 4, 30⟩ d = false) := by
  simp only [commencement, h, ite_true, FactStatus.ofBool_eq_negated_iff, iff_self, and_self]

theorem date_missing_or_invalid (d : Ymd) (h : d.valid = false) :
    commencement.expected none = (.undetermined, .undetermined) ∧
    commencement.expected (some d) = (.undetermined, .undetermined) := by
  simp [commencement, h]

theorem two_starts :
    commencement.expected (some ⟨1995, 8, 31⟩) = (.negated, .negated) ∧
    commencement.expected (some ⟨1995, 9, 1⟩) = (.established, .negated) ∧
    commencement.expected (some ⟨2021, 4, 29⟩) = (.established, .negated) ∧
    commencement.expected (some ⟨2021, 4, 30⟩) = (.established, .established) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem provision_order :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_024", "2021-04-30", ArticleId.ordinary n, p⟩
    [military.reading, religious.reading, measures.reading, commencement.reading].map
      (·.source.provision) = [ref 84 "1", ref 84 "2", ref 85 "1", ref 86 "1"] := rfl

end CnLaw.Semantics.Administrative.Education.SpecialSchoolsAndCommencement
