import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 体育仲裁的事项范围、内部救济与撤销程序

《中华人民共和国体育法》2022-06-24 修订，2023-01-01 施行。
按同一具体争议事项逐一核对。第92条区分事项范围与申请依据，
第95条第2款检查无内部机制或处理不及时的路径，第98条分别检查
超范围事由线索、法院核实、重新仲裁通知和程序恢复。各阶段不自动推进。
不处理申请期限和撤销后能否另行起诉或再申请仲裁。
-/

namespace CnLaw.Semantics.Sports.Arbitration
open CnLaw CnLaw.Organization

@[legal_source] def art92p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2023-01-01", ⟨92, 0⟩, "1"⟩
  quotation := "当事人可以根据仲裁协议、体育组织章程、体育赛事规则等，对下列纠纷申请体育仲裁：
（一）对体育社会组织、运动员管理单位、体育赛事活动组织者按照兴奋剂管理或者其他管理规定作出的取消参赛资格、取消比赛成绩、禁赛等处理决定不服发生的纠纷；
（二）因运动员注册、交流发生的纠纷；
（三）在竞技体育活动中发生的其他纠纷。"

@[legal_source] def art92p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2023-01-01", ⟨92, 0⟩, "2"⟩
  quotation := "《中华人民共和国仲裁法》规定的可仲裁纠纷和《中华人民共和国劳动争议调解仲裁法》规定的劳动争议，不属于体育仲裁范围。"

/-- 第（一）项须核实主体、管理依据、处理决定及不服引起争议等完整要件。
最后两个字段对应的排除按各被引法律的适用版本认定，不能仅看运动员或俱乐部身份。 -/
@[legal_model] structure Matter where
  managementChallenge : FactStatus
  athleteRegistration : FactStatus
  athleteExchange : FactStatus
  otherCompetitive : FactStatus
  arbitrationLawDispute : FactStatus
  labourDispute : FactStatus

/-- 事项是否属于第92条的范围，暂不问有无申请依据。 -/
@[legal_model] def inScope (m : Matter) : FactStatus :=
  let listed := m.managementChallenge.or
    ((m.athleteRegistration.or m.athleteExchange).or m.otherCompetitive)
  listed.and (m.arbitrationLawDispute.or m.labourDispute).not

@[legal_model] def subjectRule : LegalModel (Matter → FactStatus) :=
  ⟨{ source := art92p1
     methods := [.literal, .systematic]
     supporting := [⟨art92p2, .relatedProvision, "对同一事项适用两项排除。"⟩]
     conclusion := "正面范围择一，任一法定排除已确认即可排除该事项。"
     scopeNote := "混合请求应拆分，不以一项请求的排除否定其他请求。"
     externalFacts := ["管理处理决定的全部要件、注册或交流事实、其他竞技争议性质及两部法律下的分类。"] },
   inScope⟩

theorem scope_iff (m : Matter) :
    inScope m = .established ↔
      (m.managementChallenge = .established ∨
        ((m.athleteRegistration = .established ∨ m.athleteExchange = .established) ∨
          m.otherCompetitive = .established)) ∧
      m.arbitrationLawDispute = .negated ∧ m.labourDispute = .negated := by
  have yes (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  have notYes (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp only [inScope, FactStatus.and_eq_established_iff, yes, notYes, FactStatus.or_eq_negated_iff]

/-- 未证明属于范围不等于已证明超范围。必须排除所有正面类别，或确认一项排除。 -/
theorem outside_iff (m : Matter) :
    inScope m = .negated ↔
      (m.managementChallenge = .negated ∧
        ((m.athleteRegistration = .negated ∧ m.athleteExchange = .negated) ∧
          m.otherCompetitive = .negated)) ∨
      m.arbitrationLawDispute = .established ∨ m.labourDispute = .established := by
  have no (x y : FactStatus) : x.and y = .negated ↔
      x = .negated ∨ y = .negated := by cases x <;> cases y <;> decide
  have excluded (x y : FactStatus) : (x.or y).not = .negated ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  simp only [inScope, no, excluded, FactStatus.or_eq_negated_iff]

/-- basis 已核实有可援用的申请依据，包含第1款“等”字所留空间。
不以未签单独协议推定章程、赛事规则或其他依据均不存在。 -/
@[legal_model] def application (m : Matter) (basis : FactStatus) : FactStatus :=
  (inScope m).and basis

@[legal_model] def applicationRule : LegalModel (Matter → FactStatus → FactStatus) :=
  ⟨{ source := art92p1
     methods := [.literal, .systematic]
     supporting := [⟨art92p2, .relatedProvision, "排除事项不因有申请依据而成为体育仲裁事项。"⟩]
     conclusion := "分别核对争议事项和申请依据。"
     scopeNote := "仅检查第92条，不推断申请已获受理。"
     externalFacts := ["事项分类及具体申请依据的存在、效力和适用范围。"] },
   application⟩

theorem application_iff (m : Matter) (b : FactStatus) :
    application m b = .established ↔ inScope m = .established ∧ b = .established := by
  rw [application, FactStatus.and_eq_established_iff]

@[legal_source] def art95p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2023-01-01", ⟨95, 0⟩, "2"⟩
  quotation := "体育组织没有内部纠纷解决机制或者内部纠纷解决机制未及时处理纠纷的，当事人可以申请体育仲裁。"

/-- 第95条第2款本身的内部救济事由单独保留。未及时处理须结合案件认定。 -/
@[legal_model] def internalGround (noMechanism delayed : FactStatus) : FactStatus :=
  noMechanism.or delayed

@[legal_model] def internalRule : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art95p2
     methods := [.literal]
     conclusion := "无内部机制、未及时处理任一成立，即满足本款所列内部救济事由。"
     scopeNote := "仅查询内部救济事实，尚不判断事项与申请依据。"
     externalFacts := ["体育组织内部机制存否及处理是否及时。"] },
   internalGround⟩

theorem internal_ground_iff (n d : FactStatus) :
    internalGround n d = .established ↔ n = .established ∨ d = .established := by
  cases n <;> cases d <;> decide

/-- 检查两条同时支持的路径。存在且及时处理不触发本路径，
仍可另查对处理结果不服的途径。 -/
@[legal_model] def fallback (m : Matter) (basis noMechanism delayed : FactStatus) : FactStatus :=
  (application m basis).and (internalGround noMechanism delayed)

@[legal_model] def fallbackRule : LegalModel
    (Matter → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art95p2
     methods := [.literal, .systematic]
     supporting := [⟨art92p1, .relatedProvision, "保留第92条的事项和依据要求。"⟩,
                    ⟨art92p2, .relatedProvision, "内部机制缺失不改变法定排除。"⟩]
     conclusion := "无内部机制与未及时处理是替代事由，单独列出与第92条同时满足的情形。"
     scopeNote := "限两条同时提供支持的路径，不裁断无其他依据时仅援引第95条的效力。"
     externalFacts := ["事项、依据、内部机制设置和处理是否及时，不设固定逾期日数。"] },
   fallback⟩

theorem fallback_iff (m : Matter) (b n d : FactStatus) :
    fallback m b n d = .established ↔
      (inScope m = .established ∧ b = .established) ∧
      (n = .established ∨ d = .established) := by
  rw [fallback, FactStatus.and_eq_established_iff, application_iff, internal_ground_iff]

@[legal_source] def art98ii : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2023-01-01", ⟨98, 0⟩, "1"⟩
  quotation := "（二）裁决的事项不属于体育仲裁受理范围的；"

/-- 只从第92条事项归类筛查第98条第1款第（二）项。awardOnMatter 表示
已有裁决且确实裁到该事项。此处线索不代替法院审查。 -/
@[legal_model] def scopeConcern (m : Matter) (awardOnMatter : FactStatus) : FactStatus :=
  awardOnMatter.and (inScope m).not

@[legal_model] def concernRule : LegalModel (Matter → FactStatus → FactStatus) :=
  ⟨{ source := art98ii
     methods := [.literal, .systematic]
     supporting := [⟨art92p1, .relatedProvision, "正面事项范围。"⟩,
                    ⟨art92p2, .relatedProvision, "法定排除范围。"⟩]
     conclusion := "已裁决事项落在第92条范围外，提示核查超范围事由。"
     scopeNote := "不检查管辖法院和申请期限，不断言其他超范围原因不存在。"
     externalFacts := ["裁决实际涉及的事项与该事项的分类。"] },
   scopeConcern⟩

theorem concern_iff (m : Matter) (w : FactStatus) :
    scopeConcern m w = .established ↔ w = .established ∧ inScope m = .negated := by
  rw [scopeConcern, FactStatus.and_eq_established_iff]
  have h (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  rw [h]

/-- 确认法定排除后，内部救济事实不能恢复本路径；确实裁到该事项才有相应线索。 -/
theorem exclusion_across_stages (m : Matter) (b n d w : FactStatus)
    (h : m.arbitrationLawDispute = .established ∨ m.labourDispute = .established) :
    fallback m b n d = .negated ∧ scopeConcern m w = w := by
  have out := (outside_iff m).mpr (Or.inr h)
  simp only [fallback, application, scopeConcern, out]
  cases w <;> exact ⟨rfl, rfl⟩

/-- 单缺申请依据不会把事项变成超范围。 -/
theorem missing_basis (m : Matter) (h : inScope m = .established) :
    application m .undetermined = .undetermined ∧
    application m .negated = .negated ∧ scopeConcern m .established = .negated ∧
    internalGround .established .undetermined = .established ∧
    fallback m .undetermined .established .undetermined = .undetermined := by
  simp only [fallback, application, scopeConcern, h]
  decide

@[legal_source] def art98p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2023-01-01", ⟨98, 0⟩, "2"⟩
  quotation := "人民法院经组成合议庭审查核实裁决有前款规定情形之一的，或者认定裁决违背社会公共利益的，应当裁定撤销。"

/-- 在法院进入实体判断且无中止障碍时，分别取证法院对第（二）项、其他
第一款事由和社会公共利益的认定。不把当事人的主张直接作为法院认定。 -/
@[legal_model] def vacatur (confirmedScope confirmedOther publicInterestViolation : FactStatus) :
    FactStatus :=
  (confirmedScope.or confirmedOther).or publicInterestViolation

@[legal_model] def dispositionRule : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art98p2
     methods := [.literal]
     supporting := [⟨art98ii, .relatedProvision, "将超范围事由与其他事由区分。"⟩]
     conclusion := "核实任一前款事由或认定违背社会公共利益，均足以触发本款撤销义务。"
     scopeNote := "限法院已进入本款判断阶段，不据此认定已作出撤销裁定。"
     externalFacts := ["合议庭核实第一款事由的结果和法院对社会公共利益的认定。"] },
   vacatur⟩

theorem vacatur_iff (s o p : FactStatus) :
    vacatur s o p = .established ↔
      s = .established ∨ o = .established ∨ p = .established := by
  cases s <;> cases o <;> cases p <;> decide

@[legal_source] def art98p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2023-01-01", ⟨98, 0⟩, "3"⟩
  quotation := "人民法院受理撤销裁决的申请后，认为可以由仲裁庭重新仲裁的，通知仲裁庭在一定期限内重新仲裁，并裁定中止撤销程序。仲裁庭拒绝重新仲裁的，人民法院应当裁定恢复撤销程序。"

/-- 分别询问通知并中止的条件，以及已实际通知并中止后恢复的条件。
stayInEffect 是本款中止已经生效的事实，不由“应当中止”自动填入。 -/
@[legal_model] def reviewSteps (accepted canRehear stayInEffect refused : FactStatus) :
    FactStatus × FactStatus :=
  (accepted.and canRehear, stayInEffect.and refused)

@[legal_model] def stepsRule : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art98p3
     methods := [.literal]
     conclusion := "受理后认为可以重新仲裁即通知并中止，在该中止程序中仲裁庭拒绝则应恢复。"
     scopeNote := "两个时点分别核验，不把恢复程序当作撤销结果。"
     externalFacts := ["撤销申请的受理、法院判断、本款通知与中止的实际状态及仲裁庭拒绝事实。"] },
   reviewSteps⟩

theorem review_steps_iff (a c t r : FactStatus) :
    ((reviewSteps a c t r).1 = .established ↔ a = .established ∧ c = .established) ∧
    ((reviewSteps a c t r).2 = .established ↔ t = .established ∧ r = .established) := by
  simp only [reviewSteps, FactStatus.and_eq_established_iff, and_self]

example :
    let m : Matter := ⟨.negated, .established, .negated, .negated, .negated, .undetermined⟩
    fallback m .established .negated .established = .undetermined ∧
    scopeConcern m .established = .undetermined ∧
    fallback {m with labourDispute := .negated} .established .negated .established = .established ∧
    fallback {m with labourDispute := .negated} .established .negated .negated = .negated ∧
    scopeConcern {m with labourDispute := .established} .established = .established := by
  decide

example :
    vacatur .undetermined .negated .negated = .undetermined ∧
    vacatur .undetermined .negated .established = .established ∧
    reviewSteps .established .established .undetermined .established =
      (.established, .undetermined) ∧
    reviewSteps .established .established .established .established =
      (.established, .established) := by
  decide

end CnLaw.Semantics.Sports.Arbitration
