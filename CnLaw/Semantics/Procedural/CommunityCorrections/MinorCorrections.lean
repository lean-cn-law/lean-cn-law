import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第五十二条：未成年社区矫正对象的针对性矫正措施

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第五十二条：

社区矫正机构应当根据未成年社区矫正对象的年龄、心理特点、发育需要、成长经历、犯罪原因、家庭监护教育条件等情况，采取针对性的矫正措施。

社区矫正机构为未成年社区矫正对象确定矫正小组，应当吸收熟悉未成年人身心特点的人员参加。

对未成年人的社区矫正，应当与成年人分别进行。

本模块核验第52条的三款：
针对性措施：根据未成年社区矫正对象的年龄、心理特点、发育需要、成长经历、犯罪原因、家庭监护教育条件等情况 ∧ 采取针对性的矫正措施 → 第52条第一款要求成立；
矫正小组组成：为未成年社区矫正对象确定矫正小组 ∧ 吸收熟悉未成年人身心特点的人员参加 → 第52条第二款要求成立；
分别进行：对未成年人的社区矫正 ∧ 与成年人分别进行 → 第52条第三款要求成立。
“未成年社区矫正对象”“年龄、心理特点、发育需要、成长经历、犯罪原因、家庭监护教育条件等情况”“针对性的矫正措施”“熟悉未成年人身心特点的人员”“分别进行”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.MinorCorrections

open CnLaw CnLaw.Organization

/-! ## 一、第52条第一款：针对性矫正措施 -/

@[legal_model] structure MinorTargetedMeasuresFacts where
  /-- 根据未成年社区矫正对象的年龄、心理特点、发育需要、成长经历、犯罪原因、家庭监护教育条件等情况。 -/
  basedOnMinorCircumstances : FactStatus
  /-- 采取针对性的矫正措施。 -/
  adoptsTargetedCorrectionMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art52TargetedMeasures :
    LegalModel (MinorTargetedMeasuresFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 52 "1"
       "社区矫正机构应当根据未成年社区矫正对象的年龄、心理特点、发育需要、成长经历、犯罪原因、家庭监护教育条件等情况，采取针对性的矫正措施。"
     methods := [.literal]
     conclusion := "根据未成年社区矫正对象相关情况 ∧ 采取针对性的矫正措施的，第52条第一款要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第52条第一款的两要件：“年龄、心理特点、发育需要、成长经历、犯罪原因、家庭监护教育条件等情况”“针对性的矫正措施”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否根据未成年社区矫正对象的年龄、心理特点、发育需要、成长经历、犯罪原因、家庭监护教育条件等情况，是否采取针对性的矫正措施。"] },
   fun f =>
     f.basedOnMinorCircumstances.and f.adoptsTargetedCorrectionMeasures⟩

theorem art52_targeted_measures_iff (f : MinorTargetedMeasuresFacts) :
    art52TargetedMeasures.expected f = .established ↔
      (f.basedOnMinorCircumstances = .established ∧
        f.adoptsTargetedCorrectionMeasures = .established) := by
  unfold art52TargetedMeasures
  simp only [FactStatus.and_eq_established_iff]

theorem art52_targeted_measures_negated_iff (f : MinorTargetedMeasuresFacts) :
    art52TargetedMeasures.expected f = .negated ↔
      (f.basedOnMinorCircumstances = .negated ∨
        f.adoptsTargetedCorrectionMeasures = .negated) := by
  unfold art52TargetedMeasures
  simp only [FactStatus.and_eq_negated_iff]

theorem art52_targeted_measures_edges :
    art52TargetedMeasures.expected ⟨.established, .established⟩ = .established ∧
    art52TargetedMeasures.expected ⟨.negated, .established⟩ = .negated ∧
    art52TargetedMeasures.expected ⟨.established, .negated⟩ = .negated ∧
    art52TargetedMeasures.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第52条第二款：矫正小组吸收熟悉未成年人身心特点的人员 -/

@[legal_model] structure MinorGroupMembersFacts where
  /-- 为未成年社区矫正对象确定矫正小组。 -/
  determinesCorrectionGroupForMinor : FactStatus
  /-- 吸收熟悉未成年人身心特点的人员参加。 -/
  includesPersonsFamiliarWithMinorCharacteristics : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art52CorrectionGroupMembers :
    LegalModel (MinorGroupMembersFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 52 "2"
       "社区矫正机构为未成年社区矫正对象确定矫正小组，应当吸收熟悉未成年人身心特点的人员参加。"
     methods := [.literal]
     conclusion := "为未成年社区矫正对象确定矫正小组 ∧ 吸收熟悉未成年人身心特点的人员参加的，第52条第二款要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第52条第二款的两要件：“熟悉未成年人身心特点的人员”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为未成年社区矫正对象确定矫正小组，是否吸收熟悉未成年人身心特点的人员参加。"] },
   fun f =>
     f.determinesCorrectionGroupForMinor.and
       f.includesPersonsFamiliarWithMinorCharacteristics⟩

theorem art52_correction_group_members_iff (f : MinorGroupMembersFacts) :
    art52CorrectionGroupMembers.expected f = .established ↔
      (f.determinesCorrectionGroupForMinor = .established ∧
        f.includesPersonsFamiliarWithMinorCharacteristics = .established) := by
  unfold art52CorrectionGroupMembers
  simp only [FactStatus.and_eq_established_iff]

theorem art52_correction_group_members_negated_iff (f : MinorGroupMembersFacts) :
    art52CorrectionGroupMembers.expected f = .negated ↔
      (f.determinesCorrectionGroupForMinor = .negated ∨
        f.includesPersonsFamiliarWithMinorCharacteristics = .negated) := by
  unfold art52CorrectionGroupMembers
  simp only [FactStatus.and_eq_negated_iff]

theorem art52_correction_group_members_edges :
    art52CorrectionGroupMembers.expected ⟨.established, .established⟩ = .established ∧
    art52CorrectionGroupMembers.expected ⟨.negated, .established⟩ = .negated ∧
    art52CorrectionGroupMembers.expected ⟨.established, .negated⟩ = .negated ∧
    art52CorrectionGroupMembers.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 三、第52条第三款：与成年人分别进行 -/

@[legal_model] structure MinorSeparateConductFacts where
  /-- 对未成年人的社区矫正。 -/
  isMinorCommunityCorrection : FactStatus
  /-- 与成年人分别进行。 -/
  conductsSeparatelyFromAdults : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art52SeparateConduct :
    LegalModel (MinorSeparateConductFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 52 "3"
       "对未成年人的社区矫正，应当与成年人分别进行。"
     methods := [.literal]
     conclusion := "对未成年人的社区矫正 ∧ 与成年人分别进行的，第52条第三款要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第52条第三款“与成年人分别进行”的二要件：“分别进行”的形式由外部事实或有权解释核定。"
     externalFacts := ["是否对未成年人的社区矫正，是否与成年人分别进行。"] },
   fun f => f.isMinorCommunityCorrection.and f.conductsSeparatelyFromAdults⟩

theorem art52_separate_conduct_iff (f : MinorSeparateConductFacts) :
    art52SeparateConduct.expected f = .established ↔
      (f.isMinorCommunityCorrection = .established ∧
        f.conductsSeparatelyFromAdults = .established) := by
  unfold art52SeparateConduct
  simp only [FactStatus.and_eq_established_iff]

theorem art52_separate_conduct_negated_iff (f : MinorSeparateConductFacts) :
    art52SeparateConduct.expected f = .negated ↔
      (f.isMinorCommunityCorrection = .negated ∨
        f.conductsSeparatelyFromAdults = .negated) := by
  unfold art52SeparateConduct
  simp only [FactStatus.and_eq_negated_iff]

theorem art52_separate_conduct_edges :
    art52SeparateConduct.expected ⟨.established, .established⟩ = .established ∧
    art52SeparateConduct.expected ⟨.negated, .established⟩ = .negated ∧
    art52SeparateConduct.expected ⟨.established, .negated⟩ = .negated ∧
    art52SeparateConduct.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art52TargetedMeasures.reading.source.provision.article.base,
        art52TargetedMeasures.reading.source.provision.paragraph),
      (art52CorrectionGroupMembers.reading.source.provision.article.base,
        art52CorrectionGroupMembers.reading.source.provision.paragraph),
      (art52SeparateConduct.reading.source.provision.article.base,
        art52SeparateConduct.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(52, "1"), (52, "2"), (52, "3")] := rfl

end CnLaw.Semantics.CommunityCorrections.MinorCorrections
