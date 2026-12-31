import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第二十八条：考核奖惩与考核结果的作用

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第二十八条：

社区矫正机构根据社区矫正对象的表现，依照有关规定对其实施考核奖惩。社区矫正对象认罪悔罪、遵守法律法规、服从监督管理、接受教育表现突出的，应当给予表扬。社区矫正对象违反法律法规或者监督管理规定的，应当视情节依法给予训诫、警告、提请公安机关予以治安管理处罚，或者依法提请撤销缓刑、撤销假释、对暂予监外执行的收监执行。

对社区矫正对象的考核结果，可以作为认定其是否确有悔改表现或者是否严重违反监督管理规定的依据。

本模块核验第28条的四组要件：
考核奖惩：根据社区矫正对象的表现 ∧ 依照有关规定对其实施考核奖惩 → 第28条第一款第一句要求成立；
表扬条件：认罪悔罪 ∧ 遵守法律法规 ∧ 服从监督管理 ∧ 接受教育表现突出 → 第28条第一款第二句表扬条件成立；
违规处理：违反法律法规或者监督管理规定 ∧ 视情节依法给予训诫、警告、提请治安管理处罚，或者依法提请撤销缓刑、撤销假释、对暂予监外执行的收监执行 → 第28条第一款第三句要求成立；
考核结果作用：考核结果可以作为认定其是否确有悔改表现或者是否严重违反监督管理规定的依据 → 第28条第二款要求成立。
“社区矫正对象的表现”“有关规定”“认罪悔罪”“表现突出”“视情节”“训诫、警告、提请公安机关予以治安管理处罚，或者依法提请撤销缓刑、撤销假释、对暂予监外执行的收监执行”“考核结果”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.AssessmentRewardPunishment

open CnLaw CnLaw.Organization

/-! ## 一、第28条第一款第一句：根据表现实施考核奖惩 -/

@[legal_model] structure AssessmentAndRewardFacts where
  /-- 根据社区矫正对象的表现。 -/
  basedOnSubjectPerformance : FactStatus
  /-- 依照有关规定对其实施考核奖惩。 -/
  implementsAssessmentAndRewardPunishment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28AssessmentAndRewardPunishment :
    LegalModel (AssessmentAndRewardFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 28 "1"
       "社区矫正机构根据社区矫正对象的表现，依照有关规定对其实施考核奖惩。"
     methods := [.literal]
     conclusion := "根据社区矫正对象的表现 ∧ 依照有关规定对其实施考核奖惩的，第28条第一款第一句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第28条第一款第一句考核奖惩的二要件：“社区矫正对象的表现”“有关规定”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否根据社区矫正对象的表现，是否依照有关规定对其实施考核奖惩。"] },
   fun f => f.basedOnSubjectPerformance.and f.implementsAssessmentAndRewardPunishment⟩

theorem art28_assessment_reward_iff (f : AssessmentAndRewardFacts) :
    art28AssessmentAndRewardPunishment.expected f = .established ↔
      (f.basedOnSubjectPerformance = .established ∧
        f.implementsAssessmentAndRewardPunishment = .established) := by
  unfold art28AssessmentAndRewardPunishment
  simp only [FactStatus.and_eq_established_iff]

theorem art28_assessment_reward_negated_iff (f : AssessmentAndRewardFacts) :
    art28AssessmentAndRewardPunishment.expected f = .negated ↔
      (f.basedOnSubjectPerformance = .negated ∨
        f.implementsAssessmentAndRewardPunishment = .negated) := by
  unfold art28AssessmentAndRewardPunishment
  simp only [FactStatus.and_eq_negated_iff]

theorem art28_assessment_reward_edges :
    art28AssessmentAndRewardPunishment.expected ⟨.established, .established⟩ = .established ∧
    art28AssessmentAndRewardPunishment.expected ⟨.negated, .established⟩ = .negated ∧
    art28AssessmentAndRewardPunishment.expected ⟨.established, .negated⟩ = .negated ∧
    art28AssessmentAndRewardPunishment.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第28条第一款第二句：表扬条件 -/

@[legal_model] structure PraiseFacts where
  /-- 认罪悔罪。 -/
  admitsGuiltAndRepents : FactStatus
  /-- 遵守法律法规。 -/
  compliesWithLawsAndRegulations : FactStatus
  /-- 服从监督管理。 -/
  obeysSupervisionManagement : FactStatus
  /-- 接受教育表现突出。 -/
  acceptsEducationWithOutstandingPerformance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28Praise :
    LegalModel (PraiseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 28 "1"
       "社区矫正对象认罪悔罪、遵守法律法规、服从监督管理、接受教育表现突出的，应当给予表扬。"
     methods := [.literal]
     conclusion := "认罪悔罪 ∧ 遵守法律法规 ∧ 服从监督管理 ∧ 接受教育表现突出的，第28条第一款第二句表扬条件成立；四要件之一不成立的不成立。"
     scopeNote := "只核第28条第一款第二句表扬的四要件：“认罪悔罪”“遵守法律法规”“服从监督管理”“接受教育表现突出”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否认罪悔罪，是否遵守法律法规，是否服从监督管理，是否接受教育表现突出。"] },
   fun f =>
     ((f.admitsGuiltAndRepents.and f.compliesWithLawsAndRegulations).and
        f.obeysSupervisionManagement).and
       f.acceptsEducationWithOutstandingPerformance⟩

theorem art28_praise_iff (f : PraiseFacts) :
    art28Praise.expected f = .established ↔
      (f.admitsGuiltAndRepents = .established ∧
        f.compliesWithLawsAndRegulations = .established ∧
        f.obeysSupervisionManagement = .established ∧
        f.acceptsEducationWithOutstandingPerformance = .established) := by
  unfold art28Praise
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art28_praise_negated_iff (f : PraiseFacts) :
    art28Praise.expected f = .negated ↔
      (f.admitsGuiltAndRepents = .negated ∨
        f.compliesWithLawsAndRegulations = .negated ∨
        f.obeysSupervisionManagement = .negated ∨
        f.acceptsEducationWithOutstandingPerformance = .negated) := by
  unfold art28Praise
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art28_praise_edges :
    art28Praise.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art28Praise.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art28Praise.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art28Praise.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art28Praise.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art28Praise.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

/-! ## 三、第28条第一款第三句：违反法律法规或者监督管理规定的处理 -/

@[legal_model] structure SanctionFacts where
  /-- 违反法律法规或者监督管理规定。 -/
  violatesLawsOrSupervisionRules : FactStatus
  /-- 视情节依法给予训诫、警告、提请公安机关予以治安管理处罚，或者依法提请撤销缓刑、撤销假释、对暂予监外执行的收监执行。 -/
  imposesSanctionAccordingToCircumstancesAndLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28Sanction :
    LegalModel (SanctionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 28 "1"
       "社区矫正对象违反法律法规或者监督管理规定的，应当视情节依法给予训诫、警告、提请公安机关予以治安管理处罚，或者依法提请撤销缓刑、撤销假释、对暂予监外执行的收监执行。"
     methods := [.literal]
     conclusion := "违反法律法规或者监督管理规定 ∧ 视情节依法给予训诫、警告、提请治安管理处罚或者提请撤销缓刑、撤销假释、收监执行的，第28条第一款第三句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第28条第一款第三句违规处理的二要件：“违反法律法规或者监督管理规定”“视情节”“训诫、警告、提请公安机关予以治安管理处罚，或者依法提请撤销缓刑、撤销假释、对暂予监外执行的收监执行”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否违反法律法规或者监督管理规定，是否视情节依法给予相应处理。"] },
   fun f =>
     f.violatesLawsOrSupervisionRules.and
       f.imposesSanctionAccordingToCircumstancesAndLaw⟩

theorem art28_sanction_iff (f : SanctionFacts) :
    art28Sanction.expected f = .established ↔
      (f.violatesLawsOrSupervisionRules = .established ∧
        f.imposesSanctionAccordingToCircumstancesAndLaw = .established) := by
  unfold art28Sanction
  simp only [FactStatus.and_eq_established_iff]

theorem art28_sanction_negated_iff (f : SanctionFacts) :
    art28Sanction.expected f = .negated ↔
      (f.violatesLawsOrSupervisionRules = .negated ∨
        f.imposesSanctionAccordingToCircumstancesAndLaw = .negated) := by
  unfold art28Sanction
  simp only [FactStatus.and_eq_negated_iff]

theorem art28_sanction_edges :
    art28Sanction.expected ⟨.established, .established⟩ = .established ∧
    art28Sanction.expected ⟨.negated, .established⟩ = .negated ∧
    art28Sanction.expected ⟨.established, .negated⟩ = .negated ∧
    art28Sanction.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 四、第28条第二款：考核结果作为认定依据 -/

@[legal_model] structure AssessmentBasisFacts where
  /-- 考核结果。 -/
  assessmentResult : FactStatus
  /-- 作为认定其是否确有悔改表现或者是否严重违反监督管理规定的依据。 -/
  usedAsBasisForRepentanceOrSeriousViolation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28AssessmentBasis :
    LegalModel (AssessmentBasisFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 28 "2"
       "对社区矫正对象的考核结果，可以作为认定其是否确有悔改表现或者是否严重违反监督管理规定的依据。"
     methods := [.literal]
     conclusion := "考核结果 ∧ 作为认定其是否确有悔改表现或者是否严重违反监督管理规定依据的，第28条第二款要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第28条第二款考核结果作用的二要件：“考核结果”“确有悔改表现或者严重违反监督管理规定”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否有考核结果，是否将其作为认定其是否确有悔改表现或者是否严重违反监督管理规定的依据。"] },
   fun f =>
     f.assessmentResult.and f.usedAsBasisForRepentanceOrSeriousViolation⟩

theorem art28_assessment_basis_iff (f : AssessmentBasisFacts) :
    art28AssessmentBasis.expected f = .established ↔
      (f.assessmentResult = .established ∧
        f.usedAsBasisForRepentanceOrSeriousViolation = .established) := by
  unfold art28AssessmentBasis
  simp only [FactStatus.and_eq_established_iff]

theorem art28_assessment_basis_negated_iff (f : AssessmentBasisFacts) :
    art28AssessmentBasis.expected f = .negated ↔
      (f.assessmentResult = .negated ∨
        f.usedAsBasisForRepentanceOrSeriousViolation = .negated) := by
  unfold art28AssessmentBasis
  simp only [FactStatus.and_eq_negated_iff]

theorem art28_assessment_basis_edges :
    art28AssessmentBasis.expected ⟨.established, .established⟩ = .established ∧
    art28AssessmentBasis.expected ⟨.negated, .established⟩ = .negated ∧
    art28AssessmentBasis.expected ⟨.established, .negated⟩ = .negated ∧
    art28AssessmentBasis.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art28AssessmentAndRewardPunishment.reading.source.provision.article.base,
        art28AssessmentAndRewardPunishment.reading.source.provision.paragraph),
      (art28Praise.reading.source.provision.article.base,
        art28Praise.reading.source.provision.paragraph),
      (art28Sanction.reading.source.provision.article.base,
        art28Sanction.reading.source.provision.paragraph),
      (art28AssessmentBasis.reading.source.provision.article.base,
        art28AssessmentBasis.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(28, "1"), (28, "1"), (28, "1"), (28, "2")] := rfl

end CnLaw.Semantics.CommunityCorrections.AssessmentRewardPunishment
