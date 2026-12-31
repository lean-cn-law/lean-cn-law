import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第六十条：对社区矫正工作人员及其近亲属的侵害行为

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第六十条：

社区矫正对象殴打、威胁、侮辱、骚扰、报复社区矫正机构工作人员和其他依法参与社区矫正工作的人员及其近亲属，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，由公安机关依法给予治安管理处罚。

本模块核验第60条的两组要件：
刑事责任：实施殴打、威胁、侮辱、骚扰、报复社区矫正机构工作人员和其他依法参与社区矫正工作的人员及其近亲属的行为 ∧ 构成犯罪 ∧ 依法追究刑事责任 → 第60条第一句要求成立；
治安处罚：实施上述行为 ∧ 尚不构成犯罪 ∧ 由公安机关依法给予治安管理处罚 → 第60条第二句要求成立。
“殴打、威胁、侮辱、骚扰、报复”“社区矫正机构工作人员和其他依法参与社区矫正工作的人员及其近亲属”“构成犯罪”“尚不构成犯罪”“治安管理处罚”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.StaffRetaliation

open CnLaw CnLaw.Organization

/-! ## 一、第60条第一句：构成犯罪的刑事责任 -/

@[legal_model] structure CriminalLiabilityFacts where
  /-- 殴打、威胁、侮辱、骚扰、报复社区矫正机构工作人员和其他依法参与社区矫正工作的人员及其近亲属。 -/
  commitsActAgainstStaffOrCloseRelatives : FactStatus
  /-- 构成犯罪。 -/
  constitutesCrime : FactStatus
  /-- 依法追究刑事责任。 -/
  pursuesCriminalLiabilityAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art60CriminalLiability :
    LegalModel (CriminalLiabilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 60 "1"
       "社区矫正对象殴打、威胁、侮辱、骚扰、报复社区矫正机构工作人员和其他依法参与社区矫正工作的人员及其近亲属，构成犯罪的，依法追究刑事责任"
     methods := [.literal]
     conclusion := "实施殴打、威胁、侮辱、骚扰、报复行为 ∧ 构成犯罪 ∧ 依法追究刑事责任的，第60条第一句要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第60条第一句刑事责任的三要件：“殴打、威胁、侮辱、骚扰、报复”“社区矫正机构工作人员和其他依法参与社区矫正工作的人员及其近亲属”“构成犯罪”的认定由外部事实或有权解释核定。"
     externalFacts := ["社区矫正对象是否殴打、威胁、侮辱、骚扰、报复社区矫正机构工作人员和其他依法参与社区矫正工作的人员及其近亲属，是否构成犯罪，是否依法追究刑事责任。"] },
   fun f =>
     (f.commitsActAgainstStaffOrCloseRelatives.and f.constitutesCrime).and
       f.pursuesCriminalLiabilityAccordingToLaw⟩

theorem art60_criminal_liability_iff (f : CriminalLiabilityFacts) :
    art60CriminalLiability.expected f = .established ↔
      (f.commitsActAgainstStaffOrCloseRelatives = .established ∧
        f.constitutesCrime = .established ∧
        f.pursuesCriminalLiabilityAccordingToLaw = .established) := by
  unfold art60CriminalLiability
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art60_criminal_liability_negated_iff (f : CriminalLiabilityFacts) :
    art60CriminalLiability.expected f = .negated ↔
      (f.commitsActAgainstStaffOrCloseRelatives = .negated ∨
        f.constitutesCrime = .negated ∨
        f.pursuesCriminalLiabilityAccordingToLaw = .negated) := by
  unfold art60CriminalLiability
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art60_criminal_liability_edges :
    art60CriminalLiability.expected ⟨.established, .established, .established⟩ = .established ∧
    art60CriminalLiability.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art60CriminalLiability.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art60CriminalLiability.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art60CriminalLiability.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第60条第二句：尚不构成犯罪的治安管理处罚 -/

@[legal_model] structure PublicSecurityPenaltyFacts where
  /-- 殴打、威胁、侮辱、骚扰、报复社区矫正机构工作人员和其他依法参与社区矫正工作的人员及其近亲属。 -/
  commitsActAgainstStaffOrCloseRelatives : FactStatus
  /-- 尚不构成犯罪。 -/
  doesNotConstituteCrime : FactStatus
  /-- 由公安机关依法给予治安管理处罚。 -/
  publicSecurityOrganPenalizesAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art60PublicSecurityPenalty :
    LegalModel (PublicSecurityPenaltyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 60 "1"
       "尚不构成犯罪的，由公安机关依法给予治安管理处罚。"
     methods := [.literal]
     conclusion := "实施上述行为 ∧ 尚不构成犯罪 ∧ 由公安机关依法给予治安管理处罚的，第60条第二句要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第60条第二句治安处罚的三要件：“尚不构成犯罪”“公安机关依法给予治安管理处罚”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否实施殴打、威胁、侮辱、骚扰、报复行为，是否尚不构成犯罪，是否由公安机关依法给予治安管理处罚。"] },
   fun f =>
     (f.commitsActAgainstStaffOrCloseRelatives.and f.doesNotConstituteCrime).and
       f.publicSecurityOrganPenalizesAccordingToLaw⟩

theorem art60_public_security_penalty_iff (f : PublicSecurityPenaltyFacts) :
    art60PublicSecurityPenalty.expected f = .established ↔
      (f.commitsActAgainstStaffOrCloseRelatives = .established ∧
        f.doesNotConstituteCrime = .established ∧
        f.publicSecurityOrganPenalizesAccordingToLaw = .established) := by
  unfold art60PublicSecurityPenalty
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art60_public_security_penalty_negated_iff (f : PublicSecurityPenaltyFacts) :
    art60PublicSecurityPenalty.expected f = .negated ↔
      (f.commitsActAgainstStaffOrCloseRelatives = .negated ∨
        f.doesNotConstituteCrime = .negated ∨
        f.publicSecurityOrganPenalizesAccordingToLaw = .negated) := by
  unfold art60PublicSecurityPenalty
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art60_public_security_penalty_edges :
    art60PublicSecurityPenalty.expected ⟨.established, .established, .established⟩ = .established ∧
    art60PublicSecurityPenalty.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art60PublicSecurityPenalty.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art60PublicSecurityPenalty.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art60PublicSecurityPenalty.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art60CriminalLiability.reading.source.provision.article.base,
        art60CriminalLiability.reading.source.provision.paragraph),
      (art60PublicSecurityPenalty.reading.source.provision.article.base,
        art60PublicSecurityPenalty.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(60, "1"), (60, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.StaffRetaliation
