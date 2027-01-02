import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第七条：表彰、奖励

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第七条：

对在社区矫正工作中做出突出贡献的组织、个人，按照国家有关规定给予表彰、奖励。

本模块核验第7条：在社区矫正工作中做出突出贡献 ∧ 组织、个人 ∧ 按照国家有关规定给予表彰、奖励 → 第7条要求成立。
“做出突出贡献”“组织、个人”“按照国家有关规定”“表彰、奖励”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.Commendation

open CnLaw CnLaw.Organization

@[legal_model] structure CommendationFacts where
  /-- 在社区矫正工作中做出突出贡献。 -/
  makesOutstandingContribution : FactStatus
  /-- 组织、个人。 -/
  isOrganizationOrIndividual : FactStatus
  /-- 按照国家有关规定给予表彰、奖励。 -/
  givesCommendationOrRewardAccordingToStateRegulations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7Commendation :
    LegalModel (CommendationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 7 "1"
       "对在社区矫正工作中做出突出贡献的组织、个人，按照国家有关规定给予表彰、奖励。"
     methods := [.literal]
     conclusion := "在社区矫正工作中做出突出贡献 ∧ 组织、个人 ∧ 按照国家有关规定给予表彰、奖励的，第7条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第7条表彰、奖励的三要件：“做出突出贡献”“组织、个人”“按照国家有关规定”“表彰、奖励”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在社区矫正工作中做出突出贡献，是否组织、个人，是否按照国家有关规定给予表彰、奖励。"] },
   fun f =>
     (f.makesOutstandingContribution.and f.isOrganizationOrIndividual).and
       f.givesCommendationOrRewardAccordingToStateRegulations⟩

theorem art7_commendation_iff (f : CommendationFacts) :
    art7Commendation.expected f = .established ↔
      (f.makesOutstandingContribution = .established ∧
        f.isOrganizationOrIndividual = .established ∧
        f.givesCommendationOrRewardAccordingToStateRegulations = .established) := by
  unfold art7Commendation
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art7_commendation_negated_iff (f : CommendationFacts) :
    art7Commendation.expected f = .negated ↔
      (f.makesOutstandingContribution = .negated ∨
        f.isOrganizationOrIndividual = .negated ∨
        f.givesCommendationOrRewardAccordingToStateRegulations = .negated) := by
  unfold art7Commendation
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art7_commendation_edges :
    art7Commendation.expected ⟨.established, .established, .established⟩ = .established ∧
    art7Commendation.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art7Commendation.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art7Commendation.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art7Commendation.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art7Commendation.reading.source.provision.article.base,
        art7Commendation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(7, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.Commendation
