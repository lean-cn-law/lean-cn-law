import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国黑土地保护法》第七条：宣传教育与表彰奖励

现行《中华人民共和国黑土地保护法》（`cn_07_021`，2022-06-24 通过，2022-08-01 施行）第七条分两款：

第一款：各级人民政府应当加强黑土地保护宣传教育，提高全社会的黑土地保护意识。

第二款：对在黑土地保护工作中做出突出贡献的单位和个人，按照国家有关规定给予表彰和奖励。

本模块按两款分别建模：第1款宣传教育和提高意识两项合取；第2款突出贡献条件下表彰与奖励两项条件规范。
本模块不认定立法缺陷；宣传教育、意识提高、突出贡献及表彰奖励的认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.BlackSoil.EducationAndCommendation

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 加强黑土地保护宣传教育。 -/
  strengthensBlackSoilProtectionPublicityAndEducation : FactStatus
  /-- 提高全社会的黑土地保护意识。 -/
  raisesPublicAwarenessOfBlackSoilProtection : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 7 "1"
       "各级人民政府应当加强黑土地保护宣传教育，提高全社会的黑土地保护意识。"
     methods := [.literal]
     conclusion := "加强宣传教育 ∧ 提高全社会黑土地保护意识 两项均成立的，第7条第1款要求成立。"
     scopeNote := "只核第7条第1款宣传教育与意识提高：宣传教育形式、意识提高程度及各级人民政府责任的认定由外部事实或有权解释核定。"
     externalFacts := ["是否加强黑土地保护宣传教育", "是否提高全社会的黑土地保护意识"] },
   fun f =>
     f.strengthensBlackSoilProtectionPublicityAndEducation.and
       f.raisesPublicAwarenessOfBlackSoilProtection⟩

theorem art7_paragraph1_iff (f : Paragraph1Facts) :
    art7Paragraph1.expected f = .established ↔
      (f.strengthensBlackSoilProtectionPublicityAndEducation = .established ∧
        f.raisesPublicAwarenessOfBlackSoilProtection = .established) := by
  unfold art7Paragraph1
  simp only [FactStatus.and_eq_established_iff]

theorem art7_paragraph1_negated_iff (f : Paragraph1Facts) :
    art7Paragraph1.expected f = .negated ↔
      (f.strengthensBlackSoilProtectionPublicityAndEducation = .negated ∨
        f.raisesPublicAwarenessOfBlackSoilProtection = .negated) := by
  unfold art7Paragraph1
  simp only [FactStatus.and_eq_negated_iff]

theorem art7_paragraph1_edges :
    art7Paragraph1.expected ⟨.established, .established⟩ = .established ∧
    art7Paragraph1.expected ⟨.negated, .established⟩ = .negated ∧
    art7Paragraph1.expected ⟨.established, .negated⟩ = .negated ∧
    art7Paragraph1.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 在黑土地保护工作中做出突出贡献。 -/
  madeOutstandingContributionsToBlackSoilProtectionWork : FactStatus
  /-- 按照国家有关规定给予表彰。 -/
  commendedAccordingToRelevantStateProvisions : FactStatus
  /-- 按照国家有关规定给予奖励。 -/
  rewardedAccordingToRelevantStateProvisions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 7 "2"
       "对在黑土地保护工作中做出突出贡献的单位和个人，按照国家有关规定给予表彰和奖励。"
     methods := [.literal]
     conclusion := "做出突出贡献时，须依国家有关规定给予表彰 ∧ 奖励；无突出贡献视为未触发。"
     scopeNote := "只核第7条第2款突出贡献的表彰奖励：突出贡献、单位和个人及国家有关规定的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在黑土地保护工作中做出突出贡献", "是否按照国家有关规定给予表彰", "是否按照国家有关规定给予奖励"] },
   fun f =>
     f.madeOutstandingContributionsToBlackSoilProtectionWork.not.or
       (f.commendedAccordingToRelevantStateProvisions.and
         f.rewardedAccordingToRelevantStateProvisions)⟩

theorem art7_paragraph2_iff (f : Paragraph2Facts) :
    art7Paragraph2.expected f = .established ↔
      (f.madeOutstandingContributionsToBlackSoilProtectionWork = .negated ∨
        (f.commendedAccordingToRelevantStateProvisions = .established ∧
          f.rewardedAccordingToRelevantStateProvisions = .established)) := by
  unfold art7Paragraph2
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff]

theorem art7_paragraph2_negated_iff (f : Paragraph2Facts) :
    art7Paragraph2.expected f = .negated ↔
      (f.madeOutstandingContributionsToBlackSoilProtectionWork = .established ∧
        (f.commendedAccordingToRelevantStateProvisions = .negated ∨
          f.rewardedAccordingToRelevantStateProvisions = .negated)) := by
  unfold art7Paragraph2
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

theorem art7_paragraph2_edges :
    art7Paragraph2.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art7Paragraph2.expected ⟨.established, .established, .established⟩ = .established ∧
    art7Paragraph2.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art7Paragraph2.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art7Paragraph2.expected ⟨.undetermined, .established, .established⟩ = .established ∧
    art7Paragraph2.expected ⟨.undetermined, .undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art7Paragraph1.reading.source.provision.article.base,
        art7Paragraph1.reading.source.provision.paragraph),
     (art7Paragraph2.reading.source.provision.article.base,
        art7Paragraph2.reading.source.provision.paragraph)] =
      [(7, "1"), (7, "2")] := rfl

end CnLaw.Semantics.BlackSoil.EducationAndCommendation
