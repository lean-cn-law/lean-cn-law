import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国英雄烈士保护法》第二条：尊崇铭记与历史功勋

现行《中华人民共和国英雄烈士保护法》（`cn_02_045`，2018-04-27 通过，2018-05-01 施行）第二条：

国家和人民永远尊崇、铭记英雄烈士为国家、人民和民族作出的牺牲和贡献。

近代以来，为了争取民族独立和人民解放，实现国家富强和人民幸福，促进世界和平和人类进步而毕生奋斗、英勇献身的英雄烈士，功勋彪炳史册，精神永垂不朽。

本模块分款核验第2条：
- 第1款：国家和人民永远尊崇、铭记英雄烈士为国家、人民和民族作出的牺牲和贡献 → 第1款要求成立。
- 第2款：为民族独立人民解放、国家富强人民幸福、世界和平人类进步奋斗献身的英雄烈士 ∧ 功勋彪炳史册、精神永垂不朽 → 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.HeroesMartyrs.ReverenceAndHistoricalMemory

open CnLaw CnLaw.Organization

@[legal_model] structure ReverenceFacts where
  /-- 国家和人民永远尊崇、铭记英雄烈士为国家、人民和民族作出的牺牲和贡献。 -/
  stateAndPeopleRevereAndRememberSacrificesAndContributions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2Reverence :
    LegalModel (ReverenceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 2 "1"
       "国家和人民永远尊崇、铭记英雄烈士为国家、人民和民族作出的牺牲和贡献。"
     methods := [.literal]
     conclusion := "国家和人民尊崇铭记英雄烈士牺牲和贡献的，第2条第1款要求成立；否则不成立。"
     scopeNote := "只核第2条第1款：尊崇铭记及英雄烈士牺牲贡献的认定由外部事实或有权解释核定。"
     externalFacts := ["国家和人民是否永远尊崇、铭记英雄烈士为国家、人民和民族作出的牺牲和贡献。"] },
   fun f => f.stateAndPeopleRevereAndRememberSacrificesAndContributions⟩

theorem art2_reverence_iff (f : ReverenceFacts) :
    art2Reverence.expected f = .established ↔
      f.stateAndPeopleRevereAndRememberSacrificesAndContributions = .established := by
  unfold art2Reverence
  rfl

theorem art2_reverence_negated_iff (f : ReverenceFacts) :
    art2Reverence.expected f = .negated ↔
      f.stateAndPeopleRevereAndRememberSacrificesAndContributions = .negated := by
  unfold art2Reverence
  rfl

theorem art2_reverence_edges :
    art2Reverence.expected ⟨.established⟩ = .established ∧
    art2Reverence.expected ⟨.negated⟩ = .negated ∧
    art2Reverence.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure HistoricalMeritFacts where
  /-- 近代以来为争取民族独立和人民解放，实现国家富强和人民幸福，促进世界和平和人类进步而毕生奋斗、英勇献身的英雄烈士。 -/
  heroesWhoDevotedLivesToNationalIndependenceLiberationProsperityHappinessPeaceAndProgress : FactStatus
  /-- 功勋彪炳史册，精神永垂不朽。 -/
  meritsShineInHistoryAndSpiritEnduresForever : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2HistoricalMerit :
    LegalModel (HistoricalMeritFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 2 "2"
       "近代以来，为了争取民族独立和人民解放，实现国家富强和人民幸福，促进世界和平和人类进步而毕生奋斗、英勇献身的英雄烈士，功勋彪炳史册，精神永垂不朽。"
     methods := [.literal]
     conclusion := "属于近代以来为民族独立人民解放、国家富强人民幸福、世界和平人类进步而奋斗献身的英雄烈士 ∧ 其功勋彪炳史册精神永垂不朽的，第2条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第2条第2款两要件：英雄烈士范围、奋斗献身及功勋精神永存的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于近代以来为了争取民族独立和人民解放，实现国家富强和人民幸福，促进世界和平和人类进步而毕生奋斗、英勇献身的英雄烈士", "是否功勋彪炳史册，精神永垂不朽"] },
   fun f =>
     f.heroesWhoDevotedLivesToNationalIndependenceLiberationProsperityHappinessPeaceAndProgress.and
       f.meritsShineInHistoryAndSpiritEnduresForever⟩

theorem art2_historical_merit_iff (f : HistoricalMeritFacts) :
    art2HistoricalMerit.expected f = .established ↔
      (f.heroesWhoDevotedLivesToNationalIndependenceLiberationProsperityHappinessPeaceAndProgress = .established ∧
        f.meritsShineInHistoryAndSpiritEnduresForever = .established) := by
  unfold art2HistoricalMerit
  simp only [FactStatus.and_eq_established_iff]

theorem art2_historical_merit_negated_iff (f : HistoricalMeritFacts) :
    art2HistoricalMerit.expected f = .negated ↔
      (f.heroesWhoDevotedLivesToNationalIndependenceLiberationProsperityHappinessPeaceAndProgress = .negated ∨
        f.meritsShineInHistoryAndSpiritEnduresForever = .negated) := by
  unfold art2HistoricalMerit
  simp only [FactStatus.and_eq_negated_iff]

theorem art2_historical_merit_edges :
    art2HistoricalMerit.expected ⟨.established, .established⟩ = .established ∧
    art2HistoricalMerit.expected ⟨.negated, .established⟩ = .negated ∧
    art2HistoricalMerit.expected ⟨.established, .negated⟩ = .negated ∧
    art2HistoricalMerit.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art2Reverence.reading.source.provision.article.base,
        art2Reverence.reading.source.provision.paragraph),
     (art2HistoricalMerit.reading.source.provision.article.base,
        art2HistoricalMerit.reading.source.provision.paragraph)] =
      [(2, "1"), (2, "2")] := rfl

end CnLaw.Semantics.Constitutional.HeroesMartyrs.ReverenceAndHistoricalMemory
