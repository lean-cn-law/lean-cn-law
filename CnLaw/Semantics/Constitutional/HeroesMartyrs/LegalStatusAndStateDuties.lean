import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国英雄烈士保护法》第三条：英雄烈士事迹精神地位、国家职责与社会崇尚

现行《中华人民共和国英雄烈士保护法》（`cn_02_045`，2018-04-27 通过，2018-05-01 施行）第三条：

英雄烈士事迹和精神是中华民族的共同历史记忆和社会主义核心价值观的重要体现。

国家保护英雄烈士，对英雄烈士予以褒扬、纪念，加强对英雄烈士事迹和精神的宣传、教育，维护英雄烈士尊严和合法权益。

全社会都应当崇尚、学习、捍卫英雄烈士。

本模块分款核验第3条：
- 第1款：共同历史记忆 ∧ 社会主义核心价值观重要体现 → 第1款要求成立。
- 第2款：保护 ∧ 褒扬纪念 ∧ 宣传加强教育 ∧ 维护尊严合法权益 → 第2款要求成立。
- 第3款：崇尚 ∧ 学习 ∧ 捍卫 → 第3款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.HeroesMartyrs.LegalStatusAndStateDuties

open CnLaw CnLaw.Organization

@[legal_model] structure StatusFacts where
  /-- 英雄烈士事迹和精神是中华民族的共同历史记忆。 -/
  commonHistoricalMemoryOfChineseNation : FactStatus
  /-- 英雄烈士事迹和精神是社会主义核心价值观的重要体现。 -/
  importantEmbodimentOfCoreSocialistValues : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3Status :
    LegalModel (StatusFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 3 "1"
       "英雄烈士事迹和精神是中华民族的共同历史记忆和社会主义核心价值观的重要体现。"
     methods := [.literal]
     conclusion := "英雄烈士事迹和精神属于中华民族共同历史记忆 ∧ 社会主义核心价值观重要体现的，第3条第1款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第3条第1款两要件：共同历史记忆及社会主义核心价值观重要体现的认定由外部事实或有权解释核定。"
     externalFacts := ["英雄烈士事迹和精神是否是中华民族的共同历史记忆", "是否是社会主义核心价值观的重要体现"] },
   fun f =>
     f.commonHistoricalMemoryOfChineseNation.and
       f.importantEmbodimentOfCoreSocialistValues⟩

theorem art3_status_iff (f : StatusFacts) :
    art3Status.expected f = .established ↔
      (f.commonHistoricalMemoryOfChineseNation = .established ∧
        f.importantEmbodimentOfCoreSocialistValues = .established) := by
  unfold art3Status
  simp only [FactStatus.and_eq_established_iff]

theorem art3_status_negated_iff (f : StatusFacts) :
    art3Status.expected f = .negated ↔
      (f.commonHistoricalMemoryOfChineseNation = .negated ∨
        f.importantEmbodimentOfCoreSocialistValues = .negated) := by
  unfold art3Status
  simp only [FactStatus.and_eq_negated_iff]

theorem art3_status_edges :
    art3Status.expected ⟨.established, .established⟩ = .established ∧
    art3Status.expected ⟨.negated, .established⟩ = .negated ∧
    art3Status.expected ⟨.established, .negated⟩ = .negated ∧
    art3Status.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure StateDutiesFacts where
  /-- 国家保护英雄烈士。 -/
  stateProtectsHeroesAndMartyrs : FactStatus
  /-- 对英雄烈士予以褒扬、纪念。 -/
  commendsAndCommemoratesHeroesAndMartyrs : FactStatus
  /-- 加强对英雄烈士事迹和精神的宣传、教育。 -/
  strengthensPublicityAndEducationOnDeedsAndSpirit : FactStatus
  /-- 维护英雄烈士尊严和合法权益。 -/
  safeguardsDignityAndLawfulRightsOfHeroesAndMartyrs : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3StateDuties :
    LegalModel (StateDutiesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 3 "2"
       "国家保护英雄烈士，对英雄烈士予以褒扬、纪念，加强对英雄烈士事迹和精神的宣传、教育，维护英雄烈士尊严和合法权益。"
     methods := [.literal]
     conclusion := "保护 ∧ 褒扬纪念 ∧ 宣传教育 ∧ 维护尊严合法权益的，第3条第2款要求成立；四项之一不成立的不成立。"
     scopeNote := "只核第3条第2款四要件：保护、褒扬纪念、宣传教育及维护尊严合法权益的认定由外部事实或有权解释核定。"
     externalFacts := ["国家是否保护英雄烈士", "是否对英雄烈士予以褒扬、纪念", "是否加强对英雄烈士事迹和精神的宣传、教育", "是否维护英雄烈士尊严和合法权益"] },
   fun f =>
     (f.stateProtectsHeroesAndMartyrs.and
        f.commendsAndCommemoratesHeroesAndMartyrs).and
        (f.strengthensPublicityAndEducationOnDeedsAndSpirit.and
          f.safeguardsDignityAndLawfulRightsOfHeroesAndMartyrs)⟩

theorem art3_state_duties_iff (f : StateDutiesFacts) :
    art3StateDuties.expected f = .established ↔
      (f.stateProtectsHeroesAndMartyrs = .established ∧
        f.commendsAndCommemoratesHeroesAndMartyrs = .established ∧
        f.strengthensPublicityAndEducationOnDeedsAndSpirit = .established ∧
        f.safeguardsDignityAndLawfulRightsOfHeroesAndMartyrs = .established) := by
  unfold art3StateDuties
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art3_state_duties_negated_iff (f : StateDutiesFacts) :
    art3StateDuties.expected f = .negated ↔
      (f.stateProtectsHeroesAndMartyrs = .negated ∨
        f.commendsAndCommemoratesHeroesAndMartyrs = .negated ∨
        f.strengthensPublicityAndEducationOnDeedsAndSpirit = .negated ∨
        f.safeguardsDignityAndLawfulRightsOfHeroesAndMartyrs = .negated) := by
  unfold art3StateDuties
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art3_state_duties_edges :
    art3StateDuties.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art3StateDuties.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art3StateDuties.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art3StateDuties.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art3StateDuties.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art3StateDuties.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure SocietalReverenceFacts where
  /-- 崇尚英雄烈士。 -/
  wholeSocietyRespectsHeroesAndMartyrs : FactStatus
  /-- 学习英雄烈士。 -/
  wholeSocietyLearnsFromHeroesAndMartyrs : FactStatus
  /-- 捍卫英雄烈士。 -/
  wholeSocietyDefendsHeroesAndMartyrs : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3SocietalReverence :
    LegalModel (SocietalReverenceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 3 "3"
       "全社会都应当崇尚、学习、捍卫英雄烈士。"
     methods := [.literal]
     conclusion := "全社会崇尚 ∧ 学习 ∧ 捍卫英雄烈士的，第3条第3款要求成立；三项之一不成立的不成立。"
     scopeNote := "只核第3条第3款三要件：崇尚、学习及捍卫英雄烈士的认定由外部事实或有权解释核定。"
     externalFacts := ["全社会是否崇尚英雄烈士", "是否学习英雄烈士", "是否捍卫英雄烈士"] },
   fun f =>
     (f.wholeSocietyRespectsHeroesAndMartyrs.and
        f.wholeSocietyLearnsFromHeroesAndMartyrs).and
        f.wholeSocietyDefendsHeroesAndMartyrs⟩

theorem art3_societal_reverence_iff (f : SocietalReverenceFacts) :
    art3SocietalReverence.expected f = .established ↔
      (f.wholeSocietyRespectsHeroesAndMartyrs = .established ∧
        f.wholeSocietyLearnsFromHeroesAndMartyrs = .established ∧
        f.wholeSocietyDefendsHeroesAndMartyrs = .established) := by
  unfold art3SocietalReverence
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art3_societal_reverence_negated_iff (f : SocietalReverenceFacts) :
    art3SocietalReverence.expected f = .negated ↔
      (f.wholeSocietyRespectsHeroesAndMartyrs = .negated ∨
        f.wholeSocietyLearnsFromHeroesAndMartyrs = .negated ∨
        f.wholeSocietyDefendsHeroesAndMartyrs = .negated) := by
  unfold art3SocietalReverence
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art3_societal_reverence_edges :
    art3SocietalReverence.expected ⟨.established, .established, .established⟩ = .established ∧
    art3SocietalReverence.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art3SocietalReverence.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art3SocietalReverence.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art3SocietalReverence.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art3Status.reading.source.provision.article.base,
        art3Status.reading.source.provision.paragraph),
     (art3StateDuties.reading.source.provision.article.base,
        art3StateDuties.reading.source.provision.paragraph),
     (art3SocietalReverence.reading.source.provision.article.base,
        art3SocietalReverence.reading.source.provision.paragraph)] =
      [(3, "1"), (3, "2"), (3, "3")] := rfl

end CnLaw.Semantics.Constitutional.HeroesMartyrs.LegalStatusAndStateDuties
