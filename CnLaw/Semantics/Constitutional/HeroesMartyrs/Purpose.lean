import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国英雄烈士保护法》第一条：立法目的

现行《中华人民共和国英雄烈士保护法》（`cn_02_045`，2018-04-27 通过，2018-05-01 施行）第一条：

为了加强对英雄烈士的保护，维护社会公共利益，传承和弘扬英雄烈士精神、爱国主义精神，培育和践行社会主义核心价值观，激发实现中华民族伟大复兴中国梦的强大精神力量，根据宪法，制定本法。

本模块核验第1条五项目的：加强对英雄烈士的保护 ∧ 维护社会公共利益 ∧ 传承和弘扬英雄烈士精神、爱国主义精神 ∧ 培育和践行社会主义核心价值观 ∧ 激发实现中华民族伟大复兴中国梦的强大精神力量 → 第1条目的要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.HeroesMartyrs.Purpose

open CnLaw CnLaw.Organization

@[legal_model] structure PurposeFacts where
  /-- 加强对英雄烈士的保护。 -/
  strengthenProtectionOfHeroesAndMartyrs : FactStatus
  /-- 维护社会公共利益。 -/
  safeguardPublicInterest : FactStatus
  /-- 传承和弘扬英雄烈士精神、爱国主义精神。 -/
  inheritAndPromoteHeroMartyrsSpiritAndPatriotism : FactStatus
  /-- 培育和践行社会主义核心价值观。 -/
  cultivateAndPracticeCoreSocialistValues : FactStatus
  /-- 激发实现中华民族伟大复兴中国梦的强大精神力量。 -/
  stimulateSpiritualStrengthForChineseDreamRenewal : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1Purpose :
    LegalModel (PurposeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 1 "1"
       "为了加强对英雄烈士的保护，维护社会公共利益，传承和弘扬英雄烈士精神、爱国主义精神，培育和践行社会主义核心价值观，激发实现中华民族伟大复兴中国梦的强大精神力量，根据宪法，制定本法。"
     methods := [.literal]
     conclusion := "加强保护 ∧ 维护公共利益 ∧ 传承弘扬英雄烈士精神和爱国主义精神 ∧ 培育践行核心价值观 ∧ 激发实现中国梦精神力量五项均成立时，第1条目的要求成立；任一项不成立的不成立。"
     scopeNote := "只核第1条五项目的：加强保护、维护公共利益、传承弘扬精神、培育核心价值观及激发精神力量的认定由外部事实或有权解释核定。"
     externalFacts := ["是否加强对英雄烈士的保护", "是否维护社会公共利益", "是否传承和弘扬英雄烈士精神、爱国主义精神", "是否培育和践行社会主义核心价值观", "是否激发实现中华民族伟大复兴中国梦的强大精神力量"] },
   fun f =>
     ((f.strengthenProtectionOfHeroesAndMartyrs.and
        f.safeguardPublicInterest).and
        (f.inheritAndPromoteHeroMartyrsSpiritAndPatriotism.and
          f.cultivateAndPracticeCoreSocialistValues)).and
        f.stimulateSpiritualStrengthForChineseDreamRenewal⟩

theorem art1_purpose_iff (f : PurposeFacts) :
    art1Purpose.expected f = .established ↔
      (f.strengthenProtectionOfHeroesAndMartyrs = .established ∧
        f.safeguardPublicInterest = .established ∧
        f.inheritAndPromoteHeroMartyrsSpiritAndPatriotism = .established ∧
        f.cultivateAndPracticeCoreSocialistValues = .established ∧
        f.stimulateSpiritualStrengthForChineseDreamRenewal = .established) := by
  unfold art1Purpose
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_purpose_negated_iff (f : PurposeFacts) :
    art1Purpose.expected f = .negated ↔
      (f.strengthenProtectionOfHeroesAndMartyrs = .negated ∨
        f.safeguardPublicInterest = .negated ∨
        f.inheritAndPromoteHeroMartyrsSpiritAndPatriotism = .negated ∨
        f.cultivateAndPracticeCoreSocialistValues = .negated ∨
        f.stimulateSpiritualStrengthForChineseDreamRenewal = .negated) := by
  unfold art1Purpose
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_purpose_edges :
    art1Purpose.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art1Purpose.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art1Purpose.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art1Purpose.reading.source.provision.article.base,
        art1Purpose.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(1, "1")] := rfl

end CnLaw.Semantics.Constitutional.HeroesMartyrs.Purpose
