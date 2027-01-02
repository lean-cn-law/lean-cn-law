import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第五十一条：公平竞争、体育道德与禁止赌博

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第五十一条：

体育赛事实行公平竞争的原则。

体育赛事活动组织者和运动员、教练员、裁判员应当遵守体育道德和体育赛事规则，不得弄虚作假、营私舞弊。

严禁任何组织和个人利用体育赛事从事赌博活动。

本模块核验第51条：体育赛事实行公平竞争原则 ∧ 组织者和运动员、教练员、裁判员遵守体育道德和赛事规则 ∧ 不弄虚作假、营私舞弊 ∧ 严禁任何组织和个人利用体育赛事从事赌博活动 → 第51条要求成立。
各项要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.FairCompetitionAndAntiGambling

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 51, "1"⟩
  quotation := "体育赛事实行公平竞争的原则。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 51, "2"⟩
  quotation := "体育赛事活动组织者和运动员、教练员、裁判员应当遵守体育道德和体育赛事规则，不得弄虚作假、营私舞弊。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 51, "3"⟩
  quotation := "严禁任何组织和个人利用体育赛事从事赌博活动。"

@[legal_model] structure FairCompetitionAndAntiGamblingFacts where
  /-- 体育赛事实行公平竞争的原则。 -/
  sportsEventsFollowFairCompetitionPrinciple : FactStatus
  /-- 组织者和运动员、教练员、裁判员遵守体育道德和体育赛事规则。 -/
  organizersAndAthletesCoachesRefereesAbideByEthicsAndRules : FactStatus
  /-- 不得弄虚作假、营私舞弊。 -/
  noFraudOrFavoritismOrMalpractice : FactStatus
  /-- 严禁任何组织和个人利用体育赛事从事赌博活动。 -/
  strictProhibitionOnUsingSportsEventsForGambling : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art51FairCompetitionAndAntiGambling :
    LegalModel (FairCompetitionAndAntiGamblingFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定组织者和运动员、教练员、裁判员遵守体育道德和赛事规则，不得弄虚作假、营私舞弊。"⟩,
       ⟨paragraph3Text, .relatedProvision, "第三款规定严禁任何组织和个人利用体育赛事从事赌博活动。"⟩]
     conclusion := "体育赛事实行公平竞争原则 ∧ 组织者和运动员、教练员、裁判员遵守体育道德和赛事规则 ∧ 不弄虚作假、营私舞弊 ∧ 严禁任何组织和个人利用体育赛事从事赌博活动的，第51条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第51条四要件：公平竞争、体育道德与赛事规则、弄虚作假和赌博的认定由外部事实或有权解释核定；“不得”“严禁”分别作为“不实施”与“禁止发生”的事实入参。"
     externalFacts := ["是否体育赛事实行公平竞争原则，是否组织者和运动员、教练员、裁判员遵守体育道德和赛事规则，是否不存在弄虚作假、营私舞弊，是否不存在任何组织和个人利用体育赛事从事赌博活动。"] },
   fun f =>
     ((f.sportsEventsFollowFairCompetitionPrinciple.and
        f.organizersAndAthletesCoachesRefereesAbideByEthicsAndRules).and
        f.noFraudOrFavoritismOrMalpractice).and
        f.strictProhibitionOnUsingSportsEventsForGambling⟩

theorem art51_fair_competition_anti_gambling_iff (f : FairCompetitionAndAntiGamblingFacts) :
    art51FairCompetitionAndAntiGambling.expected f = .established ↔
      (f.sportsEventsFollowFairCompetitionPrinciple = .established ∧
        f.organizersAndAthletesCoachesRefereesAbideByEthicsAndRules = .established ∧
        f.noFraudOrFavoritismOrMalpractice = .established ∧
        f.strictProhibitionOnUsingSportsEventsForGambling = .established) := by
  unfold art51FairCompetitionAndAntiGambling
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art51_fair_competition_anti_gambling_negated_iff (f : FairCompetitionAndAntiGamblingFacts) :
    art51FairCompetitionAndAntiGambling.expected f = .negated ↔
      (f.sportsEventsFollowFairCompetitionPrinciple = .negated ∨
        f.organizersAndAthletesCoachesRefereesAbideByEthicsAndRules = .negated ∨
        f.noFraudOrFavoritismOrMalpractice = .negated ∨
        f.strictProhibitionOnUsingSportsEventsForGambling = .negated) := by
  unfold art51FairCompetitionAndAntiGambling
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art51_fair_competition_anti_gambling_edges :
    art51FairCompetitionAndAntiGambling.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art51FairCompetitionAndAntiGambling.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art51FairCompetitionAndAntiGambling.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art51FairCompetitionAndAntiGambling.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art51FairCompetitionAndAntiGambling.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art51FairCompetitionAndAntiGambling.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision articles and paragraphs"]
theorem art51_supporting_provisions :
    (paragraph2Text.provision.article.base = 51 ∧ paragraph2Text.provision.paragraph = "2") ∧
    (paragraph3Text.provision.article.base = 51 ∧ paragraph3Text.provision.paragraph = "3") := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art51FairCompetitionAndAntiGambling.reading.source.provision.article.base,
        art51FairCompetitionAndAntiGambling.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(51, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.FairCompetitionAndAntiGambling
