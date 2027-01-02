import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第十四条：对外体育交往

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第十四条：

国家鼓励开展对外体育交往，弘扬奥林匹克精神，支持参与国际体育运动。

对外体育交往坚持独立自主、平等互利、相互尊重的原则，维护国家主权、安全、发展利益和尊严，遵守中华人民共和国缔结或者参加的国际条约。

本模块核验第14条六要件：鼓励开展对外体育交往 ∧ 弘扬奥林匹克精神 ∧ 支持参与国际体育运动 ∧ 坚持独立自主、平等互利、相互尊重的原则 ∧ 维护国家主权、安全、发展利益和尊严 ∧ 遵守中华人民共和国缔结或者参加的国际条约 → 第14条要求成立。
各项原则与认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.InternationalExchanges

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 14, "1"⟩
  quotation := "国家鼓励开展对外体育交往，弘扬奥林匹克精神，支持参与国际体育运动。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 14, "2"⟩
  quotation := "对外体育交往坚持独立自主、平等互利、相互尊重的原则，维护国家主权、安全、发展利益和尊严，遵守中华人民共和国缔结或者参加的国际条约。"

@[legal_model] structure InternationalExchangesFacts where
  /-- 国家鼓励开展对外体育交往。 -/
  encouragesForeignSportsExchanges : FactStatus
  /-- 弘扬奥林匹克精神。 -/
  carriesForwardOlympicSpirit : FactStatus
  /-- 支持参与国际体育运动。 -/
  supportsParticipationInInternationalSports : FactStatus
  /-- 对外体育交往坚持独立自主、平等互利、相互尊重的原则。 -/
  adheresToPrinciplesOfEqualityAndMutualRespect : FactStatus
  /-- 维护国家主权、安全、发展利益和尊严。 -/
  safeguardsSovereigntySecurityAndDevelopmentInterests : FactStatus
  /-- 遵守中华人民共和国缔结或者参加的国际条约。 -/
  compliesWithConcludedOrAccededInternationalTreaties : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14InternationalExchanges :
    LegalModel (InternationalExchangesFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定对外体育交往应坚持的原则、维护的利益和遵守的国际条约。"⟩]
     conclusion := "鼓励开展对外体育交往 ∧ 弘扬奥林匹克精神 ∧ 支持参与国际体育运动 ∧ 坚持独立自主、平等互利、相互尊重的原则 ∧ 维护国家主权、安全、发展利益和尊严 ∧ 遵守中华人民共和国缔结或者参加的国际条约的，第14条要求成立；六要件之一不成立的不成立。"
     scopeNote := "只核第14条六要件：各项原则及国际条约义务的认定由外部事实或有权解释核定。"
     externalFacts := ["是否鼓励开展对外体育交往，是否弘扬奥林匹克精神，是否支持参与国际体育运动，是否坚持独立自主、平等互利、相互尊重的原则，是否维护国家主权、安全、发展利益和尊严，是否遵守中华人民共和国缔结或者参加的国际条约。"] },
   fun f =>
     (((((f.encouragesForeignSportsExchanges.and
        f.carriesForwardOlympicSpirit).and
        f.supportsParticipationInInternationalSports).and
        f.adheresToPrinciplesOfEqualityAndMutualRespect).and
        f.safeguardsSovereigntySecurityAndDevelopmentInterests).and
        f.compliesWithConcludedOrAccededInternationalTreaties)⟩

theorem art14_international_exchanges_iff (f : InternationalExchangesFacts) :
    art14InternationalExchanges.expected f = .established ↔
      (f.encouragesForeignSportsExchanges = .established ∧
        f.carriesForwardOlympicSpirit = .established ∧
        f.supportsParticipationInInternationalSports = .established ∧
        f.adheresToPrinciplesOfEqualityAndMutualRespect = .established ∧
        f.safeguardsSovereigntySecurityAndDevelopmentInterests = .established ∧
        f.compliesWithConcludedOrAccededInternationalTreaties = .established) := by
  unfold art14InternationalExchanges
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art14_international_exchanges_negated_iff (f : InternationalExchangesFacts) :
    art14InternationalExchanges.expected f = .negated ↔
      (f.encouragesForeignSportsExchanges = .negated ∨
        f.carriesForwardOlympicSpirit = .negated ∨
        f.supportsParticipationInInternationalSports = .negated ∨
        f.adheresToPrinciplesOfEqualityAndMutualRespect = .negated ∨
        f.safeguardsSovereigntySecurityAndDevelopmentInterests = .negated ∨
        f.compliesWithConcludedOrAccededInternationalTreaties = .negated) := by
  unfold art14InternationalExchanges
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art14_international_exchanges_edges :
    art14InternationalExchanges.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art14InternationalExchanges.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art14InternationalExchanges.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art14InternationalExchanges.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art14InternationalExchanges.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art14InternationalExchanges.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art14InternationalExchanges.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art14InternationalExchanges.expected ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision article and paragraph"]
theorem art14_supporting_provision :
    paragraph2Text.provision.article.base = 14 ∧
      paragraph2Text.provision.paragraph = "2" := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art14InternationalExchanges.reading.source.provision.article.base,
        art14InternationalExchanges.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(14, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.InternationalExchanges
