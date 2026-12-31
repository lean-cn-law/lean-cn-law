import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第七十二条：职业体育发展体系与俱乐部治理

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第七十二条：

国家完善职业体育发展体系，拓展职业体育发展渠道，支持运动员、教练员职业化发展，提高职业体育的成熟度和规范化水平。

职业体育俱乐部应当健全内部治理机制，完善法人治理结构，充分发挥其市场主体作用。

本模块核验第72条：完善职业体育发展体系 ∧ 拓展发展渠道 ∧ 支持运动员、教练员职业化发展 ∧ 提高职业体育成熟度和规范化水平 ∧ 俱乐部健全内部治理机制 ∧ 完善法人治理结构 ∧ 充分发挥市场主体作用 → 第72条要求成立。
各项要求与治理结构的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.ProfessionalSportsSystem

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 72, "1"⟩
  quotation := "国家完善职业体育发展体系，拓展职业体育发展渠道，支持运动员、教练员职业化发展，提高职业体育的成熟度和规范化水平。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 72, "2"⟩
  quotation := "职业体育俱乐部应当健全内部治理机制，完善法人治理结构，充分发挥其市场主体作用。"

@[legal_model] structure ProfessionalSportsSystemFacts where
  /-- 国家完善职业体育发展体系。 -/
  improvesProfessionalSportsDevelopmentSystem : FactStatus
  /-- 拓展职业体育发展渠道。 -/
  expandsProfessionalSportsDevelopmentChannels : FactStatus
  /-- 支持运动员、教练员职业化发展。 -/
  supportsProfessionalDevelopmentOfAthletesAndCoaches : FactStatus
  /-- 提高职业体育的成熟度和规范化水平。 -/
  improvesMaturityAndStandardizationLevel : FactStatus
  /-- 职业体育俱乐部健全内部治理机制。 -/
  clubsImproveInternalGovernanceMechanism : FactStatus
  /-- 完善法人治理结构。 -/
  clubsImproveCorporateGovernanceStructure : FactStatus
  /-- 充分发挥其市场主体作用。 -/
  clubsGiveFullPlayToMarketEntityRole : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art72ProfessionalSportsSystem :
    LegalModel (ProfessionalSportsSystemFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定职业体育俱乐部应健全内部治理机制、完善法人治理结构并发挥市场主体作用。"⟩]
     conclusion := "完善职业体育发展体系 ∧ 拓展发展渠道 ∧ 支持运动员教练员职业化发展 ∧ 提高成熟度和规范化水平 ∧ 俱乐部健全内部治理机制 ∧ 完善法人治理结构 ∧ 发挥市场主体作用的，第72条要求成立；七要件之一不成立的不成立。"
     scopeNote := "只核第72条七要件：发展体系、渠道、职业化、成熟度规范化及俱乐部治理的认定由外部事实或有权解释核定。"
     externalFacts := ["是否完善职业体育发展体系，是否拓展发展渠道，是否支持运动员、教练员职业化发展，是否提高成熟度和规范化水平，是否俱乐部健全内部治理机制，是否完善法人治理结构，是否发挥市场主体作用。"] },
   fun f =>
     ((((((f.improvesProfessionalSportsDevelopmentSystem.and
        f.expandsProfessionalSportsDevelopmentChannels).and
        f.supportsProfessionalDevelopmentOfAthletesAndCoaches).and
        f.improvesMaturityAndStandardizationLevel).and
        f.clubsImproveInternalGovernanceMechanism).and
        f.clubsImproveCorporateGovernanceStructure).and
        f.clubsGiveFullPlayToMarketEntityRole)⟩

theorem art72_professional_sports_system_iff (f : ProfessionalSportsSystemFacts) :
    art72ProfessionalSportsSystem.expected f = .established ↔
      (f.improvesProfessionalSportsDevelopmentSystem = .established ∧
        f.expandsProfessionalSportsDevelopmentChannels = .established ∧
        f.supportsProfessionalDevelopmentOfAthletesAndCoaches = .established ∧
        f.improvesMaturityAndStandardizationLevel = .established ∧
        f.clubsImproveInternalGovernanceMechanism = .established ∧
        f.clubsImproveCorporateGovernanceStructure = .established ∧
        f.clubsGiveFullPlayToMarketEntityRole = .established) := by
  unfold art72ProfessionalSportsSystem
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art72_professional_sports_system_negated_iff (f : ProfessionalSportsSystemFacts) :
    art72ProfessionalSportsSystem.expected f = .negated ↔
      (f.improvesProfessionalSportsDevelopmentSystem = .negated ∨
        f.expandsProfessionalSportsDevelopmentChannels = .negated ∨
        f.supportsProfessionalDevelopmentOfAthletesAndCoaches = .negated ∨
        f.improvesMaturityAndStandardizationLevel = .negated ∨
        f.clubsImproveInternalGovernanceMechanism = .negated ∨
        f.clubsImproveCorporateGovernanceStructure = .negated ∨
        f.clubsGiveFullPlayToMarketEntityRole = .negated) := by
  unfold art72ProfessionalSportsSystem
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art72_professional_sports_system_edges :
    art72ProfessionalSportsSystem.expected ⟨.established, .established, .established, .established, .established, .established, .established⟩ = .established ∧
    art72ProfessionalSportsSystem.expected ⟨.negated, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art72ProfessionalSportsSystem.expected ⟨.established, .negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art72ProfessionalSportsSystem.expected ⟨.established, .established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art72ProfessionalSportsSystem.expected ⟨.established, .established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art72ProfessionalSportsSystem.expected ⟨.established, .established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art72ProfessionalSportsSystem.expected ⟨.established, .established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art72ProfessionalSportsSystem.expected ⟨.established, .established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art72ProfessionalSportsSystem.expected ⟨.undetermined, .established, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision article and paragraph"]
theorem art72_supporting_provision :
    paragraph2Text.provision.article.base = 72 ∧
      paragraph2Text.provision.paragraph = "2" := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art72ProfessionalSportsSystem.reading.source.provision.article.base,
        art72ProfessionalSportsSystem.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(72, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.ProfessionalSportsSystem
