import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第七十一条：体育用品制造业升级、体育服务业培育与产业优惠

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第七十一条：

国家支持体育用品制造业创新发展，鼓励企业加大研发投入，采用新技术、新工艺、新材料，促进体育用品制造业转型升级。

国家培育健身休闲、竞赛表演、场馆服务、体育经纪、体育培训等服务业态，提高体育服务业水平和质量。

符合条件的体育产业，依法享受财政、税收、土地等优惠政策。

本模块核验第71条：支持体育用品制造业创新发展 ∧ 鼓励企业加大研发投入并采用新技术、新工艺、新材料 ∧ 促进体育用品制造业转型升级 ∧ 培育体育服务业态 ∧ 提高体育服务业水平和质量 ∧ 符合条件的体育产业依法享受财政、税收、土地等优惠政策 → 第71条要求成立。
各项支持、培育与优惠的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SportsIndustryUpgrading

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 71, "1"⟩
  quotation := "国家支持体育用品制造业创新发展，鼓励企业加大研发投入，采用新技术、新工艺、新材料，促进体育用品制造业转型升级。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 71, "2"⟩
  quotation := "国家培育健身休闲、竞赛表演、场馆服务、体育经纪、体育培训等服务业态，提高体育服务业水平和质量。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 71, "3"⟩
  quotation := "符合条件的体育产业，依法享受财政、税收、土地等优惠政策。"

@[legal_model] structure SportsIndustryUpgradingFacts where
  /-- 国家支持体育用品制造业创新发展。 -/
  supportsInnovativeDevelopmentOfSportsGoodsManufacturing : FactStatus
  /-- 鼓励企业加大研发投入，采用新技术、新工艺、新材料。 -/
  encouragesEnterprisesToIncreaseRandDAndAdoptNewTech : FactStatus
  /-- 促进体育用品制造业转型升级。 -/
  promotesTransformationAndUpgradingOfSportsGoodsManufacturing : FactStatus
  /-- 国家培育健身休闲、竞赛表演、场馆服务、体育经纪、体育培训等服务业态。 -/
  cultivatesSportsServiceSectors : FactStatus
  /-- 提高体育服务业水平和质量。 -/
  improvesLevelAndQualityOfSportsServiceIndustry : FactStatus
  /-- 符合条件的体育产业依法享受财政、税收、土地等优惠政策。 -/
  qualifiedSportsIndustriesEnjoyPreferentialPolicies : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art71SportsIndustryUpgrading :
    LegalModel (SportsIndustryUpgradingFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定培育健身休闲、竞赛表演、场馆服务、体育经纪、体育培训等服务业态并提高服务水平质量。"⟩,
       ⟨paragraph3Text, .relatedProvision, "第三款规定符合条件的体育产业依法享受财政、税收、土地等优惠政策。"⟩]
     conclusion := "支持体育用品制造业创新发展 ∧ 鼓励企业加大研发投入采用新技术新工艺新材料 ∧ 促进制造业转型升级 ∧ 培育服务业态 ∧ 提高服务业水平质量 ∧ 符合条件产业享受优惠政策的，第71条要求成立；六要件之一不成立的不成立。"
     scopeNote := "只核第71条六要件：创新、研发投入、转型升级、服务业态、服务质量与优惠政策的认定由外部事实或有权解释核定；“等”为开放式列举。"
     externalFacts := ["是否支持体育用品制造业创新发展，是否鼓励企业加大研发投入并采用新技术新工艺新材料，是否促进体育用品制造业转型升级，是否培育体育服务业态，是否提高体育服务业水平和质量，是否符合条件体育产业依法享受优惠政策。"] },
   fun f =>
     (((((f.supportsInnovativeDevelopmentOfSportsGoodsManufacturing.and
        f.encouragesEnterprisesToIncreaseRandDAndAdoptNewTech).and
        f.promotesTransformationAndUpgradingOfSportsGoodsManufacturing).and
        f.cultivatesSportsServiceSectors).and
        f.improvesLevelAndQualityOfSportsServiceIndustry).and
        f.qualifiedSportsIndustriesEnjoyPreferentialPolicies)⟩

theorem art71_sports_industry_upgrading_iff (f : SportsIndustryUpgradingFacts) :
    art71SportsIndustryUpgrading.expected f = .established ↔
      (f.supportsInnovativeDevelopmentOfSportsGoodsManufacturing = .established ∧
        f.encouragesEnterprisesToIncreaseRandDAndAdoptNewTech = .established ∧
        f.promotesTransformationAndUpgradingOfSportsGoodsManufacturing = .established ∧
        f.cultivatesSportsServiceSectors = .established ∧
        f.improvesLevelAndQualityOfSportsServiceIndustry = .established ∧
        f.qualifiedSportsIndustriesEnjoyPreferentialPolicies = .established) := by
  unfold art71SportsIndustryUpgrading
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art71_sports_industry_upgrading_negated_iff (f : SportsIndustryUpgradingFacts) :
    art71SportsIndustryUpgrading.expected f = .negated ↔
      (f.supportsInnovativeDevelopmentOfSportsGoodsManufacturing = .negated ∨
        f.encouragesEnterprisesToIncreaseRandDAndAdoptNewTech = .negated ∨
        f.promotesTransformationAndUpgradingOfSportsGoodsManufacturing = .negated ∨
        f.cultivatesSportsServiceSectors = .negated ∨
        f.improvesLevelAndQualityOfSportsServiceIndustry = .negated ∨
        f.qualifiedSportsIndustriesEnjoyPreferentialPolicies = .negated) := by
  unfold art71SportsIndustryUpgrading
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art71_sports_industry_upgrading_edges :
    art71SportsIndustryUpgrading.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art71SportsIndustryUpgrading.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art71SportsIndustryUpgrading.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art71SportsIndustryUpgrading.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art71SportsIndustryUpgrading.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art71SportsIndustryUpgrading.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art71SportsIndustryUpgrading.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art71SportsIndustryUpgrading.expected ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision articles and paragraphs"]
theorem art71_supporting_provisions :
    (paragraph2Text.provision.article.base = 71 ∧ paragraph2Text.provision.paragraph = "2") ∧
    (paragraph3Text.provision.article.base = 71 ∧ paragraph3Text.provision.paragraph = "3") := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art71SportsIndustryUpgrading.reading.source.provision.article.base,
        art71SportsIndustryUpgrading.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(71, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SportsIndustryUpgrading
