import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国非物质文化遗产法》第三十七条：合理利用与扶持、税收优惠

现行《中华人民共和国非物质文化遗产法》（`cn_04_056`，2011-02-25 通过，2011-06-01 施行）第三十七条：

国家鼓励和支持发挥非物质文化遗产资源的特殊优势，在有效保护的基础上，合理利用非物质文化遗产代表性项目开发具有地方、民族特色和市场潜力的文化产品和文化服务。

开发利用非物质文化遗产代表性项目的，应当支持代表性传承人开展传承活动，保护属于该项目组成部分的实物和场所。

县级以上地方人民政府应当对合理利用非物质文化遗产代表性项目的单位予以扶持。单位合理利用非物质文化遗产代表性项目的，依法享受国家规定的税收优惠。

本模块分款及分句核验第37条：
- 第1款：发挥非遗资源特殊优势 ∧ 在有效保护的基础上 ∧ 合理利用代表性项目开发文化产品和文化服务 → 第1款要求成立。
- 第2款：开发利用代表性项目 ∧ 支持代表性传承人开展传承活动 ∧ 保护属于项目组成部分的实物和场所 → 第2款要求成立。
- 第3款前句：县级以上地方人民政府 ∧ 对合理利用代表性项目的单位予以扶持 → 前句要求成立。
- 第3款后句：单位合理利用代表性项目 ∧ 依法享受国家规定的税收优惠 → 后句要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.IntangibleHeritage.DevelopmentAndUtilization

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_056", "2011-02-25", 37, "1"⟩
  quotation := "国家鼓励和支持发挥非物质文化遗产资源的特殊优势，在有效保护的基础上，合理利用非物质文化遗产代表性项目开发具有地方、民族特色和市场潜力的文化产品和文化服务。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_056", "2011-02-25", 37, "2"⟩
  quotation := "开发利用非物质文化遗产代表性项目的，应当支持代表性传承人开展传承活动，保护属于该项目组成部分的实物和场所。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_056", "2011-02-25", 37, "3"⟩
  quotation := "县级以上地方人民政府应当对合理利用非物质文化遗产代表性项目的单位予以扶持。单位合理利用非物质文化遗产代表性项目的，依法享受国家规定的税收优惠。"

@[legal_model] structure RationalUtilizationFacts where
  /-- 发挥非物质文化遗产资源的特殊优势。 -/
  givesPlayToSpecialAdvantagesOfResources : FactStatus
  /-- 在有效保护的基础上。 -/
  onBasisOfEffectiveProtection : FactStatus
  /-- 合理利用代表性项目开发具有地方、民族特色和市场潜力的文化产品和文化服务。 -/
  developsCulturalProductsAndServices : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art37RationalUtilization :
    LegalModel (RationalUtilizationFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "发挥非遗资源特殊优势 ∧ 在有效保护的基础上 ∧ 合理利用代表性项目开发文化产品和文化服务的，第37条第1款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第37条第1款三要件：资源特殊优势、有效保护基础与合理利用开发的认定由外部事实或有权解释核定。"
     externalFacts := ["是否发挥非物质文化遗产资源的特殊优势，是否在有效保护的基础上，是否合理利用代表性项目开发具有地方、民族特色和市场潜力的文化产品和文化服务。"] },
   fun f =>
     (f.givesPlayToSpecialAdvantagesOfResources.and
        f.onBasisOfEffectiveProtection).and
        f.developsCulturalProductsAndServices⟩

theorem art37_rational_utilization_iff (f : RationalUtilizationFacts) :
    art37RationalUtilization.expected f = .established ↔
      (f.givesPlayToSpecialAdvantagesOfResources = .established ∧
        f.onBasisOfEffectiveProtection = .established ∧
        f.developsCulturalProductsAndServices = .established) := by
  unfold art37RationalUtilization
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art37_rational_utilization_negated_iff (f : RationalUtilizationFacts) :
    art37RationalUtilization.expected f = .negated ↔
      (f.givesPlayToSpecialAdvantagesOfResources = .negated ∨
        f.onBasisOfEffectiveProtection = .negated ∨
        f.developsCulturalProductsAndServices = .negated) := by
  unfold art37RationalUtilization
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art37_rational_utilization_edges :
    art37RationalUtilization.expected ⟨.established, .established, .established⟩ = .established ∧
    art37RationalUtilization.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art37RationalUtilization.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art37RationalUtilization.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art37RationalUtilization.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure UtilizationObligationsFacts where
  /-- 开发利用非物质文化遗产代表性项目。 -/
  developsAndUtilizesRepresentativeItems : FactStatus
  /-- 支持代表性传承人开展传承活动。 -/
  supportsRepresentativeTransmittersInInheritance : FactStatus
  /-- 保护属于该项目组成部分的实物和场所。 -/
  protectsComponentObjectsAndPlaces : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art37UtilizationObligations :
    LegalModel (UtilizationObligationsFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "开发利用代表性项目 ∧ 支持代表性传承人开展传承活动 ∧ 保护属于项目组成部分的实物和场所的，第37条第2款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第37条第2款三要件：开发利用、支持传承活动与保护实物场所的认定由外部事实或有权解释核定。"
     externalFacts := ["是否开发利用非物质文化遗产代表性项目，是否支持代表性传承人开展传承活动，是否保护属于该项目组成部分的实物和场所。"] },
   fun f =>
     (f.developsAndUtilizesRepresentativeItems.and
        f.supportsRepresentativeTransmittersInInheritance).and
        f.protectsComponentObjectsAndPlaces⟩

theorem art37_utilization_obligations_iff (f : UtilizationObligationsFacts) :
    art37UtilizationObligations.expected f = .established ↔
      (f.developsAndUtilizesRepresentativeItems = .established ∧
        f.supportsRepresentativeTransmittersInInheritance = .established ∧
        f.protectsComponentObjectsAndPlaces = .established) := by
  unfold art37UtilizationObligations
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art37_utilization_obligations_negated_iff (f : UtilizationObligationsFacts) :
    art37UtilizationObligations.expected f = .negated ↔
      (f.developsAndUtilizesRepresentativeItems = .negated ∨
        f.supportsRepresentativeTransmittersInInheritance = .negated ∨
        f.protectsComponentObjectsAndPlaces = .negated) := by
  unfold art37UtilizationObligations
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art37_utilization_obligations_edges :
    art37UtilizationObligations.expected ⟨.established, .established, .established⟩ = .established ∧
    art37UtilizationObligations.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art37UtilizationObligations.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art37UtilizationObligations.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art37UtilizationObligations.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure LocalGovernmentSupportFacts where
  /-- 县级以上地方人民政府。 -/
  countyOrAboveLocalGovernment : FactStatus
  /-- 对合理利用代表性项目的单位予以扶持。 -/
  supportsUnitsRationallyUtilizingRepresentativeItems : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art37LocalGovernmentSupport :
    LegalModel (LocalGovernmentSupportFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "县级以上地方人民政府 ∧ 对合理利用代表性项目的单位予以扶持的，第37条第3款前句要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第37条第3款前句两要件：地方政府层级与扶持行为的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为县级以上地方人民政府，是否对合理利用非物质文化遗产代表性项目的单位予以扶持。"] },
   fun f =>
     f.countyOrAboveLocalGovernment.and
       f.supportsUnitsRationallyUtilizingRepresentativeItems⟩

theorem art37_local_government_support_iff (f : LocalGovernmentSupportFacts) :
    art37LocalGovernmentSupport.expected f = .established ↔
      (f.countyOrAboveLocalGovernment = .established ∧
        f.supportsUnitsRationallyUtilizingRepresentativeItems = .established) := by
  unfold art37LocalGovernmentSupport
  simp only [FactStatus.and_eq_established_iff]

theorem art37_local_government_support_negated_iff (f : LocalGovernmentSupportFacts) :
    art37LocalGovernmentSupport.expected f = .negated ↔
      (f.countyOrAboveLocalGovernment = .negated ∨
        f.supportsUnitsRationallyUtilizingRepresentativeItems = .negated) := by
  unfold art37LocalGovernmentSupport
  simp only [FactStatus.and_eq_negated_iff]

theorem art37_local_government_support_edges :
    art37LocalGovernmentSupport.expected ⟨.established, .established⟩ = .established ∧
    art37LocalGovernmentSupport.expected ⟨.negated, .established⟩ = .negated ∧
    art37LocalGovernmentSupport.expected ⟨.established, .negated⟩ = .negated ∧
    art37LocalGovernmentSupport.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure TaxPreferenceFacts where
  /-- 单位合理利用非物质文化遗产代表性项目。 -/
  unitRationallyUtilizesRepresentativeItem : FactStatus
  /-- 依法享受国家规定的税收优惠。 -/
  enjoysTaxPreferencesPerStateRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art37TaxPreference :
    LegalModel (TaxPreferenceFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "单位合理利用非物质文化遗产代表性项目 ∧ 依法享受国家规定税收优惠的，第37条第3款后句要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第37条第3款后句两要件：单位合理利用与依法享受税收优惠的认定由外部事实或有权解释核定。"
     externalFacts := ["单位是否合理利用非物质文化遗产代表性项目，是否依法享受国家规定的税收优惠。"] },
   fun f =>
     f.unitRationallyUtilizesRepresentativeItem.and
       f.enjoysTaxPreferencesPerStateRules⟩

theorem art37_tax_preference_iff (f : TaxPreferenceFacts) :
    art37TaxPreference.expected f = .established ↔
      (f.unitRationallyUtilizesRepresentativeItem = .established ∧
        f.enjoysTaxPreferencesPerStateRules = .established) := by
  unfold art37TaxPreference
  simp only [FactStatus.and_eq_established_iff]

theorem art37_tax_preference_negated_iff (f : TaxPreferenceFacts) :
    art37TaxPreference.expected f = .negated ↔
      (f.unitRationallyUtilizesRepresentativeItem = .negated ∨
        f.enjoysTaxPreferencesPerStateRules = .negated) := by
  unfold art37TaxPreference
  simp only [FactStatus.and_eq_negated_iff]

theorem art37_tax_preference_edges :
    art37TaxPreference.expected ⟨.established, .established⟩ = .established ∧
    art37TaxPreference.expected ⟨.negated, .established⟩ = .negated ∧
    art37TaxPreference.expected ⟨.established, .negated⟩ = .negated ∧
    art37TaxPreference.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art37RationalUtilization.reading.source.provision.article.base,
        art37RationalUtilization.reading.source.provision.paragraph),
     (art37UtilizationObligations.reading.source.provision.article.base,
        art37UtilizationObligations.reading.source.provision.paragraph),
     (art37LocalGovernmentSupport.reading.source.provision.article.base,
        art37LocalGovernmentSupport.reading.source.provision.paragraph),
     (art37TaxPreference.reading.source.provision.article.base,
        art37TaxPreference.reading.source.provision.paragraph)] =
      [(37, "1"), (37, "2"), (37, "3"), (37, "3")] := rfl

end CnLaw.Semantics.Administrative.IntangibleHeritage.DevelopmentAndUtilization
