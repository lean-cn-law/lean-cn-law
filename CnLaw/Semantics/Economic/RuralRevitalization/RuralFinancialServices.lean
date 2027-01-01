import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》第六十五条：农村金融服务体系

现行《中华人民共和国乡村振兴促进法》（`cn_05_060`，2021-04-29 通过，2021-06-01 施行）第六十五条分四款：

第一款：国家建立健全多层次、广覆盖、可持续的农村金融服务体系，完善金融支持乡村振兴考核评估机制，促进农村普惠金融发展，鼓励金融机构依法将更多资源配置到乡村发展的重点领域和薄弱环节。

第二款：政策性金融机构应当在业务范围内为乡村振兴提供信贷支持和其他金融服务，加大对乡村振兴的支持力度。

第三款：商业银行应当结合自身职能定位和业务优势，创新金融产品和服务模式，扩大基础金融服务覆盖面，增加对农民和农业经营主体的信贷规模，为乡村振兴提供金融服务。

第四款：农村商业银行、农村合作银行、农村信用社等农村中小金融机构应当主要为本地农业农村农民服务，当年新增可贷资金主要用于当地农业农村发展。

本模块按款分别建模：第1款四项任务合取；第2款两项任务合取；第3款五项任务合取；第4款两项任务合取。
本模块不认定立法缺陷；各项任务是否履行及主体范围，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.RuralFinancialServices

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 建立健全多层次、广覆盖、可持续的农村金融服务体系。 -/
  establishesMultiTierWideCoverageSustainableRuralFinancialServiceSystem : FactStatus
  /-- 完善金融支持乡村振兴考核评估机制。 -/
  improvesAssessmentAndEvaluationMechanismForFinancialSupportToRuralRevitalization : FactStatus
  /-- 促进农村普惠金融发展。 -/
  promotesDevelopmentOfRuralInclusiveFinance : FactStatus
  /-- 鼓励金融机构依法将更多资源配置到乡村发展的重点领域和薄弱环节。 -/
  encouragesFinancialInstitutionsToAllocateMoreResourcesToKeyRuralDevelopmentAreasAndWeakLinksAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art65Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 65 "1"
       "国家建立健全多层次、广覆盖、可持续的农村金融服务体系，完善金融支持乡村振兴考核评估机制，促进农村普惠金融发展，鼓励金融机构依法将更多资源配置到乡村发展的重点领域和薄弱环节。"
     methods := [.literal]
     conclusion := "第65条第1款四项任务全部成立的，第1款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第65条第1款四项任务：农村金融服务体系、考核评估机制、普惠金融发展及引导金融机构资源配置的认定由外部事实或有权解释核定。"
     externalFacts := ["是否建立健全多层次、广覆盖、可持续的农村金融服务体系", "是否完善金融支持乡村振兴考核评估机制", "是否促进农村普惠金融发展", "是否鼓励金融机构依法将更多资源配置到乡村发展重点领域和薄弱环节"] },
   fun f =>
     (f.establishesMultiTierWideCoverageSustainableRuralFinancialServiceSystem.and
        f.improvesAssessmentAndEvaluationMechanismForFinancialSupportToRuralRevitalization).and
        (f.promotesDevelopmentOfRuralInclusiveFinance.and
          f.encouragesFinancialInstitutionsToAllocateMoreResourcesToKeyRuralDevelopmentAreasAndWeakLinksAccordingToLaw)⟩

theorem art65_paragraph1_iff (f : Paragraph1Facts) :
    art65Paragraph1.expected f = .established ↔
      (f.establishesMultiTierWideCoverageSustainableRuralFinancialServiceSystem = .established ∧
        f.improvesAssessmentAndEvaluationMechanismForFinancialSupportToRuralRevitalization = .established ∧
        f.promotesDevelopmentOfRuralInclusiveFinance = .established ∧
        f.encouragesFinancialInstitutionsToAllocateMoreResourcesToKeyRuralDevelopmentAreasAndWeakLinksAccordingToLaw = .established) := by
  unfold art65Paragraph1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art65_paragraph1_negated_iff (f : Paragraph1Facts) :
    art65Paragraph1.expected f = .negated ↔
      (f.establishesMultiTierWideCoverageSustainableRuralFinancialServiceSystem = .negated ∨
        f.improvesAssessmentAndEvaluationMechanismForFinancialSupportToRuralRevitalization = .negated ∨
        f.promotesDevelopmentOfRuralInclusiveFinance = .negated ∨
        f.encouragesFinancialInstitutionsToAllocateMoreResourcesToKeyRuralDevelopmentAreasAndWeakLinksAccordingToLaw = .negated) := by
  unfold art65Paragraph1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art65_paragraph1_edges :
    art65Paragraph1.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art65Paragraph1.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art65Paragraph1.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art65Paragraph1.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art65Paragraph1.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art65Paragraph1.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 在业务范围内为乡村振兴提供信贷支持和其他金融服务。 -/
  providesCreditSupportAndOtherFinancialServicesWithinBusinessScope : FactStatus
  /-- 加大对乡村振兴的支持力度。 -/
  increasesSupportForRuralRevitalization : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art65Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 65 "2"
       "政策性金融机构应当在业务范围内为乡村振兴提供信贷支持和其他金融服务，加大对乡村振兴的支持力度。"
     methods := [.literal]
     conclusion := "第65条第2款两项任务均成立的，第2款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第65条第2款两项任务：政策性金融机构在业务范围内提供信贷支持和其他金融服务并加大支持力度；“其他金融服务”“支持力度”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在业务范围内提供信贷支持和其他金融服务", "是否加大对乡村振兴的支持力度"] },
   fun f =>
     f.providesCreditSupportAndOtherFinancialServicesWithinBusinessScope.and
       f.increasesSupportForRuralRevitalization⟩

theorem art65_paragraph2_iff (f : Paragraph2Facts) :
    art65Paragraph2.expected f = .established ↔
      (f.providesCreditSupportAndOtherFinancialServicesWithinBusinessScope = .established ∧
        f.increasesSupportForRuralRevitalization = .established) := by
  unfold art65Paragraph2
  simp only [FactStatus.and_eq_established_iff]

theorem art65_paragraph2_negated_iff (f : Paragraph2Facts) :
    art65Paragraph2.expected f = .negated ↔
      (f.providesCreditSupportAndOtherFinancialServicesWithinBusinessScope = .negated ∨
        f.increasesSupportForRuralRevitalization = .negated) := by
  unfold art65Paragraph2
  simp only [FactStatus.and_eq_negated_iff]

theorem art65_paragraph2_edges :
    art65Paragraph2.expected ⟨.established, .established⟩ = .established ∧
    art65Paragraph2.expected ⟨.negated, .established⟩ = .negated ∧
    art65Paragraph2.expected ⟨.established, .negated⟩ = .negated ∧
    art65Paragraph2.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph3Facts where
  /-- 结合自身职能定位和业务优势。 -/
  combinesOwnFunctionalPositioningAndBusinessAdvantages : FactStatus
  /-- 创新金融产品和服务模式。 -/
  innovatesFinancialProductsAndServiceModels : FactStatus
  /-- 扩大基础金融服务覆盖面。 -/
  expandsCoverageOfBasicFinancialServices : FactStatus
  /-- 增加对农民和农业经营主体的信贷规模。 -/
  increasesCreditScaleForFarmersAndAgriculturalBusinessEntities : FactStatus
  /-- 为乡村振兴提供金融服务。 -/
  providesFinancialServicesForRuralRevitalization : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art65Paragraph3 :
    LegalModel (Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 65 "3"
       "商业银行应当结合自身职能定位和业务优势，创新金融产品和服务模式，扩大基础金融服务覆盖面，增加对农民和农业经营主体的信贷规模，为乡村振兴提供金融服务。"
     methods := [.literal]
     conclusion := "第65条第3款五项任务全部成立的，第3款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第65条第3款五项任务：商业银行职能定位与业务优势、创新产品模式、扩大覆盖面、增加信贷规模及提供金融服务的认定由外部事实或有权解释核定；商业银行主体不另作类型门控。"
     externalFacts := ["是否结合自身职能定位和业务优势", "是否创新金融产品和服务模式", "是否扩大基础金融服务覆盖面", "是否增加对农民和农业经营主体的信贷规模", "是否提供乡村振兴金融服务"] },
   fun f =>
     ((f.combinesOwnFunctionalPositioningAndBusinessAdvantages.and
        f.innovatesFinancialProductsAndServiceModels).and
        (f.expandsCoverageOfBasicFinancialServices.and
          f.increasesCreditScaleForFarmersAndAgriculturalBusinessEntities)).and
        f.providesFinancialServicesForRuralRevitalization⟩

theorem art65_paragraph3_iff (f : Paragraph3Facts) :
    art65Paragraph3.expected f = .established ↔
      (f.combinesOwnFunctionalPositioningAndBusinessAdvantages = .established ∧
        f.innovatesFinancialProductsAndServiceModels = .established ∧
        f.expandsCoverageOfBasicFinancialServices = .established ∧
        f.increasesCreditScaleForFarmersAndAgriculturalBusinessEntities = .established ∧
        f.providesFinancialServicesForRuralRevitalization = .established) := by
  unfold art65Paragraph3
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art65_paragraph3_negated_iff (f : Paragraph3Facts) :
    art65Paragraph3.expected f = .negated ↔
      (f.combinesOwnFunctionalPositioningAndBusinessAdvantages = .negated ∨
        f.innovatesFinancialProductsAndServiceModels = .negated ∨
        f.expandsCoverageOfBasicFinancialServices = .negated ∨
        f.increasesCreditScaleForFarmersAndAgriculturalBusinessEntities = .negated ∨
        f.providesFinancialServicesForRuralRevitalization = .negated) := by
  unfold art65Paragraph3
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art65_paragraph3_edges :
    art65Paragraph3.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art65Paragraph3.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art65Paragraph3.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art65Paragraph3.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art65Paragraph3.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art65Paragraph3.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art65Paragraph3.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph4Facts where
  /-- 主要为本地农业农村农民服务。 -/
  mainlyServesLocalAgricultureRuralAreasAndFarmers : FactStatus
  /-- 当年新增可贷资金主要用于当地农业农村发展。 -/
  mainlyUsesNewlyAddedLendableFundsOfTheYearForLocalAgricultureAndRuralDevelopment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art65Paragraph4 :
    LegalModel (Paragraph4Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 65 "4"
       "农村商业银行、农村合作银行、农村信用社等农村中小金融机构应当主要为本地农业农村农民服务，当年新增可贷资金主要用于当地农业农村发展。"
     methods := [.literal]
     conclusion := "第65条第4款两项任务均成立的，第4款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第65条第4款两项任务：“农村商业银行、农村合作银行、农村信用社等农村中小金融机构”为不穷尽列举；“主要”及“本地农村农业农民”“当地农村农业发展”的认定由外部事实或有权解释核定；主体类型不另作门控。"
     externalFacts := ["是否主要为本地农业农村农民服务", "当年新增可贷资金是否主要用于当地农业农村发展"] },
   fun f =>
     f.mainlyServesLocalAgricultureRuralAreasAndFarmers.and
       f.mainlyUsesNewlyAddedLendableFundsOfTheYearForLocalAgricultureAndRuralDevelopment⟩

theorem art65_paragraph4_iff (f : Paragraph4Facts) :
    art65Paragraph4.expected f = .established ↔
      (f.mainlyServesLocalAgricultureRuralAreasAndFarmers = .established ∧
        f.mainlyUsesNewlyAddedLendableFundsOfTheYearForLocalAgricultureAndRuralDevelopment = .established) := by
  unfold art65Paragraph4
  simp only [FactStatus.and_eq_established_iff]

theorem art65_paragraph4_negated_iff (f : Paragraph4Facts) :
    art65Paragraph4.expected f = .negated ↔
      (f.mainlyServesLocalAgricultureRuralAreasAndFarmers = .negated ∨
        f.mainlyUsesNewlyAddedLendableFundsOfTheYearForLocalAgricultureAndRuralDevelopment = .negated) := by
  unfold art65Paragraph4
  simp only [FactStatus.and_eq_negated_iff]

theorem art65_paragraph4_edges :
    art65Paragraph4.expected ⟨.established, .established⟩ = .established ∧
    art65Paragraph4.expected ⟨.negated, .established⟩ = .negated ∧
    art65Paragraph4.expected ⟨.established, .negated⟩ = .negated ∧
    art65Paragraph4.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art65Paragraph1.reading.source.provision.article.base,
        art65Paragraph1.reading.source.provision.paragraph),
     (art65Paragraph2.reading.source.provision.article.base,
        art65Paragraph2.reading.source.provision.paragraph),
     (art65Paragraph3.reading.source.provision.article.base,
        art65Paragraph3.reading.source.provision.paragraph),
     (art65Paragraph4.reading.source.provision.article.base,
        art65Paragraph4.reading.source.provision.paragraph)] =
      [(65, "1"), (65, "2"), (65, "3"), (65, "4")] := rfl

end CnLaw.Semantics.Economic.RuralRevitalization.RuralFinancialServices
