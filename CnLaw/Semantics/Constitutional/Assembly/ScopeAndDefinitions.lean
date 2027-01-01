import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国集会游行示威法》第二条：适用范围、定义与排除

现行《中华人民共和国集会游行示威法》（`cn_02_015`，2009-08-27 修正并施行）第二条：

在中华人民共和国境内举行集会、游行、示威，均适用本法。

本法所称集会，是指聚集于露天公共场所，发表意见、表达意愿的活动。

本法所称游行，是指在公共道路、露天公共场所列队行进、表达共同意愿的活动。

本法所称示威，是指在露天公共场所或者公共道路上以集会、游行、静坐等方式，表达要求、抗议或者支持、声援等共同意愿的活动。

文娱、体育活动，正常的宗教活动，传统的民间习俗活动，不适用本法。

本模块分款核验第2条：
- 第1款：在中华人民共和国境内举行集会、游行、示威 → 适用本法。
- 第2款：聚集于露天公共场所 ∧ 发表意见、表达意愿 → 集会定义要求成立。
- 第3款：在公共道路、露天公共场所列队行进 ∧ 表达共同意愿 → 游行定义要求成立。
- 第4款：在露天公共场所或者公共道路上以集会、游行、静坐等方式 ∧ 表达要求、抗议或者支持、声援等共同意愿 → 示威定义要求成立。
- 第5款：属于文娱体育活动、正常宗教活动或者传统民间习俗活动之一 → 不适用本法。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.Assembly.ScopeAndDefinitions

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_015", "2009-08-27", 2, "1"⟩
  quotation := "在中华人民共和国境内举行集会、游行、示威，均适用本法。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_015", "2009-08-27", 2, "2"⟩
  quotation := "本法所称集会，是指聚集于露天公共场所，发表意见、表达意愿的活动。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_015", "2009-08-27", 2, "3"⟩
  quotation := "本法所称游行，是指在公共道路、露天公共场所列队行进、表达共同意愿的活动。"

@[legal_source] def paragraph4Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_015", "2009-08-27", 2, "4"⟩
  quotation := "本法所称示威，是指在露天公共场所或者公共道路上以集会、游行、静坐等方式，表达要求、抗议或者支持、声援等共同意愿的活动。"

@[legal_source] def paragraph5Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_015", "2009-08-27", 2, "5"⟩
  quotation := "文娱、体育活动，正常的宗教活动，传统的民间习俗活动，不适用本法。"

@[legal_model] structure TerritorialScopeFacts where
  /-- 举行集会、游行、示威。 -/
  holdsAssemblyProcessionOrDemonstration : FactStatus
  /-- 在中华人民共和国境内。 -/
  withinTerritoryOfPRC : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2TerritorialScope :
    LegalModel (TerritorialScopeFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "在中华人民共和国境内举行集会、游行、示威的，适用本法，第2条第1款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第2条第1款两要件：举行活动与境内地域的认定由外部事实或有权解释核定。"
     externalFacts := ["是否举行集会、游行、示威，是否在中华人民共和国境内。"] },
   fun f =>
     f.holdsAssemblyProcessionOrDemonstration.and f.withinTerritoryOfPRC⟩

theorem art2_territorial_scope_iff (f : TerritorialScopeFacts) :
    art2TerritorialScope.expected f = .established ↔
      (f.holdsAssemblyProcessionOrDemonstration = .established ∧
        f.withinTerritoryOfPRC = .established) := by
  unfold art2TerritorialScope
  simp only [FactStatus.and_eq_established_iff]

theorem art2_territorial_scope_negated_iff (f : TerritorialScopeFacts) :
    art2TerritorialScope.expected f = .negated ↔
      (f.holdsAssemblyProcessionOrDemonstration = .negated ∨
        f.withinTerritoryOfPRC = .negated) := by
  unfold art2TerritorialScope
  simp only [FactStatus.and_eq_negated_iff]

theorem art2_territorial_scope_edges :
    art2TerritorialScope.expected ⟨.established, .established⟩ = .established ∧
    art2TerritorialScope.expected ⟨.negated, .established⟩ = .negated ∧
    art2TerritorialScope.expected ⟨.established, .negated⟩ = .negated ∧
    art2TerritorialScope.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure AssemblyDefinitionFacts where
  /-- 聚集于露天公共场所。 -/
  gathersInOpenAirPublicPlace : FactStatus
  /-- 发表意见、表达意愿。 -/
  expressesOpinionsOrWishes : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2AssemblyDefinition :
    LegalModel (AssemblyDefinitionFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "聚集于露天公共场所 ∧ 发表意见、表达意愿的，属于集会，第2条第2款定义要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第2条第2款定义两要件：露天公共场所聚集与发表意见表达意愿的认定由外部事实或有权解释核定。"
     externalFacts := ["是否聚集于露天公共场所，是否发表意见、表达意愿。"] },
   fun f =>
     f.gathersInOpenAirPublicPlace.and f.expressesOpinionsOrWishes⟩

theorem art2_assembly_definition_iff (f : AssemblyDefinitionFacts) :
    art2AssemblyDefinition.expected f = .established ↔
      (f.gathersInOpenAirPublicPlace = .established ∧
        f.expressesOpinionsOrWishes = .established) := by
  unfold art2AssemblyDefinition
  simp only [FactStatus.and_eq_established_iff]

theorem art2_assembly_definition_negated_iff (f : AssemblyDefinitionFacts) :
    art2AssemblyDefinition.expected f = .negated ↔
      (f.gathersInOpenAirPublicPlace = .negated ∨
        f.expressesOpinionsOrWishes = .negated) := by
  unfold art2AssemblyDefinition
  simp only [FactStatus.and_eq_negated_iff]

theorem art2_assembly_definition_edges :
    art2AssemblyDefinition.expected ⟨.established, .established⟩ = .established ∧
    art2AssemblyDefinition.expected ⟨.negated, .established⟩ = .negated ∧
    art2AssemblyDefinition.expected ⟨.established, .negated⟩ = .negated ∧
    art2AssemblyDefinition.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure ProcessionDefinitionFacts where
  /-- 在公共道路、露天公共场所列队行进。 -/
  marchesOnPublicRoadOrOpenAirPublicPlace : FactStatus
  /-- 表达共同意愿。 -/
  expressesCommonWishes : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2ProcessionDefinition :
    LegalModel (ProcessionDefinitionFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "在公共道路、露天公共场所列队行进 ∧ 表达共同意愿的，属于游行，第2条第3款定义要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第2条第3款定义两要件：公共道路或露天公共场所列队行进与表达共同意愿的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在公共道路、露天公共场所列队行进，是否表达共同意愿。"] },
   fun f =>
     f.marchesOnPublicRoadOrOpenAirPublicPlace.and f.expressesCommonWishes⟩

theorem art2_procession_definition_iff (f : ProcessionDefinitionFacts) :
    art2ProcessionDefinition.expected f = .established ↔
      (f.marchesOnPublicRoadOrOpenAirPublicPlace = .established ∧
        f.expressesCommonWishes = .established) := by
  unfold art2ProcessionDefinition
  simp only [FactStatus.and_eq_established_iff]

theorem art2_procession_definition_negated_iff (f : ProcessionDefinitionFacts) :
    art2ProcessionDefinition.expected f = .negated ↔
      (f.marchesOnPublicRoadOrOpenAirPublicPlace = .negated ∨
        f.expressesCommonWishes = .negated) := by
  unfold art2ProcessionDefinition
  simp only [FactStatus.and_eq_negated_iff]

theorem art2_procession_definition_edges :
    art2ProcessionDefinition.expected ⟨.established, .established⟩ = .established ∧
    art2ProcessionDefinition.expected ⟨.negated, .established⟩ = .negated ∧
    art2ProcessionDefinition.expected ⟨.established, .negated⟩ = .negated ∧
    art2ProcessionDefinition.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure DemonstrationDefinitionFacts where
  /-- 在露天公共场所或者公共道路上以集会、游行、静坐等方式。 -/
  actsByAssemblyProcessionSitInOrSimilarInPublicPlaceOrRoad : FactStatus
  /-- 表达要求、抗议或者支持、声援等共同意愿。 -/
  expressesDemandsProtestsSupportOrSolidarity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2DemonstrationDefinition :
    LegalModel (DemonstrationDefinitionFacts → FactStatus) :=
  ⟨{ source := paragraph4Text, methods := [.literal]
     conclusion := "在露天公共场所或者公共道路上以集会、游行、静坐等方式 ∧ 表达要求、抗议或者支持、声援等共同意愿的，属于示威，第2条第4款定义要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第2条第4款定义两要件：行为方式与所表达共同意愿的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在露天公共场所或者公共道路上以集会、游行、静坐等方式，是否表达要求、抗议或者支持、声援等共同意愿。"] },
   fun f =>
     f.actsByAssemblyProcessionSitInOrSimilarInPublicPlaceOrRoad.and
       f.expressesDemandsProtestsSupportOrSolidarity⟩

theorem art2_demonstration_definition_iff (f : DemonstrationDefinitionFacts) :
    art2DemonstrationDefinition.expected f = .established ↔
      (f.actsByAssemblyProcessionSitInOrSimilarInPublicPlaceOrRoad = .established ∧
        f.expressesDemandsProtestsSupportOrSolidarity = .established) := by
  unfold art2DemonstrationDefinition
  simp only [FactStatus.and_eq_established_iff]

theorem art2_demonstration_definition_negated_iff (f : DemonstrationDefinitionFacts) :
    art2DemonstrationDefinition.expected f = .negated ↔
      (f.actsByAssemblyProcessionSitInOrSimilarInPublicPlaceOrRoad = .negated ∨
        f.expressesDemandsProtestsSupportOrSolidarity = .negated) := by
  unfold art2DemonstrationDefinition
  simp only [FactStatus.and_eq_negated_iff]

theorem art2_demonstration_definition_edges :
    art2DemonstrationDefinition.expected ⟨.established, .established⟩ = .established ∧
    art2DemonstrationDefinition.expected ⟨.negated, .established⟩ = .negated ∧
    art2DemonstrationDefinition.expected ⟨.established, .negated⟩ = .negated ∧
    art2DemonstrationDefinition.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure ExcludedActivitiesFacts where
  /-- 文娱、体育活动。 -/
  entertainmentOrSportsActivity : FactStatus
  /-- 正常的宗教活动。 -/
  normalReligiousActivity : FactStatus
  /-- 传统的民间习俗活动。 -/
  traditionalFolkCustomActivity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2ExcludedActivities :
    LegalModel (ExcludedActivitiesFacts → FactStatus) :=
  ⟨{ source := paragraph5Text, methods := [.literal]
     conclusion := "属于文娱体育活动、正常宗教活动或者传统民间习俗活动之一的，不适用本法，第2条第5款要求成立；三者均不属于的不成立。"
     scopeNote := "只核第2条第5款排除情形：三类活动性质的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于文娱、体育活动，正常的宗教活动，或者传统的民间习俗活动。"] },
   fun f =>
     ((f.entertainmentOrSportsActivity.or f.normalReligiousActivity).or
        f.traditionalFolkCustomActivity)⟩

theorem art2_excluded_activities_iff (f : ExcludedActivitiesFacts) :
    art2ExcludedActivities.expected f = .established ↔
      (f.entertainmentOrSportsActivity = .established ∨
        f.normalReligiousActivity = .established ∨
        f.traditionalFolkCustomActivity = .established) := by
  unfold art2ExcludedActivities
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art2_excluded_activities_negated_iff (f : ExcludedActivitiesFacts) :
    art2ExcludedActivities.expected f = .negated ↔
      (f.entertainmentOrSportsActivity = .negated ∧
        f.normalReligiousActivity = .negated ∧
        f.traditionalFolkCustomActivity = .negated) := by
  unfold art2ExcludedActivities
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art2_excluded_activities_edges :
    art2ExcludedActivities.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art2ExcludedActivities.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art2ExcludedActivities.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art2ExcludedActivities.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art2ExcludedActivities.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art2TerritorialScope.reading.source.provision.article.base,
        art2TerritorialScope.reading.source.provision.paragraph),
     (art2AssemblyDefinition.reading.source.provision.article.base,
        art2AssemblyDefinition.reading.source.provision.paragraph),
     (art2ProcessionDefinition.reading.source.provision.article.base,
        art2ProcessionDefinition.reading.source.provision.paragraph),
     (art2DemonstrationDefinition.reading.source.provision.article.base,
        art2DemonstrationDefinition.reading.source.provision.paragraph),
     (art2ExcludedActivities.reading.source.provision.article.base,
        art2ExcludedActivities.reading.source.provision.paragraph)] =
      [(2, "1"), (2, "2"), (2, "3"), (2, "4"), (2, "5")] := rfl

end CnLaw.Semantics.Constitutional.Assembly.ScopeAndDefinitions
