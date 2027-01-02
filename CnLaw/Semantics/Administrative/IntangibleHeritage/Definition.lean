import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国非物质文化遗产法》第二条：非物质文化遗产的定义与文物保护法衔接

现行《中华人民共和国非物质文化遗产法》（`cn_04_056`，2011-02-25 通过，2011-06-01 施行）第二条：

本法所称非物质文化遗产，是指各族人民世代相传并视为其文化遗产组成部分的各种传统文化表现形式，以及与传统文化表现形式相关的实物和场所。包括：

（一）传统口头文学以及作为其载体的语言；

（二）传统美术、书法、音乐、舞蹈、戏剧、曲艺和杂技；

（三）传统技艺、医药和历法；

（四）传统礼仪、节庆等民俗；

（五）传统体育和游艺；

（六）其他非物质文化遗产。

属于非物质文化遗产组成部分的实物和场所，凡属文物的，适用《中华人民共和国文物保护法》的有关规定。

本模块分款核验第2条：
- 第1款：各族人民世代相传 ∧ 视为其文化遗产组成部分 ∧ 传统文化表现形式或者相关实物和场所 ∧ 属于第(一)至(六)项列举范围 → 非物质文化遗产定义要求成立。
- 第2款：属于非物质文化遗产组成部分的实物和场所 ∧ 凡属文物 ∧ 适用文物保护法有关规定 → 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.IntangibleHeritage.Definition

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_056", "2011-02-25", 2, "1"⟩
  quotation := "本法所称非物质文化遗产，是指各族人民世代相传并视为其文化遗产组成部分的各种传统文化表现形式，以及与传统文化表现形式相关的实物和场所。包括：\n（一）传统口头文学以及作为其载体的语言；\n（二）传统美术、书法、音乐、舞蹈、戏剧、曲艺和杂技；\n（三）传统技艺、医药和历法；\n（四）传统礼仪、节庆等民俗；\n（五）传统体育和游艺；\n（六）其他非物质文化遗产。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_056", "2011-02-25", 2, "2"⟩
  quotation := "属于非物质文化遗产组成部分的实物和场所，凡属文物的，适用《中华人民共和国文物保护法》的有关规定。"

@[legal_model] structure IntangibleHeritageDefinitionFacts where
  /-- 各族人民世代相传。 -/
  passedDownThroughGenerations : FactStatus
  /-- 视为其文化遗产组成部分。 -/
  regardedAsCulturalHeritageComponent : FactStatus
  /-- 传统文化表现形式，或者与传统文化表现形式相关的实物和场所。 -/
  traditionalExpressionOrRelatedObjectOrPlace : FactStatus
  /-- 属于第(一)至(六)项列举范围。 -/
  fallsWithinEnumeratedCategories : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2IntangibleHeritageDefinition :
    LegalModel (IntangibleHeritageDefinitionFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "各族人民世代相传 ∧ 视为文化遗产组成部分 ∧ 传统文化表现形式或相关实物和场所 ∧ 属于第(一)至(六)项列举范围的，第2条第1款定义要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第2条第1款定义：世代相传、文化遗产组成、表现形式或相关载体及列举范围的认定由外部事实或有权解释核定。"
     externalFacts := ["是否各族人民世代相传并视为其文化遗产组成部分，是否传统文化表现形式或相关实物和场所，是否属于第(一)至(六)项列举范围之一。"] },
   fun f =>
     ((f.passedDownThroughGenerations.and
        f.regardedAsCulturalHeritageComponent).and
        f.traditionalExpressionOrRelatedObjectOrPlace).and
        f.fallsWithinEnumeratedCategories⟩

theorem art2_intangible_heritage_definition_iff (f : IntangibleHeritageDefinitionFacts) :
    art2IntangibleHeritageDefinition.expected f = .established ↔
      (f.passedDownThroughGenerations = .established ∧
        f.regardedAsCulturalHeritageComponent = .established ∧
        f.traditionalExpressionOrRelatedObjectOrPlace = .established ∧
        f.fallsWithinEnumeratedCategories = .established) := by
  unfold art2IntangibleHeritageDefinition
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art2_intangible_heritage_definition_negated_iff (f : IntangibleHeritageDefinitionFacts) :
    art2IntangibleHeritageDefinition.expected f = .negated ↔
      (f.passedDownThroughGenerations = .negated ∨
        f.regardedAsCulturalHeritageComponent = .negated ∨
        f.traditionalExpressionOrRelatedObjectOrPlace = .negated ∨
        f.fallsWithinEnumeratedCategories = .negated) := by
  unfold art2IntangibleHeritageDefinition
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art2_intangible_heritage_definition_edges :
    art2IntangibleHeritageDefinition.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art2IntangibleHeritageDefinition.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art2IntangibleHeritageDefinition.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art2IntangibleHeritageDefinition.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art2IntangibleHeritageDefinition.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art2IntangibleHeritageDefinition.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure CulturalRelicsLawFacts where
  /-- 属于非物质文化遗产组成部分的实物和场所。 -/
  objectOrPlaceComponentOfIntangibleHeritage : FactStatus
  /-- 凡属文物。 -/
  belongsToCulturalRelics : FactStatus
  /-- 适用《中华人民共和国文物保护法》的有关规定。 -/
  appliesCulturalRelicsProtectionLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2CulturalRelicsLaw :
    LegalModel (CulturalRelicsLawFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "属于非物质文化遗产组成部分的实物和场所 ∧ 凡属文物 ∧ 适用《中华人民共和国文物保护法》有关规定的，第2条第2款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第2条第2款三要件：非遗组成部分的实物场所、文物属性及文物保护法适用的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于非物质文化遗产组成部分的实物和场所，是否属于文物，是否适用《中华人民共和国文物保护法》的有关规定。"] },
   fun f =>
     (f.objectOrPlaceComponentOfIntangibleHeritage.and
        f.belongsToCulturalRelics).and
        f.appliesCulturalRelicsProtectionLaw⟩

theorem art2_cultural_relics_law_iff (f : CulturalRelicsLawFacts) :
    art2CulturalRelicsLaw.expected f = .established ↔
      (f.objectOrPlaceComponentOfIntangibleHeritage = .established ∧
        f.belongsToCulturalRelics = .established ∧
        f.appliesCulturalRelicsProtectionLaw = .established) := by
  unfold art2CulturalRelicsLaw
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art2_cultural_relics_law_negated_iff (f : CulturalRelicsLawFacts) :
    art2CulturalRelicsLaw.expected f = .negated ↔
      (f.objectOrPlaceComponentOfIntangibleHeritage = .negated ∨
        f.belongsToCulturalRelics = .negated ∨
        f.appliesCulturalRelicsProtectionLaw = .negated) := by
  unfold art2CulturalRelicsLaw
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art2_cultural_relics_law_edges :
    art2CulturalRelicsLaw.expected ⟨.established, .established, .established⟩ = .established ∧
    art2CulturalRelicsLaw.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art2CulturalRelicsLaw.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art2CulturalRelicsLaw.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art2CulturalRelicsLaw.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art2IntangibleHeritageDefinition.reading.source.provision.article.base,
        art2IntangibleHeritageDefinition.reading.source.provision.paragraph),
     (art2CulturalRelicsLaw.reading.source.provision.article.base,
        art2CulturalRelicsLaw.reading.source.provision.paragraph)] =
      [(2, "1"), (2, "2")] := rfl

end CnLaw.Semantics.Administrative.IntangibleHeritage.Definition
