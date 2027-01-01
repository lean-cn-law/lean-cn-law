import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第二条：发明创造、发明、实用新型与外观设计定义

现行《中华人民共和国专利法》（`cn_03_003`，2020-10-17 修正，2021-06-01 施行）第二条分四段：

本法所称的发明创造是指发明、实用新型和外观设计。

发明，是指对产品、方法或者其改进所提出的新的技术方案。

实用新型，是指对产品的形状、构造或者其结合所提出的适于实用的新的技术方案。

外观设计，是指对产品的整体或者局部的形状、图案或者其结合以及色彩与形状、图案的结合所作出的富有美感并适于工业应用的新设计。

本模块按段分别建模：发明创造范围三项类别合取；发明、实用新型各两项要件合取；外观设计三项要件合取。
本模块不认定立法缺陷；具体技术方案、产品形状构造、富有美感并适于工业应用等判断，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentDefinitions

open CnLaw CnLaw.Organization

@[legal_model] structure ScopeFacts where
  /-- 发明属于发明创造。 -/
  inventionIsInventionCreation : FactStatus
  /-- 实用新型属于发明创造。 -/
  utilityModelIsInventionCreation : FactStatus
  /-- 外观设计属于发明创造。 -/
  designIsInventionCreation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2Scope :
    LegalModel (ScopeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 2 "1"
       "本法所称的发明创造是指发明、实用新型和外观设计。"
     methods := [.literal]
     conclusion := "发明 ∧ 实用新型 ∧ 外观设计 三者均属于发明创造的，第2条第1段范围要求成立。"
     scopeNote := "只核第2条第1段发明创造包含发明、实用新型和外观设计三类：“发明创造”不另扩及三类之外客体由外部事实或有权解释核定。"
     externalFacts := ["发明是否属于发明创造", "实用新型是否属于发明创造", "外观设计是否属于发明创造"] },
   fun f =>
     (f.inventionIsInventionCreation.and
        f.utilityModelIsInventionCreation).and
        f.designIsInventionCreation⟩

theorem art2_scope_iff (f : ScopeFacts) :
    art2Scope.expected f = .established ↔
      (f.inventionIsInventionCreation = .established ∧
        f.utilityModelIsInventionCreation = .established ∧
        f.designIsInventionCreation = .established) := by
  unfold art2Scope
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art2_scope_negated_iff (f : ScopeFacts) :
    art2Scope.expected f = .negated ↔
      (f.inventionIsInventionCreation = .negated ∨
        f.utilityModelIsInventionCreation = .negated ∨
        f.designIsInventionCreation = .negated) := by
  unfold art2Scope
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art2_scope_edges :
    art2Scope.expected ⟨.established, .established, .established⟩ = .established ∧
    art2Scope.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art2Scope.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art2Scope.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art2Scope.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure InventionFacts where
  /-- 针对产品、方法或者其改进提出。 -/
  directedToProductProcessOrImprovement : FactStatus
  /-- 提出新的技术方案。 -/
  proposesNewTechnicalSolution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2Invention :
    LegalModel (InventionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 2 "2"
       "发明，是指对产品、方法或者其改进所提出的新的技术方案。"
     methods := [.literal]
     conclusion := "针对产品、方法或者其改进 ∧ 提出新的技术方案 两项均成立 → 第2条第2段发明定义要求成立。"
     scopeNote := "只核第2条第2段发明定义两项要件：产品、方法或其改进以及“新的技术方案”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否针对产品、方法或者其改进", "是否提出新的技术方案"] },
   fun f =>
     f.directedToProductProcessOrImprovement.and
       f.proposesNewTechnicalSolution⟩

theorem art2_invention_iff (f : InventionFacts) :
    art2Invention.expected f = .established ↔
      (f.directedToProductProcessOrImprovement = .established ∧
        f.proposesNewTechnicalSolution = .established) := by
  unfold art2Invention
  simp only [FactStatus.and_eq_established_iff]

theorem art2_invention_negated_iff (f : InventionFacts) :
    art2Invention.expected f = .negated ↔
      (f.directedToProductProcessOrImprovement = .negated ∨
        f.proposesNewTechnicalSolution = .negated) := by
  unfold art2Invention
  simp only [FactStatus.and_eq_negated_iff]

theorem art2_invention_edges :
    art2Invention.expected ⟨.established, .established⟩ = .established ∧
    art2Invention.expected ⟨.negated, .established⟩ = .negated ∧
    art2Invention.expected ⟨.established, .negated⟩ = .negated ∧
    art2Invention.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure UtilityModelFacts where
  /-- 针对产品的形状、构造或者其结合提出。 -/
  directedToProductShapeStructureOrCombination : FactStatus
  /-- 提出适于实用的新的技术方案。 -/
  proposesPracticalNewTechnicalSolution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2UtilityModel :
    LegalModel (UtilityModelFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 2 "3"
       "实用新型，是指对产品的形状、构造或者其结合所提出的适于实用的新的技术方案。"
     methods := [.literal]
     conclusion := "针对产品形状、构造或其结合 ∧ 提出适于实用的新技术方案 两项均成立 → 第2条第3段实用新型定义要求成立。"
     scopeNote := "只核第2条第3段实用新型定义两项要件：产品形状、构造或其结合及“适于实用的新的技术方案”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否针对产品的形状、构造或者其结合", "是否提出适于实用的新的技术方案"] },
   fun f =>
     f.directedToProductShapeStructureOrCombination.and
       f.proposesPracticalNewTechnicalSolution⟩

theorem art2_utility_model_iff (f : UtilityModelFacts) :
    art2UtilityModel.expected f = .established ↔
      (f.directedToProductShapeStructureOrCombination = .established ∧
        f.proposesPracticalNewTechnicalSolution = .established) := by
  unfold art2UtilityModel
  simp only [FactStatus.and_eq_established_iff]

theorem art2_utility_model_negated_iff (f : UtilityModelFacts) :
    art2UtilityModel.expected f = .negated ↔
      (f.directedToProductShapeStructureOrCombination = .negated ∨
        f.proposesPracticalNewTechnicalSolution = .negated) := by
  unfold art2UtilityModel
  simp only [FactStatus.and_eq_negated_iff]

theorem art2_utility_model_edges :
    art2UtilityModel.expected ⟨.established, .established⟩ = .established ∧
    art2UtilityModel.expected ⟨.negated, .established⟩ = .negated ∧
    art2UtilityModel.expected ⟨.established, .negated⟩ = .negated ∧
    art2UtilityModel.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure DesignFacts where
  /-- 针对产品整体或局部的形状、图案或其结合以及色彩与形状、图案的结合。 -/
  concernsProductOverallOrPartialShapePatternOrCombinationOrColorCombination : FactStatus
  /-- 富有美感。 -/
  isAestheticallyPleasing : FactStatus
  /-- 适于工业应用的新设计。 -/
  isIndustriallyApplicableNewDesign : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2Design :
    LegalModel (DesignFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 2 "4"
       "外观设计，是指对产品的整体或者局部的形状、图案或者其结合以及色彩与形状、图案的结合所作出的富有美感并适于工业应用的新设计。"
     methods := [.literal]
     conclusion := "针对产品整体或局部形状图案等 ∧ 富有美感 ∧ 适于工业应用的新设计 三项均成立 → 第2条第4段外观设计定义要求成立。"
     scopeNote := "只核第2条第4段外观设计定义三项要件：产品形状图案色彩结合、富有美感及适于工业应用之新设计的认定由外部事实或有权解释核定。"
     externalFacts := ["是否针对产品整体或局部的形状、图案或其结合以及色彩与形状、图案的结合", "是否富有美感", "是否适于工业应用的新设计"] },
   fun f =>
     (f.concernsProductOverallOrPartialShapePatternOrCombinationOrColorCombination.and
        f.isAestheticallyPleasing).and
        f.isIndustriallyApplicableNewDesign⟩

theorem art2_design_iff (f : DesignFacts) :
    art2Design.expected f = .established ↔
      (f.concernsProductOverallOrPartialShapePatternOrCombinationOrColorCombination = .established ∧
        f.isAestheticallyPleasing = .established ∧
        f.isIndustriallyApplicableNewDesign = .established) := by
  unfold art2Design
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art2_design_negated_iff (f : DesignFacts) :
    art2Design.expected f = .negated ↔
      (f.concernsProductOverallOrPartialShapePatternOrCombinationOrColorCombination = .negated ∨
        f.isAestheticallyPleasing = .negated ∨
        f.isIndustriallyApplicableNewDesign = .negated) := by
  unfold art2Design
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art2_design_edges :
    art2Design.expected ⟨.established, .established, .established⟩ = .established ∧
    art2Design.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art2Design.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art2Design.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art2Design.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art2Scope.reading.source.provision.article.base,
        art2Scope.reading.source.provision.paragraph),
     (art2Invention.reading.source.provision.article.base,
        art2Invention.reading.source.provision.paragraph),
     (art2UtilityModel.reading.source.provision.article.base,
        art2UtilityModel.reading.source.provision.paragraph),
     (art2Design.reading.source.provision.article.base,
        art2Design.reading.source.provision.paragraph)] =
      [(2, "1"), (2, "2"), (2, "3"), (2, "4")] := rfl

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentDefinitions
