import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国进出口商品检验法》第四条：检验原则与必须实施检验的商品目录

现行《中华人民共和国进出口商品检验法》（`cn_05_008`，2021-04-29 修正并施行）第四条：

进出口商品检验应当根据保护人类健康和安全、保护动物或者植物的生命和健康、保护环境、防止欺诈行为、维护国家安全的原则，由国家商检部门制定、调整必须实施检验的进出口商品目录（以下简称目录）并公布实施。

本模块核验第4条：五项原则（保护人类健康和安全、保护动植物生命健康、保护环境、防止欺诈行为、维护国家安全）∧ 国家商检部门制定调整目录并公布实施 → 第4条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.ImportExportInspection.CataloguePrinciples

open CnLaw CnLaw.Organization

@[legal_model] structure CataloguePrinciplesFacts where
  /-- 保护人类健康和安全。 -/
  protectHumanHealthAndSafety : FactStatus
  /-- 保护动物或者植物的生命和健康。 -/
  protectAnimalOrPlantLifeAndHealth : FactStatus
  /-- 保护环境。 -/
  protectEnvironment : FactStatus
  /-- 防止欺诈行为。 -/
  preventFraudulentConduct : FactStatus
  /-- 维护国家安全。 -/
  safeguardNationalSecurity : FactStatus
  /-- 国家商检部门制定、调整必须实施检验的进出口商品目录并公布实施。 -/
  nationalDepartmentFormulatesAdjustsAndPublishesCatalogue : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4CataloguePrinciples :
    LegalModel (CataloguePrinciplesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 4 "1"
       "进出口商品检验应当根据保护人类健康和安全、保护动物或者植物的生命和健康、保护环境、防止欺诈行为、维护国家安全的原则，由国家商检部门制定、调整必须实施检验的进出口商品目录（以下简称目录）并公布实施。"
     methods := [.literal]
     conclusion := "五项原则均成立 ∧ 国家商检部门制定调整目录并公布实施的，第4条要求成立；六项之一不成立的不成立。"
     scopeNote := "只核第4条五项原则与目录制定公布职责：各原则及目录制定、调整、公布的认定由外部事实或有权解释核定。"
     externalFacts := ["是否根据保护人类健康和安全、保护动物或者植物的生命和健康、保护环境、防止欺诈行为、维护国家安全的原则，国家商检部门是否制定、调整并公布实施必须实施检验的进出口商品目录。"] },
   fun f =>
     (((((f.protectHumanHealthAndSafety.and
        f.protectAnimalOrPlantLifeAndHealth).and
        f.protectEnvironment).and
        f.preventFraudulentConduct).and
        f.safeguardNationalSecurity).and
        f.nationalDepartmentFormulatesAdjustsAndPublishesCatalogue)⟩

theorem art4_catalogue_principles_iff (f : CataloguePrinciplesFacts) :
    art4CataloguePrinciples.expected f = .established ↔
      (f.protectHumanHealthAndSafety = .established ∧
        f.protectAnimalOrPlantLifeAndHealth = .established ∧
        f.protectEnvironment = .established ∧
        f.preventFraudulentConduct = .established ∧
        f.safeguardNationalSecurity = .established ∧
        f.nationalDepartmentFormulatesAdjustsAndPublishesCatalogue = .established) := by
  unfold art4CataloguePrinciples
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art4_catalogue_principles_negated_iff (f : CataloguePrinciplesFacts) :
    art4CataloguePrinciples.expected f = .negated ↔
      (f.protectHumanHealthAndSafety = .negated ∨
        f.protectAnimalOrPlantLifeAndHealth = .negated ∨
        f.protectEnvironment = .negated ∨
        f.preventFraudulentConduct = .negated ∨
        f.safeguardNationalSecurity = .negated ∨
        f.nationalDepartmentFormulatesAdjustsAndPublishesCatalogue = .negated) := by
  unfold art4CataloguePrinciples
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art4_catalogue_principles_edges :
    art4CataloguePrinciples.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art4CataloguePrinciples.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art4CataloguePrinciples.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art4CataloguePrinciples.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art4CataloguePrinciples.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art4CataloguePrinciples.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art4CataloguePrinciples.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art4CataloguePrinciples.expected ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art4CataloguePrinciples.reading.source.provision.article.base,
        art4CataloguePrinciples.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(4, "1")] := rfl

end CnLaw.Semantics.Economic.ImportExportInspection.CataloguePrinciples
