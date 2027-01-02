import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国非物质文化遗产法》第四十四条：知识产权与其他法律行政法规的衔接

现行《中华人民共和国非物质文化遗产法》（`cn_04_056`，2011-02-25 通过，2011-06-01 施行）第四十四条：

使用非物质文化遗产涉及知识产权的，适用有关法律、行政法规的规定。

对传统医药、传统工艺美术等的保护，其他法律、行政法规另有规定的，依照其规定。

本模块分款核验第44条：
- 第1款：使用非物质文化遗产涉及知识产权 ∧ 适用有关法律、行政法规规定 → 第1款要求成立。
- 第2款：传统医药、传统工艺美术等保护 ∧ 其他法律、行政法规另有规定 ∧ 依照其规定 → 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.IntangibleHeritage.IntellectualPropertyAndOtherLaws

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_056", "2011-02-25", 44, "1"⟩
  quotation := "使用非物质文化遗产涉及知识产权的，适用有关法律、行政法规的规定。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_056", "2011-02-25", 44, "2"⟩
  quotation := "对传统医药、传统工艺美术等的保护，其他法律、行政法规另有规定的，依照其规定。"

@[legal_model] structure IntellectualPropertyInterfaceFacts where
  /-- 使用非物质文化遗产涉及知识产权。 -/
  useOfHeritageInvolvesIntellectualProperty : FactStatus
  /-- 适用有关法律、行政法规的规定。 -/
  appliesRelevantLawsAndAdministrativeRegulations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art44IntellectualPropertyInterface :
    LegalModel (IntellectualPropertyInterfaceFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "使用非物质文化遗产涉及知识产权 ∧ 适用有关法律、行政法规规定的，第44条第1款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第44条第1款两要件：知识产权涉及与有关法律行政法规适用的认定由外部事实或有权解释核定。"
     externalFacts := ["使用非物质文化遗产是否涉及知识产权，是否适用有关法律、行政法规的规定。"] },
   fun f =>
     f.useOfHeritageInvolvesIntellectualProperty.and
       f.appliesRelevantLawsAndAdministrativeRegulations⟩

theorem art44_intellectual_property_interface_iff (f : IntellectualPropertyInterfaceFacts) :
    art44IntellectualPropertyInterface.expected f = .established ↔
      (f.useOfHeritageInvolvesIntellectualProperty = .established ∧
        f.appliesRelevantLawsAndAdministrativeRegulations = .established) := by
  unfold art44IntellectualPropertyInterface
  simp only [FactStatus.and_eq_established_iff]

theorem art44_intellectual_property_interface_negated_iff (f : IntellectualPropertyInterfaceFacts) :
    art44IntellectualPropertyInterface.expected f = .negated ↔
      (f.useOfHeritageInvolvesIntellectualProperty = .negated ∨
        f.appliesRelevantLawsAndAdministrativeRegulations = .negated) := by
  unfold art44IntellectualPropertyInterface
  simp only [FactStatus.and_eq_negated_iff]

theorem art44_intellectual_property_interface_edges :
    art44IntellectualPropertyInterface.expected ⟨.established, .established⟩ = .established ∧
    art44IntellectualPropertyInterface.expected ⟨.negated, .established⟩ = .negated ∧
    art44IntellectualPropertyInterface.expected ⟨.established, .negated⟩ = .negated ∧
    art44IntellectualPropertyInterface.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure TraditionalMedicineInterfaceFacts where
  /-- 对传统医药、传统工艺美术等的保护。 -/
  protectionOfTraditionalMedicineOrCraftArt : FactStatus
  /-- 其他法律、行政法规另有规定。 -/
  otherLawsOrAdministrativeRegulationsProvideOtherwise : FactStatus
  /-- 依照其规定。 -/
  followsThoseProvisions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art44TraditionalMedicineInterface :
    LegalModel (TraditionalMedicineInterfaceFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "传统医药、传统工艺美术等保护 ∧ 其他法律、行政法规另有规定 ∧ 依照其规定的，第44条第2款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第44条第2款三要件：传统医药工艺美术保护、其他法律行政法规另有规定及依照其规定的认定由外部事实或有权解释核定。"
     externalFacts := ["是否涉及传统医药、传统工艺美术等的保护，其他法律、行政法规是否另有规定，是否依照其规定。"] },
   fun f =>
     (f.protectionOfTraditionalMedicineOrCraftArt.and
        f.otherLawsOrAdministrativeRegulationsProvideOtherwise).and
        f.followsThoseProvisions⟩

theorem art44_traditional_medicine_interface_iff (f : TraditionalMedicineInterfaceFacts) :
    art44TraditionalMedicineInterface.expected f = .established ↔
      (f.protectionOfTraditionalMedicineOrCraftArt = .established ∧
        f.otherLawsOrAdministrativeRegulationsProvideOtherwise = .established ∧
        f.followsThoseProvisions = .established) := by
  unfold art44TraditionalMedicineInterface
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art44_traditional_medicine_interface_negated_iff (f : TraditionalMedicineInterfaceFacts) :
    art44TraditionalMedicineInterface.expected f = .negated ↔
      (f.protectionOfTraditionalMedicineOrCraftArt = .negated ∨
        f.otherLawsOrAdministrativeRegulationsProvideOtherwise = .negated ∨
        f.followsThoseProvisions = .negated) := by
  unfold art44TraditionalMedicineInterface
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art44_traditional_medicine_interface_edges :
    art44TraditionalMedicineInterface.expected ⟨.established, .established, .established⟩ = .established ∧
    art44TraditionalMedicineInterface.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art44TraditionalMedicineInterface.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art44TraditionalMedicineInterface.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art44TraditionalMedicineInterface.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art44IntellectualPropertyInterface.reading.source.provision.article.base,
        art44IntellectualPropertyInterface.reading.source.provision.paragraph),
     (art44TraditionalMedicineInterface.reading.source.provision.article.base,
        art44TraditionalMedicineInterface.reading.source.provision.paragraph)] =
      [(44, "1"), (44, "2")] := rfl

end CnLaw.Semantics.Administrative.IntangibleHeritage.IntellectualPropertyAndOtherLaws
