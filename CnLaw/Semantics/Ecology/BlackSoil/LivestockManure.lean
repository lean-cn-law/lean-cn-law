import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国黑土地保护法》第十九条：畜禽粪污无害化处理和资源化利用

现行《中华人民共和国黑土地保护法》（`cn_07_021`，2022-06-24 通过，2022-08-01 施行）第十九条分两款：

第一款：从事畜禽养殖的单位和个人，应当科学开展畜禽粪污无害化处理和资源化利用，以畜禽粪污就地就近还田利用为重点，促进黑土地绿色种养循环农业发展。

第二款：县级以上人民政府应当支持开展畜禽粪污无害化处理和资源化利用。

本模块按两款分别建模：第1款四项要求合取；第2款支持无害化处理与资源化利用两项合取。
本模块不认定立法缺陷；科学处理、资源化利用及还田重点的认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.BlackSoil.LivestockManure

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 科学开展畜禽粪污无害化处理。 -/
  scientificallyCarriesOutHarmlessTreatmentOfLivestockManure : FactStatus
  /-- 科学开展畜禽粪污资源化利用。 -/
  scientificallyCarriesOutResourceUtilizationOfLivestockManure : FactStatus
  /-- 以畜禽粪污就地就近还田利用为重点。 -/
  focusesOnLocalAndNearbyReturnOfLivestockManureToFields : FactStatus
  /-- 促进黑土地绿色种养循环农业发展。 -/
  promotesGreenPlantingAndBreedingCircularAgricultureDevelopment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 19 "1"
       "从事畜禽养殖的单位和个人，应当科学开展畜禽粪污无害化处理和资源化利用，以畜禽粪污就地就近还田利用为重点，促进黑土地绿色种养循环农业发展。"
     methods := [.literal]
     conclusion := "第19条第1款四项要求全部成立的，第1款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第19条第1款畜禽养殖单位和个人四项要求：科学开展无害化处理、资源化利用、就地就近还田重点及绿色种养循环农业的认定由外部事实或有权解释核定。"
     externalFacts := ["是否科学开展畜禽粪污无害化处理", "是否科学开展畜禽粪污资源化利用", "是否以畜禽粪污就地就近还田利用为重点", "是否促进黑土地绿色种养循环农业发展"] },
   fun f =>
     (f.scientificallyCarriesOutHarmlessTreatmentOfLivestockManure.and
        f.scientificallyCarriesOutResourceUtilizationOfLivestockManure).and
        (f.focusesOnLocalAndNearbyReturnOfLivestockManureToFields.and
          f.promotesGreenPlantingAndBreedingCircularAgricultureDevelopment)⟩

theorem art19_paragraph1_iff (f : Paragraph1Facts) :
    art19Paragraph1.expected f = .established ↔
      (f.scientificallyCarriesOutHarmlessTreatmentOfLivestockManure = .established ∧
        f.scientificallyCarriesOutResourceUtilizationOfLivestockManure = .established ∧
        f.focusesOnLocalAndNearbyReturnOfLivestockManureToFields = .established ∧
        f.promotesGreenPlantingAndBreedingCircularAgricultureDevelopment = .established) := by
  unfold art19Paragraph1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art19_paragraph1_negated_iff (f : Paragraph1Facts) :
    art19Paragraph1.expected f = .negated ↔
      (f.scientificallyCarriesOutHarmlessTreatmentOfLivestockManure = .negated ∨
        f.scientificallyCarriesOutResourceUtilizationOfLivestockManure = .negated ∨
        f.focusesOnLocalAndNearbyReturnOfLivestockManureToFields = .negated ∨
        f.promotesGreenPlantingAndBreedingCircularAgricultureDevelopment = .negated) := by
  unfold art19Paragraph1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art19_paragraph1_edges :
    art19Paragraph1.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art19Paragraph1.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art19Paragraph1.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art19Paragraph1.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art19Paragraph1.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art19Paragraph1.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 县级以上人民政府支持开展畜禽粪污无害化处理。 -/
  supportsHarmlessTreatmentOfLivestockManure : FactStatus
  /-- 县级以上人民政府支持开展畜禽粪污资源化利用。 -/
  supportsResourceUtilizationOfLivestockManure : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 19 "2"
       "县级以上人民政府应当支持开展畜禽粪污无害化处理和资源化利用。"
     methods := [.literal]
     conclusion := "支持无害化处理 ∧ 支持资源化利用 两项均成立 → 第19条第2款要求成立。"
     scopeNote := "只核第19条第2款县级以上人民政府支持职责：支持形式及畜禽粪污范围由外部事实或有权解释核定；县级以上人民政府为责任主体，不另作主体类型门控。"
     externalFacts := ["是否支持开展畜禽粪污无害化处理", "是否支持开展畜禽粪污资源化利用"] },
   fun f =>
     f.supportsHarmlessTreatmentOfLivestockManure.and
       f.supportsResourceUtilizationOfLivestockManure⟩

theorem art19_paragraph2_iff (f : Paragraph2Facts) :
    art19Paragraph2.expected f = .established ↔
      (f.supportsHarmlessTreatmentOfLivestockManure = .established ∧
        f.supportsResourceUtilizationOfLivestockManure = .established) := by
  unfold art19Paragraph2
  simp only [FactStatus.and_eq_established_iff]

theorem art19_paragraph2_negated_iff (f : Paragraph2Facts) :
    art19Paragraph2.expected f = .negated ↔
      (f.supportsHarmlessTreatmentOfLivestockManure = .negated ∨
        f.supportsResourceUtilizationOfLivestockManure = .negated) := by
  unfold art19Paragraph2
  simp only [FactStatus.and_eq_negated_iff]

theorem art19_paragraph2_edges :
    art19Paragraph2.expected ⟨.established, .established⟩ = .established ∧
    art19Paragraph2.expected ⟨.negated, .established⟩ = .negated ∧
    art19Paragraph2.expected ⟨.established, .negated⟩ = .negated ∧
    art19Paragraph2.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art19Paragraph1.reading.source.provision.article.base,
        art19Paragraph1.reading.source.provision.paragraph),
     (art19Paragraph2.reading.source.provision.article.base,
        art19Paragraph2.reading.source.provision.paragraph)] =
      [(19, "1"), (19, "2")] := rfl

end CnLaw.Semantics.BlackSoil.LivestockManure
