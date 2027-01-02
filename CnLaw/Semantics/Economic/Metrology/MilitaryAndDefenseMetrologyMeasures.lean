import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国计量法》第三十二条：军队与国防科技工业系统计量工作监督管理办法

现行《中华人民共和国计量法》（`cn_05_005`，2018-10-26 第五次修正施行）第三十二条：

中国人民解放军和国防科技工业系统计量工作的监督管理办法，由国务院、中央军事委员会依据本法另行制定。

本模块核验第32条：中国人民解放军和国防科技工业系统计量工作 ∧ 监督管理办法由国务院、中央军事委员会依据本法另行制定 → 第32条要求成立。
办法制定与内容的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Metrology.MilitaryAndDefenseMetrologyMeasures

open CnLaw CnLaw.Organization

@[legal_model] structure MilitaryAndDefenseMetrologyMeasuresFacts where
  /-- 中国人民解放军和国防科技工业系统计量工作。 -/
  militaryOrDefenseMetrologyWork : FactStatus
  /-- 监督管理办法由国务院、中央军事委员会依据本法另行制定。 -/
  measuresFormulatedByStateCouncilAndCMCPerLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art32MilitaryAndDefenseMetrologyMeasures :
    LegalModel (MilitaryAndDefenseMetrologyMeasuresFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_005", "2018-10-26"⟩ 32 "1"
       "中国人民解放军和国防科技工业系统计量工作的监督管理办法，由国务院、中央军事委员会依据本法另行制定。"
     methods := [.literal]
     conclusion := "中国人民解放军和国防科技工业系统计量工作 ∧ 监督管理办法由国务院、中央军事委员会依据本法另行制定的，第32条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第32条两要件：军队与国防科技工业系统计量工作及另行制定办法主体的认定由外部事实或有权解释核定。"
     externalFacts := ["是否中国人民解放军和国防科技工业系统计量工作，是否监督管理办法由国务院、中央军事委员会依据本法另行制定。"] },
   fun f =>
     f.militaryOrDefenseMetrologyWork.and
       f.measuresFormulatedByStateCouncilAndCMCPerLaw⟩

theorem art32_military_defense_metrology_measures_iff (f : MilitaryAndDefenseMetrologyMeasuresFacts) :
    art32MilitaryAndDefenseMetrologyMeasures.expected f = .established ↔
      (f.militaryOrDefenseMetrologyWork = .established ∧
        f.measuresFormulatedByStateCouncilAndCMCPerLaw = .established) := by
  unfold art32MilitaryAndDefenseMetrologyMeasures
  simp only [FactStatus.and_eq_established_iff]

theorem art32_military_defense_metrology_measures_negated_iff (f : MilitaryAndDefenseMetrologyMeasuresFacts) :
    art32MilitaryAndDefenseMetrologyMeasures.expected f = .negated ↔
      (f.militaryOrDefenseMetrologyWork = .negated ∨
        f.measuresFormulatedByStateCouncilAndCMCPerLaw = .negated) := by
  unfold art32MilitaryAndDefenseMetrologyMeasures
  simp only [FactStatus.and_eq_negated_iff]

theorem art32_military_defense_metrology_measures_edges :
    art32MilitaryAndDefenseMetrologyMeasures.expected ⟨.established, .established⟩ = .established ∧
    art32MilitaryAndDefenseMetrologyMeasures.expected ⟨.negated, .established⟩ = .negated ∧
    art32MilitaryAndDefenseMetrologyMeasures.expected ⟨.established, .negated⟩ = .negated ∧
    art32MilitaryAndDefenseMetrologyMeasures.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art32MilitaryAndDefenseMetrologyMeasures.reading.source.provision.article.base,
        art32MilitaryAndDefenseMetrologyMeasures.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(32, "1")] := rfl

end CnLaw.Semantics.Economic.Metrology.MilitaryAndDefenseMetrologyMeasures
