import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第一百二十一条：军队开展体育活动的具体办法

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第一百二十一条：

中国人民解放军和中国人民武装警察部队开展体育活动的具体办法，由中央军事委员会依照本法制定。

本模块核验第121条：中国人民解放军和中国人民武装警察部队开展体育活动 ∧ 具体办法由中央军事委员会依照本法制定 → 第121条要求成立。
具体办法的制定与内容的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.MilitarySportsMeasures

open CnLaw CnLaw.Organization

@[legal_model] structure MilitarySportsMeasuresFacts where
  /-- 中国人民解放军和中国人民武装警察部队开展体育活动。 -/
  plaAndPapConductSportsActivities : FactStatus
  /-- 具体办法由中央军事委员会依照本法制定。 -/
  specificMeasuresFormulatedByCMCPerLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art121MilitarySportsMeasures :
    LegalModel (MilitarySportsMeasuresFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 121 "1"
       "中国人民解放军和中国人民武装警察部队开展体育活动的具体办法，由中央军事委员会依照本法制定。"
     methods := [.literal]
     conclusion := "中国人民解放军和中国人民武装警察部队开展体育活动 ∧ 具体办法由中央军事委员会依照本法制定的，第121条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第121条两要件：军队开展体育活动与中央军事委员会制定办法的认定由外部事实或有权解释核定。"
     externalFacts := ["是否中国人民解放军和中国人民武装警察部队开展体育活动，是否具体办法由中央军事委员会依照本法制定。"] },
   fun f =>
     f.plaAndPapConductSportsActivities.and
       f.specificMeasuresFormulatedByCMCPerLaw⟩

theorem art121_military_sports_measures_iff (f : MilitarySportsMeasuresFacts) :
    art121MilitarySportsMeasures.expected f = .established ↔
      (f.plaAndPapConductSportsActivities = .established ∧
        f.specificMeasuresFormulatedByCMCPerLaw = .established) := by
  unfold art121MilitarySportsMeasures
  simp only [FactStatus.and_eq_established_iff]

theorem art121_military_sports_measures_negated_iff (f : MilitarySportsMeasuresFacts) :
    art121MilitarySportsMeasures.expected f = .negated ↔
      (f.plaAndPapConductSportsActivities = .negated ∨
        f.specificMeasuresFormulatedByCMCPerLaw = .negated) := by
  unfold art121MilitarySportsMeasures
  simp only [FactStatus.and_eq_negated_iff]

theorem art121_military_sports_measures_edges :
    art121MilitarySportsMeasures.expected ⟨.established, .established⟩ = .established ∧
    art121MilitarySportsMeasures.expected ⟨.negated, .established⟩ = .negated ∧
    art121MilitarySportsMeasures.expected ⟨.established, .negated⟩ = .negated ∧
    art121MilitarySportsMeasures.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art121MilitarySportsMeasures.reading.source.provision.article.base,
        art121MilitarySportsMeasures.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(121, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.MilitarySportsMeasures
