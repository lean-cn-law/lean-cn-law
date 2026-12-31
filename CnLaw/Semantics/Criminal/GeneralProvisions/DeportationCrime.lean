import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三十五条：驱逐出境

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第三十五条：

对于犯罪的外国人，可以独立适用或者附加适用驱逐出境。

本模块核验第35条驱逐出境的二要件：对于犯罪的外国人（外国人 ∧ 犯罪）的，可以独立适用或者附加适用驱逐出境。
“外国人”“犯罪”的认定、独立适用与附加适用的具体裁量、与第6条至第12条适用范围的衔接，不在本模型。

本模块不认定立法缺陷。“外国人”“犯罪”的认定，独立适用或者附加适用的裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalDeportation

open CnLaw CnLaw.Organization

/-! ## 第35条：驱逐出境适用的二要件 -/

@[legal_model] structure DeportationFacts where
  /-- 外国人。 -/
  isForeigner : FactStatus
  /-- 犯罪。 -/
  hasCommittedCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art35Deportation :
    LegalModel (DeportationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 35 "1"
       "对于犯罪的外国人，可以独立适用或者附加适用驱逐出境。"
     methods := [.literal]
     conclusion := "外国人 ∧ 犯罪的，第35条可以独立适用或者附加适用驱逐出境；二要件之一不成立的不适用本条。"
     scopeNote := "只核第35条驱逐出境的二要件（“可以”的裁量）：“外国人”“犯罪”的认定与独立适用或者附加适用的裁量由外部事实或有权解释核定。"
     externalFacts := ["是否外国人，是否犯罪。"] },
   fun f => f.isForeigner.and f.hasCommittedCrime⟩

theorem art35_deportation_iff (f : DeportationFacts) :
    art35Deportation.expected f = .established ↔
      f.isForeigner = .established ∧ f.hasCommittedCrime = .established := by
  unfold art35Deportation
  simp only [FactStatus.and_eq_established_iff]

theorem art35_deportation_negated_iff (f : DeportationFacts) :
    art35Deportation.expected f = .negated ↔
      f.isForeigner = .negated ∨ f.hasCommittedCrime = .negated := by
  unfold art35Deportation
  simp only [FactStatus.and_eq_negated_iff]

theorem art35_deportation_edges :
    art35Deportation.expected ⟨.established, .established⟩ = .established ∧
    art35Deportation.expected ⟨.negated, .established⟩ = .negated ∧
    art35Deportation.expected ⟨.established, .negated⟩ = .negated ∧
    art35Deportation.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art35Deportation.reading.source.provision.article.base,
        art35Deportation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(35, "1")] := rfl

end CnLaw.Semantics.CriminalDeportation
