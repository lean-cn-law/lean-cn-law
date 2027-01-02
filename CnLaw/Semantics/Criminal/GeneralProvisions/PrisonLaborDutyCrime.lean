import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四十六条：有期徒刑、无期徒刑的执行与参加劳动

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第四十六条：

被判处有期徒刑、无期徒刑的犯罪分子，在监狱或者其他执行场所执行；凡有劳动能力的，都应当参加劳动，接受教育和改造。

本模块核验第46条“应当参加劳动，接受教育和改造”的要件：被判处有期徒刑、无期徒刑 ∧ 有劳动能力的，应当参加劳动，接受教育和改造。
在监狱或者其他执行场所执行的具体安排、“有劳动能力”的认定、劳动与教育改造的具体形式，不在本模型。

本模块不认定立法缺陷。“被判处有期徒刑、无期徒刑”“有劳动能力”“接受教育和改造”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalPrisonLaborDuty

open CnLaw CnLaw.Organization

/-! ## 第46条：参加劳动、接受教育和改造的要件 -/

@[legal_model] structure PrisonLaborDutyFacts where
  /-- 被判处有期徒刑、无期徒刑。 -/
  sentencedToFixedTermOrLife : FactStatus
  /-- 有劳动能力。 -/
  ableToWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art46LaborDuty :
    LegalModel (PrisonLaborDutyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 46 "1"
       "被判处有期徒刑、无期徒刑的犯罪分子，在监狱或者其他执行场所执行；凡有劳动能力的，都应当参加劳动，接受教育和改造。"
     methods := [.literal]
     conclusion := "被判处有期徒刑、无期徒刑 ∧ 有劳动能力的，第46条应当参加劳动，接受教育和改造；二要件之一不成立的不成立。"
     scopeNote := "只核第46条“应当参加劳动，接受教育和改造”的二要件：“被判处有期徒刑、无期徒刑”“有劳动能力”的认定由外部事实或有权解释核定；执行场所的具体安排不在本模型。"
     externalFacts := ["是否被判处有期徒刑、无期徒刑，是否有劳动能力。"] },
   fun f => f.sentencedToFixedTermOrLife.and f.ableToWork⟩

theorem art46_labor_duty_iff (f : PrisonLaborDutyFacts) :
    art46LaborDuty.expected f = .established ↔
      f.sentencedToFixedTermOrLife = .established ∧ f.ableToWork = .established := by
  unfold art46LaborDuty
  simp only [FactStatus.and_eq_established_iff]

theorem art46_labor_duty_negated_iff (f : PrisonLaborDutyFacts) :
    art46LaborDuty.expected f = .negated ↔
      f.sentencedToFixedTermOrLife = .negated ∨ f.ableToWork = .negated := by
  unfold art46LaborDuty
  simp only [FactStatus.and_eq_negated_iff]

theorem art46_labor_duty_edges :
    art46LaborDuty.expected ⟨.established, .established⟩ = .established ∧
    art46LaborDuty.expected ⟨.negated, .established⟩ = .negated ∧
    art46LaborDuty.expected ⟨.established, .negated⟩ = .negated ∧
    art46LaborDuty.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art46LaborDuty.reading.source.provision.article.base,
        art46LaborDuty.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(46, "1")] := rfl

end CnLaw.Semantics.CriminalPrisonLaborDuty
