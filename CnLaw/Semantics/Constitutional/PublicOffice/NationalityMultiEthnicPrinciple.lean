import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国国籍法》第二条：统一多民族国家与各民族人民国籍

现行《中华人民共和国国籍法》（`cn_02_005`，1980-09-10 公布施行）第二条：

中华人民共和国是统一的多民族的国家，各民族的人都具有中国国籍。

本模块核验第2条：中华人民共和国是统一的多民族的国家 ∧ 各民族的人都具有中国国籍 → 第2条要求成立。
民族与国家结构事实的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.PublicOffice.NationalityMultiEthnicPrinciple

open CnLaw CnLaw.Organization

@[legal_model] structure NationalityMultiEthnicPrincipleFacts where
  /-- 中华人民共和国是统一的多民族的国家。 -/
  prcIsUnifiedMultiEthnicState : FactStatus
  /-- 各民族的人都具有中国国籍。 -/
  allEthnicGroupPersonsHaveChineseNationality : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2NationalityMultiEthnicPrinciple :
    LegalModel (NationalityMultiEthnicPrincipleFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_005", "1980-09-10"⟩ 2 "1"
       "中华人民共和国是统一的多民族的国家，各民族的人都具有中国国籍。"
     methods := [.literal]
     conclusion := "中华人民共和国是统一的多民族国家 ∧ 各民族的人都具有中国国籍的，第2条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第2条两要件：国家结构与各民族人民国籍的认定由外部事实或有权解释核定。"
     externalFacts := ["是否中华人民共和国是统一的多民族的国家，是否各民族的人都具有中国国籍。"] },
   fun f =>
     f.prcIsUnifiedMultiEthnicState.and
       f.allEthnicGroupPersonsHaveChineseNationality⟩

theorem art2_multiethnic_principle_iff (f : NationalityMultiEthnicPrincipleFacts) :
    art2NationalityMultiEthnicPrinciple.expected f = .established ↔
      (f.prcIsUnifiedMultiEthnicState = .established ∧
        f.allEthnicGroupPersonsHaveChineseNationality = .established) := by
  unfold art2NationalityMultiEthnicPrinciple
  simp only [FactStatus.and_eq_established_iff]

theorem art2_multiethnic_principle_negated_iff (f : NationalityMultiEthnicPrincipleFacts) :
    art2NationalityMultiEthnicPrinciple.expected f = .negated ↔
      (f.prcIsUnifiedMultiEthnicState = .negated ∨
        f.allEthnicGroupPersonsHaveChineseNationality = .negated) := by
  unfold art2NationalityMultiEthnicPrinciple
  simp only [FactStatus.and_eq_negated_iff]

theorem art2_multiethnic_principle_edges :
    art2NationalityMultiEthnicPrinciple.expected ⟨.established, .established⟩ = .established ∧
    art2NationalityMultiEthnicPrinciple.expected ⟨.negated, .established⟩ = .negated ∧
    art2NationalityMultiEthnicPrinciple.expected ⟨.established, .negated⟩ = .negated ∧
    art2NationalityMultiEthnicPrinciple.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art2NationalityMultiEthnicPrinciple.reading.source.provision.article.base,
        art2NationalityMultiEthnicPrinciple.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(2, "1")] := rfl

end CnLaw.Semantics.Constitutional.PublicOffice.NationalityMultiEthnicPrinciple
