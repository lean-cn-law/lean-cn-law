import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国国籍法》第三条：不承认双重国籍

现行《中华人民共和国国籍法》（`cn_02_005`，1980-09-10 公布施行）第三条：

中华人民共和国不承认中国公民具有双重国籍。

本模块核验第3条：中华人民共和国不承认中国公民具有双重国籍 ∧ 对象为中国公民 → 第3条要求成立。
双重国籍认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.PublicOffice.NationalityNoDualNationality

open CnLaw CnLaw.Organization

@[legal_model] structure NationalityNoDualNationalityFacts where
  /-- 对象为中国公民。 -/
  personIsChineseCitizen : FactStatus
  /-- 中华人民共和国不承认中国公民具有双重国籍。 -/
  prcDoesNotRecognizeDualNationality : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3NationalityNoDualNationality :
    LegalModel (NationalityNoDualNationalityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_005", "1980-09-10"⟩ 3 "1"
       "中华人民共和国不承认中国公民具有双重国籍。"
     methods := [.literal]
     conclusion := "中国公民且中华人民共和国不承认其具有双重国籍的，第3条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第3条两要件：中国公民身份与不承认双重国籍的认定由外部事实或有权解释核定。"
     externalFacts := ["是否中国公民，是否中华人民共和国不承认中国公民具有双重国籍。"] },
   fun f =>
     f.personIsChineseCitizen.and
       f.prcDoesNotRecognizeDualNationality⟩

theorem art3_no_dual_nationality_iff (f : NationalityNoDualNationalityFacts) :
    art3NationalityNoDualNationality.expected f = .established ↔
      (f.personIsChineseCitizen = .established ∧
        f.prcDoesNotRecognizeDualNationality = .established) := by
  unfold art3NationalityNoDualNationality
  simp only [FactStatus.and_eq_established_iff]

theorem art3_no_dual_nationality_negated_iff (f : NationalityNoDualNationalityFacts) :
    art3NationalityNoDualNationality.expected f = .negated ↔
      (f.personIsChineseCitizen = .negated ∨
        f.prcDoesNotRecognizeDualNationality = .negated) := by
  unfold art3NationalityNoDualNationality
  simp only [FactStatus.and_eq_negated_iff]

theorem art3_no_dual_nationality_edges :
    art3NationalityNoDualNationality.expected ⟨.established, .established⟩ = .established ∧
    art3NationalityNoDualNationality.expected ⟨.negated, .established⟩ = .negated ∧
    art3NationalityNoDualNationality.expected ⟨.established, .negated⟩ = .negated ∧
    art3NationalityNoDualNationality.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art3NationalityNoDualNationality.reading.source.provision.article.base,
        art3NationalityNoDualNationality.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(3, "1")] := rfl

end CnLaw.Semantics.Constitutional.PublicOffice.NationalityNoDualNationality
