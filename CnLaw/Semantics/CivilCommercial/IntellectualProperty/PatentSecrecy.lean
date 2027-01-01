import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第四条：涉及国家安全或重大利益的保密申请

现行《中华人民共和国专利法》（`cn_03_003`，2020-10-17 修正，2021-06-01 施行）第四条：

申请专利的发明创造涉及国家安全或者重大利益需要保密的，按照国家有关规定办理。

本模块采用强克莱尼条件规范模型（`condition.not.or consequence`）核验第4条：申请专利的发明创造涉及国家安全或者重大利益需要保密的，须按照国家有关规定办理。
本模块不认定立法缺陷；国家安全、重大利益、保密需要及“国家有关规定”的具体认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentSecrecy

open CnLaw CnLaw.Organization

@[legal_model] structure Art4Facts where
  /-- 申请专利的发明创造涉及国家安全或者重大利益需要保密。 -/
  inventionCreationRelatesToNationalSecurityOrMajorInterestsAndRequiresSecrecy : FactStatus
  /-- 按照国家有关规定办理。 -/
  handledAccordingToRelevantStateProvisions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4 :
    LegalModel (Art4Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 4 "1"
       "申请专利的发明创造涉及国家安全或者重大利益需要保密的，按照国家有关规定办理。"
     methods := [.literal]
     conclusion := "申请专利的发明创造涉及国家安全或者重大利益需要保密的，须按照国家有关规定办理；情形不成立视为未触发。"
     scopeNote := "只核第4条保密申请办理要求：国家安全、重大利益、需要保密及“国家有关规定”的认定由外部事实或有权解释核定；未触发情形下不要求办理。"
     externalFacts := ["申请专利的发明创造是否涉及国家安全或者重大利益需要保密", "是否按照国家有关规定办理"] },
   fun f =>
     f.inventionCreationRelatesToNationalSecurityOrMajorInterestsAndRequiresSecrecy.not.or
       f.handledAccordingToRelevantStateProvisions⟩

theorem art4_iff (f : Art4Facts) :
    art4.expected f = .established ↔
      (f.inventionCreationRelatesToNationalSecurityOrMajorInterestsAndRequiresSecrecy = .negated ∨
        f.handledAccordingToRelevantStateProvisions = .established) := by
  unfold art4
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art4_negated_iff (f : Art4Facts) :
    art4.expected f = .negated ↔
      (f.inventionCreationRelatesToNationalSecurityOrMajorInterestsAndRequiresSecrecy = .established ∧
        f.handledAccordingToRelevantStateProvisions = .negated) := by
  unfold art4
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art4_edges :
    art4.expected ⟨.negated, .negated⟩ = .established ∧
    art4.expected ⟨.established, .established⟩ = .established ∧
    art4.expected ⟨.established, .negated⟩ = .negated ∧
    art4.expected ⟨.undetermined, .established⟩ = .established ∧
    art4.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art4.expected ⟨.undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art4.reading.source.provision.article.base,
      art4.reading.source.provision.paragraph) = (4, "1") := rfl

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentSecrecy
