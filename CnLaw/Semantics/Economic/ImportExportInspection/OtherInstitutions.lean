import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国进出口商品检验法》第九条：其他检验机构实施检验的衔接

现行《中华人民共和国进出口商品检验法》（`cn_05_008`，2021-04-29 修正并施行）第九条：

法律、行政法规规定由其他检验机构实施检验的进出口商品或者检验项目，依照有关法律、行政法规的规定办理。

本模块核验第9条：法律、行政法规规定由其他检验机构实施检验的进出口商品或检验项目 ∧ 依照有关法律、行政法规的规定办理 → 第9条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.ImportExportInspection.OtherInstitutions

open CnLaw CnLaw.Organization

@[legal_model] structure OtherInstitutionsFacts where
  /-- 法律、行政法规规定由其他检验机构实施检验的进出口商品或者检验项目。 -/
  otherInstitutionInspectionRequiredByLawOrAdministrativeRegulation : FactStatus
  /-- 依照有关法律、行政法规的规定办理。 -/
  handledPerRelevantLawOrAdministrativeRegulation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9OtherInstitutions :
    LegalModel (OtherInstitutionsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 9 "1"
       "法律、行政法规规定由其他检验机构实施检验的进出口商品或者检验项目，依照有关法律、行政法规的规定办理。"
     methods := [.literal]
     conclusion := "法律、行政法规规定由其他检验机构实施检验的进出口商品或检验项目 ∧ 依照有关法律、行政法规规定办理的，第9条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第9条两要件：其他检验机构检验的法律行政法规依据及依照办理的认定由外部事实或有权解释核定。"
     externalFacts := ["法律、行政法规是否规定由其他检验机构实施检验，是否依照有关法律、行政法规的规定办理。"] },
   fun f =>
     f.otherInstitutionInspectionRequiredByLawOrAdministrativeRegulation.and
       f.handledPerRelevantLawOrAdministrativeRegulation⟩

theorem art9_other_institutions_iff (f : OtherInstitutionsFacts) :
    art9OtherInstitutions.expected f = .established ↔
      (f.otherInstitutionInspectionRequiredByLawOrAdministrativeRegulation = .established ∧
        f.handledPerRelevantLawOrAdministrativeRegulation = .established) := by
  unfold art9OtherInstitutions
  simp only [FactStatus.and_eq_established_iff]

theorem art9_other_institutions_negated_iff (f : OtherInstitutionsFacts) :
    art9OtherInstitutions.expected f = .negated ↔
      (f.otherInstitutionInspectionRequiredByLawOrAdministrativeRegulation = .negated ∨
        f.handledPerRelevantLawOrAdministrativeRegulation = .negated) := by
  unfold art9OtherInstitutions
  simp only [FactStatus.and_eq_negated_iff]

theorem art9_other_institutions_edges :
    art9OtherInstitutions.expected ⟨.established, .established⟩ = .established ∧
    art9OtherInstitutions.expected ⟨.negated, .established⟩ = .negated ∧
    art9OtherInstitutions.expected ⟨.established, .negated⟩ = .negated ∧
    art9OtherInstitutions.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art9OtherInstitutions.reading.source.provision.article.base,
        art9OtherInstitutions.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(9, "1")] := rfl

end CnLaw.Semantics.Economic.ImportExportInspection.OtherInstitutions
