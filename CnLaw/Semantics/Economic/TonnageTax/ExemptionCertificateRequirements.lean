import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国船舶吨税法》第十一条：免税或延长执照期限的证明文件

现行《中华人民共和国船舶吨税法》（`cn_05_051`，2017-12-27 通过，2018-07-01 施行）第十一条：

符合本法第九条第一款第五项至第九项、第十条规定的船舶，应当提供海事部门、渔业船舶管理部门等部门、机构出具的具有法律效力的证明文件或者使用关系证明文件，申明免税或者延长吨税执照期限的依据和理由。

本模块核验第11条：符合本法第九条第一款第五项至第九项、第十条规定 ∧ 提供海事部门、渔业船舶管理部门等部门机构出具的具有法律效力的证明文件或使用关系证明文件 ∧ 申明免税或者延长吨税执照期限的依据和理由 → 第11条要求成立。
船舶资格与证明文件内容的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.TonnageTax.ExemptionCertificateRequirements

open CnLaw CnLaw.Organization

@[legal_model] structure ExemptionCertificateFacts where
  /-- 符合本法第九条第一款第五项至第九项、第十条规定。 -/
  shipMeetsArticle9Items5To9OrArticle10 : FactStatus
  /-- 提供海事部门、渔业船舶管理部门等部门、机构出具的具有法律效力的证明文件或者使用关系证明文件。 -/
  providesLegallyEffectiveCertificateOrUseRelationshipDocument : FactStatus
  /-- 申明免税或者延长吨税执照期限的依据和理由。 -/
  statesBasisAndReasonsForExemptionOrExtension : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11ExemptionCertificateRequirements :
    LegalModel (ExemptionCertificateFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_051", "2017-12-27"⟩ 11 "1"
       "符合本法第九条第一款第五项至第九项、第十条规定的船舶，应当提供海事部门、渔业船舶管理部门等部门、机构出具的具有法律效力的证明文件或者使用关系证明文件，申明免税或者延长吨税执照期限的依据和理由。"
     methods := [.literal]
     conclusion := "符合第9条第1款第5至9项或第10条规定 ∧ 提供法定证明文件或使用关系证明文件 ∧ 申明免税或延长执照期限依据和理由的，第11条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第11条三要件：船舶资格、证明文件与申明内容的认定由外部事实或有权解释核定。"
     externalFacts := ["是否符合本法第九条第一款第五项至第九项、第十条规定，是否提供海事部门、渔业船舶管理部门等部门机构出具的具有法律效力的证明文件或者使用关系证明文件，是否申明免税或者延长吨税执照期限的依据和理由。"] },
   fun f =>
     (f.shipMeetsArticle9Items5To9OrArticle10.and
        f.providesLegallyEffectiveCertificateOrUseRelationshipDocument).and
        f.statesBasisAndReasonsForExemptionOrExtension⟩

theorem art11_exemption_certificate_iff (f : ExemptionCertificateFacts) :
    art11ExemptionCertificateRequirements.expected f = .established ↔
      (f.shipMeetsArticle9Items5To9OrArticle10 = .established ∧
        f.providesLegallyEffectiveCertificateOrUseRelationshipDocument = .established ∧
        f.statesBasisAndReasonsForExemptionOrExtension = .established) := by
  unfold art11ExemptionCertificateRequirements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art11_exemption_certificate_negated_iff (f : ExemptionCertificateFacts) :
    art11ExemptionCertificateRequirements.expected f = .negated ↔
      (f.shipMeetsArticle9Items5To9OrArticle10 = .negated ∨
        f.providesLegallyEffectiveCertificateOrUseRelationshipDocument = .negated ∨
        f.statesBasisAndReasonsForExemptionOrExtension = .negated) := by
  unfold art11ExemptionCertificateRequirements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art11_exemption_certificate_edges :
    art11ExemptionCertificateRequirements.expected ⟨.established, .established, .established⟩ = .established ∧
    art11ExemptionCertificateRequirements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art11ExemptionCertificateRequirements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art11ExemptionCertificateRequirements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art11ExemptionCertificateRequirements.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art11ExemptionCertificateRequirements.reading.source.provision.article.base,
        art11ExemptionCertificateRequirements.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(11, "1")] := rfl

end CnLaw.Semantics.Economic.TonnageTax.ExemptionCertificateRequirements
