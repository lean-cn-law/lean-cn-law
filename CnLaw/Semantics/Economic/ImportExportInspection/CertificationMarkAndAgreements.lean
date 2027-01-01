import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国进出口商品检验法》第二十四条：认证机构按协议或受托质量认证与质量认证标志

现行《中华人民共和国进出口商品检验法》（`cn_05_008`，2021-04-29 修正并施行）第二十四条：

认证机构可以根据国务院认证认可监督管理部门同外国有关机构签订的协议或者接受外国有关机构的委托进行进出口商品质量认证工作，准许在认证合格的进出口商品上使用质量认证标志。

本模块核验第24条：认证机构按主管部门同外国机构签订的协议或受外国机构委托进行质量认证 ∧ 准许在认证合格商品上使用质量认证标志 → 第24条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.ImportExportInspection.CertificationMarkAndAgreements

open CnLaw CnLaw.Organization

@[legal_model] structure CertificationMarkAndAgreementsFacts where
  /-- 认证机构按国务院认证认可监督管理部门同外国有关机构签订的协议或者接受外国有关机构的委托进行进出口商品质量认证工作。 -/
  certificationBodyConductsQualityCertificationPerAgreementOrForeignEntrustment : FactStatus
  /-- 准许在认证合格的进出口商品上使用质量认证标志。 -/
  permitsQualityCertificationMarkOnCertifiedCommodities : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art24CertificationMarkAndAgreements :
    LegalModel (CertificationMarkAndAgreementsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 24 "1"
       "认证机构可以根据国务院认证认可监督管理部门同外国有关机构签订的协议或者接受外国有关机构的委托进行进出口商品质量认证工作，准许在认证合格的进出口商品上使用质量认证标志。"
     methods := [.literal]
     conclusion := "认证机构按协议或受外国机构委托进行质量认证 ∧ 准许在认证合格商品上使用质量认证标志的，第24条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第24条两要件：认证机构按协议或受托开展质量认证及准许使用质量认证标志的认定由外部事实或有权解释核定；“可以”为授权性规范。"
     externalFacts := ["认证机构是否根据国务院认证认可监督管理部门同外国有关机构签订的协议或者接受外国有关机构的委托进行进出口商品质量认证工作，是否准许在认证合格的进出口商品上使用质量认证标志。"] },
   fun f =>
     f.certificationBodyConductsQualityCertificationPerAgreementOrForeignEntrustment.and
       f.permitsQualityCertificationMarkOnCertifiedCommodities⟩

theorem art24_certification_mark_and_agreements_iff (f : CertificationMarkAndAgreementsFacts) :
    art24CertificationMarkAndAgreements.expected f = .established ↔
      (f.certificationBodyConductsQualityCertificationPerAgreementOrForeignEntrustment = .established ∧
        f.permitsQualityCertificationMarkOnCertifiedCommodities = .established) := by
  unfold art24CertificationMarkAndAgreements
  simp only [FactStatus.and_eq_established_iff]

theorem art24_certification_mark_and_agreements_negated_iff (f : CertificationMarkAndAgreementsFacts) :
    art24CertificationMarkAndAgreements.expected f = .negated ↔
      (f.certificationBodyConductsQualityCertificationPerAgreementOrForeignEntrustment = .negated ∨
        f.permitsQualityCertificationMarkOnCertifiedCommodities = .negated) := by
  unfold art24CertificationMarkAndAgreements
  simp only [FactStatus.and_eq_negated_iff]

theorem art24_certification_mark_and_agreements_edges :
    art24CertificationMarkAndAgreements.expected ⟨.established, .established⟩ = .established ∧
    art24CertificationMarkAndAgreements.expected ⟨.negated, .established⟩ = .negated ∧
    art24CertificationMarkAndAgreements.expected ⟨.established, .negated⟩ = .negated ∧
    art24CertificationMarkAndAgreements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art24CertificationMarkAndAgreements.reading.source.provision.article.base,
        art24CertificationMarkAndAgreements.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(24, "1")] := rfl

end CnLaw.Semantics.Economic.ImportExportInspection.CertificationMarkAndAgreements
