import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电子签名法》第二十四条：认证相关信息保存及至少五年保存期限

现行《中华人民共和国电子签名法》（`cn_03_019`，2004-08-28 通过，2019-04-23 修正）第二十四条：

电子认证服务提供者应当妥善保存与认证相关的信息，信息保存期限至少为电子签名认证证书失效后五年。

本模块核验第24条：妥善保存认证相关信息 ∧ 保存期限至少为证书失效后五年（精确 Nat 年数 ≥ 5）→ 第24条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.ElectronicSignature.InformationRetention

open CnLaw CnLaw.Organization

@[legal_model] structure InformationRetentionFacts where
  /-- 妥善保存与认证相关的信息。 -/
  certificationRelatedInformationProperlyPreserved : FactStatus
  /-- 信息保存期限为电子签名认证证书失效后的年数（应至少为五年）。 -/
  retentionYearsAfterCertificateInvalidation : Nat
  deriving DecidableEq, Repr

@[legal_model] def art24InformationRetention :
    LegalModel (InformationRetentionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 24 "1"
       "电子认证服务提供者应当妥善保存与认证相关的信息，信息保存期限至少为电子签名认证证书失效后五年。"
     methods := [.literal]
     conclusion := "妥善保存认证相关信息 ∧ 保存期限至少为证书失效后五年（retentionYearsAfterCertificateInvalidation ≥ 5）的，第24条要求成立；否则不成立。"
     scopeNote := "只核第24条两要件：妥善保存认证相关信息及保存期限至少五年的认定由外部事实或有权解释核定；保存期限以精确 Nat 年数 ≥ 5 建模（含第五年）。"
     externalFacts := ["电子认证服务提供者是否妥善保存与认证相关的信息", "信息保存期限是否为电子签名认证证书失效后至少五年（整数年数）"] },
   fun f =>
     f.certificationRelatedInformationProperlyPreserved.and
       (FactStatus.ofBool (decide (5 ≤ f.retentionYearsAfterCertificateInvalidation)))⟩

theorem art24_information_retention_iff (f : InformationRetentionFacts) :
    art24InformationRetention.expected f = .established ↔
      (f.certificationRelatedInformationProperlyPreserved = .established ∧
        5 ≤ f.retentionYearsAfterCertificateInvalidation) := by
  unfold art24InformationRetention
  by_cases h : 5 ≤ f.retentionYearsAfterCertificateInvalidation <;>
    simp [FactStatus.and_eq_established_iff, FactStatus.ofBool, h]

theorem art24_information_retention_negated_iff (f : InformationRetentionFacts) :
    art24InformationRetention.expected f = .negated ↔
      (f.certificationRelatedInformationProperlyPreserved = .negated ∨
        ¬ (5 ≤ f.retentionYearsAfterCertificateInvalidation)) := by
  unfold art24InformationRetention
  by_cases h : 5 ≤ f.retentionYearsAfterCertificateInvalidation <;>
    simp [FactStatus.and_eq_negated_iff, FactStatus.ofBool, h]

theorem art24_information_retention_edges :
    art24InformationRetention.expected ⟨.established, 5⟩ = .established ∧
    art24InformationRetention.expected ⟨.established, 6⟩ = .established ∧
    art24InformationRetention.expected ⟨.established, 4⟩ = .negated ∧
    art24InformationRetention.expected ⟨.negated, 10⟩ = .negated ∧
    art24InformationRetention.expected ⟨.undetermined, 5⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art24InformationRetention.reading.source.provision.article.base,
        art24InformationRetention.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(24, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.ElectronicSignature.InformationRetention
