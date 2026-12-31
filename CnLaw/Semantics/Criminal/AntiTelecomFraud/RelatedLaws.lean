import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第四十九条：相关法律的适用

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第四十九条：

反电信网络诈骗工作涉及的有关管理和责任制度，本法没有规定的，适用《中华人民共和国网络安全法》、《中华人民共和国个人信息保护法》、《中华人民共和国反洗钱法》等相关法律规定。

本模块核验第49条：反电信网络诈骗工作涉及的有关管理和责任制度 ∧ 本法没有规定 ∧ 适用相关法律规定 → 第49条要求成立。
“反电信网络诈骗工作涉及的有关管理和责任制度”“本法没有规定”“相关法律规定”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.RelatedLaws

open CnLaw CnLaw.Organization

@[legal_model] structure RelatedLawsFacts where
  /-- 反电信网络诈骗工作涉及的有关管理和责任制度。 -/
  involvesManagementAndLiabilitySystem : FactStatus
  /-- 本法没有规定。 -/
  notProvidedByThisLaw : FactStatus
  /-- 适用相关法律规定。 -/
  appliesRelatedLaws : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art49RelatedLaws :
    LegalModel (RelatedLawsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 49 "1"
       "反电信网络诈骗工作涉及的有关管理和责任制度，本法没有规定的，适用《中华人民共和国网络安全法》、《中华人民共和国个人信息保护法》、《中华人民共和国反洗钱法》等相关法律规定。"
     methods := [.literal]
     conclusion := "反电信网络诈骗工作涉及的有关管理和责任制度 ∧ 本法没有规定 ∧ 适用相关法律规定的，第49条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第49条相关法律适用的三要件：“反电信网络诈骗工作涉及的有关管理和责任制度”“本法没有规定”“相关法律规定”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于反电信网络诈骗工作涉及的有关管理和责任制度，本法是否没有规定，是否适用相关法律规定。"] },
   fun f =>
     (f.involvesManagementAndLiabilitySystem.and f.notProvidedByThisLaw).and
       f.appliesRelatedLaws⟩

theorem art49_related_laws_iff (f : RelatedLawsFacts) :
    art49RelatedLaws.expected f = .established ↔
      (f.involvesManagementAndLiabilitySystem = .established ∧
        f.notProvidedByThisLaw = .established ∧
        f.appliesRelatedLaws = .established) := by
  unfold art49RelatedLaws
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art49_related_laws_negated_iff (f : RelatedLawsFacts) :
    art49RelatedLaws.expected f = .negated ↔
      (f.involvesManagementAndLiabilitySystem = .negated ∨
        f.notProvidedByThisLaw = .negated ∨
        f.appliesRelatedLaws = .negated) := by
  unfold art49RelatedLaws
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art49_related_laws_edges :
    art49RelatedLaws.expected ⟨.established, .established, .established⟩ = .established ∧
    art49RelatedLaws.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art49RelatedLaws.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art49RelatedLaws.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art49RelatedLaws.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art49RelatedLaws.reading.source.provision.article.base,
        art49RelatedLaws.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(49, "1")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.RelatedLaws
