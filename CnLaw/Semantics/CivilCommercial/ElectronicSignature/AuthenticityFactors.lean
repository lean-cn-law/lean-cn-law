import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电子签名法》第八条：审查数据电文证据真实性应考虑的因素

现行《中华人民共和国电子签名法》（`cn_03_019`，2004-08-28 通过，2019-04-23 修正）第八条：

审查数据电文作为证据的真实性，应当考虑以下因素：

（一）生成、储存或者传递数据电文方法的可靠性；

（二）保持内容完整性方法的可靠性；

（三）用以鉴别发件人方法的可靠性；

（四）其他相关因素。

本模块核验第8条：生成储存传递方法可靠性 ∧ 内容完整性方法可靠性 ∧ 鉴别发件人方法可靠性 ∧ 其他相关因素 → 第8条考虑因素要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.ElectronicSignature.AuthenticityFactors

open CnLaw CnLaw.Organization

@[legal_model] structure AuthenticityFactorsFacts where
  /-- 生成、储存或者传递数据电文方法的可靠性。 -/
  reliabilityOfGeneratingStoringOrTransmittingMethods : FactStatus
  /-- 保持内容完整性方法的可靠性。 -/
  reliabilityOfMaintainingContentIntegrityMethods : FactStatus
  /-- 用以鉴别发件人方法的可靠性。 -/
  reliabilityOfIdentifyingSenderMethods : FactStatus
  /-- 其他相关因素。 -/
  otherRelevantFactors : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8AuthenticityFactors :
    LegalModel (AuthenticityFactorsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 8 "1"
       "审查数据电文作为证据的真实性，应当考虑以下因素：\n（一）生成、储存或者传递数据电文方法的可靠性；\n（二）保持内容完整性方法的可靠性；\n（三）用以鉴别发件人方法的可靠性；\n（四）其他相关因素。"
     methods := [.literal]
     conclusion := "生成储存传递方法可靠性 ∧ 内容完整性方法可靠性 ∧ 鉴别发件人方法可靠性 ∧ 其他相关因素均成立时，第8条考虑因素要求成立；任一项不成立的不成立。"
     scopeNote := "只核第8条三项具体因素及其他相关因素：各方法可靠性及其他相关因素的认定由外部事实或有权解释核定。"
     externalFacts := ["生成、储存或者传递数据电文方法是否可靠", "保持内容完整性方法是否可靠", "用以鉴别发件人方法是否可靠", "是否存在其他相关因素"] },
   fun f =>
     (f.reliabilityOfGeneratingStoringOrTransmittingMethods.and
        f.reliabilityOfMaintainingContentIntegrityMethods).and
        (f.reliabilityOfIdentifyingSenderMethods.and
          f.otherRelevantFactors)⟩

theorem art8_authenticity_factors_iff (f : AuthenticityFactorsFacts) :
    art8AuthenticityFactors.expected f = .established ↔
      (f.reliabilityOfGeneratingStoringOrTransmittingMethods = .established ∧
        f.reliabilityOfMaintainingContentIntegrityMethods = .established ∧
        f.reliabilityOfIdentifyingSenderMethods = .established ∧
        f.otherRelevantFactors = .established) := by
  unfold art8AuthenticityFactors
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art8_authenticity_factors_negated_iff (f : AuthenticityFactorsFacts) :
    art8AuthenticityFactors.expected f = .negated ↔
      (f.reliabilityOfGeneratingStoringOrTransmittingMethods = .negated ∨
        f.reliabilityOfMaintainingContentIntegrityMethods = .negated ∨
        f.reliabilityOfIdentifyingSenderMethods = .negated ∨
        f.otherRelevantFactors = .negated) := by
  unfold art8AuthenticityFactors
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art8_authenticity_factors_edges :
    art8AuthenticityFactors.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art8AuthenticityFactors.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art8AuthenticityFactors.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art8AuthenticityFactors.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art8AuthenticityFactors.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art8AuthenticityFactors.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art8AuthenticityFactors.reading.source.provision.article.base,
        art8AuthenticityFactors.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(8, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.ElectronicSignature.AuthenticityFactors
