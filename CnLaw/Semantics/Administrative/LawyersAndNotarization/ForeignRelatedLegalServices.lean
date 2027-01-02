import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国律师法》第七条：涉外法律服务业

现行《中华人民共和国律师法》（`cn_04_027`，2026-08-28 第四次修正，2026-09-01 施行）第七条：

国家积极发展涉外法律服务业，加强涉外律师人才培养，支持律师事务所提升涉外法律服务能力水平，鼓励律师行业加强国际交流合作，维护当事人的合法权益，服务高质量发展和高水平对外开放。

本模块核验第7条：积极发展涉外法律服务业 ∧ 加强涉外律师人才培养 ∧ 支持律所提升涉外服务能力 ∧ 鼓励国际交流合作 ∧ 维护当事人合法权益 ∧ 服务高质量发展和高水平对外开放 → 第7条要求成立。
各项举措与目标的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.LawyersAndNotarization.ForeignRelatedLegalServices

open CnLaw CnLaw.Organization

@[legal_model] structure ForeignRelatedLegalServicesFacts where
  /-- 国家积极发展涉外法律服务业。 -/
  stateActivelyDevelopsForeignRelatedLegalServicesIndustry : FactStatus
  /-- 加强涉外律师人才培养。 -/
  strengthensCultivationOfForeignRelatedLawyers : FactStatus
  /-- 支持律师事务所提升涉外法律服务能力水平。 -/
  supportsLawFirmsImprovingForeignRelatedServiceCapacity : FactStatus
  /-- 鼓励律师行业加强国际交流合作。 -/
  encouragesInternationalExchangeAndCooperation : FactStatus
  /-- 维护当事人的合法权益。 -/
  protectsPartiesLawfulRights : FactStatus
  /-- 服务高质量发展和高水平对外开放。 -/
  servesHighQualityDevelopmentAndHighLevelOpeningUp : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7ForeignRelatedLegalServices :
    LegalModel (ForeignRelatedLegalServicesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 7 "1"
       "国家积极发展涉外法律服务业，加强涉外律师人才培养，支持律师事务所提升涉外法律服务能力水平，鼓励律师行业加强国际交流合作，维护当事人的合法权益，服务高质量发展和高水平对外开放。"
     methods := [.literal]
     conclusion := "积极发展涉外法律服务业 ∧ 加强涉外律师人才培养 ∧ 支持律所提升涉外服务能力 ∧ 鼓励国际交流合作 ∧ 维护当事人合法权益 ∧ 服务高质量发展和高水平对外开放的，第7条要求成立；六要件之一不成立的不成立。"
     scopeNote := "只核第7条六要件：涉外法律服务各举措与目标的认定由外部事实或有权解释核定。"
     externalFacts := ["是否积极发展涉外法律服务业，是否加强涉外律师人才培养，是否支持律师事务所提升涉外法律服务能力水平，是否鼓励国际交流合作，是否维护当事人合法权益，是否服务高质量发展和高水平对外开放。"] },
   fun f =>
     (((((f.stateActivelyDevelopsForeignRelatedLegalServicesIndustry.and
        f.strengthensCultivationOfForeignRelatedLawyers).and
        f.supportsLawFirmsImprovingForeignRelatedServiceCapacity).and
        f.encouragesInternationalExchangeAndCooperation).and
        f.protectsPartiesLawfulRights).and
        f.servesHighQualityDevelopmentAndHighLevelOpeningUp)⟩

theorem art7_foreign_related_legal_services_iff (f : ForeignRelatedLegalServicesFacts) :
    art7ForeignRelatedLegalServices.expected f = .established ↔
      (f.stateActivelyDevelopsForeignRelatedLegalServicesIndustry = .established ∧
        f.strengthensCultivationOfForeignRelatedLawyers = .established ∧
        f.supportsLawFirmsImprovingForeignRelatedServiceCapacity = .established ∧
        f.encouragesInternationalExchangeAndCooperation = .established ∧
        f.protectsPartiesLawfulRights = .established ∧
        f.servesHighQualityDevelopmentAndHighLevelOpeningUp = .established) := by
  unfold art7ForeignRelatedLegalServices
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art7_foreign_related_legal_services_negated_iff (f : ForeignRelatedLegalServicesFacts) :
    art7ForeignRelatedLegalServices.expected f = .negated ↔
      (f.stateActivelyDevelopsForeignRelatedLegalServicesIndustry = .negated ∨
        f.strengthensCultivationOfForeignRelatedLawyers = .negated ∨
        f.supportsLawFirmsImprovingForeignRelatedServiceCapacity = .negated ∨
        f.encouragesInternationalExchangeAndCooperation = .negated ∨
        f.protectsPartiesLawfulRights = .negated ∨
        f.servesHighQualityDevelopmentAndHighLevelOpeningUp = .negated) := by
  unfold art7ForeignRelatedLegalServices
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art7_foreign_related_legal_services_edges :
    art7ForeignRelatedLegalServices.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art7ForeignRelatedLegalServices.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art7ForeignRelatedLegalServices.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art7ForeignRelatedLegalServices.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art7ForeignRelatedLegalServices.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art7ForeignRelatedLegalServices.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art7ForeignRelatedLegalServices.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art7ForeignRelatedLegalServices.expected ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art7ForeignRelatedLegalServices.reading.source.provision.article.base,
        art7ForeignRelatedLegalServices.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(7, "1")] := rfl

end CnLaw.Semantics.Administrative.LawyersAndNotarization.ForeignRelatedLegalServices
