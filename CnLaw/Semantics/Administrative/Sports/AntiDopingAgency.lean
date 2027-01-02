import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第五十七条：反兴奋剂机构

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第五十七条：

国家设立反兴奋剂机构。反兴奋剂机构及其检查人员依照法定程序开展检查，有关单位和人员应当予以配合，任何单位和个人不得干涉。

反兴奋剂机构依法公开反兴奋剂信息，并接受社会监督。

本模块核验第57条：国家设立反兴奋剂机构 ∧ 反兴奋剂机构及其检查人员依照法定程序开展检查 ∧ 有关单位和人员予以配合 ∧ 任何单位和个人不得干涉 ∧ 反兴奋剂机构依法公开反兴奋剂信息 ∧ 接受社会监督 → 第57条要求成立。
各项要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.AntiDopingAgency

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 57, "1"⟩
  quotation := "国家设立反兴奋剂机构。反兴奋剂机构及其检查人员依照法定程序开展检查，有关单位和人员应当予以配合，任何单位和个人不得干涉。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 57, "2"⟩
  quotation := "反兴奋剂机构依法公开反兴奋剂信息，并接受社会监督。"

@[legal_model] structure AntiDopingAgencyFacts where
  /-- 国家设立反兴奋剂机构。 -/
  stateEstablishesAntiDopingAgency : FactStatus
  /-- 反兴奋剂机构及其检查人员依照法定程序开展检查。 -/
  agencyAndInspectorsConductInspectionsPerLegalProcedure : FactStatus
  /-- 有关单位和人员予以配合。 -/
  relevantUnitsAndPersonsCooperate : FactStatus
  /-- 不存在任何单位和个人的干涉。 -/
  noInterferenceByAnyUnitOrIndividual : FactStatus
  /-- 反兴奋剂机构依法公开反兴奋剂信息。 -/
  agencyDisclosesAntiDopingInformationPerLaw : FactStatus
  /-- 接受社会监督。 -/
  acceptsPublicSupervision : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art57AntiDopingAgency :
    LegalModel (AntiDopingAgencyFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定反兴奋剂机构依法公开反兴奋剂信息并接受社会监督。"⟩]
     conclusion := "设立反兴奋剂机构 ∧ 依法定程序开展检查 ∧ 有关单位和人员配合 ∧ 无任何单位和个人干涉 ∧ 依法公开反兴奋剂信息 ∧ 接受社会监督的，第57条要求成立；六要件之一不成立的不成立。"
     scopeNote := "只核第57条六要件：检查程序、配合、干涉与信息公开监督的认定由外部事实或有权解释核定；“不得干涉”作为无干涉的事实入参。"
     externalFacts := ["是否国家设立反兴奋剂机构，是否依照法定程序开展检查，是否有关单位和人员予以配合，是否不存在任何单位和个人干涉，是否依法公开反兴奋剂信息，是否接受社会监督。"] },
   fun f =>
     ((((f.stateEstablishesAntiDopingAgency.and
        f.agencyAndInspectorsConductInspectionsPerLegalProcedure).and
        f.relevantUnitsAndPersonsCooperate).and
        f.noInterferenceByAnyUnitOrIndividual).and
        f.agencyDisclosesAntiDopingInformationPerLaw).and
        f.acceptsPublicSupervision⟩

theorem art57_anti_doping_agency_iff (f : AntiDopingAgencyFacts) :
    art57AntiDopingAgency.expected f = .established ↔
      (f.stateEstablishesAntiDopingAgency = .established ∧
        f.agencyAndInspectorsConductInspectionsPerLegalProcedure = .established ∧
        f.relevantUnitsAndPersonsCooperate = .established ∧
        f.noInterferenceByAnyUnitOrIndividual = .established ∧
        f.agencyDisclosesAntiDopingInformationPerLaw = .established ∧
        f.acceptsPublicSupervision = .established) := by
  unfold art57AntiDopingAgency
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art57_anti_doping_agency_negated_iff (f : AntiDopingAgencyFacts) :
    art57AntiDopingAgency.expected f = .negated ↔
      (f.stateEstablishesAntiDopingAgency = .negated ∨
        f.agencyAndInspectorsConductInspectionsPerLegalProcedure = .negated ∨
        f.relevantUnitsAndPersonsCooperate = .negated ∨
        f.noInterferenceByAnyUnitOrIndividual = .negated ∨
        f.agencyDisclosesAntiDopingInformationPerLaw = .negated ∨
        f.acceptsPublicSupervision = .negated) := by
  unfold art57AntiDopingAgency
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art57_anti_doping_agency_edges :
    art57AntiDopingAgency.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art57AntiDopingAgency.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art57AntiDopingAgency.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art57AntiDopingAgency.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art57AntiDopingAgency.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art57AntiDopingAgency.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art57AntiDopingAgency.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art57AntiDopingAgency.expected ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision article and paragraph"]
theorem art57_supporting_provision :
    paragraph2Text.provision.article.base = 57 ∧
      paragraph2Text.provision.paragraph = "2" := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art57AntiDopingAgency.reading.source.provision.article.base,
        art57AntiDopingAgency.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(57, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.AntiDopingAgency
