import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第九十一条：体育仲裁制度

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第九十一条：

国家建立体育仲裁制度，及时、公正解决体育纠纷，保护当事人的合法权益。

体育仲裁依法独立进行，不受行政机关、社会组织和个人的干涉。

本模块核验第91条：国家建立体育仲裁制度 ∧ 及时、公正解决体育纠纷 ∧ 保护当事人合法权益 ∧ 体育仲裁依法独立进行 ∧ 不受行政机关、社会组织和个人的干涉 → 第91条要求成立。
各项要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SportsArbitration

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 91, "1"⟩
  quotation := "国家建立体育仲裁制度，及时、公正解决体育纠纷，保护当事人的合法权益。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 91, "2"⟩
  quotation := "体育仲裁依法独立进行，不受行政机关、社会组织和个人的干涉。"

@[legal_model] structure SportsArbitrationFacts where
  /-- 国家建立体育仲裁制度。 -/
  stateEstablishesSportsArbitrationSystem : FactStatus
  /-- 及时、公正解决体育纠纷。 -/
  resolvesSportsDisputesTimelyAndFairly : FactStatus
  /-- 保护当事人的合法权益。 -/
  protectsPartiesLawfulRightsAndInterests : FactStatus
  /-- 体育仲裁依法独立进行。 -/
  arbitrationConductedIndependentlyPerLaw : FactStatus
  /-- 不受行政机关、社会组织和个人的干涉。 -/
  freeFromInterferenceByAdministrativeBodiesSocialOrganizationsAndIndividuals : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art91SportsArbitration :
    LegalModel (SportsArbitrationFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定体育仲裁依法独立进行，不受行政机关、社会组织和个人的干涉。"⟩]
     conclusion := "建立体育仲裁制度 ∧ 及时公正解决体育纠纷 ∧ 保护当事人合法权益 ∧ 体育仲裁依法独立进行 ∧ 不受行政机关、社会组织和个人的干涉的，第91条要求成立；五要件之一不成立的不成立。"
     scopeNote := "只核第91条五要件：仲裁制度、纠纷解决、权益保护与仲裁独立性的认定由外部事实或有权解释核定；“不受干涉”作为无干涉的事实入参。"
     externalFacts := ["是否国家建立体育仲裁制度，是否及时、公正解决体育纠纷，是否保护当事人合法权益，是否体育仲裁依法独立进行，是否不受行政机关、社会组织和个人的干涉。"] },
   fun f =>
     (((f.stateEstablishesSportsArbitrationSystem.and
        f.resolvesSportsDisputesTimelyAndFairly).and
        f.protectsPartiesLawfulRightsAndInterests).and
        f.arbitrationConductedIndependentlyPerLaw).and
        f.freeFromInterferenceByAdministrativeBodiesSocialOrganizationsAndIndividuals⟩

theorem art91_sports_arbitration_iff (f : SportsArbitrationFacts) :
    art91SportsArbitration.expected f = .established ↔
      (f.stateEstablishesSportsArbitrationSystem = .established ∧
        f.resolvesSportsDisputesTimelyAndFairly = .established ∧
        f.protectsPartiesLawfulRightsAndInterests = .established ∧
        f.arbitrationConductedIndependentlyPerLaw = .established ∧
        f.freeFromInterferenceByAdministrativeBodiesSocialOrganizationsAndIndividuals = .established) := by
  unfold art91SportsArbitration
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art91_sports_arbitration_negated_iff (f : SportsArbitrationFacts) :
    art91SportsArbitration.expected f = .negated ↔
      (f.stateEstablishesSportsArbitrationSystem = .negated ∨
        f.resolvesSportsDisputesTimelyAndFairly = .negated ∨
        f.protectsPartiesLawfulRightsAndInterests = .negated ∨
        f.arbitrationConductedIndependentlyPerLaw = .negated ∨
        f.freeFromInterferenceByAdministrativeBodiesSocialOrganizationsAndIndividuals = .negated) := by
  unfold art91SportsArbitration
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art91_sports_arbitration_edges :
    art91SportsArbitration.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art91SportsArbitration.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art91SportsArbitration.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art91SportsArbitration.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art91SportsArbitration.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art91SportsArbitration.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art91SportsArbitration.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision article and paragraph"]
theorem art91_supporting_provision :
    paragraph2Text.provision.article.base = 91 ∧
      paragraph2Text.provision.paragraph = "2" := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art91SportsArbitration.reading.source.provision.article.base,
        art91SportsArbitration.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(91, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SportsArbitration
