import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第九十三条：体育仲裁委员会的设立、组成与仲裁员名册

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第九十三条：

国务院体育行政部门依照本法组织设立体育仲裁委员会，制定体育仲裁规则。

体育仲裁委员会由体育行政部门代表、体育社会组织代表、运动员代表、教练员代表、裁判员代表以及体育、法律专家组成，其组成人数应当是单数。

体育仲裁委员会应当设仲裁员名册。仲裁员具体条件由体育仲裁规则规定。

本模块核验第93条：国务院体育行政部门依照本法组织设立体育仲裁委员会 ∧ 制定体育仲裁规则 ∧ 委员会由体育行政部门代表、体育社会组织代表、运动员代表、教练员代表、裁判员代表以及体育、法律专家组成 ∧ 组成人数为单数 ∧ 设仲裁员名册 ∧ 仲裁员具体条件由体育仲裁规则规定 → 第93条要求成立。
委员会组成、人数单数与仲裁员条件认定的，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.ArbitrationCommission

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 93, "1"⟩
  quotation := "国务院体育行政部门依照本法组织设立体育仲裁委员会，制定体育仲裁规则。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 93, "2"⟩
  quotation := "体育仲裁委员会由体育行政部门代表、体育社会组织代表、运动员代表、教练员代表、裁判员代表以及体育、法律专家组成，其组成人数应当是单数。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 93, "3"⟩
  quotation := "体育仲裁委员会应当设仲裁员名册。仲裁员具体条件由体育仲裁规则规定。"

@[legal_model] structure ArbitrationCommissionFacts where
  /-- 国务院体育行政部门依照本法组织设立体育仲裁委员会。 -/
  stateCouncilSportsDeptEstablishesCommission : FactStatus
  /-- 制定体育仲裁规则。 -/
  formulatesSportsArbitrationRules : FactStatus
  /-- 委员会由六方代表及体育、法律专家组成。 -/
  commissionComposedOfDesignatedRepresentativesAndExperts : FactStatus
  /-- 其组成人数应当是单数。 -/
  compositionNumberIsOdd : FactStatus
  /-- 体育仲裁委员会应当设仲裁员名册。 -/
  commissionMaintainsPanelOfArbitrators : FactStatus
  /-- 仲裁员具体条件由体育仲裁规则规定。 -/
  arbitratorQualificationsPrescribedByRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art93ArbitrationCommission :
    LegalModel (ArbitrationCommissionFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定体育仲裁委员会由六方代表及体育、法律专家组成，组成人数应当为单数。"⟩,
       ⟨paragraph3Text, .relatedProvision, "第三款规定体育仲裁委员会设仲裁员名册，仲裁员具体条件由体育仲裁规则规定。"⟩]
     conclusion := "国务院体育行政部门组织设立体育仲裁委员会 ∧ 制定体育仲裁规则 ∧ 委员会由指定代表及专家组成 ∧ 组成人数为单数 ∧ 设仲裁员名册 ∧ 仲裁员条件由规则规定的，第93条要求成立；六要件之一不成立的不成立。"
     scopeNote := "只核第93条六要件：设立、规则制定、委员会组成、人数单数、名册与仲裁员条件的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国务院体育行政部门依照本法组织设立体育仲裁委员会，是否制定体育仲裁规则，是否由体育行政部门代表、体育社会组织代表、运动员代表、教练员代表、裁判员代表以及体育、法律专家组成，组成人数是否为单数，是否设仲裁员名册，仲裁员具体条件是否由体育仲裁规则规定。"] },
   fun f =>
     (((((f.stateCouncilSportsDeptEstablishesCommission.and
        f.formulatesSportsArbitrationRules).and
        f.commissionComposedOfDesignatedRepresentativesAndExperts).and
        f.compositionNumberIsOdd).and
        f.commissionMaintainsPanelOfArbitrators).and
        f.arbitratorQualificationsPrescribedByRules)⟩

theorem art93_arbitration_commission_iff (f : ArbitrationCommissionFacts) :
    art93ArbitrationCommission.expected f = .established ↔
      (f.stateCouncilSportsDeptEstablishesCommission = .established ∧
        f.formulatesSportsArbitrationRules = .established ∧
        f.commissionComposedOfDesignatedRepresentativesAndExperts = .established ∧
        f.compositionNumberIsOdd = .established ∧
        f.commissionMaintainsPanelOfArbitrators = .established ∧
        f.arbitratorQualificationsPrescribedByRules = .established) := by
  unfold art93ArbitrationCommission
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art93_arbitration_commission_negated_iff (f : ArbitrationCommissionFacts) :
    art93ArbitrationCommission.expected f = .negated ↔
      (f.stateCouncilSportsDeptEstablishesCommission = .negated ∨
        f.formulatesSportsArbitrationRules = .negated ∨
        f.commissionComposedOfDesignatedRepresentativesAndExperts = .negated ∨
        f.compositionNumberIsOdd = .negated ∨
        f.commissionMaintainsPanelOfArbitrators = .negated ∨
        f.arbitratorQualificationsPrescribedByRules = .negated) := by
  unfold art93ArbitrationCommission
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art93_arbitration_commission_edges :
    art93ArbitrationCommission.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art93ArbitrationCommission.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art93ArbitrationCommission.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art93ArbitrationCommission.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art93ArbitrationCommission.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art93ArbitrationCommission.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art93ArbitrationCommission.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art93ArbitrationCommission.expected ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision articles and paragraphs"]
theorem art93_supporting_provisions :
    (paragraph2Text.provision.article.base = 93 ∧ paragraph2Text.provision.paragraph = "2") ∧
    (paragraph3Text.provision.article.base = 93 ∧ paragraph3Text.provision.paragraph = "3") := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art93ArbitrationCommission.reading.source.provision.article.base,
        art93ArbitrationCommission.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(93, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.ArbitrationCommission
