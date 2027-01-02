import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第一百一十条：体育组织违法责任

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第一百一十条：

体育组织违反本法规定的，由相关部门责令改正，给予警告，对负有责任的领导人员和直接责任人员依法给予处分；可以限期停止活动，并可责令撤换直接负责的主管人员；情节严重的，予以撤销登记。

本模块核验第110条必为要件：体育组织违反本法规定 ∧ 由相关部门责令改正 ∧ 给予警告 ∧ 对负有责任的领导人员和直接责任人员依法给予处分 → 第110条要求成立。
“可以限期停止活动、责令撤换直接负责的主管人员”为裁量措施，“情节严重予以撤销登记”为情节加重后果，其适用认定不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SportsOrganizationLiability

open CnLaw CnLaw.Organization

@[legal_model] structure SportsOrganizationLiabilityFacts where
  /-- 体育组织违反本法规定。 -/
  sportsOrganizationViolatesLaw : FactStatus
  /-- 由相关部门责令改正。 -/
  orderedToCorrectByRelevantDepartment : FactStatus
  /-- 给予警告。 -/
  givenWarningByRelevantDepartment : FactStatus
  /-- 对负有责任的领导人员和直接责任人员依法给予处分。 -/
  responsibleLeadersAndDirectPersonnelSanctionedPerLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art110SportsOrganizationLiability :
    LegalModel (SportsOrganizationLiabilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 110 "1"
       "体育组织违反本法规定的，由相关部门责令改正，给予警告，对负有责任的领导人员和直接责任人员依法给予处分；可以限期停止活动，并可责令撤换直接负责的主管人员；情节严重的，予以撤销登记。"
     methods := [.literal]
     conclusion := "体育组织违反本法规定 ∧ 由相关部门责令改正 ∧ 给予警告 ∧ 对责任领导人员和直接责任人员依法给予处分的，第110条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第110条必为处罚要件；可以限期停止活动、责令撤换直接负责的主管人员及情节严重撤销登记的适用由外部事实或有权解释核定。"
     externalFacts := ["是否体育组织违反本法规定，是否由相关部门责令改正，是否给予警告，是否对负有责任的领导人员和直接责任人员依法给予处分；裁量措施与严重情节撤销登记的适用事实。"] },
   fun f =>
     ((f.sportsOrganizationViolatesLaw.and
        f.orderedToCorrectByRelevantDepartment).and
        f.givenWarningByRelevantDepartment).and
        f.responsibleLeadersAndDirectPersonnelSanctionedPerLaw⟩

theorem art110_sports_organization_liability_iff (f : SportsOrganizationLiabilityFacts) :
    art110SportsOrganizationLiability.expected f = .established ↔
      (f.sportsOrganizationViolatesLaw = .established ∧
        f.orderedToCorrectByRelevantDepartment = .established ∧
        f.givenWarningByRelevantDepartment = .established ∧
        f.responsibleLeadersAndDirectPersonnelSanctionedPerLaw = .established) := by
  unfold art110SportsOrganizationLiability
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art110_sports_organization_liability_negated_iff (f : SportsOrganizationLiabilityFacts) :
    art110SportsOrganizationLiability.expected f = .negated ↔
      (f.sportsOrganizationViolatesLaw = .negated ∨
        f.orderedToCorrectByRelevantDepartment = .negated ∨
        f.givenWarningByRelevantDepartment = .negated ∨
        f.responsibleLeadersAndDirectPersonnelSanctionedPerLaw = .negated) := by
  unfold art110SportsOrganizationLiability
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art110_sports_organization_liability_edges :
    art110SportsOrganizationLiability.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art110SportsOrganizationLiability.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art110SportsOrganizationLiability.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art110SportsOrganizationLiability.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art110SportsOrganizationLiability.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art110SportsOrganizationLiability.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art110SportsOrganizationLiability.reading.source.provision.article.base,
        art110SportsOrganizationLiability.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(110, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SportsOrganizationLiability
