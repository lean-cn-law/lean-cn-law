import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第一百零九条：国家机关及其工作人员违法责任

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第一百零九条：

国家机关及其工作人员违反本法规定，有下列行为之一的，由其所在单位、主管部门或者上级机关责令改正；对负有责任的领导人员和直接责任人员依法给予处分：
（一）对违法行为不依法查处的；
（二）侵占、挪用、截留、克扣、私分体育资金的；
（三）在组织体育赛事活动时，有违反体育道德和体育赛事规则，弄虚作假、营私舞弊等行为的；
（四）其他不依法履行职责的行为。

本模块核验第109条：国家机关及其工作人员违反本法规定 ∧ 有第109条列举行为之一 ∧ 由所在单位、主管部门或者上级机关责令改正 ∧ 对负有责任的领导人员和直接责任人员依法给予处分 → 第109条要求成立。
各项行为的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.StateOrganStaffLiability

open CnLaw CnLaw.Organization

@[legal_model] structure StateOrganStaffLiabilityFacts where
  /-- 国家机关及其工作人员违反本法规定。 -/
  actorIsStateOrganOrStaffViolatingLaw : FactStatus
  /-- 有第109条列举的四项行为之一。 -/
  hasOneOfArticle109ListedBehaviors : FactStatus
  /-- 由其所在单位、主管部门或者上级机关责令改正。 -/
  orderedToCorrectByUnitCompetentDeptOrSuperior : FactStatus
  /-- 对负有责任的领导人员和直接责任人员依法给予处分。 -/
  responsibleLeadersAndDirectPersonnelSanctionedPerLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art109StateOrganStaffLiability :
    LegalModel (StateOrganStaffLiabilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 109 "1"
       "国家机关及其工作人员违反本法规定，有下列行为之一的，由其所在单位、主管部门或者上级机关责令改正；对负有责任的领导人员和直接责任人员依法给予处分：\n（一）对违法行为不依法查处的；\n（二）侵占、挪用、截留、克扣、私分体育资金的；\n（三）在组织体育赛事活动时，有违反体育道德和体育赛事规则，弄虚作假、营私舞弊等行为的；\n（四）其他不依法履行职责的行为。"
     methods := [.literal]
     conclusion := "国家机关及其工作人员违反本法规定 ∧ 有第109条列举行为之一 ∧ 由所在单位、主管部门或上级机关责令改正 ∧ 对责任领导人员和直接责任人员依法给予处分的，第109条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第109条四要件：四项列举行为作为“之一”整体核定，行为具体认定与处分种类由外部事实或有权解释核定。"
     externalFacts := ["是否国家机关及其工作人员违反本法规定，是否有第109条（一）至（四）项列举行为之一，是否由其所在单位、主管部门或者上级机关责令改正，是否对负有责任的领导人员和直接责任人员依法给予处分。"] },
   fun f =>
     ((f.actorIsStateOrganOrStaffViolatingLaw.and
        f.hasOneOfArticle109ListedBehaviors).and
        f.orderedToCorrectByUnitCompetentDeptOrSuperior).and
        f.responsibleLeadersAndDirectPersonnelSanctionedPerLaw⟩

theorem art109_state_organ_staff_liability_iff (f : StateOrganStaffLiabilityFacts) :
    art109StateOrganStaffLiability.expected f = .established ↔
      (f.actorIsStateOrganOrStaffViolatingLaw = .established ∧
        f.hasOneOfArticle109ListedBehaviors = .established ∧
        f.orderedToCorrectByUnitCompetentDeptOrSuperior = .established ∧
        f.responsibleLeadersAndDirectPersonnelSanctionedPerLaw = .established) := by
  unfold art109StateOrganStaffLiability
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art109_state_organ_staff_liability_negated_iff (f : StateOrganStaffLiabilityFacts) :
    art109StateOrganStaffLiability.expected f = .negated ↔
      (f.actorIsStateOrganOrStaffViolatingLaw = .negated ∨
        f.hasOneOfArticle109ListedBehaviors = .negated ∨
        f.orderedToCorrectByUnitCompetentDeptOrSuperior = .negated ∨
        f.responsibleLeadersAndDirectPersonnelSanctionedPerLaw = .negated) := by
  unfold art109StateOrganStaffLiability
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art109_state_organ_staff_liability_edges :
    art109StateOrganStaffLiability.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art109StateOrganStaffLiability.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art109StateOrganStaffLiability.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art109StateOrganStaffLiability.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art109StateOrganStaffLiability.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art109StateOrganStaffLiability.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art109StateOrganStaffLiability.reading.source.provision.article.base,
        art109StateOrganStaffLiability.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(109, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.StateOrganStaffLiability
