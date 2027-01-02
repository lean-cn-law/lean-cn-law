import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第七条：部门单位密切协作与专业队伍建设

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第七条：

有关部门、单位在反电信网络诈骗工作中应当密切协作，实现跨行业、跨地域协同配合、快速联动，加强专业队伍建设，有效打击治理电信网络诈骗活动。

本模块核验第7条：有关部门、单位 ∧ 密切协作 ∧ 实现跨行业、跨地域协同配合、快速联动 ∧ 加强专业队伍建设 ∧ 有效打击治理电信网络诈骗活动 → 第7条要求成立。
“有关部门、单位”“密切协作”“跨行业、跨地域协同配合、快速联动”“专业队伍建设”“有效打击治理”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.Coordination

open CnLaw CnLaw.Organization

@[legal_model] structure CoordinationFacts where
  /-- 有关部门、单位。 -/
  isRelevantDepartmentOrUnit : FactStatus
  /-- 密切协作。 -/
  cooperatesClosely : FactStatus
  /-- 实现跨行业、跨地域协同配合、快速联动。 -/
  achievesCrossIndustryAndCrossRegionCoordination : FactStatus
  /-- 加强专业队伍建设。 -/
  strengthensProfessionalTeamBuilding : FactStatus
  /-- 有效打击治理电信网络诈骗活动。 -/
  effectivelyCombatsAndGovernsFraud : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7Coordination :
    LegalModel (CoordinationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 7 "1"
       "有关部门、单位在反电信网络诈骗工作中应当密切协作，实现跨行业、跨地域协同配合、快速联动，加强专业队伍建设，有效打击治理电信网络诈骗活动。"
     methods := [.literal]
     conclusion := "有关部门、单位 ∧ 密切协作 ∧ 实现跨行业、跨地域协同配合、快速联动 ∧ 加强专业队伍建设 ∧ 有效打击治理电信网络诈骗活动的，第7条要求成立；五要件之一不成立的不成立。"
     scopeNote := "只核第7条协作与队伍建设的五要件：“有关部门、单位”“密切协作”“跨行业、跨地域协同配合、快速联动”“专业队伍建设”“有效打击治理”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否有关部门、单位，是否密切协作，是否实现跨行业、跨地域协同配合、快速联动，是否加强专业队伍建设，是否有效打击治理电信网络诈骗活动。"] },
   fun f =>
     ((((f.isRelevantDepartmentOrUnit.and f.cooperatesClosely).and
        f.achievesCrossIndustryAndCrossRegionCoordination).and
       f.strengthensProfessionalTeamBuilding).and
      f.effectivelyCombatsAndGovernsFraud)⟩

theorem art7_coordination_iff (f : CoordinationFacts) :
    art7Coordination.expected f = .established ↔
      (f.isRelevantDepartmentOrUnit = .established ∧
        f.cooperatesClosely = .established ∧
        f.achievesCrossIndustryAndCrossRegionCoordination = .established ∧
        f.strengthensProfessionalTeamBuilding = .established ∧
        f.effectivelyCombatsAndGovernsFraud = .established) := by
  unfold art7Coordination
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art7_coordination_negated_iff (f : CoordinationFacts) :
    art7Coordination.expected f = .negated ↔
      (f.isRelevantDepartmentOrUnit = .negated ∨
        f.cooperatesClosely = .negated ∨
        f.achievesCrossIndustryAndCrossRegionCoordination = .negated ∨
        f.strengthensProfessionalTeamBuilding = .negated ∨
        f.effectivelyCombatsAndGovernsFraud = .negated) := by
  unfold art7Coordination
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art7_coordination_edges :
    art7Coordination.expected
      ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art7Coordination.expected
      ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art7Coordination.expected
      ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art7Coordination.expected
      ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art7Coordination.expected
      ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art7Coordination.expected
      ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art7Coordination.expected
      ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art7Coordination.reading.source.provision.article.base,
        art7Coordination.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(7, "1")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.Coordination
