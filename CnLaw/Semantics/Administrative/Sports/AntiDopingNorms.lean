import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第五十五条：国务院体育行政部门制定反兴奋剂规范

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第五十五条：

国务院体育行政部门负责制定反兴奋剂规范。

本模块核验第55条：国务院体育行政部门 ∧ 负责制定反兴奋剂规范 → 第55条要求成立。
规范内容的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.AntiDopingNorms

open CnLaw CnLaw.Organization

@[legal_model] structure AntiDopingNormsFacts where
  /-- 国务院体育行政部门。 -/
  isStateCouncilSportsDepartment : FactStatus
  /-- 负责制定反兴奋剂规范。 -/
  responsibleForFormulatingAntiDopingNorms : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art55AntiDopingNorms :
    LegalModel (AntiDopingNormsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 55 "1"
       "国务院体育行政部门负责制定反兴奋剂规范。"
     methods := [.literal]
     conclusion := "国务院体育行政部门 ∧ 负责制定反兴奋剂规范的，第55条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第55条两要件：部门身份与制定反兴奋剂规范的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国务院体育行政部门，是否负责制定反兴奋剂规范。"] },
   fun f =>
     f.isStateCouncilSportsDepartment.and
       f.responsibleForFormulatingAntiDopingNorms⟩

theorem art55_anti_doping_norms_iff (f : AntiDopingNormsFacts) :
    art55AntiDopingNorms.expected f = .established ↔
      (f.isStateCouncilSportsDepartment = .established ∧
        f.responsibleForFormulatingAntiDopingNorms = .established) := by
  unfold art55AntiDopingNorms
  simp only [FactStatus.and_eq_established_iff]

theorem art55_anti_doping_norms_negated_iff (f : AntiDopingNormsFacts) :
    art55AntiDopingNorms.expected f = .negated ↔
      (f.isStateCouncilSportsDepartment = .negated ∨
        f.responsibleForFormulatingAntiDopingNorms = .negated) := by
  unfold art55AntiDopingNorms
  simp only [FactStatus.and_eq_negated_iff]

theorem art55_anti_doping_norms_edges :
    art55AntiDopingNorms.expected ⟨.established, .established⟩ = .established ∧
    art55AntiDopingNorms.expected ⟨.negated, .established⟩ = .negated ∧
    art55AntiDopingNorms.expected ⟨.established, .negated⟩ = .negated ∧
    art55AntiDopingNorms.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art55AntiDopingNorms.reading.source.provision.article.base,
        art55AntiDopingNorms.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(55, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.AntiDopingNorms
