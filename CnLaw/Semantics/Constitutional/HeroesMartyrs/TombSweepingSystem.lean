import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国英雄烈士保护法》第十二条：英雄烈士祭扫制度礼仪规范与遗属祭扫便利

现行《中华人民共和国英雄烈士保护法》（`cn_02_045`，2018-04-27 通过，2018-05-01 施行）第十二条：

国家建立健全英雄烈士祭扫制度和礼仪规范，引导公民庄严有序地开展祭扫活动。

县级以上人民政府有关部门应当为英雄烈士遗属祭扫提供便利。

本模块分款核验第12条：
- 第1款：建立健全祭扫制度和礼仪规范 ∧ 引导公民庄严有序祭扫 → 第1款要求成立。
- 第2款：县级以上人民政府有关部门为英雄烈士遗属祭扫提供便利 → 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.HeroesMartyrs.TombSweepingSystem

open CnLaw CnLaw.Organization

@[legal_model] structure TombSweepingSystemFacts where
  /-- 国家建立健全英雄烈士祭扫制度和礼仪规范。 -/
  establishesAndImprovesTombSweepingSystemAndEtiquetteNorms : FactStatus
  /-- 引导公民庄严有序地开展祭扫活动。 -/
  guidesCitizensToSweepSolemnlyAndOrderly : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art12TombSweepingSystem :
    LegalModel (TombSweepingSystemFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 12 "1"
       "国家建立健全英雄烈士祭扫制度和礼仪规范，引导公民庄严有序地开展祭扫活动。"
     methods := [.literal]
     conclusion := "建立健全祭扫制度和礼仪规范 ∧ 引导公民庄严有序祭扫的，第12条第1款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第12条第1款两要件：祭扫制度礼仪规范及引导公民庄严有序祭扫的认定由外部事实或有权解释核定。"
     externalFacts := ["国家是否建立健全英雄烈士祭扫制度和礼仪规范", "是否引导公民庄严有序地开展祭扫活动"] },
   fun f =>
     f.establishesAndImprovesTombSweepingSystemAndEtiquetteNorms.and
       f.guidesCitizensToSweepSolemnlyAndOrderly⟩

theorem art12_tomb_sweeping_system_iff (f : TombSweepingSystemFacts) :
    art12TombSweepingSystem.expected f = .established ↔
      (f.establishesAndImprovesTombSweepingSystemAndEtiquetteNorms = .established ∧
        f.guidesCitizensToSweepSolemnlyAndOrderly = .established) := by
  unfold art12TombSweepingSystem
  simp only [FactStatus.and_eq_established_iff]

theorem art12_tomb_sweeping_system_negated_iff (f : TombSweepingSystemFacts) :
    art12TombSweepingSystem.expected f = .negated ↔
      (f.establishesAndImprovesTombSweepingSystemAndEtiquetteNorms = .negated ∨
        f.guidesCitizensToSweepSolemnlyAndOrderly = .negated) := by
  unfold art12TombSweepingSystem
  simp only [FactStatus.and_eq_negated_iff]

theorem art12_tomb_sweeping_system_edges :
    art12TombSweepingSystem.expected ⟨.established, .established⟩ = .established ∧
    art12TombSweepingSystem.expected ⟨.negated, .established⟩ = .negated ∧
    art12TombSweepingSystem.expected ⟨.established, .negated⟩ = .negated ∧
    art12TombSweepingSystem.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure SurvivorConvenienceFacts where
  /-- 县级以上人民政府有关部门为英雄烈士遗属祭扫提供便利。 -/
  countyAndAboveDepartmentsFacilitateTombSweepingBySurvivors : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art12SurvivorConvenience :
    LegalModel (SurvivorConvenienceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 12 "2"
       "县级以上人民政府有关部门应当为英雄烈士遗属祭扫提供便利。"
     methods := [.literal]
     conclusion := "县级以上人民政府有关部门为英雄烈士遗属祭扫提供便利的，第12条第2款要求成立；否则不成立。"
     scopeNote := "只核第12条第2款：县级以上有关部门为遗属祭扫提供便利的认定由外部事实或有权解释核定。"
     externalFacts := ["县级以上人民政府有关部门是否为英雄烈士遗属祭扫提供便利"] },
   fun f => f.countyAndAboveDepartmentsFacilitateTombSweepingBySurvivors⟩

theorem art12_survivor_convenience_iff (f : SurvivorConvenienceFacts) :
    art12SurvivorConvenience.expected f = .established ↔
      f.countyAndAboveDepartmentsFacilitateTombSweepingBySurvivors = .established := by
  unfold art12SurvivorConvenience
  rfl

theorem art12_survivor_convenience_negated_iff (f : SurvivorConvenienceFacts) :
    art12SurvivorConvenience.expected f = .negated ↔
      f.countyAndAboveDepartmentsFacilitateTombSweepingBySurvivors = .negated := by
  unfold art12SurvivorConvenience
  rfl

theorem art12_survivor_convenience_edges :
    art12SurvivorConvenience.expected ⟨.established⟩ = .established ∧
    art12SurvivorConvenience.expected ⟨.negated⟩ = .negated ∧
    art12SurvivorConvenience.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art12TombSweepingSystem.reading.source.provision.article.base,
        art12TombSweepingSystem.reading.source.provision.paragraph),
     (art12SurvivorConvenience.reading.source.provision.article.base,
        art12SurvivorConvenience.reading.source.provision.paragraph)] =
      [(12, "1"), (12, "2")] := rfl

end CnLaw.Semantics.Constitutional.HeroesMartyrs.TombSweepingSystem
