import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国英雄烈士保护法》第十四条：英雄烈士国外安葬的祭扫与遗骸遗物史料收集合作

现行《中华人民共和国英雄烈士保护法》（`cn_02_045`，2018-04-27 通过，2018-05-01 施行）第十四条：

英雄烈士在国外安葬的，中华人民共和国驻该国外交、领事代表机构应当结合驻在国实际情况组织开展祭扫活动。

国家通过与有关国家的合作，查找、收集英雄烈士遗骸、遗物和史料，加强对位于国外的英雄烈士纪念设施的修缮保护工作。

本模块分款核验第14条：
- 第1款：英雄烈士在国外安葬 → 驻该国外交领事代表机构结合驻在国实际情况组织开展祭扫活动（条件式）。
- 第2款：国家通过有关国家合作查找收集遗骸遗物史料 ∧ 加强国外纪念设施修缮保护 → 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.HeroesMartyrs.OverseasBurialAndCooperation

open CnLaw CnLaw.Organization

@[legal_model] structure OverseasTombSweepingFacts where
  /-- 英雄烈士在国外安葬。 -/
  heroesAndMartyrsBuriedAbroad : FactStatus
  /-- 中华人民共和国驻该国外交、领事代表机构结合驻在国实际情况组织开展祭扫活动。 -/
  missionsOrganizeTombSweepingPerLocalActualConditions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14OverseasTombSweeping :
    LegalModel (OverseasTombSweepingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 14 "1"
       "英雄烈士在国外安葬的，中华人民共和国驻该国外交、领事代表机构应当结合驻在国实际情况组织开展祭扫活动。"
     methods := [.literal]
     conclusion := "英雄烈士不在国外安葬 ∨ 驻该国外交领事代表机构结合驻在国实际情况组织开展祭扫活动的，第14条第1款要求成立；在国外安葬而未组织的不成立。"
     scopeNote := "只核第14条第1款条件式：国外安葬及驻外机构结合实际情况组织祭扫的认定由外部事实或有权解释核定。"
     externalFacts := ["英雄烈士是否在国外安葬", "中华人民共和国驻该国外交、领事代表机构是否结合驻在国实际情况组织开展祭扫活动"] },
   fun f =>
     f.heroesAndMartyrsBuriedAbroad.not.or
       f.missionsOrganizeTombSweepingPerLocalActualConditions⟩

theorem art14_overseas_tomb_sweeping_iff (f : OverseasTombSweepingFacts) :
    art14OverseasTombSweeping.expected f = .established ↔
      (f.heroesAndMartyrsBuriedAbroad = .negated ∨
        f.missionsOrganizeTombSweepingPerLocalActualConditions = .established) := by
  unfold art14OverseasTombSweeping
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art14_overseas_tomb_sweeping_negated_iff (f : OverseasTombSweepingFacts) :
    art14OverseasTombSweeping.expected f = .negated ↔
      (f.heroesAndMartyrsBuriedAbroad = .established ∧
        f.missionsOrganizeTombSweepingPerLocalActualConditions = .negated) := by
  unfold art14OverseasTombSweeping
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art14_overseas_tomb_sweeping_edges :
    art14OverseasTombSweeping.expected ⟨.negated, .negated⟩ = .established ∧
    art14OverseasTombSweeping.expected ⟨.established, .established⟩ = .established ∧
    art14OverseasTombSweeping.expected ⟨.established, .negated⟩ = .negated ∧
    art14OverseasTombSweeping.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure OverseasCooperationFacts where
  /-- 国家通过与有关国家的合作，查找、收集英雄烈士遗骸、遗物和史料。 -/
  stateThroughCooperationSearchesAndCollectsRemainsRelicsAndHistoricalMaterials : FactStatus
  /-- 加强对位于国外的英雄烈士纪念设施的修缮保护工作。 -/
  strengthensRepairAndProtectionOfOverseasMemorialFacilities : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14OverseasCooperation :
    LegalModel (OverseasCooperationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 14 "2"
       "国家通过与有关国家的合作，查找、收集英雄烈士遗骸、遗物和史料，加强对位于国外的英雄烈士纪念设施的修缮保护工作。"
     methods := [.literal]
     conclusion := "国家通过合作查找收集遗骸遗物史料 ∧ 加强国外纪念设施修缮保护的，第14条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第14条第2款两要件：通过合作查找收集遗骸遗物史料及加强国外纪念设施修缮保护的认定由外部事实或有权解释核定。"
     externalFacts := ["国家是否通过与有关国家的合作查找、收集英雄烈士遗骸、遗物和史料", "是否加强对位于国外的英雄烈士纪念设施的修缮保护工作"] },
   fun f =>
     f.stateThroughCooperationSearchesAndCollectsRemainsRelicsAndHistoricalMaterials.and
       f.strengthensRepairAndProtectionOfOverseasMemorialFacilities⟩

theorem art14_overseas_cooperation_iff (f : OverseasCooperationFacts) :
    art14OverseasCooperation.expected f = .established ↔
      (f.stateThroughCooperationSearchesAndCollectsRemainsRelicsAndHistoricalMaterials = .established ∧
        f.strengthensRepairAndProtectionOfOverseasMemorialFacilities = .established) := by
  unfold art14OverseasCooperation
  simp only [FactStatus.and_eq_established_iff]

theorem art14_overseas_cooperation_negated_iff (f : OverseasCooperationFacts) :
    art14OverseasCooperation.expected f = .negated ↔
      (f.stateThroughCooperationSearchesAndCollectsRemainsRelicsAndHistoricalMaterials = .negated ∨
        f.strengthensRepairAndProtectionOfOverseasMemorialFacilities = .negated) := by
  unfold art14OverseasCooperation
  simp only [FactStatus.and_eq_negated_iff]

theorem art14_overseas_cooperation_edges :
    art14OverseasCooperation.expected ⟨.established, .established⟩ = .established ∧
    art14OverseasCooperation.expected ⟨.negated, .established⟩ = .negated ∧
    art14OverseasCooperation.expected ⟨.established, .negated⟩ = .negated ∧
    art14OverseasCooperation.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art14OverseasTombSweeping.reading.source.provision.article.base,
        art14OverseasTombSweeping.reading.source.provision.paragraph),
     (art14OverseasCooperation.reading.source.provision.article.base,
        art14OverseasCooperation.reading.source.provision.paragraph)] =
      [(14, "1"), (14, "2")] := rfl

end CnLaw.Semantics.Constitutional.HeroesMartyrs.OverseasBurialAndCooperation
