import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 体育法第32、33条 学校体育场地、学生保险机制与风险防控
2022-06-24 修订，2023-01-01 施行。2026-12-30 核对国家体育总局公布的法律全文及主席令第一一四号。
https://www.sport.gov.cn/n10503/c24405484/content.html
https://www.12371.cn/2022/06/24/ARTI1656076255262887.shtml

固定同一学校和检查期间。设施更新、场地使用按同一所查事项判断，安全管理和风险防控逐主体核实。
-/

namespace CnLaw.Semantics.Administrative.Sports.SchoolSafety
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive SportsRule where
  | provision
  | use
  | insurance
  | safety
  deriving Repr, DecidableEq

@[legal_model] def provisionClause : LegalModel (List SportsRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ (ArticleId.ordinary 32) "1"
       "学校应当按照国家有关标准配置体育场地、设施和器材，并定期进行检查、维护，适时予以更新。"
     methods := [.literal]
     conclusion := "学校须按国家有关标准配置体育场地、设施和器材，定期检查和维护，适时更新。"
     scopeNote := "定期与适时分别核实，不自行设定统一天数。" },
    [.provision]⟩

@[legal_model] def provisionMapping : LegalModel.EnumerationMapping provisionClause :=
  provisionClause.mapSingleExplicit
    "学校应当按照国家有关标准配置体育场地、设施和器材，并定期进行检查、维护，适时予以更新" [.provision]

@[norm_projection] def provisionProjection :
    LegalModel.EnumerationProjection provisionClause :=
  provisionMapping.statement .duty "学校"
    (decode := provisionMapping.decodeExact
      "按照国家有关标准配置体育场地、设施和器材，并定期进行检查、维护，适时予以更新"
      "学校应当按照国家有关标准配置体育场地、设施和器材，并定期进行检查、维护，适时予以更新")
    (proceduralTiming := some "定期")
    (wrongActors := ["家长"])

@[legal_model] def useClause : LegalModel (List SportsRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ (ArticleId.ordinary 32) "2"
       "学校体育场地必须保障体育活动需要，不得随意占用或者挪作他用。"
     methods := [.literal]
     conclusion := "学校体育场地须保障体育活动需要，不得随意占用或者挪作他用。"
     scopeNote := "不以场地配置合标替代实际用途核查。" },
    [.use]⟩

@[legal_model] def useMapping : LegalModel.EnumerationMapping useClause :=
  useClause.mapSingleExplicit
    "学校体育场地必须保障体育活动需要，不得随意占用或者挪作他用" [.use]

@[norm_projection] def useProjection :
    LegalModel.EnumerationProjection useClause :=
  useMapping.statement .duty "学校"
    (decode := useMapping.decodeExact
      "保障体育场地用于体育活动需要，不得随意占用或者挪作他用"
      "学校体育场地必须保障体育活动需要，不得随意占用或者挪作他用")
    (wrongActors := ["保险机构"])

@[legal_model] def insuranceClause : LegalModel (List SportsRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ (ArticleId.ordinary 33) "1"
       "国家建立健全学生体育活动意外伤害保险机制。"
     methods := [.literal]
     conclusion := "由国家建立健全学生体育活动意外伤害保险机制。"
     scopeNote := "不从单张保单推定整个机制的状态。" },
    [.insurance]⟩

@[legal_model] def insuranceMapping : LegalModel.EnumerationMapping insuranceClause :=
  insuranceClause.mapSingleExplicit
    "国家建立健全学生体育活动意外伤害保险机制" [.insurance]

@[norm_projection] def insuranceProjection :
    LegalModel.EnumerationProjection insuranceClause :=
  insuranceMapping.statement .duty "国家"
    (decode := insuranceMapping.decodeExact
      "建立健全学生体育活动意外伤害保险机制"
      "国家建立健全学生体育活动意外伤害保险机制")
    (wrongActors := ["学校"])

@[legal_model] def safetyClause : LegalModel (List SportsRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ (ArticleId.ordinary 33) "2"
       "教育行政部门和学校应当做好学校体育活动安全管理和运动伤害风险防控。"
     methods := [.literal]
     conclusion := "教育行政部门和学校均应做好学校体育活动安全管理和运动伤害风险防控。"
     scopeNote := "不从伤害结果直接倒推失职或侵权责任。" },
    [.safety]⟩

@[legal_model] def safetyMapping : LegalModel.EnumerationMapping safetyClause :=
  safetyClause.mapSingleExplicit
    "教育行政部门和学校应当做好学校体育活动安全管理和运动伤害风险防控" [.safety]

@[norm_projection] def safetyProjection :
    LegalModel.EnumerationProjection safetyClause :=
  safetyMapping.statement .duty "教育行政部门和学校"
    (decode := safetyMapping.decodeExact
      "做好学校体育活动安全管理和运动伤害风险防控"
      "教育行政部门和学校应当做好学校体育活动安全管理和运动伤害风险防控")
    (wrongActors := ["保险机构"])

example :
    [provisionClause.expected, useClause.expected, insuranceClause.expected,
     safetyClause.expected].flatten =
     [.provision, .use, .insurance, .safety] := rfl

/-! ## 第32条第1款 配置、日常管理、适时更新 -/

@[legal_model] structure Provision where
  groundsMeetStandards : FactStatus
  facilitiesMeetStandards : FactStatus
  equipmentMeetsStandards : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def provisionGap : LegalModel (FactStatus → Provision → FactStatus) :=
  ⟨{ source := provisionClause.reading.source
     methods := [.literal]
     conclusion := "学校体育场地、设施或器材有一类未按国家有关标准配置，存在配置缺口。"
     scopeNote := "各类配置按适用的国家标准另行核对，不从产品合格证推定配置充分。"
     externalFacts := ["是否为学校，场地、设施、器材配置各自是否符合国家有关标准。"] },
    fun school p => school.and
      (p.groundsMeetStandards.and (p.facilitiesMeetStandards.and p.equipmentMeetsStandards)).not⟩

theorem provision_gap_iff (s : FactStatus) (p : Provision) :
    (provisionGap.expected s p = .established ↔ s = .established ∧
      (p.groundsMeetStandards = .negated ∨ p.facilitiesMeetStandards = .negated ∨
       p.equipmentMeetsStandards = .negated)) ∧
    (provisionGap.expected s p = .negated ↔ s = .negated ∨
      (p.groundsMeetStandards = .established ∧ p.facilitiesMeetStandards = .established ∧
       p.equipmentMeetsStandards = .established)) := by
  simp only [provisionGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] def upkeepGap : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := provisionClause.reading.source
     methods := [.literal]
     conclusion := "学校未定期检查或未定期维护，均有日常管理缺口。"
     scopeNote := "针对同一场地、设施或器材的同一期间。一次验收不直接证明已经定期检查维护。"
     externalFacts := ["学校身份、是否已定期检查、是否已定期维护。"] },
    fun school inspected maintained => school.and (inspected.and maintained).not⟩

theorem upkeep_gap_iff (s i m : FactStatus) :
    (upkeepGap.expected s i m = .established ↔
      s = .established ∧ (i = .negated ∨ m = .negated)) ∧
    (upkeepGap.expected s i m = .negated ↔
      s = .negated ∨ (i = .established ∧ m = .established)) := by
  simp only [upkeepGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] structure Renewal where
  timeToRenew : FactStatus
  renewedInTime : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def renewalGap : LegalModel (FactStatus → Renewal → FactStatus) :=
  ⟨{ source := provisionClause.reading.source
     methods := [.literal]
     conclusion := "已到适宜更新的时点而学校未适时更新，存在更新缺口。"
     scopeNote := "更新必要性及时机按所查项目另行认定。晚于适当时点更新不等于适时更新。"
     externalFacts := ["学校身份、是否已届应更新时点、是否在适当时点完成更新。"] },
    fun school r => school.and (r.timeToRenew.and r.renewedInTime.not)⟩

theorem renewal_gap_iff (s : FactStatus) (r : Renewal) :
    (renewalGap.expected s r = .established ↔ s = .established ∧
      r.timeToRenew = .established ∧ r.renewedInTime = .negated) ∧
    (renewalGap.expected s r = .negated ↔ s = .negated ∨
      r.timeToRenew = .negated ∨ r.renewedInTime = .established) := by
  simp only [renewalGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem renewal_boundary :
    renewalGap.expected .established ⟨.negated, .negated⟩ = .negated ∧
    renewalGap.expected .established ⟨.undetermined, .negated⟩ = .undetermined ∧
    renewalGap.expected .established ⟨.established, .negated⟩ = .established ∧
    renewalGap.expected .established ⟨.established, .undetermined⟩ = .undetermined := by decide

theorem compliant_setup_only :
    provisionGap.expected .established ⟨.established, .established, .established⟩ = .negated ∧
    upkeepGap.expected .established .established .negated = .established ∧
    upkeepGap.expected .established .negated .established = .established ∧
    renewalGap.expected .established ⟨.undetermined, .negated⟩ = .undetermined := by decide

/-! ## 第32条第2款 体育活动需要与用途限制 -/

@[legal_model] structure GroundUse where
  schoolSportsGround : FactStatus
  needsMet : FactStatus
  arbitraryOccupation : FactStatus
  diversion : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def useGap : LegalModel (GroundUse → FactStatus) :=
  ⟨{ source := useClause.reading.source
     methods := [.literal]
     conclusion := "学校体育场地未保障体育活动需要、被随意占用或被挪作他用，任一情形均可形成缺口。"
     scopeNote := "只查学校体育场地。随意占用、挪作他用须结合具体用途另行认定，不把对公众开放本身当作挪用。"
     externalFacts := ["是否为学校体育场地、是否保障体育活动需要、是否构成随意占用、是否构成本款所指挪作他用。"] },
    fun u => u.schoolSportsGround.and
      (u.needsMet.not.or (u.arbitraryOccupation.or u.diversion))⟩

theorem use_gap_iff (u : GroundUse) :
    useGap.expected u = .established ↔ u.schoolSportsGround = .established ∧
      (u.needsMet = .negated ∨ u.arbitraryOccupation = .established ∨
       u.diversion = .established) := by
  simp only [useGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem use_gap_excluded (u : GroundUse) :
    useGap.expected u = .negated ↔ u.schoolSportsGround = .negated ∨
      (u.needsMet = .established ∧ u.arbitraryOccupation = .negated ∧
       u.diversion = .negated) := by
  simp only [useGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem use_is_independent :
    useGap.expected ⟨.established, .established, .established, .negated⟩ = .established ∧
    useGap.expected ⟨.established, .established, .negated, .established⟩ = .established ∧
    useGap.expected ⟨.established, .negated, .negated, .negated⟩ = .established ∧
    useGap.expected ⟨.established, .established, .negated, .undetermined⟩ = .undetermined ∧
    useGap.expected ⟨.negated, .negated, .established, .established⟩ = .negated := by decide

/-! ## 第33条 国家保险机制与教育行政部门、学校的防控责任 -/

@[legal_model] def mechanismGap : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := insuranceClause.reading.source
     methods := [.literal]
     conclusion := "国家未建立或未健全学生体育活动意外伤害保险机制，存在相应制度缺口。"
     scopeNote := "主体固定为国家。个案投保、保费承担和赔付不在本判断内。"
     externalFacts := ["学生体育活动意外伤害保险机制是否已经建立、是否健全。"] },
    fun inPlace sound => (inPlace.and sound).not⟩

theorem mechanism_gap_iff (i s : FactStatus) :
    (mechanismGap.expected i s = .established ↔ i = .negated ∨ s = .negated) ∧
    (mechanismGap.expected i s = .negated ↔ i = .established ∧ s = .established) := by
  simp only [mechanismGap, FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff, iff_self, and_self]

@[legal_model] structure SafetyReview where
  educationAuthority : FactStatus
  school : FactStatus
  schoolSport : FactStatus
  safetyManaged : FactStatus
  injuryRiskControlled : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def preventionGap : LegalModel (SafetyReview → FactStatus) :=
  ⟨{ source := safetyClause.reading.source
     methods := [.literal]
     conclusion := "对学校体育活动，教育行政部门或学校未做好安全管理或运动伤害风险防控，有相应缺口。"
     scopeNote := "分别核实同一主体职责范围内两方面的工作。没有发生事故不证明已经防控。"
     externalFacts := ["是否为教育行政部门、是否为学校、是否属学校体育活动、安全管理和运动伤害风险防控各自落实情况。"] },
    fun s => ((s.educationAuthority.or s.school).and s.schoolSport).and
      (s.safetyManaged.and s.injuryRiskControlled).not⟩

theorem prevention_gap_iff (s : SafetyReview) :
    preventionGap.expected s = .established ↔
      ((s.educationAuthority = .established ∨ s.school = .established) ∧
        s.schoolSport = .established) ∧
      (s.safetyManaged = .negated ∨ s.injuryRiskControlled = .negated) := by
  simp only [preventionGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem prevention_gap_excluded (s : SafetyReview) :
    preventionGap.expected s = .negated ↔
      ((s.educationAuthority = .negated ∧ s.school = .negated) ∨ s.schoolSport = .negated) ∨
      (s.safetyManaged = .established ∧ s.injuryRiskControlled = .established) := by
  simp only [preventionGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

theorem insurance_not_prevention :
    mechanismGap.expected .established .established = .negated ∧
    preventionGap.expected
      ⟨.negated, .established, .established, .established, .negated⟩ = .established ∧
    preventionGap.expected
      ⟨.established, .negated, .established, .negated, .established⟩ = .established ∧
    preventionGap.expected
      ⟨.negated, .established, .established, .established, .undetermined⟩ = .undetermined := by decide

theorem actor_and_activity_limits :
    preventionGap.expected
      ⟨.negated, .negated, .established, .negated, .negated⟩ = .negated ∧
    preventionGap.expected
      ⟨.negated, .established, .negated, .negated, .negated⟩ = .negated ∧
    preventionGap.expected
      ⟨.undetermined, .negated, .established, .negated, .negated⟩ = .undetermined := by decide

theorem school_sport_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_025", "2022-06-24", ArticleId.ordinary n, p⟩
    [provisionClause.reading, useClause.reading, insuranceClause.reading,
      safetyClause.reading].map (·.source.provision) =
      [ref 32 "1", ref 32 "2", ref 33 "1", ref 33 "2"] := rfl

end CnLaw.Semantics.Administrative.Sports.SchoolSafety
