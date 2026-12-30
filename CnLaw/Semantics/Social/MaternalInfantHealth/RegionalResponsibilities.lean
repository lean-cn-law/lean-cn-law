import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 母婴保健法第28至31条 属地管理和机构分工
2017-11-04 第二次修正，修正决定自 2017-11-05 施行。2026-12-30 核对条文和修正决定。
https://wsjk.ln.gov.cn/wsjk/zfxxgk/fdzdgknr/lzyj/fl/2025102214523931942/index.shtml
https://kjs.mof.gov.cn/gongzuodongtai/201711/t20171106_2744313.htm

实施办法（2023-07-20 修订）第34、44条仅用于核实管理边界和机构身份。
https://www.jiangyin.gov.cn/doc/2025/06/25/1369741.shtml
不判断具体技术许可，不由服务结果反推是否采取措施。
-/

namespace CnLaw.Semantics.Social.MaternalInfantHealth.RegionalResponsibilities
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive RegionalRule where
  | measures
  | management
  | designation
  | services
  deriving Repr, DecidableEq

@[legal_model] def measuresClause : LegalModel (List RegionalRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_011", "2017-11-04"⟩ (ArticleId.ordinary 28) "1"
       "各级人民政府应当采取措施，加强母婴保健工作，提高医疗保健服务水平，积极防治由环境因素所致严重危害母亲和婴儿健康的地方性高发性疾病，促进母婴保健事业的发展。"
     methods := [.literal]
     conclusion := "各级人民政府应当采取措施加强母婴保健、提高医疗保健服务水平，积极防治特定地方性高发性疾病，促进事业发展。"
     scopeNote := "防治对象须由环境因素所致且严重危害母亲和婴儿健康。" },
    [.measures]⟩

@[legal_model] def measuresMapping : LegalModel.EnumerationMapping measuresClause :=
  measuresClause.mapSingleExplicit
    "各级人民政府应当采取措施，加强母婴保健工作，提高医疗保健服务水平，积极防治由环境因素所致严重危害母亲和婴儿健康的地方性高发性疾病，促进母婴保健事业的发展" [.measures]

@[norm_projection] def measuresProjection :
    LegalModel.EnumerationProjection measuresClause :=
  measuresMapping.statement .duty "各级人民政府"
    (decode := measuresMapping.decodeExact
      "应当采取措施，加强母婴保健工作，提高医疗保健服务水平，积极防治由环境因素所致严重危害母亲和婴儿健康的地方性高发性疾病，促进母婴保健事业的发展"
      "各级人民政府应当采取措施，加强母婴保健工作，提高医疗保健服务水平，积极防治由环境因素所致严重危害母亲和婴儿健康的地方性高发性疾病，促进母婴保健事业的发展")
    (wrongActors := ["仅为医疗保健机构"])

@[legal_model] def managementClause : LegalModel (List RegionalRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_011", "2017-11-04"⟩ (ArticleId.ordinary 29) "1"
       "县级以上地方人民政府卫生行政部门管理本行政区域内的母婴保健工作。"
     methods := [.literal]
     conclusion := "县级以上地方人民政府卫生行政部门管理本行政区域内的母婴保健工作。"
     scopeNote := "中央主管和地方管理分别查验。" },
    [.management]⟩

@[legal_model] def managementMapping : LegalModel.EnumerationMapping managementClause :=
  managementClause.mapSingleExplicit
    "县级以上地方人民政府卫生行政部门管理本行政区域内的母婴保健工作" [.management]

@[norm_projection] def managementProjection :
    LegalModel.EnumerationProjection managementClause :=
  managementMapping.statement .authority "县级以上地方人民政府卫生行政部门"
    (decode := managementMapping.decodeExact
      "管理本行政区域内的母婴保健工作"
      "县级以上地方人民政府卫生行政部门管理本行政区域内的母婴保健工作")
    (territorialScope := some "本行政区域内")
    (wrongActors := ["乡级人民政府"])

@[legal_model] def designationClause : LegalModel (List RegionalRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_011", "2017-11-04"⟩ (ArticleId.ordinary 30) "1"
       "省、自治区、直辖市人民政府卫生行政部门指定的医疗保健机构负责本行政区域内的母婴保健监测和技术指导。"
     methods := [.literal]
     conclusion := "经省级人民政府卫生行政部门指定的医疗保健机构负责本行政区域内的母婴保健监测和技术指导。"
     scopeNote := "单有执业许可不能替代本条指定。" },
    [.designation]⟩

@[legal_model] def designationMapping : LegalModel.EnumerationMapping designationClause :=
  designationClause.mapSingleExplicit
    "省、自治区、直辖市人民政府卫生行政部门指定的医疗保健机构负责本行政区域内的母婴保健监测和技术指导" [.designation]

@[norm_projection] def designationProjection :
    LegalModel.EnumerationProjection designationClause :=
  designationMapping.statement .authority "省、自治区、直辖市人民政府卫生行政部门指定的医疗保健机构"
    (decode := designationMapping.decodeExact
      "负责本行政区域内的母婴保健监测和技术指导"
      "省、自治区、直辖市人民政府卫生行政部门指定的医疗保健机构负责本行政区域内的母婴保健监测和技术指导")
    (territorialScope := some "本行政区域内")
    (wrongActors := ["仅经县级卫生行政部门指定的机构"])

@[legal_model] def servicesClause : LegalModel (List RegionalRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_011", "2017-11-04"⟩ (ArticleId.ordinary 31) "1"
       "医疗保健机构按照国务院卫生行政部门的规定，负责其职责范围内的母婴保健工作，建立医疗保健工作规范，提高医学技术水平，采取各种措施方便人民群众，做好母婴保健服务工作。"
     methods := [.literal]
     conclusion := "医疗保健机构应依国务院卫生行政部门规定履行职责内的工作、规范、技术、便民与服务要求。"
     scopeNote := "依实际职责判断，不以省级指定作为履职前提。" },
    [.services]⟩

@[legal_model] def servicesMapping : LegalModel.EnumerationMapping servicesClause :=
  servicesClause.mapSingleExplicit
    "医疗保健机构按照国务院卫生行政部门的规定，负责其职责范围内的母婴保健工作，建立医疗保健工作规范，提高医学技术水平，采取各种措施方便人民群众，做好母婴保健服务工作" [.services]

@[norm_projection] def servicesProjection :
    LegalModel.EnumerationProjection servicesClause :=
  servicesMapping.statement .duty "医疗保健机构"
    (decode := servicesMapping.decodeExact
      "按照国务院卫生行政部门的规定，负责其职责范围内的母婴保健工作，建立医疗保健工作规范，提高医学技术水平，采取各种措施方便人民群众，做好母婴保健服务工作"
      "医疗保健机构按照国务院卫生行政部门的规定，负责其职责范围内的母婴保健工作，建立医疗保健工作规范，提高医学技术水平，采取各种措施方便人民群众，做好母婴保健服务工作")
    (territorialScope := some "职责范围内")
    (wrongActors := ["非医疗保健机构"])

example :
    [measuresClause.expected, managementClause.expected, designationClause.expected,
     servicesClause.expected].flatten =
     [.measures, .management, .designation, .services] := rfl
/-! ## 第28条 各级人民政府的措施和特定防治对象 -/

@[legal_model] structure PublicMeasures where
  strengthenCare : FactStatus
  improveServices : FactStatus
  fosterDevelopment : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def generalGap : LegalModel (FactStatus → PublicMeasures → FactStatus) :=
  ⟨{ source := measuresClause.reading.source
     methods := [.literal]
     conclusion := "所核人民政府在加强保健、提升服务水平或促进事业发展方面存在措施缺口。"
     scopeNote := "各级均适用。措施可兼具多项作用，不以实际效果保证作为判据。疾病防治另查。"
     externalFacts := ["是否人民政府，是否已采取相应措施加强母婴保健、提高医疗保健服务水平、促进事业发展。"] },
    fun government m => government.and
      (m.strengthenCare.and (m.improveServices.and m.fosterDevelopment)).not⟩

theorem general_gap_iff (g : FactStatus) (m : PublicMeasures) :
    generalGap.expected g m = .established ↔
      g = .established ∧
      (m.strengthenCare = .negated ∨ m.improveServices = .negated ∨
        m.fosterDevelopment = .negated) := by
  simp only [generalGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem general_gap_excluded (g : FactStatus) (m : PublicMeasures) :
    generalGap.expected g m = .negated ↔
      g = .negated ∨
      (m.strengthenCare = .established ∧ m.improveServices = .established ∧
        m.fosterDevelopment = .established) := by
  simp only [generalGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

@[legal_model] structure DiseaseFacts where
  environmentalCause : FactStatus
  seriousHarm : FactStatus
  localHighIncidence : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def preventionGap :
    LegalModel (FactStatus → DiseaseFacts → FactStatus → FactStatus) :=
  ⟨{ source := measuresClause.reading.source
     methods := [.literal]
     conclusion := "对本条特定疾病，所核人民政府欠缺积极防治措施。"
     scopeNote := "仅就所核疾病判断。疾病事实由外部提供，不能据此排除其他防治职责。"
     externalFacts := ["是否人民政府，疾病是否由环境因素所致、严重危害母亲和婴儿健康且属地方性高发性疾病。",
       "是否已采取积极防治措施。"] },
    fun government x active =>
      (government.and (x.environmentalCause.and (x.seriousHarm.and x.localHighIncidence))).and
        active.not⟩

theorem prevention_gap_iff (g : FactStatus) (x : DiseaseFacts) (a : FactStatus) :
    preventionGap.expected g x a = .established ↔
      (g = .established ∧ x.environmentalCause = .established ∧
        x.seriousHarm = .established ∧ x.localHighIncidence = .established) ∧
        a = .negated := by
  simp only [preventionGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem prevention_gap_excluded (g : FactStatus) (x : DiseaseFacts) (a : FactStatus) :
    preventionGap.expected g x a = .negated ↔
      (g = .negated ∨ x.environmentalCause = .negated ∨
        x.seriousHarm = .negated ∨ x.localHighIncidence = .negated) ∨
        a = .established := by
  simp only [preventionGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem measures_and_prevention_differ :
    let d : DiseaseFacts := ⟨.established, .established, .established⟩
    generalGap.expected .established ⟨.established, .established, .established⟩ = .negated ∧
    preventionGap.expected .established d .negated = .established ∧
    preventionGap.expected .established { d with environmentalCause := .undetermined }
      .negated = .undetermined ∧
    preventionGap.expected .established { d with seriousHarm := .negated } .negated =
      .negated := by decide

/-! ## 第29条 地方卫生行政部门的管理范围 -/

@[legal_model] def administration :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := managementClause.reading.source
     methods := [.literal]
     conclusion := "所核工作属于该地方卫生行政部门依本条管理的范围。"
     scopeNote := "县级本级在内。只核管理范围，不直接推出许可、处罚等个别职权。"
     externalFacts := ["是否地方人民政府卫生行政部门，所属政府是否县级以上。",
       "是否在该政府行政区域内，是否母婴保健工作。"] },
    fun localHealth countyOrAbove inside maternalCare =>
      (localHealth.and countyOrAbove).and (inside.and maternalCare)⟩

theorem administration_iff (l c i m : FactStatus) :
    administration.expected l c i m = .established ↔
      (l = .established ∧ c = .established) ∧ (i = .established ∧ m = .established) := by
  simp only [administration, FactStatus.and_eq_established_iff]

theorem administration_excluded (l c i m : FactStatus) :
    administration.expected l c i m = .negated ↔
      (l = .negated ∨ c = .negated) ∨ (i = .negated ∨ m = .negated) := by
  simp only [administration, FactStatus.and_eq_negated_iff]

theorem levels_and_borders :
    administration.expected .established .negated .established .established = .negated ∧
    generalGap.expected .established ⟨.negated, .established, .established⟩ = .established ∧
    administration.expected .established .established .negated .established = .negated ∧
    administration.expected .established .established .undetermined .established =
      .undetermined := by decide

/-! ## 第30条 省级指定与监测、技术指导 -/

@[legal_model] structure RegionalMandate where
  institution : FactStatus
  provincialDesignation : FactStatus
  insideRegion : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def specialDuty : LegalModel (RegionalMandate → FactStatus) :=
  ⟨{ source := designationClause.reading.source
     methods := [.literal]
     conclusion := "该机构对所核区域承担母婴保健监测和技术指导职责。"
     scopeNote := "按指定所涉行政区域判断。执业许可、县级部门单独指定均不能代替本条指定。"
     externalFacts := ["是否医疗保健机构，是否经省、自治区或直辖市人民政府卫生行政部门为此指定。",
       "所核地点是否在相应行政区域内。"] },
    fun x => x.institution.and (x.provincialDesignation.and x.insideRegion)⟩

theorem special_duty_iff (x : RegionalMandate) :
    specialDuty.expected x = .established ↔
      x.institution = .established ∧ x.provincialDesignation = .established ∧
        x.insideRegion = .established := by
  simp only [specialDuty, FactStatus.and_eq_established_iff]

theorem special_duty_excluded (x : RegionalMandate) :
    specialDuty.expected x = .negated ↔
      x.institution = .negated ∨ x.provincialDesignation = .negated ∨
        x.insideRegion = .negated := by
  simp only [specialDuty, FactStatus.and_eq_negated_iff]

@[legal_model] def technicalGap :
    LegalModel (RegionalMandate → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := designationClause.reading.source
     methods := [.literal]
     conclusion := "对所核区域的母婴保健监测或技术指导存在履职缺口。"
     scopeNote := "对同一指定职责分别核对两项工作，完成其一不能抵消另一项缺失。"
     externalFacts := ["医疗保健机构身份、省级卫生行政部门指定及区域归属。",
       "所涉母婴保健监测、技术指导是否已履行。"] },
    fun x monitoring guidance => (specialDuty.expected x).and (monitoring.and guidance).not⟩

theorem technical_gap_iff (x : RegionalMandate) (m g : FactStatus) :
    technicalGap.expected x m g = .established ↔
      (x.institution = .established ∧ x.provincialDesignation = .established ∧
        x.insideRegion = .established) ∧ (m = .negated ∨ g = .negated) := by
  simp only [technicalGap, special_duty_iff, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem technical_gap_excluded (x : RegionalMandate) (m g : FactStatus) :
    technicalGap.expected x m g = .negated ↔
      (x.institution = .negated ∨ x.provincialDesignation = .negated ∨
        x.insideRegion = .negated) ∨ (m = .established ∧ g = .established) := by
  simp only [technicalGap, special_duty_excluded, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

theorem monitoring_alone_insufficient :
    let x : RegionalMandate := ⟨.established, .established, .established⟩
    technicalGap.expected x .established .negated = .established ∧
    technicalGap.expected x .established .undetermined = .undetermined ∧
    technicalGap.expected { x with insideRegion := .negated } .established .negated =
      .negated := by decide

/-! ## 第31条 一般服务职责 -/

@[legal_model] structure ServiceWork where
  followsNationalRules : FactStatus
  undertakesCare : FactStatus
  establishesStandards : FactStatus
  improvesSkills : FactStatus
  convenienceMeasures : FactStatus
  deliversServices : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def serviceGap :
    LegalModel (FactStatus → FactStatus → ServiceWork → FactStatus) :=
  ⟨{ source := servicesClause.reading.source
     methods := [.literal]
     conclusion := "医疗保健机构对职责范围内的工作存在本条所列的服务缺口。"
     scopeNote := "依职掌核查本条工作，不要求先获第30条指定，不把特定患者的医疗结果作为条件。"
     externalFacts := ["是否医疗保健机构，所核工作是否属其母婴保健职责范围。",
       "是否依国务院卫生行政部门规定工作，是否承担相应保健工作、建立医疗保健工作规范、提高医学技术水平。",
       "是否采取各种便民措施、做好母婴保健服务。"] },
    fun institution withinDuties w =>
      (institution.and withinDuties).and
        ((w.followsNationalRules.and w.undertakesCare).and
          ((w.establishesStandards.and w.improvesSkills).and
            (w.convenienceMeasures.and w.deliversServices))).not⟩

theorem service_gap_iff (i d : FactStatus) (w : ServiceWork) :
    serviceGap.expected i d w = .established ↔
      (i = .established ∧ d = .established) ∧
      ((w.followsNationalRules = .negated ∨ w.undertakesCare = .negated) ∨
       ((w.establishesStandards = .negated ∨ w.improvesSkills = .negated) ∨
        (w.convenienceMeasures = .negated ∨ w.deliversServices = .negated))) := by
  simp only [serviceGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem service_gap_excluded (i d : FactStatus) (w : ServiceWork) :
    serviceGap.expected i d w = .negated ↔
      (i = .negated ∨ d = .negated) ∨
      ((w.followsNationalRules = .established ∧ w.undertakesCare = .established) ∧
       ((w.establishesStandards = .established ∧ w.improvesSkills = .established) ∧
        (w.convenienceMeasures = .established ∧ w.deliversServices = .established))) := by
  simp only [serviceGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem service_without_designation :
    let x : RegionalMandate := ⟨.established, .negated, .established⟩
    let w : ServiceWork :=
      ⟨.established, .established, .established, .established, .negated, .established⟩
    technicalGap.expected x .negated .negated = .negated ∧
    serviceGap.expected x.institution .established w = .established ∧
    serviceGap.expected x.institution .undetermined w = .undetermined ∧
    serviceGap.expected x.institution .negated w = .negated := by decide

theorem responsibility_sources :
    let ref (n : Nat) : LawSource.Provision :=
      ⟨.registered "cn_06_011", "2017-11-04", ArticleId.ordinary n, "1"⟩
    [measuresClause.reading, managementClause.reading, designationClause.reading,
     servicesClause.reading].map (·.source.provision) =
      [ref 28, ref 29, ref 30, ref 31] := rfl

end CnLaw.Semantics.Social.MaternalInfantHealth.RegionalResponsibilities
