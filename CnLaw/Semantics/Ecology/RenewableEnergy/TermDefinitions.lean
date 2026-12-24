import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国可再生能源法》法定术语定义与跨法术语相对性

全国骨架现行文本（`cn_07_014`，2010-04-01 施行，核对日期 2026-12-15）。
公开官方来源：国家法律法规数据库 https://flk.npc.gov.cn/

本模块核对统一缺陷线索 `1ef4fe27aa1a`（可再生能源）与 `6491e489ccce`
（生物质能），完整建模《可再生能源法》第 2 条与第 32 条各款定义：
- 第 2 条第 1 款：本法所称可再生能源，是指风能、太阳能、水能、生物质能、地热能、海洋能等非化石能源。
- 第 2 条第 2 款：水力发电对本法的适用，由国务院能源主管部门规定，报国务院批准。
- 第 2 条第 3 款：通过低效率炉灶直接燃烧方式利用秸秆、薪柴、粪便等，不适用本法。
- 第 32 条：生物质能、可再生能源独立电力系统、能源作物、生物液体燃料的定义；引文
  逐字核对国家法律法规数据库官方现行文本，包括（一）至（四）项编号，分别绑定各定义模型。

跨法对照引用《中华人民共和国能源法》（`cn_07_024`，2025-01-01 施行）第 75 条
第 1 款的定义表述，仅作术语作用域对照辅助法源，不改写《可再生能源法》引文。
依据法律术语相对性，两法同名术语分列各自作用域，不合并为统一类型；跨法候选均以
《可再生能源法》第 2 条或第 32 条为目标条文，在同一适用域内对照“仅限本法文义”
与“参照《能源法》定义”两种读法。合成样本只用于证明外延差异，不宣称任何具体现实
能源归属，也不认定立法冲突或解释空白。候选解释均为待法学复核的未定性线索，不进入
现行规则集。
-/

namespace CnLaw.Semantics.RenewableEnergy.Terms
open CnLaw CnLaw.Organization CnLaw.Interpretation

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem not_est_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem or_est_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第 2 条：可再生能源定义、水电适用与低效率炉灶排除 -/

@[legal_source] def art2p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_014", "2010-04-01", ArticleId.ordinary 2, "1"⟩
  quotation := "本法所称可再生能源，是指风能、太阳能、水能、生物质能、地热能、海洋能等非化石能源。"

@[legal_source] def art2p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_014", "2010-04-01", ArticleId.ordinary 2, "2"⟩
  quotation := "水力发电对本法的适用，由国务院能源主管部门规定，报国务院批准。"

@[legal_source] def art2p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_014", "2010-04-01", ArticleId.ordinary 2, "3"⟩
  quotation := "通过低效率炉灶直接燃烧方式利用秸秆、薪柴、粪便等，不适用本法。"

@[legal_source] def energyLawRenewable : LawSource.SourceText where
  provision := ⟨.registered "cn_07_024", "2025-01-01", ArticleId.ordinary 75, "1.2"⟩
  quotation := "（二）可再生能源，是指能够在较短时间内通过自然过程不断补充和再生的能源，包括水能、风能、太阳能、生物质能、地热能、海洋能等。"

@[legal_source] def energyLawBiomass : LawSource.SourceText where
  provision := ⟨.registered "cn_07_024", "2025-01-01", ArticleId.ordinary 75, "1.4"⟩
  quotation := "（四）生物质能，是指利用自然界的植物和城乡有机废物通过生物、化学或者物理过程转化成的能源。"

/-- 可再生能源外延核验要素：六类列明来源、非化石属性、六类之外的非化石能源、
较短时间内通过自然过程补充再生的属性。 -/
@[legal_model] structure RenewableEnergyFacts where
  /-- 属于风能、太阳能、水能、生物质能、地热能、海洋能六类之一。 -/
  withinSix : Bool
  /-- 属于非化石能源。 -/
  nonFossil : Bool
  /-- 属于六类之外的其他非化石能源。 -/
  otherNonFossil : Bool
  /-- 能够在较短时间内通过自然过程不断补充和再生。 -/
  shortCycleReplenished : Bool
  /-- 该识别发生于《可再生能源法》的适用范围内（外部给定，用于候选共同适用域）。 -/
  underRenewableEnergyLaw : Bool

/-- 《可再生能源法》第 2 条第 1 款外延：六类列明来源或其他非化石能源。 -/
@[legal_model] def renewableLawDefinition (f : RenewableEnergyFacts) : Bool :=
  f.withinSix || (f.nonFossil && f.otherNonFossil)

/-- 《能源法》第 75 条第 1 款外延表述：六类列明来源或短时间内自然补充再生。 -/
@[legal_model] def energyLawRenewableDefinition (f : RenewableEnergyFacts) : Bool :=
  f.withinSix || f.shortCycleReplenished

@[legal_model] def renewableDefinitionModel :
    LegalModel (RenewableEnergyFacts → Bool) :=
  ⟨{ source := art2p1
     methods := [.literal]
     conclusion := "第 2 条第 1 款以风能、太阳能、水能、生物质能、地热能、海洋能等非化石能源界定本法所称可再生能源。"
     scopeNote := "仅表示《可再生能源法》第 2 条第 1 款的定义文义，不将其自动扩展为其他法律同名术语。"
     externalFacts := ["某一能源是否属于六类之一、是否非化石及是否为其他非化石能源。"] },
   renewableLawDefinition⟩

@[legal_model] def energyRenewableDefinitionModel :
    LegalModel (RenewableEnergyFacts → Bool) :=
  ⟨{ source := energyLawRenewable
     methods := [.literal]
     conclusion := "《能源法》第 75 条第 1 款以在较短时间内通过自然过程不断补充和再生并列举六类来源界定可再生能源。"
     scopeNote := "仅表示《能源法》第 75 条第 1 款的定义文义，用于跨法术语作用域对照。"
     supporting := [⟨art2p1, .relatedProvision, "《可再生能源法》第 2 条第 1 款采用不同的属概念与非化石能源表述。"⟩]
     externalFacts := ["某一能源是否属于六类之一以及是否能够在较短时间内通过自然过程不断补充和再生。"] },
   energyLawRenewableDefinition⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem renewableLawDefinition_iff (f : RenewableEnergyFacts) :
    (renewableLawDefinition f = true ↔
      f.withinSix = true ∨ (f.nonFossil = true ∧ f.otherNonFossil = true)) ∧
    (renewableLawDefinition f = false ↔
      f.withinSix = false ∧ (f.nonFossil = false ∨ f.otherNonFossil = false)) := by
  unfold renewableLawDefinition
  cases f.withinSix <;> cases f.nonFossil <;> cases f.otherNonFossil <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem energyLawRenewableDefinition_iff (f : RenewableEnergyFacts) :
    (energyLawRenewableDefinition f = true ↔
      f.withinSix = true ∨ f.shortCycleReplenished = true) ∧
    (energyLawRenewableDefinition f = false ↔
      f.withinSix = false ∧ f.shortCycleReplenished = false) := by
  unfold energyLawRenewableDefinition
  cases f.withinSix <;> cases f.shortCycleReplenished <;> decide

/-- 第 2 条第 2 款水力发电适用特别规定。 -/
@[legal_model] structure HydroFacts where
  /-- 属于水力发电。 -/
  isHydropower : FactStatus
  /-- 国务院能源主管部门已作出规定。 -/
  departmentRegulated : FactStatus
  /-- 已报国务院批准。 -/
  stateCouncilApproved : FactStatus
  /-- 该规定确定水力发电适用本法。 -/
  regulationApplies : FactStatus

@[legal_model] def hydroSpecialChain (f : HydroFacts) : FactStatus :=
  f.isHydropower.not.or (FactStatus.all
    [f.departmentRegulated, f.stateCouncilApproved, f.regulationApplies])

@[legal_model] def hydroModel : LegalModel (HydroFacts → FactStatus) :=
  ⟨{ source := art2p2
     methods := [.literal]
     conclusion := "水力发电的适用范围由国务院能源主管部门规定并报国务院批准；非水力发电不由本款特别处理。"
     scopeNote := "仅核对第 2 条第 2 款特别规定路径，不判断具体规定内容。"
     externalFacts := ["是否属水力发电、主管部门是否规定、国务院是否批准及规定是否确定适用本法。"] },
   hydroSpecialChain⟩

/-- 第 2 条第 3 款低效率炉灶直接燃烧排除：满足生物质能定义亦不适用本法。 -/
@[legal_model] def appliesToBiomass (termMatch : Bool) (lowEfficiencyDirectBurn : FactStatus) :
    FactStatus :=
  if termMatch then lowEfficiencyDirectBurn.not else .negated

@[legal_model] def stoveExclusionModel :
    LegalModel (Bool → FactStatus → FactStatus) :=
  ⟨{ source := art2p3
     methods := [.literal, .systematic]
     conclusion := "通过低效率炉灶直接燃烧方式利用秸秆、薪柴、粪便等不适用本法，即使其落入生物质能定义亦被排除。"
     scopeNote := "仅核对第 2 条第 3 款排除效果，不判断何种炉灶属于低效率及排除的其他法律后果。"
     supporting := [⟨art2p1, .relatedProvision, "第 2 条第 1 款是本法适用范围的一般定义。"⟩]
     externalFacts := ["是否满足生物质能定义、是否通过低效率炉灶直接燃烧方式利用。"] },
   appliesToBiomass⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem hydroSpecialChain_iff (f : HydroFacts) :
    hydroSpecialChain f = .established ↔
      f.isHydropower = .negated ∨
        (f.departmentRegulated = .established ∧ f.stateCouncilApproved = .established ∧
          f.regulationApplies = .established) := by
  unfold hydroSpecialChain
  rw [or_est_iff, not_est_iff, FactStatus.all_eq_established_iff]
  simp [List.mem_cons]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem hydroSpecialChain_tri_iff (f : HydroFacts) :
    (hydroSpecialChain f = .established ↔
      f.isHydropower = .negated ∨
        (f.departmentRegulated = .established ∧ f.stateCouncilApproved = .established ∧
          f.regulationApplies = .established)) ∧
    (hydroSpecialChain f = .negated ↔
      f.isHydropower = .established ∧
        (f.departmentRegulated = .negated ∨ f.stateCouncilApproved = .negated ∨
          f.regulationApplies = .negated)) ∧
    (hydroSpecialChain f = .undetermined ↔
      ¬(f.isHydropower = .negated ∨
          (f.departmentRegulated = .established ∧ f.stateCouncilApproved = .established ∧
            f.regulationApplies = .established)) ∧
        ¬(f.isHydropower = .established ∧
          (f.departmentRegulated = .negated ∨ f.stateCouncilApproved = .negated ∨
            f.regulationApplies = .negated))) := by
  unfold hydroSpecialChain
  cases f.isHydropower <;> cases f.departmentRegulated <;>
    cases f.stateCouncilApproved <;> cases f.regulationApplies <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem appliesToBiomass_iff (termMatch : Bool) (low : FactStatus) :
    appliesToBiomass termMatch low = .established ↔
      termMatch = true ∧ low = .negated := by
  unfold appliesToBiomass
  cases termMatch <;> cases low <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem appliesToBiomass_tri_iff (termMatch : Bool) (low : FactStatus) :
    (appliesToBiomass termMatch low = .established ↔
      termMatch = true ∧ low = .negated) ∧
    (appliesToBiomass termMatch low = .negated ↔
      termMatch = false ∨ low = .established) ∧
    (appliesToBiomass termMatch low = .undetermined ↔
      termMatch = true ∧ low = .undetermined) := by
  unfold appliesToBiomass
  cases termMatch <;> cases low <;> decide

/-! ## 第 32 条：生物质能及其他法定用语定义 -/

@[legal_source] def art32 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_014", "2010-04-01", ArticleId.ordinary 32, "1"⟩
  quotation := "本法中下列用语的含义："

@[legal_source] def art32p1_1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_014", "2010-04-01", ArticleId.ordinary 32, "1.1"⟩
  quotation := "（一）生物质能，是指利用自然界的植物、粪便以及城乡有机废物转化成的能源。"

@[legal_source] def art32p1_2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_014", "2010-04-01", ArticleId.ordinary 32, "1.2"⟩
  quotation := "（二）可再生能源独立电力系统，是指不与电网连接的单独运行的可再生能源电力系统。"

@[legal_source] def art32p1_3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_014", "2010-04-01", ArticleId.ordinary 32, "1.3"⟩
  quotation := "（三）能源作物，是指经专门种植，用以提供能源原料的草本和木本植物。"

@[legal_source] def art32p1_4 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_014", "2010-04-01", ArticleId.ordinary 32, "1.4"⟩
  quotation := "（四）生物液体燃料，是指利用生物质资源生产的甲醇、乙醇和生物柴油等液体燃料。"

/-- 生物质能外延核验要素：植物、粪便、城乡有机废物及转化过程类型。 -/
@[legal_model] structure BiomassFacts where
  fromPlants : Bool
  fromFeces : Bool
  fromUrbanRuralOrganicWaste : Bool
  /-- 通过生物、化学或者物理过程转化（《能源法》表述明确列出）。 -/
  throughBioChemPhysical : Bool
  /-- 已由上述原料转化为能源（而非仍为原料本身），对应“转化成的能源”要件。 -/
  convertedIntoEnergy : Bool
  /-- 该识别发生于《可再生能源法》的适用范围内（外部给定，用于候选共同适用域）。 -/
  underRenewableEnergyLaw : Bool

/-- 《可再生能源法》第 32 条生物质能定义：利用植物、粪便以及城乡有机废物，
并已转化成的能源。 -/
@[legal_model] def biomassLawDefinition (f : BiomassFacts) : Bool :=
  f.convertedIntoEnergy &&
    (f.fromPlants || f.fromFeces || f.fromUrbanRuralOrganicWaste)

/-- 《能源法》第 75 条第 1 款生物质能定义：利用植物和城乡有机废物，经生物、
化学或物理过程转化成的能源。 -/
@[legal_model] def energyLawBiomassDefinition (f : BiomassFacts) : Bool :=
  f.convertedIntoEnergy && (f.fromPlants || f.fromUrbanRuralOrganicWaste) &&
    f.throughBioChemPhysical

@[legal_model] def biomassDefinitionModel :
    LegalModel (BiomassFacts → Bool) :=
  ⟨{ source := art32p1_1
     supporting := [⟨art32, .relatedProvision, "第 32 条引言统领第（一）至（四）项定义。"⟩]
     methods := [.literal]
     conclusion := "第 32 条第（一）项将生物质能界定为利用自然界的植物、粪便以及城乡有机废物转化成的能源。"
     scopeNote := "仅表示《可再生能源法》第 32 条定义文义，不判断具体转化工艺及是否属于粪便的个案分类。"
     externalFacts := ["生物质原料是否源于植物、粪便或城乡有机废物，以及是否已转化为能源。"] },
   biomassLawDefinition⟩

@[legal_model] def energyBiomassDefinitionModel :
    LegalModel (BiomassFacts → Bool) :=
  ⟨{ source := energyLawBiomass
     methods := [.literal]
     conclusion := "《能源法》第 75 条第 1 款将生物质能界定为利用自然界的植物和城乡有机废物通过生物、化学或者物理过程转化成的能源。"
     scopeNote := "仅表示《能源法》第 75 条第 1 款定义文义，用于跨法术语作用域对照。"
     supporting := [⟨art32p1_1, .relatedProvision, "《可再生能源法》第 32 条第（一）项另列粪便并规定转化成的能源。"⟩]
     externalFacts := ["原料是否源于植物或城乡有机废物，是否通过生物、化学或者物理过程转化，以及是否已转化为能源。"] },
   energyLawBiomassDefinition⟩

/-- 第 32 条独立电力系统定义。 -/
@[legal_model] structure IndependentSystemFacts where
  notConnectedToGrid : Bool
  standaloneOperation : Bool
  renewablePowerSystem : Bool

@[legal_model] def independentSystemDefinition (f : IndependentSystemFacts) : Bool :=
  f.notConnectedToGrid && f.standaloneOperation && f.renewablePowerSystem

@[legal_model] def independentSystemModel :
    LegalModel (IndependentSystemFacts → Bool) :=
  ⟨{ source := art32p1_2
     methods := [.literal]
     conclusion := "第 32 条第（二）项：可再生能源独立电力系统须同时不与电网连接、单独运行且属于可再生能源电力系统。"
     scopeNote := "仅核对第 32 条第（二）项定义三要件，不判断具体项目是否并网或运行许可。"
     externalFacts := ["是否不与电网连接、是否单独运行、是否属于可再生能源电力系统。"] },
   independentSystemDefinition⟩

/-- 第 32 条能源作物定义。 -/
@[legal_model] structure EnergyCropFacts where
  speciallyPlanted : Bool
  energyFeedstock : Bool
  herbaceousOrWoody : Bool

@[legal_model] def energyCropDefinition (f : EnergyCropFacts) : Bool :=
  f.speciallyPlanted && f.energyFeedstock && f.herbaceousOrWoody

@[legal_model] def energyCropModel : LegalModel (EnergyCropFacts → Bool) :=
  ⟨{ source := art32p1_3
     methods := [.literal]
     conclusion := "第 32 条第（三）项：能源作物须经专门种植、用以提供能源原料且属于草本或木本植物。"
     scopeNote := "仅核对第 32 条第（三）项定义三要件，不判断具体作物品种。"
     externalFacts := ["是否专门种植、是否用于提供能源原料、是否属于草本或木本植物。"] },
   energyCropDefinition⟩

/-- 第 32 条生物液体燃料定义。 -/
@[legal_model] structure BioLiquidFacts where
  fromBiomassResources : Bool
  listedLiquid : Bool
  otherLiquidFuel : Bool

@[legal_model] def bioLiquidDefinition (f : BioLiquidFacts) : Bool :=
  f.fromBiomassResources && (f.listedLiquid || f.otherLiquidFuel)

@[legal_model] def bioLiquidModel : LegalModel (BioLiquidFacts → Bool) :=
  ⟨{ source := art32p1_4
     methods := [.literal]
     conclusion := "第 32 条第（四）项：生物液体燃料须利用生物质资源生产，并列甲醇、乙醇和生物柴油等液体燃料。"
     scopeNote := "仅核对第 32 条第（四）项定义列明来源与液体燃料范围，不判断产品质量标准。"
     externalFacts := ["是否利用生物质资源生产、是否属于甲醇乙醇生物柴油或其他液体燃料。"] },
   bioLiquidDefinition⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem biomassLawDefinition_iff (f : BiomassFacts) :
    biomassLawDefinition f = true ↔
      f.convertedIntoEnergy = true ∧
        (f.fromPlants = true ∨ f.fromFeces = true ∨ f.fromUrbanRuralOrganicWaste = true) := by
  unfold biomassLawDefinition
  cases f.convertedIntoEnergy <;> cases f.fromPlants <;> cases f.fromFeces <;>
    cases f.fromUrbanRuralOrganicWaste <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem energyLawBiomassDefinition_iff (f : BiomassFacts) :
    energyLawBiomassDefinition f = true ↔
      f.convertedIntoEnergy = true ∧
        (f.fromPlants = true ∨ f.fromUrbanRuralOrganicWaste = true) ∧
          f.throughBioChemPhysical = true := by
  unfold energyLawBiomassDefinition
  cases f.convertedIntoEnergy <;> cases f.fromPlants <;>
    cases f.fromUrbanRuralOrganicWaste <;> cases f.throughBioChemPhysical <;> decide

/-- 按模型表述，《能源法》生物质能定义落入《可再生能源法》生物质能定义，但后者不要求
生物、化学或物理过程要件。防误报；不作为缺陷入库；待法学复核。 -/
theorem biomass_energyLaw_implies_law (f : BiomassFacts) :
    energyLawBiomassDefinition f = true → biomassLawDefinition f = true := by
  unfold energyLawBiomassDefinition biomassLawDefinition
  cases f.convertedIntoEnergy <;> cases f.fromPlants <;> cases f.fromFeces <;>
    cases f.fromUrbanRuralOrganicWaste <;> cases f.throughBioChemPhysical <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem independentSystem_iff (f : IndependentSystemFacts) :
    independentSystemDefinition f = true ↔
      f.notConnectedToGrid = true ∧ f.standaloneOperation = true ∧
        f.renewablePowerSystem = true := by
  unfold independentSystemDefinition
  cases f.notConnectedToGrid <;> cases f.standaloneOperation <;>
    cases f.renewablePowerSystem <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem energyCrop_iff (f : EnergyCropFacts) :
    energyCropDefinition f = true ↔
      f.speciallyPlanted = true ∧ f.energyFeedstock = true ∧
        f.herbaceousOrWoody = true := by
  unfold energyCropDefinition
  cases f.speciallyPlanted <;> cases f.energyFeedstock <;>
    cases f.herbaceousOrWoody <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem bioLiquid_iff (f : BioLiquidFacts) :
    bioLiquidDefinition f = true ↔
      f.fromBiomassResources = true ∧
        (f.listedLiquid = true ∨ f.otherLiquidFuel = true) := by
  unfold bioLiquidDefinition
  cases f.fromBiomassResources <;> cases f.listedLiquid <;>
    cases f.otherLiquidFuel <;> decide

/-- 两法“可再生能源”外延在合成要素上并非处处一致：六类之外的非化石能源与短周期
自然补充再生属性可分离。防误报；不作为缺陷入库；待法学复核。 -/
theorem renewable_cross_law_not_equivalent :
    ∃ f : RenewableEnergyFacts,
      renewableLawDefinition f = true ∧ energyLawRenewableDefinition f = false := by
  refine ⟨{ withinSix := false, nonFossil := true, otherNonFossil := true,
            shortCycleReplenished := false, underRenewableEnergyLaw := true }, ?_, ?_⟩ <;> decide

/-- 两法“生物质能”外延在合成要素上并非处处一致：粪便原料与转化过程要件可分离。
防误报；不作为缺陷入库；待法学复核。 -/
theorem biomass_cross_law_not_equivalent :
    ∃ f : BiomassFacts,
      biomassLawDefinition f = true ∧ energyLawBiomassDefinition f = false := by
  refine ⟨{ fromPlants := false, fromFeces := true,
            fromUrbanRuralOrganicWaste := false, throughBioChemPhysical := false,
            convertedIntoEnergy := true, underRenewableEnergyLaw := true }, ?_, ?_⟩
  · decide
  · decide

/-! 跨法术语作用域并列候选解释：均标记为 `unverified`，不宣称统一或择一。 -/

/-- 仅限本法读法：在《可再生能源法》适用范围内，按第 2 条第 1 款自身文义
识别可再生能源，不参照《能源法》定义。 -/
@[legal_model] def renewableEnergyLawOnlyCandidate :
    Interpretation.Candidate RenewableEnergyFacts where
  id := "renewable-energy-terms-07-014-only"
  provisionId := "cn_07_014#art2"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国可再生能源法第 2 条第 1 款"
             effectiveDate := some 20100401
             scopeNote := "仅在《可再生能源法》作用域内按第 2 条第 1 款自身文义识别可再生能源。" }
  status := .unverified
  applies := fun f => f.underRenewableEnergyLaw = true
  holds := fun f => renewableLawDefinition f = true

/-- 跨法参照读法：在同一《可再生能源法》第 2 条适用范围下，参照《能源法》
第 75 条第 1 款的定义表述识别可再生能源；仅作未核验候选，不宣称两法统一。 -/
@[legal_model] def renewableEnergyLawCrossReferenceCandidate :
    Interpretation.Candidate RenewableEnergyFacts where
  id := "renewable-energy-terms-07-014-cross-reference"
  provisionId := "cn_07_014#art2"
  methods := [.systematic]
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国能源法第 75 条第 1 款（跨法参照）"
             effectiveDate := some 20250101
             scopeNote := "作为《可再生能源法》第 2 条术语的跨法参照表述；不将两法定义合并为统一类型。" }
  status := .unverified
  applies := fun f => f.underRenewableEnergyLaw = true
  holds := fun f => energyLawRenewableDefinition f = true

/-- 仅限本法读法：在《可再生能源法》适用范围内，按第 32 条第（一）项自身
文义识别生物质能，不参照《能源法》定义。 -/
@[legal_model] def biomassLawOnlyCandidate :
    Interpretation.Candidate BiomassFacts where
  id := "renewable-energy-terms-biomass-07-014-only"
  provisionId := "cn_07_014#art32"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国可再生能源法第 32 条第（一）项"
             effectiveDate := some 20100401
             scopeNote := "仅在《可再生能源法》作用域内按第 32 条第（一）项自身文义识别生物质能。" }
  status := .unverified
  applies := fun f => f.underRenewableEnergyLaw = true
  holds := fun f => biomassLawDefinition f = true

/-- 跨法参照读法：在同一《可再生能源法》第 32 条适用范围下，参照《能源法》
第 75 条第 1 款的定义表述识别生物质能；仅作未核验候选，不宣称两法统一。 -/
@[legal_model] def biomassLawCrossReferenceCandidate :
    Interpretation.Candidate BiomassFacts where
  id := "renewable-energy-terms-biomass-07-014-cross-reference"
  provisionId := "cn_07_014#art32"
  methods := [.systematic]
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国能源法第 75 条第 1 款（跨法参照）"
             effectiveDate := some 20250101
             scopeNote := "作为《可再生能源法》第 32 条术语的跨法参照表述；不将两法定义合并为统一类型。" }
  status := .unverified
  applies := fun f => f.underRenewableEnergyLaw = true
  holds := fun f => energyLawBiomassDefinition f = true

@[legal_model] def renewableCandidates (_ : Unit) : List (Interpretation.Candidate RenewableEnergyFacts) :=
  [renewableEnergyLawOnlyCandidate, renewableEnergyLawCrossReferenceCandidate]

@[legal_model] def biomassCandidates (_ : Unit) : List (Interpretation.Candidate BiomassFacts) :=
  [biomassLawOnlyCandidate, biomassLawCrossReferenceCandidate]

@[legal_model] def renewableCandidatesModel :
    LegalModel (Unit → List (Interpretation.Candidate RenewableEnergyFacts)) :=
  ⟨{ source := art2p1
     methods := [.literal, .systematic]
     supporting := [⟨energyLawRenewable, .relatedProvision, "《能源法》第 75 条第 1 款的不同表述，仅作作用域对照。"⟩]
     conclusion := "在《可再生能源法》第 2 条的同一适用范围内，并列仅按本法文义与参照《能源法》定义两项可再生能源识别候选；两法定义不自动统一。"
     scopeNote := "候选解释均不进入现行规则集，不擅自定性为立法冲突、解释空白或有意留白。"
     externalFacts := ["具体能源的六类归属、非化石属性、短周期自然补充再生属性及该识别是否发生于本法适用范围。"] },
   renewableCandidates⟩

@[legal_model] def biomassCandidatesModel :
    LegalModel (Unit → List (Interpretation.Candidate BiomassFacts)) :=
  ⟨{ source := art32p1_1
     methods := [.literal, .systematic]
     supporting := [⟨energyLawBiomass, .relatedProvision, "《能源法》第 75 条第 1 款的不同表述，仅作作用域对照。"⟩]
     conclusion := "在《可再生能源法》第 32 条的同一适用范围内，并列仅按本法文义与参照《能源法》定义两项生物质能识别候选；两法定义不自动统一。"
     scopeNote := "候选解释均不进入现行规则集，不擅自定性为立法冲突、解释空白或有意留白。"
     externalFacts := ["原料是否源于植物、粪便或城乡有机废物、转化过程类型、是否已转化为能源及该识别是否发生于本法适用范围。"] },
   biomassCandidates⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem renewable_candidates_pending :
    (renewableCandidatesModel.expected ()).all (fun c => c.status = .unverified) = true ∧
    renewableEnergyLawOnlyCandidate.isCurrent = false ∧
    renewableEnergyLawCrossReferenceCandidate.isCurrent = false ∧
    renewableEnergyLawOnlyCandidate.appliesTo
      (fun f : RenewableEnergyFacts => f.underRenewableEnergyLaw = true) ∧
    renewableEnergyLawCrossReferenceCandidate.appliesTo
      (fun f : RenewableEnergyFacts => f.underRenewableEnergyLaw = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [renewableCandidatesModel, renewableCandidates, renewableEnergyLawOnlyCandidate,
      renewableEnergyLawCrossReferenceCandidate]
  · simp [renewableEnergyLawOnlyCandidate, Interpretation.Candidate.isCurrent,
      Interpretation.CandidateStatus.inCurrentRuleSet]
  · simp [renewableEnergyLawCrossReferenceCandidate, Interpretation.Candidate.isCurrent,
      Interpretation.CandidateStatus.inCurrentRuleSet]
  · intro f hf; exact hf
  · intro f hf; exact hf

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem biomass_candidates_pending :
    (biomassCandidatesModel.expected ()).all (fun c => c.status = .unverified) = true ∧
    biomassLawOnlyCandidate.isCurrent = false ∧
    biomassLawCrossReferenceCandidate.isCurrent = false ∧
    biomassLawOnlyCandidate.appliesTo
      (fun f : BiomassFacts => f.underRenewableEnergyLaw = true) ∧
    biomassLawCrossReferenceCandidate.appliesTo
      (fun f : BiomassFacts => f.underRenewableEnergyLaw = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [biomassCandidatesModel, biomassCandidates, biomassLawOnlyCandidate,
      biomassLawCrossReferenceCandidate]
  · simp [biomassLawOnlyCandidate, Interpretation.Candidate.isCurrent,
      Interpretation.CandidateStatus.inCurrentRuleSet]
  · simp [biomassLawCrossReferenceCandidate, Interpretation.Candidate.isCurrent,
      Interpretation.CandidateStatus.inCurrentRuleSet]
  · intro f hf; exact hf
  · intro f hf; exact hf

/-- 在合成要素上，两法可再生能源候选对同一能源给出相反识别结论。
防误报；不作为缺陷入库；待法学复核。 -/
theorem renewable_scope_readings_disagree :
    DisagreeOn
      (fun f : RenewableEnergyFacts =>
        f.underRenewableEnergyLaw = true ∧ f.withinSix = false ∧ f.nonFossil = true ∧
          f.otherNonFossil = true ∧ f.shortCycleReplenished = false)
      renewableEnergyLawOnlyCandidate.holds
      renewableEnergyLawCrossReferenceCandidate.holds := by
  refine ⟨{ withinSix := false, nonFossil := true, otherNonFossil := true,
            shortCycleReplenished := false, underRenewableEnergyLaw := true },
          ?_, Or.inl ⟨?_, ?_⟩⟩
  · decide
  · simp [renewableEnergyLawOnlyCandidate, renewableLawDefinition]
  · intro h
    simp [renewableEnergyLawCrossReferenceCandidate, energyLawRenewableDefinition] at h

/-- 在合成要素上，两法生物质能候选对同一原料情形给出相反识别结论。
防误报；不作为缺陷入库；待法学复核。 -/
theorem biomass_scope_readings_disagree :
    DisagreeOn
      (fun f : BiomassFacts =>
        f.underRenewableEnergyLaw = true ∧ f.fromPlants = false ∧ f.fromFeces = true ∧
          f.fromUrbanRuralOrganicWaste = false ∧ f.throughBioChemPhysical = false ∧
            f.convertedIntoEnergy = true)
      biomassLawOnlyCandidate.holds biomassLawCrossReferenceCandidate.holds := by
  refine ⟨{ fromPlants := false, fromFeces := true,
            fromUrbanRuralOrganicWaste := false, throughBioChemPhysical := false,
            convertedIntoEnergy := true, underRenewableEnergyLaw := true },
          ?_, Or.inl ⟨?_, ?_⟩⟩
  · decide
  · simp [biomassLawOnlyCandidate, biomassLawDefinition]
  · intro h
    simp [biomassLawCrossReferenceCandidate, energyLawBiomassDefinition] at h

end CnLaw.Semantics.RenewableEnergy.Terms
