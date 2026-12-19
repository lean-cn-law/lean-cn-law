import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》放射性污染防治核心规则

《中华人民共和国生态环境法典》（`cn_07_001`）自 2026-08-15 施行；本模块依据
`lexifina/china-law@8cfb75cfc5` 锚点的逐条正文及仓内全国骨架
`CnLawNational/S/Ecology/S001`、`CnLawNational/N/Ecology/S001`，选取
第 600–643 条放射性污染防治分编中的八组可判定义务与禁令：

- 第 606 条第 1 款：不符合国家放射性污染防治标准的产品和射线装置不得出厂、销售。
- 第 610 条：放射性物质、射线装置及特定场所、运输工具的标识与中文警示。
- 第 618 条第 1 款：规划限制区内建设的禁止及“可能威胁核设施安全”的修饰范围。
- 第 623 条第 1 款：放射性同位素和射线装置许可、无证禁止及网络销售禁止。
- 第 625 条：放射性同位素单独存放、安全防护、专人保管与登记检查。
- 第 639 条：低、中水平和高水平放射性固体废物处置路径及内河、海上处置禁止。
- 第 642 条：专门从事放射性废物贮存、处理、处置的许可、本单位废物例外及无证禁止。
- 第 643 条：违反法律规定输入或者经境内转移放射性废物和污染物品的禁止。

共用口径：所有事实与开放评价均以 `FactStatus` 输入，未查明保持 `undetermined`；
不发明国家标准、名录或处罚数额。法源定位使用 `ArticleId.ordinary` 及逐款原文，
引文逐字取自上述锚点正文。法规授权国务院及其部门制定的具体办法、标准、名录
以及“法律、行政法规另有规定”等外接规范，均作为需另行核定的外部事实，不由本
模块补造。第 618 条两种句法读法仅作并列对照，不主张立法瑕疵，也不代替有权解释。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.RadioactivePollution

open CnLaw CnLaw.Organization CnLaw.Interpretation

/-! ## 通用三值逻辑辅助 -/

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem or_est_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem not_est_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem not_neg_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem and_neg_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem or_neg_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem and_neg_right (a : FactStatus) : a.and .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem neg_and_left (a : FactStatus) : FactStatus.negated.and a = .negated := by
  cases a <;> rfl

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem or_est_left (a : FactStatus) : FactStatus.established.or a = .established := by
  cases a <;> rfl

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem or_est_right (a : FactStatus) : a.or .established = .established := by
  cases a <;> rfl

/-! ## 第 606 条第 1 款：产品与射线装置标准及出厂、销售禁止 -/

@[legal_source] def art606P1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 606, "1"⟩
  quotation := "含有放射性物质的产品和射线装置，应当符合国家放射性污染防治标准；不符合国家放射性污染防治标准的，不得出厂、销售。"

@[legal_model] structure ProductStandardFacts where
  /-- 属于含有放射性物质的产品。 -/
  radioactiveProduct : FactStatus
  /-- 属于射线装置。 -/
  rayDevice : FactStatus
  /-- 符合国家放射性污染防治标准。 -/
  conformsStandard : FactStatus
  /-- 已经出厂。 -/
  leftFactory : FactStatus
  /-- 已经销售。 -/
  sold : FactStatus

@[legal_auxiliary "三值事实组合：第606条第1款产品与射线装置范围"]
def productScope (f : ProductStandardFacts) : FactStatus :=
  f.radioactiveProduct.or f.rayDevice

@[legal_model] def productStandardModel :
    LegalModel (ProductStandardFacts → FactStatus) :=
  ⟨{ source := art606P1
     methods := [.literal]
     conclusion := "含有放射性物质的产品和射线装置须符合国家放射性污染防治标准；不符合标准的，不得出厂、销售。"
     scopeNote := "仅判断第606条第1款对不符合标准产品、射线装置的出厂或销售禁止；不判断标准制定、检验程序及第2款建筑材料标准。"
     externalFacts := ["产品是否含有放射性物质、是否为射线装置、是否符合国家放射性污染防治标准、是否已经出厂或销售。"] },
   fun f =>
     (productScope f).and
       (f.conformsStandard.not.and (f.leftFactory.or f.sold))⟩

/-- 不符合标准的范围内产品，只要出厂或销售之一成立，即触发本款禁止。 -/
theorem product_prohibition_iff (f : ProductStandardFacts) :
    productStandardModel.expected f = .established ↔
      (f.radioactiveProduct = .established ∨ f.rayDevice = .established) ∧
      f.conformsStandard = .negated ∧
      (f.leftFactory = .established ∨ f.sold = .established) := by
  unfold productStandardModel productScope
  simp only [FactStatus.and_eq_established_iff, or_est_iff, not_est_iff]

/-- 已符合国家标准的范围内产品，即使已经出厂、销售，也不触发本款禁止。 -/
theorem conforming_product_not_prohibited (f : ProductStandardFacts)
    (h : f.conformsStandard = .established) :
    productStandardModel.expected f = .negated := by
  change (productScope f).and
    (f.conformsStandard.not.and (f.leftFactory.or f.sold)) = .negated
  have hnot : f.conformsStandard.not = .negated := by simp [FactStatus.not, h]
  rw [hnot, neg_and_left, and_neg_right]

/-- 标准符合性尚未核定时，不推定违反禁止。 -/
theorem unknown_standard_open (f : ProductStandardFacts)
    (hscope : f.radioactiveProduct = .established ∨ f.rayDevice = .established)
    (hleft : f.leftFactory = .established)
    (hstd : f.conformsStandard = .undetermined) :
    productStandardModel.expected f = .undetermined := by
  change (productScope f).and
    (f.conformsStandard.not.and (f.leftFactory.or f.sold)) = .undetermined
  unfold productScope
  have hs : f.radioactiveProduct.or f.rayDevice = .established := by
    rw [or_est_iff]
    exact hscope
  rw [hs, hstd]
  simp [FactStatus.or, FactStatus.not, FactStatus.and, hleft]

/-- 既非含放射性物质产品也非射线装置的物品，不由本款禁止。 -/
theorem out_of_scope_not_prohibited (f : ProductStandardFacts)
    (h1 : f.radioactiveProduct = .negated) (h2 : f.rayDevice = .negated) :
    productStandardModel.expected f = .negated := by
  change (productScope f).and
    (f.conformsStandard.not.and (f.leftFactory.or f.sold)) = .negated
  unfold productScope
  simp [FactStatus.or, FactStatus.and, h1, h2]

/-! ## 第 610 条：放射性标识、中文警示说明与场所、运输工具标志 -/

@[legal_source] def art610 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 610, "1"⟩
  quotation := "放射性物质和射线装置应当设置明显的放射性标识和中文警示说明。生产、贮存、销售、使用、处置放射性物质和射线装置的场所，以及运输放射性物质的工具，应当设置明显的放射性标志。"

@[legal_model] structure LabelFacts where
  /-- 对象为放射性物质。 -/
  radioactiveMaterial : FactStatus
  /-- 对象为射线装置。 -/
  rayDevice : FactStatus
  /-- 已设置明显的放射性标识。 -/
  hasRadiationLabel : FactStatus
  /-- 已设置中文警示说明。 -/
  hasChineseWarning : FactStatus
  /-- 用于生产放射性物质或射线装置的场所。 -/
  productionSite : FactStatus
  /-- 用于贮存放射性物质或射线装置的场所。 -/
  storageSite : FactStatus
  /-- 用于销售放射性物质或射线装置的场所。 -/
  salesSite : FactStatus
  /-- 用于使用放射性物质或射线装置的场所。 -/
  useSite : FactStatus
  /-- 用于处置放射性物质或射线装置的场所。 -/
  disposalSite : FactStatus
  /-- 运输放射性物质的工具。 -/
  transportRadioactiveMaterialTool : FactStatus
  /-- 仅运输射线装置的工具（第二句未将其列为运输工具对象）。 -/
  transportRayDeviceTool : FactStatus
  /-- 相关场所或运输工具已设置明显的放射性标志。 -/
  siteSign : FactStatus

@[legal_auxiliary "三值事实组合：第610条第一句对象范围"]
def labelItemScope (f : LabelFacts) : FactStatus :=
  f.radioactiveMaterial.or f.rayDevice

@[legal_auxiliary "三值事实组合：第610条第二句场所与运输工具范围"]
def labelSiteScope (f : LabelFacts) : FactStatus :=
  ((((f.productionSite.or f.storageSite).or f.salesSite).or f.useSite).or f.disposalSite).or
    f.transportRadioactiveMaterialTool

@[legal_model] def radiationLabelModel :
    LegalModel (LabelFacts → FactStatus × FactStatus) :=
  ⟨{ source := art610
     methods := [.literal]
     conclusion := "放射性物质和射线装置必须同时设置明显的放射性标识与中文警示说明；生产、贮存、销售、使用、处置场所及运输放射性物质的工具必须设置明显放射性标志。"
     scopeNote := "第一句要求标识与中文警示说明同时具备；第二句运输工具仅明文列运输放射性物质的工具，仅运输射线装置的工具不当然纳入。不判断标识样式、尺寸或具体制作标准。"
     externalFacts := ["对象是否为放射性物质或射线装置、是否设置标识或中文警示说明、场所用途、运输工具所运对象及是否设置放射性标志。"] },
   fun f =>
     ((labelItemScope f).and
        (f.hasRadiationLabel.not.or f.hasChineseWarning.not),
      (labelSiteScope f).and f.siteSign.not)⟩

/-- 标识或中文警示说明欠缺其一，即构成第一句要求未满足。 -/
theorem label_omission_iff (f : LabelFacts) :
    (radiationLabelModel.expected f).1 = .established ↔
      (f.radioactiveMaterial = .established ∨ f.rayDevice = .established) ∧
      (f.hasRadiationLabel = .negated ∨ f.hasChineseWarning = .negated) := by
  unfold radiationLabelModel labelItemScope
  simp only [FactStatus.and_eq_established_iff, or_est_iff, not_est_iff]

/-- 五类场所或运输放射性物质的工具未设标志，即构成第二句要求未满足。 -/
theorem site_omission_iff (f : LabelFacts) :
    (radiationLabelModel.expected f).2 = .established ↔
      (f.productionSite = .established ∨ f.storageSite = .established ∨
        f.salesSite = .established ∨ f.useSite = .established ∨
        f.disposalSite = .established ∨
        f.transportRadioactiveMaterialTool = .established) ∧
      f.siteSign = .negated := by
  unfold radiationLabelModel labelSiteScope
  simp only [FactStatus.and_eq_established_iff, or_est_iff, not_est_iff]
  grind

/-- 仅运输射线装置的工具未被第二句明列，未设标志不单独触发该句义务。 -/
theorem ray_device_transport_not_site_scope (f : LabelFacts)
    (hprod : f.productionSite = .negated)
    (hstore : f.storageSite = .negated)
    (hsale : f.salesSite = .negated)
    (huse : f.useSite = .negated)
    (hdispose : f.disposalSite = .negated)
    (hmaterialTool : f.transportRadioactiveMaterialTool = .negated)
    (_hrayTool : f.transportRayDeviceTool = .established) :
    (radiationLabelModel.expected f).2 = .negated := by
  unfold radiationLabelModel labelSiteScope
  simp [FactStatus.or, FactStatus.and, hprod, hstore, hsale, huse, hdispose, hmaterialTool]

/-- 标识与中文警示说明均未核定时，不推定第一句义务未满足。 -/
theorem unknown_label_open (f : LabelFacts)
    (hscope : f.radioactiveMaterial = .established)
    (hlab : f.hasRadiationLabel = .undetermined)
    (hwarn : f.hasChineseWarning = .undetermined) :
    (radiationLabelModel.expected f).1 = .undetermined := by
  unfold radiationLabelModel labelItemScope
  simp [FactStatus.or, FactStatus.and, FactStatus.not, hscope, hlab, hwarn]

/-! ## 第 618 条第 1 款：规划限制区内建设禁止 -/

@[legal_source] def art618P1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 618, "1"⟩
  quotation := "省、自治区、直辖市人民政府应当依法在核动力厂等重要核设施周围划定规划限制区。禁止在规划限制区内建设可能威胁核设施安全的易燃、易爆、腐蚀性物品的生产、贮存设施以及人口密集场所。规划限制区的划定和管理办法，由国务院制定。"

@[legal_model] structure ZoneConstructionFacts where
  /-- 建设位于依法划定的规划限制区内。 -/
  withinPlanningRestrictionZone : FactStatus
  /-- 建设可能威胁核设施安全。 -/
  threatensNuclearSafety : FactStatus
  flammableProduction : FactStatus
  flammableStorage : FactStatus
  explosiveProduction : FactStatus
  explosiveStorage : FactStatus
  corrosiveProduction : FactStatus
  corrosiveStorage : FactStatus
  /-- 属于人口密集场所。 -/
  densePopulationPlace : FactStatus

@[legal_auxiliary "三值事实组合：第618条第1款易燃、易爆、腐蚀性物品生产或贮存设施"]
def goodsFacility (f : ZoneConstructionFacts) : FactStatus :=
  (((((f.flammableProduction.or f.flammableStorage).or f.explosiveProduction).or
      f.explosiveStorage).or f.corrosiveProduction).or f.corrosiveStorage)

/-- 读法一：人口密集场所作为独立禁止对象，不以另证威胁要件为前提。 -/
@[legal_model] def broadZoneProhibition (f : ZoneConstructionFacts) : FactStatus :=
  f.withinPlanningRestrictionZone.and
    (((goodsFacility f).and f.threatensNuclearSafety).or f.densePopulationPlace)

/-- 读法二：“可能威胁核设施安全的”同时限定设施与人口密集场所。 -/
@[legal_model] def narrowZoneProhibition (f : ZoneConstructionFacts) : FactStatus :=
  (f.withinPlanningRestrictionZone.and f.threatensNuclearSafety).and
    ((goodsFacility f).or f.densePopulationPlace)

@[legal_model] def zoneProhibitionModel :
    LegalModel (ZoneConstructionFacts → FactStatus × FactStatus) :=
  ⟨{ source := art618P1
     methods := [.literal, .systematic]
     conclusion := "规划限制区内禁止建设可能威胁核设施安全的易燃、易爆、腐蚀性物品生产、贮存设施以及人口密集场所；威胁要件是否同时限定人口密集场所存在两种句法读法，本模型并列呈现。"
     scopeNote := "仅比较禁止条款中威胁要件的修饰范围，不选定有权解释；不判断规划限制区的划定程序、范围及国务院具体管理办法。"
     externalFacts := ["是否位于依法划定的规划限制区内、建设是否可能威胁核设施安全、是否属于易燃、易爆、腐蚀性物品生产或贮存设施、是否为人口密集场所。"] },
   fun f => (broadZoneProhibition f, narrowZoneProhibition f)⟩

/-- 两种读法并列对照。两项均未被认定或排除为有权解释，待法学复核。 -/
@[legal_model] def zoneReadings :
    LegalModel (Interpretation.Candidate ZoneConstructionFacts ×
      Interpretation.Candidate ZoneConstructionFacts) :=
  ⟨{ source := art618P1
     methods := [.literal, .systematic]
     conclusion := "“可能威胁核设施安全的”是否同时限定人口密集场所存在两种句法读法。"
     scopeNote := "仅比较威胁要件的作用范围，不判断何种读法已被有权解释采纳。"
     externalFacts := ["规划限制区范围、建设是否可能威胁核设施安全、设施类别及人口密集场所事实。"] },
   ({ id := "modifier-covers-both"
      provisionId := "cn_07_001:2026-08-15:618.1"
      methods := [.literal, .systematic]
      basis := { kind := .statutoryText
                 sourceTitle := "生态环境法典第618条第1款"
                 scopeNote := "将威胁要件理解为同时限定两类建设对象。" }
      status := .unverified
      applies := fun _ => True
      holds := fun f => narrowZoneProhibition f = .established },
    { id := "dense-place-per-se"
      provisionId := "cn_07_001:2026-08-15:618.1"
      methods := [.literal]
      basis := { kind := .statutoryText
                 sourceTitle := "生态环境法典第618条第1款"
                 scopeNote := "人口密集场所作为独立禁止对象。" }
      status := .unverified
      applies := fun _ => True
      holds := fun f => broadZoneProhibition f = .established })⟩

theorem goods_facility_iff (f : ZoneConstructionFacts) :
    goodsFacility f = .established ↔
      f.flammableProduction = .established ∨
        f.flammableStorage = .established ∨
        f.explosiveProduction = .established ∨
        f.explosiveStorage = .established ∨
        f.corrosiveProduction = .established ∨
        f.corrosiveStorage = .established := by
  unfold goodsFacility
  simp only [or_est_iff]
  grind

/-- 宽读法下人口密集场所无需另证威胁要件，设施仍以威胁要件为条件。 -/
theorem zone_broad_iff (f : ZoneConstructionFacts) :
    broadZoneProhibition f = .established ↔
      f.withinPlanningRestrictionZone = .established ∧
        ((f.threatensNuclearSafety = .established ∧
            (f.flammableProduction = .established ∨
              f.flammableStorage = .established ∨
              f.explosiveProduction = .established ∨
              f.explosiveStorage = .established ∨
              f.corrosiveProduction = .established ∨
              f.corrosiveStorage = .established)) ∨
          f.densePopulationPlace = .established) := by
  unfold broadZoneProhibition goodsFacility
  simp only [FactStatus.and_eq_established_iff, or_est_iff]
  grind

/-- 窄读法下两类建设对象均以“可能威胁核设施安全”为条件。 -/
theorem zone_narrow_iff (f : ZoneConstructionFacts) :
    narrowZoneProhibition f = .established ↔
      f.withinPlanningRestrictionZone = .established ∧
        f.threatensNuclearSafety = .established ∧
        ((f.flammableProduction = .established ∨
            f.flammableStorage = .established ∨
            f.explosiveProduction = .established ∨
            f.explosiveStorage = .established ∨
            f.corrosiveProduction = .established ∨
            f.corrosiveStorage = .established) ∨
          f.densePopulationPlace = .established) := by
  unfold narrowZoneProhibition goodsFacility
  simp only [FactStatus.and_eq_established_iff, or_est_iff]
  grind

/-- 威胁要件被否定且无设施时，两种读法对人口密集场所给出相反结论。 -/
theorem zone_readings_diverge (f : ZoneConstructionFacts)
    (hzone : f.withinPlanningRestrictionZone = .established)
    (hdense : f.densePopulationPlace = .established)
    (hthreat : f.threatensNuclearSafety = .negated)
    (hgoods : goodsFacility f = .negated) :
    broadZoneProhibition f = .established ∧
      narrowZoneProhibition f = .negated := by
  unfold broadZoneProhibition narrowZoneProhibition
  rw [hzone, hdense, hthreat, hgoods]
  simp [FactStatus.and, FactStatus.or]

/-- 威胁要件未核定时，窄读法保持未定而宽读法仍可成立。 -/
theorem zone_threat_unknown_open (f : ZoneConstructionFacts)
    (hzone : f.withinPlanningRestrictionZone = .established)
    (hdense : f.densePopulationPlace = .established)
    (hthreat : f.threatensNuclearSafety = .undetermined)
    (hgoods : goodsFacility f = .negated) :
    broadZoneProhibition f = .established ∧
      narrowZoneProhibition f = .undetermined := by
  unfold broadZoneProhibition narrowZoneProhibition
  rw [hzone, hdense, hthreat, hgoods]
  simp [FactStatus.and, FactStatus.or]

/-! ## 第 623 条第 1 款：许可、无证禁止与网络销售禁止 -/

@[legal_source] def art623P1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 623, "1"⟩
  quotation := "生产、销售、使用放射性同位素和射线装置的单位和其他生产经营者，应当按照国务院有关放射性同位素与射线装置放射防护的规定取得许可证。未取得许可证的，不得从事放射性同位素和射线装置生产、销售、使用活动。禁止在网络上销售放射性同位素和射线装置。"

@[legal_model] structure IsotopeDeviceFacts where
  /-- 属于单位或者其他生产经营者。 -/
  subjectUnitOrOperator : FactStatus
  producesIsotope : FactStatus
  sellsIsotope : FactStatus
  usesIsotope : FactStatus
  producesRayDevice : FactStatus
  sellsRayDevice : FactStatus
  usesRayDevice : FactStatus
  /-- 已按国务院有关放射防护规定取得许可证。 -/
  hasLicense : FactStatus
  /-- 在网络上销售。 -/
  onlineSale : FactStatus

@[legal_auxiliary "三值事实组合：第623条第1款生产、销售、使用放射性同位素和射线装置"]
def isotopeDeviceActivity (f : IsotopeDeviceFacts) : FactStatus :=
  (((((f.producesIsotope.or f.sellsIsotope).or f.usesIsotope).or
      f.producesRayDevice).or f.sellsRayDevice).or f.usesRayDevice)

@[legal_auxiliary "三值事实组合：第623条第1款放射性同位素和射线装置销售"]
def isotopeDeviceSale (f : IsotopeDeviceFacts) : FactStatus :=
  f.sellsIsotope.or f.sellsRayDevice

@[legal_model] def isotopeDeviceModel :
    LegalModel (IsotopeDeviceFacts → FactStatus × FactStatus) :=
  ⟨{ source := art623P1
     methods := [.literal, .systematic]
     conclusion := "生产、销售、使用放射性同位素和射线装置的单位和其他生产经营者须取得许可证，无证不得从事相关活动；网络销售禁止独立适用于放射性同位素和射线装置，不以持证或主体身份为前提。"
     scopeNote := "仅判断第623条第1款三项规则；不判断国务院放射防护规定的具体许可条件、第2款转让进出口手续及具体罚则。"
     externalFacts := ["主体是否为单位或其他生产经营者、从事何种活动、是否取得许可证、是否在网络上销售。"] },
   fun f =>
     (((f.subjectUnitOrOperator.and (isotopeDeviceActivity f)).and
        f.hasLicense.not),
      f.onlineSale.and (isotopeDeviceSale f))⟩

/-- 主体范围内未取得许可证而从事六类活动之一，即触发无证禁止。 -/
theorem unlicensed_operation_iff (f : IsotopeDeviceFacts) :
    (isotopeDeviceModel.expected f).1 = .established ↔
      f.subjectUnitOrOperator = .established ∧
        (f.producesIsotope = .established ∨ f.sellsIsotope = .established ∨
          f.usesIsotope = .established ∨ f.producesRayDevice = .established ∨
          f.sellsRayDevice = .established ∨ f.usesRayDevice = .established) ∧
        f.hasLicense = .negated := by
  unfold isotopeDeviceModel isotopeDeviceActivity
  simp only [FactStatus.and_eq_established_iff, or_est_iff, not_est_iff]
  grind

/-- 网络销售禁止仅以在线销售放射性同位素或射线装置为条件。 -/
theorem online_sale_iff (f : IsotopeDeviceFacts) :
    (isotopeDeviceModel.expected f).2 = .established ↔
      f.onlineSale = .established ∧
        (f.sellsIsotope = .established ∨ f.sellsRayDevice = .established) := by
  unfold isotopeDeviceModel isotopeDeviceSale
  simp only [FactStatus.and_eq_established_iff, or_est_iff]

/-- 即使已持证且不属于单位或生产经营者，网络销售仍被禁止。 -/
theorem online_sale_independent_of_license_and_subject (f : IsotopeDeviceFacts)
    (hsubject : f.subjectUnitOrOperator = .negated)
    (hlicense : f.hasLicense = .established)
    (honline : f.onlineSale = .established)
    (hisotope : f.sellsIsotope = .established) :
    (isotopeDeviceModel.expected f).2 = .established ∧
      (isotopeDeviceModel.expected f).1 = .negated := by
  unfold isotopeDeviceModel isotopeDeviceSale isotopeDeviceActivity
  simp [FactStatus.and, FactStatus.or, FactStatus.not,
    hsubject, hlicense, honline, hisotope]

/-- 许可证尚未核定时，不推定无证从事活动。 -/
theorem unknown_license_open (f : IsotopeDeviceFacts)
    (hsubject : f.subjectUnitOrOperator = .established)
    (hactivity : f.producesIsotope = .established)
    (hlicense : f.hasLicense = .undetermined) :
    (isotopeDeviceModel.expected f).1 = .undetermined := by
  unfold isotopeDeviceModel isotopeDeviceActivity
  simp [FactStatus.and, FactStatus.or, FactStatus.not,
    hsubject, hactivity, hlicense]

/-- 在线销售的并非放射性同位素或射线装置时，不触发本款网络销售禁止。 -/
theorem non_sale_online_not_prohibited (f : IsotopeDeviceFacts)
    (honline : f.onlineSale = .established)
    (hisotope : f.sellsIsotope = .negated)
    (hdevice : f.sellsRayDevice = .negated) :
    (isotopeDeviceModel.expected f).2 = .negated := by
  unfold isotopeDeviceModel isotopeDeviceSale
  simp [FactStatus.and, FactStatus.or, honline, hisotope, hdevice]

/-! ## 第 625 条：放射性同位素单独存放、安全防护、专人保管与登记 -/

@[legal_source] def art625 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 625, "1"⟩
  quotation := "放射性同位素应当单独存放，不得与易燃、易爆、腐蚀性物品等一起存放，其贮存场所应当采取有效的防火、防盗、防射线泄漏的安全防护措施，并指定专人负责保管。贮存、领取、使用、归还放射性同位素时，应当进行登记、检查，做到账物相符。"

@[legal_model] structure IsotopeStorageFacts where
  /-- 核查对象为放射性同位素贮存。 -/
  isotopeStorage : FactStatus
  /-- 已单独存放。 -/
  storedSeparately : FactStatus
  withFlammable : FactStatus
  withExplosive : FactStatus
  withCorrosive : FactStatus
  /-- 与“等”所指其他同类物品一起存放（范围由外部核定）。 -/
  withOtherSimilar : FactStatus
  fireProtection : FactStatus
  theftProtection : FactStatus
  rayLeakProtection : FactStatus
  /-- 已指定专人负责保管。 -/
  designatedCustodian : FactStatus
  /-- 发生贮存、领取、使用、归还事项之一。 -/
  recordEventOccurred : FactStatus
  registered : FactStatus
  inspected : FactStatus
  /-- 账物相符。 -/
  accountsMatchGoods : FactStatus

@[legal_auxiliary "三值事实组合：第625条与易燃、易爆、腐蚀性物品等一起存放"]
def coStorage (f : IsotopeStorageFacts) : FactStatus :=
  f.withFlammable.or (f.withExplosive.or (f.withCorrosive.or f.withOtherSimilar))

@[legal_auxiliary "三值事实组合：第625条防火、防盗、防射线泄漏与专人保管"]
def storageSafeguards (f : IsotopeStorageFacts) : FactStatus :=
  ((f.fireProtection.and f.theftProtection).and f.rayLeakProtection).and
    f.designatedCustodian

@[legal_auxiliary "三值事实组合：第625条登记、检查与账物相符"]
def storageRecords (f : IsotopeStorageFacts) : FactStatus :=
  (f.registered.and f.inspected).and f.accountsMatchGoods

@[legal_model] def isotopeStorageModel :
    LegalModel (IsotopeStorageFacts → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art625
     methods := [.literal]
     conclusion := "放射性同位素须单独存放，禁止与易燃、易爆、腐蚀性物品等一起存放；贮存场所须同时采取防火、防盗、防射线泄漏措施并指定专人保管；贮存、领取、使用、归还时须登记、检查并账物相符。"
     scopeNote := "四项要求分别核对；“等”所指同类物品范围及安全防护措施是否有效由外部核定，不自行限缩为三项列举。不判断具体保管期限或行政处罚。"
     externalFacts := ["是否属于放射性同位素贮存、是否单独存放、与哪些物品一起存放、各项安全防护措施是否采取并有效、是否指定专人、是否发生登记事项及账物是否相符。"] },
   fun f =>
     ((f.isotopeStorage.and f.storedSeparately.not),
      (f.isotopeStorage.and (coStorage f)),
      (f.isotopeStorage.and (storageSafeguards f).not),
      (f.isotopeStorage.and (f.recordEventOccurred.and (storageRecords f).not)))⟩

theorem co_storage_violation_iff (f : IsotopeStorageFacts) :
    (isotopeStorageModel.expected f).2.1 = .established ↔
      f.isotopeStorage = .established ∧
        (f.withFlammable = .established ∨ f.withExplosive = .established ∨
          f.withCorrosive = .established ∨ f.withOtherSimilar = .established) := by
  unfold isotopeStorageModel coStorage
  simp only [FactStatus.and_eq_established_iff, or_est_iff]

theorem separation_violation_iff (f : IsotopeStorageFacts) :
    (isotopeStorageModel.expected f).1 = .established ↔
      f.isotopeStorage = .established ∧ f.storedSeparately = .negated := by
  unfold isotopeStorageModel
  simp only [FactStatus.and_eq_established_iff, not_est_iff]

theorem safeguards_violation_iff (f : IsotopeStorageFacts) :
    (isotopeStorageModel.expected f).2.2.1 = .established ↔
      f.isotopeStorage = .established ∧
        (f.fireProtection = .negated ∨ f.theftProtection = .negated ∨
          f.rayLeakProtection = .negated ∨ f.designatedCustodian = .negated) := by
  unfold isotopeStorageModel storageSafeguards
  simp only [FactStatus.and_eq_established_iff, not_est_iff, and_neg_iff]
  grind

theorem records_violation_iff (f : IsotopeStorageFacts) :
    (isotopeStorageModel.expected f).2.2.2 = .established ↔
      f.isotopeStorage = .established ∧ f.recordEventOccurred = .established ∧
        (f.registered = .negated ∨ f.inspected = .negated ∨
          f.accountsMatchGoods = .negated) := by
  unfold isotopeStorageModel storageRecords
  simp only [FactStatus.and_eq_established_iff, not_est_iff, and_neg_iff]
  grind

/-- “等”所指同类物品不在三项列举内时仍可触发禁止，不将列举封闭处理。 -/
theorem other_similar_item_covered (f : IsotopeStorageFacts)
    (hscope : f.isotopeStorage = .established)
    (hother : f.withOtherSimilar = .established) :
    (isotopeStorageModel.expected f).2.1 = .established := by
  change f.isotopeStorage.and (coStorage f) = .established
  have hco : coStorage f = .established := by
    unfold coStorage
    rw [hother, or_est_right, or_est_right, or_est_right]
  rw [hscope, hco]
  rfl

/-! ## 第 639 条：放射性固体废物处置路径与内河、海上处置禁止 -/

@[legal_source] def art639P1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 639, "1"⟩
  quotation := "低、中水平放射性固体废物应当按照国家规定实行近地表处置或者中等深度处置。"

@[legal_source] def art639P2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 639, "2"⟩
  quotation := "高水平放射性固体废物实行集中的深地质处置。"

@[legal_source] def art639P3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 639, "3"⟩
  quotation := "禁止在内河水域和海上处置放射性固体废物。"

@[legal_model] structure DisposalFacts where
  /-- 属于放射性固体废物。 -/
  radioactiveSolidWaste : FactStatus
  /-- 属于低、中水平放射性固体废物。 -/
  lowOrIntermediate : FactStatus
  /-- 属于高水平放射性固体废物。 -/
  highLevel : FactStatus
  nearSurface : FactStatus
  mediumDepth : FactStatus
  deepGeological : FactStatus
  /-- 深地质处置为集中处置。 -/
  centralized : FactStatus
  /-- 低、中水平处置符合国家规定的具体实施要求。 -/
  nationalRulesCompliant : FactStatus
  /-- 在内河水域处置。 -/
  inlandWater : FactStatus
  /-- 在海上处置。 -/
  atSea : FactStatus

@[legal_auxiliary "三值事实组合：第639条第1款低、中水平处置路径"]
def lowMidMethod (f : DisposalFacts) : FactStatus :=
  (f.nearSurface.or f.mediumDepth).and f.nationalRulesCompliant

@[legal_auxiliary "三值事实组合：第639条第2款高水平集中深地质处置"]
def highLevelMethod (f : DisposalFacts) : FactStatus :=
  f.deepGeological.and f.centralized

@[legal_model] def disposalRouteModel :
    LegalModel (DisposalFacts → FactStatus × FactStatus) :=
  ⟨{ source := art639P1
     methods := [.literal, .systematic]
     supporting := [⟨art639P2, .relatedProvision, "第二款另定高水平放射性固体废物的集中深地质处置路径。"⟩]
     conclusion := "低、中水平放射性固体废物应按国家规定实行近地表或中等深度处置；高水平放射性固体废物实行集中的深地质处置。"
     scopeNote := "分别核对两类废物的法定路径；低、中水平仅明列近地表或中等深度两种方式，其他路径是否允许须另查国家规定。不判断废物的实际水平分类或具体处置设施许可。"
     externalFacts := ["是否属于放射性固体废物及其水平类别、实际处置方式、是否符合国家规定的实施要求、深地质处置是否集中。"] },
   fun f =>
     (f.radioactiveSolidWaste.and
        (f.lowOrIntermediate.and (lowMidMethod f).not),
      f.radioactiveSolidWaste.and
        (f.highLevel.and (highLevelMethod f).not))⟩

@[legal_model] def waterDisposalModel :
    LegalModel (DisposalFacts → FactStatus) :=
  ⟨{ source := art639P3
     methods := [.literal]
     supporting := [⟨art639P1, .relatedProvision, "第一款的放射性固体废物为第三款禁止的共同对象。"⟩,
       ⟨art639P2, .relatedProvision, "第二款的高水平放射性固体废物同样适用第三款禁止。"⟩]
     conclusion := "禁止在内河水域和海上处置任何放射性固体废物，不以废物水平分类为条件。"
     scopeNote := "仅判断第639条第3款对在内河水域、海上处置放射性固体废物的禁止；不推断贮存或其他水域处置。"
     externalFacts := ["是否属于放射性固体废物、是否在内河水域或海上实施处置。"] },
   fun f => f.radioactiveSolidWaste.and (f.inlandWater.or f.atSea)⟩

theorem low_mid_disposal_iff (f : DisposalFacts) :
    (disposalRouteModel.expected f).1 = .established ↔
      f.radioactiveSolidWaste = .established ∧
        f.lowOrIntermediate = .established ∧
        ((f.nearSurface = .negated ∧ f.mediumDepth = .negated) ∨
          f.nationalRulesCompliant = .negated) := by
  unfold disposalRouteModel lowMidMethod
  simp only [FactStatus.and_eq_established_iff, not_est_iff, and_neg_iff, or_neg_iff]

theorem high_level_disposal_iff (f : DisposalFacts) :
    (disposalRouteModel.expected f).2 = .established ↔
      f.radioactiveSolidWaste = .established ∧
        f.highLevel = .established ∧
        (f.deepGeological = .negated ∨ f.centralized = .negated) := by
  unfold disposalRouteModel highLevelMethod
  simp only [FactStatus.and_eq_established_iff, not_est_iff, and_neg_iff]

theorem water_disposal_violation_iff (f : DisposalFacts) :
    waterDisposalModel.expected f = .established ↔
      f.radioactiveSolidWaste = .established ∧
        (f.inlandWater = .established ∨ f.atSea = .established) := by
  unfold waterDisposalModel
  simp only [FactStatus.and_eq_established_iff, or_est_iff]

/-- 废物水平类别未核定时，两条处置路径均保持未定，不推定违规。 -/
theorem unknown_level_open (f : DisposalFacts)
    (hscope : f.radioactiveSolidWaste = .established)
    (hlow : f.lowOrIntermediate = .undetermined)
    (hhigh : f.highLevel = .undetermined)
    (hsurf : f.nearSurface = .negated)
    (hmedium : f.mediumDepth = .negated)
    (hdeep : f.deepGeological = .negated)
    (hcentral : f.centralized = .negated)
    (hwater : f.inlandWater = .negated)
    (hsea : f.atSea = .negated) :
    (disposalRouteModel.expected f).1 = .undetermined ∧
      (disposalRouteModel.expected f).2 = .undetermined ∧
      waterDisposalModel.expected f = .negated := by
  unfold disposalRouteModel waterDisposalModel lowMidMethod highLevelMethod
  simp [FactStatus.and, FactStatus.or, FactStatus.not,
    hscope, hlow, hhigh, hsurf, hmedium, hdeep, hcentral, hwater, hsea]

/-- 无论水平类别，只要在内河或海上处置放射性固体废物即违反禁止。 -/
theorem water_disposal_prohibited_all_levels (f : DisposalFacts)
    (hscope : f.radioactiveSolidWaste = .established)
    (hinland : f.inlandWater = .established) :
    waterDisposalModel.expected f = .established := by
  unfold waterDisposalModel
  simp [FactStatus.and, FactStatus.or, hscope, hinland]

/-! ## 第 642 条：专门从事放射性废物贮存、处理、处置的许可与例外 -/

@[legal_source] def art642P1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 642, "1"⟩
  quotation := "设立专门从事放射性废物贮存、处理、处置的单位，应当经国务院生态环境主管部门审查批准，取得许可证；仅贮存、处理本单位产生的放射性废物的，无需取得许可证。具体办法由国务院制定。"

@[legal_source] def art642P2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 642, "2"⟩
  quotation := "禁止无许可证或者不按照许可证的要求专门从事贮存、处理、处置放射性废物的活动。"

@[legal_source] def art642P3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 642, "3"⟩
  quotation := "禁止将放射性废物提供或者委托给无许可证的单位和个人贮存、处理、处置。"

@[legal_model] structure WasteOperatorFacts where
  /-- 属于专门从事放射性废物贮存、处理、处置的单位。 -/
  specialized : FactStatus
  /-- 仅贮存、处理本单位产生的放射性废物。 -/
  ownWasteOnly : FactStatus
  /-- 从事处置活动（包括处置本单位产生的放射性废物）。 -/
  disposes : FactStatus
  /-- 已经国务院生态环境主管部门审查批准并取得许可证。 -/
  approvalAndLicense : FactStatus
  /-- 按照许可证的要求从事活动。 -/
  followsLicense : FactStatus
  /-- 将放射性废物提供或者委托给他人。 -/
  providesWaste : FactStatus
  /-- 提供或委托的目的是贮存、处理、处置。 -/
  forStorageTreatmentDisposal : FactStatus
  /-- 受托方已取得许可证。 -/
  recipientHasLicense : FactStatus
  /-- 受托方属于仅贮存、处理本单位产生的放射性废物而无需许可证的情形；
  受托接收他人废物的，该例外不能当然适用。 -/
  recipientLicenseExempt : FactStatus

@[legal_auxiliary "三值事实组合：第642条第1款仅贮存、处理本单位产生的放射性废物的例外"]
def operatorExempt (f : WasteOperatorFacts) : FactStatus :=
  f.ownWasteOnly.and f.disposes.not

@[legal_auxiliary "三值事实组合：第642条第1款取得许可证要求"]
def operatorLicenseRequired (f : WasteOperatorFacts) : FactStatus :=
  f.specialized.and (operatorExempt f).not

@[legal_auxiliary "三值事实组合：第642条第1款应取得而未取得许可证"]
def operatorLicenseOmission (f : WasteOperatorFacts) : FactStatus :=
  (operatorLicenseRequired f).and f.approvalAndLicense.not

@[legal_auxiliary "三值事实组合：第642条第2款无证或不按证专门从事"]
def operatorOperationViolation (f : WasteOperatorFacts) : FactStatus :=
  (operatorLicenseRequired f).and
    (f.approvalAndLicense.and f.followsLicense).not

/-- 第642条第3款文义读法：提供或委托给无许可证的单位和个人贮存、处理、处置即触发禁止。 -/
@[legal_model] def entrustmentLiteralReading (f : WasteOperatorFacts) : FactStatus :=
  f.providesWaste.and
    (f.forStorageTreatmentDisposal.and f.recipientHasLicense.not)

/-- 第3款体系读法候选：将第1款依法无需取证者排除出“无许可证”范围。 -/
@[legal_model] def entrustmentSystematicReading (f : WasteOperatorFacts) : FactStatus :=
  f.providesWaste.and
    (f.forStorageTreatmentDisposal.and
      (f.recipientHasLicense.not.and f.recipientLicenseExempt.not))

/-- 两种读法一致时取其结果，冲突或一为确定一为未定时保持未定。 -/
@[legal_auxiliary "解释读法冲突时的三值合成，不构成独立法定规则"]
def entrustmentConsensus (f : WasteOperatorFacts) : FactStatus :=
  if entrustmentLiteralReading f = entrustmentSystematicReading f then
    entrustmentLiteralReading f
  else .undetermined

@[legal_model] def wasteOperatorLicensingModel :
    LegalModel (WasteOperatorFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art642P1
     methods := [.literal, .systematic]
     conclusion := "专门从事放射性废物贮存、处理、处置的单位须经审查批准并取得许可证；仅贮存、处理本单位产生的放射性废物的例外不含处置，因而处置本单位废物仍不适用无需取证。"
     scopeNote := "仅核对第642条第1款许可、例外与取证义务；具体办法由国务院制定，本模型不补造审查程序。不判断无权机关批准或跨法竞合。"
     externalFacts := ["是否属于专门从事单位、是否仅贮存、处理本单位产生的放射性废物、是否包含处置、是否经批准并取得许可证。"] },
   fun f =>
     (operatorExempt f, operatorLicenseRequired f, operatorLicenseOmission f)⟩

@[legal_model] def wasteOperatorOperationModel :
    LegalModel (WasteOperatorFacts → FactStatus) :=
  ⟨{ source := art642P2
     methods := [.literal, .systematic]
     supporting := [⟨art642P1, .relatedProvision, "第一款的无需许可证例外界定第二款无证禁止的适用前提。"⟩]
     conclusion := "依法应取得许可证而未经许可或不按许可证要求专门从事贮存、处理、处置活动的，属于禁止行为；第一款无需许可证的单位不落入无证禁止。"
     scopeNote := "按第一款与第二款体系一致解释无证禁止；不把依法无需取证的例外单位认定为无证从事。不判断许可证具体载明条件及罚则。"
     externalFacts := ["是否属于应取得许可证的单位、是否已经批准并取得许可证、是否按照许可证要求从事活动。"] },
   fun f => operatorOperationViolation f⟩

@[legal_model] def wasteEntrustmentModel :
    LegalModel (WasteOperatorFacts → FactStatus) :=
  ⟨{ source := art642P3
     methods := [.literal]
     supporting := [⟨art642P1, .relatedProvision, "第一款仅针对本单位产生的放射性废物贮存、处理规定无需取证例外。"⟩]
     conclusion := "禁止将放射性废物提供或者委托给无许可证的单位和个人贮存、处理、处置；按第3款文义，无许可证即触发禁止，不将第1款本单位废物例外直接移作第3款排除条件。"
     scopeNote := "本模型采用文义读法。受托方接收他人提供或委托的废物时，并非仅贮存、处理本单位产生的废物，第1款例外不能当然使受托方脱离第3款；将依法无需取证者排除出“无许可证”的体系读法另列为未定性候选，两者冲突时保持未定。不判断个案合同或罚则。"
     externalFacts := ["是否提供或委托放射性废物、目的是否为贮存处理处置、受托方是否持有许可证及是否属于仅处理本单位废物的例外情形。"] },
   fun f => entrustmentLiteralReading f⟩

/-- 第642条第3款两种解释读法并列对照，均未取得有权解释确认。 -/
@[legal_model] def wasteEntrustmentReadings :
    LegalModel (Interpretation.Candidate WasteOperatorFacts ×
      Interpretation.Candidate WasteOperatorFacts) :=
  ⟨{ source := art642P3
     methods := [.literal, .systematic]
     supporting := [⟨art642P1, .relatedProvision, "第一款规定仅贮存、处理本单位产生的放射性废物的无需取证例外。"⟩]
     conclusion := "第3款“无许可证”存在文义读法与体系读法：文义读法直接按无许可证触发禁止；体系读法将第1款依法无需取证者排除出该范围。"
     scopeNote := "仅并列比较两种读法，不选定何者；两者均未获有权解释确认，不作为立法缺陷。"
     externalFacts := ["是否提供或委托放射性废物、目的是否为贮存处理处置、受托方是否持证及是否属于无需取证的例外情形。"] },
   ({ id := "literal-no-license"
      provisionId := "cn_07_001:2026-08-15:642.3"
      methods := [.literal]
      basis := { kind := .statutoryText
                 sourceTitle := "生态环境法典第642条第3款"
                 scopeNote := "按“无许可证”文义直接适用，不将第1款例外移作第3款排除条件。" }
      status := .unverified
      applies := fun _ => True
      holds := fun f => entrustmentLiteralReading f = .established },
    { id := "systematic-exemption"
      provisionId := "cn_07_001:2026-08-15:642.3"
      methods := [.systematic]
      basis := { kind := .statutoryText
                 sourceTitle := "生态环境法典第642条第3款"
                 scopeNote := "将第1款无需取证例外纳入“无许可证”的体系理解。" }
      status := .unverified
      applies := fun _ => True
      holds := fun f => entrustmentSystematicReading f = .established })⟩

/-- 两种读法一致时取共同结果，分歧时保持未定。 -/
@[legal_model] def wasteEntrustmentConsensusModel :
    LegalModel (WasteOperatorFacts → FactStatus) :=
  ⟨{ source := art642P3
     methods := [.literal, .systematic]
     supporting := [⟨art642P1, .relatedProvision, "第一款规定仅贮存、处理本单位产生的放射性废物的无需取证例外。"⟩]
     conclusion := "第3款两种解释读法结果一致时取共同结果；结果不一致时保持未定，不单独选定任一读法。"
     scopeNote := "仅用于呈现解释读法分歧时的未定状态，不代替有权解释；不判断立法缺陷或罚则。"
     externalFacts := ["是否提供或委托放射性废物、目的是否为贮存处理处置、受托方是否持证及是否属于无需取证的例外情形。"] },
   fun f => entrustmentConsensus f⟩

/-- 例外只列贮存、处理，不含处置；从事处置即阻断无需取证例外。 -/
theorem exemption_blocked_by_disposal (f : WasteOperatorFacts)
    (hdisposes : f.disposes = .established) :
    operatorExempt f = .negated := by
  unfold operatorExempt
  have hnot : f.disposes.not = .negated := by simp [FactStatus.not, hdisposes]
  rw [hnot, and_neg_right]

/-- 仅贮存、处理本单位废物的专门单位无需许可证，未持证也不构成第2款违反。 -/
theorem own_waste_storage_treatment_exempt (f : WasteOperatorFacts)
    (hspec : f.specialized = .established)
    (hown : f.ownWasteOnly = .established)
    (hdisposes : f.disposes = .negated)
    (_hnoLicense : f.approvalAndLicense = .negated)
    (_hfollows : f.followsLicense = .established) :
    wasteOperatorLicensingModel.expected f = (.established, .negated, .negated) ∧
      wasteOperatorOperationModel.expected f = .negated := by
  have hexempt : operatorExempt f = .established := by
    unfold operatorExempt
    have hnot : f.disposes.not = .established := by simp [FactStatus.not, hdisposes]
    rw [hnot, hown]
    rfl
  have hreq : operatorLicenseRequired f = .negated := by
    unfold operatorLicenseRequired
    rw [hexempt, hspec]
    change FactStatus.established.and FactStatus.negated = FactStatus.negated
    exact and_neg_right .established
  have homit : operatorLicenseOmission f = .negated := by
    unfold operatorLicenseOmission
    rw [hreq, neg_and_left]
  have hviol : operatorOperationViolation f = .negated := by
    unfold operatorOperationViolation
    rw [hreq, neg_and_left]
  unfold wasteOperatorLicensingModel wasteOperatorOperationModel
  change (operatorExempt f, operatorLicenseRequired f, operatorLicenseOmission f) =
      (FactStatus.established, FactStatus.negated, FactStatus.negated) ∧
    operatorOperationViolation f = FactStatus.negated
  rw [hexempt, hreq, homit, hviol]
  exact ⟨rfl, rfl⟩

/-- 应取证而未取证即构成第1款取证义务未履行。 -/
theorem license_omission_iff (f : WasteOperatorFacts) :
    (wasteOperatorLicensingModel.expected f).2.2 = .established ↔
      f.specialized = .established ∧
        (f.ownWasteOnly = .negated ∨ f.disposes = .established) ∧
        f.approvalAndLicense = .negated := by
  unfold wasteOperatorLicensingModel operatorLicenseOmission operatorLicenseRequired
    operatorExempt
  simp only [FactStatus.and_eq_established_iff, not_est_iff, and_neg_iff,
    not_neg_iff]
  grind

/-- 第2款禁止：应取证而未取得，或者不按许可证要求从事活动。 -/
theorem operation_violation_iff (f : WasteOperatorFacts) :
    wasteOperatorOperationModel.expected f = .established ↔
      (f.specialized = .established ∧
        (f.ownWasteOnly = .negated ∨ f.disposes = .established)) ∧
      (f.approvalAndLicense = .negated ∨ f.followsLicense = .negated) := by
  unfold wasteOperatorOperationModel operatorOperationViolation operatorLicenseRequired
    operatorExempt
  simp only [FactStatus.and_eq_established_iff, not_est_iff, and_neg_iff,
    not_neg_iff]

/-- 本单位废物例外是否存在未核定时，不推定无证禁止成立。 -/
theorem operation_unknown_not_presumed (f : WasteOperatorFacts)
    (hspec : f.specialized = .established)
    (hown : f.ownWasteOnly = .undetermined)
    (hdisposes : f.disposes = .negated)
    (hnoLicense : f.approvalAndLicense = .negated)
    (_hfollows : f.followsLicense = .established) :
    wasteOperatorOperationModel.expected f = .undetermined := by
  have hexempt : operatorExempt f = .undetermined := by
    unfold operatorExempt
    have hnot : f.disposes.not = .established := by simp [FactStatus.not, hdisposes]
    rw [hnot, hown, FactStatus.and_established]
  have hreq : operatorLicenseRequired f = .undetermined := by
    unfold operatorLicenseRequired
    rw [hexempt, hspec]
    change FactStatus.established.and FactStatus.undetermined = FactStatus.undetermined
    exact FactStatus.established_and .undetermined
  have hviol : operatorOperationViolation f = .undetermined := by
    unfold operatorOperationViolation
    rw [hreq]
    have hinner : (f.approvalAndLicense.and f.followsLicense).not = .established := by
      rw [hnoLicense]
      change (FactStatus.negated.and f.followsLicense).not = .established
      rw [neg_and_left]
      rfl
    rw [hinner, FactStatus.and_established]
  unfold wasteOperatorOperationModel
  exact hviol

/-- 按第3款文义，提供或委托给无许可证方贮存、处理、处置即触发禁止。 -/
theorem entrustment_violation_iff (f : WasteOperatorFacts) :
    wasteEntrustmentModel.expected f = .established ↔
      f.providesWaste = .established ∧
        f.forStorageTreatmentDisposal = .established ∧
        f.recipientHasLicense = .negated := by
  unfold wasteEntrustmentModel entrustmentLiteralReading
  simp only [FactStatus.and_eq_established_iff, not_est_iff]

/-- 受托方持证时，文义读法、体系读法及读法合成均不触发第3款禁止。 -/
theorem licensed_recipient_permitted (f : WasteOperatorFacts)
    (hprovides : f.providesWaste = .established)
    (hpurpose : f.forStorageTreatmentDisposal = .established)
    (hlicense : f.recipientHasLicense = .established) :
    wasteEntrustmentModel.expected f = .negated ∧
      entrustmentSystematicReading f = .negated ∧
      wasteEntrustmentConsensusModel.expected f = .negated := by
  have hnot : f.recipientHasLicense.not = .negated := by
    simp [FactStatus.not, hlicense]
  have hlit : entrustmentLiteralReading f = .negated := by
    unfold entrustmentLiteralReading
    rw [hprovides, hpurpose, hnot]
    change FactStatus.established.and
      (FactStatus.established.and FactStatus.negated) = .negated
    simp only [and_neg_right]
  have hsys : entrustmentSystematicReading f = .negated := by
    unfold entrustmentSystematicReading
    rw [hprovides, hpurpose, hnot]
    change FactStatus.established.and
      (FactStatus.established.and (FactStatus.negated.and
        f.recipientLicenseExempt.not)) = .negated
    rw [neg_and_left]
    change FactStatus.established.and
      (FactStatus.established.and FactStatus.negated) = .negated
    simp only [and_neg_right]
  have hcons : wasteEntrustmentConsensusModel.expected f = .negated := by
    unfold wasteEntrustmentConsensusModel
    change entrustmentConsensus f = .negated
    unfold entrustmentConsensus
    simp [hlit, hsys]
  refine ⟨?_, hsys, hcons⟩
  unfold wasteEntrustmentModel
  change entrustmentLiteralReading f = .negated
  exact hlit

/-- 无许可证且受托方落入第1款例外时，文义读法成立而体系读法否定；两读法冲突保持未定。 -/
theorem entrustment_reading_conflict_undetermined (f : WasteOperatorFacts)
    (hprovides : f.providesWaste = .established)
    (hpurpose : f.forStorageTreatmentDisposal = .established)
    (hnoLicense : f.recipientHasLicense = .negated)
    (hexempt : f.recipientLicenseExempt = .established) :
    wasteEntrustmentModel.expected f = .established ∧
      entrustmentSystematicReading f = .negated ∧
      wasteEntrustmentConsensusModel.expected f = .undetermined := by
  have hnot : f.recipientHasLicense.not = .established := by
    simp [FactStatus.not, hnoLicense]
  have hexnot : f.recipientLicenseExempt.not = .negated := by
    simp [FactStatus.not, hexempt]
  have hlit : entrustmentLiteralReading f = .established := by
    unfold entrustmentLiteralReading
    rw [hprovides, hpurpose, hnot]
    rfl
  have hsys : entrustmentSystematicReading f = .negated := by
    unfold entrustmentSystematicReading
    rw [hprovides, hpurpose, hnot, hexnot]
    change FactStatus.established.and
      (FactStatus.established.and (FactStatus.established.and
        FactStatus.negated)) = .negated
    simp only [and_neg_right]
  have hcons : wasteEntrustmentConsensusModel.expected f = .undetermined := by
    unfold wasteEntrustmentConsensusModel
    change entrustmentConsensus f = .undetermined
    unfold entrustmentConsensus
    simp [hlit, hsys]
  refine ⟨?_, hsys, hcons⟩
  unfold wasteEntrustmentModel
  change entrustmentLiteralReading f = .established
  exact hlit

/-- 无许可证且例外是否成立未核定时，文义读法成立而体系读法未定；两读法冲突保持未定。 -/
theorem entrustment_unknown_exemption_open (f : WasteOperatorFacts)
    (hprovides : f.providesWaste = .established)
    (hpurpose : f.forStorageTreatmentDisposal = .established)
    (hnoLicense : f.recipientHasLicense = .negated)
    (hexempt : f.recipientLicenseExempt = .undetermined) :
    wasteEntrustmentModel.expected f = .established ∧
      entrustmentSystematicReading f = .undetermined ∧
      wasteEntrustmentConsensusModel.expected f = .undetermined := by
  have hlicNot : f.recipientHasLicense.not = .established := by
    simp [FactStatus.not, hnoLicense]
  have hexNot : f.recipientLicenseExempt.not = .undetermined := by
    simp [FactStatus.not, hexempt]
  have hlit : entrustmentLiteralReading f = .established := by
    unfold entrustmentLiteralReading
    rw [hprovides, hpurpose, hlicNot]
    rfl
  have hsys : entrustmentSystematicReading f = .undetermined := by
    unfold entrustmentSystematicReading
    rw [hprovides, hpurpose, hlicNot, hexNot]
    change FactStatus.established.and
      (FactStatus.established.and (FactStatus.established.and
        FactStatus.undetermined)) = FactStatus.undetermined
    simp only [FactStatus.established_and]
  have hcons : wasteEntrustmentConsensusModel.expected f = .undetermined := by
    unfold wasteEntrustmentConsensusModel
    change entrustmentConsensus f = .undetermined
    unfold entrustmentConsensus
    simp [hlit, hsys]
  refine ⟨?_, hsys, hcons⟩
  unfold wasteEntrustmentModel
  change entrustmentLiteralReading f = .established
  exact hlit

/-! ## 第 643 条：违反法律规定的跨境输入与过境转移禁止 -/

@[legal_source] def art643 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 643, "1"⟩
  quotation := "禁止违反法律规定将放射性废物和被放射性污染的物品输入中华人民共和国境内或者经中华人民共和国境内转移。"

@[legal_model] structure TransboundaryFacts where
  /-- 对象为放射性废物。 -/
  radioactiveWaste : FactStatus
  /-- 对象为被放射性污染的物品。 -/
  contaminatedItem : FactStatus
  /-- 输入中华人民共和国境内。 -/
  importedIntoPRC : FactStatus
  /-- 经中华人民共和国境内转移。 -/
  transferredThroughPRC : FactStatus
  /-- 该输入或者过境转移违反法律规定（含法律、行政法规另有规定的情形另核）。 -/
  violatesLaw : FactStatus

@[legal_model] def transboundaryModel :
    LegalModel (TransboundaryFacts → FactStatus) :=
  ⟨{ source := art643
     methods := [.literal, .systematic]
     conclusion := "第643条禁止的是“违反法律规定”的输入或经境内转移，并非一切跨境输入与过境转移；放射性废物与被放射性污染的物品均为对象。"
     scopeNote := "“违反法律规定”作为独立要件，不将本条读成绝对禁止；是否符合法律、行政法规另有规定由外部核定。不判断具体进出境手续、海关监管或处罚。"
     externalFacts := ["对象是否为放射性废物或被放射性污染的物品、是否输入境内或经境内转移、该行为是否违反法律规定。"] },
   fun f =>
     (f.radioactiveWaste.or f.contaminatedItem).and
       ((f.importedIntoPRC.or f.transferredThroughPRC).and f.violatesLaw)⟩

theorem transboundary_prohibition_iff (f : TransboundaryFacts) :
    transboundaryModel.expected f = .established ↔
      (f.radioactiveWaste = .established ∨ f.contaminatedItem = .established) ∧
        (f.importedIntoPRC = .established ∨ f.transferredThroughPRC = .established) ∧
        f.violatesLaw = .established := by
  unfold transboundaryModel
  simp only [FactStatus.and_eq_established_iff, or_est_iff]

/-- 法律评价为不违反规定时，即使对象和行为事实成立，也不触发第643条禁止。 -/
theorem lawful_import_or_transit_not_prohibited (f : TransboundaryFacts)
    (hlawful : f.violatesLaw = .negated) :
    transboundaryModel.expected f = .negated := by
  unfold transboundaryModel
  simp only [hlawful, and_neg_right]

/-- 违反法律规定这一要件未核定时，保持未定，不推定违法。 -/
theorem unknown_lawfulness_open (f : TransboundaryFacts)
    (hobject : f.radioactiveWaste = .established)
    (himport : f.importedIntoPRC = .established)
    (hlaw : f.violatesLaw = .undetermined) :
    transboundaryModel.expected f = .undetermined := by
  unfold transboundaryModel
  change (f.radioactiveWaste.or f.contaminatedItem).and
    ((f.importedIntoPRC.or f.transferredThroughPRC).and f.violatesLaw) = .undetermined
  have hobj : f.radioactiveWaste.or f.contaminatedItem = .established := by
    rw [or_est_iff]
    exact Or.inl hobject
  have hact : f.importedIntoPRC.or f.transferredThroughPRC = .established := by
    rw [or_est_iff]
    exact Or.inl himport
  rw [hobj, hact, hlaw]
  change FactStatus.established.and
    (FactStatus.established.and FactStatus.undetermined) = FactStatus.undetermined
  simp only [FactStatus.established_and]

/-- 既未输入境内也未经境内转移时，不触发第643条禁止。 -/
theorem no_transfer_no_prohibition (f : TransboundaryFacts)
    (himport : f.importedIntoPRC = .negated)
    (htransfer : f.transferredThroughPRC = .negated) :
    transboundaryModel.expected f = .negated := by
  unfold transboundaryModel
  change (f.radioactiveWaste.or f.contaminatedItem).and
    ((f.importedIntoPRC.or f.transferredThroughPRC).and f.violatesLaw) = .negated
  have hact : f.importedIntoPRC.or f.transferredThroughPRC = .negated := by
    rw [FactStatus.or_eq_negated_iff]
    exact ⟨himport, htransfer⟩
  rw [hact, neg_and_left, and_neg_right]

-- 对照双语映射的条款顺序，防止规则结果未变而法源定位错移。
example :
    [art606P1, art610, art618P1, art623P1, art625, art639P1, art639P2,
      art639P3, art642P1, art642P2, art642P3, art643].map
      (fun src => (src.provision.article, src.provision.paragraph)) =
    [(ArticleId.ordinary 606, "1"), (ArticleId.ordinary 610, "1"),
      (ArticleId.ordinary 618, "1"), (ArticleId.ordinary 623, "1"),
      (ArticleId.ordinary 625, "1"), (ArticleId.ordinary 639, "1"),
      (ArticleId.ordinary 639, "2"), (ArticleId.ordinary 639, "3"),
      (ArticleId.ordinary 642, "1"), (ArticleId.ordinary 642, "2"),
      (ArticleId.ordinary 642, "3"), (ArticleId.ordinary 643, "1")] := by
  decide

end CnLaw.Semantics.Ecology.EcologicalCode.RadioactivePollution
