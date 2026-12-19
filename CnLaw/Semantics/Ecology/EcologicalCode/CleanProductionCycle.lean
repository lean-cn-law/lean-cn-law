import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》清洁生产与资源循环专题语义模块

《中华人民共和国生态环境法典》（`cn_07_001`）自 2026-08-15 起施行。
本模块逐字核验并建模清洁生产审核与废弃物循环利用领域的下列可判定义务或禁止：

- 第973条第3款：产品包装合理、遵守限制过度包装强制性标准、减少包装性废弃物、
  不得过度包装，以及包装材质、结构和成本与内装产品相适应；
- 第974条：电子商务、快递、外卖等行业减少包装物使用、优先采用可重复使用或
  易回收利用包装物并积极回收利用的义务及行业范围边界；
- 第976条第2款：企业对生产过程中产生的工业废弃物按照国家规定进行综合利用的义务；
- 第977条第1款、第2款：强制回收名录产品和包装物的回收、利用与无害化处置义务，
  以及受托方依照有关法律、行政法规和合同约定负责回收、利用、处置的触发关系；
- 第979条第2款：风电、光伏发电建设运营企业对退役设备自行处理或者委托具备条件
  企业进行循环利用、无害化处置的义务；
- 第980条第2款：不具备综合利用条件的企业向具备条件的生产经营者提供生产废弃物的义务；
- 第987条第2款：对特定产品拆解、处置或者再利用时禁止使用国家明令淘汰或者
  不符合生态环境保护要求的落后拆解加工技术、工艺和设备；
- 第989条第2款：再制造产品和翻新产品的质量合规与显著位置标识义务。

共同口径：事实状态沿用 `FactStatus`，未查明保留 `undetermined`，不当作否定；
模型只核各条所列积极条件、义务要件或禁止要件，不推定行政许可、行政处罚、民事责任
或跨条竞合结论；开放概念、转致其他法律规范的内容和名录识别均留由外部事实核定。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.CleanProductionCycle
open CnLaw CnLaw.Organization

/-! ## 法源原文（逐字引用 `lexifina/china-law@8cfb75c` 锚点文本） -/

@[legal_source] def art973p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 973, "3"⟩
  quotation := "生产经营者对产品的包装应当合理，遵守限制商品过度包装的强制性标准，减少包装性废弃物的产生，不得进行过度包装。包装的材质、结构和成本应当与内装产品的质量、规格和成本相适应。"

@[legal_source] def art974 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 974, "1"⟩
  quotation := "电子商务、快递、外卖等行业应当减少包装物的使用，优先采用可重复使用、易回收利用的包装物，并积极回收利用。县级以上地方人民政府商务、邮政管理等有关部门应当加强监督管理。"

@[legal_source] def art976p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 976, "2"⟩
  quotation := "企业应当按照国家规定，对生产过程中产生的粉煤灰、煤矸石、磷石膏、赤泥、尾矿、废石、废料、废气等工业废弃物进行综合利用。"

@[legal_source] def art977p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 977, "1"⟩
  quotation := "生产、进口、销售依法列入强制回收名录的产品和包装物的企业，应当按照国家规定对该产品和包装物进行回收。对其中可以利用的，由企业负责利用；对因不具备技术经济条件而不适合利用的，由企业负责无害化处置。"

@[legal_source] def art977p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 977, "2"⟩
  quotation := "对前款规定的废弃产品或者包装物，生产者委托销售者或者其他组织进行回收，或者委托废弃物利用、处置企业进行利用、处置的，受托方应当依照有关法律、行政法规的规定和合同的约定负责回收或者利用、处置。"

@[legal_source] def art977p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 977, "3"⟩
  quotation := "强制回收的产品和包装物的名录及管理办法，由国务院发展改革部门会同有关部门制定。"

@[legal_source] def art979p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 979, "2"⟩
  quotation := "从事风电、光伏发电建设运营的企业，应当自行或者委托具备条件的企业对退役风电机组叶片、光伏组件等进行循环利用或者无害化处置。"

@[legal_source] def art980p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 980, "2"⟩
  quotation := "企业对生产过程中产生的废弃物不具备综合利用条件的，应当提供给具备条件的生产经营者进行综合利用。"

@[legal_source] def art987p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 987, "2"⟩
  quotation := "对废弃电器电子产品、报废机动车船和飞机、废轮胎、废铅蓄电池、废旧动力电池等特定产品进行拆解、处置或者再利用，应当符合本法和《中华人民共和国循环经济促进法》等有关法律法规的规定，禁止使用国家明令淘汰或者不符合生态环境保护要求的落后拆解加工技术、工艺和设备。"

@[legal_source] def art989p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 989, "2"⟩
  quotation := "再制造产品和翻新产品的质量应当符合国家规定的标准，并在显著位置标识为再制造产品或者翻新产品。"

/-! ## 第973条第3款：产品包装义务与过度包装禁止 -/

/-- 第973条第3款所需的包装事实。`excessivePackaging` 为外部核定的「过度包装」，
不直接等同于违反强制性标准；`mandatoryStandardCompliant` 单独表示限制商品过度包装
强制性标准的遵守情况。 -/
@[legal_model] structure PackagingFacts where
  producerOrOperator : FactStatus
  excessivePackaging : FactStatus
  packagingReasonable : FactStatus
  mandatoryStandardCompliant : FactStatus
  reducesPackagingWaste : FactStatus
  materialAdapted : FactStatus
  structureAdapted : FactStatus
  costAdapted : FactStatus
  deriving DecidableEq, Repr

/-- 第973条第3款输出两项独立判断：
第一项为「不得进行过度包装」禁止的违反状态；第二项为包装合理、遵守强制性标准、
减少包装性废弃物以及材质、结构、成本相适应等积极义务的违反状态。
生产者或经营者身份未成立时两项均不成立；事实未查明时保留未定。 -/
@[legal_model] def packagingRule :
    LegalModel (PackagingFacts → FactStatus × FactStatus) :=
  ⟨{ source := art973p3
     methods := [.literal]
     conclusion := "生产经营者对产品包装应当合理，遵守限制商品过度包装的强制性标准，减少包装性废弃物的产生，不得进行过度包装，且包装的材质、结构和成本应当与内装产品的质量、规格和成本相适应。模型分别判断过度包装禁止的违反与积极包装义务的违反；二者以生产者或经营者身份成立为前提，未查明的事实保持未定。"
     scopeNote := "仅核第973条第3款的生产经营者包装义务与过度包装禁止；不判断第973条第1款鼓励、第2款标准制定职责、第4款行政监督管理，也不判断具体强制性标准内容或行政处罚。"
     assumptions := ["「过度包装」由外部核定，不以违反强制性标准替代；违反强制性标准与过度包装可以分别成立。", "包装合理、减少包装性废弃物及材质、结构和成本相适应均按独立要件并列，未将「应当合理」限缩为单一数值标准。"]
     externalFacts := ["主体是否为生产经营者；包装是否构成过度包装；包装是否合理；是否遵守限制商品过度包装的强制性标准；是否减少包装性废弃物的产生；包装材质、结构和成本是否分别与内装产品的质量、规格和成本相适应。"] },
   fun x =>
     let positiveSatisfied :=
       x.packagingReasonable.and (x.mandatoryStandardCompliant.and
         (x.reducesPackagingWaste.and (x.materialAdapted.and
           (x.structureAdapted.and x.costAdapted))))
     (x.producerOrOperator.and x.excessivePackaging,
       x.producerOrOperator.and positiveSatisfied.not)⟩

theorem packagingRule_prohibition_iff (x : PackagingFacts) :
    (packagingRule.expected x).1 = .established ↔
      x.producerOrOperator = .established ∧ x.excessivePackaging = .established := by
  simp [packagingRule, FactStatus.and_eq_established_iff]

/-- 任一积极包装要件明确未满足即成立积极义务违反；各要件未查明时不推定违反。 -/
theorem packagingRule_positiveBreach_iff (x : PackagingFacts) :
    (packagingRule.expected x).2 = .established ↔
      x.producerOrOperator = .established ∧
        (x.packagingReasonable = .negated ∨
          x.mandatoryStandardCompliant = .negated ∨
          x.reducesPackagingWaste = .negated ∨
          x.materialAdapted = .negated ∨
          x.structureAdapted = .negated ∨
          x.costAdapted = .negated) := by
  have hand : ∀ a b : FactStatus,
      a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  have hnot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  simp [packagingRule, FactStatus.and_eq_established_iff, hnot, hand]

/-- 仅明确违反限制过度包装强制性标准、而「过度包装」本身尚未核定、其余积极要件亦
未查明时：积极义务违反成立，但不得仅由标准违反推定过度包装禁止当然成立。 -/
theorem packagingRule_standard_breach_alone (x : PackagingFacts)
    (hsubject : x.producerOrOperator = .established)
    (hstd : x.mandatoryStandardCompliant = .negated)
    (hreasonable : x.packagingReasonable = .undetermined)
    (hreduce : x.reducesPackagingWaste = .undetermined)
    (hmaterial : x.materialAdapted = .undetermined)
    (hstructure : x.structureAdapted = .undetermined)
    (hcost : x.costAdapted = .undetermined)
    (hexcessive : x.excessivePackaging = .undetermined) :
    (packagingRule.expected x).2 = .established ∧
    (packagingRule.expected x).1 = .undetermined := by
  simp [packagingRule, hsubject, hstd, hreasonable, hreduce, hmaterial,
    hstructure, hcost, hexcessive, FactStatus.and, FactStatus.not]

/-! ## 第974条：电子商务、快递、外卖等行业包装减量义务 -/

/-- 第974条所需事实。`coveredSectorOperator` 涵盖电子商务、快递、外卖等行业经营者，
「等」的开放外延由外部核定；三项措施均属第二句「应当」支配的并列要求。 -/
@[legal_model] structure PackagingReductionFacts where
  coveredSectorOperator : FactStatus
  reducesPackagingUse : FactStatus
  prefersReusableOrRecyclable : FactStatus
  activelyRecycles : FactStatus
  deriving DecidableEq, Repr

/-- 第974条输出行业范围与管理义务违反状态；有关部门的监督管理职责不属于本条
私人主体义务，未纳入私人违反判断。 -/
@[legal_model] def packagingReduction :
    LegalModel (PackagingReductionFacts → FactStatus × FactStatus) :=
  ⟨{ source := art974
     methods := [.literal]
     conclusion := "电子商务、快递、外卖等行业经营者应当减少包装物使用，优先采用可重复使用、易回收利用的包装物，并积极回收利用。行业范围成立且任一要求明确未满足时义务违反成立；范围外经营者不因本条成立违反。"
     scopeNote := "仅核第974条前段行业经营者包装减量、优先采用与回收利用要求及其行业范围边界；不判断后段县级以上地方人民政府商务、邮政管理等部门的监督管理职责，也不判断具体罚则。"
     assumptions := ["「优先采用」「积极回收利用」按原文「应当」支配的并列义务处理，但其履行程度与比较基准留由外部事实核定，不预设数量阈值。"]
     externalFacts := ["经营者是否属于电子商务、快递、外卖等行业；是否减少包装物的使用；是否优先采用可重复使用、易回收利用的包装物；是否积极回收利用。"] },
   fun x =>
     let dutiesMet :=
       x.reducesPackagingUse.and
         (x.prefersReusableOrRecyclable.and x.activelyRecycles)
     (x.coveredSectorOperator,
       x.coveredSectorOperator.and dutiesMet.not)⟩

theorem packagingReduction_breach_iff (x : PackagingReductionFacts) :
    (packagingReduction.expected x).2 = .established ↔
      x.coveredSectorOperator = .established ∧
        (x.reducesPackagingUse = .negated ∨
          x.prefersReusableOrRecyclable = .negated ∨
          x.activelyRecycles = .negated) := by
  have hand : ∀ a b : FactStatus,
      a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  have hnot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  simp [packagingReduction, FactStatus.and_eq_established_iff, hnot, hand]

/-- 不属于电子商务、快递、外卖等行业范围的经营者，不因第974条当然承担本条义务。 -/
theorem packagingReduction_outside_sector (x : PackagingReductionFacts)
    (h : x.coveredSectorOperator = .negated) :
    (packagingReduction.expected x).2 = .negated := by
  simp [packagingReduction, h, FactStatus.and]

/-- 行业范围成立但三项要求均未查明时，保持未定，不推定已履行也不推定违反。 -/
theorem packagingReduction_unknown_not_breach (x : PackagingReductionFacts)
    (hcovered : x.coveredSectorOperator = .established)
    (hreduce : x.reducesPackagingUse = .undetermined)
    (hprefer : x.prefersReusableOrRecyclable = .undetermined)
    (hrecycle : x.activelyRecycles = .undetermined) :
    (packagingReduction.expected x).2 = .undetermined := by
  simp [packagingReduction, hcovered, hreduce, hprefer, hrecycle,
    FactStatus.and, FactStatus.not]

/-! ## 第976条第2款：工业废弃物综合利用义务 -/

/-- 第976条第2款所需事实。`productionIndustrialWaste` 涵盖生产过程中产生的粉煤灰、
煤矸石、磷石膏、赤泥、尾矿、废石、废料、废气等工业废弃物，「等」的外延由外部核定；
`compliesWithStateUtilizationRules` 表示按国家规定实施综合利用。 -/
@[legal_model] structure IndustrialUtilizationFacts where
  enterprise : FactStatus
  productionIndustrialWaste : FactStatus
  compliesWithStateUtilizationRules : FactStatus
  deriving DecidableEq, Repr

/-- 第976条第2款义务仅在企业于生产过程中产生工业废弃物时触发，并以按国家规定
综合利用为履行标准。 -/
@[legal_model] def industrialUtilization :
    LegalModel (IndustrialUtilizationFacts → FactStatus × FactStatus) :=
  ⟨{ source := art976p2
     methods := [.literal]
     conclusion := "企业应当按照国家规定，对生产过程中产生的粉煤灰、煤矸石、磷石膏、赤泥、尾矿、废石、废料、废气等工业废弃物进行综合利用。主体为企业且产生该类工业废弃物时义务范围成立；未按国家规定综合利用时违反成立，事实未查明时保持未定。"
     scopeNote := "仅核第976条第2款企业工业废弃物综合利用义务及其触发边界；不判断第976条第1款余热、余压、废水、废液综合利用，不判断具体国家规定内容或罚则。"
     assumptions := ["「等工业废弃物」的开放外延由外部核定；不把生活废弃物、建筑垃圾或非生产过程中产生的废弃物当然纳入本款。", "「按照国家规定」作为履行标准，不在模型内替具体国家规定作实体判断。"]
     externalFacts := ["主体是否为企业；是否在生产过程中产生列入本条范围的工业废弃物；是否按国家规定进行综合利用。"] },
   fun x =>
     let scope := x.enterprise.and x.productionIndustrialWaste
     (scope, scope.and x.compliesWithStateUtilizationRules.not)⟩

theorem industrialUtilization_breach_iff (x : IndustrialUtilizationFacts) :
    (industrialUtilization.expected x).2 = .established ↔
      x.enterprise = .established ∧
      x.productionIndustrialWaste = .established ∧
      x.compliesWithStateUtilizationRules = .negated := by
  have hnot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  simp [industrialUtilization, FactStatus.and_eq_established_iff, hnot]
  constructor
  · intro h; exact ⟨h.1.1, h.1.2, h.2⟩
  · intro h; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

/-- 企业未在生产过程中产生该类工业废弃物时，第976条第2款义务范围不成立，
违反亦不成立；是否另负其他条款义务不在本模型内。 -/
theorem industrialUtilization_no_production_waste (x : IndustrialUtilizationFacts)
    (h : x.productionIndustrialWaste = .negated) :
    (industrialUtilization.expected x).1 = .negated ∧
    (industrialUtilization.expected x).2 = .negated := by
  have handNegR : ∀ a : FactStatus, a.and .negated = .negated := by
    intro a; cases a <;> rfl
  have handNegL : ∀ a : FactStatus, FactStatus.and .negated a = .negated := by
    intro a; cases a <;> rfl
  simp [industrialUtilization, h, handNegR, handNegL]

/-! ## 第977条：强制回收名录产品、包装物回收与委托责任 -/

/-- 第977条第1款所需事实。回收、利用与无害化处置三项义务均以企业属于
生产、进口、销售依法列入强制回收名录的产品和包装物的企业为前提。 -/
@[legal_model] structure MandatoryRecyclingFacts where
  coveredEnterprise : FactStatus
  listedCatalogItem : FactStatus
  recycledPerStateRules : FactStatus
  usable : FactStatus
  enterpriseUtilized : FactStatus
  lacksTechnicalEconomicConditions : FactStatus
  unsuitableForUtilization : FactStatus
  enterpriseHarmlessDisposed : FactStatus
  deriving DecidableEq, Repr

/-- 第977条第1款输出范围与三项独立违反状态：按国家规定回收、可利用时负责利用、
因不具备技术经济条件而不适合利用时负责无害化处置。名录识别由外部核定。 -/
@[legal_model] def mandatoryRecycling :
    LegalModel (MandatoryRecyclingFacts → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art977p1
     methods := [.literal, .systematic]
     supporting :=
       [⟨art977p3, .relatedProvision,
          "同版第977条第3款规定强制回收的产品和包装物的名录及管理办法由国务院发展改革部门会同有关部门制定，故是否列入名录及具体管理办法由外部核定。"⟩]
     conclusion := "生产、进口、销售依法列入强制回收名录的产品和包装物的企业，应按国家规定回收该产品和包装物；其中可以利用的由企业负责利用；因不具备技术经济条件而不适合利用的由企业负责无害化处置。模型分别判断三项义务违反，未将「不具备技术经济条件」与「不适合利用」合并为单一条件。"
     scopeNote := "仅核第977条第1款三类企业主体的回收、利用、无害化处置义务及触发条件；不判断名录制定、具体管理办法、是否免除生产者最终责任或行政处罚。"
     assumptions := ["「因不具备技术经济条件而不适合利用」按原因与不适合性两项要件并列处理，二者缺一不当然触发无害化处置义务分支。", "「可以利用」与「不适合利用」分别由外部事实核定，不从企业未利用反推属于可利用或不适合利用。"]
     externalFacts := ["企业是否属于生产、进口、销售名录产品和包装物的企业；产品或者包装物是否列入强制回收名录；是否按国家规定回收；是否属于可以利用；是否不具备技术经济条件；是否不适合利用；是否由企业负责利用或者无害化处置。"] },
   fun x =>
     let scope := x.coveredEnterprise.and x.listedCatalogItem
     let recyclingBreach := scope.and x.recycledPerStateRules.not
     let utilizationBreach :=
       scope.and (x.usable.and x.enterpriseUtilized.not)
     let disposalBreach :=
       scope.and (x.lacksTechnicalEconomicConditions.and
         (x.unsuitableForUtilization.and x.enterpriseHarmlessDisposed.not))
     (scope, recyclingBreach, utilizationBreach, disposalBreach)⟩

theorem mandatoryRecycling_scope_iff (x : MandatoryRecyclingFacts) :
    (mandatoryRecycling.expected x).1 = .established ↔
      x.coveredEnterprise = .established ∧ x.listedCatalogItem = .established := by
  simp [mandatoryRecycling, FactStatus.and_eq_established_iff]

/-- 三项义务的违反要件各自独立：回收以未按国家规定回收为准；利用以可利用且
企业未负责利用为准；无害化处置以不具备技术经济条件且不适合利用且企业未处置为准。 -/
theorem mandatoryRecycling_breach_iff (x : MandatoryRecyclingFacts) :
    ((mandatoryRecycling.expected x).2.1 = .established ↔
      x.coveredEnterprise = .established ∧
      x.listedCatalogItem = .established ∧
      x.recycledPerStateRules = .negated) ∧
    ((mandatoryRecycling.expected x).2.2.1 = .established ↔
      x.coveredEnterprise = .established ∧
      x.listedCatalogItem = .established ∧
      x.usable = .established ∧
      x.enterpriseUtilized = .negated) ∧
    ((mandatoryRecycling.expected x).2.2.2 = .established ↔
      x.coveredEnterprise = .established ∧
      x.listedCatalogItem = .established ∧
      x.lacksTechnicalEconomicConditions = .established ∧
      x.unsuitableForUtilization = .established ∧
      x.enterpriseHarmlessDisposed = .negated) := by
  have hnot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  refine ⟨?_, ?_, ?_⟩
  · simp only [mandatoryRecycling, FactStatus.and_eq_established_iff, hnot]
    constructor
    · intro h; exact ⟨h.1.1, h.1.2, h.2⟩
    · intro h; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  · simp only [mandatoryRecycling, FactStatus.and_eq_established_iff, hnot]
    constructor
    · rintro ⟨⟨hA, hB⟩, ⟨hC, hD⟩⟩
      exact ⟨hA, hB, hC, hD⟩
    · rintro ⟨hA, hB, hC, hD⟩
      exact ⟨⟨hA, hB⟩, ⟨hC, hD⟩⟩
  · simp only [mandatoryRecycling, FactStatus.and_eq_established_iff, hnot]
    constructor
    · rintro ⟨⟨hA, hB⟩, hC, hD, hE⟩
      exact ⟨hA, hB, hC, hD, hE⟩
    · rintro ⟨hA, hB, hC, hD, hE⟩
      exact ⟨⟨hA, hB⟩, hC, hD, hE⟩

/-- 「可以利用」未查明时，即使企业未实施利用，也不能推定利用义务违反成立。 -/
theorem mandatoryRecycling_utilization_unknown_usable (x : MandatoryRecyclingFacts)
    (hcovered : x.coveredEnterprise = .established)
    (hlisted : x.listedCatalogItem = .established)
    (husable : x.usable = .undetermined)
    (hutilized : x.enterpriseUtilized = .negated) :
    (mandatoryRecycling.expected x).2.2.1 = .undetermined := by
  simp [mandatoryRecycling, hcovered, hlisted, husable, hutilized,
    FactStatus.and, FactStatus.not]

/-- 不具备技术经济条件已经成立但不适合利用尚未查明时，无害化处置义务违反
保持未定，不提前推定违反。 -/
theorem mandatoryRecycling_disposal_requires_both (x : MandatoryRecyclingFacts)
    (hcovered : x.coveredEnterprise = .established)
    (hlisted : x.listedCatalogItem = .established)
    (hlacks : x.lacksTechnicalEconomicConditions = .established)
    (hunsuitable : x.unsuitableForUtilization = .undetermined)
    (hdisposed : x.enterpriseHarmlessDisposed = .negated) :
    (mandatoryRecycling.expected x).2.2.2 = .undetermined := by
  simp [mandatoryRecycling, hcovered, hlisted, hlacks, hunsuitable,
    hdisposed, FactStatus.and, FactStatus.not]

/-- 第977条第2款委托回收或者委托利用、处置的事实。内容要件指向有关法律、
行政法规和合同约定，故其责任基础与履行情况均留由外部核定。 -/
@[legal_model] structure EntrustedRecyclingFacts where
  entrustedForRecycling : FactStatus
  entrustedForUtilizationOrDisposal : FactStatus
  externalBasisAndResponsibilityEstablished : FactStatus
  entrustedPartyPerformed : FactStatus
  deriving DecidableEq, Repr

/-- 第977条第2款：生产者委托回收或者委托利用、处置时，受托方依照有关法律、
行政法规和合同约定负责相应事项。模型只判断受托方责任的触发与未履行状态，
不替被转致的法律或者合同作实体判断。 -/
@[legal_model] def entrustedRecycling :
    LegalModel (EntrustedRecyclingFacts → FactStatus × FactStatus) :=
  ⟨{ source := art977p2
     methods := [.literal, .systematic]
     conclusion := "生产者委托销售者或者其他组织回收，或者委托废弃物利用、处置企业进行利用、处置的，受托方应当依照有关法律、行政法规的规定和合同的约定负责回收或者利用、处置。委托关系存在且外部责任基础成立而未履行时，受托方义务违反成立；无委托关系时不因本款触发受托方义务。"
     scopeNote := "仅核第977条第2款受托方义务的委托触发与未履行状态；不判断有关法律、行政法规的具体内容、合同效力或违约责任，也不判断委托是否免除生产者第1款责任。"
     assumptions := ["委托回收与委托利用、处置作为两类并列触发路径；受托方责任内容须由有关法律、行政法规和合同约定核定，不以委托事实单独替代外部依据。"]
     externalFacts := ["是否存在委托销售者或者其他组织回收，或者委托废弃物利用、处置企业利用、处置；有关法律、行政法规和合同约定是否建立受托方相应责任；受托方是否履行。"] },
   fun x =>
     let entrustmentScope :=
       x.entrustedForRecycling.or x.entrustedForUtilizationOrDisposal
     let breach :=
       entrustmentScope.and
         (x.externalBasisAndResponsibilityEstablished.and
           x.entrustedPartyPerformed.not)
     (entrustmentScope, breach)⟩

theorem entrustedRecycling_breach_iff (x : EntrustedRecyclingFacts) :
    (entrustedRecycling.expected x).2 = .established ↔
      (x.entrustedForRecycling = .established ∨
        x.entrustedForUtilizationOrDisposal = .established) ∧
      x.externalBasisAndResponsibilityEstablished = .established ∧
      x.entrustedPartyPerformed = .negated := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  have hnot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  simp [entrustedRecycling, FactStatus.and_eq_established_iff, hor, hnot]

/-- 委托关系存在但有关法律、行政法规和合同约定是否建立受托方责任尚未查明时，
即使受托方未实施回收、利用或处置，也不能依本款直接认定违反。 -/
theorem entrustedRecycling_external_basis_unknown (x : EntrustedRecyclingFacts)
    (hentrusted : x.entrustedForRecycling = .established)
    (hbasis : x.externalBasisAndResponsibilityEstablished = .undetermined)
    (hperformed : x.entrustedPartyPerformed = .negated) :
    (entrustedRecycling.expected x).2 = .undetermined := by
  simp [entrustedRecycling, hentrusted, hbasis, hperformed,
    FactStatus.and, FactStatus.or, FactStatus.not]

/-! ## 第979条第2款：风电、光伏发电退役设备处理义务 -/

/-- 第979条第2款所需事实。`retiredEquipmentCovered` 涵盖退役风电机组叶片、
光伏组件等退役设备，「等」的外延由外部核定。 -/
@[legal_model] structure DecommissionedEquipmentFacts where
  windOrSolarBuildOperateEnterprise : FactStatus
  retiredEquipmentCovered : FactStatus
  selfHandled : FactStatus
  entrusted : FactStatus
  entrustedQualified : FactStatus
  recycled : FactStatus
  harmlessDisposed : FactStatus
  deriving DecidableEq, Repr

/-- 第979条第2款：从事风电、光伏发电建设运营的企业对退役设备可以自行处理，
也可以委托具备条件的企业处理，处理方式为循环利用或者无害化处置。 -/
@[legal_model] def decommissionedEquipment :
    LegalModel (DecommissionedEquipmentFacts → FactStatus × FactStatus) :=
  ⟨{ source := art979p2
     methods := [.literal]
     conclusion := "从事风电、光伏发电建设运营的企业应当自行或者委托具备条件的企业对退役风电机组叶片、光伏组件等退役设备进行循环利用或者无害化处置。企业主体与退役设备范围成立，且未完成自行处理或者合格受托处理，或者未实施循环利用、无害化处置时，义务违反成立。"
     scopeNote := "仅核第979条第2款风电、光伏发电建设运营企业退役设备处理义务；不判断第979条第1款制度建设、第3款新型基础设施，也不判断具体「具备条件」资质标准或处罚。"
     assumptions := ["自行处理与「委托具备条件的企业」按并列合法路径处理；委托不具备条件企业的，不能以委托路径满足本条要求。", "循环利用与无害化处置按并列择一处理；「等」退役设备外延由外部核定。"]
     externalFacts := ["主体是否为从事风电、光伏发电建设运营的企业；设备是否属于退役风电机组叶片、光伏组件等；是否自行处理；是否委托；受托企业是否具备条件；是否实施循环利用或者无害化处置。"] },
   fun x =>
     let scope :=
       x.windOrSolarBuildOperateEnterprise.and x.retiredEquipmentCovered
     let validHandler :=
       x.selfHandled.or (x.entrusted.and x.entrustedQualified)
     let disposition := x.recycled.or x.harmlessDisposed
     (scope, scope.and (validHandler.and disposition).not)⟩

theorem decommissionedEquipment_breach_iff (x : DecommissionedEquipmentFacts) :
    (decommissionedEquipment.expected x).2 = .established ↔
      (x.windOrSolarBuildOperateEnterprise = .established ∧
        x.retiredEquipmentCovered = .established) ∧
      ((x.selfHandled = .negated ∧
          (x.entrusted = .negated ∨ x.entrustedQualified = .negated)) ∨
        (x.recycled = .negated ∧ x.harmlessDisposed = .negated)) := by
  have hand : ∀ a b : FactStatus,
      a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  have horNeg : ∀ a b : FactStatus,
      a.or b = .negated ↔ a = .negated ∧ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  have hnot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  simp [decommissionedEquipment, FactStatus.and_eq_established_iff,
    hand, horNeg, hnot]

/-- 企业自行处理且实施循环利用时，即使未委托或者受托情况未查明，也已完成本条要求。 -/
theorem decommissionedEquipment_self_route (x : DecommissionedEquipmentFacts)
    (henterprise : x.windOrSolarBuildOperateEnterprise = .established)
    (hretired : x.retiredEquipmentCovered = .established)
    (hself : x.selfHandled = .established)
    (hrecycled : x.recycled = .established) :
    (decommissionedEquipment.expected x).2 = .negated := by
  simp [decommissionedEquipment, henterprise, hretired, hself, hrecycled,
    FactStatus.and, FactStatus.or, FactStatus.not]

/-- 企业未自行处理而委托不具备条件的企业，即使已完成循环利用或者无害化处置，
也不能满足第979条第2款「委托具备条件的企业」要求。 -/
theorem decommissionedEquipment_entrust_must_be_qualified
    (x : DecommissionedEquipmentFacts)
    (henterprise : x.windOrSolarBuildOperateEnterprise = .established)
    (hretired : x.retiredEquipmentCovered = .established)
    (hself : x.selfHandled = .negated)
    (hentrusted : x.entrusted = .established)
    (hqualified : x.entrustedQualified = .negated)
    (hrecycled : x.recycled = .established)
    (hharmless : x.harmlessDisposed = .established) :
    (decommissionedEquipment.expected x).2 = .established := by
  simp [decommissionedEquipment, henterprise, hretired, hself, hentrusted,
    hqualified, hrecycled, hharmless, FactStatus.and, FactStatus.or,
    FactStatus.not]

/-! ## 第980条第2款：不具备综合利用条件企业的提供义务 -/

/-- 第980条第2款所需事实。触发要件为企业对生产过程中产生的废弃物不具备综合利用
条件；履行方式为提供给具备条件的生产经营者进行综合利用。 -/
@[legal_model] structure IndustrialWasteHandoverFacts where
  enterprise : FactStatus
  productionProcessWaste : FactStatus
  lacksComprehensiveUtilizationConditions : FactStatus
  provided : FactStatus
  recipientQualified : FactStatus
  recipientUtilizes : FactStatus
  deriving DecidableEq, Repr

/-- 第980条第2款：仅在企业的生产废弃物且不具备综合利用条件同时成立时触发提供义务；
企业具备条件时不因本条负提供义务。 -/
@[legal_model] def industrialWasteHandover :
    LegalModel (IndustrialWasteHandoverFacts → FactStatus × FactStatus) :=
  ⟨{ source := art980p2
     methods := [.literal]
     conclusion := "企业对生产过程中产生的废弃物不具备综合利用条件的，应当提供给具备条件的生产经营者进行综合利用。企业、生产废弃物和不具备综合利用条件三项同时成立时触发义务；未提供、提供对象不具备条件或者未实施综合利用时，义务违反成立。"
     scopeNote := "仅核第980条第2款企业提供义务及触发边界；不判断第980条第1款产业废弃物交换信息系统支持，也不判断企业具备综合利用条件时是否另负其他义务。"
     assumptions := ["「不具备综合利用条件」与「具备条件的生产经营者」均由外部核定，不预设技术或者经济标准。", "企业具备综合利用条件时不触发本款提供义务，亦不由此推定其可任意处置废弃物。" ]
     externalFacts := ["主体是否为企业；废弃物是否在生产过程中产生；企业是否不具备综合利用条件；是否提供给生产经营者；接收方是否具备条件；接收方是否进行综合利用。"] },
   fun x =>
     let scope :=
       x.enterprise.and (x.productionProcessWaste.and
         x.lacksComprehensiveUtilizationConditions)
     let compliance :=
       x.provided.and (x.recipientQualified.and x.recipientUtilizes)
     (scope, scope.and compliance.not)⟩

theorem industrialWasteHandover_breach_iff (x : IndustrialWasteHandoverFacts) :
    (industrialWasteHandover.expected x).2 = .established ↔
      (x.enterprise = .established ∧
        x.productionProcessWaste = .established ∧
        x.lacksComprehensiveUtilizationConditions = .established) ∧
      (x.provided = .negated ∨
        x.recipientQualified = .negated ∨
        x.recipientUtilizes = .negated) := by
  have hand : ∀ a b : FactStatus,
      a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  have hnot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  simp [industrialWasteHandover, FactStatus.and_eq_established_iff, hnot, hand]

/-- 企业具备综合利用条件时，第980条第2款提供义务范围与违反均不成立；
是否另负其他条款义务不在本模型内。 -/
theorem industrialWasteHandover_with_conditions (x : IndustrialWasteHandoverFacts)
    (h : x.lacksComprehensiveUtilizationConditions = .negated) :
    (industrialWasteHandover.expected x).1 = .negated ∧
    (industrialWasteHandover.expected x).2 = .negated := by
  have handNegR : ∀ a : FactStatus, a.and .negated = .negated := by
    intro a; cases a <;> rfl
  have handNegL : ∀ a : FactStatus, FactStatus.and .negated a = .negated := by
    intro a; cases a <;> rfl
  simp [industrialWasteHandover, h, handNegR, handNegL]

/-- 接收方不具备条件时，即使接收方是否实际综合利用尚未查明，提供义务违反亦成立。 -/
theorem industrialWasteHandover_unqualified_recipient
    (x : IndustrialWasteHandoverFacts)
    (henterprise : x.enterprise = .established)
    (hwaste : x.productionProcessWaste = .established)
    (hlacks : x.lacksComprehensiveUtilizationConditions = .established)
    (hprovided : x.provided = .established)
    (hqualified : x.recipientQualified = .negated)
    (hutilizes : x.recipientUtilizes = .undetermined) :
    (industrialWasteHandover.expected x).2 = .established := by
  have handNegR : ∀ a : FactStatus, a.and .negated = .negated := by
    intro a; cases a <;> rfl
  have handNegL : ∀ a : FactStatus, FactStatus.and .negated a = .negated := by
    intro a; cases a <;> rfl
  have handEstL : ∀ a : FactStatus, FactStatus.and .established a = a := by
    intro a; cases a <;> rfl
  simp [industrialWasteHandover, henterprise, hwaste, hlacks, hprovided,
    hqualified, hutilizes, handNegR, handNegL, handEstL, FactStatus.not]

/-! ## 第987条第2款：特定产品拆解加工落后技术、工艺和设备禁止 -/

/-- 第987条第2款禁止规则所需事实。`specificProductActivity` 涵盖对废弃电器电子产品、
报废机动车船和飞机、废轮胎、废铅蓄电池、废旧动力电池等特定产品的拆解、处置或者
再利用活动；`outdatedDismantlingTechnologyProcessEquipment` 表示属于落后拆解加工
技术、工艺和设备；两项法定淘汰或者生态环境保护不合格情形并列。 -/
@[legal_model] structure DismantlingProhibitionFacts where
  specificProductActivity : FactStatus
  outdatedDismantlingTechnologyProcessEquipment : FactStatus
  stateOrderedElimination : FactStatus
  failsEcoProtectionRequirements : FactStatus
  deriving DecidableEq, Repr

/-- 第987条第2款禁止使用国家明令淘汰或者不符合生态环境保护要求的落后拆解加工
技术、工艺和设备。模型只判断该禁止是否违反，不替「应当符合本法和循环经济促进法
等有关法律法规」的转致内容作实体判断。 -/
@[legal_model] def dismantlingProhibition :
    LegalModel (DismantlingProhibitionFacts → FactStatus × FactStatus) :=
  ⟨{ source := art987p2
     methods := [.literal, .systematic]
     conclusion := "对废弃电器电子产品、报废机动车船和飞机、废轮胎、废铅蓄电池、废旧动力电池等特定产品进行拆解、处置或者再利用，禁止使用国家明令淘汰或者不符合生态环境保护要求的落后拆解加工技术、工艺和设备。特定产品活动、落后属性和两项法定不合格情形之一同时成立时禁止违反成立。"
     scopeNote := "仅核第987条第2款拆解加工技术、工艺和设备禁止及特定产品活动范围；不判断「应当符合本法和《中华人民共和国循环经济促进法》等有关法律法规」的转致实体内容，也不判断第987条第1款利用义务或行政处罚。"
     assumptions := ["「落后拆解加工技术、工艺和设备」作为独立属性要件保留；国家明令淘汰与不符合生态环境保护要求按并列择一情形处理，二者与落后属性的关系留待法学复核。", "「特定产品」「等」的外延由外部核定；拆解、处置、再利用按并列活动类型处理。"]
     externalFacts := ["是否对列入本条或者「等」范围内的特定产品进行拆解、处置或者再利用；所用技术、工艺和设备是否属于落后拆解加工技术、工艺和设备；是否属于国家明令淘汰；是否符合生态环境保护要求。"] },
   fun x =>
     let prohibitedTech :=
       x.outdatedDismantlingTechnologyProcessEquipment.and
         (x.stateOrderedElimination.or x.failsEcoProtectionRequirements)
     (x.specificProductActivity,
       x.specificProductActivity.and prohibitedTech)⟩

theorem dismantlingProhibition_iff (x : DismantlingProhibitionFacts) :
    (dismantlingProhibition.expected x).2 = .established ↔
      x.specificProductActivity = .established ∧
      x.outdatedDismantlingTechnologyProcessEquipment = .established ∧
      (x.stateOrderedElimination = .established ∨
        x.failsEcoProtectionRequirements = .established) := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  simp [dismantlingProhibition, FactStatus.and_eq_established_iff, hor]

/-- 属于国家明令淘汰情形的，无须另行确定是否不符合生态环境保护要求即成立禁止违反。 -/
theorem dismantlingProhibition_ordered_route (x : DismantlingProhibitionFacts)
    (hscope : x.specificProductActivity = .established)
    (houtdated : x.outdatedDismantlingTechnologyProcessEquipment = .established)
    (hordered : x.stateOrderedElimination = .established) :
    (dismantlingProhibition.expected x).2 = .established := by
  simp [dismantlingProhibition, hscope, houtdated, hordered,
    FactStatus.and, FactStatus.or]

/-- 特定产品活动与落后属性成立，但国家明令淘汰与不符合生态环境保护要求均未查明时，
禁止违反保持未定，不推定违反。 -/
theorem dismantlingProhibition_unknown_qualifier
    (x : DismantlingProhibitionFacts)
    (hscope : x.specificProductActivity = .established)
    (houtdated : x.outdatedDismantlingTechnologyProcessEquipment = .established)
    (hordered : x.stateOrderedElimination = .undetermined)
    (hfails : x.failsEcoProtectionRequirements = .undetermined) :
    (dismantlingProhibition.expected x).2 = .undetermined := by
  simp [dismantlingProhibition, hscope, houtdated, hordered, hfails,
    FactStatus.and, FactStatus.or]

/-! ## 第989条第2款：再制造产品、翻新产品质量与标识义务 -/

/-- 第989条第2款所需事实。再制造与翻新两类产品分别判断标识类别，质量要求共同适用；
「显著位置」「国家规定的标准」及再制造、翻新认定由外部核定。 -/
@[legal_model] structure RemanufacturedProductFacts where
  remanufactured : FactStatus
  refurbished : FactStatus
  qualityMeetsNationalStandard : FactStatus
  prominentlyLabeled : FactStatus
  identifiedAsRemanufactured : FactStatus
  identifiedAsRefurbished : FactStatus
  deriving DecidableEq, Repr

/-- 第989条第2款输出范围、质量违反与标识违反。质量要求适用于再制造或者翻新产品；
标识要求按再制造产品标识为再制造产品、翻新产品标识为翻新产品分别判断。 -/
@[legal_model] def remanufacturedProduct :
    LegalModel (RemanufacturedProductFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art989p2
     methods := [.literal]
     conclusion := "再制造产品和翻新产品的质量应当符合国家规定的标准，并在显著位置标识为再制造产品或者翻新产品。属于再制造或者翻新产品的，质量不符合国家规定标准时质量义务违反成立；未在显著位置或者未按对应类别标识时标识义务违反成立。"
     scopeNote := "仅核第989条第2款再制造产品、翻新产品的质量与显著位置标识义务；不判断第989条第1款国家支持与推广政策，也不判断具体国家质量标准、再制造或者翻新认定和行政处罚。"
     assumptions := ["再制造与翻新两类产品分别要求对应类别标识；兼具两类性质的产品未按任一类标识的，按对应类别分支判断，是否允许择一标识留待法学复核。", "「显著位置」由国家规定或者外部事实核定，不预设具体标示方式。"]
     externalFacts := ["产品是否属于再制造产品；是否属于翻新产品；质量是否符合国家规定的标准；是否在显著位置标识；标识是否为再制造产品或者翻新产品。"] },
   fun x =>
     let scope := x.remanufactured.or x.refurbished
     let qualityBreach := scope.and x.qualityMeetsNationalStandard.not
     let labelingBreach :=
       (x.remanufactured.and
         (x.prominentlyLabeled.and x.identifiedAsRemanufactured).not).or
       (x.refurbished.and
         (x.prominentlyLabeled.and x.identifiedAsRefurbished).not)
     (scope, qualityBreach, labelingBreach)⟩

theorem remanufacturedProduct_qualityBreach_iff (x : RemanufacturedProductFacts) :
    (remanufacturedProduct.expected x).2.1 = .established ↔
      (x.remanufactured = .established ∨ x.refurbished = .established) ∧
      x.qualityMeetsNationalStandard = .negated := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  have hnot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  simp [remanufacturedProduct, FactStatus.and_eq_established_iff, hor, hnot]

/-- 标识义务按产品类别分别判断：再制造产品须在显著位置标识为再制造产品，
翻新产品须在显著位置标识为翻新产品；未在显著位置或者未按对应类别标识均成立违反。 -/
theorem remanufacturedProduct_labelingBreach_iff
    (x : RemanufacturedProductFacts) :
    (remanufacturedProduct.expected x).2.2 = .established ↔
      (x.remanufactured = .established ∧
        (x.prominentlyLabeled = .negated ∨
          x.identifiedAsRemanufactured = .negated)) ∨
      (x.refurbished = .established ∧
        (x.prominentlyLabeled = .negated ∨
          x.identifiedAsRefurbished = .negated)) := by
  have hand : ∀ a b : FactStatus,
      a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  have hnot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  simp [remanufacturedProduct, FactStatus.and_eq_established_iff, hand, hor, hnot]

/-- 兼具再制造与翻新属性的产品，仅标识其中一类而未按另一类标识时，
按逐类判断口径标识义务违反成立。 -/
theorem remanufacturedProduct_dual_category (x : RemanufacturedProductFacts)
    (hremanufactured : x.remanufactured = .established)
    (hrefurbished : x.refurbished = .established)
    (hprominent : x.prominentlyLabeled = .established)
    (hidentifiedReman : x.identifiedAsRemanufactured = .established)
    (hidentifiedRefurb : x.identifiedAsRefurbished = .negated) :
    (remanufacturedProduct.expected x).2.2 = .established := by
  simp [remanufacturedProduct, hremanufactured, hrefurbished, hprominent,
    hidentifiedReman, hidentifiedRefurb, FactStatus.and, FactStatus.or,
    FactStatus.not]

/-! ## 合成对照与法源定位检查 -/

example :
    (packagingRule.expected
      ⟨.established, .established, .negated, .negated, .negated, .negated,
        .negated, .negated⟩).1 = .established ∧
    (packagingRule.expected
      ⟨.established, .undetermined, .negated, .negated, .negated, .negated,
        .negated, .negated⟩).1 = .undetermined := by
  simp [packagingRule, FactStatus.and]

example :
    (packagingReduction.expected
      ⟨.established, .negated, .undetermined, .undetermined⟩).2 = .established ∧
    (packagingReduction.expected
      ⟨.negated, .negated, .negated, .negated⟩).2 = .negated := by
  simp [packagingReduction, FactStatus.and, FactStatus.not]

example :
    (mandatoryRecycling.expected
      ⟨.established, .established, .negated, .established, .negated,
        .negated, .negated, .negated⟩).2.1 = .established ∧
    (mandatoryRecycling.expected
      ⟨.established, .established, .established, .undetermined, .negated,
        .established, .undetermined, .negated⟩).2.2.2 = .undetermined := by
  simp [mandatoryRecycling, FactStatus.and, FactStatus.not]

example :
    (decommissionedEquipment.expected
      ⟨.established, .established, .negated, .established, .negated,
        .established, .established⟩).2 = .established ∧
    (decommissionedEquipment.expected
      ⟨.established, .established, .established, .negated, .negated,
        .established, .negated⟩).2 = .negated := by
  simp [decommissionedEquipment, FactStatus.and, FactStatus.or, FactStatus.not]

example :
    (dismantlingProhibition.expected
      ⟨.established, .established, .established, .undetermined⟩).2 = .established ∧
    (dismantlingProhibition.expected
      ⟨.established, .negated, .established, .established⟩).2 = .negated := by
  simp [dismantlingProhibition, FactStatus.and, FactStatus.or]

-- 对照双语映射的条款顺序，防止法源定位错移。
example :
    [art973p3, art974, art976p2, art977p1, art977p2, art977p3, art979p2,
      art980p2, art987p2, art989p2].map
      (fun src => (src.provision.article, src.provision.paragraph)) =
    [(.ordinary 973, "3"), (.ordinary 974, "1"), (.ordinary 976, "2"),
      (.ordinary 977, "1"), (.ordinary 977, "2"), (.ordinary 977, "3"),
      (.ordinary 979, "2"), (.ordinary 980, "2"), (.ordinary 987, "2"),
      (.ordinary 989, "2")] := by
  simp [art973p3, art974, art976p2, art977p1, art977p2, art977p3, art979p2,
    art980p2, art987p2, art989p2]

end CnLaw.Semantics.Ecology.EcologicalCode.CleanProductionCycle
