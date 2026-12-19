import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国生态环境法典：土地资源与耕地生态保护

2026 年通过，自 2026-08-15 施行（`cn_07_001`）。原文取自
lexifina/china-law@8cfb75c 的《生态环境法典》逐条文本。

本模块覆盖第 765 条第 1 款（占用耕地补偿）、第 766 条（永久基本农田特殊保护）、
第 767 条第 3 款（黑土地破坏禁令）、第 768 条第 1 款（农用地转用手续限制）、
第 769 条（临时用地永久性建筑物禁令与恢复种植条件义务）和第 770 条
（重要生态功能未利用地划入生态保护红线、开垦未利用地的前置论证与批准）。

共用口径：义务或禁止的触发与违反用 `FactStatus` 三值表示；`established` 表示要件
成立，`negated` 表示要件不成立，`undetermined` 表示事实或外部核定未完成。
“确需”“擅自”“依法”“破坏”“重要生态功能”等开放概念及被转致法律的具体手续，
均保留为外部核定事实，不代替其他法律或有权机关作实体判断。禁止并不适用于
未满足法定范围条件的对象，但范围条件不成立不推定该行为合法。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.LandResourcesProtection
open CnLaw CnLaw.Organization

/-! ## 第 765 条第 1 款：占用耕地补偿 -/

/-- 实际占用耕地且属于“确需占用”情形，触发本款补偿义务。 -/
@[legal_model] def occupationTrigger (occupied genuineNeed : FactStatus) : FactStatus :=
  occupied.and genuineNeed

/-- 补充耕地责任未依法落实；已落实、未占用或不属于确需占用均不构成本款违反。 -/
@[legal_model] def compensationBreach
    (occupied genuineNeed compensationFulfilled : FactStatus) : FactStatus :=
  (occupationTrigger occupied genuineNeed).and compensationFulfilled.not

@[legal_model] def compensationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 765, "1"⟩,
       "国家实行占用耕地补偿制度，严格控制各类占用耕地行为；确需占用耕地的，应当依法落实补充耕地责任。"⟩
     methods := [.literal]
     conclusion := "占用耕地且属于确需占用情形时，应当依法落实补充耕地责任；未落实即构成本款义务的违反。"
     scopeNote := "仅核第 1 款补偿义务的触发与履行，不将“严格控制”读作绝对禁止，也不从“确需”不成立推定占用合法；“依法”指向的补充耕地具体标准由其他规范外部核定。第 2 款耕地质量建设制度与第 3 款鼓励性生态修复措施未在此建模。"
     externalFacts := ["是否实际占用耕地、是否属于确需占用、补充耕地责任是否已依法落实。"] },
    compensationBreach⟩

theorem compensation_breach_iff (occupied genuineNeed fulfilled : FactStatus) :
    compensationModel.expected occupied genuineNeed fulfilled = .established ↔
      occupied = .established ∧ genuineNeed = .established ∧ fulfilled = .negated := by
  cases occupied <;> cases genuineNeed <;> cases fulfilled <;> decide

theorem compensation_boundary :
    compensationModel.expected .established .established .established = .negated ∧
    compensationModel.expected .established .established .undetermined = .undetermined ∧
    compensationModel.expected .established .negated .negated = .negated ∧
    compensationModel.expected .negated .established .negated = .negated := by
  decide

/-! ## 第 766 条：永久基本农田特殊保护 -/

/-- 某一占用或改变用途行为是否属于“擅自”：行为已发生且缺少合法依据。 -/
@[legal_model] def unauthorizedAct (acted lawfulBasis : FactStatus) : FactStatus :=
  acted.and lawfulBasis.not

/-- 永久基本农田经依法划定后，擅自占用或者擅自改变其用途，任一情形成立即触及禁止。 -/
@[legal_model] def permanentFarmlandBreach
    (designated occupied occupationBasis useChanged useChangeBasis : FactStatus) : FactStatus :=
  designated.and
    ((unauthorizedAct occupied occupationBasis).or
      (unauthorizedAct useChanged useChangeBasis))

@[legal_model] def permanentFarmlandModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 766, "1"⟩,
       "国家对永久基本农田实行特殊保护。永久基本农田经依法划定后，任何单位和个人不得擅自占用或者改变其用途。"⟩
     methods := [.literal]
     conclusion := "永久基本农田经依法划定后，任何单位和个人擅自占用或者改变其用途即触及禁止；具有合法依据的占用或用途变更不属于“擅自”。"
     scopeNote := "仅核经依法划定后的禁止。划定前或划定行为本身不在此判断，未经划定的否定结果不表示占用或改变用途合法。占用与改变用途的合法依据分别核定，不代替土地管理等法律判断授权条件；主体为任何单位和个人，不设主体例外。"
     externalFacts := ["永久基本农田是否经依法划定、是否发生占用或改变用途、占用与用途变更是否分别具有合法依据。"] },
    permanentFarmlandBreach⟩

theorem permanent_farmland_breach_iff
    (designated occupied occupationBasis useChanged useChangeBasis : FactStatus) :
    permanentFarmlandModel.expected designated occupied occupationBasis useChanged
        useChangeBasis = .established ↔
      designated = .established ∧
        ((occupied = .established ∧ occupationBasis = .negated) ∨
         (useChanged = .established ∧ useChangeBasis = .negated)) := by
  cases designated <;> cases occupied <;> cases occupationBasis <;>
    cases useChanged <;> cases useChangeBasis <;> decide

theorem permanent_farmland_boundary :
    permanentFarmlandModel.expected .negated .established .negated .negated .negated =
        .negated ∧
    permanentFarmlandModel.expected .established .established .established .negated .negated =
        .negated ∧
    permanentFarmlandModel.expected .established .established .undetermined .negated .negated =
        .undetermined ∧
    permanentFarmlandModel.expected .established .negated .negated .established .negated =
        .established := by
  decide

/-! ## 第 767 条第 3 款：黑土地破坏禁令 -/

/-- 破坏黑土地资源或者黑土地生态环境，任一成立即触及第 3 款禁止。 -/
@[legal_model] def blackSoilDestruction (resources ecology : FactStatus) : FactStatus :=
  resources.or ecology

@[legal_model] def blackSoilModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 767, "3"⟩,
       "任何单位和个人不得破坏黑土地资源和生态环境。"⟩
     methods := [.literal]
     conclusion := "任何单位和个人破坏黑土地资源或者黑土地生态环境，任一情形成立即违反第 3 款禁止。"
     scopeNote := "仅核第 3 款禁止，不判断第 1 款政策目标，也不对第 2 款转致《中华人民共和国黑土地保护法》的政府职责与保护措施作实体判断。“破坏”的开放认定须外部核定。"
     externalFacts := ["是否发生破坏黑土地资源或破坏黑土地生态环境的行为；第 2 款所转致法律的职责与后果另核。"] },
    blackSoilDestruction⟩

theorem black_soil_ban_iff (resources ecology : FactStatus) :
    blackSoilModel.expected resources ecology = .established ↔
      resources = .established ∨ ecology = .established := by
  cases resources <;> cases ecology <;> decide

theorem black_soil_boundary :
    blackSoilModel.expected .established .undetermined = .established ∧
    blackSoilModel.expected .negated .undetermined = .undetermined ∧
    blackSoilModel.expected .negated .negated = .negated := by
  decide

/-! ## 第 768 条第 1 款：建设用地总量控制与农用地转用手续 -/

/-- 确需占用并实际转用农用地，但未完成所列法律等要求的相关手续。 -/
@[legal_model] def conversionBreach
    (converted genuineNeed proceduresCompleted : FactStatus) : FactStatus :=
  (converted.and genuineNeed).and proceduresCompleted.not

@[legal_model] def conversionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 768, "1"⟩,
       "国家实行建设用地总量控制，严格限制农用地转为建设用地。确需占用的，应当依照《中华人民共和国土地管理法》、《中华人民共和国森林法》、《中华人民共和国草原法》，以及有关耕地保护和质量提升的法律等的规定办理相关手续。"⟩
     methods := [.literal, .systematic]
     conclusion := "确需将农用地转为建设用地并实际转用的，应当依照《土地管理法》《森林法》《草原法》及有关耕地保护和质量提升的法律等的规定办理相关手续；未完成手续即违反该程序义务。"
     scopeNote := "仅核第 1 款确需转用时的相关手续义务，不代替所列法律及有关法律作实体判断，也不将“严格限制”或“总量控制”化为无明文标准的绝对禁止或数量上限。确需不成立时本款手续义务未触发，但不据此推定转用合法。第 2 款节约集约用地与生态环境保护要求未在此展开。"
     externalFacts := ["是否已实际实施农用地转为建设用地、是否属于确需占用、所列法律及有关法律要求的相关手续是否已办理完毕。"] },
    conversionBreach⟩

theorem conversion_breach_iff (converted genuineNeed completed : FactStatus) :
    conversionModel.expected converted genuineNeed completed = .established ↔
      converted = .established ∧ genuineNeed = .established ∧ completed = .negated := by
  cases converted <;> cases genuineNeed <;> cases completed <;> decide

theorem conversion_boundary :
    conversionModel.expected .established .established .established = .negated ∧
    conversionModel.expected .established .established .undetermined = .undetermined ∧
    conversionModel.expected .established .negated .negated = .negated ∧
    conversionModel.expected .negated .established .negated = .negated := by
  decide

/-! ## 第 769 条：临时用地永久性建筑物禁令与恢复种植条件 -/

/-- 依照法律、行政法规规定申请临时用地，仍修建永久性建筑物。 -/
@[legal_model] def temporaryStructureBreach
    (lawfulApplication permanentStructureBuilt : FactStatus) : FactStatus :=
  lawfulApplication.and permanentStructureBuilt

@[legal_model] def temporaryStructureModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 769, "1"⟩,
       "依照法律、行政法规的规定申请临时用地的，应当尽量不占或者少占耕地、避让永久基本农田，不得修建永久性建筑物。"⟩
     methods := [.literal]
     conclusion := "依照法律、行政法规规定申请临时用地的，不得修建永久性建筑物；在该范围内修建永久性建筑物即触及禁止。"
     scopeNote := "仅核第 1 款永久性建筑物禁令。“尽量不占或者少占耕地、避让永久基本农田”属尽力性要求，受“尽量”及比较标准影响，不化为绝对禁止或定量上限。申请不符合法律、行政法规规定时本款禁令不适用，但不据此推定允许，由其他规范处理。"
     externalFacts := ["临时用地申请是否符合法律、行政法规规定、是否修建永久性建筑物。"] },
    temporaryStructureBreach⟩

theorem temporary_structure_breach_iff (scope built : FactStatus) :
    temporaryStructureModel.expected scope built = .established ↔
      scope = .established ∧ built = .established := by
  cases scope <;> cases built <;> decide

/-- 临时用地确需占用耕地，在恢复义务已届履行时点而未按规定恢复种植条件。 -/
@[legal_model] def restorationBreach
    (occupiesCultivatedLand restorationDue restored : FactStatus) : FactStatus :=
  (occupiesCultivatedLand.and restorationDue).and restored.not

@[legal_model] def restorationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 769, "2"⟩,
       "临时用地确需占用耕地的，应当按照规定恢复种植条件。"⟩
     methods := [.literal]
     conclusion := "临时用地确需占用耕地的，应当按照规定恢复种植条件；占用耕地、恢复义务已届履行时点而未恢复即构成违反。"
     scopeNote := "仅核第 2 款恢复种植条件义务。未届恢复时点不推定违反；本款也不推定临时用地必然获批。“确需占用耕地”“按照规定”的具体标准及恢复履行时点外部核定。"
     externalFacts := ["临时用地是否确需占用耕地、恢复义务是否已届履行时点、是否已按规定恢复种植条件。"] },
    restorationBreach⟩

theorem restoration_breach_iff (occupies due restored : FactStatus) :
    restorationModel.expected occupies due restored = .established ↔
      occupies = .established ∧ due = .established ∧ restored = .negated := by
  cases occupies <;> cases due <;> cases restored <;> decide

theorem temporary_land_boundary :
    temporaryStructureModel.expected .established .negated = .negated ∧
    temporaryStructureModel.expected .undetermined .established = .undetermined ∧
    temporaryStructureModel.expected .negated .established = .negated ∧
    restorationModel.expected .established .negated .negated = .negated ∧
    restorationModel.expected .established .established .undetermined = .undetermined ∧
    restorationModel.expected .negated .established .negated = .negated := by
  decide

/-! ## 第 770 条：生态保护红线与开垦未利用地 -/

/-- 未利用地具有重要生态功能而尚未依法划入生态保护红线，划入义务未履行。 -/
@[legal_model] def redlineBreach
    (importantFunction includedPerLaw : FactStatus) : FactStatus :=
  importantFunction.and includedPerLaw.not

@[legal_model] def redlineModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 770, "1"⟩,
       "具有重要生态功能的未利用地应当依法划入生态保护红线，实行严格保护。开垦未利用的土地，应当经过科学论证和评估，经依法批准后进行。"⟩
     methods := [.literal]
     conclusion := "具有重要生态功能的未利用地应当依法划入生态保护红线；重要生态功能成立而尚未依法划入即未履行该义务。"
     scopeNote := "仅核第 1 款前句依法划入生态保护红线的义务状态，不判断“具有重要生态功能”的实体认定或“依法划入”的程序规则；“实行严格保护”的实体保护要求未化为统一禁止，须结合其他规定。"
     externalFacts := ["未利用地是否具有重要生态功能、是否已依法划入生态保护红线。"] },
    redlineBreach⟩

/-- 已实施开垦未利用地，但开垦前未完成科学论证和评估，或未依法取得批准。 -/
@[legal_model] def reclamationBreach
    (reclaimed priorAssessment priorApproval : FactStatus) : FactStatus :=
  reclaimed.and (priorAssessment.not.or priorApproval.not)

@[legal_model] def reclamationModel : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := redlineModel.reading.source
     methods := [.literal]
     conclusion := "开垦未利用的土地，应当在开垦前经过科学论证和评估并依法取得批准；已实施开垦而欠缺任一前置要件即违反。"
     scopeNote := "仅核第 1 款后句开垦未利用地的程序要件。科学论证和评估的具体方法及依法批准的机关、权限和程序由外部核定，不代替相关法律判断；未利用地范围与“开垦”的认定外部核定。"
     externalFacts := ["是否已实施开垦未利用地、开垦前是否经过科学论证和评估、开垦前是否依法取得批准。"] },
    reclamationBreach⟩

theorem redline_breach_iff (important included : FactStatus) :
    redlineModel.expected important included = .established ↔
      important = .established ∧ included = .negated := by
  cases important <;> cases included <;> decide

theorem reclamation_breach_iff (reclaimed assessment approval : FactStatus) :
    reclamationModel.expected reclaimed assessment approval = .established ↔
      reclaimed = .established ∧ (assessment = .negated ∨ approval = .negated) := by
  cases reclaimed <;> cases assessment <;> cases approval <;> decide

theorem unused_land_boundary :
    redlineModel.expected .established .established = .negated ∧
    redlineModel.expected .undetermined .negated = .undetermined ∧
    redlineModel.expected .negated .negated = .negated ∧
    reclamationModel.expected .established .established .negated = .established ∧
    reclamationModel.expected .established .undetermined .undetermined = .undetermined ∧
    reclamationModel.expected .negated .negated .negated = .negated := by
  decide

/-- 锁定各模型法源条号锚点；仅核法源定位，不承载独立法律判断。
不标注 legal_auxiliary：定理引用已绑定的 legal_model 定义。 -/
private theorem source_article_anchors :
    compensationModel.provision.article = ArticleId.ordinary 765 ∧
    permanentFarmlandModel.provision.article = ArticleId.ordinary 766 ∧
    blackSoilModel.provision.article = ArticleId.ordinary 767 ∧
    conversionModel.provision.article = ArticleId.ordinary 768 ∧
    temporaryStructureModel.provision.article = ArticleId.ordinary 769 ∧
    restorationModel.provision.article = ArticleId.ordinary 769 ∧
    redlineModel.provision.article = ArticleId.ordinary 770 ∧
    reclamationModel.provision.article = ArticleId.ordinary 770 := by
  decide

/- 合成对照：说明不同条款的条件不能相互替代，且未知要件不转化为成立或否定。 -/
example :
    compensationModel.expected .established .negated .negated = .negated ∧
    permanentFarmlandModel.expected .established .established .established .negated .negated =
      .negated ∧
    conversionModel.expected .established .established .undetermined = .undetermined ∧
    temporaryStructureModel.expected .negated .established = .negated ∧
    restorationModel.expected .established .undetermined .negated = .undetermined ∧
    redlineModel.expected .negated .established = .negated ∧
    reclamationModel.expected .established .undetermined .negated = .established := by
  decide

end CnLaw.Semantics.Ecology.EcologicalCode.LandResourcesProtection
