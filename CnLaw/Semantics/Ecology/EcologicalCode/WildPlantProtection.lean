import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国生态环境法典》· 野生植物保护核心规则（第829–842条）

2026-08-15 施行。本模块按该版本文本核对第829、832、834、838、840、841、842条，
覆盖定义、非法采集与破坏生长环境、保护设施与标志、采集证与特殊需要、出售收购、
外国人采集收购及进出口规则。原文逐段取自仓库锚点
`lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f` 的《生态环境法典》
逐条文本，并写明条、款及版本边界。

建模口径：
- “非法”“擅自”“特殊需要”“等”“重点保护野生植物”等要件按事实输入保留，
  由有权机关或外部证据核定，不将缺少许可直接推定为非法，也不将未知事实推定为成立。
- 国家一级、二级等名录身份使用 FactStatus 表达；事实未核或证据冲突时保持未定。
- 本模块只判断所列禁止、义务触发及未履行状态，不判断许可是否核发、处罚或其他法律后果。
- 结论尚未经独立法学复核；具体解释争点见中英文映射文档。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.WildPlantProtection

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值逻辑析取为肯定的充要条件，供本专题模型证明使用"]
private theorem factStatus_or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定为肯定的充要条件，供本专题模型证明使用"]
private theorem factStatus_not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第829条：本法规定保护的野生植物定义及同时适用其他法律法规 -/

@[legal_source] def art829p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 829, "1"⟩
  quotation := "本法规定保护的野生植物，是指原生地天然生长的珍贵植物和原生地天然生长并具有重要经济、科学、文化价值的濒危、稀有植物。"

@[legal_source] def art829p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 829, "2"⟩
  quotation := "药用野生植物和城市园林、自然保护地内的野生植物的保护，同时适用有关法律法规的规定。"

/-- 第829条定义及同时适用其他法律法规的输入事实。原生地天然生长与价值、濒危、
稀有属性均须外部核定；“珍贵植物”和“重要经济、科学、文化价值”不自行确定物种名录。 -/
@[legal_model] structure PlantScopeFacts where
  /-- 原生地天然生长。 -/
  nativeWild : FactStatus
  /-- 珍贵植物。 -/
  precious : FactStatus
  /-- 濒危。 -/
  endangered : FactStatus
  /-- 稀有。 -/
  rare : FactStatus
  /-- 具有重要经济、科学、文化价值。 -/
  importantValue : FactStatus
  /-- 药用野生植物。 -/
  medicinal : FactStatus
  /-- 城市园林内的野生植物。 -/
  urbanGardenWild : FactStatus
  /-- 自然保护地内的野生植物。 -/
  protectedAreaWild : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure PlantScopeResult where
  /-- 属于第1款本法规定保护的野生植物。 -/
  inDefinition : FactStatus
  /-- 属于第2款所列种类，同时适用有关法律法规。 -/
  concurrentOtherLaws : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def plantScope : LegalModel (PlantScopeFacts → PlantScopeResult) :=
  ⟨{ source := art829p1
     supporting := [⟨art829p2, .relatedProvision,
       "第2款对药用野生植物及城市园林、自然保护地内的野生植物另定同时适用有关法律法规。"⟩]
     methods := [.literal]
     conclusion := "第1款以原生地天然生长为共同前提：珍贵植物，或者具有重要经济、科学、文化价值且濒危或稀有的植物，属于本法规定保护的野生植物。第2款所列情形同时适用有关法律法规。"
     scopeNote := "第2款是同时适用的指引，不排除本法保护，也不把城市园林、自然保护地内的植物一概认定为原生地天然生长；珍贵、濒危、稀有及重要价值的认定由外部核定。"
     externalFacts := ["原生地天然生长、珍贵、濒危、稀有、重要经济科学文化价值、药用、位于城市园林或自然保护地。"] },
   fun f =>
     let valuableRare := f.importantValue.and (f.endangered.or f.rare)
     let inDefinition := f.nativeWild.and (f.precious.or valuableRare)
     let concurrent := f.medicinal.or (f.urbanGardenWild.or f.protectedAreaWild)
     ⟨inDefinition, concurrent⟩⟩

/-- 第1款定义须原生地天然生长并满足两条路径之一；第2款所列情形各有独立触发，
不等于第1款定义自动成立。 -/
theorem plant_scope_iff (f : PlantScopeFacts) :
    ((plantScope.expected f).inDefinition = .established ↔
      f.nativeWild = .established ∧
        (f.precious = .established ∨
          (f.importantValue = .established ∧
            (f.endangered = .established ∨ f.rare = .established)))) ∧
    ((plantScope.expected f).concurrentOtherLaws = .established ↔
      f.medicinal = .established ∨ f.urbanGardenWild = .established ∨
        f.protectedAreaWild = .established) := by
  simp [plantScope, FactStatus.and_eq_established_iff, factStatus_or_eq_established_iff]

example : plantScope.expected
    ⟨.established, .negated, .negated, .negated, .established, .negated, .negated, .negated⟩ =
    ⟨.negated, .negated⟩ := by decide

example : plantScope.expected
    ⟨.established, .negated, .negated, .established, .established, .established,
      .negated, .negated⟩ =
    ⟨.established, .established⟩ := by decide

/-! ## 第832条：禁止非法采集野生植物或者破坏其生长环境 -/

@[legal_source] def art832p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 832, "1"⟩
  quotation := "国家保护野生植物及其生长环境。禁止非法采集野生植物或者破坏其生长环境。"

/-- 第832条禁令的事实输入。“非法”是独立要件，不因实施采集或破坏而自动成立；
其规范依据（包括是否违反采集证、自然保护地管理等规定）由外部核定。 -/
@[legal_model] structure ConductFacts where
  /-- 对象为野生植物。 -/
  wildPlant : FactStatus
  /-- 实施采集行为。 -/
  collected : FactStatus
  /-- 破坏其生长环境。 -/
  habitatDamaged : FactStatus
  /-- 行为具有“非法”要件。 -/
  unlawful : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def illegalConductBan : LegalModel (ConductFacts → FactStatus) :=
  ⟨{ source := art832p1
     methods := [.literal, .systematic]
     conclusion := "第1款第二句禁止两类行为：非法采集野生植物，或者破坏其生长环境。两类行为均以同句“非法”限定，且对象为野生植物。"
     scopeNote := "只核第832条的非法要件；不把未取得第838条采集证自动等同于非法，也不从自然保护地位置直接推定非法。前句宣示性保护不另生独立判断。"
     assumptions := ["“非法”按同一句中对采集与破坏两项行为的共同限定理解；此为待法学复核的解释口径。"]
     externalFacts := ["对象为野生植物、采集或破坏事实、该行为违反相关法律法规或缺乏合法依据。"] },
   fun f =>
     (f.wildPlant.and (f.collected.or f.habitatDamaged)).and f.unlawful⟩

/-- 成立本条禁令须同时满足野生植物对象、采集或破坏环境行为、“非法”要件；
“非法”未定时不得认定成立。 -/
theorem illegal_conduct_iff (f : ConductFacts) :
    illegalConductBan.expected f = .established ↔
      f.wildPlant = .established ∧
        (f.collected = .established ∨ f.habitatDamaged = .established) ∧
          f.unlawful = .established := by
  simp [illegalConductBan, FactStatus.and_eq_established_iff, factStatus_or_eq_established_iff, and_assoc]

example : illegalConductBan.expected
    ⟨.established, .established, .negated, .undetermined⟩ = .undetermined := by decide

example : illegalConductBan.expected
    ⟨.established, .established, .negated, .negated⟩ = .negated := by decide

/-! ## 第834条第2款：保护设施和保护标志 -/

@[legal_source] def art834p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 834, "2"⟩
  quotation := "禁止擅自移动或者破坏重点保护野生植物的保护设施和保护标志。"

@[legal_model, legal_non_action] inductive ProtectionObject where
  | facility | sign
  deriving DecidableEq

@[legal_model] def protectionObjects : LegalModel (List ProtectionObject) :=
  ⟨{ source := art834p2
     methods := [.literal]
     conclusion := "保护设施与保护标志分别列为行为对象。"
     scopeNote := "仅核本款列举的两类对象。" },
   [.facility, .sign]⟩

@[legal_model] def protectionObjectTerms : LegalModel.EnumerationMapping protectionObjects :=
  { entries := [("保护设施", [.facility]), ("保护标志", [.sign])] }

@[legal_model, legal_action] inductive FacilityAct where
  | move | destroy
  deriving DecidableEq

@[legal_model] def facilityActs : LegalModel (List FacilityAct) :=
  ⟨{ source := art834p2
     methods := [.literal]
     conclusion := "移动与破坏分别列为行为。"
     scopeNote := "仅核本款列举的两类行为，不含损害、涂改等其他行为。" },
   [.move, .destroy]⟩

@[legal_model] def facilityActTerms : LegalModel.EnumerationMapping facilityActs :=
  { entries := [("移动", [.move]), ("破坏", [.destroy])] }

@[legal_model] def facilityActConcepts :
    LegalModel (FacilityAct → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := art834p2
     methods := [.literal]
     conclusion := "移动与破坏均为主体实施的行为，具体差别由行为类型保留。"
     scopeNote := "共享 conduct 不表示两行为同义，也不推出许可。" },
   fun _ => [.conduct]⟩

/-- 核本款禁令：对象须为重点保护野生植物的保护设施或标志；done 为移动或破坏行为；
authorized 为取得相应法定授权或同意（肯定表示已授权）。擅自按未获授权理解。 -/
@[legal_model] def facilityBan :
    LegalModel (ProtectionObject → FacilityAct → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art834p2
     methods := [.literal]
     conclusion := "禁止擅自移动或破坏重点保护野生植物的保护设施和保护标志；取得相应授权或同意的行为不落入“擅自”。"
     scopeNote := "只判断本款设施和标志；不判断保护点、自然保护地建立程序或其他破坏行为。"
     assumptions := ["擅自按未取得相应法定授权或同意而实施理解。"]
     externalFacts := ["对象属于重点保护野生植物的保护设施或标志、移动或破坏行为、是否取得相应授权或同意。"] },
   fun obj act covered done authorized =>
     if obj ∈ protectionObjects.expected ∧ act ∈ facilityActs.expected then
       (covered.and done).and authorized.not
     else .negated⟩

/-- 禁令成立须同时满足对象、行为与未获授权；“擅自”要件保留，授权待核时结果未定。 -/
theorem facility_ban_iff (obj : ProtectionObject) (act : FacilityAct)
    (covered done authorized : FactStatus) :
    facilityBan.expected obj act covered done authorized = .established ↔
      covered = .established ∧ done = .established ∧ authorized = .negated := by
  have h : obj ∈ protectionObjects.expected ∧ act ∈ facilityActs.expected := by
    cases obj <;> cases act <;> decide
  change (if obj ∈ protectionObjects.expected ∧ act ∈ facilityActs.expected then
      (covered.and done).and authorized.not else .negated) = .established ↔ _
  rw [ite_eq_left h]
  simp [FactStatus.and_eq_established_iff, factStatus_not_eq_established_iff, and_assoc]

example :
    facilityBan.expected .facility .move .established .established .negated = .established ∧
    facilityBan.expected .sign .destroy .established .established .undetermined = .undetermined ∧
    facilityBan.expected .facility .destroy .negated .established .negated = .negated := by
  decide

/-! ## 第838条：国家一级、二级保护野生植物采集规则 -/

@[legal_source] def art838p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 838, "1"⟩
  quotation := "除因科学研究、人工培育、文化交流等特殊需要外，禁止采集国家一级保护野生植物。"

@[legal_source] def art838p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 838, "2"⟩
  quotation := "采集国家一级、二级保护野生植物的，应当依法申请采集证。"

@[legal_source] def art838p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 838, "3"⟩
  quotation := "采集城市园林、自然保护地内的国家重点保护野生植物的，须先征得城市园林、自然保护地管理机构同意，分别依照前两款的规定申请采集证。"

/-- 第1款特殊需要的列举；“等特殊需要”保留为开放类别，具体情形由外部核定。 -/
@[legal_model, legal_non_action] inductive CollectionGround where
  | research | artificialCultivation | culturalExchange | otherSpecialNeed
  deriving DecidableEq

@[legal_model] def collectionGrounds : LegalModel (List CollectionGround) :=
  ⟨{ source := art838p1
     methods := [.literal]
     conclusion := "科学研究、人工培育、文化交流是明列特殊需要，等特殊需要保留开放兜底。"
     scopeNote := "开放兜底不当然涵盖任何目的，须由外部依据具体情形认定。" },
   [.research, .artificialCultivation, .culturalExchange, .otherSpecialNeed]⟩

@[legal_model] def collectionGroundTerms : LegalModel.EnumerationMapping collectionGrounds :=
  { entries := [("科学研究", [.research]), ("人工培育", [.artificialCultivation]),
      ("文化交流", [.culturalExchange]), ("等特殊需要", [.otherSpecialNeed])] }

@[legal_model] structure CollectionCheck where
  /-- 至少一项特殊需要成立（含开放类别）。 -/
  exceptionAllowed : FactStatus
  /-- 第1款一级保护野生植物采集禁令成立。 -/
  firstGradeBan : FactStatus
  /-- 第2款采集证申请义务触发。 -/
  applicationRequired : FactStatus
  /-- 有申请义务但未依法申请。 -/
  applicationBreached : FactStatus
  /-- 第3款在先征得管理机构同意的义务触发。 -/
  consentRequired : FactStatus
  /-- 有在先同意义务但未取得同意。 -/
  consentBreached : FactStatus
  deriving DecidableEq, Repr

/-- 核第838条采集规则。first、second 分别表示对象属于国家一级、二级保护野生植物；
collected 表示实施采集；ground 逐项给出特殊需要；specialArea 表示位于城市园林或
自然保护地内；applied、consent 分别表示已依法申请采集证、已先征得管理机构同意。 -/
@[legal_model] def collectionCheck :
    LegalModel (FactStatus → FactStatus → FactStatus →
      (CollectionGround → FactStatus) → FactStatus → FactStatus → FactStatus → CollectionCheck) :=
  ⟨{ source := art838p1
     supporting := [
       ⟨art838p2, .relatedProvision, "第2款另定国家一级、二级保护野生植物的采集证申请义务。"⟩,
       ⟨art838p3, .relatedProvision,
         "第3款另定城市园林、自然保护地内国家重点保护野生植物的在先同意，并分别适用前两款。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第1款一级保护野生植物采集禁令以科学研究、人工培育、文化交流等特殊需要为例外；第2款一、二级采集均须依法申请采集证；第3款城市园林、自然保护地内采集国家重点保护野生植物须先征得管理机构同意，并分别适用前两款。"
     scopeNote := "只判断第838条。特殊需要只排除第1款禁令，不替代第2款申请义务或第3款在先同意；申请不等于获证，同意不等于许可。"
     assumptions := ["等特殊需要按开放类别处理；采集按实际实施理解；申请、同意分别按是否依法作出核定。"]
     externalFacts := ["对象级别、是否实施采集、各特殊需要是否成立、是否位于城市园林或自然保护地、是否依法申请采集证、是否先征得管理机构同意。"] },
   fun first second collected ground specialArea applied consent =>
     let exceptionAllowed := collectionGrounds.expected.foldl
       (fun acc g => acc.or (ground g)) .negated
     let national := first.or second
     let doing := national.and collected
     let consentDuty := doing.and specialArea
     ⟨exceptionAllowed,
      (first.and collected).and exceptionAllowed.not,
      doing,
      doing.and applied.not,
      consentDuty,
      consentDuty.and consent.not⟩⟩

/-- 第1款一级禁令以无特殊需要为前提；第2款申请义务及未申请状态对一级、二级均成立。 -/
theorem first_grade_collection_iff
    (first second collected : FactStatus) (ground : CollectionGround → FactStatus)
    (specialArea applied consent : FactStatus) :
    let r := collectionCheck.expected first second collected ground specialArea applied consent
    (r.firstGradeBan = .established ↔
      first = .established ∧ collected = .established ∧ r.exceptionAllowed = .negated) ∧
    (r.applicationRequired = .established ↔
      (first = .established ∨ second = .established) ∧ collected = .established) ∧
    (r.applicationBreached = .established ↔
      (first = .established ∨ second = .established) ∧ collected = .established ∧
        applied = .negated) := by
  dsimp only
  simp [collectionCheck, FactStatus.and_eq_established_iff,
    factStatus_or_eq_established_iff, factStatus_not_eq_established_iff, and_assoc]

/-- 第3款先在同意义务及违反；同时证明即使第1款特殊需要成立，也只排除一级采集禁令，
第2款申请义务仍成立，第3款同意义务仍按是否位于城市园林或自然保护地判断。 -/
theorem collection_consent_iff
    (first second collected : FactStatus) (ground : CollectionGround → FactStatus)
    (specialArea applied consent : FactStatus) :
    let r := collectionCheck.expected first second collected ground specialArea applied consent
    (r.consentRequired = .established ↔
      (first = .established ∨ second = .established) ∧ collected = .established ∧
        specialArea = .established) ∧
    (r.consentBreached = .established ↔
      (first = .established ∨ second = .established) ∧ collected = .established ∧
        specialArea = .established ∧ consent = .negated) ∧
    (first = .established → collected = .established → r.exceptionAllowed = .established →
      r.firstGradeBan = .negated ∧ r.applicationRequired = .established ∧
        r.consentRequired = specialArea) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [collectionCheck, FactStatus.and_eq_established_iff,
      factStatus_or_eq_established_iff, and_assoc]
  · simp [collectionCheck, FactStatus.and_eq_established_iff,
      factStatus_or_eq_established_iff, factStatus_not_eq_established_iff, and_assoc]
  · intro hfirst hcol hexc
    subst first
    subst collected
    have hfold : List.foldl (fun (acc : FactStatus) (g : CollectionGround) =>
        acc.or (ground g)) (FactStatus.negated : FactStatus)
          collectionGrounds.expected = (FactStatus.established : FactStatus) := by
      simpa [collectionCheck] using hexc
    simp only [collectionCheck]
    rw [hfold]
    constructor
    · rfl
    · constructor
      · rfl
      · cases specialArea <;> rfl

example :
    let g : CollectionGround → FactStatus := fun
      | .research => .established | _ => .negated
    let r := collectionCheck.expected .established .negated .established g .negated
      .established .established
    r.exceptionAllowed = .established ∧ r.firstGradeBan = .negated ∧
      r.applicationRequired = .established ∧ r.applicationBreached = .negated ∧
      r.consentRequired = .negated := by
  decide

example :
    let g : CollectionGround → FactStatus := fun _ => .negated
    let r := collectionCheck.expected .established .negated .established g .established
      .negated .negated
    r.firstGradeBan = .established ∧ r.applicationBreached = .established ∧
      r.consentBreached = .established := by
  decide

/-! ## 第840条：出售、收购国家一级、二级保护野生植物 -/

@[legal_source] def art840p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 840, "1"⟩
  quotation := "禁止出售、收购国家一级保护野生植物。"

@[legal_source] def art840p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 840, "2"⟩
  quotation := "出售、收购国家二级保护野生植物的，应当经依法批准。"

@[legal_model, legal_action] inductive TradeAct where
  | sell | purchase
  deriving DecidableEq

@[legal_model] def tradeActs : LegalModel (List TradeAct) :=
  ⟨{ source := art840p1
     methods := [.literal]
     conclusion := "出售与收购分别列为行为，两款均使用这两类行为。"
     scopeNote := "仅核出售、收购，不含出租、赠予等其他处分。" },
   [.sell, .purchase]⟩

@[legal_model] def tradeActTerms : LegalModel.EnumerationMapping tradeActs :=
  { entries := [("出售", [.sell]), ("收购", [.purchase])] }

@[legal_model] def tradeActConcepts :
    LegalModel (TradeAct → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := art840p1
     methods := [.literal]
     conclusion := "出售与收购均为主体实施的交易行为，具体差别由行为类型保留。"
     scopeNote := "共享 conduct 不表示二者同义，也不推出许可。" },
   fun _ => [.conduct]⟩

@[legal_model] structure TradeCheck where
  /-- 第1款国家一级保护野生植物绝对禁令成立。 -/
  firstGradeBan : FactStatus
  /-- 第2款国家二级保护野生植物批准义务触发。 -/
  secondApprovalRequired : FactStatus
  /-- 第2款有批准义务但未经依法批准。 -/
  secondApprovalBreached : FactStatus
  deriving DecidableEq, Repr

/-- 核第840条两项交易规则。first、second 分别表示标的属于国家一级、二级保护野生植物；
done 表示实施出售或收购；approved 表示经依法批准。 -/
@[legal_model] def tradeCheck :
    LegalModel (TradeAct → FactStatus → FactStatus → FactStatus → FactStatus → TradeCheck) :=
  ⟨{ source := art840p1
     supporting := [⟨art840p2, .relatedProvision,
       "第2款对国家二级保护野生植物另定依法批准要求。"⟩]
     methods := [.literal, .systematic]
     conclusion := "国家一级保护野生植物的出售、收购绝对禁止；国家二级保护野生植物的出售、收购须经依法批准。两条分别按标的级别判断。"
     scopeNote := "只判断第840条；不判断批准条件、批准是否及于具体交易，也不把第2款批准当作第1款禁令的例外。"
     externalFacts := ["标的属于国家一级或二级保护野生植物、是否实施出售或收购、是否经依法批准。"] },
   fun act first second done approved =>
     let conduct := (FactStatus.ofBool (decide (act ∈ tradeActs.expected))).and done
     let secondConduct := second.and conduct
     ⟨first.and conduct, secondConduct, secondConduct.and approved.not⟩⟩

/-- 一级标的禁令无条件成立；二级标的须批准，未经批准状态以未获批准为前提。 -/
theorem trade_check_iff (act : TradeAct) (first second done approved : FactStatus) :
    let r := tradeCheck.expected act first second done approved
    (r.firstGradeBan = .established ↔ first = .established ∧ done = .established) ∧
    (r.secondApprovalRequired = .established ↔ second = .established ∧ done = .established) ∧
    (r.secondApprovalBreached = .established ↔
      second = .established ∧ done = .established ∧ approved = .negated) := by
  cases act <;> dsimp only <;>
    simp [tradeCheck, tradeActs, FactStatus.ofBool, FactStatus.and_eq_established_iff,
      factStatus_not_eq_established_iff, and_assoc]

example :
    let r := tradeCheck.expected .purchase .established .negated .established .established
    r.firstGradeBan = .established ∧ r.secondApprovalRequired = .negated := by
  decide

example :
    let r := tradeCheck.expected .sell .negated .established .established .undetermined
    r.secondApprovalRequired = .established ∧ r.secondApprovalBreached = .undetermined ∧
      r.firstGradeBan = .negated := by
  decide

/-! ## 第841条：外国人采集、收购国家重点保护野生植物及其种质资源 -/

@[legal_source] def art841p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 841, "1"⟩
  quotation := "禁止外国人在中国境内采集或者收购国家重点保护野生植物及其种质资源。"

@[legal_model, legal_action] inductive ForeignerAct where
  | collect | purchase
  deriving DecidableEq

@[legal_model] def foreignerActs : LegalModel (List ForeignerAct) :=
  ⟨{ source := art841p1
     methods := [.literal]
     conclusion := "采集与收购分别列为禁止行为。"
     scopeNote := "仅核采集、收购，不含其他行为。" },
   [.collect, .purchase]⟩

@[legal_model] def foreignerActTerms : LegalModel.EnumerationMapping foreignerActs :=
  { entries := [("采集", [.collect]), ("收购", [.purchase])] }

@[legal_model] def foreignerActConcepts :
    LegalModel (ForeignerAct → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := art841p1
     methods := [.literal]
     conclusion := "采集与收购均为主体实施的行为，具体差别由行为类型保留。"
     scopeNote := "共享 conduct 不表示二者同义，也不推出许可。" },
   fun _ => [.conduct]⟩

/-- 核第841条禁令。foreigner 表示主体为外国人；inChina 表示在中国境内；
covered 表示对象为国家重点保护野生植物及其种质资源；done 表示实施采集或收购。 -/
@[legal_model] def foreignerBan :
    LegalModel (ForeignerAct → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art841p1
     methods := [.literal, .systematic]
     conclusion := "外国人在中国境内采集或收购国家重点保护野生植物及其种质资源，一律禁止；本条未设批准或许可例外。"
     scopeNote := "只判断第841条。非外国人、境外行为或非国家重点保护野生植物及其种质资源不落入本条；不由此推定其他规则允许或禁止。"
     externalFacts := ["主体是否为外国人、行为是否发生在中国境内、对象是否国家重点保护野生植物及其种质资源、是否实施采集或收购。"] },
   fun act foreigner inChina covered done =>
     let conduct := (FactStatus.ofBool (decide (act ∈ foreignerActs.expected))).and done
     ((foreigner.and inChina).and covered).and conduct⟩

/-- 禁令成立须同时满足外国人、境内、受保护对象及行为四项；非外国人时本条不成立，
但不代表其他法律规定已排除违法性。 -/
theorem foreigner_ban_iff (act : ForeignerAct) (foreigner inChina covered done : FactStatus) :
    let r := foreignerBan.expected act foreigner inChina covered done
    (r = .established ↔ foreigner = .established ∧ inChina = .established ∧
      covered = .established ∧ done = .established) ∧
    (foreigner = .negated → r = .negated) := by
  cases act <;> dsimp only <;>
    exact ⟨by simp [foreignerBan, foreignerActs, FactStatus.ofBool,
        FactStatus.and_eq_established_iff, and_assoc],
      by intro hforeigner
         simp [foreignerBan, foreignerActs, FactStatus.ofBool,
           FactStatus.and, hforeigner]⟩

example :
    foreignerBan.expected .collect .established .established .established .established = .established ∧
    foreignerBan.expected .purchase .negated .established .established .established = .negated ∧
    foreignerBan.expected .collect .established .negated .established .established = .negated ∧
    foreignerBan.expected .purchase .established .established .undetermined .established = .undetermined := by
  decide

/-! ## 第842条：进出口批准、证明书与原植物出口禁令 -/

@[legal_source] def art842p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 842, "1"⟩
  quotation := "出口国家重点保护野生植物及其制品或者进出口中华人民共和国参加的国际公约所限制进出口的野生植物及其制品的，应当经依法批准，并取得允许进出口证明书或者标签，凭允许进出口证明书或者标签办理海关手续。国务院野生植物保护主管部门应当将有关野生植物进出口的资料抄送国务院生态环境主管部门。"

@[legal_source] def art842p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 842, "2"⟩
  quotation := "禁止出口未定名的或者新发现并有重要价值的野生植物及其制品。"

/-- 第842条事实输入。nationalKeyExport 与 conventionTrade 分别为第1款两条路径；
approved 为依法批准；certificateOrLabel 为允许进出口证明书或标签；
wildPlantProductExport 表示出口野生植物及其制品；unnamed、newlyDiscovered、importantValue
分别为未定名、新发现、有重要价值。 -/
@[legal_model] structure ExportFacts where
  nationalKeyExport : FactStatus
  conventionTrade : FactStatus
  approved : FactStatus
  certificateOrLabel : FactStatus
  wildPlantProductExport : FactStatus
  unnamed : FactStatus
  newlyDiscovered : FactStatus
  importantValue : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure ExportCheck where
  /-- 第1款进出口批准与证明书要求触发。 -/
  routeTriggered : FactStatus
  /-- 有批准要求但未依法批准。 -/
  approvalBreached : FactStatus
  /-- 有证明书或标签要求但未取得。 -/
  certificateBreached : FactStatus
  /-- 第2款禁止出口情形成立。 -/
  unnamedExportBan : FactStatus
  deriving DecidableEq, Repr

/-- 核第842条两项规则。第1款两条路径任一成立即触发批准及证明书或标签要求；
第2款出口禁令不以第1款批准或证明书为例外。海关手续具体办理及部门资料抄送不在本判断内。 -/
@[legal_model] def exportCheck : LegalModel (ExportFacts → ExportCheck) :=
  ⟨{ source := art842p1
     supporting := [⟨art842p2, .relatedProvision,
       "第2款另设未定名或新发现并有重要价值的野生植物及其制品的出口禁令。"⟩]
     methods := [.literal, .systematic]
     conclusion := "出口国家重点保护野生植物及其制品，或者进出口中国参加的国际公约限制进出口的野生植物及其制品的，须经依法批准并取得允许进出口证明书或标签。禁止出口未定名或者新发现并有重要价值的野生植物及其制品。"
     scopeNote := "只判断批准、证明书或标签要求及第2款出口禁令；不判断海关手续具体办理、部门资料抄送，不推定已获批准或已取得证明书。"
     assumptions := ["允许进出口证明书或者标签合为一项证明条件；第1款两条路径任一成立即触发同一要求。"]
     externalFacts := ["活动属于两条路径之一、是否依法批准、是否取得证明书或标签、对象是否未定名或新发现并有重要价值。"] },
   fun f =>
     let trigger := f.nationalKeyExport.or f.conventionTrade
     let unnamedCondition := f.unnamed.or (f.newlyDiscovered.and f.importantValue)
     ⟨trigger, trigger.and f.approved.not,
       trigger.and f.certificateOrLabel.not,
       f.wildPlantProductExport.and unnamedCondition⟩⟩

/-- 第1款两条路径任一触发批准与证明书要求，未获批准或未取得证明书各自成立；
第2款出口禁令独立依未定名或新发现并有重要价值判断，不因已获批准或证明书而解除。 -/
theorem export_check_iff (f : ExportFacts) :
    let r := exportCheck.expected f
    (r.routeTriggered = .established ↔
      f.nationalKeyExport = .established ∨ f.conventionTrade = .established) ∧
    (r.approvalBreached = .established ↔
      (f.nationalKeyExport = .established ∨ f.conventionTrade = .established) ∧
        f.approved = .negated) ∧
    (r.certificateBreached = .established ↔
      (f.nationalKeyExport = .established ∨ f.conventionTrade = .established) ∧
        f.certificateOrLabel = .negated) ∧
    (r.unnamedExportBan = .established ↔
      f.wildPlantProductExport = .established ∧
        (f.unnamed = .established ∨
          (f.newlyDiscovered = .established ∧ f.importantValue = .established))) := by
  dsimp only
  simp [exportCheck, FactStatus.and_eq_established_iff,
    factStatus_or_eq_established_iff, factStatus_not_eq_established_iff]

example :
    let f : ExportFacts :=
      ⟨.established, .negated, .established, .established, .established,
        .negated, .established, .established⟩
    let r := exportCheck.expected f
    r.routeTriggered = .established ∧ r.approvalBreached = .negated ∧
      r.certificateBreached = .negated ∧ r.unnamedExportBan = .established := by
  decide

example :
    let f : ExportFacts :=
      ⟨.negated, .established, .negated, .established, .established,
        .negated, .negated, .negated⟩
    let r := exportCheck.expected f
    r.routeTriggered = .established ∧ r.approvalBreached = .established ∧
      r.certificateBreached = .negated ∧ r.unnamedExportBan = .negated := by
  decide

end CnLaw.Semantics.Ecology.EcologicalCode.WildPlantProtection
