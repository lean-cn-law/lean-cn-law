import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》矿产资源开发生态保护（第773–777条）

法源：《中华人民共和国生态环境法典》（全国目录编号 `cn_07_001`），自2026-08-15施行。
条文逐字取自仓库锚点 `lexifina/china-law@8cfb75cfc5` 对应镜像文本
（`法律/生态环境法典/第0773条.md` 至 `第0777条.md`）；第739条、第1217条仅作同版
体系佐证或说明，不在本模块重复建模。第771、772条的原则、方针与国家保护性开采
安排不属于可直接裁断个人义务或违法的可判定规则，本模块不强行形式化。

## 阅读导航
1. 第773条第1款：矿业权出让合同须明确矿区生态修复要求；第2款：禁止使用国家明令
   淘汰的技术、工艺、设备（技术、工艺、设备三类分别核验）。
2. 第774条：勘查结束后探矿权人的清理义务与破坏地表植被时的恢复义务；“及时”与
   是否破坏植被均保留外部核定，未核定不推定违法。
3. 第775条：开采顺序、开采方法合理性；地下水资源保护与矿井水优先使用；避免、
   减少生态破坏（有损害不等于当然违反）；尾矿库建设、运行、闭库等阶段管理。
4. 第776条：严格保护岸线范围内禁止开采海砂；其他区域开发利用海砂须采取严格
   措施；载运海砂持有合法来源证明与开采者提供合法来源证明两项独立义务。
5. 第777条：煤炭资源乱采、滥挖等破坏行为禁令（并列保留“破坏煤炭资源”要件
   读法与列举行为本身即足读法两种解释）；煤矿企业环境污染治理与生态修复义务。

## 共用口径与边界
- 事实状态统一采用 `Organization.FactStatus`：`established` / `negated` /
  `undetermined`；缺证保持未定，不推定义务已违反，也不推定已履行。
- “及时”“合理”“严格措施”“国家明令淘汰”“破坏地表植被”“矿区生态修复要求”
  等开放概念一律作为外部核定事实输入，不设固定天数或数值阈值。
- 各条按各自主体、行为与对象分别建模，不将勘查、开采、海砂载运、煤炭开采等
  同名或近义术语合并为单一全局类型。
- 本模块只判断第773–777条直接规定的义务触发与违反状态，不代替被转致法律
  （如《矿产资源法》、生态修复方案与费用规则、行政处罚罚则）作实体判断。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.MineralResourcesEco
open CnLaw CnLaw.Organization

/-! ## 一、第773条：出让合同修复条款与禁用淘汰技术工艺设备 -/

/-- 第773条第1款：矿业权出让合同未明确矿区生态修复要求时的违反状态。
仅判断合同是否载明，不判断合同效力、违约责任或哪一方在先违反。 -/
@[legal_model] def art773ContractModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", .ordinary 773, "1"⟩,
        "矿业权出让合同应当明确矿区生态修复等有关要求。"⟩
     methods := [.literal]
     conclusion := "已订立矿业权出让合同而未明确矿区生态修复要求的，本款要求未满足；已明确的，本款不触发违反；合同是否存在或是否明确未核定时保持未定。"
     scopeNote := "仅核第1款合同内容义务的核心项“矿区生态修复”；“等有关要求”的其他内容及合同效力、缔约责任另核。"
     externalFacts := ["是否属于矿业权出让合同、合同是否明确矿区生态修复要求。"] },
   fun grantContract restorationSpecified =>
     grantContract.and restorationSpecified.not⟩

/-- 第773条第2款：勘查、开采矿产资源时使用国家明令淘汰的技术、工艺、设备。
三类对象分别核定，任一成立且从事勘查、开采即触及禁令；不得因其中一类未使用
而排除其他类别，也不得将未核定的类别推定为使用或未使用。 -/
@[legal_model] def art773EliminatedModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", .ordinary 773, "2"⟩,
        "勘查、开采矿产资源，应当遵守本法和有关生态环境法律法规的规定，防止污染环境、破坏生态；应当采用先进适用、符合生态环境保护要求的技术、工艺、设备，不得使用国家明令淘汰的技术、工艺、设备。"⟩
     methods := [.literal]
     conclusion := "从事勘查、开采矿产资源并使用国家明令淘汰的技术、工艺、设备中任一类的，触及本款禁令；未从事勘查、开采或三类均未使用的，禁令不触发。"
     scopeNote := "只核第2款末句绝对禁止的淘汰技术、工艺、设备；前段“先进适用、符合生态环境保护要求”的开放义务与“防止污染环境、破坏生态”不在此作确定化判断。"
     assumptions := ["“国家明令淘汰的技术、工艺、设备”以国家有权机关公布的淘汰目录及范围为准，模型只接收逐类核定结果。"]
     externalFacts := ["是否从事矿产资源勘查或开采；所使用对象是否属于国家明令淘汰的技术、工艺、设备。"] },
   fun scope tech process equipment =>
     scope.and ((tech.or process).or equipment)⟩

/-- 第773条两款可判定违反条件的充要刻画。 -/
theorem art773_breaches_iff
    (grantContract restorationSpecified scope tech process equipment : FactStatus) :
    (art773ContractModel.expected grantContract restorationSpecified = .established ↔
      grantContract = .established ∧ restorationSpecified = .negated) ∧
    (art773EliminatedModel.expected scope tech process equipment = .established ↔
      scope = .established ∧
        (tech = .established ∨ process = .established ∨ equipment = .established)) := by
  unfold art773ContractModel art773EliminatedModel
  dsimp only
  constructor
  · cases grantContract <;> cases restorationSpecified <;> decide
  · cases scope <;> cases tech <;> cases process <;> cases equipment <;> decide

/-! ## 二、第774条：勘查结束后的清理与植被恢复 -/

/-- 第774条探矿权人的两项作为义务，返回（清理违反状态，恢复违反状态）。
- 清理义务：勘查活动结束且行为人为探矿权人时触发，不以破坏地表植被为条件；
- 恢复义务：除上述范围外，还须破坏地表植被的事实成立才触发。
“及时”分别作为清理及时性、恢复及时性的外部核定事实，不换算为固定期限。 -/
@[legal_model] def art774DutiesModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", .ordinary 774, "1"⟩,
        "勘查活动结束后，探矿权人应当及时对勘查区域进行清理；破坏地表植被的，应当及时恢复。"⟩
     methods := [.literal, .systematic]
     conclusion := "勘查结束后探矿权人即负清理义务；恢复义务另以破坏地表植被为前提。两项违反分别要求适用主体、触发事实与义务未及时履行同时成立。"
     scopeNote := "仅核第774条的清理与恢复义务是否违反，不判断探矿权是否存在争议、清理合格标准、恢复验收或其他法律下的责任。"
     externalFacts := ["勘查活动是否结束、行为人是否为探矿权人、是否破坏地表植被、清理与恢复是否及时。"] },
   fun explorationEnded isExplorerHolder vegetationDamaged cleanupTimely restorationTimely =>
     let scope := explorationEnded.and isExplorerHolder
     let cleanupBreach := scope.and cleanupTimely.not
     let restorationBreach := (scope.and vegetationDamaged).and restorationTimely.not
     (cleanupBreach, restorationBreach)⟩

/-- 第774条两项违反的充要条件：均须勘查结束、主体为探矿权人，恢复义务另需
破坏地表植被，且各自未及时履行。 -/
theorem art774_duties_iff
    (explorationEnded isExplorerHolder vegetationDamaged cleanupTimely restorationTimely : FactStatus) :
    let out := art774DutiesModel.expected explorationEnded isExplorerHolder
      vegetationDamaged cleanupTimely restorationTimely
    (out.1 = .established ↔
      explorationEnded = .established ∧ isExplorerHolder = .established ∧
        cleanupTimely = .negated) ∧
    (out.2 = .established ↔
      explorationEnded = .established ∧ isExplorerHolder = .established ∧
        vegetationDamaged = .established ∧ restorationTimely = .negated) := by
  unfold art774DutiesModel
  dsimp only
  constructor
  · cases explorationEnded <;> cases isExplorerHolder <;> cases vegetationDamaged <;>
      cases cleanupTimely <;> cases restorationTimely <;> decide
  · cases explorationEnded <;> cases isExplorerHolder <;> cases vegetationDamaged <;>
      cases cleanupTimely <;> cases restorationTimely <;> decide

/-- 第774条关键边界：
1. 未破坏地表植被时，恢复义务不触发，即使清理不及时已构成清理违反；
2. 勘查活动未结束的，清理与恢复两项均不触发；
3. 已破坏植被但恢复是否及时未核定时，恢复违反保持未定，不推定违法。 -/
theorem art774_boundaries
    (explorationEnded isExplorerHolder vegetationDamaged cleanupTimely restorationTimely : FactStatus) :
    (vegetationDamaged = .negated →
      (art774DutiesModel.expected explorationEnded isExplorerHolder
        vegetationDamaged cleanupTimely restorationTimely).2 = .negated) ∧
    (explorationEnded = .negated →
      let out := art774DutiesModel.expected explorationEnded isExplorerHolder
        vegetationDamaged cleanupTimely restorationTimely
      out.1 = .negated ∧ out.2 = .negated) ∧
    (explorationEnded = .established → isExplorerHolder = .established →
      vegetationDamaged = .established →
      (art774DutiesModel.expected explorationEnded isExplorerHolder
        vegetationDamaged cleanupTimely .undetermined).2 = .undetermined) := by
  unfold art774DutiesModel
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro hdamage
    subst vegetationDamaged
    cases explorationEnded <;> cases isExplorerHolder <;> cases cleanupTimely <;>
      cases restorationTimely <;> decide
  · intro hended
    subst explorationEnded
    cases isExplorerHolder <;> cases vegetationDamaged <;> cases cleanupTimely <;>
      cases restorationTimely <;> decide
  · intro hended hholder hdamage
    subst explorationEnded
    subst isExplorerHolder
    subst vegetationDamaged
    decide

/-! ## 三、第775条：开采顺序方法、地下水与矿区生态系统及尾矿库管理 -/

/-- 第775条第1款“采取合理的开采顺序、开采方法”部分。开采矿产资源的，
顺序或方法任一不合理即违反；合理与不合理均须外部核定。 -/
@[legal_model] def art775OrderMethodModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", .ordinary 775, "1"⟩,
        "开采矿产资源，应当采取合理的开采顺序、开采方法；采取有效措施保护地下水资源，并优先使用矿井水；避免、减少对矿区森林、草原、耕地、湿地、江河湖泊、海洋等生态系统的破坏；加强对尾矿库建设、运行、闭库等活动的管理，防范生态环境风险。"⟩
     methods := [.literal]
     conclusion := "从事矿产资源开采而未采取合理的开采顺序或未采取合理的开采方法的，任一项即不满足本句要求；两项均合理时不触发。"
     scopeNote := "仅核开采顺序与开采方法的合理性要求，不判断具体采矿工艺标准、回采率或其他规范下的技术义务。"
     externalFacts := ["是否开采矿产资源、开采顺序是否合理、开采方法是否合理。"] },
   fun mining orderReasonable methodReasonable =>
     mining.and (orderReasonable.not.or methodReasonable.not)⟩

/-- 第775条第1款“保护地下水资源并优先使用矿井水”部分。两个要求均须满足；
保护措施或优先使用矿井水任一未达到的即违反。矿井水是否存在及优先使用是否可行
作为外部事实，不在模型中设定统一条件。 -/
@[legal_model] def art775GroundwaterModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", .ordinary 775, "1"⟩,
        "开采矿产资源，应当采取合理的开采顺序、开采方法；采取有效措施保护地下水资源，并优先使用矿井水；避免、减少对矿区森林、草原、耕地、湿地、江河湖泊、海洋等生态系统的破坏；加强对尾矿库建设、运行、闭库等活动的管理，防范生态环境风险。"⟩
     methods := [.literal]
     conclusion := "开采矿产资源时，未采取有效措施保护地下水资源或未优先使用矿井水的，任一项即不满足本句要求；缺证保持未定。"
     scopeNote := "仅核本句两项要求，不判断地下水保护措施的技术标准、矿井水利用比例或水资源许可。"
     externalFacts := ["是否开采矿产资源、是否采取有效措施保护地下水资源、是否已按可行条件优先使用矿井水。"] },
   fun mining protectionEffective priorityMet =>
     mining.and (protectionEffective.not.or priorityMet.not)⟩

/-- 第775条第1款“避免、减少对矿区生态系统破坏”部分。
文本要求“避免、减少”而非绝对“不得破坏”；破坏事实存在但已采取有效措施避免、
减少破坏的，不当然构成违反，须结合外部核定。 -/
@[legal_model] def art775MitigationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", .ordinary 775, "1"⟩,
        "开采矿产资源，应当采取合理的开采顺序、开采方法；采取有效措施保护地下水资源，并优先使用矿井水；避免、减少对矿区森林、草原、耕地、湿地、江河湖泊、海洋等生态系统的破坏；加强对尾矿库建设、运行、闭库等活动的管理，防范生态环境风险。"⟩
     methods := [.literal]
     conclusion := "开采矿产资源、对矿区生态系统造成破坏且未有效避免、减少破坏的，才触发本句违反；仅证明存在破坏而证明已有效避免、减少破坏的，不成立违反。"
     scopeNote := "仅将“避免、减少破坏”作为非绝对结果义务刻画；不判断具体生态损害程度、修复标准或其他条文下的生态修复义务。森林、草原、耕地、湿地、江河湖泊、海洋为列举，等字范围内其他生态系统的认定保留外部核定。"
     assumptions := ["有效避免、减少破坏指达到本句要求的外部核定状态，不在模型内设定统一技术指标。"]
     externalFacts := ["是否开采矿产资源、是否造成生态系统破坏、是否采取措施有效避免或减少破坏。"] },
   fun mining ecosystemDamage mitigationEffective =>
     (mining.and ecosystemDamage).and mitigationEffective.not⟩

/-- 第775条第1款“尾矿库建设、运行、闭库等活动的管理”部分。
尾矿库建设、运行、闭库任一阶段管理欠缺或其他同类风险活动管理欠缺，且从事
矿产资源开采的，触发违反；“等”字开放范围由外部核定补充。 -/
@[legal_model] def art775TailingsModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", .ordinary 775, "1"⟩,
        "开采矿产资源，应当采取合理的开采顺序、开采方法；采取有效措施保护地下水资源，并优先使用矿井水；避免、减少对矿区森林、草原、耕地、湿地、江河湖泊、海洋等生态系统的破坏；加强对尾矿库建设、运行、闭库等活动的管理，防范生态环境风险。"⟩
     methods := [.literal]
     conclusion := "开采矿产资源且尾矿库建设、运行、闭库任一阶段管理欠缺，或其他同类活动管理欠缺的，触发本句违反；均无欠缺的不触发。"
     scopeNote := "仅核尾矿库各阶段管理欠缺的触发逻辑；“加强管理”“防范生态环境风险”的开放标准及具体行政规范另核，不将尾矿库事故结果直接等同于本句违反。"
     externalFacts := ["是否开采矿产资源、尾矿库建设管理是否欠缺、运行管理是否欠缺、闭库管理是否欠缺、等字范围内其他活动管理是否欠缺。"] },
   fun mining constructionFailed operationFailed closureFailed otherFailed =>
     mining.and (((constructionFailed.or operationFailed).or closureFailed).or otherFailed)⟩

/-- 第775条开采顺序与方法违反的充要条件。 -/
theorem art775_order_method_iff
    (mining orderReasonable methodReasonable : FactStatus) :
    art775OrderMethodModel.expected mining orderReasonable methodReasonable = .established ↔
      mining = .established ∧
        (orderReasonable = .negated ∨ methodReasonable = .negated) := by
  unfold art775OrderMethodModel
  dsimp only
  cases mining <;> cases orderReasonable <;> cases methodReasonable <;> decide

/-- 第775条地下水、生态破坏避免减少、尾矿库管理三项违反的充要条件。 -/
theorem art775_component_breaches_iff
    (mining protectionEffective priorityMet : FactStatus)
    (mining2 ecosystemDamage mitigationEffective : FactStatus)
    (mining3 constructionFailed operationFailed closureFailed otherFailed : FactStatus) :
    (art775GroundwaterModel.expected mining protectionEffective priorityMet = .established ↔
      mining = .established ∧
        (protectionEffective = .negated ∨ priorityMet = .negated)) ∧
    (art775MitigationModel.expected mining2 ecosystemDamage mitigationEffective = .established ↔
      mining2 = .established ∧ ecosystemDamage = .established ∧
        mitigationEffective = .negated) ∧
    (art775TailingsModel.expected mining3 constructionFailed operationFailed
        closureFailed otherFailed = .established ↔
      mining3 = .established ∧
        (constructionFailed = .established ∨ operationFailed = .established ∨
          closureFailed = .established ∨ otherFailed = .established)) := by
  unfold art775GroundwaterModel art775MitigationModel art775TailingsModel
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · cases mining <;> cases protectionEffective <;> cases priorityMet <;> decide
  · cases mining2 <;> cases ecosystemDamage <;> cases mitigationEffective <;> decide
  · cases mining3 <;> cases constructionFailed <;> cases operationFailed <;>
      cases closureFailed <;> cases otherFailed <;> decide

/-! ## 四、第776条：严格保护岸线海砂开采禁令、其他区域保护与来源证明 -/

/-- 第776条“禁止在严格保护岸线范围内开采海砂”。范围由同版第739条第1款
规定的沿海省级人民政府划定并发布，模型仅接收是否位于该范围内的核定结果。
本条未见但书，因而是绝对禁令；但范围未知时保持未定，不推定在范围内或范围外。 -/
@[legal_model] def art776BanModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", .ordinary 776, "1"⟩,
        "禁止在严格保护岸线范围内开采海砂。依法在其他区域开发利用海砂资源，应当采取严格措施，保护海洋生态。载运海砂资源应当持有合法来源证明；海砂开采者应当为载运海砂的船舶提供合法来源证明。"⟩
     methods := [.literal, .systematic]
     supporting :=
       [⟨⟨⟨.registered "cn_07_001", "2026-08-15", .ordinary 739, "1"⟩,
          "国家严格保护海洋自然岸线，建立健全自然岸线控制制度。沿海省、自治区、直辖市人民政府负责划定严格保护岸线的范围并发布。"⟩,
         .relatedProvision, "第739条第1款明确严格保护岸线范围由沿海省级人民政府划定并发布，本模型仅接收范围核定结果。"⟩]
     conclusion := "开采海砂且位于依法划定发布的严格保护岸线范围内的，触及第一句绝对禁令；范围未核定时保持未定。"
     scopeNote := "仅核第776条第一句的空间禁令，不自行划定岸线范围，不判断海岸线规划、海域使用权或第1217条罚则。"
     externalFacts := ["是否实施海砂开采、是否位于依法划定并发布的严格保护岸线范围内。"] },
   fun miningSeaSand withinStrictProtectedShoreline =>
     miningSeaSand.and withinStrictProtectedShoreline⟩

/-- 第776条“依法在其他区域开发利用海砂资源，应当采取严格措施，保护海洋生态”。
以严格保护岸线范围之外为区域边界；第一句绝对禁令区域与本句其他区域互补。
“严格措施”为开放概念，其是否达到生态环境保护要求由外部核定。 -/
@[legal_model] def art776OtherAreaModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", .ordinary 776, "1"⟩,
        "禁止在严格保护岸线范围内开采海砂。依法在其他区域开发利用海砂资源，应当采取严格措施，保护海洋生态。载运海砂资源应当持有合法来源证明；海砂开采者应当为载运海砂的船舶提供合法来源证明。"⟩
     methods := [.literal, .systematic]
     supporting :=
       [⟨⟨⟨.registered "cn_07_001", "2026-08-15", .ordinary 739, "1"⟩,
          "国家严格保护海洋自然岸线，建立健全自然岸线控制制度。沿海省、自治区、直辖市人民政府负责划定严格保护岸线的范围并发布。"⟩,
         .relatedProvision, "第739条第1款明确严格保护岸线范围由沿海省级人民政府划定并发布，范围之外为其他区域。"⟩]
     conclusion := "在严格保护岸线范围之外的其他区域开发利用海砂资源而未采取严格措施保护海洋生态的，触发本句违反；在严格保护岸线范围内实施开采的由第一句禁令单独评价。"
     scopeNote := "仅核其他区域开发利用海砂的严格措施义务，不判断开发利用是否取得海域使用、采矿等许可，也不将“依法”解释为需另行证明许可齐备后才发生本义务。"
     assumptions := ["“严格保护岸线范围内”与“其他区域”按二元空间划分处理，范围核定未定时两者均不推定成立。"]
     externalFacts := ["是否开发利用海砂资源、是否位于严格保护岸线范围之外、所采取的保护海洋生态措施是否达到严格措施要求。"] },
   fun developingSeaSand withinStrictProtectedShoreline strictMeasuresEffective =>
     (developingSeaSand.and withinStrictProtectedShoreline.not).and
       strictMeasuresEffective.not⟩

/-- 第776条后两句的两项独立证明义务：
1. 载运海砂资源的主体应当持有合法来源证明；
2. 海砂开采者应当为载运海砂的船舶提供合法来源证明。
两项义务主体不同、触发行为相同（载运海砂资源），任一违反不自动决定另一项。 -/
@[legal_model] def art776ProofModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", .ordinary 776, "1"⟩,
        "禁止在严格保护岸线范围内开采海砂。依法在其他区域开发利用海砂资源，应当采取严格措施，保护海洋生态。载运海砂资源应当持有合法来源证明；海砂开采者应当为载运海砂的船舶提供合法来源证明。"⟩
     methods := [.literal]
     conclusion := "载运海砂资源而未持有合法来源证明的，载运者违反本条；海砂开采者未为载运海砂的船舶提供合法来源证明的，开采者违反本条；未载运海砂时两项均不触发。"
     scopeNote := "仅核两项证明义务的相对主体与触发条件，不判断合法来源证明的签发机关、具体格式、真伪鉴定或第1217条行政责任；亦不将其中一项违反推定为另一项违反。"
     externalFacts := ["是否载运海砂资源、载运者是否持有合法来源证明、行为人是否为海砂开采者、开采者是否向载运海砂的船舶提供合法来源证明。"] },
   fun carryingSeaSand holdsOriginProof isSeaSandMiner providesOriginProof =>
     let carrierBreach := carryingSeaSand.and holdsOriginProof.not
     let minerBreach := (isSeaSandMiner.and carryingSeaSand).and providesOriginProof.not
     (carrierBreach, minerBreach)⟩

/-- 第776条空间禁令与其他区域义务的充要条件及范围未定边界。 -/
theorem art776_shoreline_iff (mining developing inside measures : FactStatus) :
    (art776BanModel.expected mining inside = .established ↔
      mining = .established ∧ inside = .established) ∧
    (art776OtherAreaModel.expected developing inside measures = .established ↔
      developing = .established ∧ inside = .negated ∧ measures = .negated) ∧
    (art776BanModel.expected .established .undetermined = .undetermined ∧
      art776OtherAreaModel.expected .established .undetermined .negated = .undetermined) := by
  unfold art776BanModel art776OtherAreaModel
  dsimp only
  refine ⟨?_, ?_, by decide⟩
  · cases mining <;> cases inside <;> decide
  · cases developing <;> cases inside <;> cases measures <;> decide

/-- 第776条后两句两项来源证明义务的充要条件及相互独立边界。 -/
theorem art776_proof_duties_iff
    (carryingSeaSand holdsOriginProof isSeaSandMiner providesOriginProof : FactStatus) :
    let out := art776ProofModel.expected carryingSeaSand holdsOriginProof
      isSeaSandMiner providesOriginProof
    (out.1 = .established ↔
      carryingSeaSand = .established ∧ holdsOriginProof = .negated) ∧
    (out.2 = .established ↔
      isSeaSandMiner = .established ∧ carryingSeaSand = .established ∧
        providesOriginProof = .negated) ∧
    (art776ProofModel.expected .negated .negated .established .negated =
      (.negated, .negated)) ∧
    (art776ProofModel.expected .established .negated .negated .undetermined =
      (.established, .negated)) := by
  unfold art776ProofModel
  dsimp only
  refine ⟨?_, ?_, by decide, by decide⟩
  · cases carryingSeaSand <;> cases holdsOriginProof <;> decide
  · cases isSeaSandMiner <;> cases carryingSeaSand <;> cases providesOriginProof <;> decide

/-! ## 五、第777条：煤炭资源破坏禁令与煤矿企业生态环境治理义务 -/

/-- 第777条第1款“禁止任何乱采、滥挖等破坏煤炭资源的行为”。
文本存在两种并存的文义读法，本模型以 `requiresCoalDamage` 显式区分而不预选：
- `true`（句法中心语读法）：乱采、滥挖、其他同类行为须造成破坏煤炭资源的
  结果，破坏结果未成立时不触发禁令；
- `false`（列举行为本身即足读法）：只要属于乱采、滥挖或等字范围内其他行为，
  不问破坏结果是否另有证明即触及禁令。
“等”字开放范围由外部核定补充。 -/
@[legal_model] def art777CoalBanModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Bool →
      FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", .ordinary 777, "1"⟩,
        "国家依法保护煤炭资源，禁止任何乱采、滥挖等破坏煤炭资源的行为。"⟩
     methods := [.literal, .systematic]
     conclusion := "乱采、滥挖或等字范围内其他行为，在行为要件成立且（按句法中心语读法）破坏煤炭资源结果成立时触及禁令；是否要求破坏结果属于两种解释分歧，模型不擅自择一。"
     scopeNote := "仅核第777条第1款禁令的行为与结果要件，不判断合法持证开采范围内的正常作业、煤炭资源储量破坏程度或具体行政刑事责任；第2款采煤沉陷区国家治理推进属于政策性安排，不转为个人可判定违反。"
     assumptions := ["`requiresCoalDamage` 是保留两种解释的模型参数，不是法条明文要件；使用时应由解释适用者说明所选读法，分歧时保持未定。"]
     externalFacts := ["是否实施乱采、滥挖或等字范围内其他破坏煤炭资源行为、该行为是否破坏煤炭资源、等字开放范围的具体认定。"] },
   fun disorderlyMining excessiveDigging otherDestructiveAct damagesCoalResources requiresCoalDamage =>
     let acts := (disorderlyMining.or excessiveDigging).or otherDestructiveAct
     match requiresCoalDamage with
     | true => acts.and damagesCoalResources
     | false => acts⟩

/-- 第777条第1款两种文义读法的审慎合并结论：两读法同归成立时成立，同归
否定时否定；读法分歧或任一未定时保持未定，不预设优先读法。 -/
@[legal_model] def art777CoalBanConsensusModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", .ordinary 777, "1"⟩,
        "国家依法保护煤炭资源，禁止任何乱采、滥挖等破坏煤炭资源的行为。"⟩
     methods := [.literal, .systematic]
     conclusion := "并列句法中心语读法与列举行为即足读法；两读法同归成立或同归否定时取该结论，两读法分歧或任一未定时保持未定。"
     scopeNote := "仅为解释分歧下的审慎合并结论，不表示已有权解释选定任一种读法；个案适用仍应由适用者说明解释依据。"
     externalFacts := ["乱采、滥挖或等字范围内其他行为、是否破坏煤炭资源、等字开放范围。"] },
   fun disorderlyMining excessiveDigging otherDestructiveAct damagesCoalResources =>
     let narrow := art777CoalBanModel.expected disorderlyMining excessiveDigging
       otherDestructiveAct damagesCoalResources true
     let broad := art777CoalBanModel.expected disorderlyMining excessiveDigging
       otherDestructiveAct damagesCoalResources false
     match narrow, broad with
     | .established, .established => .established
     | .negated, .negated => .negated
     | _, _ => .undetermined⟩

/-- 第777条第3款煤矿企业义务：依法开展矿区生态环境综合治理，履行环境污染
治理和生态修复义务。仅核煤矿企业身份与综合治理、污染治理、生态修复三类义务
是否履行；具体修复方案、费用提取与验收标准由被转致规定另行处理。 -/
@[legal_model] def art777CoalMineModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", .ordinary 777, "3"⟩,
        "煤矿企业应当依法开展矿区生态环境综合治理，履行环境污染治理和生态修复义务。"⟩
     methods := [.literal, .systematic]
     conclusion := "煤矿企业未开展矿区生态环境综合治理、未履行环境污染治理义务或未履行生态修复义务中任一类的，触发本款违反；三类义务均履行的不触发。"
     scopeNote := "仅核第777条第3款义务主体与三类义务的履行状态；“依法”所转致的矿区生态修复方案、费用提取、验收标准等不作实体判断。"
     externalFacts := ["是否为煤矿企业、是否未依法开展矿区生态环境综合治理、是否未履行环境污染治理义务、是否未履行生态修复义务。"] },
   fun isCoalMineEnterprise governanceFailed pollutionFailed restorationFailed =>
     isCoalMineEnterprise.and
       ((governanceFailed.or pollutionFailed).or restorationFailed)⟩

/-- 第777条煤炭资源破坏禁令（两种读法并列）与煤矿企业治理义务的充要条件。 -/
theorem art777_coal_and_restoration_iff
    (disorderlyMining excessiveDigging otherDestructiveAct damagesCoalResources : FactStatus)
    (isCoalMineEnterprise governanceFailed pollutionFailed restorationFailed : FactStatus) :
    (art777CoalBanModel.expected disorderlyMining excessiveDigging otherDestructiveAct
        damagesCoalResources true = .established ↔
      (disorderlyMining = .established ∨ excessiveDigging = .established ∨
          otherDestructiveAct = .established) ∧ damagesCoalResources = .established) ∧
    (art777CoalBanModel.expected disorderlyMining excessiveDigging otherDestructiveAct
        damagesCoalResources false = .established ↔
      disorderlyMining = .established ∨ excessiveDigging = .established ∨
        otherDestructiveAct = .established) ∧
    (art777CoalBanModel.expected .established .negated .negated .negated true = .negated ∧
      art777CoalBanModel.expected .established .negated .negated .negated false = .established) ∧
    (art777CoalBanConsensusModel.expected .established .negated .negated .negated = .undetermined ∧
      art777CoalBanConsensusModel.expected .established .negated .negated .established = .established ∧
      art777CoalBanConsensusModel.expected .negated .negated .negated .established = .negated) ∧
    (art777CoalMineModel.expected isCoalMineEnterprise governanceFailed pollutionFailed
        restorationFailed = .established ↔
      isCoalMineEnterprise = .established ∧
        (governanceFailed = .established ∨ pollutionFailed = .established ∨
          restorationFailed = .established)) := by
  unfold art777CoalBanModel art777CoalBanConsensusModel art777CoalMineModel
  dsimp only
  refine ⟨?_, ?_, by decide, by decide, ?_⟩
  · cases disorderlyMining <;> cases excessiveDigging <;> cases otherDestructiveAct <;>
      cases damagesCoalResources <;> decide
  · cases disorderlyMining <;> cases excessiveDigging <;> cases otherDestructiveAct <;>
      decide
  · cases isCoalMineEnterprise <;> cases governanceFailed <;> cases pollutionFailed <;>
      cases restorationFailed <;> decide

end CnLaw.Semantics.Ecology.EcologicalCode.MineralResourcesEco
