import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国关税法》第24条至第30条 ·
进出口货物完税价格（计税价格）的成交价格基础、计入与不计入费用、
估定顺位与扣除项目、出口计税价格与出口估定顺位

2024-04-26 第十四届全国人大常委会第九次会议通过，
2024-12-01 施行，全法共72条。
原文逐字核对财政部官网公布的现行全文与仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S066，S066 版本标注 .inForce，
施行日 2024-12-01，锚点 lexifina/china-law@8cfb75cfc5）。

本专题属第三章应纳税额的核心计价条款，只核第24—30条共七条：
第24条进口计税价格基础（成交价格＋运输及相关费用＋保险费）与成交价格定义、
成交价格应符合的四项条件；
第25条应计入计税价格的六类费用（含「购货佣金以外的佣金和经纪费」除外）；
第26条不计入计税价格的三类费用税收（含「保修费用除外」）；
第27条成交价格不合格或不能确定时依次以五种价格估定，
以及纳税人申请调整第三、四项次序的裁量权；
第28条按第27条第一款第三项估定时应扣除的三项目；
第29条出口计税价格基础与出口关税不计入；
第30条出口成交价格不能确定时依次以四种价格估定。

既有登记第11—14、19—23、44、50、51、66条（税率选择、措施货物税率、
强制与退税期限、复议顺序）不重证，本专题与之条款区间不重叠；

反隐藏冲突处理（严守 No-Hiding Rule）：
1. 第24条计税价格三要素（成交价格、运输及相关费用、保险费）合取，
   negated 主导；任一项被否定即不得据此得出计税价格，绝不臆算具体数额。
2. 第24条第三款四项条件各自带但书：第（一）项法定限制、转售地域限制、
   对价格无实质影响限制三类除外；第（三）项有收益但能按第25、26条调整除外；
   第（四）项有特殊关系但未影响价格除外。「符合条件」以
   （限制存在 ∧ 不落入除外）的取反或「落入除外」择一表达（established 主导），
   不得把但书静默抹去后写成纯粹禁止。四项条件整体合取，negated 主导。
3. 第25条计入费用须同时满足「由买方负担」「落入六类列举」
   「非购货佣金」三项；第（一）项「购货佣金以外的佣金和经纪费」
   把购货佣金排除在计入范围外，单列为 fail-closed 排除定理。
4. 第26条不计入判断须「落入三类列举」且「非保修费用」——
   第（一）项「但保修费用除外」意味着保修费用仍应计入，
   单列定理锁定，不得被「建设安装装配维修技术服务费不计入」吞掉。
5. 第27条估定触发为「成交价格不符合条件 或 不能确定」择一（or 主导）；
   「依次」体现顺位——后位方法只有在前位方法不可得时才可启用，
   用「前序不可得 ∧ 本方法可得」的 fail-closed 合取建模。
   第2款纳税人「可以申请调整第三项和第四项次序」是裁量授权，
   申请不等于获准，须经海关准许方生效（fail-closed，未核定保持未定）。
6. 第28条三项目扣除仅在「按第27条第一款第三项估定」时适用，
   属必要条件门控（fail-closed），非第三项估定时不扣除。
7. 第29条出口计税价格三要素合取；「出口关税不计入计税价格」
   作明确排除（对「计入」判断取反）；与进口第26条术语相对性分列，
   不共享单一共享谓词。
8. 第30条出口估定触发仅「成交价格不能确定」（与第27条进口触发条件不同，
   术语相对性分列）；四种方法顺位复用第27条的通用顺位计算，
   具体方法列表经外部核定，不在模型内臆造。

引文截断披露：第24条第3款、第25、26、27条第1款、第28、30条的镜像
quotation 止于引导句，法定列举项存入 externalFacts/scopeNote 而不伪造引文字句。

事实一律按 Organization.FactStatus 强克莱尼三值语义：
negated 主导 and、established 主导 or、not 保持 undetermined；
范围外返回未定（undetermined），不得编码为禁止或义务否定。
金额、费用数额、顺位取舍与具体方法可得性均由外部核定，模型不臆算。
-/

namespace CnLaw.Semantics.Economic.CustomsDuty.DutiableValue
open CnLaw CnLaw.Organization

-- ============ 第24条 进口计税价格基础与成交价格条件 ============

@[legal_source] def srcArt24p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_066", "2024-12-01", 24, "1"⟩
  quotation := "进口货物的计税价格以成交价格以及该货物运抵中华人民共和国境内输入地点起卸前的运输及其相关费用、保险费为基础确定。"

@[legal_source] def srcArt24p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_066", "2024-12-01", 24, "2"⟩
  quotation := "进口货物的成交价格，是指卖方向中华人民共和国境内销售该货物时买方为进口该货物向卖方实付、应付的，并按照本法第二十五条、第二十六条规定调整后的价款总额，包括直接支付的价款和间接支付的价款。"

@[legal_source] def srcArt24p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_066", "2024-12-01", 24, "3"⟩
  quotation := "进口货物的成交价格应当符合下列条件："

/-- 第24条第1款：进口计税价格以成交价格、运输及相关费用、保险费三要素合取为基础。 -/
@[legal_model] def importDutyBase : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt24p1
     methods := [.literal]
     conclusion := "进口货物计税价格以成交价格、运抵输入地点起卸前的运输及相关费用、保险费三者为基础确定。"
     scopeNote := "三要素合取，negated 主导；只判基础是否成立，不臆算具体数额；运输费涵盖『相关费用』，具体范围外部核定。"
     externalFacts := ["成交价格数额", "运输及相关费用数额", "保险费数额", "输入地点与起卸时点"] },
   fun transactionPrice freight insurance => (transactionPrice.and freight).and insurance⟩

theorem importDutyBase_established_iff (a b c : FactStatus) :
    importDutyBase.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem importDutyBase_negated_dominates (a b c : FactStatus) :
    importDutyBase.expected .negated b c = .negated ∧
      importDutyBase.expected a .negated c = .negated ∧
        importDutyBase.expected a b .negated = .negated := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第24条第2款：成交价格为实付、应付并按第25、26条调整后的价款总额。 -/
@[legal_model] def transactionValueAdjusted : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt24p2
     methods := [.literal]
     conclusion := "成交价格是买方为进口货物实付应付、并按第25、26条调整后的价款总额，含直接支付与间接支付的价款。"
     scopeNote := "实付应付与依法调整两项合取；直接支付与间接支付均计入『价款总额』，不再作为减免通道；具体数额外部核定。"
     externalFacts := ["买方实付应付款额", "是否含间接支付价款", "是否已按第25、26条调整"] },
   fun paidFully adjustedPer25_26 => paidFully.and adjustedPer25_26⟩

theorem transactionValueAdjusted_established_iff (a b : FactStatus) :
    transactionValueAdjusted.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem transactionValueAdjusted_negated_dominates (a b : FactStatus) :
    transactionValueAdjusted.expected .negated b = .negated ∧
      transactionValueAdjusted.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

/-- 第24条第3款第（一）项：处置使用不受限制，落入三类法定除外仍视为满足。 -/
@[legal_model] def conditionNoRestriction : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt24p3
     methods := [.literal]
     conclusion := "对买方处置或使用货物不予限制即满足条件；即便有限制，若属法律行政法规规定、转售地域或对价格无实质影响的限制，仍视为满足。"
     scopeNote := "限制存在时须落入三类除外之一方满足条件；三类除外择一（established 主导）；具体限制性质外部核定。"
     assumptions := ["statutoryException 合并三类除外：法律行政法规规定、转售地域限制、对价格无实质性影响的限制。"] },
   fun restrictionExists statutoryException => restrictionExists.not.or statutoryException⟩

theorem conditionNoRestriction_established_iff (a b : FactStatus) :
    conditionNoRestriction.expected a b = .established ↔
      a = .negated ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem conditionNoRestriction_exception_cures :
    conditionNoRestriction.expected .established .established = .established := by decide

/-- 第24条第3款第（四）项：无特殊关系，或有特殊关系但未影响成交价格。 -/
@[legal_model] def conditionNoSpecialRelation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt24p3
     methods := [.literal]
     conclusion := "买卖双方没有特殊关系，或者虽有特殊关系但未对成交价格产生影响，即满足该项条件。"
     scopeNote := "两分支择一（established 主导）；有特殊关系且影响价格时不满足；是否影响价格外部核定。" },
   fun specialRelation noPriceInfluence => specialRelation.not.or noPriceInfluence⟩

theorem conditionNoSpecialRelation_established_iff (a b : FactStatus) :
    conditionNoSpecialRelation.expected a b = .established ↔
      a = .negated ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem conditionNoSpecialRelation_influence_negates :
    conditionNoSpecialRelation.expected .established .negated = .negated := by decide

/-- 第24条第3款四项条件整体合取（第（二）（三）项结论由各条件判断给出，本模型判整体成立）。 -/
@[legal_model] def transactionValueConditions :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt24p3
     methods := [.literal, .systematic]
     supporting := [⟨srcArt24p2, .relatedProvision,
       "成交价格定义与成交价格条件是第24条的两层判断。"⟩]
     conclusion := "成交价格须同时满足四项条件；四项合取，任一项否定即不得采用该成交价格。"
     scopeNote := "四项条件各自带但书（见条件子模型）；第（二）项为价格未因搭售等无法确定、第（三）项为无未调整收益，均由外部核定后传入；不臆断条件满足。"
     externalFacts := ["第（一）项处置限制及除外", "第（二）项搭售等致无法确定", "第（三）项卖方取得收益及是否可调整", "第（四）项特殊关系及价格影响"] },
   fun c1 c2 c3 c4 => ((c1.and c2).and c3).and c4⟩

theorem transactionValueConditions_established_iff (a b c d : FactStatus) :
    transactionValueConditions.expected a b c d = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem transactionValueConditions_negated_dominates (a b c : FactStatus) :
    transactionValueConditions.expected .negated b c d = .negated ∧
      transactionValueConditions.expected a .negated c d = .negated ∧
        transactionValueConditions.expected a b .negated d = .negated ∧
          transactionValueConditions.expected a b c .negated = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

-- ============ 第25条 应计入费用 ============

@[legal_source] def srcArt25p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_066", "2024-12-01", 25, "1"⟩
  quotation := "进口货物的下列费用应当计入计税价格："

/-- 第25条：计入费用须由买方负担、落入六类列举、且非购货佣金，三项合取。 -/
@[legal_model] def includibleFee : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt25p1
     methods := [.literal]
     conclusion := "由买方负担并落入六类列举的费用应计入计税价格；第（一）项佣金经纪费须为购货佣金以外者。"
     scopeNote := "三项合取 negated 主导；六类列举为佣金和经纪费（购货佣金除外）、容器费、包装材料及劳务费、料件工具模具等价款及境外开发设计费、特许权使用费、转售收益；是否落入列举外部核定。"
     assumptions := ["purchaseCommission 表示该项费用是否为被排除的购货佣金。"] },
   fun itemListed borneByBuyer purchaseCommission => (itemListed.and borneByBuyer).and purchaseCommission.not⟩

theorem includibleFee_established_iff (a b c : FactStatus) :
    includibleFee.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

/-- 购货佣金无论是否由买方负担、是否落入列举，一律不计入（fail-closed 排除）。 -/
theorem includibleFee_purchase_commission_excluded (a b : FactStatus) :
    includibleFee.expected a b .established = .negated := by
  cases a <;> cases b <;> decide

-- ============ 第26条 不计入费用 ============

@[legal_source] def srcArt26p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_066", "2024-12-01", 26, "1"⟩
  quotation := "进口时在货物的价款中列明的下列费用、税收，不计入该货物的计税价格："

/-- 第26条：不计入判断须落入三类列举且非保修费用（第（一）项但书）。 -/
@[legal_model] def nonIncludibleFee : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt26p1
     methods := [.literal]
     conclusion := "在货物价款中列明并落入三类列举的费用税收不计入计税价格；第（一）项建设安装等费用中的保修费用除外。"
     scopeNote := "三类列举为进口后建设安装装配维修技术服务费（保修费用除外）、起卸后运输及相关费用保险费、进口关税及国内税收；保修费用仍计入。"
     assumptions := ["warrantyFee 表示该费用是否为第（一）项但书所指保修费用。"] },
   fun itemListed warrantyFee => itemListed.and warrantyFee.not⟩

theorem nonIncludibleFee_established_iff (a b : FactStatus) :
    nonIncludibleFee.expected a b = .established ↔
      a = .established ∧ b = .negated := by
  cases a <;> cases b <;> decide

/-- 保修费用即便落入第（一）项列举，也不得判为『不计入』（仍应计入）。 -/
theorem nonIncludibleFee_warranty_still_included (a : FactStatus) :
    nonIncludibleFee.expected a .established = .negated := by
  cases a <;> decide

-- ============ 第27条 估定触发与顺位、次序调整 ============

@[legal_source] def srcArt27p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_066", "2024-12-01", 27, "1"⟩
  quotation := "进口货物的成交价格不符合本法第二十四条第三款规定条件，或者成交价格不能确定的，海关经了解有关情况，并与纳税人进行价格磋商后，依次以下列价格估定该货物的计税价格："

@[legal_source] def srcArt27p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_066", "2024-12-01", 27, "2"⟩
  quotation := "纳税人可以向海关提供有关资料，申请调整前款第三项和第四项的适用次序。"

/-- 第27条第1款触发：成交价格不符合第24条第3款条件 或 不能确定，择一（or 主导）。 -/
@[legal_model] def appraisalTriggered : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt27p1
     methods := [.literal]
     conclusion := "成交价格不符合第24条第3款条件，或者成交价格不能确定的，方可启动海关估定。"
     scopeNote := "两情形择一即可（established 主导）；均被否定则不启动估定；是否不合格或不能确定外部核定。" },
   fun nonCompliant undeterminable => nonCompliant.or undeterminable⟩

theorem appraisalTriggered_established_iff (a b : FactStatus) :
    appraisalTriggered.expected a b = .established ↔
      a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem appraisalTriggered_negated_only_both (a : FactStatus) :
    appraisalTriggered.expected .negated .negated = .negated ∧
      appraisalTriggered.expected a .established = .established := by
  cases a <;> decide

/-- 顺位通用计算：后位方法须前序方法不可得且本方法可得（fail-closed）。进口五种、出口四种共用。 -/
@[legal_model] def methodAvailable : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt27p1
     methods := [.systematic]
     conclusion := "后位估定方法只有在前序方法不可得、且本方法可得时才可启用；出口估定四种方法同样按依次顺位，复用本顺位计算。"
     scopeNote := "顺位是 fail-closed 合取：前序不可得与本方法可得均须 established；前序是否可得、本方法是否可得由外部核定；不臆断任一方法实际可用。"
     assumptions := ["priorUnavailable 表示所有前序方法均已不可得这一核定事实。"] },
   fun priorUnavailable thisMethod => priorUnavailable.and thisMethod⟩

theorem methodAvailable_established_iff (a b : FactStatus) :
    methodAvailable.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

/-- 第27条第2款：纳税人申请调整第三、四项次序，须经海关准许方生效（裁量授权）。 -/
@[legal_model] def reorderEffective : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt27p2
     methods := [.literal]
     conclusion := "纳税人提供资料申请调整第三、四项次序，经海关准许后调整方生效。"
     scopeNote := "『可以申请』是裁量授权非自动生效；申请与海关准许两项合取；海关是否准许未核定时保持未定，不得推定已调整。"
     externalFacts := ["纳税人是否提出申请并提供资料", "海关是否准许调整"] },
   fun requested customsApproved => requested.and customsApproved⟩

theorem reorderEffective_established_iff (a b : FactStatus) :
    reorderEffective.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem reorderEffective_not_auto (a : FactStatus) :
    reorderEffective.expected a .undetermined ≠ .established ∧
      reorderEffective.expected a .negated = .negated := by
  cases a <;> decide

-- ============ 第28条 扣除项目 ============

@[legal_source] def srcArt28p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_066", "2024-12-01", 28, "1"⟩
  quotation := "按照本法第二十七条第一款第三项规定估定计税价格，应当扣除下列项目："

/-- 第28条：三项目扣除仅在按第27条第1款第三项估定时适用（必要条件门控）。 -/
@[legal_model] def deductibleItem : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt28p1
     methods := [.literal]
     supporting := [⟨srcArt27p1, .relatedProvision,
       "扣除义务仅绑定第27条第1款第三项单位价格法。"⟩]
     conclusion := "按第27条第1款第三项估定计税价格时，应扣除三项目；非该项估定时不扣除。"
     scopeNote := "门控合取 fail-closed；三项目为第一级销售环节通常利润和一般费用及通常佣金、起卸后运输及相关费用保险费、进口关税及国内税收；是否在第三项估定外部核定。" },
   fun method3Used itemListed => method3Used.and itemListed⟩

theorem deductibleItem_established_iff (a b : FactStatus) :
    deductibleItem.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem deductibleItem_not_method3 (a : FactStatus) :
    deductibleItem.expected .negated a = .negated := by
  cases a <;> decide

-- ============ 第29条 出口计税价格与出口关税不计入 ============

@[legal_source] def srcArt29p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_066", "2024-12-01", 29, "1"⟩
  quotation := "出口货物的计税价格以该货物的成交价格以及该货物运至中华人民共和国境内输出地点装载前的运输及其相关费用、保险费为基础确定。"

@[legal_source] def srcArt29p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_066", "2024-12-01", 29, "2"⟩
  quotation := "出口货物的成交价格，是指该货物出口时卖方为出口该货物应当向买方直接收取和间接收取的价款总额。"

@[legal_source] def srcArt29p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_066", "2024-12-01", 29, "3"⟩
  quotation := "出口关税不计入计税价格。"

/-- 第29条第1款：出口计税价格以成交价格、运输及相关费用、保险费三要素合取为基础。 -/
@[legal_model] def exportDutyBase : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt29p1
     methods := [.literal]
     conclusion := "出口货物计税价格以成交价格、运至输出地点装载前的运输及相关费用、保险费三者为基础确定。"
     scopeNote := "三要素合取 negated 主导；与进口第24条术语相对性分列（起卸前 vs 装载前），不共享谓词；不臆算数额。" },
   fun transactionPrice freight insurance => (transactionPrice.and freight).and insurance⟩

theorem exportDutyBase_established_iff (a b c : FactStatus) :
    exportDutyBase.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem exportDutyBase_negated_dominates (a b c : FactStatus) :
    exportDutyBase.expected .negated b c = .negated ∧
      exportDutyBase.expected a .negated c = .negated ∧
        exportDutyBase.expected a b .negated = .negated := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第29条第3款：出口关税不计入计税价格——对『计入』判断取反（明确排除）。 -/
@[legal_model] def exportTariffIncluded : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt29p3
     methods := [.literal]
     supporting := [⟨srcArt29p2, .relatedProvision,
       "出口成交价格为直接收取与间接收取的价款总额。"⟩]
     conclusion := "出口关税不计入出口货物的计税价格。"
     scopeNote := "对『出口关税计入计税价格』的判断恒为排除（取反）；与进口第26条第（三）项分列，属术语相对性；是否实际含出口关税外部核定。" },
   fun proposedInclusion => proposedInclusion.not⟩

theorem exportTariffIncluded_iff_negated (a : FactStatus) :
    exportTariffIncluded.expected a = .established ↔ a = .negated := by
  cases a <;> decide

theorem exportTariffIncluded_default_excluded :
    exportTariffIncluded.expected .established = .negated := by decide

-- ============ 第30条 出口估定触发与顺位 ============

@[legal_source] def srcArt30p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_066", "2024-12-01", 30, "1"⟩
  quotation := "出口货物的成交价格不能确定的，海关经了解有关情况，并与纳税人进行价格磋商后，依次以下列价格估定该货物的计税价格："

/-- 第30条触发：仅出口成交价格不能确定（与第27条进口触发条件不同，术语相对性）。 -/
@[legal_model] def exportAppraisalTriggered : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt30p1
     methods := [.literal]
     conclusion := "出口货物的成交价格不能确定的，方可启动海关依次估定。"
     scopeNote := "触发条件仅『不能确定』，不含第27条的『不符合条件』分支（两条规定不同，禁止归并）；能否确定外部核定。" },
   fun undeterminable => undeterminable⟩

theorem exportAppraisalTriggered_identity (a : FactStatus) :
    exportAppraisalTriggered.expected a = a := by rfl

theorem exportAppraisalTriggered_negated_no_appraisal :
    exportAppraisalTriggered.expected .negated = .negated := by decide

end CnLaw.Semantics.Economic.CustomsDuty.DutiableValue
