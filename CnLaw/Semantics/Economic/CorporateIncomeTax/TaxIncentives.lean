import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国企业所得税法》第29条至第36条 · 税收优惠

2007-03-16 第十届全国人民代表大会第五次会议通过（主席令第六十三号），
2017-02-24 第一次修正，2018-12-29 第十三届全国人大常委会第七次会议
第二次修正（主席令第二十三号），全法共 60 条，现行文本施行日 2018-12-29。
原文逐字核对国家税务总局政策法规库与 12366 平台现行全文，并与仓库固定
逐条规范层镜像 CnLawNational.N.Economic.S040 / CnLawNational.S.Economic.S040
双向一致（s_29—s_36 均为 .inForce；s_29—s_34、s_36 标注 .discretionaryMay，
s_35 无该标注，映射条文中的「可以」裁量授权与「由国务院规定」羁束授权）。

本专题只核第四章税收优惠第29—36条八条。既有登记第2、3、9、10、18、28、
37、54、55 条与在审 feat PR（第4、5、6、7、8、11—16、19、22 条）均不触及
本区间。第25—28、37 条以下不在本专题范围。

反隐藏冲突处理（严守 No-Hiding Rule）：
1. 第29条「可以决定减征或者免征」是裁量授权，不是羁束义务；本模型输出的
   established 表示「本条授权及于该部分、享有减免资格」，不表示税务机关
   必须批准。范围严格限定「属于地方分享的部分」，中央分享部分不在本条授权
   范围，本条授权不及于（范围限定，非禁止减免）。自治州、自治县层级决定
   减征免征「须报省、自治区、直辖市人民政府批准」，批准是决定生效的必要
   条件（fail-closed）：未决定或未获批准，减征免征不成立。
2. 第30条「可以……加计扣除」是裁量许可，两类支出择一（研发费用；安置
   残疾人员及国家鼓励安置的其他就业人员工资）；第（二）项「国家鼓励安置的
   其他就业人员」为开放列举，由外部核定，不臆断穷尽。
3. 第31条「可以按投资额的一定比例抵扣」以「创业投资企业」主体适格与
   「从事国家需要重点扶持和鼓励的创业投资」业务符合两项合取为资格要件；
   「一定比例」为外置参数，由外部核定，本模型不臆算比例数值。
4. 第32条「确需加速折旧」是适用本条的必要条件（fail-closed），「可以缩短
   折旧年限或者采取加速折旧的方法」是二择一裁量授权（established 主导 or）；
   「技术进步等原因」的「等」为开放列举，由外部核定。
5. 第33条「综合利用资源，生产符合国家产业政策规定的产品所取得的收入」
   两项合取（negated 主导 and）方可「减计收入」（裁量许可）。
6. 第34条「环境保护、节能节水、安全生产等专用设备」的「等」为开放列举，
   是否落入由外部核定；「一定比例」为外置参数，本模型不臆算。
7. 第35条「具体办法由国务院规定」是授权转致条款，本法文本本身不含可直接
   适用的优惠内容；对「本法下具体优惠内容」的查询恒为未定，须外部核定国务院
   办法，严禁臆造具体优惠（范围外未定铁律）。
8. 第36条触发条件二择一「国民经济和社会发展的需要」或「突发事件等原因对
   企业经营活动产生重大影响」（established 主导 or；「等」为开放列举），
   满足者国务院「可以制定」专项优惠政策（裁量授权），并「报全国人民代表
   大会常务委员会备案」（程序要件）。
9. 「减征/免征」「加计扣除」「抵扣应纳税所得额」「减计收入」「税额抵免」
   「专项优惠政策」是不同法律效果的优惠方式，按术语相对性分列，不归并为
   单一共享谓词；「可以」（裁量授权/许可）与「须/由……规定」（羁束义务/
   授权）分列，不得互相替换。

事实一律按 Organization.FactStatus 强克莱尼三值语义：negated 主导 and、
established 主导 or、not 保持 undetermined；范围外返回未定（undetermined），
不得编码为禁止或许可否定。具体比例、年限、收入与设备归类均由外部核定。
-/

namespace CnLaw.Semantics.Economic.CorporateIncomeTax.TaxIncentives
open CnLaw CnLaw.Organization

-- ==================== 第29条 民族自治地方减征免征 ====================

/-- 第29条第一句：民族自治地方的自治机关对本民族自治地方的企业应缴纳的
    企业所得税中属于地方分享的部分，可以决定减征或者免征。 -/
@[legal_source] def srcArt29a : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 29, "1"⟩
  quotation := "民族自治地方的自治机关对本民族自治地方的企业应缴纳的企业所得税中属于地方分享的部分，可以决定减征或者免征。"

/-- 第29条第二句：自治州、自治县决定减征或者免征的，须报省、自治区、直辖市人民政府批准。 -/
@[legal_source] def srcArt29b : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 29, "1"⟩
  quotation := "自治州、自治县决定减征或者免征的，须报省、自治区、直辖市人民政府批准。"

/-- 本条减征免征授权是否及于该所得部分：仅「属于地方分享的部分」落入本条范围。
    输出 established 表示「享有本条减免资格」（裁量授权及于），不表示必须批准。 -/
@[legal_model] def localShareScope : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt29a
     methods := [.literal, .systematic]
     conclusion := "本条减征免征授权只及于属于地方分享的企业所得税部分；自治机关可以决定减征或者免征。"
     scopeNote := "输入 isLocalShare 表示该部分是否属于地方分享。established 表示本条授权及于、享有减免资格（裁量授权，非必须批准）；negated 表示中央分享部分明确不在本条授权范围（本条不适用，非禁止减免）；undetermined 表示归属未核定，保持未定。中央分享部分的减免须依其他条款判断。" },
   fun isLocalShare => isLocalShare⟩

theorem localShareScope_established_iff (a : FactStatus) :
    localShareScope.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem localShareScope_negated_out_of_scope :
    localShareScope.expected .negated = .negated := by decide

theorem localShareScope_undetermined_stays :
    localShareScope.expected .undetermined = .undetermined := by decide

/-- 自治州、自治县层级决定减征免征，本条报批义务是否适用。 -/
@[legal_model] def subprovincialApprovalDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt29b
     methods := [.literal]
     conclusion := "自治州、自治县决定减征或者免征的，须报省、自治区、直辖市人民政府批准。"
     scopeNote := "输入 isSubprovincial 表示决定是否由自治州或自治县作出。established 表示本条报批义务适用（羁束义务「须」）；negated 表示非该层级、本条报批义务不适用；undetermined 表示层级未核定，保持未定。自治区本级为省级，不在本款「自治州、自治县」列举内，其是否另需报批本条未规定，属范围外未定。" },
   fun isSubprovincial => isSubprovincial⟩

theorem subprovincialApprovalDuty_established_iff (a : FactStatus) :
    subprovincialApprovalDuty.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem subprovincialApprovalDuty_negated_not_applicable :
    subprovincialApprovalDuty.expected .negated = .negated := by decide

theorem subprovincialApprovalDuty_undetermined_stays :
    subprovincialApprovalDuty.expected .undetermined = .undetermined := by decide

/-- 自治州、自治县级减征免征决定生效：已作出决定 且 已获省级政府批准（合取，
    批准为必要条件 fail-closed）。 -/
@[legal_model] def countyReductionEffective : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt29b
     methods := [.literal, .systematic]
     supporting := [⟨srcArt29a, .relatedProvision,
       "第一句授予减征免征资格，第二句对自治州、自治县附加报批要件。"⟩]
     conclusion := "自治州、自治县决定减征免征的，须经省级政府批准方生效：决定与批准两项合取。"
     scopeNote := "输入 decided 表示是否作出减征免征决定，approved 表示是否获省级政府批准。negated 主导 and；任一未定则整体未定（fail-closed）。本模型只判本条报批要件，不判断减免的实体適格（另见 localShareScope）。" },
   fun decided approved => decided.and approved⟩

theorem countyReductionEffective_established_iff (d a : FactStatus) :
    countyReductionEffective.expected d a = .established ↔
      d = .established ∧ a = .established := by
  cases d <;> cases a <;> decide

theorem countyReductionEffective_negated_dominates (d a : FactStatus) :
    countyReductionEffective.expected .negated a = .negated ∧
      countyReductionEffective.expected d .negated = .negated := by
  cases d <;> cases a <;> decide

theorem countyReductionEffective_undetermined_stays :
    countyReductionEffective.expected .established .undetermined = .undetermined ∧
      countyReductionEffective.expected .undetermined .established = .undetermined := by
  decide

-- ==================== 第30条 加计扣除 ====================

/-- 第30条：企业的下列支出，可以在计算应纳税所得额时加计扣除（引导句；
    两类支出见 externalFacts）。 -/
@[legal_source] def srcArt30 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 30, "1"⟩
  quotation := "企业的下列支出，可以在计算应纳税所得额时加计扣除："

/-- 落入两类加计扣除支出之一即可（or 主导），加计扣除为裁量许可而非义务。 -/
@[legal_model] def superDeductionEligible : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt30
     methods := [.literal, .systematic]
     conclusion := "开发新技术、新产品、新工艺的研究开发费用，或安置残疾人员及国家鼓励安置的其他就业人员所支付的工资，可以加计扣除；两类择一。"
     scopeNote := "输入 rdCost 表示是否属第（一）项研究开发费用，employmentCost 表示是否属第（二）项安置残疾人员及国家鼓励安置的其他就业人员工资。二者择一（established 主导 or）。established 表示落入类别、享有加计扣除资格（「可以」为裁量许可，非必须扣除）；negated 表示明确不属两类；undetermined 保持未定。第（二）项「国家鼓励安置的其他就业人员」为开放列举，是否属该类由外部核定。"
     externalFacts := [
       "第30条第（一）项：开发新技术、新产品、新工艺发生的研究开发费用。",
       "第30条第（二）项：安置残疾人员及国家鼓励安置的其他就业人员所支付的工资；「国家鼓励安置的其他就业人员」范围由外部核定。",
       "加计扣除的具体比例由实施条例及配套规章规定，属外部核定。" ] },
   fun rdCost employmentCost => rdCost.or employmentCost⟩

theorem superDeductionEligible_established_if_either (r e : FactStatus) :
    superDeductionEligible.expected .established e = .established ∧
      superDeductionEligible.expected r .established = .established := by
  cases r <;> cases e <;> decide

theorem superDeductionEligible_negated_only_both :
    superDeductionEligible.expected .negated .negated = .negated := by decide

theorem superDeductionEligible_undetermined_if_any :
    superDeductionEligible.expected .negated .undetermined = .undetermined ∧
      superDeductionEligible.expected .undetermined .negated = .undetermined ∧
        superDeductionEligible.expected .undetermined .undetermined = .undetermined := by
  decide

-- ==================== 第31条 创业投资抵扣 ====================

/-- 第31条：创业投资企业从事国家需要重点扶持和鼓励的创业投资，可以按投资额的一定比例抵扣应纳税所得额。 -/
@[legal_source] def srcArt31 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 31, "1"⟩
  quotation := "创业投资企业从事国家需要重点扶持和鼓励的创业投资，可以按投资额的一定比例抵扣应纳税所得额。"

/-- 抵扣资格：创业投资企业主体适格 且 从事国家重点扶持鼓励的创业投资（合取）。 -/
@[legal_model] def ventureCapitalCreditEligible : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt31
     methods := [.literal, .systematic]
     conclusion := "创业投资企业从事国家需要重点扶持和鼓励的创业投资的，可以按投资额的一定比例抵扣应纳税所得额；主体与业务两项合取。"
     scopeNote := "输入 qualifiedInvestor 表示主体是否为适格创业投资企业，encouragedInvestment 表示是否从事国家重点扶持和鼓励的创业投资。二者合取（negated 主导 and）。established 表示享有抵扣资格（「可以」为裁量许可）；任一 negated 则资格不成立；任一 undetermined 则整体未定。「一定比例」为外置参数，本模型不臆算比例数值。" },
   fun qualifiedInvestor encouragedInvestment => qualifiedInvestor.and encouragedInvestment⟩

theorem ventureCapitalCreditEligible_established_iff (q e : FactStatus) :
    ventureCapitalCreditEligible.expected q e = .established ↔
      q = .established ∧ e = .established := by
  cases q <;> cases e <;> decide

theorem ventureCapitalCreditEligible_negated_dominates (q e : FactStatus) :
    ventureCapitalCreditEligible.expected .negated e = .negated ∧
      ventureCapitalCreditEligible.expected q .negated = .negated := by
  cases q <;> cases e <;> decide

theorem ventureCapitalCreditEligible_undetermined_stays :
    ventureCapitalCreditEligible.expected .established .undetermined = .undetermined ∧
      ventureCapitalCreditEligible.expected .undetermined .established = .undetermined := by
  decide

-- ==================== 第32条 加速折旧 ====================

/-- 第32条：企业的固定资产由于技术进步等原因，确需加速折旧的，可以缩短折旧年限或者采取加速折旧的方法。 -/
@[legal_source] def srcArt32 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 32, "1"⟩
  quotation := "企业的固定资产由于技术进步等原因，确需加速折旧的，可以缩短折旧年限或者采取加速折旧的方法。"

/-- 「确需加速折旧」是适用本条的必要条件（fail-closed）。 -/
@[legal_model] def acceleratedDepreciationEligible : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt32
     methods := [.literal]
     conclusion := "固定资产确需加速折旧的，方可适用本条缩短折旧年限或加速折旧方法；确需是必要条件。"
     scopeNote := "输入 genuinelyNeeded 表示是否确需加速折旧（「技术进步等原因」的「等」为开放列举，由外部核定）。established 表示本条授权适用（「可以」为裁量许可）；negated 表示不必要、本条不适用；undetermined 表示必要性未核定，保持未定（fail-closed）。" },
   fun genuinelyNeeded => genuinelyNeeded⟩

theorem acceleratedDepreciationEligible_established_iff (a : FactStatus) :
    acceleratedDepreciationEligible.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem acceleratedDepreciationEligible_negated_blocks :
    acceleratedDepreciationEligible.expected .negated = .negated := by decide

theorem acceleratedDepreciationEligible_undetermined_stays :
    acceleratedDepreciationEligible.expected .undetermined = .undetermined := by decide

/-- 二择一：缩短折旧年限 或 采取加速折旧方法（established 主导 or）。 -/
@[legal_model] def acceleratedMethodChoice : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt32
     methods := [.literal]
     conclusion := "加速折旧可以选择缩短折旧年限或者采取加速折旧的方法，二者择一。"
     scopeNote := "输入 shortenLife 表示选择缩短折旧年限，accelerateMethod 表示选择加速折旧方法。二者择一（established 主导 or）；仅二者均 negated 才未择定，任一 undetermined 则整体未定。本模型不判断加速后具体年限或方法是否合规（外部核定）。" },
   fun shortenLife accelerateMethod => shortenLife.or accelerateMethod⟩

theorem acceleratedMethodChoice_established_if_either (s a : FactStatus) :
    acceleratedMethodChoice.expected .established a = .established ∧
      acceleratedMethodChoice.expected s .established = .established := by
  cases s <;> cases a <;> decide

theorem acceleratedMethodChoice_negated_only_both :
    acceleratedMethodChoice.expected .negated .negated = .negated := by decide

theorem acceleratedMethodChoice_undetermined_if_any :
    acceleratedMethodChoice.expected .negated .undetermined = .undetermined ∧
      acceleratedMethodChoice.expected .undetermined .negated = .undetermined ∧
        acceleratedMethodChoice.expected .undetermined .undetermined = .undetermined := by
  decide

-- ==================== 第33条 资源综合利用减计收入 ====================

/-- 第33条：企业综合利用资源，生产符合国家产业政策规定的产品所取得的收入，可以在计算应纳税所得额时减计收入。 -/
@[legal_source] def srcArt33 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 33, "1"⟩
  quotation := "企业综合利用资源，生产符合国家产业政策规定的产品所取得的收入，可以在计算应纳税所得额时减计收入。"

/-- 减计收入资格：综合利用资源 且 产品符合国家产业政策（合取）。 -/
@[legal_model] def resourceIncomeReduction : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt33
     methods := [.literal, .systematic]
     conclusion := "综合利用资源且生产符合国家产业政策规定产品所取得的收入，可以减计收入；两项合取方可。"
     scopeNote := "输入 comprehensiveUse 表示是否综合利用资源，meetsPolicy 表示产品是否符合国家产业政策规定。二者合取（negated 主导 and）。established 表示享有减计收入资格（「可以」为裁量许可）；任一 negated 则资格不成立；任一 undetermined 则整体未定。产品是否符合产业政策由外部核定。" },
   fun comprehensiveUse meetsPolicy => comprehensiveUse.and meetsPolicy⟩

theorem resourceIncomeReduction_established_iff (c m : FactStatus) :
    resourceIncomeReduction.expected c m = .established ↔
      c = .established ∧ m = .established := by
  cases c <;> cases m <;> decide

theorem resourceIncomeReduction_negated_dominates (c m : FactStatus) :
    resourceIncomeReduction.expected .negated m = .negated ∧
      resourceIncomeReduction.expected c .negated = .negated := by
  cases c <;> cases m <;> decide

theorem resourceIncomeReduction_undetermined_stays :
    resourceIncomeReduction.expected .established .undetermined = .undetermined ∧
      resourceIncomeReduction.expected .undetermined .established = .undetermined := by
  decide

-- ==================== 第34条 专用设备税额抵免 ====================

/-- 第34条：企业购置用于环境保护、节能节水、安全生产等专用设备的投资额，可以按一定比例实行税额抵免。 -/
@[legal_source] def srcArt34 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 34, "1"⟩
  quotation := "企业购置用于环境保护、节能节水、安全生产等专用设备的投资额，可以按一定比例实行税额抵免。"

/-- 购置「环境保护、节能节水、安全生产等专用设备」（「等」开放列举，外部核定）。 -/
@[legal_model] def equipmentTaxCreditEligible : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt34
     methods := [.literal]
     conclusion := "购置用于环境保护、节能节水、安全生产等专用设备的投资额，可以按一定比例实行税额抵免。"
     scopeNote := "输入 qualifyingEquipment 表示所购设备是否落入本条「环境保护、节能节水、安全生产等专用设备」范围。「等」为开放列举，是否落入由外部核定，不臆断穷尽。established 表示享有税额抵免资格（「可以」为裁量许可）；negated 表示明确不属该类设备；undetermined 表示归类未核定，保持未定。「一定比例」为外置参数，本模型不臆算。" },
   fun qualifyingEquipment => qualifyingEquipment⟩

theorem equipmentTaxCreditEligible_established_iff (a : FactStatus) :
    equipmentTaxCreditEligible.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem equipmentTaxCreditEligible_negated_blocks :
    equipmentTaxCreditEligible.expected .negated = .negated := by decide

theorem equipmentTaxCreditEligible_undetermined_stays :
    equipmentTaxCreditEligible.expected .undetermined = .undetermined := by decide

-- ==================== 第35条 授权立法转致 ====================

/-- 第35条：本法规定的税收优惠的具体办法，由国务院规定。 -/
@[legal_source] def srcArt35 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 35, "1"⟩
  quotation := "本法规定的税收优惠的具体办法，由国务院规定。"

/-- 授权转致条款：本法文本不含可直接适用的具体优惠内容，恒为未定，须外部核定国务院办法。 -/
@[legal_model] def specificMeasuresByStateCouncil : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt35
     methods := [.literal, .systematic]
     conclusion := "本法规定的税收优惠具体办法由国务院规定；本法文本本身不提供可直接适用的具体优惠内容。"
     scopeNote := "本条为授权转致条款（镜像 s_35 无 .discretionaryMay 标注，为羁束性「由……规定」），不是裁量许可。对「本法下具体优惠内容」的查询恒返回 undetermined：具体办法须外部核定国务院规定，严禁臆造具体优惠内容（范围外未定铁律）。输入仅作占位以保持接口一致，不影响恒未定结论。" },
   fun _ => .undetermined⟩

theorem specificMeasuresByStateCouncil_always_undetermined (a : FactStatus) :
    specificMeasuresByStateCouncil.expected a = .undetermined := by
  cases a <;> decide

-- ==================== 第36条 专项优惠政策 ====================

/-- 第36条：根据国民经济和社会发展的需要，或者由于突发事件等原因对企业经营活动产生重大影响的，国务院可以制定企业所得税专项优惠政策，报全国人民代表大会常务委员会备案。 -/
@[legal_source] def srcArt36 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 36, "1"⟩
  quotation := "根据国民经济和社会发展的需要，或者由于突发事件等原因对企业经营活动产生重大影响的，国务院可以制定企业所得税专项优惠政策，报全国人民代表大会常务委员会备案。"

/-- 触发条件二择一：国民经济和社会发展的需要 或 突发事件等对企业经营产生重大影响（or 主导）。 -/
@[legal_model] def specialPolicyTrigger : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt36
     methods := [.literal, .systematic]
     conclusion := "国民经济和社会发展的需要，或者突发事件等原因对企业经营活动产生重大影响的，国务院可以制定专项优惠政策；两项触发条件择一。"
     scopeNote := "输入 developmentNeed 表示是否因国民经济和社会发展需要，emergencyImpact 表示是否因突发事件等对企业经营产生重大影响。二者择一（established 主导 or）。「突发事件等」的「等」为开放列举，由外部核定。established 表示触发条件满足（是否制定仍属国务院「可以」裁量）；仅二者均 negated 才未触发，任一 undetermined 则整体未定。" },
   fun developmentNeed emergencyImpact => developmentNeed.or emergencyImpact⟩

theorem specialPolicyTrigger_established_if_either (d e : FactStatus) :
    specialPolicyTrigger.expected .established e = .established ∧
      specialPolicyTrigger.expected d .established = .established := by
  cases d <;> cases e <;> decide

theorem specialPolicyTrigger_negated_only_both :
    specialPolicyTrigger.expected .negated .negated = .negated := by decide

theorem specialPolicyTrigger_undetermined_if_any :
    specialPolicyTrigger.expected .negated .undetermined = .undetermined ∧
      specialPolicyTrigger.expected .undetermined .negated = .undetermined ∧
        specialPolicyTrigger.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 国务院制定专项优惠政策须报全国人大常委会备案：制定则报批义务适用。 -/
@[legal_model] def specialPolicyFilingDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt36
     methods := [.literal]
     conclusion := "国务院制定企业所得税专项优惠政策的，须报全国人民代表大会常务委员会备案。"
     scopeNote := "输入 formulated 表示国务院是否制定专项优惠政策。established 表示备案义务适用（程序要件「报……备案」）；negated 表示未制定、本条备案义务不适用；undetermined 表示是否制定未核定，保持未定。是否制定属「可以制定」的裁量范围，本模型不臆断国务院必然制定。" },
   fun formulated => formulated⟩

theorem specialPolicyFilingDuty_established_iff (a : FactStatus) :
    specialPolicyFilingDuty.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem specialPolicyFilingDuty_negated_not_applicable :
    specialPolicyFilingDuty.expected .negated = .negated := by decide

theorem specialPolicyFilingDuty_undetermined_stays :
    specialPolicyFilingDuty.expected .undetermined = .undetermined := by decide

end CnLaw.Semantics.Economic.CorporateIncomeTax.TaxIncentives
