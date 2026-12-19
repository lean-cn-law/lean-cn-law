import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国税收征收管理法 — 税务检查（第54—59条）

1992-09-04 第七届全国人大常委会第二十七次会议通过；2001-04-28 修订；
经 2013、2015 两次个别条文修正，现行版本为 2015-04-24 第十二届全国人大常委会
第十四次会议《关于修改〈中华人民共和国港口法〉等七部法律的决定》第三次修正，
全法 94 条，2015-04-24 施行。

原文逐字核对国家税务总局官网公布的现行全文与仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S012，Layer-1 骨架与 Layer-2 霍菲尔德规范层，
施行日 2015-04-24，锚点 lexifina/china-law@8cfb75cfc5）。

版本陷阱提示：2025-03-28 税务总局、财政部公布《修订征求意见稿》，
2026-11-06 修订草案经十四届全国人大常委会第二十五次会议初次审议并公布征求意见，
草案共六章 100 条。**截至 2026-12-18 修订草案尚未通过、未生效**，
现行有效文本仍为 2015 年修正版（94 条）；本法条号与条号锚定以现行版为准，
草案条文一律不作为现行规则建模。

本专题属第四章「税务检查」，只核第54—59条共六条：
第54条税务机关六项检查权与存款账户／储蓄存款查询的批准门控、资料用途限制；
第55条以前纳税期检查发现逃避纳税义务与转移隐匿迹象时的保全／强制执行措施；
第56条纳税人、扣缴义务人接受依法检查、如实反映、不得拒绝隐瞒的义务；
第57条税务机关调查权与有关单位和个人如实提供资料义务（主体相对性分列）；
第58条调查违法案件时记录、录音、录像、照相、复制的取证授权；
第59条出示税务检查证与检查通知书、保密义务，以及未出示时被检查人的拒绝权。

既有登记第35、38、39、40、51、52、88条（税额核定、税收保全与强制执行、
退补税期限）不重证，本专题与之条款区间不重叠。

反隐藏冲突处理（严守 No-Hiding Rule）：
1. 第54条第（六）项存款账户查询须「县以上局长批准」且「凭许可证明」——
   两项必要条件合取，negated 主导，缺一不得查询（fail-closed）。
2. 储蓄存款查询须「设区的市、自治州以上局长批准」且限于「调查税收违法案件时」——
   与存款账户查询的批准层级不同（县以上 vs 设区市以上），属术语相对性，分列建模，
   不得因同为「查询存款」而归并；非案件调查时保持未定，不编码为禁止。
3. 第54条末「不得用于税收以外的用途」为禁止规范，对「超范围使用」取反，
   不得静默当作授权。
4. 第55条措施触发须「逃避纳税义务行为」且「明显转移、隐匿迹象」两项事实合取，
   再受「按本法规定的批准权限」门控（fail-closed）；「可以」为裁量授权，
   授权成立不等于必须采取措施，不把授权编码为羁束义务。
5. 第56条「必须接受」仅针对「依法进行的税务检查」——合法性为必要条件；
   违法检查不产生接受义务（范围外不编码为义务否定，保持未定）；
   「不得拒绝、隐瞒」对拒绝隐瞒取反。
6. 第57条税务机关调查权（power）与有关单位和个人提供义务（duty）分列，
   主体不同、术语相对性（纳税人/扣缴义务人 vs 有关单位和个人），
   不共享单一共享谓词；义务以「依法进行」为必要条件。
7. 第58条取证授权限于「调查税务违法案件时」且与案件有关，
   「可以」为裁量授权，条件不合时保持未定。
8. 第59条出示检查证与检查通知书为羁束义务，两项合取缺一不可；
   「未出示……有权拒绝检查」为被检查人的防御性权利，与税务机关检查权相对，
   对「已出示」取反，不把检查权绝对化。

三值语义一律复用 Organization.FactStatus 强克莱尼：
negated 主导 and、established 主导 or、not 保持 undetermined；
范围外返回未定（undetermined），不得编码为禁止或义务否定。
批准、许可、案件性质、检查合法性、事实迹象均由外部核定，模型不臆断。
-/

namespace CnLaw.Semantics.Economic.TaxCollection.TaxInspection
open CnLaw CnLaw.Organization

-- ============ 第54条 检查权与查询门控 ============

@[legal_source] def srcArt54p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 54, "1"⟩
  quotation := "税务机关有权进行下列税务检查："

@[legal_source] def srcArt54p1_6a : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 54, "1"⟩
  quotation := "（六）经县以上税务局（分局）局长批准，凭全国统一格式的检查存款帐户许可证明，查询从事生产、经营的纳税人、扣缴义务人在银行或者其他金融机构的存款帐户。"

@[legal_source] def srcArt54p1_6b : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 54, "1"⟩
  quotation := "税务机关在调查税收违法案件时，经设区的市、自治州以上税务局（分局）局长批准，可以查询案件涉嫌人员的储蓄存款。"

@[legal_source] def srcArt54p1_use : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 54, "1"⟩
  quotation := "税务机关查询所获得的资料，不得用于税收以外的用途。"

/-- 第54条第（六）项：存款账户查询须县以上局长批准且凭许可证明，两项必要条件合取。 -/
@[legal_model] def depositQueryAuthorized : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt54p1_6a
     methods := [.literal]
     conclusion := "查询存款账户须经县以上税务局（分局）局长批准，并凭全国统一格式的检查存款帐户许可证明。"
     scopeNote := "批准与许可证明两项合取，negated 主导；缺一不得查询（fail-closed）；不臆断是否实际批准。"
     externalFacts := ["是否经县以上税务局（分局）局长批准", "是否持有统一格式检查存款帐户许可证明"] },
   fun approval license => approval.and license⟩

theorem depositQueryAuthorized_established_iff (a b : FactStatus) :
    depositQueryAuthorized.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem depositQueryAuthorized_fail_closed (a b : FactStatus) :
    depositQueryAuthorized.expected .negated b = .negated ∧
      depositQueryAuthorized.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

theorem depositQueryAuthorized_both_undetermined :
    depositQueryAuthorized.expected .undetermined .undetermined = .undetermined := by decide

/-- 第54条第（六）项第二句：储蓄存款查询须设区市以上局长批准且限于案件调查（更高门控）。 -/
@[legal_model] def savingsQueryAuthorized : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt54p1_6b
     methods := [.literal]
     supporting := [⟨srcArt54p1_6a, .relatedProvision,
       "存款账户查询（县以上批准）与储蓄存款查询（设区市以上批准）批准层级不同，术语相对性分列。"⟩]
     conclusion := "调查税收违法案件时，经设区的市、自治州以上税务局（分局）局长批准，可以查询案件涉嫌人员的储蓄存款。"
     scopeNote := "案件调查与更高层级批准两项合取；非案件调查或批准层级不足时不授权，保持未定，不编码为禁止；与存款账户查询分列。"
     externalFacts := ["是否处于调查税收违法案件", "是否经设区的市、自治州以上局长批准"] },
   fun caseInvestigation higherApproval => caseInvestigation.and higherApproval⟩

theorem savingsQueryAuthorized_established_iff (a b : FactStatus) :
    savingsQueryAuthorized.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem savingsQueryAuthorized_not_case (b : FactStatus) :
    savingsQueryAuthorized.expected .negated b = .negated := by
  cases b <;> decide

theorem savingsQueryAuthorized_higher_approval_gate (a : FactStatus) :
    savingsQueryAuthorized.expected a .negated = .negated := by
  cases a <;> decide

theorem savingsQueryAuthorized_both_undetermined :
    savingsQueryAuthorized.expected .undetermined .undetermined = .undetermined := by decide

/-- 第54条末：查询所获资料不得用于税收以外用途——对超范围使用取反。 -/
@[legal_model] def useBeyondTaxProhibited : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt54p1_use
     methods := [.literal]
     conclusion := "税务机关查询所获得的资料，不得用于税收以外的用途。"
     scopeNote := "对『用于税收以外用途』取反；未超范围使用方为合规；是否超范围由外部核定。" },
   fun outsideTaxUse => outsideTaxUse.not⟩

theorem useBeyondTaxProhibited_established_iff (a : FactStatus) :
    useBeyondTaxProhibited.expected a = .established ↔ a = .negated := by
  cases a <;> decide

theorem useBeyondTaxProhibited_outside_use_not_compliant :
    useBeyondTaxProhibited.expected .established = .negated := by decide

-- ============ 第55条 以前纳税期检查的措施触发 ============

@[legal_source] def srcArt55p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 55, "1"⟩
  quotation := "税务机关对从事生产、经营的纳税人以前纳税期的纳税情况依法进行税务检查时，发现纳税人有逃避纳税义务行为，并有明显的转移、隐匿其应纳税的商品、货物以及其他财产或者应纳税的收入的迹象的，可以按照本法规定的批准权限采取税收保全措施或者强制执行措施。"

/-- 第55条：逃避纳税义务行为与转移隐匿迹象两项事实合取，再受批准权限门控（裁量授权）。 -/
@[legal_model] def priorPeriodMeasure : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt55p1
     methods := [.literal, .systematic]
     conclusion := "发现逃避纳税义务行为并有明显转移、隐匿迹象的，可以按批准权限采取税收保全或强制执行措施。"
     scopeNote := "两事实合取后再与批准权限合取（negated 主导，fail-closed）；『可以』为裁量授权，授权成立不等于必须采取；事实与批准均外部核定。"
     externalFacts := ["是否有逃避纳税义务行为", "是否有明显转移隐匿迹象", "是否在本法规定的批准权限内"] },
   fun evasion signs approval => ((evasion.and signs).and approval)⟩

theorem priorPeriodMeasure_established_iff (a b c : FactStatus) :
    priorPeriodMeasure.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem priorPeriodMeasure_negated_dominates (a b c : FactStatus) :
    priorPeriodMeasure.expected .negated b c = .negated ∧
      priorPeriodMeasure.expected a .negated c = .negated ∧
        priorPeriodMeasure.expected a b .negated = .negated := by
  cases a <;> cases b <;> cases c <;> decide

-- ============ 第56条 接受检查义务 ============

@[legal_source] def srcArt56p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 56, "1"⟩
  quotation := "纳税人、扣缴义务人必须接受税务机关依法进行的税务检查，如实反映情况，提供有关资料，不得拒绝、隐瞒。"

/-- 第56条：接受检查义务仅针对依法进行的检查（合法性为必要条件）。 -/
@[legal_model] def acceptInspectionRequired : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt56p1
     methods := [.literal]
     conclusion := "纳税人、扣缴义务人必须接受税务机关依法进行的税务检查。"
     scopeNote := "『依法进行』为必要条件：合法检查方生接受义务；检查不合法时范围外返回未定，不编码为义务否定；合法性外部核定。" },
   fun lawfulInspection => lawfulInspection⟩

theorem acceptInspectionRequired_identity (a : FactStatus) :
    acceptInspectionRequired.expected a = a := by rfl

theorem acceptInspectionRequired_unlawful_no_duty :
    acceptInspectionRequired.expected .negated = .negated := by decide

/-- 第56条：不得拒绝、隐瞒——对拒绝隐瞒取反。 -/
@[legal_model] def noRefuseNoConceal : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt56p1
     methods := [.literal]
     conclusion := "纳税人、扣缴义务人如实反映情况、提供资料，不得拒绝、隐瞒。"
     scopeNote := "对『拒绝、隐瞒』取反；无拒绝隐瞒方为履行；是否拒绝隐瞒外部核定。" },
   fun refusalConcealment => refusalConcealment.not⟩

theorem noRefuseNoConceal_established_iff (a : FactStatus) :
    noRefuseNoConceal.expected a = .established ↔ a = .negated := by
  cases a <;> decide

theorem noRefuseNoConceal_refusal_negates_duty :
    noRefuseNoConceal.expected .established = .negated := by decide

-- ============ 第57条 调查权与提供义务（主体相对性） ============

@[legal_source] def srcArt57p1_pow : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 57, "1"⟩
  quotation := "税务机关依法进行税务检查时，有权向有关单位和个人调查纳税人、扣缴义务人和其他当事人与纳税或者代扣代缴、代收代缴税款有关的情况，"

@[legal_source] def srcArt57p1_duty : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 57, "1"⟩
  quotation := "有关单位和个人有义务向税务机关如实提供有关资料及证明材料。"

/-- 第57条：有关单位和个人如实提供义务以税务机关依法调查为必要条件（与第56条主体不同）。 -/
@[legal_model] def thirdPartyCooperation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt57p1_duty
     methods := [.literal]
     supporting := [⟨srcArt57p1_pow, .companionNorm,
       "税务机关调查权与有关单位和个人提供义务主体不同，术语相对性分列。"⟩,
       ⟨srcArt56p1, .relatedProvision,
         "第56条义务主体为纳税人、扣缴义务人，第57条为有关单位和个人，不共享谓词。"⟩]
     conclusion := "税务机关依法调查时，有关单位和个人有义务向税务机关如实提供有关资料及证明材料。"
     scopeNote := "依法调查为必要条件，与如实提供合取；非依法调查时保持未定，不编码为义务否定；主体与第56条分列。"
     externalFacts := ["税务机关是否依法进行税务检查", "有关单位或个人是否如实提供资料及证明材料"] },
   fun lawfulInvestigation truthfulProvide => lawfulInvestigation.and truthfulProvide⟩

theorem thirdPartyCooperation_established_iff (a b : FactStatus) :
    thirdPartyCooperation.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem thirdPartyCooperation_unlawful_no_duty (b : FactStatus) :
    thirdPartyCooperation.expected .negated b = .negated := by
  cases b <;> decide

theorem thirdPartyCooperation_both_undetermined :
    thirdPartyCooperation.expected .undetermined .undetermined = .undetermined := by decide

-- ============ 第58条 取证授权 ============

@[legal_source] def srcArt58p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 58, "1"⟩
  quotation := "税务机关调查税务违法案件时，对与案件有关的情况和资料，可以记录、录音、录像、照相和复制。"

/-- 第58条：记录、录音、录像、照相、复制授权限于案件调查且与案件有关（裁量授权）。 -/
@[legal_model] def evidenceRecordingAuthorized : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt58p1
     methods := [.literal]
     conclusion := "调查税务违法案件时，对与案件有关的情况和资料，可以记录、录音、录像、照相和复制。"
     scopeNote := "案件调查与资料相关性两项合取；『可以』为裁量授权非义务；条件不合时保持未定；相关性外部核定。"
     externalFacts := ["是否处于调查税务违法案件", "资料是否与案件有关"] },
   fun caseInvestigation relevance => caseInvestigation.and relevance⟩

theorem evidenceRecordingAuthorized_established_iff (a b : FactStatus) :
    evidenceRecordingAuthorized.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem evidenceRecordingAuthorized_not_case (b : FactStatus) :
    evidenceRecordingAuthorized.expected .negated b = .negated := by
  cases b <;> decide

-- ============ 第59条 出示义务与拒绝权 ============

@[legal_source] def srcArt59p1_show : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 59, "1"⟩
  quotation := "税务机关派出的人员进行税务检查时，应当出示税务检查证和税务检查通知书，并有责任为被检查人保守秘密；"

@[legal_source] def srcArt59p1_refuse : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 59, "1"⟩
  quotation := "未出示税务检查证和税务检查通知书的，被检查人有权拒绝检查。"

/-- 第59条：出示检查证与检查通知书为羁束义务，两项合取缺一不可。 -/
@[legal_model] def showCredentialDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt59p1_show
     methods := [.literal]
     conclusion := "税务机关派出人员进行税务检查时，应当出示税务检查证和税务检查通知书，并保守秘密。"
     scopeNote := "检查证与通知书两项合取，negated 主导；任一项未出示即未履行；是否出示外部核定。" },
   fun certificate notice => certificate.and notice⟩

theorem showCredentialDuty_established_iff (a b : FactStatus) :
    showCredentialDuty.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem showCredentialDuty_either_missing (a b : FactStatus) :
    showCredentialDuty.expected .negated b = .negated ∧
      showCredentialDuty.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

/-- 第59条：未出示检查证或通知书时被检查人的拒绝权——对已出示取反。 -/
@[legal_model] def refusalRight : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt59p1_refuse
     methods := [.literal]
     supporting := [⟨srcArt59p1_show, .relatedProvision,
       "出示义务与拒绝权为对偶：拒绝权以未出示为触发条件。"⟩]
     conclusion := "未出示税务检查证和税务检查通知书的，被检查人有权拒绝检查。"
     scopeNote := "对『已出示』取反；已出示则无此拒绝权；是否出示外部核定；拒绝权为防御性权利，不否定合法检查权。" },
   fun credentialShown => credentialShown.not⟩

theorem refusalRight_established_iff (a : FactStatus) :
    refusalRight.expected a = .established ↔ a = .negated := by
  cases a <;> decide

theorem refusalRight_shown_no_refusal :
    refusalRight.expected .established = .negated := by decide

end CnLaw.Semantics.Economic.TaxCollection.TaxInspection
