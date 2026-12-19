import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国企业所得税法》第38条至第53条 ·
特别纳税调整、源泉扣缴与征收管理：
指定扣缴义务人、关联业务往来调整、预约定价安排、核定征收、
受控外国企业、资本弱化、一般反避税、纳税地点与纳税年度

2007-03-16 第十届全国人民代表大会第五次会议通过（主席令第六十三号），
2017-02-24 第十二届全国人大常委会第二十六次会议第一次修正，
2018-12-29 第十三届全国人大常委会第七次会议第二次修正（主席令第二十三号），
全法共60条。现行文本施行日 2018-12-29。
原文逐字核对仓库固定镜像的逐条规范层与语料层
（CnLawNational.N.Economic.S040 / CnLawNational.S.Economic.S040，
S040 版本标注 .inForce，施行日 2018-12-29，锚点 lexifina/china-law@8cfb75cfc5）。
本轮国家税务总局政策法规库旧链与 gov.cn / 人大网旧正文链均跳栏目首页、
未取得可逐字核对的在线官方全文，故以仓库固定镜像为逐字基准（CI 亦以此校验），
在 PR 描述与映射文档中如实披露该信源状态。

本专题只核第五章「源泉扣缴」第38—40条、第六章「特别纳税调整」第41—48条、
第七章「征收管理」第49—53条，共十六条：
第38条指定扣缴义务人（可以=裁量授权）；
第39条其他收入项目追缴（可以=裁量）；
第40条代扣税款七日缴库并报送（羁束义务合取）；
第41条关联业务往来不符合独立交易原则的纳税调整、共同成本分摊；
第42条预约定价安排（企业可以提出，协商确认后达成）；
第43条附送关联业务往来报告表、关联调查提供资料义务；
第44条不提供/虚假/不完整资料时税务机关有权核定（三择一 or 主导）；
第45条受控外国企业可归属利润计入当期收入（镜像仅录第二款原文，
  第一款触发条件在 triggeringFacts 字段，作为外部事实披露，不虚构引文）；
第46条资本弱化超比例利息支出不得扣除（禁止规范）；
第47条一般反避税调整（不具合理商业目的 + 减少应纳税额）；
第48条纳税调整补征税款并按国务院规定加收利息（授权转致）；
第49条征管法律适用转致《税收征收管理法》（转致条款恒未定，不臆造其内容）；
第50条居民企业纳税地点（登记注册地 / 境外实际管理机构地，汇总缴纳）；
第51条非居民企业纳税地点（机构场所所在地 / 主要机构汇总 / 扣缴义务人所在地）；
第52条企业间不得合并缴纳（禁止规范 + 国务院另有规定除外）；
第53条纳税年度（公历年度 / 实际经营期不足十二个月 / 清算期间）。

既有登记第2、3、9、10、18、28、37、54、55条，在审专题覆盖第4—8、11—16、
19—22、29—36条，本专题第38—53条区间与之零重叠。

反隐藏冲突处理（严守 No-Hiding Rule）：
1. 裁量授权（可以/有权）与羁束义务（应当）分列建模：
   「可以指定」「可以追缴」「有权调整」「有权核定」是裁量授权，
   其成立由法定触发事实决定，不编码为义务；「应当缴库并报送」「应当按照
   独立交易原则分摊」「应当附送」「应当提供」「应当汇总」「应当补征」是羁束义务。
2. 禁止规范恒等映射（不倒置）：第46条「超比例利息支出不得扣除」、第52条
   「企业之间不得合并缴纳」均以「被禁止事实成立 → 禁止成立」的恒等映射建模，
   严禁用 .not 取反导致「无禁止事实反而禁止成立」的语义倒置。
3. 第44条「不提供 / 提供虚假 / 提供不完整资料」三项是择一关系（or 主导），
   任一成立即触发核定权，全部否定才不触发，任一未定则整体未定。
4. 第45条受控外国企业：镜像 quotation 仅第二款，第一款「由居民企业或居民企业
   与中国居民控制、设立在实际税负明显偏低国家（地区）、并非由于合理经营需要
   不作分配或减少分配」在 triggeringFacts 中，作为外部事实核验，不虚构镜像不存在的引文；
   控制关系、低税负、非合理经营不分配、利润可归属四项合取，范围外保持未定。
5. 第48条「按照国务院规定加收利息」是授权转致，具体利息规则由外部核定，
   本模型只断言补征义务，加收利息内容恒保持未定，不臆造。
6. 第49条征管法律适用是转致条款，转致到《税收征收管理法》，本模型恒返回未定，
   不把范围外内容编码为禁止或许可。
7. 第50、51条纳税地点按主体相对性分列：居民企业登记注册地 / 境外实际管理机构地、
   非居民机构场所所在地 / 主要机构汇总 / 扣缴义务人所在地是不同主体的独立规则，
   择一以 or 主导，禁止归并为单一共享谓词；「另有规定除外」为开放排除。
8. 第52条「除国务院另有规定外」为开放例外门控，例外未核定时保持未定，
   不臆断禁止成立。
9. 第53条三种纳税年度（公历年度 / 实际经营期不足十二个月 / 清算期间）
   按触发事实分列，开业或终止 + 不足十二个月为合取，清算事实为必要条。

事实一律按 Organization.FactStatus 强克莱尼三值语义：
negated 主导 and、established 主导 or、not 保持 undetermined；
范围外主体/期间返回未定（undetermined），不得编码为禁止或许可否定。
比例标准、实际税负、控制关系、具体日期、国务院规定内容等均由外部核定，
本模型不臆算、不臆造。
-/

namespace CnLaw.Semantics.Economic.CorporateIncomeTax.SpecialTaxAdjustmentAndCollection
open CnLaw CnLaw.Organization

-- ==================== 第38条 指定扣缴义务人 ====================

/-- 第38条：税务机关可以指定支付人为扣缴义务人（裁量授权），以境内工程作业/劳务所得存在为必要条。 -/
@[legal_source] def srcArt38 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 38, "1"⟩
  quotation := "对非居民企业在中国境内取得工程作业和劳务所得应缴纳的所得税，税务机关可以指定工程价款或者劳务费的支付人为扣缴义务人。"

/-- 指定扣缴义务人：境内所得存在为必要条（fail-closed），可以=裁量授权非义务。 -/
@[legal_model] def designatedWithholder : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt38
     methods := [.literal]
     conclusion := "非居民企业在中国境内取得工程作业和劳务所得时，税务机关可以指定支付人为扣缴义务人；可以系裁量授权，非必然指定义务。"
     scopeNote := "incomeInChina 表示是否已核定非居民企业境内工程作业/劳务所得存在（外部事实）。未核定时保持未定，不臆断可指定也不臆断不可指定；本模型不判断具体指定对象。" },
   fun incomeInChina => incomeInChina⟩

theorem designatedWithholder_established_iff (a : FactStatus) :
    designatedWithholder.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem designatedWithholder_negated_blocks :
    designatedWithholder.expected .negated = .negated := by decide

theorem designatedWithholder_undetermined_stays :
    designatedWithholder.expected .undetermined = .undetermined := by decide

-- ==================== 第39条 其他收入项目追缴 ====================

/-- 第39条：未依法缴纳的，税务机关可以从其他收入项目支付人应付款项中追缴。 -/
@[legal_source] def srcArt39 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 39, "1"⟩
  quotation := "纳税人未依法缴纳的，税务机关可以从该纳税人在中国境内其他收入项目的支付人应付的款项中，追缴该纳税人的应纳税款。"

/-- 追缴：未依法缴纳为必要条，可以=裁量授权。 -/
@[legal_model] def recoveryLevy : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt39
     methods := [.literal]
     conclusion := "纳税人未依法缴纳税款的，税务机关可以从其境内其他收入项目支付人应付款项中追缴；可以系裁量授权。"
     scopeNote := "unpaid 表示是否已核定纳税人未依法缴纳（外部事实）。未核定时保持未定；不判断支付人应付款项具体数额，也不把裁量授权编码为必然追缴义务。" },
   fun unpaid => unpaid⟩

theorem recoveryLevy_established_iff (a : FactStatus) :
    recoveryLevy.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem recoveryLevy_negated_blocks :
    recoveryLevy.expected .negated = .negated := by decide

-- ==================== 第40条 代扣税款七日缴库并报送 ====================

/-- 第40条：扣缴义务人每次代扣税款应自代扣之日起七日内缴库并报送报告表。 -/
@[legal_source] def srcArt40 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 40, "1"⟩
  quotation := "扣缴义务人每次代扣的税款，应当自代扣之日起七日内缴入国库，并向所在地的税务机关报送扣缴企业所得税报告表。"

/-- 七日缴库与报送义务：两项羁束义务合取（negated 主导）。 -/
@[legal_model] def withheldTaxRemittance : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt40
     methods := [.literal]
     conclusion := "扣缴义务人应将代扣税款在七日内缴库并报送报告表；缴库与报送为两项并列的羁束义务。"
     scopeNote := "remitted 表示是否已核定按期缴库，reported 表示是否已核定报送报告表（外部事实）。二者合取，任一否定即义务未完全履行；具体日期与是否逾期由外部核定。" },
   fun remitted reported => remitted.and reported⟩

theorem withheldTaxRemittance_established_iff (r p : FactStatus) :
    withheldTaxRemittance.expected r p = .established ↔ r = .established ∧ p = .established := by
  cases r <;> cases p <;> decide

theorem withheldTaxRemittance_negated_if_any (p : FactStatus) :
    withheldTaxRemittance.expected .negated p = .negated := by
  cases p <;> decide

theorem withheldTaxRemittance_undetermined_if_any :
    withheldTaxRemittance.expected .undetermined .established = .undetermined ∧
      withheldTaxRemittance.expected .established .undetermined = .undetermined := by
  decide

-- ==================== 第41条 关联业务往来调整与成本分摊 ====================

/-- 第41条第1款：关联业务往来不符合独立交易原则而减少应纳税收入/所得额的，税务机关有权调整。 -/
@[legal_source] def srcArt41p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 41, "1"⟩
  quotation := "企业与其关联方之间的业务往来，不符合独立交易原则而减少企业或者其关联方应纳税收入或者所得额的，税务机关有权按照合理方法调整。"

/-- 独立交易调整：不符合独立交易原则 + 减少应纳税额 合取，有权=裁量授权。 -/
@[legal_model] def armLengthAdjustment : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt41p1
     methods := [.literal, .systematic]
     conclusion := "关联业务往来不符合独立交易原则并减少应纳税收入或所得额的，税务机关有权按合理方法调整；有权系裁量授权。"
     scopeNote := "notArmLength 表示是否不符合独立交易原则，reducedTax 表示是否减少应纳税收入或所得额（均由外部核定）。二者合取；合理方法具体内容不臆造；术语限于企业所得税法第六章关联业务往来本专题。" },
   fun notArmLength reducedTax => notArmLength.and reducedTax⟩

theorem armLengthAdjustment_established_iff (n r : FactStatus) :
    armLengthAdjustment.expected n r = .established ↔ n = .established ∧ r = .established := by
  cases n <;> cases r <;> decide

theorem armLengthAdjustment_negated_if_any (r : FactStatus) :
    armLengthAdjustment.expected .negated r = .negated := by
  cases r <;> decide

theorem armLengthAdjustment_undetermined_if_any :
    armLengthAdjustment.expected .undetermined .established = .undetermined ∧
      armLengthAdjustment.expected .established .undetermined = .undetermined := by
  decide

/-- 第41条第2款：共同开发/受让无形资产或共同提供/接受劳务的成本，应按独立交易原则分摊。 -/
@[legal_source] def srcArt41p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 41, "2"⟩
  quotation := "企业与其关联方共同开发、受让无形资产，或者共同提供、接受劳务发生的成本，在计算应纳税所得额时应当按照独立交易原则进行分摊。"

/-- 成本分摊：共同发生成本 + 按规定分摊 合取（羁束义务）。 -/
@[legal_model] def costSharing : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt41p2
     methods := [.literal]
     conclusion := "关联方共同开发/受让无形资产或共同提供/接受劳务的成本，在计算应纳税所得额时应按独立交易原则分摊。"
     scopeNote := "jointCost 表示是否发生共同成本（含两类择一情形，由外部核定），sharedProperly 表示是否已按独立交易原则分摊。二者合取；共同成本两类情形为择一关系但不改变义务结论。" },
   fun jointCost sharedProperly => jointCost.and sharedProperly⟩

theorem costSharing_established_iff (j s : FactStatus) :
    costSharing.expected j s = .established ↔ j = .established ∧ s = .established := by
  cases j <;> cases s <;> decide

theorem costSharing_negated_if_any (s : FactStatus) :
    costSharing.expected .negated s = .negated := by
  cases s <;> decide

-- ==================== 第42条 预约定价安排 ====================

/-- 第42条：企业可以提出定价原则和计算方法，税务机关与企业协商确认后达成预约定价安排。 -/
@[legal_source] def srcArt42 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 42, "1"⟩
  quotation := "企业可以向税务机关提出与其关联方之间业务往来的定价原则和计算方法，税务机关与企业协商、确认后，达成预约定价安排。"

/-- 预约定价安排：企业提出（可以=裁量） + 协商确认 合取。 -/
@[legal_model] def advancePricingArrangement : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt42
     methods := [.literal]
     conclusion := "企业可以向税务机关提出关联业务往来的定价原则和计算方法，经税务机关与企业协商确认后达成预约定价安排；提出是裁量授权。"
     scopeNote := "proposed 表示企业是否已提出（可以=裁量，非义务），confirmed 表示是否经协商确认。二者合取才达成安排；定价方法具体内容由外部核定。" },
   fun proposed confirmed => proposed.and confirmed⟩

theorem advancePricingArrangement_established_iff (p c : FactStatus) :
    advancePricingArrangement.expected p c = .established ↔ p = .established ∧ c = .established := by
  cases p <;> cases c <;> decide

theorem advancePricingArrangement_negated_if_any (c : FactStatus) :
    advancePricingArrangement.expected .negated c = .negated := by
  cases c <;> decide

-- ==================== 第43条 关联业务报告与调查配合 ====================

/-- 第43条第1款：报送年度申报表时应附送年度关联业务往来报告表。 -/
@[legal_source] def srcArt43p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 43, "1"⟩
  quotation := "企业向税务机关报送年度企业所得税纳税申报表时，应当就其与关联方之间的业务往来，附送年度关联业务往来报告表。"

/-- 附送关联业务往来报告表：申报 + 存在关联往来 合取羁束义务。 -/
@[legal_model] def relatedPartyReport : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt43p1
     methods := [.literal]
     conclusion := "企业报送年度企业所得税纳税申报表时，应就其与关联方之间的业务往来附送年度关联业务往来报告表。"
     scopeNote := "filing 表示是否报送年度申报表，hasRelatedParty 表示是否存在关联业务往来（外部事实）。二者合取触发附送义务；无关联往来时本条附送义务不成立（范围外未定，不编码禁止）。" },
   fun filing hasRelatedParty => filing.and hasRelatedParty⟩

theorem relatedPartyReport_established_iff (f h : FactStatus) :
    relatedPartyReport.expected f h = .established ↔ f = .established ∧ h = .established := by
  cases f <;> cases h <;> decide

theorem relatedPartyReport_negated_if_any (h : FactStatus) :
    relatedPartyReport.expected .negated h = .negated := by
  cases h <;> decide

/-- 第43条第2款：关联业务调查时，企业及关联方、其他有关企业应当按规定提供相关资料。 -/
@[legal_source] def srcArt43p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 43, "2"⟩
  quotation := "税务机关在进行关联业务调查时，企业及其关联方，以及与关联业务调查有关的其他企业，应当按照规定提供相关资料。"

/-- 关联调查配合义务：调查进行 + 属被调查主体 合取羁束义务。 -/
@[legal_model] def investigationCooperation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt43p2
     methods := [.literal]
     conclusion := "税务机关进行关联业务调查时，企业及其关联方、与调查有关的其他企业应当按规定提供相关资料。"
     scopeNote := "underInvestigation 表示是否正在进行关联业务调查，coveredEntity 表示主体是否属法定提供资料主体（外部核定）。二者合取；「按规定」的具体要求由外部核定，不臆断。" },
   fun underInvestigation coveredEntity => underInvestigation.and coveredEntity⟩

theorem investigationCooperation_established_iff (u c : FactStatus) :
    investigationCooperation.expected u c = .established ↔ u = .established ∧ c = .established := by
  cases u <;> cases c <;> decide

theorem investigationCooperation_negated_if_any (c : FactStatus) :
    investigationCooperation.expected .negated c = .negated := by
  cases c <;> decide

-- ==================== 第44条 核定应纳税所得额 ====================

/-- 第44条：不提供/提供虚假/提供不完整资料，未能真实反映关联往来情况的，税务机关有权核定。 -/
@[legal_source] def srcArt44 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 44, "1"⟩
  quotation := "企业不提供与其关联方之间业务往来资料，或者提供虚假、不完整资料，未能真实反映其关联业务往来情况的，税务机关有权依法核定其应纳税所得额。"

/-- 核定权：不提供 / 虚假资料 / 不完整资料 三择一 or 主导（有权=裁量）。 -/
@[legal_model] def taxAssessment : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt44
     methods := [.literal, .systematic]
     conclusion := "企业不提供、提供虚假或提供不完整的关联业务往来资料，未能真实反映情况的，税务机关有权依法核定其应纳税所得额；三种情形择一即触发。"
     scopeNote := "refused 表示不提供，falseInfo 表示提供虚假资料，incomplete 表示提供不完整资料（均外部核定）。三者择一（or 主导），任一 established 即触发核定权，全部 negated 才不触发，任一 undetermined 则整体未定；有权系裁量授权非必然核定。" },
   fun refused falseInfo incomplete => (refused.or falseInfo).or incomplete⟩

theorem taxAssessment_established_if_refusal (f i : FactStatus) :
    taxAssessment.expected .established f i = .established := by
  cases f <;> cases i <;> decide

theorem taxAssessment_established_if_false (r i : FactStatus) :
    taxAssessment.expected r .established i = .established := by
  cases r <;> cases i <;> decide

theorem taxAssessment_established_if_incomplete (r f : FactStatus) :
    taxAssessment.expected r f .established = .established := by
  cases r <;> cases f <;> decide

theorem taxAssessment_negated_only_all :
    taxAssessment.expected .negated .negated .negated = .negated := by decide

-- ==================== 第45条 受控外国企业利润归属 ====================

/-- 第45条：镜像仅录第二款原文；第一款触发条件在 triggeringFacts，作外部事实披露。 -/
@[legal_source] def srcArt45 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 45, "1"⟩
  quotation := "上述利润中应归属于该居民企业的部分，应当计入该居民企业的当期收入。"

/-- 受控外国企业利润计入：控制/低税负/非合理经营不分配/可归属 四项合取。 -/
@[legal_model] def cfcIncomeInclusion : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt45
     methods := [.literal, .systematic]
     conclusion := "由居民企业或居民企业与中国居民控制、设立在实际税负明显偏低国家（地区）、并非由于合理经营需要不作利润分配的，可归属于该居民企业的利润应计入当期收入。"
     scopeNote := "镜像 quotation 仅录第二款，第一款触发条件（控制关系、实际税负明显偏低、非因合理经营需要不作分配或减少分配）在 triggeringFacts 字段，属外部核定事实，不虚构镜像不存在的引文。controlled/lowTax/noDistribution/attributable 四项合取；范围外不编码禁止也不编码许可。" },
   fun controlled lowTax noDistribution attributable =>
     (controlled.and lowTax).and (noDistribution.and attributable)⟩

theorem cfcIncomeInclusion_established_iff (c l n a : FactStatus) :
    cfcIncomeInclusion.expected c l n a = .established ↔
      c = .established ∧ l = .established ∧ n = .established ∧ a = .established := by
  cases c <;> cases l <;> cases n <;> cases a <;> decide

theorem cfcIncomeInclusion_negated_if_any (l n a : FactStatus) :
    cfcIncomeInclusion.expected .negated l n a = .negated := by
  cases l <;> cases n <;> cases a <;> decide

theorem cfcIncomeInclusion_undetermined_if_any :
    cfcIncomeInclusion.expected .undetermined .established .established .established = .undetermined ∧
      cfcIncomeInclusion.expected .established .undetermined .established .established = .undetermined := by
  decide

-- ==================== 第46条 资本弱化利息扣除禁止 ====================

/-- 第46条：关联方债权性投资与权益性投资比例超规定标准的利息支出，不得扣除。 -/
@[legal_source] def srcArt46 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 46, "1"⟩
  quotation := "企业从其关联方接受的债权性投资与权益性投资的比例超过规定标准而发生的利息支出，不得在计算应纳税所得额时扣除。"

/-- 资本弱化利息扣除禁止：禁止规范恒等映射（超比例事实成立 → 禁止成立），不用 .not 倒置。 -/
@[legal_model] def thinCapInterestDeductionBarred : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt46
     methods := [.literal]
     conclusion := "企业从关联方接受的债权性投资与权益性投资比例超过规定标准而发生的利息支出，不得在计算应纳税所得额时扣除。"
     scopeNote := "exceedsStandard 表示是否超比例（比例标准由外部核定）。禁止规范按恒等映射：超比例事实 established 则禁止 established，未超比例 negated 则禁止不成立，未核定 undetermined 保持未定；范围外（非关联方利息）本条不适用，不编码禁止。" },
   fun exceedsStandard => exceedsStandard⟩

theorem thinCapInterestDeductionBarred_established_iff (a : FactStatus) :
    thinCapInterestDeductionBarred.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem thinCapInterestDeductionBarred_negated_and_scope :
    thinCapInterestDeductionBarred.expected .negated = .negated ∧
      thinCapInterestDeductionBarred.expected .undetermined = .undetermined := by
  decide

-- ==================== 第47条 一般反避税调整 ====================

/-- 第47条：企业实施其他不具有合理商业目的的安排而减少应纳税收入/所得额的，税务机关有权调整。 -/
@[legal_source] def srcArt47 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 47, "1"⟩
  quotation := "企业实施其他不具有合理商业目的的安排而减少其应纳税收入或者所得额的，税务机关有权按照合理方法调整。"

/-- 一般反避税调整：不具合理商业目的 + 减少应纳税额 合取，「其他」为开放兜底。 -/
@[legal_model] def generalAntiAvoidance : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt47
     methods := [.literal, .systematic]
     conclusion := "企业实施其他不具有合理商业目的的安排而减少应纳税收入或所得额的，税务机关有权按合理方法调整；「其他」为开放兜底，非穷尽列举。"
     scopeNote := "noCommercialPurpose 表示安排是否不具合理商业目的（开放兜底，由外部核定具体安排是否落入），reducedTax 表示是否减少应纳税额。二者合取；有权系裁量授权；合理方法不臆造。" },
   fun noCommercialPurpose reducedTax => noCommercialPurpose.and reducedTax⟩

theorem generalAntiAvoidance_established_iff (n r : FactStatus) :
    generalAntiAvoidance.expected n r = .established ↔ n = .established ∧ r = .established := by
  cases n <;> cases r <;> decide

theorem generalAntiAvoidance_negated_if_any (r : FactStatus) :
    generalAntiAvoidance.expected .negated r = .negated := by
  cases r <;> decide

-- ==================== 第48条 补征税款与加收利息 ====================

/-- 第48条：纳税调整需补征税款的应补征，并按国务院规定加收利息。 -/
@[legal_source] def srcArt48 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 48, "1"⟩
  quotation := "税务机关依照本章规定作出纳税调整，需要补征税款的，应当补征税款，并按照国务院规定加收利息。"

/-- 补征与加收利息：纳税调整 + 需补税 合取羁束义务；加收利息内容转致国务院规定。 -/
@[legal_model] def backTaxAndInterest : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt48
     methods := [.literal]
     conclusion := "税务机关作出纳税调整需要补征税款的，应当补征税款，并按国务院规定加收利息。"
     scopeNote := "adjustmentMade 表示是否已作出纳税调整，needBackTax 表示是否需补税（外部核定）。二者合取触发补征义务；加收利息的具体规则由国务院规定，属授权转致，本模型不臆造其内容，具体利息数额外部核定。" },
   fun adjustmentMade needBackTax => adjustmentMade.and needBackTax⟩

theorem backTaxAndInterest_established_iff (a n : FactStatus) :
    backTaxAndInterest.expected a n = .established ↔ a = .established ∧ n = .established := by
  cases a <;> cases n <;> decide

theorem backTaxAndInterest_negated_if_any (n : FactStatus) :
    backTaxAndInterest.expected .negated n = .negated := by
  cases n <;> decide

-- ==================== 第49条 征管法律适用（转致条款） ====================

/-- 第49条：企业所得税征收管理除本法规定外，依照《税收征收管理法》执行。 -/
@[legal_source] def srcArt49 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 49, "1"⟩
  quotation := "企业所得税的征收管理除本法规定外，依照《中华人民共和国税收征收管理法》的规定执行。"

/-- 征管法律适用：转致条款恒未定，不臆造征管法内容（术语相对性，范围外未定）。 -/
@[legal_model] def collectionLawReference : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt49
     methods := [.literal]
     conclusion := "本法未规定的征收管理事项转致《税收征收管理法》；具体适用内容不在本专题范围。"
     scopeNote := "transferredMatter 表示是否为转致的征管事项。转致条款本身不改变事实状态，恒返回未定：既不编码为禁止也不编码为许可，避免因未载入征管法条文而误判为无规定；《税收征收管理法》内容须依其自身专题核验。" },
   fun _transferredMatter => .undetermined⟩

theorem collectionLawReference_undetermined (m : FactStatus) :
    collectionLawReference.expected m = .undetermined := by
  cases m <;> decide

-- ==================== 第50条 居民企业纳税地点与汇总缴纳 ====================

/-- 第50条第1款：居民企业以登记注册地为纳税地点，境外注册的以实际管理机构所在地为纳税地点。 -/
@[legal_source] def srcArt50p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 50, "1"⟩
  quotation := "除税收法律、行政法规另有规定外，居民企业以企业登记注册地为纳税地点；但登记注册地在境外的，以实际管理机构所在地为纳税地点。"

/-- 居民企业纳税地点：登记注册地 / 境外实际管理机构地 择一（or 主导），另有规定除外。 -/
@[legal_model] def residentTaxLocation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt50p1
     methods := [.literal]
     conclusion := "居民企业以登记注册地为纳税地点，登记注册地在境外的以实际管理机构所在地为纳税地点；税收法律、行政法规另有规定的从其规定。"
     scopeNote := "registeredInChina 表示登记注册地是否在中国境内，actualManagementInChina 表示实际管理机构所在地（境外注册时适用，外部核定）。二者择一（or 主导）确定纳税地点；「另有规定除外」为开放排除，例外未核定时不臆断；本模型不认定具体地点。" },
   fun registeredInChina actualManagementInChina => registeredInChina.or actualManagementInChina⟩

theorem residentTaxLocation_established_iff (r a : FactStatus) :
    residentTaxLocation.expected r a = .established ↔ r = .established ∨ a = .established := by
  cases r <;> cases a <;> decide

theorem residentTaxLocation_negated_only_all :
    residentTaxLocation.expected .negated .negated = .negated := by decide

theorem residentTaxLocation_established_if_any (a : FactStatus) :
    residentTaxLocation.expected .established a = .established := by
  cases a <;> decide

/-- 第50条第2款：境内设立不具法人资格营业机构的，应汇总计算缴纳企业所得税。 -/
@[legal_source] def srcArt50p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 50, "2"⟩
  quotation := "居民企业在中国境内设立不具有法人资格的营业机构的，应当汇总计算并缴纳企业所得税。"

/-- 汇总缴纳：不具法人资格营业机构存在为必要条（羁束义务）。 -/
@[legal_model] def consolidatedPayment : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt50p2
     methods := [.literal]
     conclusion := "居民企业在中国境内设立不具有法人资格的营业机构的，应当汇总计算并缴纳企业所得税。"
     scopeNote := "nonCorporateBranch 表示是否存在境内不具法人资格营业机构（外部事实）。存在则汇总义务成立；不存在或不明时本条汇总义务不成立或保持未定，不编码为禁止另行缴纳。" },
   fun nonCorporateBranch => nonCorporateBranch⟩

theorem consolidatedPayment_established_iff (a : FactStatus) :
    consolidatedPayment.expected a = .established ↔ a = .established := by
  cases a <;> decide

-- ==================== 第51条 非居民企业纳税地点 ====================

/-- 第51条第1款：非居民取得第三条二款所得以机构场所所在地为纳税地点；符合条件可选主要机构汇总。 -/
@[legal_source] def srcArt51p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 51, "1"⟩
  quotation := "非居民企业取得本法第三条第二款规定的所得，以机构、场所所在地为纳税地点。非居民企业在中国境内设立两个或者两个以上机构、场所，符合国务院税务主管部门规定条件的，可以选择由其主要机构、场所汇总缴纳企业所得税。"

/-- 非居民机构场所纳税地点：以机构场所所在地为原则（二款所得事实必要条）。 -/
@[legal_model] def nonresidentTaxLocation : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt51p1
     methods := [.literal]
     conclusion := "非居民企业取得本法第三条第二款规定的所得，以机构、场所所在地为纳税地点。"
     scopeNote := "article3Para2Income 表示是否取得第三条第二款所得（外部核定）。成立则适用机构场所所在地规则；本模型只判断适用与否，不认定具体机构场所。" },
   fun article3Para2Income => article3Para2Income⟩

theorem nonresidentTaxLocation_established_iff (a : FactStatus) :
    nonresidentTaxLocation.expected a = .established ↔ a = .established := by
  cases a <;> decide

/-- 主要机构汇总：两机构以上 + 符合规定条件 + 企业选择 合取（可以=裁量）。 -/
@[legal_model] def nonresidentConsolidation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt51p1
     methods := [.literal]
     conclusion := "非居民企业在境内设立两个以上机构场所、符合国务院税务主管部门规定条件的，可以选择由主要机构场所汇总缴纳企业所得税。"
     scopeNote := "multipleSites 表示是否设立两个以上机构场所，qualified 表示是否符合规定条件（外部核定），elected 表示企业是否选择汇总（可以=裁量）。三者合取；「符合条件」具体内容由主管部门规定，不臆造。" },
   fun multipleSites qualified elected => (multipleSites.and qualified).and elected⟩

theorem nonresidentConsolidation_established_iff (m q e : FactStatus) :
    nonresidentConsolidation.expected m q e = .established ↔
      m = .established ∧ q = .established ∧ e = .established := by
  cases m <;> cases q <;> cases e <;> decide

/-- 第51条第2款：非居民取得第三条三款所得以扣缴义务人所在地为纳税地点。 -/
@[legal_source] def srcArt51p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 51, "2"⟩
  quotation := "非居民企业取得本法第三条第三款规定的所得，以扣缴义务人所在地为纳税地点。"

/-- 扣缴义务人所在地纳税地点：三条三款所得事实必要条。 -/
@[legal_model] def nonresidentWithholderLocation : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt51p2
     methods := [.literal]
     conclusion := "非居民企业取得本法第三条第三款规定的所得，以扣缴义务人所在地为纳税地点。"
     scopeNote := "article3Para3Income 表示是否取得第三条第三款所得（外部核定）。与第51条一款的主体/所得类型不同，按术语相对性分列，不归并。" },
   fun article3Para3Income => article3Para3Income⟩

theorem nonresidentWithholderLocation_established_iff (a : FactStatus) :
    nonresidentWithholderLocation.expected a = .established ↔ a = .established := by
  cases a <;> decide

-- ==================== 第52条 企业间不得合并缴纳 ====================

/-- 第52条：除国务院另有规定外，企业之间不得合并缴纳企业所得税。 -/
@[legal_source] def srcArt52 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 52, "1"⟩
  quotation := "除国务院另有规定外，企业之间不得合并缴纳企业所得税。"

/-- 合并缴纳禁止：禁止规范恒等映射（企业间合并事实成立 → 禁止成立）+ 国务院另有规定开放例外门控。 -/
@[legal_model] def consolidationBarred : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt52
     methods := [.literal]
     conclusion := "除国务院另有规定外，企业之间不得合并缴纳企业所得税。"
     scopeNote := "interCompanyMerge 表示是否为企业间合并缴纳情形，stateException 表示国务院是否另有规定（开放例外，外部核定）。禁止规范恒等映射不倒置：合并事实 established 且无例外 negated 时禁止 established；例外成立则本条禁止不适用（返回 negated）；例外未核定时保持未定，不臆断禁止成立。" },
   fun interCompanyMerge stateException => interCompanyMerge.and stateException.not⟩

theorem consolidationBarred_established_iff (m e : FactStatus) :
    consolidationBarred.expected m e = .established ↔ m = .established ∧ e = .negated := by
  cases m <;> cases e <;> decide

theorem consolidationBarred_negated_with_exception (m : FactStatus) :
    consolidationBarred.expected m .established = .negated := by
  cases m <;> decide

-- ==================== 第53条 纳税年度 ====================

/-- 第53条第1款：企业所得税按纳税年度计算，纳税年度自公历1月1日至12月31日。 -/
@[legal_source] def srcArt53p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 53, "1"⟩
  quotation := "企业所得税按纳税年度计算。纳税年度自公历1月1日起至12月31日止。"

/-- 公历纳税年度：法定事实恒等映射（属本条公历年度口径）。 -/
@[legal_model] def taxYearCalendar : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt53p1
     methods := [.literal]
     conclusion := "企业所得税按纳税年度计算，纳税年度为公历1月1日起至12月31日止。"
     scopeNote := "withinCalendarYear 表示是否按本条公历年度口径计算（外部核定是否属例外期间）。法定口径恒等：属公历年度则 established；第十六条等另有期间口径时另行判断，本模型不臆断。" },
   fun withinCalendarYear => withinCalendarYear⟩

theorem taxYearCalendar_established_iff (a : FactStatus) :
    taxYearCalendar.expected a = .established ↔ a = .established := by
  cases a <;> decide

/-- 第53条第2款：年度中间开业或终止、实际经营期不足十二个月的，以实际经营期为纳税年度。 -/
@[legal_source] def srcArt53p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 53, "2"⟩
  quotation := "企业在一个纳税年度中间开业，或者终止经营活动，使该纳税年度的实际经营期不足十二个月的，应当以其实际经营期为一个纳税年度。"

/-- 实际经营期纳税年度：开业或终止 + 不足十二个月 合取。 -/
@[legal_model] def shortTaxYear : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt53p2
     methods := [.literal]
     conclusion := "纳税年度中间开业或终止经营、实际经营期不足十二个月的，以实际经营期为一个纳税年度。"
     scopeNote := "midYearEvent 表示是否年度中间开业或终止（择一情形），underTwelveMonths 表示实际经营期是否不足十二个月（外部核定）。二者合取；具体经营期日起由外部核定。" },
   fun midYearEvent underTwelveMonths => midYearEvent.and underTwelveMonths⟩

theorem shortTaxYear_established_iff (m u : FactStatus) :
    shortTaxYear.expected m u = .established ↔ m = .established ∧ u = .established := by
  cases m <;> cases u <;> decide

theorem shortTaxYear_negated_if_any (u : FactStatus) :
    shortTaxYear.expected .negated u = .negated := by
  cases u <;> decide

/-- 第53条第3款：企业依法清算时，以清算期间为一个纳税年度。 -/
@[legal_source] def srcArt53p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_040", "2018-12-29", 53, "3"⟩
  quotation := "企业依法清算时，应当以清算期间作为一个纳税年度。"

/-- 清算期间纳税年度：清算事实必要条（羁束），未核定保持未定。 -/
@[legal_model] def liquidationTaxYear : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt53p3
     methods := [.literal]
     conclusion := "企业依法清算时，应当以清算期间作为一个纳税年度。"
     scopeNote := "inLiquidation 表示企业是否依法清算（外部核定）。清算事实成立则清算期间作为一个纳税年度；未清算或不明时不适用本款，保持未定，不编码禁止；清算期间具体起止由外部核定。" },
   fun inLiquidation => inLiquidation⟩

theorem liquidationTaxYear_established_iff (a : FactStatus) :
    liquidationTaxYear.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem liquidationTaxYear_undetermined_stays :
    liquidationTaxYear.expected .undetermined = .undetermined := by decide

end CnLaw.Semantics.Economic.CorporateIncomeTax.SpecialTaxAdjustmentAndCollection

