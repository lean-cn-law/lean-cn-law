import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国企业所得税法》第38—53条 · 源泉扣缴、特别纳税调整与征收管理
2007-03-16 第十届全国人民代表大会第五次会议通过（主席令第六十三号）；2017-02-24 第十二届全国人民
代表大会常务委员会第二十六次会议第一次修正；2018-12-29 第十三届全国人民代表大会常务委员会
第七次会议第二次修正并施行，共 60 条。edition 与 effective 均为 2018-12-29，与
corpus/national/cn_05_040/source.json（edition 2018-12-29、effective 2018-12-29、kind consolidated_edition）
及 reports/national_300_skeleton_index.json（60 条、81 款、effective_date 2018-12-29）一致；
第38—53条条号自 2007 年制定以来无位移，无旧版条号陷阱；但 2018 年第二次修正将第51条
第一款「经税务机关审核批准」改为「符合国务院税务主管部门规定条件的」，旧版审批门控读法不适用，
本专题一律以 2018 年修正版为准（国家税务总局公告2019年第11号已公布取消相应税务行政许可事项）。
官方法条全文与仓库固定镜像 CnLawNational.N.Economic.S040（i_46—i_67 对应 s_38—s_53，
81 款规范节点／83 条霍菲尔德规范）及 corpus/national/cn_05_040/articles 逐条双向核对；
source.quotation 均为镜像记录逐字子串。

本模块落入既有唯一权威目录 CnLaw/Semantics/Economic/EnterpriseIncomeTax，覆盖第五章源泉扣缴
第38—40条（指定扣缴义务人、扣缴义务未履行时纳税人缴纳与追缴、七日内缴库与报送报表）、
第六章特别纳税调整第41—48条（独立交易原则调整与成本分摊、预约定价安排、关联申报与资料提供、
核定应纳税所得额、受控外国企业归属收入、资本弱化利息扣除禁止、一般反避税调整、补征税款与加收利息）、
第七章征收管理第49—53条（征管法转致、居民企业纳税地点与营业机构汇总、非居民企业纳税地点与
选择汇总、企业间合并缴纳禁止、纳税年度与清算期间）。同法既有登记分片覆盖第 2、3、4、5、6、7、
8、9、10、18、22、23、24、28、37、54、55 条，本专题 38—53 条区间与之零重叠；
第 1—37 条与第 54—60 条不在本专题范围。

所有未核实事实用 CnLaw.Kernel.Organization 的 FactStatus 三值表示，
合取由 negated 主导、析取由 established 主导（强克莱尼）；「可以」「有权」裁量授权与
「应当」羁束义务分列，禁止规范作恒等映射不以 .not 倒置，法定例外以明确否定作失败关闭门控，
授权、批准、认定与必要条作失败关闭门控且未获确证不越级，开放列举与兜底由外部事实核定，
范围外保持未定。第38条工程作业和劳务所得与支付人、第39条依法扣缴与所得发生地、
第40条自代扣之日起七日内与报告表、第41条独立交易原则与合理方法与合理商业目的、
第42条定价原则和计算方法与协商确认、第43条年度关联业务往来报告表与相关资料、
第44条虚假、不完整资料与依法核定、第45条实际税负明显偏低与合理的经营需要、
第46条规定标准与利息支出、第48条国务院规定加收利息、第50条除税收法律行政法规另有规定外与
实际管理机构所在地、第51条国务院税务主管部门规定条件、第52条国务院另有规定、
第53条公历1月1日至12月31日、十二个月与实际经营期及清算期间均由外部核定，
本模块不硬编码天数、金额、比例、税率或技术清单，不以裸 Nat 表达日期；
多分量输出逐分量锁死，术语相对性按法按条按款限定作用域。
-/

namespace CnLaw.Semantics.Economic.EnterpriseIncomeTax.SpecialAdjustmentAndCollection
open CnLaw CnLaw.Organization

/-- 对非居民企业在中国境内取得工程作业和劳务所得应缴纳的所得税，税务机关可以指定工程价款或者劳务费的支付人为扣缴义务人 -/
@[legal_model] def art38DesignatedWithholdingAgent : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ (.ordinary 38) "1"
       "对非居民企业在中国境内取得工程作业和劳务所得应缴纳的所得税，税务机关可以指定工程价款或者劳务费的支付人为扣缴义务人。"
     methods := [.literal, .systematic]
     conclusion := "对非居民企业在中国境内取得工程作业和劳务所得应缴纳的所得税，税务机关可以指定工程价款或者劳务费的支付人为扣缴义务人"
     scopeNote := "「可以指定」为裁量授权而非羁束义务，作恒等映射不以 .not 倒置；以非居民企业取得工程作业和劳务所得应缴纳的所得税为必要条失败关闭门控，必要条未获确证（未定或明确否定）时返回未定、不越级。工程价款或者劳务费的支付人由外部核定，不臆断主体范围。"
     externalFacts := ["对非居民企业在中国境内取得工程作业和劳务所得应缴纳的所得税", "税务机关指定工程价款或者劳务费的支付人为扣缴义务人"] },
   fun nonResidentEngineeringOrServiceIncomeInChina taxAuthorityDesignatesPayerAsWithholdingAgent => if nonResidentEngineeringOrServiceIncomeInChina = .established then taxAuthorityDesignatesPayerAsWithholdingAgent else .undetermined⟩

/-- 依照本法第三十七条、第三十八条规定应当扣缴的所得税，扣缴义务人未依法扣缴或者无法履行扣缴义务的，由纳税人在所得发生地缴纳 -/
@[legal_model] def art39TaxpayerPaymentAtPlaceWhereIncomeArises : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ (.ordinary 39) "1"
       "依照本法第三十七条、第三十八条规定应当扣缴的所得税，扣缴义务人未依法扣缴或者无法履行扣缴义务的，由纳税人在所得发生地缴纳。"
     methods := [.literal, .systematic]
     conclusion := "依照本法第三十七条、第三十八条规定应当扣缴的所得税，扣缴义务人未依法扣缴或者无法履行扣缴义务的，由纳税人在所得发生地缴纳"
     scopeNote := "由纳税人在所得发生地缴纳为羁束义务；以应当扣缴的所得税与未依法扣缴或者无法履行扣缴义务的 established 主导择一析取合取为必要条失败关闭门控，复合门控各条件变量未获确证时保持未定。同条后段税务机关从其他收入项目支付人应付款项中追缴属另一授权，不在本模型内推定。"
     externalFacts := ["依照本法第三十七条、第三十八条规定应当扣缴的所得税", "扣缴义务人未依法扣缴或者无法履行扣缴义务", "由纳税人在所得发生地缴纳"] },
   fun withholdingDutyUnderArticle37Or38 withholdingAgentFailedToWithhold withholdingAgentUnableToPerform taxpayerPaysAtPlaceWhereIncomeArises => if (withholdingDutyUnderArticle37Or38).and ((withholdingAgentFailedToWithhold).or (withholdingAgentUnableToPerform)) = .established then taxpayerPaysAtPlaceWhereIncomeArises else .undetermined⟩

/-- 扣缴义务人每次代扣的税款，应当自代扣之日起七日内缴入国库，并向所在地的税务机关报送扣缴企业所得税报告表 -/
@[legal_model] def art40SevenDayTreasuryRemittanceAndReturn : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ (.ordinary 40) "1"
       "扣缴义务人每次代扣的税款，应当自代扣之日起七日内缴入国库，并向所在地的税务机关报送扣缴企业所得税报告表。"
     methods := [.literal, .systematic]
     conclusion := "扣缴义务人每次代扣的税款，应当自代扣之日起七日内缴入国库，并向所在地的税务机关报送扣缴企业所得税报告表"
     scopeNote := "缴入国库与报送扣缴企业所得税报告表为两项并列羁束义务，逐分量锁死、各以每次代扣为失败关闭门控，不合并为单一义务；自代扣之日起七日内为法定期间，由外部核定，本模块不硬编码天数，不以 .not 倒置禁止或转致含义。"
     externalFacts := ["扣缴义务人每次代扣的税款", "自代扣之日起七日内缴入国库", "向所在地的税务机关报送扣缴企业所得税报告表"] },
   fun eachWithholdingOccurs remitsToTreasuryWithinStatutorySevenDays filesWithholdingEnterpriseIncomeTaxReturn => (if eachWithholdingOccurs = .established then remitsToTreasuryWithinStatutorySevenDays else .undetermined, if eachWithholdingOccurs = .established then filesWithholdingEnterpriseIncomeTaxReturn else .undetermined)⟩

/-- 企业与其关联方之间的业务往来，不符合独立交易原则而减少企业或者其关联方应纳税收入或者所得额的，税务机关有权按照合理方法调整 -/
@[legal_model] def art41ArmLengthAdjustmentPower : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ (.ordinary 41) "1"
       "企业与其关联方之间的业务往来，不符合独立交易原则而减少企业或者其关联方应纳税收入或者所得额的，税务机关有权按照合理方法调整。"
     methods := [.literal, .systematic]
     conclusion := "企业与其关联方之间的业务往来，不符合独立交易原则而减少企业或者其关联方应纳税收入或者所得额的，税务机关有权按照合理方法调整"
     scopeNote := "「有权按照合理方法调整」为法定授权而非羁束义务，作恒等映射；以关联方业务往来、不符合独立交易原则与减少应纳税收入或者所得额三项合取为必要条失败关闭门控，任一未获确证即返回未定。合理方法为开放概念由外部核定，不臆断具体调整方法顺序。"
     externalFacts := ["企业与其关联方之间的业务往来不符合独立交易原则", "减少企业或者其关联方应纳税收入或者所得额", "税务机关按照合理方法调整"] },
   fun relatedPartyTransactions nonArmsLengthPrinciple reducedTaxableRevenueOrIncome authorityAdjustsByReasonableMethod => if ((relatedPartyTransactions).and (nonArmsLengthPrinciple)).and (reducedTaxableRevenueOrIncome) = .established then authorityAdjustsByReasonableMethod else .undetermined⟩

/-- 企业与其关联方共同开发、受让无形资产，或者共同提供、接受劳务发生的成本，在计算应纳税所得额时应当按照独立交易原则进行分摊 -/
@[legal_model] def art41CostAllocationUnderArmsLengthPrinciple : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ (.ordinary 41) "2"
       "企业与其关联方共同开发、受让无形资产，或者共同提供、接受劳务发生的成本，在计算应纳税所得额时应当按照独立交易原则进行分摊。"
     methods := [.literal, .systematic]
     conclusion := "企业与其关联方共同开发、受让无形资产，或者共同提供、接受劳务发生的成本，在计算应纳税所得额时应当按照独立交易原则进行分摊"
     scopeNote := "「应当按照独立交易原则进行分摊」为羁束义务；共同开发受让无形资产与共同提供接受劳务发生的成本为 established 主导择一析取的触发事实，作失败关闭门控；本模型仅核第41条第2款，与第1款授权调整按款分列，不互相推导。"
     externalFacts := ["共同开发、受让无形资产发生的成本", "共同提供、接受劳务发生的成本", "在计算应纳税所得额时按照独立交易原则进行分摊"] },
   fun jointDevelopmentOrAcquisitionOfIntangibles jointProvisionOrReceiptOfServicesCosts costAllocationUnderArmsLengthPrinciple => if (jointDevelopmentOrAcquisitionOfIntangibles).or (jointProvisionOrReceiptOfServicesCosts) = .established then costAllocationUnderArmsLengthPrinciple else .undetermined⟩

/-- 企业可以向税务机关提出与其关联方之间业务往来的定价原则和计算方法，税务机关与企业协商、确认后，达成预约定价安排 -/
@[legal_model] def art42AdvancePricingArrangement : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ (.ordinary 42) "1"
       "企业可以向税务机关提出与其关联方之间业务往来的定价原则和计算方法，税务机关与企业协商、确认后，达成预约定价安排。"
     methods := [.literal, .systematic]
     conclusion := "企业可以向税务机关提出与其关联方之间业务往来的定价原则和计算方法，税务机关与企业协商、确认后，达成预约定价安排"
     scopeNote := "「可以向税务机关提出」为裁量授权而非羁束义务，作定价原则与计算方法两项合取恒等映射；达成预约定价安排另以协商、确认为失败关闭门控，不把授权推导为义务、不把协商确认推导为必须达成安排，两分量逐分量锁死。"
     externalFacts := ["企业提出与其关联方之间业务往来的定价原则和计算方法", "税务机关与企业协商、确认", "达成预约定价安排"] },
   fun enterpriseProposesPricingPrinciples enterpriseProposesCalculationMethods authorityAndEnterpriseConsultAndConfirm advancePricingArrangementConcluded => ((enterpriseProposesPricingPrinciples).and (enterpriseProposesCalculationMethods), if authorityAndEnterpriseConsultAndConfirm = .established then advancePricingArrangementConcluded else .undetermined)⟩

/-- 企业向税务机关报送年度企业所得税纳税申报表时，应当就其与关联方之间的业务往来，附送年度关联业务往来报告表 -/
@[legal_model] def art43AnnualRelatedPartyTransactionReport : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ (.ordinary 43) "1"
       "企业向税务机关报送年度企业所得税纳税申报表时，应当就其与关联方之间的业务往来，附送年度关联业务往来报告表。"
     methods := [.literal, .systematic]
     conclusion := "企业向税务机关报送年度企业所得税纳税申报表时，应当就其与关联方之间的业务往来，附送年度关联业务往来报告表"
     scopeNote := "附送年度关联业务往来报告表为羁束义务；以报送年度纳税申报表与与关联方之间的业务往来两项合取为必要条失败关闭门控；本模型仅核第43条第1款，与第2款调查中提供相关资料义务按款分列，不重复登记。"
     externalFacts := ["企业向税务机关报送年度企业所得税纳税申报表", "与关联方之间的业务往来", "附送年度关联业务往来报告表"] },
   fun filesAnnualEnterpriseIncomeTaxReturn relatedPartyTransactionsExist attachesAnnualRelatedPartyTransactionReport => if (filesAnnualEnterpriseIncomeTaxReturn).and (relatedPartyTransactionsExist) = .established then attachesAnnualRelatedPartyTransactionReport else .undetermined⟩

/-- 税务机关在进行关联业务调查时，企业及其关联方，以及与关联业务调查有关的其他企业，应当按照规定提供相关资料 -/
@[legal_model] def art43ProvisionOfRelevantMaterialsDuringInvestigation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ (.ordinary 43) "2"
       "税务机关在进行关联业务调查时，企业及其关联方，以及与关联业务调查有关的其他企业，应当按照规定提供相关资料。"
     methods := [.literal, .systematic]
     conclusion := "税务机关在进行关联业务调查时，企业及其关联方，以及与关联业务调查有关的其他企业，应当按照规定提供相关资料"
     scopeNote := "「应当按照规定提供相关资料」为羁束义务；以税务机关进行关联业务调查与主体属于企业及其关联方或与调查有关的其他企业合取为失败关闭门控；主体为开放列举、相关资料与规定由外部核定，不建有限枚举类型、不臆断资料清单。"
     externalFacts := ["税务机关在进行关联业务调查", "企业及其关联方以及与关联业务调查有关的其他企业", "按照规定提供相关资料"] },
   fun relatedPartyBusinessInvestigation enterpriseRelatedPartiesAndOtherConcernedEnterprises providesRelevantMaterialsAsRequired => if (relatedPartyBusinessInvestigation).and (enterpriseRelatedPartiesAndOtherConcernedEnterprises) = .established then providesRelevantMaterialsAsRequired else .undetermined⟩

/-- 企业不提供与其关联方之间业务往来资料，或者提供虚假、不完整资料，未能真实反映其关联业务往来情况的，税务机关有权依法核定其应纳税所得额 -/
@[legal_model] def art44LawfulAssessmentOfTaxableIncome : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ (.ordinary 44) "1"
       "企业不提供与其关联方之间业务往来资料，或者提供虚假、不完整资料，未能真实反映其关联业务往来情况的，税务机关有权依法核定其应纳税所得额。"
     methods := [.literal, .systematic]
     conclusion := "企业不提供与其关联方之间业务往来资料，或者提供虚假、不完整资料，未能真实反映其关联业务往来情况的，税务机关有权依法核定其应纳税所得额"
     scopeNote := "「有权依法核定其应纳税所得额」为法定授权；不提供资料或者提供虚假、不完整资料作 established 主导择一析取，与未能真实反映其关联业务往来情况合取为失败关闭门控；复合门控全部条件变量未获确证时保持未定，核定方法与数额由外部核定。"
     externalFacts := ["不提供与其关联方之间业务往来资料或者提供虚假、不完整资料", "未能真实反映其关联业务往来情况", "税务机关依法核定其应纳税所得额"] },
   fun noRelatedPartyBusinessMaterials falseOrIncompleteMaterials failureToTrulyReflectRelatedPartyTransactions authorityLawfullyAssessesTaxableIncome => if ((noRelatedPartyBusinessMaterials).or (falseOrIncompleteMaterials)).and (failureToTrulyReflectRelatedPartyTransactions) = .established then authorityLawfullyAssessesTaxableIncome else .undetermined⟩

/-- 上述利润中应归属于该居民企业的部分，应当计入该居民企业的当期收入 -/
@[legal_model] def art45ControlledForeignCompanyAttributableIncome : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ (.ordinary 45) "1"
       "由居民企业，或者由居民企业和中国居民控制的设立在实际税负明显低于本法第四条第一款规定税率水平的国家（地区）的企业，并非由于合理的经营需要而对利润不作分配或者减少分配"
     methods := [.literal, .systematic]
     conclusion := "上述利润中应归属于该居民企业的部分，应当计入该居民企业的当期收入"
     scopeNote := "「应当计入该居民企业的当期收入」为羁束义务；以居民企业或者由居民企业和中国居民控制、设立在实际税负明显低于本法第四条第一款规定税率水平的国家地区、并非由于合理的经营需要而对利润不作分配或者减少分配三项合取为失败关闭门控；实际税负明显偏低与合理的经营需要为开放概念由外部核定，不硬编码税率或比例。"
     externalFacts := ["由居民企业或者由居民企业和中国居民控制", "设立在实际税负明显低于本法第四条第一款规定税率水平的国家地区", "并非由于合理的经营需要而对利润不作分配或者减少分配", "应归属于该居民企业的部分计入当期收入"] },
   fun controlledByResidentEnterpriseOrResidentAndChineseResident establishedInLowEffectiveTaxJurisdiction noOrReducedProfitDistributionNotForReasonableBusinessNeed attributableProfitIncludedInCurrentIncome => if ((controlledByResidentEnterpriseOrResidentAndChineseResident).and (establishedInLowEffectiveTaxJurisdiction)).and (noOrReducedProfitDistributionNotForReasonableBusinessNeed) = .established then attributableProfitIncludedInCurrentIncome else .undetermined⟩

/-- 企业从其关联方接受的债权性投资与权益性投资的比例超过规定标准而发生的利息支出，不得在计算应纳税所得额时扣除 -/
@[legal_model] def art46ThinCapitalisationInterestDeductionBar : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ (.ordinary 46) "1"
       "企业从其关联方接受的债权性投资与权益性投资的比例超过规定标准而发生的利息支出，不得在计算应纳税所得额时扣除。"
     methods := [.literal, .systematic]
     conclusion := "企业从其关联方接受的债权性投资与权益性投资的比例超过规定标准而发生的利息支出，不得在计算应纳税所得额时扣除"
     scopeNote := "「不得在计算应纳税所得额时扣除」为禁止规范，作恒等映射不以 .not 倒置；以从关联方接受的债权性投资与权益性投资比例超过规定标准与发生利息支出合取为失败关闭门控；规定标准由外部核定，不硬编码比例，也不把禁止倒置为许可。"
     externalFacts := ["从关联方接受的债权性投资与权益性投资的比例超过规定标准", "发生的利息支出", "不得在计算应纳税所得额时扣除"] },
   fun relatedPartyDebtToEquityRatioExceedsPrescribedStandard interestExpenseIncurred barOnDeductingInterestExpenseWhenComputingTaxableIncome => if (relatedPartyDebtToEquityRatioExceedsPrescribedStandard).and (interestExpenseIncurred) = .established then barOnDeductingInterestExpenseWhenComputingTaxableIncome else .undetermined⟩

/-- 企业实施其他不具有合理商业目的的安排而减少其应纳税收入或者所得额的，税务机关有权按照合理方法调整 -/
@[legal_model] def art47GeneralAntiAvoidanceAdjustmentPower : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ (.ordinary 47) "1"
       "企业实施其他不具有合理商业目的的安排而减少其应纳税收入或者所得额的，税务机关有权按照合理方法调整。"
     methods := [.literal, .systematic]
     conclusion := "企业实施其他不具有合理商业目的的安排而减少其应纳税收入或者所得额的，税务机关有权按照合理方法调整"
     scopeNote := "「有权按照合理方法调整」为法定授权；「其他不具有合理商业目的的安排」为兜底开放条款，与减少应纳税收入或者所得额合取为失败关闭门控；不建有限枚举、不臆断合理商业目的认定标准，且与第41条独立交易原则调整按条分列。"
     externalFacts := ["企业实施其他不具有合理商业目的的安排", "减少其应纳税收入或者所得额", "税务机关按照合理方法调整"] },
   fun arrangementWithoutReasonableCommercialPurpose reducedTaxableRevenueOrIncome authorityAdjustsByReasonableMethod => if (arrangementWithoutReasonableCommercialPurpose).and (reducedTaxableRevenueOrIncome) = .established then authorityAdjustsByReasonableMethod else .undetermined⟩

/-- 税务机关依照本章规定作出纳税调整，需要补征税款的，应当补征税款，并按照国务院规定加收利息 -/
@[legal_model] def art48SupplementaryTaxAndInterest : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ (.ordinary 48) "1"
       "税务机关依照本章规定作出纳税调整，需要补征税款的，应当补征税款，并按照国务院规定加收利息。"
     methods := [.literal, .systematic]
     conclusion := "税务机关依照本章规定作出纳税调整，需要补征税款的，应当补征税款，并按照国务院规定加收利息"
     scopeNote := "补征税款与按照国务院规定加收利息为两项并列羁束义务，逐分量锁死；两分量各以依照本章规定作出纳税调整与需要补征税款合取为失败关闭门控，不合并为单一义务；加收利息的国务院规定由外部核定，不硬编码利率或天数。"
     externalFacts := ["税务机关依照本章规定作出纳税调整", "需要补征税款", "应当补征税款", "按照国务院规定加收利息"] },
   fun taxAdjustmentUnderThisChapter supplementaryTaxRequired supplementaryTaxCollected interestChargedUnderStateCouncilRules => (if (taxAdjustmentUnderThisChapter).and (supplementaryTaxRequired) = .established then supplementaryTaxCollected else .undetermined, if (taxAdjustmentUnderThisChapter).and (supplementaryTaxRequired) = .established then interestChargedUnderStateCouncilRules else .undetermined)⟩

/-- 企业所得税的征收管理除本法规定外，依照《中华人民共和国税收征收管理法》的规定执行 -/
@[legal_model] def art49CollectionAdministrationReferral : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ (.ordinary 49) "1"
       "企业所得税的征收管理除本法规定外，依照《中华人民共和国税收征收管理法》的规定执行。"
     methods := [.literal, .systematic]
     conclusion := "企业所得税的征收管理除本法规定外，依照《中华人民共和国税收征收管理法》的规定执行"
     scopeNote := "「除本法规定外」为范围限定，作失败关闭门控，本法已有规定时转致分量保持未定而不越级；转致仅指依法执行税收征收管理法的规定，不臆造征管法具体内容、不据转致推断跨法冲突或位阶差异。"
     externalFacts := ["企业所得税的征收管理除本法规定外", "依照《中华人民共和国税收征收管理法》的规定执行"] },
   fun mattersBeyondThisLawProvisions collectionAdministrationUnderTaxCollectionAdministrationLaw => if mattersBeyondThisLawProvisions = .established then collectionAdministrationUnderTaxCollectionAdministrationLaw else .undetermined⟩

/-- 除税收法律、行政法规另有规定外，居民企业以企业登记注册地为纳税地点；但登记注册地在境外的，以实际管理机构所在地为纳税地点 -/
@[legal_model] def art50ResidentEnterprisePlaceOfTaxPayment : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ (.ordinary 50) "1"
       "除税收法律、行政法规另有规定外，居民企业以企业登记注册地为纳税地点；但登记注册地在境外的，以实际管理机构所在地为纳税地点。"
     methods := [.literal, .systematic]
     conclusion := "除税收法律、行政法规另有规定外，居民企业以企业登记注册地为纳税地点；但登记注册地在境外的，以实际管理机构所在地为纳税地点"
     scopeNote := "第1款前段以除税收法律、行政法规另有规定外为失败关闭门控，居民企业以企业登记注册地为纳税地点；但书为独立法定例外，以登记注册地在境外为失败关闭门控，以实际管理机构所在地为纳税地点，两分量逐分量锁死，不把但书编码为对前段的 .not 倒置。"
     externalFacts := ["除税收法律、行政法规另有规定外", "居民企业以企业登记注册地为纳税地点", "登记注册地在境外", "以实际管理机构所在地为纳税地点"] },
   fun noOtherProvisionInTaxLawsOrAdministrativeRegulations registrationPlaceAsPlaceOfTaxPayment registrationPlaceOutsideChina actualManagementOrganisationLocationAsPlaceOfTaxPayment => (if noOtherProvisionInTaxLawsOrAdministrativeRegulations = .established then registrationPlaceAsPlaceOfTaxPayment else .undetermined, if registrationPlaceOutsideChina = .established then actualManagementOrganisationLocationAsPlaceOfTaxPayment else .undetermined)⟩

/-- 居民企业在中国境内设立不具有法人资格的营业机构的，应当汇总计算并缴纳企业所得税 -/
@[legal_model] def art50AggregateCalculationForUnincorporatedBusinessUnits : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ (.ordinary 50) "2"
       "居民企业在中国境内设立不具有法人资格的营业机构的，应当汇总计算并缴纳企业所得税。"
     methods := [.literal, .systematic]
     conclusion := "居民企业在中国境内设立不具有法人资格的营业机构的，应当汇总计算并缴纳企业所得税"
     scopeNote := "「应当汇总计算并缴纳企业所得税」为羁束义务；以居民企业在中国境内设立不具有法人资格的营业机构为失败关闭门控；本模型仅核第50条第2款，与第52条企业之间不得合并缴纳分列，不把汇总计算推导为企业间合并缴纳。"
     externalFacts := ["居民企业在中国境内设立不具有法人资格的营业机构", "应当汇总计算并缴纳企业所得税"] },
   fun residentEnterpriseEstablishesUnincorporatedBusinessUnitsInChina aggregateCalculationAndPaymentOfEnterpriseIncomeTax => if residentEnterpriseEstablishesUnincorporatedBusinessUnitsInChina = .established then aggregateCalculationAndPaymentOfEnterpriseIncomeTax else .undetermined⟩

/-- 非居民企业取得本法第三条第二款规定的所得，以机构、场所所在地为纳税地点 -/
@[legal_model] def art51NonResidentEstablishmentPlaceAndOptionalAggregation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ (.ordinary 51) "1"
       "非居民企业取得本法第三条第二款规定的所得，以机构、场所所在地为纳税地点。非居民企业在中国境内设立两个或者两个以上机构、场所，符合国务院税务主管部门规定条件的，可以选择由其主要机构、场所汇总缴纳企业所得税。"
     methods := [.literal, .systematic]
     conclusion := "非居民企业取得本法第三条第二款规定的所得，以机构、场所所在地为纳税地点"
     scopeNote := "前句以取得第3条第2款规定的所得为失败关闭门控，以机构、场所所在地为纳税地点；后句「可以选择由其主要机构、场所汇总缴纳企业所得税」为裁量授权，以设立两个或者两个以上机构场所且符合国务院税务主管部门规定条件为失败关闭门控，与羁束义务按分量锁死，不把选择推导为义务。2018年第二次修正已将旧版「经税务机关审核批准」改为现行「符合国务院税务主管部门规定条件」，旧版审批门控读法不适用，规定条件由外部核定。"
     externalFacts := ["非居民企业取得本法第三条第二款规定的所得", "以机构、场所所在地为纳税地点", "在中国境内设立两个或者两个以上机构、场所并符合国务院税务主管部门规定条件", "可以选择由其主要机构、场所汇总缴纳企业所得税"] },
   fun incomeUnderArticle3Paragraph2 placeOfEstablishmentAsPlaceOfTaxPayment twoOrMoreEstablishmentsMeetingStateCouncilTaxAuthorityConditions mayChoosePrincipalEstablishmentForAggregatePayment => (if incomeUnderArticle3Paragraph2 = .established then placeOfEstablishmentAsPlaceOfTaxPayment else .undetermined, if twoOrMoreEstablishmentsMeetingStateCouncilTaxAuthorityConditions = .established then mayChoosePrincipalEstablishmentForAggregatePayment else .undetermined)⟩

/-- 非居民企业取得本法第三条第三款规定的所得，以扣缴义务人所在地为纳税地点 -/
@[legal_model] def art51WithholdingAgentLocationAsPlaceOfTaxPayment : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ (.ordinary 51) "2"
       "非居民企业取得本法第三条第三款规定的所得，以扣缴义务人所在地为纳税地点。"
     methods := [.literal, .systematic]
     conclusion := "非居民企业取得本法第三条第三款规定的所得，以扣缴义务人所在地为纳税地点"
     scopeNote := "以扣缴义务人所在地为纳税地点为羁束义务；以取得第3条第3款规定的所得为失败关闭门控；本模型仅核第51条第2款，与第1款机构场所所在地规则按款分列、不互相推导，也不据条文指代推断规范冲突。"
     externalFacts := ["非居民企业取得本法第三条第三款规定的所得", "以扣缴义务人所在地为纳税地点"] },
   fun incomeUnderArticle3Paragraph3 withholdingAgentLocationAsPlaceOfTaxPayment => if incomeUnderArticle3Paragraph3 = .established then withholdingAgentLocationAsPlaceOfTaxPayment else .undetermined⟩

/-- 除国务院另有规定外，企业之间不得合并缴纳企业所得税 -/
@[legal_model] def art52NoConsolidatedPaymentBetweenEnterprises : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ (.ordinary 52) "1"
       "除国务院另有规定外，企业之间不得合并缴纳企业所得税。"
     methods := [.literal, .systematic]
     conclusion := "除国务院另有规定外，企业之间不得合并缴纳企业所得税"
     scopeNote := "「不得合并缴纳企业所得税」为禁止规范，作恒等映射不以 .not 倒置；「除国务院另有规定外」是法定例外条件，以对国务院另有规定的明确否定作失败关闭门控，例外未获确证时保持未定，不把例外编码为禁止规范的倒置；与第50条第2款营业机构汇总计算分列。"
     externalFacts := ["除国务院另有规定外", "企业之间不得合并缴纳企业所得税"] },
   fun stateCouncilProvidesOtherwise barOnConsolidatedEnterpriseIncomeTaxPaymentBetweenEnterprises => if (stateCouncilProvidesOtherwise).not = .established then barOnConsolidatedEnterpriseIncomeTaxPaymentBetweenEnterprises else .undetermined⟩

/-- 企业所得税按纳税年度计算。纳税年度自公历1月1日起至12月31日止 -/
@[legal_model] def art53CalendarTaxYear : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ (.ordinary 53) "1"
       "企业所得税按纳税年度计算。纳税年度自公历1月1日起至12月31日止。"
     methods := [.literal, .systematic]
     conclusion := "企业所得税按纳税年度计算。纳税年度自公历1月1日起至12月31日止"
     scopeNote := "按纳税年度计算与纳税年度自公历1月1日起至12月31日止为恒定期间规则；以按纳税年度计算为失败关闭门控；公历年度期间端点由外部核定，本模块不以裸 Nat 表达日期、不硬编码天数，也不复用为其他条目的期间计算。"
     externalFacts := ["企业所得税按纳税年度计算", "纳税年度自公历1月1日起至12月31日止"] },
   fun enterpriseIncomeTaxComputedByTaxYear taxYearRunsFromCalendarJanuary1ToDecember31 => if enterpriseIncomeTaxComputedByTaxYear = .established then taxYearRunsFromCalendarJanuary1ToDecember31 else .undetermined⟩

/-- 企业在一个纳税年度中间开业，或者终止经营活动，使该纳税年度的实际经营期不足十二个月的，应当以其实际经营期为一个纳税年度 -/
@[legal_model] def art53ShortActualOperatingPeriodAsTaxYear : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ (.ordinary 53) "2"
       "企业在一个纳税年度中间开业，或者终止经营活动，使该纳税年度的实际经营期不足十二个月的，应当以其实际经营期为一个纳税年度。"
     methods := [.literal, .systematic]
     conclusion := "企业在一个纳税年度中间开业，或者终止经营活动，使该纳税年度的实际经营期不足十二个月的，应当以其实际经营期为一个纳税年度"
     scopeNote := "「应当以其实际经营期为一个纳税年度」为羁束义务；以中间开业或者终止经营活动与实际经营期不足十二个月两项合取为失败关闭门控；十二个月为公历月期间由外部核定，不硬编码天数，也不把该期间规则推导为第53条第1款的例外倒置。"
     externalFacts := ["在一个纳税年度中间开业或者终止经营活动", "该纳税年度的实际经营期不足十二个月", "应当以其实际经营期为一个纳税年度"] },
   fun startsOrTerminatesMidTaxYear actualOperatingPeriodLessThanTwelveMonths actualOperatingPeriodAsOneTaxYear => if (startsOrTerminatesMidTaxYear).and (actualOperatingPeriodLessThanTwelveMonths) = .established then actualOperatingPeriodAsOneTaxYear else .undetermined⟩

/-- 企业依法清算时，应当以清算期间作为一个纳税年度 -/
@[legal_model] def art53LiquidationPeriodAsTaxYear : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ (.ordinary 53) "3"
       "企业依法清算时，应当以清算期间作为一个纳税年度。"
     methods := [.literal, .systematic]
     conclusion := "企业依法清算时，应当以清算期间作为一个纳税年度"
     scopeNote := "「应当以清算期间作为一个纳税年度」为羁束义务；以企业依法清算为失败关闭门控；清算期间起止由外部核定，不与中间开业、终止经营活动的实际经营期规则混同，也不硬编码天数。"
     externalFacts := ["企业依法清算", "应当以清算期间作为一个纳税年度"] },
   fun enterpriseLawfullyLiquidates liquidationPeriodAsOneTaxYear => if enterpriseLawfullyLiquidates = .established then liquidationPeriodAsOneTaxYear else .undetermined⟩

theorem art38_designated_withholding_agent_states :
    art38DesignatedWithholdingAgent.expected .established .established = .established ∧
    art38DesignatedWithholdingAgent.expected .established .negated = .negated ∧
    art38DesignatedWithholdingAgent.expected .established .undetermined = .undetermined := by decide

theorem art38_designated_withholding_agent_established_iff (nonResidentEngineeringOrServiceIncomeInChina : FactStatus) (taxAuthorityDesignatesPayerAsWithholdingAgent : FactStatus) :
    art38DesignatedWithholdingAgent.expected nonResidentEngineeringOrServiceIncomeInChina taxAuthorityDesignatesPayerAsWithholdingAgent = .established ↔ (nonResidentEngineeringOrServiceIncomeInChina = .established ∧ taxAuthorityDesignatesPayerAsWithholdingAgent = .established) := by
  cases nonResidentEngineeringOrServiceIncomeInChina <;> cases taxAuthorityDesignatesPayerAsWithholdingAgent <;> decide

theorem art38_designated_withholding_agent_negated_iff (nonResidentEngineeringOrServiceIncomeInChina : FactStatus) (taxAuthorityDesignatesPayerAsWithholdingAgent : FactStatus) :
    art38DesignatedWithholdingAgent.expected nonResidentEngineeringOrServiceIncomeInChina taxAuthorityDesignatesPayerAsWithholdingAgent = .negated ↔ (nonResidentEngineeringOrServiceIncomeInChina = .established ∧ taxAuthorityDesignatesPayerAsWithholdingAgent = .negated) := by
  cases nonResidentEngineeringOrServiceIncomeInChina <;> cases taxAuthorityDesignatesPayerAsWithholdingAgent <;> decide

theorem art38_designated_withholding_agent_gate_undetermined_witness :
    art38DesignatedWithholdingAgent.expected .undetermined .established = .undetermined := by decide

theorem art38_designated_withholding_agent_provision_article : art38DesignatedWithholdingAgent.provision.article = .ordinary 38 := by decide

theorem art39_taxpayer_payment_at_place_where_income_arises_states :
    art39TaxpayerPaymentAtPlaceWhereIncomeArises.expected .established .established .established .established = .established ∧
    art39TaxpayerPaymentAtPlaceWhereIncomeArises.expected .established .established .established .negated = .negated ∧
    art39TaxpayerPaymentAtPlaceWhereIncomeArises.expected .established .established .established .undetermined = .undetermined := by decide

theorem art39_taxpayer_payment_at_place_where_income_arises_established_iff (withholdingDutyUnderArticle37Or38 : FactStatus) (withholdingAgentFailedToWithhold : FactStatus) (withholdingAgentUnableToPerform : FactStatus) (taxpayerPaysAtPlaceWhereIncomeArises : FactStatus) :
    art39TaxpayerPaymentAtPlaceWhereIncomeArises.expected withholdingDutyUnderArticle37Or38 withholdingAgentFailedToWithhold withholdingAgentUnableToPerform taxpayerPaysAtPlaceWhereIncomeArises = .established ↔ ((withholdingDutyUnderArticle37Or38 = .established ∧ (withholdingAgentFailedToWithhold = .established ∨ withholdingAgentUnableToPerform = .established)) ∧ taxpayerPaysAtPlaceWhereIncomeArises = .established) := by
  cases withholdingDutyUnderArticle37Or38 <;> cases withholdingAgentFailedToWithhold <;> cases withholdingAgentUnableToPerform <;> cases taxpayerPaysAtPlaceWhereIncomeArises <;> decide

theorem art39_taxpayer_payment_at_place_where_income_arises_gate_undetermined_witness :
    art39TaxpayerPaymentAtPlaceWhereIncomeArises.expected .established .undetermined .established .established = .established ∧
    art39TaxpayerPaymentAtPlaceWhereIncomeArises.expected .established .established .undetermined .established = .established ∧
    art39TaxpayerPaymentAtPlaceWhereIncomeArises.expected .undetermined .established .established .established = .undetermined ∧
    art39TaxpayerPaymentAtPlaceWhereIncomeArises.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art39_taxpayer_payment_at_place_where_income_arises_provision_article : art39TaxpayerPaymentAtPlaceWhereIncomeArises.provision.article = .ordinary 39 := by decide

theorem art40_seven_day_treasury_remittance_and_return_states :
    (art40SevenDayTreasuryRemittanceAndReturn.expected .established .established .established).1 = .established ∧ (art40SevenDayTreasuryRemittanceAndReturn.expected .established .established .established).2 = .established ∧
    (art40SevenDayTreasuryRemittanceAndReturn.expected .established .negated .established).1 = .negated ∧ (art40SevenDayTreasuryRemittanceAndReturn.expected .established .negated .established).2 = .established ∧
    (art40SevenDayTreasuryRemittanceAndReturn.expected .established .undetermined .established).1 = .undetermined ∧ (art40SevenDayTreasuryRemittanceAndReturn.expected .established .undetermined .established).2 = .established ∧
    (art40SevenDayTreasuryRemittanceAndReturn.expected .established .established .undetermined).1 = .established ∧ (art40SevenDayTreasuryRemittanceAndReturn.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art40_seven_day_treasury_remittance_and_return_components_distinct :
    (art40SevenDayTreasuryRemittanceAndReturn.expected .established .established .negated).1 = .established ∧ (art40SevenDayTreasuryRemittanceAndReturn.expected .established .established .negated).2 = .negated := by decide

theorem art40_seven_day_treasury_remittance_and_return_gate_undetermined_witness :
    (art40SevenDayTreasuryRemittanceAndReturn.expected .undetermined .established .established).1 = .undetermined ∧ (art40SevenDayTreasuryRemittanceAndReturn.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art40_seven_day_treasury_remittance_and_return_provision_article : art40SevenDayTreasuryRemittanceAndReturn.provision.article = .ordinary 40 := by decide

theorem art41_arm_length_adjustment_power_states :
    art41ArmLengthAdjustmentPower.expected .established .established .established .established = .established ∧
    art41ArmLengthAdjustmentPower.expected .established .established .established .negated = .negated ∧
    art41ArmLengthAdjustmentPower.expected .established .established .established .undetermined = .undetermined := by decide

theorem art41_arm_length_adjustment_power_established_iff (relatedPartyTransactions : FactStatus) (nonArmsLengthPrinciple : FactStatus) (reducedTaxableRevenueOrIncome : FactStatus) (authorityAdjustsByReasonableMethod : FactStatus) :
    art41ArmLengthAdjustmentPower.expected relatedPartyTransactions nonArmsLengthPrinciple reducedTaxableRevenueOrIncome authorityAdjustsByReasonableMethod = .established ↔ (((relatedPartyTransactions = .established ∧ nonArmsLengthPrinciple = .established) ∧ reducedTaxableRevenueOrIncome = .established) ∧ authorityAdjustsByReasonableMethod = .established) := by
  cases relatedPartyTransactions <;> cases nonArmsLengthPrinciple <;> cases reducedTaxableRevenueOrIncome <;> cases authorityAdjustsByReasonableMethod <;> decide

theorem art41_arm_length_adjustment_power_gate_undetermined_witness :
    art41ArmLengthAdjustmentPower.expected .established .undetermined .established .established = .undetermined ∧
    art41ArmLengthAdjustmentPower.expected .established .established .undetermined .established = .undetermined ∧
    art41ArmLengthAdjustmentPower.expected .undetermined .established .established .established = .undetermined ∧
    art41ArmLengthAdjustmentPower.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art41_arm_length_adjustment_power_provision_article : art41ArmLengthAdjustmentPower.provision.article = .ordinary 41 := by decide

theorem art41_cost_allocation_under_arms_length_principle_states :
    art41CostAllocationUnderArmsLengthPrinciple.expected .established .established .established = .established ∧
    art41CostAllocationUnderArmsLengthPrinciple.expected .established .established .negated = .negated ∧
    art41CostAllocationUnderArmsLengthPrinciple.expected .established .established .undetermined = .undetermined := by decide

theorem art41_cost_allocation_under_arms_length_principle_established_iff (jointDevelopmentOrAcquisitionOfIntangibles : FactStatus) (jointProvisionOrReceiptOfServicesCosts : FactStatus) (costAllocationUnderArmsLengthPrinciple : FactStatus) :
    art41CostAllocationUnderArmsLengthPrinciple.expected jointDevelopmentOrAcquisitionOfIntangibles jointProvisionOrReceiptOfServicesCosts costAllocationUnderArmsLengthPrinciple = .established ↔ ((jointDevelopmentOrAcquisitionOfIntangibles = .established ∨ jointProvisionOrReceiptOfServicesCosts = .established) ∧ costAllocationUnderArmsLengthPrinciple = .established) := by
  cases jointDevelopmentOrAcquisitionOfIntangibles <;> cases jointProvisionOrReceiptOfServicesCosts <;> cases costAllocationUnderArmsLengthPrinciple <;> decide

theorem art41_cost_allocation_under_arms_length_principle_negated_iff (jointDevelopmentOrAcquisitionOfIntangibles : FactStatus) (jointProvisionOrReceiptOfServicesCosts : FactStatus) (costAllocationUnderArmsLengthPrinciple : FactStatus) :
    art41CostAllocationUnderArmsLengthPrinciple.expected jointDevelopmentOrAcquisitionOfIntangibles jointProvisionOrReceiptOfServicesCosts costAllocationUnderArmsLengthPrinciple = .negated ↔ ((jointDevelopmentOrAcquisitionOfIntangibles = .established ∨ jointProvisionOrReceiptOfServicesCosts = .established) ∧ costAllocationUnderArmsLengthPrinciple = .negated) := by
  cases jointDevelopmentOrAcquisitionOfIntangibles <;> cases jointProvisionOrReceiptOfServicesCosts <;> cases costAllocationUnderArmsLengthPrinciple <;> decide

theorem art41_cost_allocation_under_arms_length_principle_gate_undetermined_witness :
    art41CostAllocationUnderArmsLengthPrinciple.expected .undetermined .established .established = .established ∧
    art41CostAllocationUnderArmsLengthPrinciple.expected .established .undetermined .established = .established ∧
    art41CostAllocationUnderArmsLengthPrinciple.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art41_cost_allocation_under_arms_length_principle_provision_article : art41CostAllocationUnderArmsLengthPrinciple.provision.article = .ordinary 41 := by decide

theorem art42_advance_pricing_arrangement_states :
    (art42AdvancePricingArrangement.expected .established .established .established .established).1 = .established ∧ (art42AdvancePricingArrangement.expected .established .established .established .established).2 = .established ∧
    (art42AdvancePricingArrangement.expected .established .negated .established .established).1 = .negated ∧ (art42AdvancePricingArrangement.expected .established .negated .established .established).2 = .established ∧
    (art42AdvancePricingArrangement.expected .established .undetermined .established .established).1 = .undetermined ∧ (art42AdvancePricingArrangement.expected .established .undetermined .established .established).2 = .established ∧
    (art42AdvancePricingArrangement.expected .established .established .established .undetermined).1 = .established ∧ (art42AdvancePricingArrangement.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art42_advance_pricing_arrangement_components_distinct :
    (art42AdvancePricingArrangement.expected .established .established .established .negated).1 = .established ∧ (art42AdvancePricingArrangement.expected .established .established .established .negated).2 = .negated := by decide

theorem art42_advance_pricing_arrangement_gate_undetermined_witness :
    (art42AdvancePricingArrangement.expected .established .established .undetermined .established).1 = .established ∧ (art42AdvancePricingArrangement.expected .established .established .undetermined .established).2 = .undetermined := by decide

theorem art42_advance_pricing_arrangement_provision_article : art42AdvancePricingArrangement.provision.article = .ordinary 42 := by decide

theorem art43_annual_related_party_transaction_report_states :
    art43AnnualRelatedPartyTransactionReport.expected .established .established .established = .established ∧
    art43AnnualRelatedPartyTransactionReport.expected .established .established .negated = .negated ∧
    art43AnnualRelatedPartyTransactionReport.expected .established .established .undetermined = .undetermined := by decide

theorem art43_annual_related_party_transaction_report_established_iff (filesAnnualEnterpriseIncomeTaxReturn : FactStatus) (relatedPartyTransactionsExist : FactStatus) (attachesAnnualRelatedPartyTransactionReport : FactStatus) :
    art43AnnualRelatedPartyTransactionReport.expected filesAnnualEnterpriseIncomeTaxReturn relatedPartyTransactionsExist attachesAnnualRelatedPartyTransactionReport = .established ↔ ((filesAnnualEnterpriseIncomeTaxReturn = .established ∧ relatedPartyTransactionsExist = .established) ∧ attachesAnnualRelatedPartyTransactionReport = .established) := by
  cases filesAnnualEnterpriseIncomeTaxReturn <;> cases relatedPartyTransactionsExist <;> cases attachesAnnualRelatedPartyTransactionReport <;> decide

theorem art43_annual_related_party_transaction_report_negated_iff (filesAnnualEnterpriseIncomeTaxReturn : FactStatus) (relatedPartyTransactionsExist : FactStatus) (attachesAnnualRelatedPartyTransactionReport : FactStatus) :
    art43AnnualRelatedPartyTransactionReport.expected filesAnnualEnterpriseIncomeTaxReturn relatedPartyTransactionsExist attachesAnnualRelatedPartyTransactionReport = .negated ↔ ((filesAnnualEnterpriseIncomeTaxReturn = .established ∧ relatedPartyTransactionsExist = .established) ∧ attachesAnnualRelatedPartyTransactionReport = .negated) := by
  cases filesAnnualEnterpriseIncomeTaxReturn <;> cases relatedPartyTransactionsExist <;> cases attachesAnnualRelatedPartyTransactionReport <;> decide

theorem art43_annual_related_party_transaction_report_gate_undetermined_witness :
    art43AnnualRelatedPartyTransactionReport.expected .undetermined .established .established = .undetermined ∧
    art43AnnualRelatedPartyTransactionReport.expected .established .undetermined .established = .undetermined ∧
    art43AnnualRelatedPartyTransactionReport.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art43_annual_related_party_transaction_report_provision_article : art43AnnualRelatedPartyTransactionReport.provision.article = .ordinary 43 := by decide

theorem art43_provision_of_relevant_materials_during_investigation_states :
    art43ProvisionOfRelevantMaterialsDuringInvestigation.expected .established .established .established = .established ∧
    art43ProvisionOfRelevantMaterialsDuringInvestigation.expected .established .established .negated = .negated ∧
    art43ProvisionOfRelevantMaterialsDuringInvestigation.expected .established .established .undetermined = .undetermined := by decide

theorem art43_provision_of_relevant_materials_during_investigation_established_iff (relatedPartyBusinessInvestigation : FactStatus) (enterpriseRelatedPartiesAndOtherConcernedEnterprises : FactStatus) (providesRelevantMaterialsAsRequired : FactStatus) :
    art43ProvisionOfRelevantMaterialsDuringInvestigation.expected relatedPartyBusinessInvestigation enterpriseRelatedPartiesAndOtherConcernedEnterprises providesRelevantMaterialsAsRequired = .established ↔ ((relatedPartyBusinessInvestigation = .established ∧ enterpriseRelatedPartiesAndOtherConcernedEnterprises = .established) ∧ providesRelevantMaterialsAsRequired = .established) := by
  cases relatedPartyBusinessInvestigation <;> cases enterpriseRelatedPartiesAndOtherConcernedEnterprises <;> cases providesRelevantMaterialsAsRequired <;> decide

theorem art43_provision_of_relevant_materials_during_investigation_negated_iff (relatedPartyBusinessInvestigation : FactStatus) (enterpriseRelatedPartiesAndOtherConcernedEnterprises : FactStatus) (providesRelevantMaterialsAsRequired : FactStatus) :
    art43ProvisionOfRelevantMaterialsDuringInvestigation.expected relatedPartyBusinessInvestigation enterpriseRelatedPartiesAndOtherConcernedEnterprises providesRelevantMaterialsAsRequired = .negated ↔ ((relatedPartyBusinessInvestigation = .established ∧ enterpriseRelatedPartiesAndOtherConcernedEnterprises = .established) ∧ providesRelevantMaterialsAsRequired = .negated) := by
  cases relatedPartyBusinessInvestigation <;> cases enterpriseRelatedPartiesAndOtherConcernedEnterprises <;> cases providesRelevantMaterialsAsRequired <;> decide

theorem art43_provision_of_relevant_materials_during_investigation_gate_undetermined_witness :
    art43ProvisionOfRelevantMaterialsDuringInvestigation.expected .established .undetermined .established = .undetermined ∧
    art43ProvisionOfRelevantMaterialsDuringInvestigation.expected .undetermined .established .established = .undetermined ∧
    art43ProvisionOfRelevantMaterialsDuringInvestigation.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art43_provision_of_relevant_materials_during_investigation_provision_article : art43ProvisionOfRelevantMaterialsDuringInvestigation.provision.article = .ordinary 43 := by decide

theorem art44_lawful_assessment_of_taxable_income_states :
    art44LawfulAssessmentOfTaxableIncome.expected .established .established .established .established = .established ∧
    art44LawfulAssessmentOfTaxableIncome.expected .established .established .established .negated = .negated ∧
    art44LawfulAssessmentOfTaxableIncome.expected .established .established .established .undetermined = .undetermined := by decide

theorem art44_lawful_assessment_of_taxable_income_established_iff (noRelatedPartyBusinessMaterials : FactStatus) (falseOrIncompleteMaterials : FactStatus) (failureToTrulyReflectRelatedPartyTransactions : FactStatus) (authorityLawfullyAssessesTaxableIncome : FactStatus) :
    art44LawfulAssessmentOfTaxableIncome.expected noRelatedPartyBusinessMaterials falseOrIncompleteMaterials failureToTrulyReflectRelatedPartyTransactions authorityLawfullyAssessesTaxableIncome = .established ↔ (((noRelatedPartyBusinessMaterials = .established ∨ falseOrIncompleteMaterials = .established) ∧ failureToTrulyReflectRelatedPartyTransactions = .established) ∧ authorityLawfullyAssessesTaxableIncome = .established) := by
  cases noRelatedPartyBusinessMaterials <;> cases falseOrIncompleteMaterials <;> cases failureToTrulyReflectRelatedPartyTransactions <;> cases authorityLawfullyAssessesTaxableIncome <;> decide

theorem art44_lawful_assessment_of_taxable_income_gate_undetermined_witness :
    art44LawfulAssessmentOfTaxableIncome.expected .established .established .undetermined .established = .undetermined ∧
    art44LawfulAssessmentOfTaxableIncome.expected .established .undetermined .established .established = .established ∧
    art44LawfulAssessmentOfTaxableIncome.expected .undetermined .established .established .established = .established ∧
    art44LawfulAssessmentOfTaxableIncome.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art44_lawful_assessment_of_taxable_income_provision_article : art44LawfulAssessmentOfTaxableIncome.provision.article = .ordinary 44 := by decide

theorem art45_controlled_foreign_company_attributable_income_states :
    art45ControlledForeignCompanyAttributableIncome.expected .established .established .established .established = .established ∧
    art45ControlledForeignCompanyAttributableIncome.expected .established .established .established .negated = .negated ∧
    art45ControlledForeignCompanyAttributableIncome.expected .established .established .established .undetermined = .undetermined := by decide

theorem art45_controlled_foreign_company_attributable_income_established_iff (controlledByResidentEnterpriseOrResidentAndChineseResident : FactStatus) (establishedInLowEffectiveTaxJurisdiction : FactStatus) (noOrReducedProfitDistributionNotForReasonableBusinessNeed : FactStatus) (attributableProfitIncludedInCurrentIncome : FactStatus) :
    art45ControlledForeignCompanyAttributableIncome.expected controlledByResidentEnterpriseOrResidentAndChineseResident establishedInLowEffectiveTaxJurisdiction noOrReducedProfitDistributionNotForReasonableBusinessNeed attributableProfitIncludedInCurrentIncome = .established ↔ (((controlledByResidentEnterpriseOrResidentAndChineseResident = .established ∧ establishedInLowEffectiveTaxJurisdiction = .established) ∧ noOrReducedProfitDistributionNotForReasonableBusinessNeed = .established) ∧ attributableProfitIncludedInCurrentIncome = .established) := by
  cases controlledByResidentEnterpriseOrResidentAndChineseResident <;> cases establishedInLowEffectiveTaxJurisdiction <;> cases noOrReducedProfitDistributionNotForReasonableBusinessNeed <;> cases attributableProfitIncludedInCurrentIncome <;> decide

theorem art45_controlled_foreign_company_attributable_income_gate_undetermined_witness :
    art45ControlledForeignCompanyAttributableIncome.expected .undetermined .established .established .established = .undetermined ∧
    art45ControlledForeignCompanyAttributableIncome.expected .established .undetermined .established .established = .undetermined ∧
    art45ControlledForeignCompanyAttributableIncome.expected .established .established .undetermined .established = .undetermined ∧
    art45ControlledForeignCompanyAttributableIncome.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art45_controlled_foreign_company_attributable_income_provision_article : art45ControlledForeignCompanyAttributableIncome.provision.article = .ordinary 45 := by decide

theorem art46_thin_capitalisation_interest_deduction_bar_states :
    art46ThinCapitalisationInterestDeductionBar.expected .established .established .established = .established ∧
    art46ThinCapitalisationInterestDeductionBar.expected .established .established .negated = .negated ∧
    art46ThinCapitalisationInterestDeductionBar.expected .established .established .undetermined = .undetermined := by decide

theorem art46_thin_capitalisation_interest_deduction_bar_established_iff (relatedPartyDebtToEquityRatioExceedsPrescribedStandard : FactStatus) (interestExpenseIncurred : FactStatus) (barOnDeductingInterestExpenseWhenComputingTaxableIncome : FactStatus) :
    art46ThinCapitalisationInterestDeductionBar.expected relatedPartyDebtToEquityRatioExceedsPrescribedStandard interestExpenseIncurred barOnDeductingInterestExpenseWhenComputingTaxableIncome = .established ↔ ((relatedPartyDebtToEquityRatioExceedsPrescribedStandard = .established ∧ interestExpenseIncurred = .established) ∧ barOnDeductingInterestExpenseWhenComputingTaxableIncome = .established) := by
  cases relatedPartyDebtToEquityRatioExceedsPrescribedStandard <;> cases interestExpenseIncurred <;> cases barOnDeductingInterestExpenseWhenComputingTaxableIncome <;> decide

theorem art46_thin_capitalisation_interest_deduction_bar_negated_iff (relatedPartyDebtToEquityRatioExceedsPrescribedStandard : FactStatus) (interestExpenseIncurred : FactStatus) (barOnDeductingInterestExpenseWhenComputingTaxableIncome : FactStatus) :
    art46ThinCapitalisationInterestDeductionBar.expected relatedPartyDebtToEquityRatioExceedsPrescribedStandard interestExpenseIncurred barOnDeductingInterestExpenseWhenComputingTaxableIncome = .negated ↔ ((relatedPartyDebtToEquityRatioExceedsPrescribedStandard = .established ∧ interestExpenseIncurred = .established) ∧ barOnDeductingInterestExpenseWhenComputingTaxableIncome = .negated) := by
  cases relatedPartyDebtToEquityRatioExceedsPrescribedStandard <;> cases interestExpenseIncurred <;> cases barOnDeductingInterestExpenseWhenComputingTaxableIncome <;> decide

theorem art46_thin_capitalisation_interest_deduction_bar_gate_undetermined_witness :
    art46ThinCapitalisationInterestDeductionBar.expected .established .undetermined .established = .undetermined ∧
    art46ThinCapitalisationInterestDeductionBar.expected .undetermined .established .established = .undetermined ∧
    art46ThinCapitalisationInterestDeductionBar.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art46_thin_capitalisation_interest_deduction_bar_provision_article : art46ThinCapitalisationInterestDeductionBar.provision.article = .ordinary 46 := by decide

theorem art47_general_anti_avoidance_adjustment_power_states :
    art47GeneralAntiAvoidanceAdjustmentPower.expected .established .established .established = .established ∧
    art47GeneralAntiAvoidanceAdjustmentPower.expected .established .established .negated = .negated ∧
    art47GeneralAntiAvoidanceAdjustmentPower.expected .established .established .undetermined = .undetermined := by decide

theorem art47_general_anti_avoidance_adjustment_power_established_iff (arrangementWithoutReasonableCommercialPurpose : FactStatus) (reducedTaxableRevenueOrIncome : FactStatus) (authorityAdjustsByReasonableMethod : FactStatus) :
    art47GeneralAntiAvoidanceAdjustmentPower.expected arrangementWithoutReasonableCommercialPurpose reducedTaxableRevenueOrIncome authorityAdjustsByReasonableMethod = .established ↔ ((arrangementWithoutReasonableCommercialPurpose = .established ∧ reducedTaxableRevenueOrIncome = .established) ∧ authorityAdjustsByReasonableMethod = .established) := by
  cases arrangementWithoutReasonableCommercialPurpose <;> cases reducedTaxableRevenueOrIncome <;> cases authorityAdjustsByReasonableMethod <;> decide

theorem art47_general_anti_avoidance_adjustment_power_negated_iff (arrangementWithoutReasonableCommercialPurpose : FactStatus) (reducedTaxableRevenueOrIncome : FactStatus) (authorityAdjustsByReasonableMethod : FactStatus) :
    art47GeneralAntiAvoidanceAdjustmentPower.expected arrangementWithoutReasonableCommercialPurpose reducedTaxableRevenueOrIncome authorityAdjustsByReasonableMethod = .negated ↔ ((arrangementWithoutReasonableCommercialPurpose = .established ∧ reducedTaxableRevenueOrIncome = .established) ∧ authorityAdjustsByReasonableMethod = .negated) := by
  cases arrangementWithoutReasonableCommercialPurpose <;> cases reducedTaxableRevenueOrIncome <;> cases authorityAdjustsByReasonableMethod <;> decide

theorem art47_general_anti_avoidance_adjustment_power_gate_undetermined_witness :
    art47GeneralAntiAvoidanceAdjustmentPower.expected .undetermined .established .established = .undetermined ∧
    art47GeneralAntiAvoidanceAdjustmentPower.expected .established .undetermined .established = .undetermined ∧
    art47GeneralAntiAvoidanceAdjustmentPower.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art47_general_anti_avoidance_adjustment_power_provision_article : art47GeneralAntiAvoidanceAdjustmentPower.provision.article = .ordinary 47 := by decide

theorem art48_supplementary_tax_and_interest_states :
    (art48SupplementaryTaxAndInterest.expected .established .established .established .established).1 = .established ∧ (art48SupplementaryTaxAndInterest.expected .established .established .established .established).2 = .established ∧
    (art48SupplementaryTaxAndInterest.expected .established .established .negated .established).1 = .negated ∧ (art48SupplementaryTaxAndInterest.expected .established .established .negated .established).2 = .established ∧
    (art48SupplementaryTaxAndInterest.expected .established .established .undetermined .established).1 = .undetermined ∧ (art48SupplementaryTaxAndInterest.expected .established .established .undetermined .established).2 = .established ∧
    (art48SupplementaryTaxAndInterest.expected .established .established .established .undetermined).1 = .established ∧ (art48SupplementaryTaxAndInterest.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art48_supplementary_tax_and_interest_components_distinct :
    (art48SupplementaryTaxAndInterest.expected .established .established .established .negated).1 = .established ∧ (art48SupplementaryTaxAndInterest.expected .established .established .established .negated).2 = .negated := by decide

theorem art48_supplementary_tax_and_interest_gate_undetermined_witness :
    (art48SupplementaryTaxAndInterest.expected .established .undetermined .established .established).1 = .undetermined ∧ (art48SupplementaryTaxAndInterest.expected .established .undetermined .established .established).2 = .undetermined ∧
    (art48SupplementaryTaxAndInterest.expected .undetermined .established .established .established).1 = .undetermined ∧ (art48SupplementaryTaxAndInterest.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art48SupplementaryTaxAndInterest.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art48SupplementaryTaxAndInterest.expected .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art48_supplementary_tax_and_interest_provision_article : art48SupplementaryTaxAndInterest.provision.article = .ordinary 48 := by decide

theorem art49_collection_administration_referral_states :
    art49CollectionAdministrationReferral.expected .established .established = .established ∧
    art49CollectionAdministrationReferral.expected .established .negated = .negated ∧
    art49CollectionAdministrationReferral.expected .established .undetermined = .undetermined := by decide

theorem art49_collection_administration_referral_established_iff (mattersBeyondThisLawProvisions : FactStatus) (collectionAdministrationUnderTaxCollectionAdministrationLaw : FactStatus) :
    art49CollectionAdministrationReferral.expected mattersBeyondThisLawProvisions collectionAdministrationUnderTaxCollectionAdministrationLaw = .established ↔ (mattersBeyondThisLawProvisions = .established ∧ collectionAdministrationUnderTaxCollectionAdministrationLaw = .established) := by
  cases mattersBeyondThisLawProvisions <;> cases collectionAdministrationUnderTaxCollectionAdministrationLaw <;> decide

theorem art49_collection_administration_referral_negated_iff (mattersBeyondThisLawProvisions : FactStatus) (collectionAdministrationUnderTaxCollectionAdministrationLaw : FactStatus) :
    art49CollectionAdministrationReferral.expected mattersBeyondThisLawProvisions collectionAdministrationUnderTaxCollectionAdministrationLaw = .negated ↔ (mattersBeyondThisLawProvisions = .established ∧ collectionAdministrationUnderTaxCollectionAdministrationLaw = .negated) := by
  cases mattersBeyondThisLawProvisions <;> cases collectionAdministrationUnderTaxCollectionAdministrationLaw <;> decide

theorem art49_collection_administration_referral_gate_undetermined_witness :
    art49CollectionAdministrationReferral.expected .undetermined .established = .undetermined := by decide

theorem art49_collection_administration_referral_provision_article : art49CollectionAdministrationReferral.provision.article = .ordinary 49 := by decide

theorem art50_resident_enterprise_place_of_tax_payment_states :
    (art50ResidentEnterprisePlaceOfTaxPayment.expected .established .established .established .established).1 = .established ∧ (art50ResidentEnterprisePlaceOfTaxPayment.expected .established .established .established .established).2 = .established ∧
    (art50ResidentEnterprisePlaceOfTaxPayment.expected .established .negated .established .established).1 = .negated ∧ (art50ResidentEnterprisePlaceOfTaxPayment.expected .established .negated .established .established).2 = .established ∧
    (art50ResidentEnterprisePlaceOfTaxPayment.expected .established .undetermined .established .established).1 = .undetermined ∧ (art50ResidentEnterprisePlaceOfTaxPayment.expected .established .undetermined .established .established).2 = .established ∧
    (art50ResidentEnterprisePlaceOfTaxPayment.expected .established .established .established .undetermined).1 = .established ∧ (art50ResidentEnterprisePlaceOfTaxPayment.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art50_resident_enterprise_place_of_tax_payment_components_distinct :
    (art50ResidentEnterprisePlaceOfTaxPayment.expected .established .established .established .negated).1 = .established ∧ (art50ResidentEnterprisePlaceOfTaxPayment.expected .established .established .established .negated).2 = .negated := by decide

theorem art50_resident_enterprise_place_of_tax_payment_gate_undetermined_witness :
    (art50ResidentEnterprisePlaceOfTaxPayment.expected .undetermined .established .established .established).1 = .undetermined ∧ (art50ResidentEnterprisePlaceOfTaxPayment.expected .undetermined .established .established .established).2 = .established ∧
    (art50ResidentEnterprisePlaceOfTaxPayment.expected .established .established .undetermined .established).1 = .established ∧ (art50ResidentEnterprisePlaceOfTaxPayment.expected .established .established .undetermined .established).2 = .undetermined := by decide

theorem art50_resident_enterprise_place_of_tax_payment_provision_article : art50ResidentEnterprisePlaceOfTaxPayment.provision.article = .ordinary 50 := by decide

theorem art50_aggregate_calculation_for_unincorporated_business_units_states :
    art50AggregateCalculationForUnincorporatedBusinessUnits.expected .established .established = .established ∧
    art50AggregateCalculationForUnincorporatedBusinessUnits.expected .established .negated = .negated ∧
    art50AggregateCalculationForUnincorporatedBusinessUnits.expected .established .undetermined = .undetermined := by decide

theorem art50_aggregate_calculation_for_unincorporated_business_units_established_iff (residentEnterpriseEstablishesUnincorporatedBusinessUnitsInChina : FactStatus) (aggregateCalculationAndPaymentOfEnterpriseIncomeTax : FactStatus) :
    art50AggregateCalculationForUnincorporatedBusinessUnits.expected residentEnterpriseEstablishesUnincorporatedBusinessUnitsInChina aggregateCalculationAndPaymentOfEnterpriseIncomeTax = .established ↔ (residentEnterpriseEstablishesUnincorporatedBusinessUnitsInChina = .established ∧ aggregateCalculationAndPaymentOfEnterpriseIncomeTax = .established) := by
  cases residentEnterpriseEstablishesUnincorporatedBusinessUnitsInChina <;> cases aggregateCalculationAndPaymentOfEnterpriseIncomeTax <;> decide

theorem art50_aggregate_calculation_for_unincorporated_business_units_negated_iff (residentEnterpriseEstablishesUnincorporatedBusinessUnitsInChina : FactStatus) (aggregateCalculationAndPaymentOfEnterpriseIncomeTax : FactStatus) :
    art50AggregateCalculationForUnincorporatedBusinessUnits.expected residentEnterpriseEstablishesUnincorporatedBusinessUnitsInChina aggregateCalculationAndPaymentOfEnterpriseIncomeTax = .negated ↔ (residentEnterpriseEstablishesUnincorporatedBusinessUnitsInChina = .established ∧ aggregateCalculationAndPaymentOfEnterpriseIncomeTax = .negated) := by
  cases residentEnterpriseEstablishesUnincorporatedBusinessUnitsInChina <;> cases aggregateCalculationAndPaymentOfEnterpriseIncomeTax <;> decide

theorem art50_aggregate_calculation_for_unincorporated_business_units_gate_undetermined_witness :
    art50AggregateCalculationForUnincorporatedBusinessUnits.expected .undetermined .established = .undetermined := by decide

theorem art50_aggregate_calculation_for_unincorporated_business_units_provision_article : art50AggregateCalculationForUnincorporatedBusinessUnits.provision.article = .ordinary 50 := by decide

theorem art51_non_resident_establishment_place_and_optional_aggregation_states :
    (art51NonResidentEstablishmentPlaceAndOptionalAggregation.expected .established .established .established .established).1 = .established ∧ (art51NonResidentEstablishmentPlaceAndOptionalAggregation.expected .established .established .established .established).2 = .established ∧
    (art51NonResidentEstablishmentPlaceAndOptionalAggregation.expected .established .negated .established .established).1 = .negated ∧ (art51NonResidentEstablishmentPlaceAndOptionalAggregation.expected .established .negated .established .established).2 = .established ∧
    (art51NonResidentEstablishmentPlaceAndOptionalAggregation.expected .established .undetermined .established .established).1 = .undetermined ∧ (art51NonResidentEstablishmentPlaceAndOptionalAggregation.expected .established .undetermined .established .established).2 = .established ∧
    (art51NonResidentEstablishmentPlaceAndOptionalAggregation.expected .established .established .established .undetermined).1 = .established ∧ (art51NonResidentEstablishmentPlaceAndOptionalAggregation.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art51_non_resident_establishment_place_and_optional_aggregation_components_distinct :
    (art51NonResidentEstablishmentPlaceAndOptionalAggregation.expected .established .established .established .negated).1 = .established ∧ (art51NonResidentEstablishmentPlaceAndOptionalAggregation.expected .established .established .established .negated).2 = .negated := by decide

theorem art51_non_resident_establishment_place_and_optional_aggregation_gate_undetermined_witness :
    (art51NonResidentEstablishmentPlaceAndOptionalAggregation.expected .undetermined .established .established .established).1 = .undetermined ∧ (art51NonResidentEstablishmentPlaceAndOptionalAggregation.expected .undetermined .established .established .established).2 = .established ∧
    (art51NonResidentEstablishmentPlaceAndOptionalAggregation.expected .established .established .undetermined .established).1 = .established ∧ (art51NonResidentEstablishmentPlaceAndOptionalAggregation.expected .established .established .undetermined .established).2 = .undetermined := by decide

theorem art51_non_resident_establishment_place_and_optional_aggregation_provision_article : art51NonResidentEstablishmentPlaceAndOptionalAggregation.provision.article = .ordinary 51 := by decide

theorem art51_withholding_agent_location_as_place_of_tax_payment_states :
    art51WithholdingAgentLocationAsPlaceOfTaxPayment.expected .established .established = .established ∧
    art51WithholdingAgentLocationAsPlaceOfTaxPayment.expected .established .negated = .negated ∧
    art51WithholdingAgentLocationAsPlaceOfTaxPayment.expected .established .undetermined = .undetermined := by decide

theorem art51_withholding_agent_location_as_place_of_tax_payment_established_iff (incomeUnderArticle3Paragraph3 : FactStatus) (withholdingAgentLocationAsPlaceOfTaxPayment : FactStatus) :
    art51WithholdingAgentLocationAsPlaceOfTaxPayment.expected incomeUnderArticle3Paragraph3 withholdingAgentLocationAsPlaceOfTaxPayment = .established ↔ (incomeUnderArticle3Paragraph3 = .established ∧ withholdingAgentLocationAsPlaceOfTaxPayment = .established) := by
  cases incomeUnderArticle3Paragraph3 <;> cases withholdingAgentLocationAsPlaceOfTaxPayment <;> decide

theorem art51_withholding_agent_location_as_place_of_tax_payment_negated_iff (incomeUnderArticle3Paragraph3 : FactStatus) (withholdingAgentLocationAsPlaceOfTaxPayment : FactStatus) :
    art51WithholdingAgentLocationAsPlaceOfTaxPayment.expected incomeUnderArticle3Paragraph3 withholdingAgentLocationAsPlaceOfTaxPayment = .negated ↔ (incomeUnderArticle3Paragraph3 = .established ∧ withholdingAgentLocationAsPlaceOfTaxPayment = .negated) := by
  cases incomeUnderArticle3Paragraph3 <;> cases withholdingAgentLocationAsPlaceOfTaxPayment <;> decide

theorem art51_withholding_agent_location_as_place_of_tax_payment_gate_undetermined_witness :
    art51WithholdingAgentLocationAsPlaceOfTaxPayment.expected .undetermined .established = .undetermined := by decide

theorem art51_withholding_agent_location_as_place_of_tax_payment_provision_article : art51WithholdingAgentLocationAsPlaceOfTaxPayment.provision.article = .ordinary 51 := by decide

theorem art52_no_consolidated_payment_between_enterprises_states :
    art52NoConsolidatedPaymentBetweenEnterprises.expected .negated .established = .established ∧
    art52NoConsolidatedPaymentBetweenEnterprises.expected .negated .negated = .negated ∧
    art52NoConsolidatedPaymentBetweenEnterprises.expected .established .established = .undetermined ∧
    art52NoConsolidatedPaymentBetweenEnterprises.expected .established .undetermined = .undetermined := by decide

theorem art52_no_consolidated_payment_between_enterprises_established_iff (stateCouncilProvidesOtherwise : FactStatus) (barOnConsolidatedEnterpriseIncomeTaxPaymentBetweenEnterprises : FactStatus) :
    art52NoConsolidatedPaymentBetweenEnterprises.expected stateCouncilProvidesOtherwise barOnConsolidatedEnterpriseIncomeTaxPaymentBetweenEnterprises = .established ↔ (stateCouncilProvidesOtherwise = .negated ∧ barOnConsolidatedEnterpriseIncomeTaxPaymentBetweenEnterprises = .established) := by
  cases stateCouncilProvidesOtherwise <;> cases barOnConsolidatedEnterpriseIncomeTaxPaymentBetweenEnterprises <;> decide

theorem art52_no_consolidated_payment_between_enterprises_negated_iff (stateCouncilProvidesOtherwise : FactStatus) (barOnConsolidatedEnterpriseIncomeTaxPaymentBetweenEnterprises : FactStatus) :
    art52NoConsolidatedPaymentBetweenEnterprises.expected stateCouncilProvidesOtherwise barOnConsolidatedEnterpriseIncomeTaxPaymentBetweenEnterprises = .negated ↔ (stateCouncilProvidesOtherwise = .negated ∧ barOnConsolidatedEnterpriseIncomeTaxPaymentBetweenEnterprises = .negated) := by
  cases stateCouncilProvidesOtherwise <;> cases barOnConsolidatedEnterpriseIncomeTaxPaymentBetweenEnterprises <;> decide

theorem art52_no_consolidated_payment_between_enterprises_gate_undetermined_witness :
    art52NoConsolidatedPaymentBetweenEnterprises.expected .undetermined .established = .undetermined := by decide

theorem art52_no_consolidated_payment_between_enterprises_provision_article : art52NoConsolidatedPaymentBetweenEnterprises.provision.article = .ordinary 52 := by decide

theorem art53_calendar_tax_year_states :
    art53CalendarTaxYear.expected .established .established = .established ∧
    art53CalendarTaxYear.expected .established .negated = .negated ∧
    art53CalendarTaxYear.expected .established .undetermined = .undetermined := by decide

theorem art53_calendar_tax_year_established_iff (enterpriseIncomeTaxComputedByTaxYear : FactStatus) (taxYearRunsFromCalendarJanuary1ToDecember31 : FactStatus) :
    art53CalendarTaxYear.expected enterpriseIncomeTaxComputedByTaxYear taxYearRunsFromCalendarJanuary1ToDecember31 = .established ↔ (enterpriseIncomeTaxComputedByTaxYear = .established ∧ taxYearRunsFromCalendarJanuary1ToDecember31 = .established) := by
  cases enterpriseIncomeTaxComputedByTaxYear <;> cases taxYearRunsFromCalendarJanuary1ToDecember31 <;> decide

theorem art53_calendar_tax_year_negated_iff (enterpriseIncomeTaxComputedByTaxYear : FactStatus) (taxYearRunsFromCalendarJanuary1ToDecember31 : FactStatus) :
    art53CalendarTaxYear.expected enterpriseIncomeTaxComputedByTaxYear taxYearRunsFromCalendarJanuary1ToDecember31 = .negated ↔ (enterpriseIncomeTaxComputedByTaxYear = .established ∧ taxYearRunsFromCalendarJanuary1ToDecember31 = .negated) := by
  cases enterpriseIncomeTaxComputedByTaxYear <;> cases taxYearRunsFromCalendarJanuary1ToDecember31 <;> decide

theorem art53_calendar_tax_year_gate_undetermined_witness :
    art53CalendarTaxYear.expected .undetermined .established = .undetermined := by decide

theorem art53_calendar_tax_year_provision_article : art53CalendarTaxYear.provision.article = .ordinary 53 := by decide

theorem art53_short_actual_operating_period_as_tax_year_states :
    art53ShortActualOperatingPeriodAsTaxYear.expected .established .established .established = .established ∧
    art53ShortActualOperatingPeriodAsTaxYear.expected .established .established .negated = .negated ∧
    art53ShortActualOperatingPeriodAsTaxYear.expected .established .established .undetermined = .undetermined := by decide

theorem art53_short_actual_operating_period_as_tax_year_established_iff (startsOrTerminatesMidTaxYear : FactStatus) (actualOperatingPeriodLessThanTwelveMonths : FactStatus) (actualOperatingPeriodAsOneTaxYear : FactStatus) :
    art53ShortActualOperatingPeriodAsTaxYear.expected startsOrTerminatesMidTaxYear actualOperatingPeriodLessThanTwelveMonths actualOperatingPeriodAsOneTaxYear = .established ↔ ((startsOrTerminatesMidTaxYear = .established ∧ actualOperatingPeriodLessThanTwelveMonths = .established) ∧ actualOperatingPeriodAsOneTaxYear = .established) := by
  cases startsOrTerminatesMidTaxYear <;> cases actualOperatingPeriodLessThanTwelveMonths <;> cases actualOperatingPeriodAsOneTaxYear <;> decide

theorem art53_short_actual_operating_period_as_tax_year_negated_iff (startsOrTerminatesMidTaxYear : FactStatus) (actualOperatingPeriodLessThanTwelveMonths : FactStatus) (actualOperatingPeriodAsOneTaxYear : FactStatus) :
    art53ShortActualOperatingPeriodAsTaxYear.expected startsOrTerminatesMidTaxYear actualOperatingPeriodLessThanTwelveMonths actualOperatingPeriodAsOneTaxYear = .negated ↔ ((startsOrTerminatesMidTaxYear = .established ∧ actualOperatingPeriodLessThanTwelveMonths = .established) ∧ actualOperatingPeriodAsOneTaxYear = .negated) := by
  cases startsOrTerminatesMidTaxYear <;> cases actualOperatingPeriodLessThanTwelveMonths <;> cases actualOperatingPeriodAsOneTaxYear <;> decide

theorem art53_short_actual_operating_period_as_tax_year_gate_undetermined_witness :
    art53ShortActualOperatingPeriodAsTaxYear.expected .established .undetermined .established = .undetermined ∧
    art53ShortActualOperatingPeriodAsTaxYear.expected .undetermined .established .established = .undetermined ∧
    art53ShortActualOperatingPeriodAsTaxYear.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art53_short_actual_operating_period_as_tax_year_provision_article : art53ShortActualOperatingPeriodAsTaxYear.provision.article = .ordinary 53 := by decide

theorem art53_liquidation_period_as_tax_year_states :
    art53LiquidationPeriodAsTaxYear.expected .established .established = .established ∧
    art53LiquidationPeriodAsTaxYear.expected .established .negated = .negated ∧
    art53LiquidationPeriodAsTaxYear.expected .established .undetermined = .undetermined := by decide

theorem art53_liquidation_period_as_tax_year_established_iff (enterpriseLawfullyLiquidates : FactStatus) (liquidationPeriodAsOneTaxYear : FactStatus) :
    art53LiquidationPeriodAsTaxYear.expected enterpriseLawfullyLiquidates liquidationPeriodAsOneTaxYear = .established ↔ (enterpriseLawfullyLiquidates = .established ∧ liquidationPeriodAsOneTaxYear = .established) := by
  cases enterpriseLawfullyLiquidates <;> cases liquidationPeriodAsOneTaxYear <;> decide

theorem art53_liquidation_period_as_tax_year_negated_iff (enterpriseLawfullyLiquidates : FactStatus) (liquidationPeriodAsOneTaxYear : FactStatus) :
    art53LiquidationPeriodAsTaxYear.expected enterpriseLawfullyLiquidates liquidationPeriodAsOneTaxYear = .negated ↔ (enterpriseLawfullyLiquidates = .established ∧ liquidationPeriodAsOneTaxYear = .negated) := by
  cases enterpriseLawfullyLiquidates <;> cases liquidationPeriodAsOneTaxYear <;> decide

theorem art53_liquidation_period_as_tax_year_gate_undetermined_witness :
    art53LiquidationPeriodAsTaxYear.expected .undetermined .established = .undetermined := by decide

theorem art53_liquidation_period_as_tax_year_provision_article : art53LiquidationPeriodAsTaxYear.provision.article = .ordinary 53 := by decide

end CnLaw.Semantics.Economic.EnterpriseIncomeTax.SpecialAdjustmentAndCollection
