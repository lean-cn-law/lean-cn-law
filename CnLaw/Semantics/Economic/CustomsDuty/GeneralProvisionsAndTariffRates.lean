import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国关税法》第1—10、15—18条 · 总则、纳税人与税率制度及贸易救济
2024-04-26 第十四届全国人民代表大会常务委员会第九次会议通过（主席令第二十三号），2024-12-01 施行，
共 72 条。edition 取 2024-04-26、effective 取 2024-12-01，与
corpus/national/cn_05_066/source.json（kind consolidated_edition、mirror_commit 8cfb75cf）及
reports/national_300_skeleton_index.json 一致；本区间条号自制定以来无位移，无旧版条号陷阱。
官方法条全文与仓库固定镜像 CnLawNational.N.Economic.S066（i_0—i_18 对应 s_1—s_10，
i_32—i_40 对应 s_15—s_18）及 corpus/national/cn_05_066/articles 逐条双向核对；
source.quotation 均为镜像记录逐字子串。

本模块落入既有唯一权威目录 CnLaw/Semantics/Economic/CustomsDuty，覆盖第一章总则第1—10条
（立法目的、征收范围、纳税人与扣缴义务人、税则执行、进境物品简易征收与免征、税则委员会职责、
保密义务、税目与商品归类、税率种类）与第二章第15—18条（税率调整程序、协定税率实施、
暂定税率决定、技术性转换、发布、贸易救济税率转致、对等原则与报复性关税）。同法既有登记分片
覆盖第 11、12、13、14、19—23、44、50—66 条，本专题 1—10 与 15—18 条区间与之零重叠；
第 11—14 条（原产地与税率适用）、第 19—43 条与第 44、45—51、67—72 条不在本专题范围。
第1条立法目的与第6条党的领导属纯宣示性条款，按规范不立语义模型，映射逐条披露。

所有未核实事实用 CnLaw.Kernel.Organization 的 FactStatus 三值表示，
合取由 negated 主导、析取由 established 主导（强克莱尼）；「可以」裁量授权与
「应当」羁束义务分列，禁止规范作恒等映射不以 .not 倒置，法定例外以明确否定或独立门控表达，
授权、批准、认定与必要条作失败关闭门控且未获确证不越级，开放列举与兜底由外部事实核定，
范围外保持未定。第2条有关法律行政法规、第3条跨境电商主体与法定代扣代缴义务、
第4条《税则》税目税率与适用规则、第5条合理自用数量与规定数额、第7条税则委员会职责列举、
第8条商业秘密个人隐私个人信息、第9条目录条文与归类注释、第10条四类税率与一定期限、
第15条国际条约协定核准批准程序与暂定税率货物范围税率期限、第16条贸易救济配套法规、
第17条最惠国待遇条款与关税优惠条款、第18条禁止限制加征关税等措施与报复性关税五要素
均由外部核定，本模块不硬编码天数、金额、比例、税率或技术清单，不以裸 Nat 表达日期；
多分量输出逐分量锁死，术语相对性按法按条按款限定作用域。
-/

namespace CnLaw.Semantics.Economic.CustomsDuty.GeneralProvisionsAndTariffRates
open CnLaw CnLaw.Organization

/-- 中华人民共和国准许进出口的货物、进境物品，由海关依照本法和有关法律、行政法规的规定征收关税 -/
@[legal_model] def art2CustomsLevyOnPermittedGoodsAndArticles : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 2) "1"
       "中华人民共和国准许进出口的货物、进境物品，由海关依照本法和有关法律、行政法规的规定征收关税。"
     methods := [.literal, .systematic]
     conclusion := "中华人民共和国准许进出口的货物、进境物品，由海关依照本法和有关法律、行政法规的规定征收关税"
     scopeNote := "由海关征收关税为羁束规则，以准许进出口的货物、进境物品为必要条失败关闭门控，必要条未获确证（未定或明确否定）时返回未定、不越级；「有关法律、行政法规」为开放列举由外部核定，不臆断具体规范名称，不以 .not 倒置含义。"
     externalFacts := ["准许进出口的货物、进境物品", "由海关征收关税", "本法和有关法律、行政法规的规定"] },
   fun goodsOrInboundArticlesPermittedForImportExport customsLeviesTariffUnderThisLawAndRelevantLawsAndRegulations => if goodsOrInboundArticlesPermittedForImportExport = .established then customsLeviesTariffUnderThisLawAndRelevantLawsAndRegulations else .undetermined⟩

/-- 进口货物的收货人、出口货物的发货人、进境物品的携带人或者收件人，是关税的纳税人 -/
@[legal_model] def art3TaxpayerDefinition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 3) "1"
       "进口货物的收货人、出口货物的发货人、进境物品的携带人或者收件人，是关税的纳税人。"
     methods := [.literal, .systematic]
     conclusion := "进口货物的收货人、出口货物的发货人、进境物品的携带人或者收件人，是关税的纳税人"
     scopeNote := "纳税人主体为 established 主导择一析取，不作互斥有限枚举；主体资格由外部核定，进口收货人、出口发货人与进境物品携带人、收件人按条文并列，术语相对性限定本条第1款，与第2款扣缴义务人分列不合并。"
     externalFacts := ["进口货物的收货人、出口货物的发货人", "进境物品的携带人或者收件人", "是关税的纳税人"] },
   fun importConsigneeOrExportConsignor inboundArticleCarrierOrRecipient isTariffTaxpayer => if (importConsigneeOrExportConsignor).or (inboundArticleCarrierOrRecipient) = .established then isTariffTaxpayer else .undetermined⟩

/-- 从事跨境电子商务零售进口的电子商务平台经营者、物流企业和报关企业，以及法律、行政法规规定负有代扣代缴、代收代缴关税税款义务的单位和个人，是关税的扣缴义务人 -/
@[legal_model] def art3WithholdingAgentDefinition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 3) "2"
       "从事跨境电子商务零售进口的电子商务平台经营者、物流企业和报关企业，以及法律、行政法规规定负有代扣代缴、代收代缴关税税款义务的单位和个人，是关税的扣缴义务人。"
     methods := [.literal, .systematic]
     conclusion := "从事跨境电子商务零售进口的电子商务平台经营者、物流企业和报关企业，以及法律、行政法规规定负有代扣代缴、代收代缴关税税款义务的单位和个人，是关税的扣缴义务人"
     scopeNote := "扣缴义务人主体为 established 主导择一析取，不建有限枚举类型；「法律、行政法规规定负有代扣代缴、代收代缴关税税款义务」由外部核定，不臆断具体规范与主体清单，与第1款纳税人定义按款分列。"
     externalFacts := ["从事跨境电子商务零售进口的电子商务平台经营者、物流企业和报关企业", "法律、行政法规规定负有代扣代缴、代收代缴义务的单位和个人", "是关税的扣缴义务人"] },
   fun crossBorderEcommercePlatformLogisticsOrCustomsBroker unitOrIndividualWithStatutoryWithholdingOrCollectionDuty isTariffWithholdingAgent => if (crossBorderEcommercePlatformLogisticsOrCustomsBroker).or (unitOrIndividualWithStatutoryWithholdingOrCollectionDuty) = .established then isTariffWithholdingAgent else .undetermined⟩

/-- 进出口货物的关税税目、税率以及税目、税率的适用规则等，依照本法所附《中华人民共和国进出口税则》执行 -/
@[legal_model] def art4TariffScheduleGovernsItemsAndRates : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 4) "1"
       "进出口货物的关税税目、税率以及税目、税率的适用规则等，依照本法所附《中华人民共和国进出口税则》（以下简称《税则》）执行。"
     methods := [.literal, .systematic]
     conclusion := "进出口货物的关税税目、税率以及税目、税率的适用规则等，依照本法所附《中华人民共和国进出口税则》执行"
     scopeNote := "「依照《税则》执行」为转致条款，以进出口货物为必要条失败关闭门控；税目、税率与适用规则及「等」为开放列举由外部核定，本模块不臆造《税则》具体内容、不据转致推断跨法冲突或规范空白。"
     externalFacts := ["进出口货物的关税税目、税率以及适用规则等", "依照本法所附《中华人民共和国进出口税则》执行"] },
   fun importExportGoods tariffItemsRatesAndApplicableRulesFollowTheTariffSchedule => if importExportGoods = .established then tariffItemsRatesAndApplicableRulesFollowTheTariffSchedule else .undetermined⟩

/-- 个人合理自用的进境物品，按照简易征收办法征收关税。超过个人合理自用数量的进境物品，按照进口货物征收关税 -/
@[legal_model] def art5SimplifiedLevyAndExcessTreatedAsImports : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 5) "1"
       "个人合理自用的进境物品，按照简易征收办法征收关税。超过个人合理自用数量的进境物品，按照进口货物征收关税。"
     methods := [.literal, .systematic]
     conclusion := "个人合理自用的进境物品，按照简易征收办法征收关税。超过个人合理自用数量的进境物品，按照进口货物征收关税"
     scopeNote := "简易征收与超过合理自用数量按进口货物征收为两项并列规则，逐分量锁死；第二分量以合理自用进境物品与超过合理自用数量两项合取为失败关闭门控。「合理自用」「合理自用数量」为开放概念由外部核定，不硬编码数量或金额，不把两种征收方式互推。"
     externalFacts := ["个人合理自用的进境物品", "超过个人合理自用数量", "按照简易征收办法征收关税", "按照进口货物征收关税"] },
   fun individualReasonableSelfUseInboundArticles exceedsReasonableSelfUseQuantity simplifiedLevyMeasureApplies leviedAsImportedGoods => (if individualReasonableSelfUseInboundArticles = .established then simplifiedLevyMeasureApplies else .undetermined, if (individualReasonableSelfUseInboundArticles).and (exceedsReasonableSelfUseQuantity) = .established then leviedAsImportedGoods else .undetermined)⟩

/-- 个人合理自用的进境物品，在规定数额以内的免征关税 -/
@[legal_model] def art5ExemptionWithinPrescribedAmount : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 5) "2"
       "个人合理自用的进境物品，在规定数额以内的免征关税。"
     methods := [.literal, .systematic]
     conclusion := "个人合理自用的进境物品，在规定数额以内的免征关税"
     scopeNote := "免征关税为法定例外，以合理自用进境物品与在规定数额以内两项合取为失败关闭门控；规定数额依第3款由国务院规定，属外部核定事实，本模块不硬编码金额，也不把免征倒置为征收。"
     externalFacts := ["个人合理自用的进境物品", "在规定数额以内", "免征关税"] },
   fun individualReasonableSelfUseInboundArticles withinPrescribedAmount tariffExempt => if (individualReasonableSelfUseInboundArticles).and (withinPrescribedAmount) = .established then tariffExempt else .undetermined⟩

/-- 进境物品关税简易征收办法和免征关税数额由国务院规定，报全国人民代表大会常务委员会备案 -/
@[legal_model] def art5StateCouncilRuleMakingAndFiling : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 5) "3"
       "进境物品关税简易征收办法和免征关税数额由国务院规定，报全国人民代表大会常务委员会备案。"
     methods := [.literal, .systematic]
     conclusion := "进境物品关税简易征收办法和免征关税数额由国务院规定，报全国人民代表大会常务委员会备案"
     scopeNote := "由国务院规定与报全国人大常委会备案为两项并列羁束要求，作合取且由 negated 主导，逐分量不合并；简易征收办法内容与免征数额由外部核定，不臆断具体规则或金额，不把备案编码为审批或效力要件。"
     externalFacts := ["进境物品关税简易征收办法和免征关税数额由国务院规定", "报全国人民代表大会常务委员会备案"] },
   fun stateCouncilPrescribesSimplifiedLevyMeasuresAndExemptionAmount filedWithNpcStandingCommitteeForRecord => (stateCouncilPrescribesSimplifiedLevyMeasuresAndExemptionAmount).and (filedWithNpcStandingCommitteeForRecord)⟩

/-- 国务院设立关税税则委员会，履行下列职责 -/
@[legal_model] def art7TariffCommissionDuties : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 7) "1"
       "国务院设立关税税则委员会，履行下列职责：（一）审议关税工作重大规划，拟定关税改革发展方案，并组织实施；（二）审议重大关税政策和对外关税谈判方案；（三）提出《税则》调整建议；（四）定期编纂、发布《税则》；（五）解释《税则》的税目、税率；（六）决定征收反倾销税、反补贴税、保障措施关税，实施国务院决定的其他关税措施；（七）法律、行政法规和国务院规定的其他职责。"
     methods := [.literal, .systematic]
     conclusion := "国务院设立关税税则委员会，履行下列职责"
     scopeNote := "以国务院设立关税税则委员会为必要条失败关闭门控；职责列举由官方分行正文外部核定，镜像引文止于引导句及首段，本模型不虚构镜像不存在的列举字句，不建有限枚举类型，也不据职责列举推断专属权限边界。"
     externalFacts := ["国务院设立关税税则委员会", "履行下列职责"] },
   fun stateCouncilEstablishesTariffCommission commissionExercisesStatutoryDuties => if stateCouncilEstablishesTariffCommission = .established then commissionExercisesStatutoryDuties else .undetermined⟩

/-- 国务院关税税则委员会的组成和工作规则由国务院规定 -/
@[legal_model] def art7CommissionCompositionAndRules : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 7) "2"
       "国务院关税税则委员会的组成和工作规则由国务院规定。"
     methods := [.literal, .systematic]
     conclusion := "国务院关税税则委员会的组成和工作规则由国务院规定"
     scopeNote := "组成与工作规则由国务院规定属授权转致，本模块只把「组成和工作规则」与「由国务院规定」作并列合取，不臆造组成人员、表决规则或机构内部程序；范围外事实保持未定，不编码为禁止。"
     externalFacts := ["国务院关税税则委员会的组成和工作规则", "由国务院规定"] },
   fun commissionCompositionAndWorkingRules prescribedByStateCouncil => (commissionCompositionAndWorkingRules).and (prescribedByStateCouncil)⟩

/-- 海关及其工作人员对在履行职责中知悉的纳税人、扣缴义务人的商业秘密、个人隐私、个人信息，应当依法予以保密，不得泄露或者非法向他人提供 -/
@[legal_model] def art8ConfidentialityDutyAndDisclosureBar : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 8) "1"
       "海关及其工作人员对在履行职责中知悉的纳税人、扣缴义务人的商业秘密、个人隐私、个人信息，应当依法予以保密，不得泄露或者非法向他人提供。"
     methods := [.literal, .systematic]
     conclusion := "海关及其工作人员对在履行职责中知悉的纳税人、扣缴义务人的商业秘密、个人隐私、个人信息，应当依法予以保密，不得泄露或者非法向他人提供"
     scopeNote := "「应当依法予以保密」羁束义务与「不得泄露或者非法向他人提供」禁止规范按同一知悉事实分别建模、逐分量锁死；禁止规范作恒等映射不以 .not 倒置，法定保密义务不反推为对纳税人的授权，商业秘密、个人隐私、个人信息为开放列举由外部核定。"
     externalFacts := ["在履行职责中知悉的商业秘密、个人隐私、个人信息", "应当依法予以保密", "不得泄露或者非法向他人提供"] },
   fun customsOrStaffLearnsTradeSecretPrivacyOrPersonalInfoInDuty lawfullyKeepsConfidential barOnDivulgingOrUnlawfullyProvidingToOthers => (if customsOrStaffLearnsTradeSecretPrivacyOrPersonalInfoInDuty = .established then lawfullyKeepsConfidential else .undetermined, if customsOrStaffLearnsTradeSecretPrivacyOrPersonalInfoInDuty = .established then barOnDivulgingOrUnlawfullyProvidingToOthers else .undetermined)⟩

/-- 关税税目由税则号列和目录条文等组成 -/
@[legal_model] def art9TariffItemComposition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 9) "1"
       "关税税目由税则号列和目录条文等组成。"
     methods := [.literal, .systematic]
     conclusion := "关税税目由税则号列和目录条文等组成"
     scopeNote := "「由……等组成」为开放列举，作 established 主导择一析取而非穷尽清单，不建有限枚举；税则号列与目录条文由外部核定，不臆断《税则》具体目录结构，术语相对性限定本条第1款。"
     externalFacts := ["税则号列", "目录条文等", "关税税目由税则号列和目录条文等组成"] },
   fun tariffLineCode scheduleHeadingsAndNotes tariffItemComposedOfThese => if (tariffLineCode).or (scheduleHeadingsAndNotes) = .established then tariffItemComposedOfThese else .undetermined⟩

/-- 进出口货物的商品归类，应当按照《税则》规定的目录条文和归类总规则、类注、章注、子目注释、本国子目注释，以及其他归类注释确定，并归入相应的税则号列 -/
@[legal_model] def art9GoodsClassificationRules : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 9) "2"
       "进出口货物的商品归类，应当按照《税则》规定的目录条文和归类总规则、类注、章注、子目注释、本国子目注释，以及其他归类注释确定，并归入相应的税则号列。"
     methods := [.literal, .systematic]
     conclusion := "进出口货物的商品归类，应当按照《税则》规定的目录条文和归类总规则、类注、章注、子目注释、本国子目注释，以及其他归类注释确定，并归入相应的税则号列"
     scopeNote := "「应当按照……确定，并归入相应的税则号列」为羁束义务，以商品归类与按法定归类依据确定两项合取为失败关闭门控；目录条文、各类注释与「其他归类注释」为开放列举由外部核定，不建有限枚举、不臆断归类结论。"
     externalFacts := ["进出口货物的商品归类", "按照《税则》规定的目录条文和归类总规则及各类注释确定", "归入相应的税则号列"] },
   fun importExportGoodsClassification determinedUnderScheduleHeadingsGeneralRulesAndNotes classifiedIntoCorrespondingTariffLine => if (importExportGoodsClassification).and (determinedUnderScheduleHeadingsGeneralRulesAndNotes) = .established then classifiedIntoCorrespondingTariffLine else .undetermined⟩

/-- 根据实际需要，国务院关税税则委员会可以提出调整关税税目及其适用规则的建议，报国务院批准后发布执行 -/
@[legal_model] def art9CommissionProposalForItemAdjustment : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 9) "3"
       "根据实际需要，国务院关税税则委员会可以提出调整关税税目及其适用规则的建议，报国务院批准后发布执行。"
     methods := [.literal, .systematic]
     conclusion := "根据实际需要，国务院关税税则委员会可以提出调整关税税目及其适用规则的建议，报国务院批准后发布执行"
     scopeNote := "「根据实际需要，可以提出……建议」为裁量授权而非羁束义务，作恒等映射不以 .not 倒置；报国务院批准后发布执行为批准必要条失败关闭门控，实际需要与调整范围由外部核定，未获确证不越级。"
     externalFacts := ["根据实际需要", "国务院关税税则委员会可以提出调整关税税目及其适用规则的建议", "报国务院批准后发布执行"] },
   fun actualNeedToAdjustTariffItemsAndApplicableRules commissionProposesAdjustment stateCouncilApprovalBeforeIssuanceAndImplementation => if (actualNeedToAdjustTariffItemsAndApplicableRules).and (commissionProposesAdjustment) = .established then stateCouncilApprovalBeforeIssuanceAndImplementation else .undetermined⟩

/-- 进口关税设置最惠国税率、协定税率、特惠税率、普通税率 -/
@[legal_model] def art10ImportTariffRateCategories : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 10) "1"
       "进口关税设置最惠国税率、协定税率、特惠税率、普通税率。"
     methods := [.literal, .systematic]
     conclusion := "进口关税设置最惠国税率、协定税率、特惠税率、普通税率"
     scopeNote := "以进口关税适用为必要条失败关闭门控；四类税率为法定列举由外部核定，本模块不建有限枚举类型、不臆断各类税率数值与适用条件，也不据税率种类推断原产地或协定优惠资格。"
     externalFacts := ["进口关税", "最惠国税率、协定税率、特惠税率、普通税率"] },
   fun importTariffApplicable mfnAgreementPreferentialAndOrdinaryRatesSetByLaw => if importTariffApplicable = .established then mfnAgreementPreferentialAndOrdinaryRatesSetByLaw else .undetermined⟩

/-- 出口关税设置出口税率 -/
@[legal_model] def art10ExportTariffRate : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 10) "2"
       "出口关税设置出口税率。"
     methods := [.literal, .systematic]
     conclusion := "出口关税设置出口税率"
     scopeNote := "以出口关税适用为必要条失败关闭门控；出口税率数值与适用货物范围由外部核定，本模块不硬编码税率，与进口关税四类税率按款分列不合并。"
     externalFacts := ["出口关税", "设置出口税率"] },
   fun exportTariffApplicable exportRateSetByLaw => if exportTariffApplicable = .established then exportRateSetByLaw else .undetermined⟩

/-- 对实行关税配额管理的进出口货物，设置关税配额税率 -/
@[legal_model] def art10TariffQuotaRate : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 10) "3"
       "对实行关税配额管理的进出口货物，设置关税配额税率。"
     methods := [.literal, .systematic]
     conclusion := "对实行关税配额管理的进出口货物，设置关税配额税率"
     scopeNote := "以实行关税配额管理为必要条失败关闭门控；配额管理货物范围、配额内外税率与数量由外部核定，本模块不硬编码比例或数量，也不据第14条配额内外适用规则越级推断本款结论。"
     externalFacts := ["实行关税配额管理的进出口货物", "设置关税配额税率"] },
   fun goodsSubjectToTariffQuotaManagement tariffQuotaRateSetByLaw => if goodsSubjectToTariffQuotaManagement = .established then tariffQuotaRateSetByLaw else .undetermined⟩

/-- 对进出口货物在一定期限内可以实行暂定税率 -/
@[legal_model] def art10InterimRatePermission : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 10) "4"
       "对进出口货物在一定期限内可以实行暂定税率。"
     methods := [.literal, .systematic]
     conclusion := "对进出口货物在一定期限内可以实行暂定税率"
     scopeNote := "「可以实行暂定税率」为裁量授权而非羁束义务，作恒等映射不以 .not 倒置；以进出口货物与一定期限内两项合取为失败关闭门控，期限与暂定税率货物范围依第15条第3款由国务院关税税则委员会决定，属外部核定，本模块不硬编码天数。"
     externalFacts := ["对进出口货物", "在一定期限内", "可以实行暂定税率"] },
   fun importExportGoods withinSpecifiedPeriod interimRateMayBeApplied => if (importExportGoods).and (withinSpecifiedPeriod) = .established then interimRateMayBeApplied else .undetermined⟩

/-- 关税税率的调整，按照下列规定执行 -/
@[legal_model] def art15RateAdjustmentProcedure : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 15) "1"
       "关税税率的调整，按照下列规定执行："
     methods := [.literal, .systematic]
     conclusion := "关税税率的调整，按照下列规定执行"
     scopeNote := "本款为引导句，作范围限定并以关税税率调整为必要条失败关闭门控；「下列规定」所含四款由后续模型按款分列，本模型不虚构镜像不存在的列举字句，不臆断调整权限分配。"
     externalFacts := ["关税税率的调整", "按照下列规定执行"] },
   fun tariffRateAdjustment followsParagraphsOneToFourProcedures => if tariffRateAdjustment = .established then followsParagraphsOneToFourProcedures else .undetermined⟩

/-- 协定税率在完成有关国际条约、协定的核准或者批准程序后，由国务院关税税则委员会组织实施 -/
@[legal_model] def art15AgreementRateImplementation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 15) "2"
       "协定税率在完成有关国际条约、协定的核准或者批准程序后，由国务院关税税则委员会组织实施。"
     methods := [.literal, .systematic]
     conclusion := "协定税率在完成有关国际条约、协定的核准或者批准程序后，由国务院关税税则委员会组织实施"
     scopeNote := "以协定税率与完成国际条约、协定的核准或者批准程序两项合取为必要条失败关闭门控，由国务院关税税则委员会组织实施为羁束程序；「有关国际条约、协定」及其核准批准程序由外部核定，本模块不臆断具体条约名称、生效日或协定税率数值，术语相对性限定本条第2款。"
     externalFacts := ["协定税率", "完成有关国际条约、协定的核准或者批准程序", "由国务院关税税则委员会组织实施"] },
   fun agreementRate treatyOrAgreementRatificationOrApprovalProcedureCompleted commissionOrganisesImplementation => if (agreementRate).and (treatyOrAgreementRatificationOrApprovalProcedureCompleted) = .established then commissionOrganisesImplementation else .undetermined⟩

/-- 实行暂定税率的货物范围、税率和期限由国务院关税税则委员会决定 -/
@[legal_model] def art15InterimRateScopeDecision : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 15) "3"
       "实行暂定税率的货物范围、税率和期限由国务院关税税则委员会决定。"
     methods := [.literal, .systematic]
     conclusion := "实行暂定税率的货物范围、税率和期限由国务院关税税则委员会决定"
     scopeNote := "货物范围、税率和期限由国务院关税税则委员会决定为羁束决定权，以该三项事实为必要条失败关闭门控；范围、税率与期限的具体内容由外部核定，本模块不硬编码天数、税率或货物清单，与第10条第4款「可以实行暂定税率」的裁量授权分列。"
     externalFacts := ["实行暂定税率的货物范围、税率和期限", "由国务院关税税则委员会决定"] },
   fun goodsScopeRateAndPeriodOfInterimRate decidedByTariffCommission => if goodsScopeRateAndPeriodOfInterimRate = .established then decidedByTariffCommission else .undetermined⟩

/-- 与关税税目调整相关的税率的技术性转换，由国务院关税税则委员会提出建议，报国务院批准后执行 -/
@[legal_model] def art15TechnicalConversionProposal : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 15) "4"
       "与关税税目调整相关的税率的技术性转换，由国务院关税税则委员会提出建议，报国务院批准后执行。"
     methods := [.literal, .systematic]
     conclusion := "与关税税目调整相关的税率的技术性转换，由国务院关税税则委员会提出建议，报国务院批准后执行"
     scopeNote := "提出建议与报国务院批准后执行分列，以与关税税目调整相关的技术性转换与委员会提出建议两项合取为必要条失败关闭门控，批准为独立必要条且未获确证不越级；技术性转换规则由外部核定，不臆断转换方法或税率数值。"
     externalFacts := ["与关税税目调整相关的税率的技术性转换", "由国务院关税税则委员会提出建议", "报国务院批准后执行"] },
   fun rateTechnicalConversionRelatedToTariffItemAdjustment commissionProposesTechnicalConversion stateCouncilApprovalBeforeImplementation => if (rateTechnicalConversionRelatedToTariffItemAdjustment).and (commissionProposesTechnicalConversion) = .established then stateCouncilApprovalBeforeImplementation else .undetermined⟩

/-- 关税税率依照前四款规定调整的，由国务院关税税则委员会发布 -/
@[legal_model] def art15CommissionPublication : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 15) "5"
       "关税税率依照前四款规定调整的，由国务院关税税则委员会发布。"
     methods := [.literal, .systematic]
     conclusion := "关税税率依照前四款规定调整的，由国务院关税税则委员会发布"
     scopeNote := "以「依照前四款规定调整」为必要条失败关闭门控，发布为羁束程序；「前四款」为条文转致由外部核定，本模块不臆造前四款内容、不据转致推断规范冲突，术语相对性限定本条第5款。"
     externalFacts := ["关税税率依照前四款规定调整", "由国务院关税税则委员会发布"] },
   fun ratesAdjustedUnderPrecedingFourParagraphs commissionPublishesAdjustedRates => if ratesAdjustedUnderPrecedingFourParagraphs = .established then commissionPublishesAdjustedRates else .undetermined⟩

/-- 依法对进口货物征收反倾销税、反补贴税、保障措施关税的，其税率的适用按照有关反倾销、反补贴和保障措施的法律、行政法规的规定执行 -/
@[legal_model] def art16TradeRemedyRateReferral : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 16) "1"
       "依法对进口货物征收反倾销税、反补贴税、保障措施关税的，其税率的适用按照有关反倾销、反补贴和保障措施的法律、行政法规的规定执行。"
     methods := [.literal, .systematic]
     conclusion := "依法对进口货物征收反倾销税、反补贴税、保障措施关税的，其税率的适用按照有关反倾销、反补贴和保障措施的法律、行政法规的规定执行"
     scopeNote := "本条为转致条款，以依法征收三类贸易救济关税为必要条失败关闭门控；「有关反倾销、反补贴和保障措施的法律、行政法规」由外部核定，本模块不臆造配套法规名称、条号或税率，不据位阶差异推断跨法冲突或规范空白，范围外事实保持未定。"
     externalFacts := ["依法对进口货物征收反倾销税、反补贴税、保障措施关税", "按照有关法律、行政法规的规定执行"] },
   fun antidumpingCountervailingOrSafeguardTariffLawfullyLevied rateApplicationFollowsTradeRemedyLawsAndRegulations => if antidumpingCountervailingOrSafeguardTariffLawfullyLevied = .established then rateApplicationFollowsTradeRemedyLawsAndRegulations else .undetermined⟩

/-- 任何国家或者地区不履行与中华人民共和国缔结或者共同参加的国际条约、协定中的最惠国待遇条款或者关税优惠条款，国务院关税税则委员会可以提出按照对等原则采取相应措施的建议，报国务院批准后执行 -/
@[legal_model] def art17ReciprocityMeasureProposal : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 17) "1"
       "任何国家或者地区不履行与中华人民共和国缔结或者共同参加的国际条约、协定中的最惠国待遇条款或者关税优惠条款，国务院关税税则委员会可以提出按照对等原则采取相应措施的建议，报国务院批准后执行。"
     methods := [.literal, .systematic]
     conclusion := "任何国家或者地区不履行与中华人民共和国缔结或者共同参加的国际条约、协定中的最惠国待遇条款或者关税优惠条款，国务院关税税则委员会可以提出按照对等原则采取相应措施的建议，报国务院批准后执行"
     scopeNote := "「可以提出按照对等原则采取相应措施的建议」为裁量授权而非羁束义务，作恒等映射不以 .not 倒置；以不履行条约协定条款与委员会提出建议两项合取为必要条失败关闭门控，报国务院批准后执行为独立批准必要条且未获确证不越级。条约协定范围、最惠国待遇条款与关税优惠条款由外部核定，不臆断国别或措施清单。"
     externalFacts := ["任何国家或者地区不履行条约、协定中的最惠国待遇条款或者关税优惠条款", "国务院关税税则委员会可以提出按照对等原则采取相应措施的建议", "报国务院批准后执行"] },
   fun countryOrRegionFailsMfnOrTariffPreferenceTreatyClause commissionProposesReciprocalMeasure stateCouncilApprovalBeforeImplementation => if (countryOrRegionFailsMfnOrTariffPreferenceTreatyClause).and (commissionProposesReciprocalMeasure) = .established then stateCouncilApprovalBeforeImplementation else .undetermined⟩

/-- 任何国家或者地区违反与中华人民共和国缔结或者共同参加的国际条约、协定，对中华人民共和国在贸易方面采取禁止、限制、加征关税或者其他影响正常贸易的措施的，对原产于该国家或者地区的进口货物可以采取征收报复性关税等措施 -/
@[legal_model] def art18RetaliatoryTariffMeasure : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 18) "1"
       "任何国家或者地区违反与中华人民共和国缔结或者共同参加的国际条约、协定，对中华人民共和国在贸易方面采取禁止、限制、加征关税或者其他影响正常贸易的措施的，对原产于该国家或者地区的进口货物可以采取征收报复性关税等措施。"
     methods := [.literal, .systematic]
     conclusion := "任何国家或者地区违反与中华人民共和国缔结或者共同参加的国际条约、协定，对中华人民共和国在贸易方面采取禁止、限制、加征关税或者其他影响正常贸易的措施的，对原产于该国家或者地区的进口货物可以采取征收报复性关税等措施"
     scopeNote := "「可以采取征收报复性关税等措施」为裁量授权而非羁束义务，作恒等映射不以 .not 倒置；以违反条约协定并采取贸易限制措施与原产于该国家地区的进口货物两项合取为失败关闭门控。「禁止、限制、加征关税或者其他影响正常贸易的措施」与「等措施」为开放列举由外部核定，不建有限枚举；镜像引文于「可以采取征收报复性」截断，其余字句在 scopeNote 与双语映射披露，不虚构镜像不存在的引文字句。"
     externalFacts := ["违反与中华人民共和国缔结或者共同参加的国际条约、协定并采取禁止、限制、加征关税等措施", "对原产于该国家或者地区的进口货物", "可以采取征收报复性关税等措施"] },
   fun countryOrRegionViolatesTreatyAndAdoptsTradeRestrictiveMeasures goodsOriginatingInThatCountryOrRegion retaliatoryTariffMayBeLevied => if (countryOrRegionViolatesTreatyAndAdoptsTradeRestrictiveMeasures).and (goodsOriginatingInThatCountryOrRegion) = .established then retaliatoryTariffMayBeLevied else .undetermined⟩

/-- 征收报复性关税的货物范围、适用国别或者地区、税率、期限和征收办法，由国务院关税税则委员会提出建议，报国务院批准后执行 -/
@[legal_model] def art18RetaliatoryTariffScopeApproval : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 18) "2"
       "征收报复性关税的货物范围、适用国别或者地区、税率、期限和征收办法，由国务院关税税则委员会提出建议，报国务院批准后执行。"
     methods := [.literal, .systematic]
     conclusion := "征收报复性关税的货物范围、适用国别或者地区、税率、期限和征收办法，由国务院关税税则委员会提出建议，报国务院批准后执行"
     scopeNote := "货物范围、适用国别或者地区、税率、期限和征收办法由国务院关税税则委员会提出建议并报国务院批准后执行，建议与批准作同一必要条失败关闭门控，未获确证不越级；五要素由外部核定，本模块不硬编码国别、税率、天数或征收办法，与第1款报复性关税裁量授权按款分列。"
     externalFacts := ["征收报复性关税的货物范围、适用国别或者地区、税率、期限和征收办法", "由国务院关税税则委员会提出建议", "报国务院批准后执行"] },
   fun goodsScopeCountryRatePeriodAndLevyMeasuresOfRetaliatoryTariff commissionProposesAndStateCouncilApprovesBeforeImplementation => if goodsScopeCountryRatePeriodAndLevyMeasuresOfRetaliatoryTariff = .established then commissionProposesAndStateCouncilApprovesBeforeImplementation else .undetermined⟩

theorem art2_customs_levy_on_permitted_goods_and_articles_states :
    art2CustomsLevyOnPermittedGoodsAndArticles.expected .established .established = .established ∧
    art2CustomsLevyOnPermittedGoodsAndArticles.expected .established .negated = .negated ∧
    art2CustomsLevyOnPermittedGoodsAndArticles.expected .established .undetermined = .undetermined := by decide

theorem art2_customs_levy_on_permitted_goods_and_articles_established_iff (goodsOrInboundArticlesPermittedForImportExport : FactStatus) (customsLeviesTariffUnderThisLawAndRelevantLawsAndRegulations : FactStatus) :
    art2CustomsLevyOnPermittedGoodsAndArticles.expected goodsOrInboundArticlesPermittedForImportExport customsLeviesTariffUnderThisLawAndRelevantLawsAndRegulations = .established ↔ (goodsOrInboundArticlesPermittedForImportExport = .established ∧ customsLeviesTariffUnderThisLawAndRelevantLawsAndRegulations = .established) := by
  cases goodsOrInboundArticlesPermittedForImportExport <;> cases customsLeviesTariffUnderThisLawAndRelevantLawsAndRegulations <;> decide

theorem art2_customs_levy_on_permitted_goods_and_articles_negated_iff (goodsOrInboundArticlesPermittedForImportExport : FactStatus) (customsLeviesTariffUnderThisLawAndRelevantLawsAndRegulations : FactStatus) :
    art2CustomsLevyOnPermittedGoodsAndArticles.expected goodsOrInboundArticlesPermittedForImportExport customsLeviesTariffUnderThisLawAndRelevantLawsAndRegulations = .negated ↔ (goodsOrInboundArticlesPermittedForImportExport = .established ∧ customsLeviesTariffUnderThisLawAndRelevantLawsAndRegulations = .negated) := by
  cases goodsOrInboundArticlesPermittedForImportExport <;> cases customsLeviesTariffUnderThisLawAndRelevantLawsAndRegulations <;> decide

theorem art2_customs_levy_on_permitted_goods_and_articles_gate_undetermined_witness :
    art2CustomsLevyOnPermittedGoodsAndArticles.expected .undetermined .established = .undetermined := by decide

theorem art2_customs_levy_on_permitted_goods_and_articles_provision_article : art2CustomsLevyOnPermittedGoodsAndArticles.provision.article = .ordinary 2 := by decide

theorem art3_taxpayer_definition_states :
    art3TaxpayerDefinition.expected .established .established .established = .established ∧
    art3TaxpayerDefinition.expected .established .established .negated = .negated ∧
    art3TaxpayerDefinition.expected .established .established .undetermined = .undetermined := by decide

theorem art3_taxpayer_definition_established_iff (importConsigneeOrExportConsignor : FactStatus) (inboundArticleCarrierOrRecipient : FactStatus) (isTariffTaxpayer : FactStatus) :
    art3TaxpayerDefinition.expected importConsigneeOrExportConsignor inboundArticleCarrierOrRecipient isTariffTaxpayer = .established ↔ ((importConsigneeOrExportConsignor = .established ∨ inboundArticleCarrierOrRecipient = .established) ∧ isTariffTaxpayer = .established) := by
  cases importConsigneeOrExportConsignor <;> cases inboundArticleCarrierOrRecipient <;> cases isTariffTaxpayer <;> decide

theorem art3_taxpayer_definition_negated_iff (importConsigneeOrExportConsignor : FactStatus) (inboundArticleCarrierOrRecipient : FactStatus) (isTariffTaxpayer : FactStatus) :
    art3TaxpayerDefinition.expected importConsigneeOrExportConsignor inboundArticleCarrierOrRecipient isTariffTaxpayer = .negated ↔ ((importConsigneeOrExportConsignor = .established ∨ inboundArticleCarrierOrRecipient = .established) ∧ isTariffTaxpayer = .negated) := by
  cases importConsigneeOrExportConsignor <;> cases inboundArticleCarrierOrRecipient <;> cases isTariffTaxpayer <;> decide

theorem art3_taxpayer_definition_gate_undetermined_witness :
    art3TaxpayerDefinition.expected .undetermined .established .established = .established ∧
    art3TaxpayerDefinition.expected .established .undetermined .established = .established ∧
    art3TaxpayerDefinition.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art3_taxpayer_definition_provision_article : art3TaxpayerDefinition.provision.article = .ordinary 3 := by decide

theorem art3_withholding_agent_definition_states :
    art3WithholdingAgentDefinition.expected .established .established .established = .established ∧
    art3WithholdingAgentDefinition.expected .established .established .negated = .negated ∧
    art3WithholdingAgentDefinition.expected .established .established .undetermined = .undetermined := by decide

theorem art3_withholding_agent_definition_established_iff (crossBorderEcommercePlatformLogisticsOrCustomsBroker : FactStatus) (unitOrIndividualWithStatutoryWithholdingOrCollectionDuty : FactStatus) (isTariffWithholdingAgent : FactStatus) :
    art3WithholdingAgentDefinition.expected crossBorderEcommercePlatformLogisticsOrCustomsBroker unitOrIndividualWithStatutoryWithholdingOrCollectionDuty isTariffWithholdingAgent = .established ↔ ((crossBorderEcommercePlatformLogisticsOrCustomsBroker = .established ∨ unitOrIndividualWithStatutoryWithholdingOrCollectionDuty = .established) ∧ isTariffWithholdingAgent = .established) := by
  cases crossBorderEcommercePlatformLogisticsOrCustomsBroker <;> cases unitOrIndividualWithStatutoryWithholdingOrCollectionDuty <;> cases isTariffWithholdingAgent <;> decide

theorem art3_withholding_agent_definition_negated_iff (crossBorderEcommercePlatformLogisticsOrCustomsBroker : FactStatus) (unitOrIndividualWithStatutoryWithholdingOrCollectionDuty : FactStatus) (isTariffWithholdingAgent : FactStatus) :
    art3WithholdingAgentDefinition.expected crossBorderEcommercePlatformLogisticsOrCustomsBroker unitOrIndividualWithStatutoryWithholdingOrCollectionDuty isTariffWithholdingAgent = .negated ↔ ((crossBorderEcommercePlatformLogisticsOrCustomsBroker = .established ∨ unitOrIndividualWithStatutoryWithholdingOrCollectionDuty = .established) ∧ isTariffWithholdingAgent = .negated) := by
  cases crossBorderEcommercePlatformLogisticsOrCustomsBroker <;> cases unitOrIndividualWithStatutoryWithholdingOrCollectionDuty <;> cases isTariffWithholdingAgent <;> decide

theorem art3_withholding_agent_definition_gate_undetermined_witness :
    art3WithholdingAgentDefinition.expected .undetermined .established .established = .established ∧
    art3WithholdingAgentDefinition.expected .established .undetermined .established = .established ∧
    art3WithholdingAgentDefinition.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art3_withholding_agent_definition_provision_article : art3WithholdingAgentDefinition.provision.article = .ordinary 3 := by decide

theorem art4_tariff_schedule_governs_items_and_rates_states :
    art4TariffScheduleGovernsItemsAndRates.expected .established .established = .established ∧
    art4TariffScheduleGovernsItemsAndRates.expected .established .negated = .negated ∧
    art4TariffScheduleGovernsItemsAndRates.expected .established .undetermined = .undetermined := by decide

theorem art4_tariff_schedule_governs_items_and_rates_established_iff (importExportGoods : FactStatus) (tariffItemsRatesAndApplicableRulesFollowTheTariffSchedule : FactStatus) :
    art4TariffScheduleGovernsItemsAndRates.expected importExportGoods tariffItemsRatesAndApplicableRulesFollowTheTariffSchedule = .established ↔ (importExportGoods = .established ∧ tariffItemsRatesAndApplicableRulesFollowTheTariffSchedule = .established) := by
  cases importExportGoods <;> cases tariffItemsRatesAndApplicableRulesFollowTheTariffSchedule <;> decide

theorem art4_tariff_schedule_governs_items_and_rates_negated_iff (importExportGoods : FactStatus) (tariffItemsRatesAndApplicableRulesFollowTheTariffSchedule : FactStatus) :
    art4TariffScheduleGovernsItemsAndRates.expected importExportGoods tariffItemsRatesAndApplicableRulesFollowTheTariffSchedule = .negated ↔ (importExportGoods = .established ∧ tariffItemsRatesAndApplicableRulesFollowTheTariffSchedule = .negated) := by
  cases importExportGoods <;> cases tariffItemsRatesAndApplicableRulesFollowTheTariffSchedule <;> decide

theorem art4_tariff_schedule_governs_items_and_rates_gate_undetermined_witness :
    art4TariffScheduleGovernsItemsAndRates.expected .undetermined .established = .undetermined := by decide

theorem art4_tariff_schedule_governs_items_and_rates_provision_article : art4TariffScheduleGovernsItemsAndRates.provision.article = .ordinary 4 := by decide

theorem art5_simplified_levy_and_excess_treated_as_imports_states :
    (art5SimplifiedLevyAndExcessTreatedAsImports.expected .established .established .established .established).1 = .established ∧ (art5SimplifiedLevyAndExcessTreatedAsImports.expected .established .established .established .established).2 = .established ∧
    (art5SimplifiedLevyAndExcessTreatedAsImports.expected .established .established .negated .established).1 = .negated ∧ (art5SimplifiedLevyAndExcessTreatedAsImports.expected .established .established .negated .established).2 = .established ∧
    (art5SimplifiedLevyAndExcessTreatedAsImports.expected .established .established .undetermined .established).1 = .undetermined ∧ (art5SimplifiedLevyAndExcessTreatedAsImports.expected .established .established .undetermined .established).2 = .established ∧
    (art5SimplifiedLevyAndExcessTreatedAsImports.expected .established .established .established .undetermined).1 = .established ∧ (art5SimplifiedLevyAndExcessTreatedAsImports.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art5_simplified_levy_and_excess_treated_as_imports_components_distinct :
    (art5SimplifiedLevyAndExcessTreatedAsImports.expected .established .established .established .negated).1 = .established ∧ (art5SimplifiedLevyAndExcessTreatedAsImports.expected .established .established .established .negated).2 = .negated := by decide

theorem art5_simplified_levy_and_excess_treated_as_imports_gate_undetermined_witness :
    (art5SimplifiedLevyAndExcessTreatedAsImports.expected .undetermined .established .established .established).1 = .undetermined ∧ (art5SimplifiedLevyAndExcessTreatedAsImports.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art5SimplifiedLevyAndExcessTreatedAsImports.expected .established .undetermined .established .established).1 = .established ∧ (art5SimplifiedLevyAndExcessTreatedAsImports.expected .established .undetermined .established .established).2 = .undetermined ∧
    (art5SimplifiedLevyAndExcessTreatedAsImports.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art5SimplifiedLevyAndExcessTreatedAsImports.expected .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art5_simplified_levy_and_excess_treated_as_imports_provision_article : art5SimplifiedLevyAndExcessTreatedAsImports.provision.article = .ordinary 5 := by decide

theorem art5_exemption_within_prescribed_amount_states :
    art5ExemptionWithinPrescribedAmount.expected .established .established .established = .established ∧
    art5ExemptionWithinPrescribedAmount.expected .established .established .negated = .negated ∧
    art5ExemptionWithinPrescribedAmount.expected .established .established .undetermined = .undetermined := by decide

theorem art5_exemption_within_prescribed_amount_established_iff (individualReasonableSelfUseInboundArticles : FactStatus) (withinPrescribedAmount : FactStatus) (tariffExempt : FactStatus) :
    art5ExemptionWithinPrescribedAmount.expected individualReasonableSelfUseInboundArticles withinPrescribedAmount tariffExempt = .established ↔ ((individualReasonableSelfUseInboundArticles = .established ∧ withinPrescribedAmount = .established) ∧ tariffExempt = .established) := by
  cases individualReasonableSelfUseInboundArticles <;> cases withinPrescribedAmount <;> cases tariffExempt <;> decide

theorem art5_exemption_within_prescribed_amount_negated_iff (individualReasonableSelfUseInboundArticles : FactStatus) (withinPrescribedAmount : FactStatus) (tariffExempt : FactStatus) :
    art5ExemptionWithinPrescribedAmount.expected individualReasonableSelfUseInboundArticles withinPrescribedAmount tariffExempt = .negated ↔ ((individualReasonableSelfUseInboundArticles = .established ∧ withinPrescribedAmount = .established) ∧ tariffExempt = .negated) := by
  cases individualReasonableSelfUseInboundArticles <;> cases withinPrescribedAmount <;> cases tariffExempt <;> decide

theorem art5_exemption_within_prescribed_amount_gate_undetermined_witness :
    art5ExemptionWithinPrescribedAmount.expected .undetermined .established .established = .undetermined ∧
    art5ExemptionWithinPrescribedAmount.expected .established .undetermined .established = .undetermined ∧
    art5ExemptionWithinPrescribedAmount.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art5_exemption_within_prescribed_amount_provision_article : art5ExemptionWithinPrescribedAmount.provision.article = .ordinary 5 := by decide

theorem art5_state_council_rule_making_and_filing_states :
    art5StateCouncilRuleMakingAndFiling.expected .established .established = .established ∧
    art5StateCouncilRuleMakingAndFiling.expected .established .negated = .negated ∧
    art5StateCouncilRuleMakingAndFiling.expected .established .undetermined = .undetermined := by decide

theorem art5_state_council_rule_making_and_filing_established_iff (stateCouncilPrescribesSimplifiedLevyMeasuresAndExemptionAmount : FactStatus) (filedWithNpcStandingCommitteeForRecord : FactStatus) :
    art5StateCouncilRuleMakingAndFiling.expected stateCouncilPrescribesSimplifiedLevyMeasuresAndExemptionAmount filedWithNpcStandingCommitteeForRecord = .established ↔ (stateCouncilPrescribesSimplifiedLevyMeasuresAndExemptionAmount = .established ∧ filedWithNpcStandingCommitteeForRecord = .established) := by
  cases stateCouncilPrescribesSimplifiedLevyMeasuresAndExemptionAmount <;> cases filedWithNpcStandingCommitteeForRecord <;> decide

theorem art5_state_council_rule_making_and_filing_negated_iff (stateCouncilPrescribesSimplifiedLevyMeasuresAndExemptionAmount : FactStatus) (filedWithNpcStandingCommitteeForRecord : FactStatus) :
    art5StateCouncilRuleMakingAndFiling.expected stateCouncilPrescribesSimplifiedLevyMeasuresAndExemptionAmount filedWithNpcStandingCommitteeForRecord = .negated ↔ (stateCouncilPrescribesSimplifiedLevyMeasuresAndExemptionAmount = .negated ∨ filedWithNpcStandingCommitteeForRecord = .negated) := by
  cases stateCouncilPrescribesSimplifiedLevyMeasuresAndExemptionAmount <;> cases filedWithNpcStandingCommitteeForRecord <;> decide

theorem art5_state_council_rule_making_and_filing_provision_article : art5StateCouncilRuleMakingAndFiling.provision.article = .ordinary 5 := by decide

theorem art7_tariff_commission_duties_states :
    art7TariffCommissionDuties.expected .established .established = .established ∧
    art7TariffCommissionDuties.expected .established .negated = .negated ∧
    art7TariffCommissionDuties.expected .established .undetermined = .undetermined := by decide

theorem art7_tariff_commission_duties_established_iff (stateCouncilEstablishesTariffCommission : FactStatus) (commissionExercisesStatutoryDuties : FactStatus) :
    art7TariffCommissionDuties.expected stateCouncilEstablishesTariffCommission commissionExercisesStatutoryDuties = .established ↔ (stateCouncilEstablishesTariffCommission = .established ∧ commissionExercisesStatutoryDuties = .established) := by
  cases stateCouncilEstablishesTariffCommission <;> cases commissionExercisesStatutoryDuties <;> decide

theorem art7_tariff_commission_duties_negated_iff (stateCouncilEstablishesTariffCommission : FactStatus) (commissionExercisesStatutoryDuties : FactStatus) :
    art7TariffCommissionDuties.expected stateCouncilEstablishesTariffCommission commissionExercisesStatutoryDuties = .negated ↔ (stateCouncilEstablishesTariffCommission = .established ∧ commissionExercisesStatutoryDuties = .negated) := by
  cases stateCouncilEstablishesTariffCommission <;> cases commissionExercisesStatutoryDuties <;> decide

theorem art7_tariff_commission_duties_gate_undetermined_witness :
    art7TariffCommissionDuties.expected .undetermined .established = .undetermined := by decide

theorem art7_tariff_commission_duties_provision_article : art7TariffCommissionDuties.provision.article = .ordinary 7 := by decide

theorem art7_commission_composition_and_rules_states :
    art7CommissionCompositionAndRules.expected .established .established = .established ∧
    art7CommissionCompositionAndRules.expected .established .negated = .negated ∧
    art7CommissionCompositionAndRules.expected .established .undetermined = .undetermined := by decide

theorem art7_commission_composition_and_rules_established_iff (commissionCompositionAndWorkingRules : FactStatus) (prescribedByStateCouncil : FactStatus) :
    art7CommissionCompositionAndRules.expected commissionCompositionAndWorkingRules prescribedByStateCouncil = .established ↔ (commissionCompositionAndWorkingRules = .established ∧ prescribedByStateCouncil = .established) := by
  cases commissionCompositionAndWorkingRules <;> cases prescribedByStateCouncil <;> decide

theorem art7_commission_composition_and_rules_negated_iff (commissionCompositionAndWorkingRules : FactStatus) (prescribedByStateCouncil : FactStatus) :
    art7CommissionCompositionAndRules.expected commissionCompositionAndWorkingRules prescribedByStateCouncil = .negated ↔ (commissionCompositionAndWorkingRules = .negated ∨ prescribedByStateCouncil = .negated) := by
  cases commissionCompositionAndWorkingRules <;> cases prescribedByStateCouncil <;> decide

theorem art7_commission_composition_and_rules_provision_article : art7CommissionCompositionAndRules.provision.article = .ordinary 7 := by decide

theorem art8_confidentiality_duty_and_disclosure_bar_states :
    (art8ConfidentialityDutyAndDisclosureBar.expected .established .established .established).1 = .established ∧ (art8ConfidentialityDutyAndDisclosureBar.expected .established .established .established).2 = .established ∧
    (art8ConfidentialityDutyAndDisclosureBar.expected .established .negated .established).1 = .negated ∧ (art8ConfidentialityDutyAndDisclosureBar.expected .established .negated .established).2 = .established ∧
    (art8ConfidentialityDutyAndDisclosureBar.expected .established .undetermined .established).1 = .undetermined ∧ (art8ConfidentialityDutyAndDisclosureBar.expected .established .undetermined .established).2 = .established ∧
    (art8ConfidentialityDutyAndDisclosureBar.expected .established .established .undetermined).1 = .established ∧ (art8ConfidentialityDutyAndDisclosureBar.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art8_confidentiality_duty_and_disclosure_bar_components_distinct :
    (art8ConfidentialityDutyAndDisclosureBar.expected .established .established .negated).1 = .established ∧ (art8ConfidentialityDutyAndDisclosureBar.expected .established .established .negated).2 = .negated := by decide

theorem art8_confidentiality_duty_and_disclosure_bar_gate_undetermined_witness :
    (art8ConfidentialityDutyAndDisclosureBar.expected .undetermined .established .established).1 = .undetermined ∧ (art8ConfidentialityDutyAndDisclosureBar.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art8_confidentiality_duty_and_disclosure_bar_provision_article : art8ConfidentialityDutyAndDisclosureBar.provision.article = .ordinary 8 := by decide

theorem art9_tariff_item_composition_states :
    art9TariffItemComposition.expected .established .established .established = .established ∧
    art9TariffItemComposition.expected .established .established .negated = .negated ∧
    art9TariffItemComposition.expected .established .established .undetermined = .undetermined := by decide

theorem art9_tariff_item_composition_established_iff (tariffLineCode : FactStatus) (scheduleHeadingsAndNotes : FactStatus) (tariffItemComposedOfThese : FactStatus) :
    art9TariffItemComposition.expected tariffLineCode scheduleHeadingsAndNotes tariffItemComposedOfThese = .established ↔ ((tariffLineCode = .established ∨ scheduleHeadingsAndNotes = .established) ∧ tariffItemComposedOfThese = .established) := by
  cases tariffLineCode <;> cases scheduleHeadingsAndNotes <;> cases tariffItemComposedOfThese <;> decide

theorem art9_tariff_item_composition_negated_iff (tariffLineCode : FactStatus) (scheduleHeadingsAndNotes : FactStatus) (tariffItemComposedOfThese : FactStatus) :
    art9TariffItemComposition.expected tariffLineCode scheduleHeadingsAndNotes tariffItemComposedOfThese = .negated ↔ ((tariffLineCode = .established ∨ scheduleHeadingsAndNotes = .established) ∧ tariffItemComposedOfThese = .negated) := by
  cases tariffLineCode <;> cases scheduleHeadingsAndNotes <;> cases tariffItemComposedOfThese <;> decide

theorem art9_tariff_item_composition_gate_undetermined_witness :
    art9TariffItemComposition.expected .established .undetermined .established = .established ∧
    art9TariffItemComposition.expected .undetermined .established .established = .established ∧
    art9TariffItemComposition.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art9_tariff_item_composition_provision_article : art9TariffItemComposition.provision.article = .ordinary 9 := by decide

theorem art9_goods_classification_rules_states :
    art9GoodsClassificationRules.expected .established .established .established = .established ∧
    art9GoodsClassificationRules.expected .established .established .negated = .negated ∧
    art9GoodsClassificationRules.expected .established .established .undetermined = .undetermined := by decide

theorem art9_goods_classification_rules_established_iff (importExportGoodsClassification : FactStatus) (determinedUnderScheduleHeadingsGeneralRulesAndNotes : FactStatus) (classifiedIntoCorrespondingTariffLine : FactStatus) :
    art9GoodsClassificationRules.expected importExportGoodsClassification determinedUnderScheduleHeadingsGeneralRulesAndNotes classifiedIntoCorrespondingTariffLine = .established ↔ ((importExportGoodsClassification = .established ∧ determinedUnderScheduleHeadingsGeneralRulesAndNotes = .established) ∧ classifiedIntoCorrespondingTariffLine = .established) := by
  cases importExportGoodsClassification <;> cases determinedUnderScheduleHeadingsGeneralRulesAndNotes <;> cases classifiedIntoCorrespondingTariffLine <;> decide

theorem art9_goods_classification_rules_negated_iff (importExportGoodsClassification : FactStatus) (determinedUnderScheduleHeadingsGeneralRulesAndNotes : FactStatus) (classifiedIntoCorrespondingTariffLine : FactStatus) :
    art9GoodsClassificationRules.expected importExportGoodsClassification determinedUnderScheduleHeadingsGeneralRulesAndNotes classifiedIntoCorrespondingTariffLine = .negated ↔ ((importExportGoodsClassification = .established ∧ determinedUnderScheduleHeadingsGeneralRulesAndNotes = .established) ∧ classifiedIntoCorrespondingTariffLine = .negated) := by
  cases importExportGoodsClassification <;> cases determinedUnderScheduleHeadingsGeneralRulesAndNotes <;> cases classifiedIntoCorrespondingTariffLine <;> decide

theorem art9_goods_classification_rules_gate_undetermined_witness :
    art9GoodsClassificationRules.expected .established .undetermined .established = .undetermined ∧
    art9GoodsClassificationRules.expected .undetermined .established .established = .undetermined ∧
    art9GoodsClassificationRules.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art9_goods_classification_rules_provision_article : art9GoodsClassificationRules.provision.article = .ordinary 9 := by decide

theorem art9_commission_proposal_for_item_adjustment_states :
    art9CommissionProposalForItemAdjustment.expected .established .established .established = .established ∧
    art9CommissionProposalForItemAdjustment.expected .established .established .negated = .negated ∧
    art9CommissionProposalForItemAdjustment.expected .established .established .undetermined = .undetermined := by decide

theorem art9_commission_proposal_for_item_adjustment_established_iff (actualNeedToAdjustTariffItemsAndApplicableRules : FactStatus) (commissionProposesAdjustment : FactStatus) (stateCouncilApprovalBeforeIssuanceAndImplementation : FactStatus) :
    art9CommissionProposalForItemAdjustment.expected actualNeedToAdjustTariffItemsAndApplicableRules commissionProposesAdjustment stateCouncilApprovalBeforeIssuanceAndImplementation = .established ↔ ((actualNeedToAdjustTariffItemsAndApplicableRules = .established ∧ commissionProposesAdjustment = .established) ∧ stateCouncilApprovalBeforeIssuanceAndImplementation = .established) := by
  cases actualNeedToAdjustTariffItemsAndApplicableRules <;> cases commissionProposesAdjustment <;> cases stateCouncilApprovalBeforeIssuanceAndImplementation <;> decide

theorem art9_commission_proposal_for_item_adjustment_negated_iff (actualNeedToAdjustTariffItemsAndApplicableRules : FactStatus) (commissionProposesAdjustment : FactStatus) (stateCouncilApprovalBeforeIssuanceAndImplementation : FactStatus) :
    art9CommissionProposalForItemAdjustment.expected actualNeedToAdjustTariffItemsAndApplicableRules commissionProposesAdjustment stateCouncilApprovalBeforeIssuanceAndImplementation = .negated ↔ ((actualNeedToAdjustTariffItemsAndApplicableRules = .established ∧ commissionProposesAdjustment = .established) ∧ stateCouncilApprovalBeforeIssuanceAndImplementation = .negated) := by
  cases actualNeedToAdjustTariffItemsAndApplicableRules <;> cases commissionProposesAdjustment <;> cases stateCouncilApprovalBeforeIssuanceAndImplementation <;> decide

theorem art9_commission_proposal_for_item_adjustment_gate_undetermined_witness :
    art9CommissionProposalForItemAdjustment.expected .undetermined .established .established = .undetermined ∧
    art9CommissionProposalForItemAdjustment.expected .established .undetermined .established = .undetermined ∧
    art9CommissionProposalForItemAdjustment.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art9_commission_proposal_for_item_adjustment_provision_article : art9CommissionProposalForItemAdjustment.provision.article = .ordinary 9 := by decide

theorem art10_import_tariff_rate_categories_states :
    art10ImportTariffRateCategories.expected .established .established = .established ∧
    art10ImportTariffRateCategories.expected .established .negated = .negated ∧
    art10ImportTariffRateCategories.expected .established .undetermined = .undetermined := by decide

theorem art10_import_tariff_rate_categories_established_iff (importTariffApplicable : FactStatus) (mfnAgreementPreferentialAndOrdinaryRatesSetByLaw : FactStatus) :
    art10ImportTariffRateCategories.expected importTariffApplicable mfnAgreementPreferentialAndOrdinaryRatesSetByLaw = .established ↔ (importTariffApplicable = .established ∧ mfnAgreementPreferentialAndOrdinaryRatesSetByLaw = .established) := by
  cases importTariffApplicable <;> cases mfnAgreementPreferentialAndOrdinaryRatesSetByLaw <;> decide

theorem art10_import_tariff_rate_categories_negated_iff (importTariffApplicable : FactStatus) (mfnAgreementPreferentialAndOrdinaryRatesSetByLaw : FactStatus) :
    art10ImportTariffRateCategories.expected importTariffApplicable mfnAgreementPreferentialAndOrdinaryRatesSetByLaw = .negated ↔ (importTariffApplicable = .established ∧ mfnAgreementPreferentialAndOrdinaryRatesSetByLaw = .negated) := by
  cases importTariffApplicable <;> cases mfnAgreementPreferentialAndOrdinaryRatesSetByLaw <;> decide

theorem art10_import_tariff_rate_categories_gate_undetermined_witness :
    art10ImportTariffRateCategories.expected .undetermined .established = .undetermined := by decide

theorem art10_import_tariff_rate_categories_provision_article : art10ImportTariffRateCategories.provision.article = .ordinary 10 := by decide

theorem art10_export_tariff_rate_states :
    art10ExportTariffRate.expected .established .established = .established ∧
    art10ExportTariffRate.expected .established .negated = .negated ∧
    art10ExportTariffRate.expected .established .undetermined = .undetermined := by decide

theorem art10_export_tariff_rate_established_iff (exportTariffApplicable : FactStatus) (exportRateSetByLaw : FactStatus) :
    art10ExportTariffRate.expected exportTariffApplicable exportRateSetByLaw = .established ↔ (exportTariffApplicable = .established ∧ exportRateSetByLaw = .established) := by
  cases exportTariffApplicable <;> cases exportRateSetByLaw <;> decide

theorem art10_export_tariff_rate_negated_iff (exportTariffApplicable : FactStatus) (exportRateSetByLaw : FactStatus) :
    art10ExportTariffRate.expected exportTariffApplicable exportRateSetByLaw = .negated ↔ (exportTariffApplicable = .established ∧ exportRateSetByLaw = .negated) := by
  cases exportTariffApplicable <;> cases exportRateSetByLaw <;> decide

theorem art10_export_tariff_rate_gate_undetermined_witness :
    art10ExportTariffRate.expected .undetermined .established = .undetermined := by decide

theorem art10_export_tariff_rate_provision_article : art10ExportTariffRate.provision.article = .ordinary 10 := by decide

theorem art10_tariff_quota_rate_states :
    art10TariffQuotaRate.expected .established .established = .established ∧
    art10TariffQuotaRate.expected .established .negated = .negated ∧
    art10TariffQuotaRate.expected .established .undetermined = .undetermined := by decide

theorem art10_tariff_quota_rate_established_iff (goodsSubjectToTariffQuotaManagement : FactStatus) (tariffQuotaRateSetByLaw : FactStatus) :
    art10TariffQuotaRate.expected goodsSubjectToTariffQuotaManagement tariffQuotaRateSetByLaw = .established ↔ (goodsSubjectToTariffQuotaManagement = .established ∧ tariffQuotaRateSetByLaw = .established) := by
  cases goodsSubjectToTariffQuotaManagement <;> cases tariffQuotaRateSetByLaw <;> decide

theorem art10_tariff_quota_rate_negated_iff (goodsSubjectToTariffQuotaManagement : FactStatus) (tariffQuotaRateSetByLaw : FactStatus) :
    art10TariffQuotaRate.expected goodsSubjectToTariffQuotaManagement tariffQuotaRateSetByLaw = .negated ↔ (goodsSubjectToTariffQuotaManagement = .established ∧ tariffQuotaRateSetByLaw = .negated) := by
  cases goodsSubjectToTariffQuotaManagement <;> cases tariffQuotaRateSetByLaw <;> decide

theorem art10_tariff_quota_rate_gate_undetermined_witness :
    art10TariffQuotaRate.expected .undetermined .established = .undetermined := by decide

theorem art10_tariff_quota_rate_provision_article : art10TariffQuotaRate.provision.article = .ordinary 10 := by decide

theorem art10_interim_rate_permission_states :
    art10InterimRatePermission.expected .established .established .established = .established ∧
    art10InterimRatePermission.expected .established .established .negated = .negated ∧
    art10InterimRatePermission.expected .established .established .undetermined = .undetermined := by decide

theorem art10_interim_rate_permission_established_iff (importExportGoods : FactStatus) (withinSpecifiedPeriod : FactStatus) (interimRateMayBeApplied : FactStatus) :
    art10InterimRatePermission.expected importExportGoods withinSpecifiedPeriod interimRateMayBeApplied = .established ↔ ((importExportGoods = .established ∧ withinSpecifiedPeriod = .established) ∧ interimRateMayBeApplied = .established) := by
  cases importExportGoods <;> cases withinSpecifiedPeriod <;> cases interimRateMayBeApplied <;> decide

theorem art10_interim_rate_permission_negated_iff (importExportGoods : FactStatus) (withinSpecifiedPeriod : FactStatus) (interimRateMayBeApplied : FactStatus) :
    art10InterimRatePermission.expected importExportGoods withinSpecifiedPeriod interimRateMayBeApplied = .negated ↔ ((importExportGoods = .established ∧ withinSpecifiedPeriod = .established) ∧ interimRateMayBeApplied = .negated) := by
  cases importExportGoods <;> cases withinSpecifiedPeriod <;> cases interimRateMayBeApplied <;> decide

theorem art10_interim_rate_permission_gate_undetermined_witness :
    art10InterimRatePermission.expected .undetermined .established .established = .undetermined ∧
    art10InterimRatePermission.expected .established .undetermined .established = .undetermined ∧
    art10InterimRatePermission.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art10_interim_rate_permission_provision_article : art10InterimRatePermission.provision.article = .ordinary 10 := by decide

theorem art15_rate_adjustment_procedure_states :
    art15RateAdjustmentProcedure.expected .established .established = .established ∧
    art15RateAdjustmentProcedure.expected .established .negated = .negated ∧
    art15RateAdjustmentProcedure.expected .established .undetermined = .undetermined := by decide

theorem art15_rate_adjustment_procedure_established_iff (tariffRateAdjustment : FactStatus) (followsParagraphsOneToFourProcedures : FactStatus) :
    art15RateAdjustmentProcedure.expected tariffRateAdjustment followsParagraphsOneToFourProcedures = .established ↔ (tariffRateAdjustment = .established ∧ followsParagraphsOneToFourProcedures = .established) := by
  cases tariffRateAdjustment <;> cases followsParagraphsOneToFourProcedures <;> decide

theorem art15_rate_adjustment_procedure_negated_iff (tariffRateAdjustment : FactStatus) (followsParagraphsOneToFourProcedures : FactStatus) :
    art15RateAdjustmentProcedure.expected tariffRateAdjustment followsParagraphsOneToFourProcedures = .negated ↔ (tariffRateAdjustment = .established ∧ followsParagraphsOneToFourProcedures = .negated) := by
  cases tariffRateAdjustment <;> cases followsParagraphsOneToFourProcedures <;> decide

theorem art15_rate_adjustment_procedure_gate_undetermined_witness :
    art15RateAdjustmentProcedure.expected .undetermined .established = .undetermined := by decide

theorem art15_rate_adjustment_procedure_provision_article : art15RateAdjustmentProcedure.provision.article = .ordinary 15 := by decide

theorem art15_agreement_rate_implementation_states :
    art15AgreementRateImplementation.expected .established .established .established = .established ∧
    art15AgreementRateImplementation.expected .established .established .negated = .negated ∧
    art15AgreementRateImplementation.expected .established .established .undetermined = .undetermined := by decide

theorem art15_agreement_rate_implementation_established_iff (agreementRate : FactStatus) (treatyOrAgreementRatificationOrApprovalProcedureCompleted : FactStatus) (commissionOrganisesImplementation : FactStatus) :
    art15AgreementRateImplementation.expected agreementRate treatyOrAgreementRatificationOrApprovalProcedureCompleted commissionOrganisesImplementation = .established ↔ ((agreementRate = .established ∧ treatyOrAgreementRatificationOrApprovalProcedureCompleted = .established) ∧ commissionOrganisesImplementation = .established) := by
  cases agreementRate <;> cases treatyOrAgreementRatificationOrApprovalProcedureCompleted <;> cases commissionOrganisesImplementation <;> decide

theorem art15_agreement_rate_implementation_negated_iff (agreementRate : FactStatus) (treatyOrAgreementRatificationOrApprovalProcedureCompleted : FactStatus) (commissionOrganisesImplementation : FactStatus) :
    art15AgreementRateImplementation.expected agreementRate treatyOrAgreementRatificationOrApprovalProcedureCompleted commissionOrganisesImplementation = .negated ↔ ((agreementRate = .established ∧ treatyOrAgreementRatificationOrApprovalProcedureCompleted = .established) ∧ commissionOrganisesImplementation = .negated) := by
  cases agreementRate <;> cases treatyOrAgreementRatificationOrApprovalProcedureCompleted <;> cases commissionOrganisesImplementation <;> decide

theorem art15_agreement_rate_implementation_gate_undetermined_witness :
    art15AgreementRateImplementation.expected .undetermined .established .established = .undetermined ∧
    art15AgreementRateImplementation.expected .established .undetermined .established = .undetermined ∧
    art15AgreementRateImplementation.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art15_agreement_rate_implementation_provision_article : art15AgreementRateImplementation.provision.article = .ordinary 15 := by decide

theorem art15_interim_rate_scope_decision_states :
    art15InterimRateScopeDecision.expected .established .established = .established ∧
    art15InterimRateScopeDecision.expected .established .negated = .negated ∧
    art15InterimRateScopeDecision.expected .established .undetermined = .undetermined := by decide

theorem art15_interim_rate_scope_decision_established_iff (goodsScopeRateAndPeriodOfInterimRate : FactStatus) (decidedByTariffCommission : FactStatus) :
    art15InterimRateScopeDecision.expected goodsScopeRateAndPeriodOfInterimRate decidedByTariffCommission = .established ↔ (goodsScopeRateAndPeriodOfInterimRate = .established ∧ decidedByTariffCommission = .established) := by
  cases goodsScopeRateAndPeriodOfInterimRate <;> cases decidedByTariffCommission <;> decide

theorem art15_interim_rate_scope_decision_negated_iff (goodsScopeRateAndPeriodOfInterimRate : FactStatus) (decidedByTariffCommission : FactStatus) :
    art15InterimRateScopeDecision.expected goodsScopeRateAndPeriodOfInterimRate decidedByTariffCommission = .negated ↔ (goodsScopeRateAndPeriodOfInterimRate = .established ∧ decidedByTariffCommission = .negated) := by
  cases goodsScopeRateAndPeriodOfInterimRate <;> cases decidedByTariffCommission <;> decide

theorem art15_interim_rate_scope_decision_gate_undetermined_witness :
    art15InterimRateScopeDecision.expected .undetermined .established = .undetermined := by decide

theorem art15_interim_rate_scope_decision_provision_article : art15InterimRateScopeDecision.provision.article = .ordinary 15 := by decide

theorem art15_technical_conversion_proposal_states :
    art15TechnicalConversionProposal.expected .established .established .established = .established ∧
    art15TechnicalConversionProposal.expected .established .established .negated = .negated ∧
    art15TechnicalConversionProposal.expected .established .established .undetermined = .undetermined := by decide

theorem art15_technical_conversion_proposal_established_iff (rateTechnicalConversionRelatedToTariffItemAdjustment : FactStatus) (commissionProposesTechnicalConversion : FactStatus) (stateCouncilApprovalBeforeImplementation : FactStatus) :
    art15TechnicalConversionProposal.expected rateTechnicalConversionRelatedToTariffItemAdjustment commissionProposesTechnicalConversion stateCouncilApprovalBeforeImplementation = .established ↔ ((rateTechnicalConversionRelatedToTariffItemAdjustment = .established ∧ commissionProposesTechnicalConversion = .established) ∧ stateCouncilApprovalBeforeImplementation = .established) := by
  cases rateTechnicalConversionRelatedToTariffItemAdjustment <;> cases commissionProposesTechnicalConversion <;> cases stateCouncilApprovalBeforeImplementation <;> decide

theorem art15_technical_conversion_proposal_negated_iff (rateTechnicalConversionRelatedToTariffItemAdjustment : FactStatus) (commissionProposesTechnicalConversion : FactStatus) (stateCouncilApprovalBeforeImplementation : FactStatus) :
    art15TechnicalConversionProposal.expected rateTechnicalConversionRelatedToTariffItemAdjustment commissionProposesTechnicalConversion stateCouncilApprovalBeforeImplementation = .negated ↔ ((rateTechnicalConversionRelatedToTariffItemAdjustment = .established ∧ commissionProposesTechnicalConversion = .established) ∧ stateCouncilApprovalBeforeImplementation = .negated) := by
  cases rateTechnicalConversionRelatedToTariffItemAdjustment <;> cases commissionProposesTechnicalConversion <;> cases stateCouncilApprovalBeforeImplementation <;> decide

theorem art15_technical_conversion_proposal_gate_undetermined_witness :
    art15TechnicalConversionProposal.expected .established .undetermined .established = .undetermined ∧
    art15TechnicalConversionProposal.expected .undetermined .established .established = .undetermined ∧
    art15TechnicalConversionProposal.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art15_technical_conversion_proposal_provision_article : art15TechnicalConversionProposal.provision.article = .ordinary 15 := by decide

theorem art15_commission_publication_states :
    art15CommissionPublication.expected .established .established = .established ∧
    art15CommissionPublication.expected .established .negated = .negated ∧
    art15CommissionPublication.expected .established .undetermined = .undetermined := by decide

theorem art15_commission_publication_established_iff (ratesAdjustedUnderPrecedingFourParagraphs : FactStatus) (commissionPublishesAdjustedRates : FactStatus) :
    art15CommissionPublication.expected ratesAdjustedUnderPrecedingFourParagraphs commissionPublishesAdjustedRates = .established ↔ (ratesAdjustedUnderPrecedingFourParagraphs = .established ∧ commissionPublishesAdjustedRates = .established) := by
  cases ratesAdjustedUnderPrecedingFourParagraphs <;> cases commissionPublishesAdjustedRates <;> decide

theorem art15_commission_publication_negated_iff (ratesAdjustedUnderPrecedingFourParagraphs : FactStatus) (commissionPublishesAdjustedRates : FactStatus) :
    art15CommissionPublication.expected ratesAdjustedUnderPrecedingFourParagraphs commissionPublishesAdjustedRates = .negated ↔ (ratesAdjustedUnderPrecedingFourParagraphs = .established ∧ commissionPublishesAdjustedRates = .negated) := by
  cases ratesAdjustedUnderPrecedingFourParagraphs <;> cases commissionPublishesAdjustedRates <;> decide

theorem art15_commission_publication_gate_undetermined_witness :
    art15CommissionPublication.expected .undetermined .established = .undetermined := by decide

theorem art15_commission_publication_provision_article : art15CommissionPublication.provision.article = .ordinary 15 := by decide

theorem art16_trade_remedy_rate_referral_states :
    art16TradeRemedyRateReferral.expected .established .established = .established ∧
    art16TradeRemedyRateReferral.expected .established .negated = .negated ∧
    art16TradeRemedyRateReferral.expected .established .undetermined = .undetermined := by decide

theorem art16_trade_remedy_rate_referral_established_iff (antidumpingCountervailingOrSafeguardTariffLawfullyLevied : FactStatus) (rateApplicationFollowsTradeRemedyLawsAndRegulations : FactStatus) :
    art16TradeRemedyRateReferral.expected antidumpingCountervailingOrSafeguardTariffLawfullyLevied rateApplicationFollowsTradeRemedyLawsAndRegulations = .established ↔ (antidumpingCountervailingOrSafeguardTariffLawfullyLevied = .established ∧ rateApplicationFollowsTradeRemedyLawsAndRegulations = .established) := by
  cases antidumpingCountervailingOrSafeguardTariffLawfullyLevied <;> cases rateApplicationFollowsTradeRemedyLawsAndRegulations <;> decide

theorem art16_trade_remedy_rate_referral_negated_iff (antidumpingCountervailingOrSafeguardTariffLawfullyLevied : FactStatus) (rateApplicationFollowsTradeRemedyLawsAndRegulations : FactStatus) :
    art16TradeRemedyRateReferral.expected antidumpingCountervailingOrSafeguardTariffLawfullyLevied rateApplicationFollowsTradeRemedyLawsAndRegulations = .negated ↔ (antidumpingCountervailingOrSafeguardTariffLawfullyLevied = .established ∧ rateApplicationFollowsTradeRemedyLawsAndRegulations = .negated) := by
  cases antidumpingCountervailingOrSafeguardTariffLawfullyLevied <;> cases rateApplicationFollowsTradeRemedyLawsAndRegulations <;> decide

theorem art16_trade_remedy_rate_referral_gate_undetermined_witness :
    art16TradeRemedyRateReferral.expected .undetermined .established = .undetermined := by decide

theorem art16_trade_remedy_rate_referral_provision_article : art16TradeRemedyRateReferral.provision.article = .ordinary 16 := by decide

theorem art17_reciprocity_measure_proposal_states :
    art17ReciprocityMeasureProposal.expected .established .established .established = .established ∧
    art17ReciprocityMeasureProposal.expected .established .established .negated = .negated ∧
    art17ReciprocityMeasureProposal.expected .established .established .undetermined = .undetermined := by decide

theorem art17_reciprocity_measure_proposal_established_iff (countryOrRegionFailsMfnOrTariffPreferenceTreatyClause : FactStatus) (commissionProposesReciprocalMeasure : FactStatus) (stateCouncilApprovalBeforeImplementation : FactStatus) :
    art17ReciprocityMeasureProposal.expected countryOrRegionFailsMfnOrTariffPreferenceTreatyClause commissionProposesReciprocalMeasure stateCouncilApprovalBeforeImplementation = .established ↔ ((countryOrRegionFailsMfnOrTariffPreferenceTreatyClause = .established ∧ commissionProposesReciprocalMeasure = .established) ∧ stateCouncilApprovalBeforeImplementation = .established) := by
  cases countryOrRegionFailsMfnOrTariffPreferenceTreatyClause <;> cases commissionProposesReciprocalMeasure <;> cases stateCouncilApprovalBeforeImplementation <;> decide

theorem art17_reciprocity_measure_proposal_negated_iff (countryOrRegionFailsMfnOrTariffPreferenceTreatyClause : FactStatus) (commissionProposesReciprocalMeasure : FactStatus) (stateCouncilApprovalBeforeImplementation : FactStatus) :
    art17ReciprocityMeasureProposal.expected countryOrRegionFailsMfnOrTariffPreferenceTreatyClause commissionProposesReciprocalMeasure stateCouncilApprovalBeforeImplementation = .negated ↔ ((countryOrRegionFailsMfnOrTariffPreferenceTreatyClause = .established ∧ commissionProposesReciprocalMeasure = .established) ∧ stateCouncilApprovalBeforeImplementation = .negated) := by
  cases countryOrRegionFailsMfnOrTariffPreferenceTreatyClause <;> cases commissionProposesReciprocalMeasure <;> cases stateCouncilApprovalBeforeImplementation <;> decide

theorem art17_reciprocity_measure_proposal_gate_undetermined_witness :
    art17ReciprocityMeasureProposal.expected .established .undetermined .established = .undetermined ∧
    art17ReciprocityMeasureProposal.expected .undetermined .established .established = .undetermined ∧
    art17ReciprocityMeasureProposal.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art17_reciprocity_measure_proposal_provision_article : art17ReciprocityMeasureProposal.provision.article = .ordinary 17 := by decide

theorem art18_retaliatory_tariff_measure_states :
    art18RetaliatoryTariffMeasure.expected .established .established .established = .established ∧
    art18RetaliatoryTariffMeasure.expected .established .established .negated = .negated ∧
    art18RetaliatoryTariffMeasure.expected .established .established .undetermined = .undetermined := by decide

theorem art18_retaliatory_tariff_measure_established_iff (countryOrRegionViolatesTreatyAndAdoptsTradeRestrictiveMeasures : FactStatus) (goodsOriginatingInThatCountryOrRegion : FactStatus) (retaliatoryTariffMayBeLevied : FactStatus) :
    art18RetaliatoryTariffMeasure.expected countryOrRegionViolatesTreatyAndAdoptsTradeRestrictiveMeasures goodsOriginatingInThatCountryOrRegion retaliatoryTariffMayBeLevied = .established ↔ ((countryOrRegionViolatesTreatyAndAdoptsTradeRestrictiveMeasures = .established ∧ goodsOriginatingInThatCountryOrRegion = .established) ∧ retaliatoryTariffMayBeLevied = .established) := by
  cases countryOrRegionViolatesTreatyAndAdoptsTradeRestrictiveMeasures <;> cases goodsOriginatingInThatCountryOrRegion <;> cases retaliatoryTariffMayBeLevied <;> decide

theorem art18_retaliatory_tariff_measure_negated_iff (countryOrRegionViolatesTreatyAndAdoptsTradeRestrictiveMeasures : FactStatus) (goodsOriginatingInThatCountryOrRegion : FactStatus) (retaliatoryTariffMayBeLevied : FactStatus) :
    art18RetaliatoryTariffMeasure.expected countryOrRegionViolatesTreatyAndAdoptsTradeRestrictiveMeasures goodsOriginatingInThatCountryOrRegion retaliatoryTariffMayBeLevied = .negated ↔ ((countryOrRegionViolatesTreatyAndAdoptsTradeRestrictiveMeasures = .established ∧ goodsOriginatingInThatCountryOrRegion = .established) ∧ retaliatoryTariffMayBeLevied = .negated) := by
  cases countryOrRegionViolatesTreatyAndAdoptsTradeRestrictiveMeasures <;> cases goodsOriginatingInThatCountryOrRegion <;> cases retaliatoryTariffMayBeLevied <;> decide

theorem art18_retaliatory_tariff_measure_gate_undetermined_witness :
    art18RetaliatoryTariffMeasure.expected .undetermined .established .established = .undetermined ∧
    art18RetaliatoryTariffMeasure.expected .established .undetermined .established = .undetermined ∧
    art18RetaliatoryTariffMeasure.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art18_retaliatory_tariff_measure_provision_article : art18RetaliatoryTariffMeasure.provision.article = .ordinary 18 := by decide

theorem art18_retaliatory_tariff_scope_approval_states :
    art18RetaliatoryTariffScopeApproval.expected .established .established = .established ∧
    art18RetaliatoryTariffScopeApproval.expected .established .negated = .negated ∧
    art18RetaliatoryTariffScopeApproval.expected .established .undetermined = .undetermined := by decide

theorem art18_retaliatory_tariff_scope_approval_established_iff (goodsScopeCountryRatePeriodAndLevyMeasuresOfRetaliatoryTariff : FactStatus) (commissionProposesAndStateCouncilApprovesBeforeImplementation : FactStatus) :
    art18RetaliatoryTariffScopeApproval.expected goodsScopeCountryRatePeriodAndLevyMeasuresOfRetaliatoryTariff commissionProposesAndStateCouncilApprovesBeforeImplementation = .established ↔ (goodsScopeCountryRatePeriodAndLevyMeasuresOfRetaliatoryTariff = .established ∧ commissionProposesAndStateCouncilApprovesBeforeImplementation = .established) := by
  cases goodsScopeCountryRatePeriodAndLevyMeasuresOfRetaliatoryTariff <;> cases commissionProposesAndStateCouncilApprovesBeforeImplementation <;> decide

theorem art18_retaliatory_tariff_scope_approval_negated_iff (goodsScopeCountryRatePeriodAndLevyMeasuresOfRetaliatoryTariff : FactStatus) (commissionProposesAndStateCouncilApprovesBeforeImplementation : FactStatus) :
    art18RetaliatoryTariffScopeApproval.expected goodsScopeCountryRatePeriodAndLevyMeasuresOfRetaliatoryTariff commissionProposesAndStateCouncilApprovesBeforeImplementation = .negated ↔ (goodsScopeCountryRatePeriodAndLevyMeasuresOfRetaliatoryTariff = .established ∧ commissionProposesAndStateCouncilApprovesBeforeImplementation = .negated) := by
  cases goodsScopeCountryRatePeriodAndLevyMeasuresOfRetaliatoryTariff <;> cases commissionProposesAndStateCouncilApprovesBeforeImplementation <;> decide

theorem art18_retaliatory_tariff_scope_approval_gate_undetermined_witness :
    art18RetaliatoryTariffScopeApproval.expected .undetermined .established = .undetermined := by decide

theorem art18_retaliatory_tariff_scope_approval_provision_article : art18RetaliatoryTariffScopeApproval.provision.article = .ordinary 18 := by decide

end CnLaw.Semantics.Economic.CustomsDuty.GeneralProvisionsAndTariffRates
