import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国增值税法》第25、26、28—38条 · 税收优惠专项政策与征收管理及附则
2024-12-25 第十四届全国人民代表大会常务委员会第十三次会议通过，2026-01-01 施行，
共 38 条、六章。edition 取 2024-12-25、effective 取 2026-01-01，与
corpus/national/cn_05_067/source.json（kind consolidated_edition、mirror_commit 8cfb75cf）及
reports/national_300_skeleton_index.json 一致；本区间条号自 2024 年制定以来无位移，无旧版条号陷阱。
官方法条全文（国家税务总局政策法规库 fgk.chinatax.gov.cn）与仓库固定镜像
CnLawNational.N.Economic.S067（i_36—i_59 对应 s_25—s_38，60 款规范节点／80 条霍菲尔德规范）
及 corpus/national/cn_05_067/articles 逐条双向核对；source.quotation 均为镜像记录逐字子串。

本模块落入既有唯一权威目录 CnLaw/Semantics/Economic/ValueAddedTax，覆盖第四章税收优惠后段
第25、26条（国务院专项优惠授权与评估调整、兼营优惠项目单独核算）、第五章征收管理第28—37条
（纳税义务发生时间、纳税地点、计税期间与申报期限、预缴、征收机关与信息共享、出口退免税、
发票、部门协助与转致条款）与第六章附则第38条的施行与废止边界。第27条放弃优惠与三十六个月限制
已由既有合并专题覆盖，故剔除；第34条第2款国家积极推广使用电子发票属倡导性条款、第38条属施行与
废止条款，按规范不立语义模型，逐条披露。同法既有登记分片覆盖第3、4、6、8、9、10、11、12、14、21、23条，
本专题区间与之零重叠；第1—24条、第27条不在本专题范围。

所有未核实事实用 CnLaw.Kernel.Organization 的 FactStatus 三值表示，
合取由 negated 主导、析取由 established 主导（强克莱尼）；「可以」裁量授权与
「应当」羁束义务分列，禁止规范作恒等映射不以 .not 倒置，法定例外以独立门控表达，
授权、批准、认定与必要条作失败关闭门控且未获确证不越级，开放列举与兜底由外部事实核定，
范围外保持未定。第25条情形列举与适时标准、第28条三类时点与先开票优先、第29条六类申报地、
第30条四档计税期间与十五日起算锚点、第31条五日预缴与另有规定、第32条海关信息与计征办法、
第33条零税率适用与退免税办法、第34条发票种类与同等法律效力、第35条部门清单与职责范围、
第36/37条征管法与有关法律行政法规转致内容均由外部核定，本模块不硬编码天数、金额、比例、
税率或技术清单，不以裸 Nat 表达日期；多分量输出逐分量锁死，术语相对性按法按条按款限定作用域。
-/

namespace CnLaw.Semantics.Economic.ValueAddedTax.PreferentialPolicyAndCollectionAdministration
open CnLaw CnLaw.Organization

/-- 根据国民经济和社会发展的需要，国务院对支持小微企业发展、扶持重点产业、鼓励创新创业就业、公益事业捐赠等情形可以制定增值税专项优惠政策，报全国人民代表大会常务委员会备案 -/
@[legal_model] def art25StateCouncilSpecialPreferencePower : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 25) "1"
       "根据国民经济和社会发展的需要，国务院对支持小微企业发展、扶持重点产业、鼓励创新创业就业、公益事业捐赠等情形可以制定增值税专项优惠政策，报全国人民代表大会常务委员会备案。"
     methods := [.literal, .systematic]
     conclusion := "根据国民经济和社会发展的需要，国务院对支持小微企业发展、扶持重点产业、鼓励创新创业就业、公益事业捐赠等情形可以制定增值税专项优惠政策，报全国人民代表大会常务委员会备案"
     scopeNote := "「可以制定」为裁量授权非羁束义务；以国民经济社会发展需要与列举情形两项合取为失败关闭门控，制定与报全国人大常委会备案作并列合取、由 negated 主导。支持小微企业发展等情形与「等」属开放列举由外部核定，不臆断具体优惠内容；备案不编码为审批或效力要件，范围外保持未定。"
     externalFacts := ["根据国民经济和社会发展的需要", "支持小微企业发展、扶持重点产业、鼓励创新创业就业、公益事业捐赠等情形", "可以制定增值税专项优惠政策", "报全国人民代表大会常务委员会备案"] },
   fun nationalEconomicAndSocialDevelopmentNeed supportSmallMicroKeyIndustriesInnovationCharityEtc stateCouncilMakesSpecialVatPreferencePolicy filedWithNpcStandingCommitteeForRecord => if (nationalEconomicAndSocialDevelopmentNeed).and (supportSmallMicroKeyIndustriesInnovationCharityEtc) = .established then (stateCouncilMakesSpecialVatPreferencePolicy).and (filedWithNpcStandingCommitteeForRecord) else .undetermined⟩

/-- 国务院应当对增值税优惠政策适时开展评估、调整 -/
@[legal_model] def art25StateCouncilEvaluationAdjustmentDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 25) "2"
       "国务院应当对增值税优惠政策适时开展评估、调整。"
     methods := [.literal, .systematic]
     conclusion := "国务院应当对增值税优惠政策适时开展评估、调整"
     scopeNote := "「应当」适时开展评估、调整为羁束义务，与「适时」这一开放概念作并列合取、由 negated 主导；适时标准、评估周期与调整方式由外部核定，不硬编码天数或周期，也不把羁束义务弱化为可以。"
     externalFacts := ["国务院应当对增值税优惠政策适时开展评估、调整", "适时标准与评估调整方式由外部核定"] },
   fun stateCouncilEvaluatesAndAdjustsVatPreferences timelinessDeterminedExternally => (stateCouncilEvaluatesAndAdjustsVatPreferences).and (timelinessDeterminedExternally)⟩

/-- 纳税人兼营增值税优惠项目的，应当单独核算增值税优惠项目的销售额 -/
@[legal_model] def art26SeparateAccountingDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 26) "1"
       "纳税人兼营增值税优惠项目的，应当单独核算增值税优惠项目的销售额；"
     methods := [.literal, .systematic]
     conclusion := "纳税人兼营增值税优惠项目的，应当单独核算增值税优惠项目的销售额"
     scopeNote := "「应当单独核算」为羁束义务，以兼营增值税优惠项目为必要条失败关闭门控，必要条未获确证（未定或明确否定）时返回未定、不越级；优惠项目范围与销售额口径由外部核定，不臆断核算方法。"
     externalFacts := ["纳税人兼营增值税优惠项目", "应当单独核算增值税优惠项目的销售额"] },
   fun taxpayerConcurrentlyOperatesVatPreferenceItems separatelyAccountsSalesAmountOfPreferenceItems => if taxpayerConcurrentlyOperatesVatPreferenceItems = .established then separatelyAccountsSalesAmountOfPreferenceItems else .undetermined⟩

/-- 未单独核算的项目，不得享受税收优惠 -/
@[legal_model] def art26NoPreferenceWithoutSeparateAccounting : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 26) "1"
       "未单独核算的项目，不得享受税收优惠。"
     methods := [.literal, .systematic]
     conclusion := "未单独核算的项目，不得享受税收优惠"
     scopeNote := "「不得享受税收优惠」为禁止规范，作以未单独核算事实成立为触发的恒等映射，established 事实→established 禁止成立，不以 .not 倒置含义；仅及于未单独核算的项目，不外推为全部优惠丧失或处罚，范围外保持未定。"
     externalFacts := ["未单独核算的项目", "不得享受税收优惠"] },
   fun itemsNotSeparatelyAccounted barOnEnjoyingTaxPreference => if itemsNotSeparatelyAccounted = .established then barOnEnjoyingTaxPreference else .undetermined⟩

/-- （一）发生应税交易，纳税义务发生时间为收讫销售款项或者取得销售款项索取凭据的当日；先开具发票的，为开具发票的当日 -/
@[legal_model] def art28TaxLiabilityTimingTaxableTransaction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 28) "1"
       "（一）发生应税交易，纳税义务发生时间为收讫销售款项或者取得销售款项索取凭据的当日；先开具发票的，为开具发票的当日。"
     methods := [.literal, .systematic]
     conclusion := "（一）发生应税交易，纳税义务发生时间为收讫销售款项或者取得销售款项索取凭据的当日；先开具发票的，为开具发票的当日"
     scopeNote := "以发生应税交易与收讫销售款项或取得索取凭据当日（先开具发票的为开票当日）两项合取为失败关闭门控；三类并列时点与「先开具发票」优先顺序由外部核定，不硬编码天数、不以裸 Nat 表达日期，术语相对性限定本条第1款第（一）项。"
     externalFacts := ["发生应税交易", "收讫销售款项或者取得销售款项索取凭据的当日", "先开具发票的为开具发票的当日"] },
   fun taxableTransactionOccurs receiptOfPaymentOrVoucherOrEarlierInvoiceDate taxLiabilityArisesOnThatDay => if (taxableTransactionOccurs).and (receiptOfPaymentOrVoucherOrEarlierInvoiceDate) = .established then taxLiabilityArisesOnThatDay else .undetermined⟩

/-- （二）发生视同应税交易，纳税义务发生时间为完成视同应税交易的当日 -/
@[legal_model] def art28TimingDeemedTaxableTransaction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 28) "1"
       "（二）发生视同应税交易，纳税义务发生时间为完成视同应税交易的当日。"
     methods := [.literal, .systematic]
     conclusion := "（二）发生视同应税交易，纳税义务发生时间为完成视同应税交易的当日"
     scopeNote := "以发生视同应税交易与完成视同应税交易的当日两项合取为失败关闭门控；视同应税交易范围与完成日由外部核定，不据本项推断第（一）项的收款或开票时点，术语相对性限定本条第1款第（二）项。"
     externalFacts := ["发生视同应税交易", "完成视同应税交易的当日"] },
   fun deemedTaxableTransactionOccurs completionDayOfDeemedTransaction taxLiabilityArisesOnCompletionDay => if (deemedTaxableTransactionOccurs).and (completionDayOfDeemedTransaction) = .established then taxLiabilityArisesOnCompletionDay else .undetermined⟩

/-- （三）进口货物，纳税义务发生时间为货物报关进口的当日 -/
@[legal_model] def art28TimingImportedGoods : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 28) "1"
       "（三）进口货物，纳税义务发生时间为货物报关进口的当日。"
     methods := [.literal, .systematic]
     conclusion := "（三）进口货物，纳税义务发生时间为货物报关进口的当日"
     scopeNote := "以进口货物与货物报关进口的当日两项合取为失败关闭门控；报关进口日由外部核定，不硬编码天数、不以裸 Nat 表达日期，与第（一）（二）项按项分列不合并。"
     externalFacts := ["进口货物", "货物报关进口的当日"] },
   fun goodsImported customsDeclarationImportDay taxLiabilityArisesOnImportDeclarationDay => if (goodsImported).and (customsDeclarationImportDay) = .established then taxLiabilityArisesOnImportDeclarationDay else .undetermined⟩

/-- 增值税扣缴义务发生时间为纳税人增值税纳税义务发生的当日 -/
@[legal_model] def art28WithholdingTimingFollowsTaxpayer : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 28) "2"
       "增值税扣缴义务发生时间为纳税人增值税纳税义务发生的当日。"
     methods := [.literal, .systematic]
     conclusion := "增值税扣缴义务发生时间为纳税人增值税纳税义务发生的当日"
     scopeNote := "以纳税人增值税纳税义务发生为必要条失败关闭门控，扣缴义务发生时间为同一当日；第1款三类时点属条文转致由外部核定，本模型不臆造独立起算点、不把扣缴义务反推为纳税义务，术语相对性限定本条第2款。"
     externalFacts := ["纳税人增值税纳税义务发生的当日", "增值税扣缴义务发生时间为同一当日"] },
   fun taxpayerVatLiabilityArises withholdingLiabilityArisesOnSameDay => if taxpayerVatLiabilityArises = .established then withholdingLiabilityArisesOnSameDay else .undetermined⟩

/-- （一）有固定生产经营场所的纳税人，应当向其机构所在地或者居住地主管税务机关申报纳税 -/
@[legal_model] def art29FixedPlaceTaxpayerFilingLocation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 29) "1"
       "（一）有固定生产经营场所的纳税人，应当向其机构所在地或者居住地主管税务机关申报纳税。"
     methods := [.literal, .systematic]
     conclusion := "（一）有固定生产经营场所的纳税人，应当向其机构所在地或者居住地主管税务机关申报纳税"
     scopeNote := "「应当」申报纳税为羁束义务，以有固定生产经营场所为必要条失败关闭门控；机构所在地与居住地主管税务机关按主体相对性由外部核定，不建有限枚举，术语相对性限定本条第（一）项。"
     externalFacts := ["有固定生产经营场所的纳税人", "机构所在地或者居住地主管税务机关"] },
   fun fixedProductionOrBusinessPlace fileAtInstitutionOrResidenceAuthority => if fixedProductionOrBusinessPlace = .established then fileAtInstitutionOrResidenceAuthority else .undetermined⟩

/-- 总机构和分支机构不在同一县（市）的，应当分别向各自所在地的主管税务机关申报纳税；经省级以上财政、税务主管部门批准，可以由总机构汇总向总机构所在地的主管税务机关申报纳税 -/
@[legal_model] def art29BranchSeparateFilingAndApprovedConsolidation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 29) "1"
       "总机构和分支机构不在同一县（市）的，应当分别向各自所在地的主管税务机关申报纳税；经省级以上财政、税务主管部门批准，可以由总机构汇总向总机构所在地的主管税务机关申报纳税。"
     methods := [.literal, .systematic]
     conclusion := "总机构和分支机构不在同一县（市）的，应当分别向各自所在地的主管税务机关申报纳税；经省级以上财政、税务主管部门批准，可以由总机构汇总向总机构所在地的主管税务机关申报纳税"
     scopeNote := "两分量逐分量锁死：第一分量「应当分别申报」为羁束义务，以总分支机构不在同一县（市）为必要条失败关闭门控；第二分量「可以汇总申报」为裁量授权非义务，以省级以上财政、税务主管部门批准与不在同一县（市）两项合取为独立批准必要条且未获确证不越级。批准层级术语相对性限定本项，不把备案编码为审批。"
     externalFacts := ["总机构和分支机构不在同一县（市）", "应当分别向各自所在地的主管税务机关申报纳税", "经省级以上财政、税务主管部门批准", "可以由总机构汇总申报纳税"] },
   fun headAndBranchesInDifferentCounties separateFilingAtEachLocation approvalByProvincialOrHigherFiscalTaxAuthority consolidatedFilingAtHeadLocation => (if headAndBranchesInDifferentCounties = .established then separateFilingAtEachLocation else .undetermined, if (approvalByProvincialOrHigherFiscalTaxAuthority).and (headAndBranchesInDifferentCounties) = .established then consolidatedFilingAtHeadLocation else .undetermined)⟩

/-- （二）无固定生产经营场所的纳税人，应当向其应税交易发生地主管税务机关申报纳税；未申报纳税的，由其机构所在地或者居住地主管税务机关补征税款 -/
@[legal_model] def art29NoFixedPlaceFilingAndBackstop : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 29) "1"
       "（二）无固定生产经营场所的纳税人，应当向其应税交易发生地主管税务机关申报纳税；未申报纳税的，由其机构所在地或者居住地主管税务机关补征税款。"
     methods := [.literal, .systematic]
     conclusion := "（二）无固定生产经营场所的纳税人，应当向其应税交易发生地主管税务机关申报纳税；未申报纳税的，由其机构所在地或者居住地主管税务机关补征税款"
     scopeNote := "两分量逐分量锁死：第一分量以无固定生产经营场所为必要条失败关闭门控、申报地为应税交易发生地；第二分量以未申报纳税为独立门控触发补征，补征主体机构所在地或者居住地由外部核定。两个门控方向不同、分列不互推，术语相对性限定本条第（二）项。"
     externalFacts := ["无固定生产经营场所的纳税人", "应税交易发生地主管税务机关", "未申报纳税", "机构所在地或者居住地主管税务机关补征税款"] },
   fun noFixedProductionOrBusinessPlace fileAtTransactionLocationAuthority failureToDeclare backstopCollectionAtInstitutionOrResidence => (if noFixedProductionOrBusinessPlace = .established then fileAtTransactionLocationAuthority else .undetermined, if failureToDeclare = .established then backstopCollectionAtInstitutionOrResidence else .undetermined)⟩

/-- （三）自然人销售或者租赁不动产，转让自然资源使用权，提供建筑服务，应当向不动产所在地、自然资源所在地、建筑服务发生地主管税务机关申报纳税 -/
@[legal_model] def art29NaturalPersonRealEstateAndConstructionFiling : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 29) "1"
       "（三）自然人销售或者租赁不动产，转让自然资源使用权，提供建筑服务，应当向不动产所在地、自然资源所在地、建筑服务发生地主管税务机关申报纳税。"
     methods := [.literal, .systematic]
     conclusion := "（三）自然人销售或者租赁不动产，转让自然资源使用权，提供建筑服务，应当向不动产所在地、自然资源所在地、建筑服务发生地主管税务机关申报纳税"
     scopeNote := "三类应税事实作 established 主导择一析取而非有限枚举，申报地按不动产所在地、自然资源所在地、建筑服务发生地由外部核定并逐项对应；不臆断地点同一性，不把自然人与第（一）项固定场所纳税人合并，术语相对性限定本条第（三）项。"
     externalFacts := ["自然人销售或者租赁不动产", "转让自然资源使用权、提供建筑服务", "不动产所在地、自然资源所在地、建筑服务发生地主管税务机关"] },
   fun naturalPersonSellsOrLeasesRealEstate transfersNaturalResourceRightsOrProvidesConstructionServices fileAtCorrespondingLocationAuthority => if (naturalPersonSellsOrLeasesRealEstate).or (transfersNaturalResourceRightsOrProvidesConstructionServices) = .established then fileAtCorrespondingLocationAuthority else .undetermined⟩

/-- （四）进口货物的纳税人，应当按照海关规定的地点申报纳税 -/
@[legal_model] def art29ImportedGoodsFilingLocation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 29) "1"
       "（四）进口货物的纳税人，应当按照海关规定的地点申报纳税。"
     methods := [.literal, .systematic]
     conclusion := "（四）进口货物的纳税人，应当按照海关规定的地点申报纳税"
     scopeNote := "以进口货物的纳税人为必要条失败关闭门控，「海关规定的地点」为转致由外部核定，本模型不臆造具体地点、不据转致推断规范冲突，与第（一）至（三）项按项分列。"
     externalFacts := ["进口货物的纳税人", "应当按照海关规定的地点申报纳税"] },
   fun importedGoodsTaxpayer declareAtCustomsPrescribedLocation => if importedGoodsTaxpayer = .established then declareAtCustomsPrescribedLocation else .undetermined⟩

/-- （五）扣缴义务人，应当向其机构所在地或者居住地主管税务机关申报缴纳扣缴的税款；机构所在地或者居住地在境外的，应当向应税交易发生地主管税务机关申报缴纳扣缴的税款 -/
@[legal_model] def art29WithholdingAgentFilingLocation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 29) "1"
       "（五）扣缴义务人，应当向其机构所在地或者居住地主管税务机关申报缴纳扣缴的税款；机构所在地或者居住地在境外的，应当向应税交易发生地主管税务机关申报缴纳扣缴的税款。"
     methods := [.literal, .systematic]
     conclusion := "（五）扣缴义务人，应当向其机构所在地或者居住地主管税务机关申报缴纳扣缴的税款；机构所在地或者居住地在境外的，应当向应税交易发生地主管税务机关申报缴纳扣缴的税款"
     scopeNote := "两分量逐分量锁死：第一分量为一般申报地羁束义务，以扣缴义务人为必要条失败关闭门控；第二分量以机构所在地或者居住地在境外为法定例外、与扣缴义务人两项合取为独立门控，境外例外不以 .not 倒置、不否定第一分量的一般规则，申报地由外部核定。"
     externalFacts := ["扣缴义务人", "机构所在地或者居住地主管税务机关", "机构所在地或者居住地在境外", "应税交易发生地主管税务机关"] },
   fun withholdingAgent fileAtInstitutionOrResidenceAuthority institutionOrResidenceOutsideChina fileAtTransactionLocationAuthority => (if withholdingAgent = .established then fileAtInstitutionOrResidenceAuthority else .undetermined, if (withholdingAgent).and (institutionOrResidenceOutsideChina) = .established then fileAtTransactionLocationAuthority else .undetermined)⟩

/-- 纳税人的具体计税期间，由主管税务机关根据纳税人应纳税额的大小分别核定 -/
@[legal_model] def art30TaxPeriodDeterminationPower : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 30) "1"
       "纳税人的具体计税期间，由主管税务机关根据纳税人应纳税额的大小分别核定。"
     methods := [.literal, .systematic]
     conclusion := "纳税人的具体计税期间，由主管税务机关根据纳税人应纳税额的大小分别核定"
     scopeNote := "核定权以根据应纳税额的大小分别核定为必要条失败关闭门控；十日、十五日、一个月或者一个季度四档由外部核定，不建有限枚举、不硬编码天数、不以裸 Nat 表达期间，也不把核定权反推为纳税人的自由选择。"
     externalFacts := ["根据纳税人应纳税额的大小分别核定", "主管税务机关核定纳税人的具体计税期间"] },
   fun basedOnAmountOfTaxPayable taxAuthorityDeterminesSpecificTaxPeriod => if basedOnAmountOfTaxPayable = .established then taxAuthorityDeterminesSpecificTaxPeriod else .undetermined⟩

/-- 不经常发生应税交易的纳税人，可以按次纳税 -/
@[legal_model] def art30PerTransactionPermission : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 30) "1"
       "不经常发生应税交易的纳税人，可以按次纳税。"
     methods := [.literal, .systematic]
     conclusion := "不经常发生应税交易的纳税人，可以按次纳税"
     scopeNote := "「可以按次纳税」为裁量授权非羁束义务，作恒等映射不以 .not 倒置；以不经常发生应税交易为必要条失败关闭门控，「不经常」属开放概念由外部核定，不臆断频次阈值，范围外保持未定。"
     externalFacts := ["不经常发生应税交易的纳税人", "可以按次纳税"] },
   fun taxpayerInfrequentlyConductsTaxableTransactions mayPayTaxPerTransaction => if taxpayerInfrequentlyConductsTaxableTransactions = .established then mayPayTaxPerTransaction else .undetermined⟩

-- anti-false-negative-ok: 第30条第2款十五日内申报期限与自期满之日起的起算锚点由 CnLaw.Kernel.TimePeriod 既有内核衔接公历期间计算；本声明仅刻画羁束义务触发的必要条件门控，期限数值由外部核定事实表达，本专题不涉金额与罚款档次。
/-- 纳税人以一个月或者一个季度为一个计税期间的，自期满之日起十五日内申报纳税 -/
@[legal_model] def art30MonthlyOrQuarterlyDeclarationDeadline : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 30) "2"
       "纳税人以一个月或者一个季度为一个计税期间的，自期满之日起十五日内申报纳税；"
     methods := [.literal, .systematic]
     conclusion := "纳税人以一个月或者一个季度为一个计税期间的，自期满之日起十五日内申报纳税"
     scopeNote := "以一个月或者一个季度为计税期间与自期满之日起十五日内两项合取为失败关闭门控；十五日起算锚点为期满之日，期间长度由外部核定，不硬编码天数、不以裸 Nat 表达日期，与本条第2款后段次月一日起算锚点分列。"
     externalFacts := ["以一个月或者一个季度为一个计税期间", "自期满之日起十五日内", "申报纳税"] },
   fun oneMonthOrOneQuarterAsTaxPeriod fifteenDaysFromPeriodEndDeterminedExternally declareAndPayWithinDeadline => if (oneMonthOrOneQuarterAsTaxPeriod).and (fifteenDaysFromPeriodEndDeterminedExternally) = .established then declareAndPayWithinDeadline else .undetermined⟩

-- anti-false-negative-ok: 第30条第2款十五日内申报期限与自次月一日起的起算锚点由 CnLaw.Kernel.TimePeriod 既有内核衔接公历期间计算；本声明仅刻画羁束义务触发的必要条件门控，期限数值由外部核定事实表达，本专题不涉金额与罚款档次。
/-- 以十日或者十五日为一个计税期间的，自次月一日起十五日内申报纳税 -/
@[legal_model] def art30TenOrFifteenDayDeclarationDeadline : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 30) "2"
       "以十日或者十五日为一个计税期间的，自次月一日起十五日内申报纳税。"
     methods := [.literal, .systematic]
     conclusion := "以十日或者十五日为一个计税期间的，自次月一日起十五日内申报纳税"
     scopeNote := "以十日或者十五日为计税期间与自次月一日起十五日内两项合取为失败关闭门控；起算锚点为次月一日而非期满之日，期间长度由外部核定，不硬编码天数、不以裸 Nat 表达日期，与前段期满之日起算锚点分列不合并。"
     externalFacts := ["以十日或者十五日为一个计税期间", "自次月一日起十五日内", "申报纳税"] },
   fun tenOrFifteenDaysAsTaxPeriod fifteenDaysFromFirstDayOfNextMonthDeterminedExternally declareAndPayWithinDeadline => if (tenOrFifteenDaysAsTaxPeriod).and (fifteenDaysFromFirstDayOfNextMonthDeterminedExternally) = .established then declareAndPayWithinDeadline else .undetermined⟩

/-- 扣缴义务人解缴税款的计税期间和申报纳税期限，依照前两款规定执行 -/
@[legal_model] def art30WithholdingAgentFollowsPrecedingTwoParagraphs : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 30) "3"
       "扣缴义务人解缴税款的计税期间和申报纳税期限，依照前两款规定执行。"
     methods := [.literal, .systematic]
     conclusion := "扣缴义务人解缴税款的计税期间和申报纳税期限，依照前两款规定执行"
     scopeNote := "「依照前两款规定执行」为转致条款，以扣缴义务人解缴税款为必要条失败关闭门控；前两款计税期间与申报期限具体内容由外部核定，本模型不臆造期间数值、不据转致推断规范冲突，术语相对性限定本条第3款。"
     externalFacts := ["扣缴义务人解缴税款", "依照前两款规定执行"] },
   fun withholdingAgentRemitsTax taxPeriodAndDeclarationDeadlineFollowPrecedingTwoParagraphs => if withholdingAgentRemitsTax = .established then taxPeriodAndDeclarationDeadlineFollowPrecedingTwoParagraphs else .undetermined⟩

/-- 纳税人进口货物，应当按照海关规定的期限申报并缴纳税款 -/
@[legal_model] def art30ImportedGoodsCustomsDeadline : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 30) "4"
       "纳税人进口货物，应当按照海关规定的期限申报并缴纳税款。"
     methods := [.literal, .systematic]
     conclusion := "纳税人进口货物，应当按照海关规定的期限申报并缴纳税款"
     scopeNote := "「应当」申报并缴纳为羁束义务，以纳税人进口货物为必要条失败关闭门控；「海关规定的期限」为转致由外部核定，本模型不硬编码天数、不以裸 Nat 表达日期，不把海关期限与前两款申报期限合并。"
     externalFacts := ["纳税人进口货物", "应当按照海关规定的期限申报并缴纳税款"] },
   fun taxpayerImportsGoods declareAndPayWithinCustomsPrescribedPeriod => if taxpayerImportsGoods = .established then declareAndPayWithinCustomsPrescribedPeriod else .undetermined⟩

-- anti-false-negative-ok: 第31条第1款自期满之日起五日内预缴的公历期间计算由 CnLaw.Kernel.TimePeriod 既有内核衔接；本声明仅刻画羁束义务触发的必要条件门控，期限数值由外部核定事实表达，本专题不涉金额与罚款档次。
/-- 纳税人以十日或者十五日为一个计税期间的，应当自期满之日起五日内预缴税款 -/
@[legal_model] def art31PrepaymentDutyTenOrFifteenDayPeriod : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 31) "1"
       "纳税人以十日或者十五日为一个计税期间的，应当自期满之日起五日内预缴税款。"
     methods := [.literal, .systematic]
     conclusion := "纳税人以十日或者十五日为一个计税期间的，应当自期满之日起五日内预缴税款"
     scopeNote := "「应当」预缴为羁束义务，以十日或者十五日为计税期间与自期满之日起五日内两项合取为失败关闭门控；五日与期满之日起算锚点由外部核定，不硬编码天数、不以裸 Nat 表达日期，不把预缴义务与第30条申报期限互推。"
     externalFacts := ["以十日或者十五日为一个计税期间", "自期满之日起五日内", "预缴税款"] },
   fun tenOrFifteenDaysAsTaxPeriod fiveDaysFromPeriodEndDeterminedExternally prepayTaxWithinDeadline => if (tenOrFifteenDaysAsTaxPeriod).and (fiveDaysFromPeriodEndDeterminedExternally) = .established then prepayTaxWithinDeadline else .undetermined⟩

/-- 法律、行政法规对纳税人预缴税款另有规定的，从其规定 -/
@[legal_model] def art31AlternateLawOrRegulationPrepaymentException : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 31) "2"
       "法律、行政法规对纳税人预缴税款另有规定的，从其规定。"
     methods := [.literal, .systematic]
     conclusion := "法律、行政法规对纳税人预缴税款另有规定的，从其规定"
     scopeNote := "「另有规定的，从其规定」为法定例外与转致，以法律、行政法规另有规定为独立失败关闭门控；另有规定的具体内容由外部核定，本模型不臆造条文、不把例外编码为对第1款预缴义务的否定或 .not 倒置，范围外保持未定。"
     externalFacts := ["法律、行政法规对纳税人预缴税款另有规定", "从其规定"] },
   fun lawsOrAdministrativeRegulationsProvideOtherwiseOnPrepayment followThoseProvisions => if lawsOrAdministrativeRegulationsProvideOtherwiseOnPrepayment = .established then followThoseProvisions else .undetermined⟩

/-- 增值税由税务机关征收 -/
@[legal_model] def art32TaxAuthorityLeviesVat : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 32) "1"
       "增值税由税务机关征收，"
     methods := [.literal, .systematic]
     conclusion := "增值税由税务机关征收"
     scopeNote := "以增值税征收事项成立为必要条失败关闭门控，征收主体为税务机关；不据本句推断海关代征被排除，与同款海关代征进口货物增值税分列，术语相对性按款内分句限定。"
     externalFacts := ["增值税由税务机关征收"] },
   fun vatLevyApplicable taxAuthorityLeviesVat => if vatLevyApplicable = .established then taxAuthorityLeviesVat else .undetermined⟩

/-- 进口货物的增值税由海关代征 -/
@[legal_model] def art32CustomsCollectsOnImports : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 32) "1"
       "进口货物的增值税由海关代征。"
     methods := [.literal, .systematic]
     conclusion := "进口货物的增值税由海关代征"
     scopeNote := "以进口货物为必要条失败关闭门控，「代征」主体为海关且以进口货物为限；不把代征扩张为一般征收权、不与税务机关征收规则互推，范围外保持未定。"
     externalFacts := ["进口货物", "增值税由海关代征"] },
   fun goodsImported customsCollectsVatOnImports => if goodsImported = .established then customsCollectsVatOnImports else .undetermined⟩

/-- 海关应当将代征增值税和货物出口报关的信息提供给税务机关 -/
@[legal_model] def art32CustomsInformationSharingDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 32) "2"
       "海关应当将代征增值税和货物出口报关的信息提供给税务机关。"
     methods := [.literal, .systematic]
     conclusion := "海关应当将代征增值税和货物出口报关的信息提供给税务机关"
     scopeNote := "「应当」提供为羁束义务，以海关代征增值税和货物出口报关的信息为必要条失败关闭门控；信息范围与提供方式由外部核定，不臆断数据字段，不把信息提供义务反推为税务机关的请求权，术语相对性限定本条第2款。"
     externalFacts := ["代征增值税和货物出口报关的信息", "海关应当提供给税务机关"] },
   fun customsCollectsVatAndHandlesExportDeclarations customsProvidesInformationToTaxAuthority => if customsCollectsVatAndHandlesExportDeclarations = .established then customsProvidesInformationToTaxAuthority else .undetermined⟩

/-- 个人携带或者寄递进境物品增值税的计征办法由国务院制定，报全国人民代表大会常务委员会备案 -/
@[legal_model] def art32StateCouncilRulesForInboundArticles : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 32) "3"
       "个人携带或者寄递进境物品增值税的计征办法由国务院制定，报全国人民代表大会常务委员会备案。"
     methods := [.literal, .systematic]
     conclusion := "个人携带或者寄递进境物品增值税的计征办法由国务院制定，报全国人民代表大会常务委员会备案"
     scopeNote := "以个人携带或者寄递进境物品为必要条失败关闭门控，由国务院制定计征办法与报全国人大常委会备案作并列合取、由 negated 主导；计征办法内容属授权转致由外部核定，本模型不臆造数额或税率，备案不编码为审批或效力要件。"
     externalFacts := ["个人携带或者寄递进境物品", "计征办法由国务院制定", "报全国人民代表大会常务委员会备案"] },
   fun individualCarriesOrMailsInboundArticles stateCouncilPrescribesLevyMeasures filedWithNpcStandingCommitteeForRecord => if individualCarriesOrMailsInboundArticles = .established then (stateCouncilPrescribesLevyMeasures).and (filedWithNpcStandingCommitteeForRecord) else .undetermined⟩

/-- 纳税人出口货物或者跨境销售服务、无形资产，适用零税率的，应当向主管税务机关申报办理退（免）税 -/
@[legal_model] def art33ExportZeroRateRefundDeclarationDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 33) "1"
       "纳税人出口货物或者跨境销售服务、无形资产，适用零税率的，应当向主管税务机关申报办理退（免）税。"
     methods := [.literal, .systematic]
     conclusion := "纳税人出口货物或者跨境销售服务、无形资产，适用零税率的，应当向主管税务机关申报办理退（免）税"
     scopeNote := "「应当」申报办理退（免）税为羁束义务，以出口货物或跨境销售服务、无形资产与适用零税率两项合取为失败关闭门控；零税率适用范围由第10条与国务院规定外部核定，本模型不臆断退免税数额或计算方法，范围外保持未定。"
     externalFacts := ["出口货物或者跨境销售服务、无形资产", "适用零税率", "应当向主管税务机关申报办理退（免）税"] },
   fun taxpayerExportsGoodsOrCrossBorderSellsServicesOrIntangibles zeroRateApplies declaresRefundOrExemptionToTaxAuthority => if (taxpayerExportsGoodsOrCrossBorderSellsServicesOrIntangibles).and (zeroRateApplies) = .established then declaresRefundOrExemptionToTaxAuthority else .undetermined⟩

/-- 出口退（免）税的具体办法，由国务院制定 -/
@[legal_model] def art33StateCouncilRefundMeasures : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 33) "1"
       "出口退（免）税的具体办法，由国务院制定。"
     methods := [.literal, .systematic]
     conclusion := "出口退（免）税的具体办法，由国务院制定"
     scopeNote := "以出口退（免）税具体办法的适用为必要条失败关闭门控，具体办法由国务院制定属授权转致、由外部核定；本模型不臆造办法内容、期限或金额，不据授权转致推断规范空白或跨法冲突。"
     externalFacts := ["出口退（免）税的具体办法", "由国务院制定"] },
   fun exportRefundOrExemptionMeasuresApply prescribedByStateCouncil => if exportRefundOrExemptionMeasuresApply = .established then prescribedByStateCouncil else .undetermined⟩

/-- 纳税人应当依法开具和使用增值税发票 -/
@[legal_model] def art34LawfulInvoiceIssuanceAndUseDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 34) "1"
       "纳税人应当依法开具和使用增值税发票。"
     methods := [.literal, .systematic]
     conclusion := "纳税人应当依法开具和使用增值税发票"
     scopeNote := "「应当依法」开具和使用为羁束义务，以纳税人开具或使用增值税发票为必要条失败关闭门控；纸质发票、电子发票及同等法律效力由本条第1款后段外部核定，本模型不臆造票种清单，不把羁束义务编码为许可，术语相对性限定本条第1款。"
     externalFacts := ["纳税人开具和使用增值税发票", "应当依法开具和使用"] },
   fun taxpayerIssuesOrUsesVatInvoices lawfullyIssuesAndUsesVatInvoices => if taxpayerIssuesOrUsesVatInvoices = .established then lawfullyIssuesAndUsesVatInvoices else .undetermined⟩

/-- 税务机关与工业和信息化、公安、海关、市场监督管理、人民银行、金融监督管理等部门建立增值税涉税信息共享机制和工作配合机制 -/
@[legal_model] def art35InformationSharingAndCooperationMechanism : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 35) "1"
       "税务机关与工业和信息化、公安、海关、市场监督管理、人民银行、金融监督管理等部门建立增值税涉税信息共享机制和工作配合机制。"
     methods := [.literal, .systematic]
     conclusion := "税务机关与工业和信息化、公安、海关、市场监督管理、人民银行、金融监督管理等部门建立增值税涉税信息共享机制和工作配合机制"
     scopeNote := "以税务机关与有关部门为必要条失败关闭门控，建立信息共享机制与工作配合机制为并列制度事实；工业和信息化、公安、海关、市场监督管理、人民银行、金融监督管理等部门与「等」属开放列举由外部核定，不建有限枚举、不臆断共享字段或配合程序。"
     externalFacts := ["税务机关与工业和信息化、公安、海关、市场监督管理、人民银行、金融监督管理等部门", "建立增值税涉税信息共享机制和工作配合机制"] },
   fun taxAuthorityAndListedDepartments establishVatTaxInformationSharingAndCooperationMechanism => if taxAuthorityAndListedDepartments = .established then establishVatTaxInformationSharingAndCooperationMechanism else .undetermined⟩

/-- 有关部门应当依照法律、行政法规，在各自职责范围内，支持、协助税务机关开展增值税征收管理 -/
@[legal_model] def art35DepartmentAssistanceDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 35) "2"
       "有关部门应当依照法律、行政法规，在各自职责范围内，支持、协助税务机关开展增值税征收管理。"
     methods := [.literal, .systematic]
     conclusion := "有关部门应当依照法律、行政法规，在各自职责范围内，支持、协助税务机关开展增值税征收管理"
     scopeNote := "「应当」支持、协助为羁束义务，以依照法律、行政法规与在各自职责范围内两项合取为失败关闭门控；法律、行政法规范围与各部门职责由外部核定，本模型不臆断具体协助义务清单，不把羁束义务弱化为可以，术语相对性限定本条第2款。"
     externalFacts := ["依照法律、行政法规", "在各自职责范围内", "支持、协助税务机关开展增值税征收管理"] },
   fun departmentsActUnderLawsAndAdministrativeRegulations withinTheirRespectiveDuties supportAndAssistTaxAuthorityInVatAdministration => if (departmentsActUnderLawsAndAdministrativeRegulations).and (withinTheirRespectiveDuties) = .established then supportAndAssistTaxAuthorityInVatAdministration else .undetermined⟩

/-- 增值税的征收管理依照本法和《中华人民共和国税收征收管理法》的规定执行 -/
@[legal_model] def art36AdministrationReferralToTaxCollectionLaw : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 36) "1"
       "增值税的征收管理依照本法和《中华人民共和国税收征收管理法》的规定执行。"
     methods := [.literal, .systematic]
     conclusion := "增值税的征收管理依照本法和《中华人民共和国税收征收管理法》的规定执行"
     scopeNote := "「依照本法和《中华人民共和国税收征收管理法》的规定执行」为转致条款，以增值税征收管理事项为必要条失败关闭门控；征管法具体内容由外部核定，本模型不臆造条文、不据转致或位阶差异推断跨法冲突或规范空白，范围外保持未定。"
     externalFacts := ["增值税的征收管理", "依照本法和《中华人民共和国税收征收管理法》的规定执行"] },
   fun vatAdministration followsThisLawAndTaxCollectionAdministrationLaw => if vatAdministration = .established then followsThisLawAndTaxCollectionAdministrationLaw else .undetermined⟩

/-- 纳税人、扣缴义务人、税务机关及其工作人员违反本法规定的，依照《中华人民共和国税收征收管理法》和有关法律、行政法规的规定追究法律责任 -/
@[legal_model] def art37LiabilityReferral : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_067", "2024-12-25"⟩ (.ordinary 37) "1"
       "纳税人、扣缴义务人、税务机关及其工作人员违反本法规定的，依照《中华人民共和国税收征收管理法》和有关法律、行政法规的规定追究法律责任。"
     methods := [.literal, .systematic]
     conclusion := "纳税人、扣缴义务人、税务机关及其工作人员违反本法规定的，依照《中华人民共和国税收征收管理法》和有关法律、行政法规的规定追究法律责任"
     scopeNote := "「违反本法规定」为必要条失败关闭门控，法律责任转致征管法和有关法律、行政法规；四类主体为开放列举由外部核定，不建有限枚举，本模型不臆造罚则种类或幅度、不认定立法缺陷，也不据转致推断规范冲突。"
     externalFacts := ["纳税人、扣缴义务人、税务机关及其工作人员违反本法规定", "依照《中华人民共和国税收征收管理法》和有关法律、行政法规的规定追究法律责任"] },
   fun taxpayerWithholdingAgentTaxAuthorityOrStaffViolatesThisLaw liabilityUnderTaxCollectionAdministrationLawAndRelatedLawsRegulations => if taxpayerWithholdingAgentTaxAuthorityOrStaffViolatesThisLaw = .established then liabilityUnderTaxCollectionAdministrationLawAndRelatedLawsRegulations else .undetermined⟩

theorem art25_state_council_special_preference_power_states :
    art25StateCouncilSpecialPreferencePower.expected .established .established .established .established = .established ∧
    art25StateCouncilSpecialPreferencePower.expected .established .established .established .negated = .negated ∧
    art25StateCouncilSpecialPreferencePower.expected .established .established .established .undetermined = .undetermined := by decide

theorem art25_state_council_special_preference_power_established_iff (nationalEconomicAndSocialDevelopmentNeed : FactStatus) (supportSmallMicroKeyIndustriesInnovationCharityEtc : FactStatus) (stateCouncilMakesSpecialVatPreferencePolicy : FactStatus) (filedWithNpcStandingCommitteeForRecord : FactStatus) :
    art25StateCouncilSpecialPreferencePower.expected nationalEconomicAndSocialDevelopmentNeed supportSmallMicroKeyIndustriesInnovationCharityEtc stateCouncilMakesSpecialVatPreferencePolicy filedWithNpcStandingCommitteeForRecord = .established ↔ ((nationalEconomicAndSocialDevelopmentNeed = .established ∧ supportSmallMicroKeyIndustriesInnovationCharityEtc = .established) ∧ (stateCouncilMakesSpecialVatPreferencePolicy = .established ∧ filedWithNpcStandingCommitteeForRecord = .established)) := by
  cases nationalEconomicAndSocialDevelopmentNeed <;> cases supportSmallMicroKeyIndustriesInnovationCharityEtc <;> cases stateCouncilMakesSpecialVatPreferencePolicy <;> cases filedWithNpcStandingCommitteeForRecord <;> decide

theorem art25_state_council_special_preference_power_gate_undetermined_witness :
    art25StateCouncilSpecialPreferencePower.expected .undetermined .established .established .established = .undetermined ∧
    art25StateCouncilSpecialPreferencePower.expected .established .undetermined .established .established = .undetermined ∧
    art25StateCouncilSpecialPreferencePower.expected .undetermined .undetermined .established .established = .undetermined := by decide

theorem art25_state_council_special_preference_power_provision_article : art25StateCouncilSpecialPreferencePower.provision.article = .ordinary 25 := by decide

theorem art25_state_council_evaluation_adjustment_duty_states :
    art25StateCouncilEvaluationAdjustmentDuty.expected .established .established = .established ∧
    art25StateCouncilEvaluationAdjustmentDuty.expected .established .negated = .negated ∧
    art25StateCouncilEvaluationAdjustmentDuty.expected .established .undetermined = .undetermined := by decide

theorem art25_state_council_evaluation_adjustment_duty_established_iff (stateCouncilEvaluatesAndAdjustsVatPreferences : FactStatus) (timelinessDeterminedExternally : FactStatus) :
    art25StateCouncilEvaluationAdjustmentDuty.expected stateCouncilEvaluatesAndAdjustsVatPreferences timelinessDeterminedExternally = .established ↔ (stateCouncilEvaluatesAndAdjustsVatPreferences = .established ∧ timelinessDeterminedExternally = .established) := by
  cases stateCouncilEvaluatesAndAdjustsVatPreferences <;> cases timelinessDeterminedExternally <;> decide

theorem art25_state_council_evaluation_adjustment_duty_negated_iff (stateCouncilEvaluatesAndAdjustsVatPreferences : FactStatus) (timelinessDeterminedExternally : FactStatus) :
    art25StateCouncilEvaluationAdjustmentDuty.expected stateCouncilEvaluatesAndAdjustsVatPreferences timelinessDeterminedExternally = .negated ↔ (stateCouncilEvaluatesAndAdjustsVatPreferences = .negated ∨ timelinessDeterminedExternally = .negated) := by
  cases stateCouncilEvaluatesAndAdjustsVatPreferences <;> cases timelinessDeterminedExternally <;> decide

theorem art25_state_council_evaluation_adjustment_duty_provision_article : art25StateCouncilEvaluationAdjustmentDuty.provision.article = .ordinary 25 := by decide

theorem art26_separate_accounting_duty_states :
    art26SeparateAccountingDuty.expected .established .established = .established ∧
    art26SeparateAccountingDuty.expected .established .negated = .negated ∧
    art26SeparateAccountingDuty.expected .established .undetermined = .undetermined := by decide

theorem art26_separate_accounting_duty_established_iff (taxpayerConcurrentlyOperatesVatPreferenceItems : FactStatus) (separatelyAccountsSalesAmountOfPreferenceItems : FactStatus) :
    art26SeparateAccountingDuty.expected taxpayerConcurrentlyOperatesVatPreferenceItems separatelyAccountsSalesAmountOfPreferenceItems = .established ↔ (taxpayerConcurrentlyOperatesVatPreferenceItems = .established ∧ separatelyAccountsSalesAmountOfPreferenceItems = .established) := by
  cases taxpayerConcurrentlyOperatesVatPreferenceItems <;> cases separatelyAccountsSalesAmountOfPreferenceItems <;> decide

theorem art26_separate_accounting_duty_negated_iff (taxpayerConcurrentlyOperatesVatPreferenceItems : FactStatus) (separatelyAccountsSalesAmountOfPreferenceItems : FactStatus) :
    art26SeparateAccountingDuty.expected taxpayerConcurrentlyOperatesVatPreferenceItems separatelyAccountsSalesAmountOfPreferenceItems = .negated ↔ (taxpayerConcurrentlyOperatesVatPreferenceItems = .established ∧ separatelyAccountsSalesAmountOfPreferenceItems = .negated) := by
  cases taxpayerConcurrentlyOperatesVatPreferenceItems <;> cases separatelyAccountsSalesAmountOfPreferenceItems <;> decide

theorem art26_separate_accounting_duty_gate_undetermined_witness :
    art26SeparateAccountingDuty.expected .undetermined .established = .undetermined := by decide

theorem art26_separate_accounting_duty_provision_article : art26SeparateAccountingDuty.provision.article = .ordinary 26 := by decide

theorem art26_no_preference_without_separate_accounting_states :
    art26NoPreferenceWithoutSeparateAccounting.expected .established .established = .established ∧
    art26NoPreferenceWithoutSeparateAccounting.expected .established .negated = .negated ∧
    art26NoPreferenceWithoutSeparateAccounting.expected .established .undetermined = .undetermined := by decide

theorem art26_no_preference_without_separate_accounting_established_iff (itemsNotSeparatelyAccounted : FactStatus) (barOnEnjoyingTaxPreference : FactStatus) :
    art26NoPreferenceWithoutSeparateAccounting.expected itemsNotSeparatelyAccounted barOnEnjoyingTaxPreference = .established ↔ (itemsNotSeparatelyAccounted = .established ∧ barOnEnjoyingTaxPreference = .established) := by
  cases itemsNotSeparatelyAccounted <;> cases barOnEnjoyingTaxPreference <;> decide

theorem art26_no_preference_without_separate_accounting_negated_iff (itemsNotSeparatelyAccounted : FactStatus) (barOnEnjoyingTaxPreference : FactStatus) :
    art26NoPreferenceWithoutSeparateAccounting.expected itemsNotSeparatelyAccounted barOnEnjoyingTaxPreference = .negated ↔ (itemsNotSeparatelyAccounted = .established ∧ barOnEnjoyingTaxPreference = .negated) := by
  cases itemsNotSeparatelyAccounted <;> cases barOnEnjoyingTaxPreference <;> decide

theorem art26_no_preference_without_separate_accounting_gate_undetermined_witness :
    art26NoPreferenceWithoutSeparateAccounting.expected .undetermined .established = .undetermined := by decide

theorem art26_no_preference_without_separate_accounting_provision_article : art26NoPreferenceWithoutSeparateAccounting.provision.article = .ordinary 26 := by decide

theorem art28_tax_liability_timing_taxable_transaction_states :
    art28TaxLiabilityTimingTaxableTransaction.expected .established .established .established = .established ∧
    art28TaxLiabilityTimingTaxableTransaction.expected .established .established .negated = .negated ∧
    art28TaxLiabilityTimingTaxableTransaction.expected .established .established .undetermined = .undetermined := by decide

theorem art28_tax_liability_timing_taxable_transaction_established_iff (taxableTransactionOccurs : FactStatus) (receiptOfPaymentOrVoucherOrEarlierInvoiceDate : FactStatus) (taxLiabilityArisesOnThatDay : FactStatus) :
    art28TaxLiabilityTimingTaxableTransaction.expected taxableTransactionOccurs receiptOfPaymentOrVoucherOrEarlierInvoiceDate taxLiabilityArisesOnThatDay = .established ↔ ((taxableTransactionOccurs = .established ∧ receiptOfPaymentOrVoucherOrEarlierInvoiceDate = .established) ∧ taxLiabilityArisesOnThatDay = .established) := by
  cases taxableTransactionOccurs <;> cases receiptOfPaymentOrVoucherOrEarlierInvoiceDate <;> cases taxLiabilityArisesOnThatDay <;> decide

theorem art28_tax_liability_timing_taxable_transaction_negated_iff (taxableTransactionOccurs : FactStatus) (receiptOfPaymentOrVoucherOrEarlierInvoiceDate : FactStatus) (taxLiabilityArisesOnThatDay : FactStatus) :
    art28TaxLiabilityTimingTaxableTransaction.expected taxableTransactionOccurs receiptOfPaymentOrVoucherOrEarlierInvoiceDate taxLiabilityArisesOnThatDay = .negated ↔ ((taxableTransactionOccurs = .established ∧ receiptOfPaymentOrVoucherOrEarlierInvoiceDate = .established) ∧ taxLiabilityArisesOnThatDay = .negated) := by
  cases taxableTransactionOccurs <;> cases receiptOfPaymentOrVoucherOrEarlierInvoiceDate <;> cases taxLiabilityArisesOnThatDay <;> decide

theorem art28_tax_liability_timing_taxable_transaction_gate_undetermined_witness :
    art28TaxLiabilityTimingTaxableTransaction.expected .established .undetermined .established = .undetermined ∧
    art28TaxLiabilityTimingTaxableTransaction.expected .undetermined .established .established = .undetermined ∧
    art28TaxLiabilityTimingTaxableTransaction.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art28_tax_liability_timing_taxable_transaction_provision_article : art28TaxLiabilityTimingTaxableTransaction.provision.article = .ordinary 28 := by decide

theorem art28_timing_deemed_taxable_transaction_states :
    art28TimingDeemedTaxableTransaction.expected .established .established .established = .established ∧
    art28TimingDeemedTaxableTransaction.expected .established .established .negated = .negated ∧
    art28TimingDeemedTaxableTransaction.expected .established .established .undetermined = .undetermined := by decide

theorem art28_timing_deemed_taxable_transaction_established_iff (deemedTaxableTransactionOccurs : FactStatus) (completionDayOfDeemedTransaction : FactStatus) (taxLiabilityArisesOnCompletionDay : FactStatus) :
    art28TimingDeemedTaxableTransaction.expected deemedTaxableTransactionOccurs completionDayOfDeemedTransaction taxLiabilityArisesOnCompletionDay = .established ↔ ((deemedTaxableTransactionOccurs = .established ∧ completionDayOfDeemedTransaction = .established) ∧ taxLiabilityArisesOnCompletionDay = .established) := by
  cases deemedTaxableTransactionOccurs <;> cases completionDayOfDeemedTransaction <;> cases taxLiabilityArisesOnCompletionDay <;> decide

theorem art28_timing_deemed_taxable_transaction_negated_iff (deemedTaxableTransactionOccurs : FactStatus) (completionDayOfDeemedTransaction : FactStatus) (taxLiabilityArisesOnCompletionDay : FactStatus) :
    art28TimingDeemedTaxableTransaction.expected deemedTaxableTransactionOccurs completionDayOfDeemedTransaction taxLiabilityArisesOnCompletionDay = .negated ↔ ((deemedTaxableTransactionOccurs = .established ∧ completionDayOfDeemedTransaction = .established) ∧ taxLiabilityArisesOnCompletionDay = .negated) := by
  cases deemedTaxableTransactionOccurs <;> cases completionDayOfDeemedTransaction <;> cases taxLiabilityArisesOnCompletionDay <;> decide

theorem art28_timing_deemed_taxable_transaction_gate_undetermined_witness :
    art28TimingDeemedTaxableTransaction.expected .established .undetermined .established = .undetermined ∧
    art28TimingDeemedTaxableTransaction.expected .undetermined .established .established = .undetermined ∧
    art28TimingDeemedTaxableTransaction.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art28_timing_deemed_taxable_transaction_provision_article : art28TimingDeemedTaxableTransaction.provision.article = .ordinary 28 := by decide

theorem art28_timing_imported_goods_states :
    art28TimingImportedGoods.expected .established .established .established = .established ∧
    art28TimingImportedGoods.expected .established .established .negated = .negated ∧
    art28TimingImportedGoods.expected .established .established .undetermined = .undetermined := by decide

theorem art28_timing_imported_goods_established_iff (goodsImported : FactStatus) (customsDeclarationImportDay : FactStatus) (taxLiabilityArisesOnImportDeclarationDay : FactStatus) :
    art28TimingImportedGoods.expected goodsImported customsDeclarationImportDay taxLiabilityArisesOnImportDeclarationDay = .established ↔ ((goodsImported = .established ∧ customsDeclarationImportDay = .established) ∧ taxLiabilityArisesOnImportDeclarationDay = .established) := by
  cases goodsImported <;> cases customsDeclarationImportDay <;> cases taxLiabilityArisesOnImportDeclarationDay <;> decide

theorem art28_timing_imported_goods_negated_iff (goodsImported : FactStatus) (customsDeclarationImportDay : FactStatus) (taxLiabilityArisesOnImportDeclarationDay : FactStatus) :
    art28TimingImportedGoods.expected goodsImported customsDeclarationImportDay taxLiabilityArisesOnImportDeclarationDay = .negated ↔ ((goodsImported = .established ∧ customsDeclarationImportDay = .established) ∧ taxLiabilityArisesOnImportDeclarationDay = .negated) := by
  cases goodsImported <;> cases customsDeclarationImportDay <;> cases taxLiabilityArisesOnImportDeclarationDay <;> decide

theorem art28_timing_imported_goods_gate_undetermined_witness :
    art28TimingImportedGoods.expected .established .undetermined .established = .undetermined ∧
    art28TimingImportedGoods.expected .undetermined .established .established = .undetermined ∧
    art28TimingImportedGoods.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art28_timing_imported_goods_provision_article : art28TimingImportedGoods.provision.article = .ordinary 28 := by decide

theorem art28_withholding_timing_follows_taxpayer_states :
    art28WithholdingTimingFollowsTaxpayer.expected .established .established = .established ∧
    art28WithholdingTimingFollowsTaxpayer.expected .established .negated = .negated ∧
    art28WithholdingTimingFollowsTaxpayer.expected .established .undetermined = .undetermined := by decide

theorem art28_withholding_timing_follows_taxpayer_established_iff (taxpayerVatLiabilityArises : FactStatus) (withholdingLiabilityArisesOnSameDay : FactStatus) :
    art28WithholdingTimingFollowsTaxpayer.expected taxpayerVatLiabilityArises withholdingLiabilityArisesOnSameDay = .established ↔ (taxpayerVatLiabilityArises = .established ∧ withholdingLiabilityArisesOnSameDay = .established) := by
  cases taxpayerVatLiabilityArises <;> cases withholdingLiabilityArisesOnSameDay <;> decide

theorem art28_withholding_timing_follows_taxpayer_negated_iff (taxpayerVatLiabilityArises : FactStatus) (withholdingLiabilityArisesOnSameDay : FactStatus) :
    art28WithholdingTimingFollowsTaxpayer.expected taxpayerVatLiabilityArises withholdingLiabilityArisesOnSameDay = .negated ↔ (taxpayerVatLiabilityArises = .established ∧ withholdingLiabilityArisesOnSameDay = .negated) := by
  cases taxpayerVatLiabilityArises <;> cases withholdingLiabilityArisesOnSameDay <;> decide

theorem art28_withholding_timing_follows_taxpayer_gate_undetermined_witness :
    art28WithholdingTimingFollowsTaxpayer.expected .undetermined .established = .undetermined := by decide

theorem art28_withholding_timing_follows_taxpayer_provision_article : art28WithholdingTimingFollowsTaxpayer.provision.article = .ordinary 28 := by decide

theorem art29_fixed_place_taxpayer_filing_location_states :
    art29FixedPlaceTaxpayerFilingLocation.expected .established .established = .established ∧
    art29FixedPlaceTaxpayerFilingLocation.expected .established .negated = .negated ∧
    art29FixedPlaceTaxpayerFilingLocation.expected .established .undetermined = .undetermined := by decide

theorem art29_fixed_place_taxpayer_filing_location_established_iff (fixedProductionOrBusinessPlace : FactStatus) (fileAtInstitutionOrResidenceAuthority : FactStatus) :
    art29FixedPlaceTaxpayerFilingLocation.expected fixedProductionOrBusinessPlace fileAtInstitutionOrResidenceAuthority = .established ↔ (fixedProductionOrBusinessPlace = .established ∧ fileAtInstitutionOrResidenceAuthority = .established) := by
  cases fixedProductionOrBusinessPlace <;> cases fileAtInstitutionOrResidenceAuthority <;> decide

theorem art29_fixed_place_taxpayer_filing_location_negated_iff (fixedProductionOrBusinessPlace : FactStatus) (fileAtInstitutionOrResidenceAuthority : FactStatus) :
    art29FixedPlaceTaxpayerFilingLocation.expected fixedProductionOrBusinessPlace fileAtInstitutionOrResidenceAuthority = .negated ↔ (fixedProductionOrBusinessPlace = .established ∧ fileAtInstitutionOrResidenceAuthority = .negated) := by
  cases fixedProductionOrBusinessPlace <;> cases fileAtInstitutionOrResidenceAuthority <;> decide

theorem art29_fixed_place_taxpayer_filing_location_gate_undetermined_witness :
    art29FixedPlaceTaxpayerFilingLocation.expected .undetermined .established = .undetermined := by decide

theorem art29_fixed_place_taxpayer_filing_location_provision_article : art29FixedPlaceTaxpayerFilingLocation.provision.article = .ordinary 29 := by decide

theorem art29_branch_separate_filing_and_approved_consolidation_states :
    (art29BranchSeparateFilingAndApprovedConsolidation.expected .established .established .established .established).1 = .established ∧ (art29BranchSeparateFilingAndApprovedConsolidation.expected .established .established .established .established).2 = .established ∧
    (art29BranchSeparateFilingAndApprovedConsolidation.expected .established .negated .established .established).1 = .negated ∧ (art29BranchSeparateFilingAndApprovedConsolidation.expected .established .negated .established .established).2 = .established ∧
    (art29BranchSeparateFilingAndApprovedConsolidation.expected .established .undetermined .established .established).1 = .undetermined ∧ (art29BranchSeparateFilingAndApprovedConsolidation.expected .established .undetermined .established .established).2 = .established ∧
    (art29BranchSeparateFilingAndApprovedConsolidation.expected .established .established .established .undetermined).1 = .established ∧ (art29BranchSeparateFilingAndApprovedConsolidation.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art29_branch_separate_filing_and_approved_consolidation_components_distinct :
    (art29BranchSeparateFilingAndApprovedConsolidation.expected .established .established .established .negated).1 = .established ∧ (art29BranchSeparateFilingAndApprovedConsolidation.expected .established .established .established .negated).2 = .negated := by decide

theorem art29_branch_separate_filing_and_approved_consolidation_gate_undetermined_witness :
    (art29BranchSeparateFilingAndApprovedConsolidation.expected .undetermined .established .established .established).1 = .undetermined ∧ (art29BranchSeparateFilingAndApprovedConsolidation.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art29BranchSeparateFilingAndApprovedConsolidation.expected .established .established .undetermined .established).1 = .established ∧ (art29BranchSeparateFilingAndApprovedConsolidation.expected .established .established .undetermined .established).2 = .undetermined ∧
    (art29BranchSeparateFilingAndApprovedConsolidation.expected .undetermined .established .undetermined .established).1 = .undetermined ∧ (art29BranchSeparateFilingAndApprovedConsolidation.expected .undetermined .established .undetermined .established).2 = .undetermined := by decide

theorem art29_branch_separate_filing_and_approved_consolidation_provision_article : art29BranchSeparateFilingAndApprovedConsolidation.provision.article = .ordinary 29 := by decide

theorem art29_no_fixed_place_filing_and_backstop_states :
    (art29NoFixedPlaceFilingAndBackstop.expected .established .established .established .established).1 = .established ∧ (art29NoFixedPlaceFilingAndBackstop.expected .established .established .established .established).2 = .established ∧
    (art29NoFixedPlaceFilingAndBackstop.expected .established .negated .established .established).1 = .negated ∧ (art29NoFixedPlaceFilingAndBackstop.expected .established .negated .established .established).2 = .established ∧
    (art29NoFixedPlaceFilingAndBackstop.expected .established .undetermined .established .established).1 = .undetermined ∧ (art29NoFixedPlaceFilingAndBackstop.expected .established .undetermined .established .established).2 = .established ∧
    (art29NoFixedPlaceFilingAndBackstop.expected .established .established .established .undetermined).1 = .established ∧ (art29NoFixedPlaceFilingAndBackstop.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art29_no_fixed_place_filing_and_backstop_components_distinct :
    (art29NoFixedPlaceFilingAndBackstop.expected .established .established .established .negated).1 = .established ∧ (art29NoFixedPlaceFilingAndBackstop.expected .established .established .established .negated).2 = .negated := by decide

theorem art29_no_fixed_place_filing_and_backstop_gate_undetermined_witness :
    (art29NoFixedPlaceFilingAndBackstop.expected .undetermined .established .established .established).1 = .undetermined ∧ (art29NoFixedPlaceFilingAndBackstop.expected .undetermined .established .established .established).2 = .established ∧
    (art29NoFixedPlaceFilingAndBackstop.expected .established .established .undetermined .established).1 = .established ∧ (art29NoFixedPlaceFilingAndBackstop.expected .established .established .undetermined .established).2 = .undetermined := by decide

theorem art29_no_fixed_place_filing_and_backstop_provision_article : art29NoFixedPlaceFilingAndBackstop.provision.article = .ordinary 29 := by decide

theorem art29_natural_person_real_estate_and_construction_filing_states :
    art29NaturalPersonRealEstateAndConstructionFiling.expected .established .established .established = .established ∧
    art29NaturalPersonRealEstateAndConstructionFiling.expected .established .established .negated = .negated ∧
    art29NaturalPersonRealEstateAndConstructionFiling.expected .established .established .undetermined = .undetermined := by decide

theorem art29_natural_person_real_estate_and_construction_filing_established_iff (naturalPersonSellsOrLeasesRealEstate : FactStatus) (transfersNaturalResourceRightsOrProvidesConstructionServices : FactStatus) (fileAtCorrespondingLocationAuthority : FactStatus) :
    art29NaturalPersonRealEstateAndConstructionFiling.expected naturalPersonSellsOrLeasesRealEstate transfersNaturalResourceRightsOrProvidesConstructionServices fileAtCorrespondingLocationAuthority = .established ↔ ((naturalPersonSellsOrLeasesRealEstate = .established ∨ transfersNaturalResourceRightsOrProvidesConstructionServices = .established) ∧ fileAtCorrespondingLocationAuthority = .established) := by
  cases naturalPersonSellsOrLeasesRealEstate <;> cases transfersNaturalResourceRightsOrProvidesConstructionServices <;> cases fileAtCorrespondingLocationAuthority <;> decide

theorem art29_natural_person_real_estate_and_construction_filing_negated_iff (naturalPersonSellsOrLeasesRealEstate : FactStatus) (transfersNaturalResourceRightsOrProvidesConstructionServices : FactStatus) (fileAtCorrespondingLocationAuthority : FactStatus) :
    art29NaturalPersonRealEstateAndConstructionFiling.expected naturalPersonSellsOrLeasesRealEstate transfersNaturalResourceRightsOrProvidesConstructionServices fileAtCorrespondingLocationAuthority = .negated ↔ ((naturalPersonSellsOrLeasesRealEstate = .established ∨ transfersNaturalResourceRightsOrProvidesConstructionServices = .established) ∧ fileAtCorrespondingLocationAuthority = .negated) := by
  cases naturalPersonSellsOrLeasesRealEstate <;> cases transfersNaturalResourceRightsOrProvidesConstructionServices <;> cases fileAtCorrespondingLocationAuthority <;> decide

theorem art29_natural_person_real_estate_and_construction_filing_gate_undetermined_witness :
    art29NaturalPersonRealEstateAndConstructionFiling.expected .undetermined .established .established = .established ∧
    art29NaturalPersonRealEstateAndConstructionFiling.expected .established .undetermined .established = .established ∧
    art29NaturalPersonRealEstateAndConstructionFiling.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art29_natural_person_real_estate_and_construction_filing_provision_article : art29NaturalPersonRealEstateAndConstructionFiling.provision.article = .ordinary 29 := by decide

theorem art29_imported_goods_filing_location_states :
    art29ImportedGoodsFilingLocation.expected .established .established = .established ∧
    art29ImportedGoodsFilingLocation.expected .established .negated = .negated ∧
    art29ImportedGoodsFilingLocation.expected .established .undetermined = .undetermined := by decide

theorem art29_imported_goods_filing_location_established_iff (importedGoodsTaxpayer : FactStatus) (declareAtCustomsPrescribedLocation : FactStatus) :
    art29ImportedGoodsFilingLocation.expected importedGoodsTaxpayer declareAtCustomsPrescribedLocation = .established ↔ (importedGoodsTaxpayer = .established ∧ declareAtCustomsPrescribedLocation = .established) := by
  cases importedGoodsTaxpayer <;> cases declareAtCustomsPrescribedLocation <;> decide

theorem art29_imported_goods_filing_location_negated_iff (importedGoodsTaxpayer : FactStatus) (declareAtCustomsPrescribedLocation : FactStatus) :
    art29ImportedGoodsFilingLocation.expected importedGoodsTaxpayer declareAtCustomsPrescribedLocation = .negated ↔ (importedGoodsTaxpayer = .established ∧ declareAtCustomsPrescribedLocation = .negated) := by
  cases importedGoodsTaxpayer <;> cases declareAtCustomsPrescribedLocation <;> decide

theorem art29_imported_goods_filing_location_gate_undetermined_witness :
    art29ImportedGoodsFilingLocation.expected .undetermined .established = .undetermined := by decide

theorem art29_imported_goods_filing_location_provision_article : art29ImportedGoodsFilingLocation.provision.article = .ordinary 29 := by decide

theorem art29_withholding_agent_filing_location_states :
    (art29WithholdingAgentFilingLocation.expected .established .established .established .established).1 = .established ∧ (art29WithholdingAgentFilingLocation.expected .established .established .established .established).2 = .established ∧
    (art29WithholdingAgentFilingLocation.expected .established .negated .established .established).1 = .negated ∧ (art29WithholdingAgentFilingLocation.expected .established .negated .established .established).2 = .established ∧
    (art29WithholdingAgentFilingLocation.expected .established .undetermined .established .established).1 = .undetermined ∧ (art29WithholdingAgentFilingLocation.expected .established .undetermined .established .established).2 = .established ∧
    (art29WithholdingAgentFilingLocation.expected .established .established .established .undetermined).1 = .established ∧ (art29WithholdingAgentFilingLocation.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art29_withholding_agent_filing_location_components_distinct :
    (art29WithholdingAgentFilingLocation.expected .established .established .established .negated).1 = .established ∧ (art29WithholdingAgentFilingLocation.expected .established .established .established .negated).2 = .negated := by decide

theorem art29_withholding_agent_filing_location_gate_undetermined_witness :
    (art29WithholdingAgentFilingLocation.expected .undetermined .established .established .established).1 = .undetermined ∧ (art29WithholdingAgentFilingLocation.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art29WithholdingAgentFilingLocation.expected .established .established .undetermined .established).1 = .established ∧ (art29WithholdingAgentFilingLocation.expected .established .established .undetermined .established).2 = .undetermined ∧
    (art29WithholdingAgentFilingLocation.expected .undetermined .established .undetermined .established).1 = .undetermined ∧ (art29WithholdingAgentFilingLocation.expected .undetermined .established .undetermined .established).2 = .undetermined := by decide

theorem art29_withholding_agent_filing_location_provision_article : art29WithholdingAgentFilingLocation.provision.article = .ordinary 29 := by decide

theorem art30_tax_period_determination_power_states :
    art30TaxPeriodDeterminationPower.expected .established .established = .established ∧
    art30TaxPeriodDeterminationPower.expected .established .negated = .negated ∧
    art30TaxPeriodDeterminationPower.expected .established .undetermined = .undetermined := by decide

theorem art30_tax_period_determination_power_established_iff (basedOnAmountOfTaxPayable : FactStatus) (taxAuthorityDeterminesSpecificTaxPeriod : FactStatus) :
    art30TaxPeriodDeterminationPower.expected basedOnAmountOfTaxPayable taxAuthorityDeterminesSpecificTaxPeriod = .established ↔ (basedOnAmountOfTaxPayable = .established ∧ taxAuthorityDeterminesSpecificTaxPeriod = .established) := by
  cases basedOnAmountOfTaxPayable <;> cases taxAuthorityDeterminesSpecificTaxPeriod <;> decide

theorem art30_tax_period_determination_power_negated_iff (basedOnAmountOfTaxPayable : FactStatus) (taxAuthorityDeterminesSpecificTaxPeriod : FactStatus) :
    art30TaxPeriodDeterminationPower.expected basedOnAmountOfTaxPayable taxAuthorityDeterminesSpecificTaxPeriod = .negated ↔ (basedOnAmountOfTaxPayable = .established ∧ taxAuthorityDeterminesSpecificTaxPeriod = .negated) := by
  cases basedOnAmountOfTaxPayable <;> cases taxAuthorityDeterminesSpecificTaxPeriod <;> decide

theorem art30_tax_period_determination_power_gate_undetermined_witness :
    art30TaxPeriodDeterminationPower.expected .undetermined .established = .undetermined := by decide

theorem art30_tax_period_determination_power_provision_article : art30TaxPeriodDeterminationPower.provision.article = .ordinary 30 := by decide

theorem art30_per_transaction_permission_states :
    art30PerTransactionPermission.expected .established .established = .established ∧
    art30PerTransactionPermission.expected .established .negated = .negated ∧
    art30PerTransactionPermission.expected .established .undetermined = .undetermined := by decide

theorem art30_per_transaction_permission_established_iff (taxpayerInfrequentlyConductsTaxableTransactions : FactStatus) (mayPayTaxPerTransaction : FactStatus) :
    art30PerTransactionPermission.expected taxpayerInfrequentlyConductsTaxableTransactions mayPayTaxPerTransaction = .established ↔ (taxpayerInfrequentlyConductsTaxableTransactions = .established ∧ mayPayTaxPerTransaction = .established) := by
  cases taxpayerInfrequentlyConductsTaxableTransactions <;> cases mayPayTaxPerTransaction <;> decide

theorem art30_per_transaction_permission_negated_iff (taxpayerInfrequentlyConductsTaxableTransactions : FactStatus) (mayPayTaxPerTransaction : FactStatus) :
    art30PerTransactionPermission.expected taxpayerInfrequentlyConductsTaxableTransactions mayPayTaxPerTransaction = .negated ↔ (taxpayerInfrequentlyConductsTaxableTransactions = .established ∧ mayPayTaxPerTransaction = .negated) := by
  cases taxpayerInfrequentlyConductsTaxableTransactions <;> cases mayPayTaxPerTransaction <;> decide

theorem art30_per_transaction_permission_gate_undetermined_witness :
    art30PerTransactionPermission.expected .undetermined .established = .undetermined := by decide

theorem art30_per_transaction_permission_provision_article : art30PerTransactionPermission.provision.article = .ordinary 30 := by decide

theorem art30_monthly_or_quarterly_declaration_deadline_states :
    art30MonthlyOrQuarterlyDeclarationDeadline.expected .established .established .established = .established ∧
    art30MonthlyOrQuarterlyDeclarationDeadline.expected .established .established .negated = .negated ∧
    art30MonthlyOrQuarterlyDeclarationDeadline.expected .established .established .undetermined = .undetermined := by decide

theorem art30_monthly_or_quarterly_declaration_deadline_established_iff (oneMonthOrOneQuarterAsTaxPeriod : FactStatus) (fifteenDaysFromPeriodEndDeterminedExternally : FactStatus) (declareAndPayWithinDeadline : FactStatus) :
    art30MonthlyOrQuarterlyDeclarationDeadline.expected oneMonthOrOneQuarterAsTaxPeriod fifteenDaysFromPeriodEndDeterminedExternally declareAndPayWithinDeadline = .established ↔ ((oneMonthOrOneQuarterAsTaxPeriod = .established ∧ fifteenDaysFromPeriodEndDeterminedExternally = .established) ∧ declareAndPayWithinDeadline = .established) := by
  cases oneMonthOrOneQuarterAsTaxPeriod <;> cases fifteenDaysFromPeriodEndDeterminedExternally <;> cases declareAndPayWithinDeadline <;> decide

theorem art30_monthly_or_quarterly_declaration_deadline_negated_iff (oneMonthOrOneQuarterAsTaxPeriod : FactStatus) (fifteenDaysFromPeriodEndDeterminedExternally : FactStatus) (declareAndPayWithinDeadline : FactStatus) :
    art30MonthlyOrQuarterlyDeclarationDeadline.expected oneMonthOrOneQuarterAsTaxPeriod fifteenDaysFromPeriodEndDeterminedExternally declareAndPayWithinDeadline = .negated ↔ ((oneMonthOrOneQuarterAsTaxPeriod = .established ∧ fifteenDaysFromPeriodEndDeterminedExternally = .established) ∧ declareAndPayWithinDeadline = .negated) := by
  cases oneMonthOrOneQuarterAsTaxPeriod <;> cases fifteenDaysFromPeriodEndDeterminedExternally <;> cases declareAndPayWithinDeadline <;> decide

theorem art30_monthly_or_quarterly_declaration_deadline_gate_undetermined_witness :
    art30MonthlyOrQuarterlyDeclarationDeadline.expected .established .undetermined .established = .undetermined ∧
    art30MonthlyOrQuarterlyDeclarationDeadline.expected .undetermined .established .established = .undetermined ∧
    art30MonthlyOrQuarterlyDeclarationDeadline.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art30_monthly_or_quarterly_declaration_deadline_provision_article : art30MonthlyOrQuarterlyDeclarationDeadline.provision.article = .ordinary 30 := by decide

theorem art30_ten_or_fifteen_day_declaration_deadline_states :
    art30TenOrFifteenDayDeclarationDeadline.expected .established .established .established = .established ∧
    art30TenOrFifteenDayDeclarationDeadline.expected .established .established .negated = .negated ∧
    art30TenOrFifteenDayDeclarationDeadline.expected .established .established .undetermined = .undetermined := by decide

theorem art30_ten_or_fifteen_day_declaration_deadline_established_iff (tenOrFifteenDaysAsTaxPeriod : FactStatus) (fifteenDaysFromFirstDayOfNextMonthDeterminedExternally : FactStatus) (declareAndPayWithinDeadline : FactStatus) :
    art30TenOrFifteenDayDeclarationDeadline.expected tenOrFifteenDaysAsTaxPeriod fifteenDaysFromFirstDayOfNextMonthDeterminedExternally declareAndPayWithinDeadline = .established ↔ ((tenOrFifteenDaysAsTaxPeriod = .established ∧ fifteenDaysFromFirstDayOfNextMonthDeterminedExternally = .established) ∧ declareAndPayWithinDeadline = .established) := by
  cases tenOrFifteenDaysAsTaxPeriod <;> cases fifteenDaysFromFirstDayOfNextMonthDeterminedExternally <;> cases declareAndPayWithinDeadline <;> decide

theorem art30_ten_or_fifteen_day_declaration_deadline_negated_iff (tenOrFifteenDaysAsTaxPeriod : FactStatus) (fifteenDaysFromFirstDayOfNextMonthDeterminedExternally : FactStatus) (declareAndPayWithinDeadline : FactStatus) :
    art30TenOrFifteenDayDeclarationDeadline.expected tenOrFifteenDaysAsTaxPeriod fifteenDaysFromFirstDayOfNextMonthDeterminedExternally declareAndPayWithinDeadline = .negated ↔ ((tenOrFifteenDaysAsTaxPeriod = .established ∧ fifteenDaysFromFirstDayOfNextMonthDeterminedExternally = .established) ∧ declareAndPayWithinDeadline = .negated) := by
  cases tenOrFifteenDaysAsTaxPeriod <;> cases fifteenDaysFromFirstDayOfNextMonthDeterminedExternally <;> cases declareAndPayWithinDeadline <;> decide

theorem art30_ten_or_fifteen_day_declaration_deadline_gate_undetermined_witness :
    art30TenOrFifteenDayDeclarationDeadline.expected .established .undetermined .established = .undetermined ∧
    art30TenOrFifteenDayDeclarationDeadline.expected .undetermined .established .established = .undetermined ∧
    art30TenOrFifteenDayDeclarationDeadline.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art30_ten_or_fifteen_day_declaration_deadline_provision_article : art30TenOrFifteenDayDeclarationDeadline.provision.article = .ordinary 30 := by decide

theorem art30_withholding_agent_follows_preceding_two_paragraphs_states :
    art30WithholdingAgentFollowsPrecedingTwoParagraphs.expected .established .established = .established ∧
    art30WithholdingAgentFollowsPrecedingTwoParagraphs.expected .established .negated = .negated ∧
    art30WithholdingAgentFollowsPrecedingTwoParagraphs.expected .established .undetermined = .undetermined := by decide

theorem art30_withholding_agent_follows_preceding_two_paragraphs_established_iff (withholdingAgentRemitsTax : FactStatus) (taxPeriodAndDeclarationDeadlineFollowPrecedingTwoParagraphs : FactStatus) :
    art30WithholdingAgentFollowsPrecedingTwoParagraphs.expected withholdingAgentRemitsTax taxPeriodAndDeclarationDeadlineFollowPrecedingTwoParagraphs = .established ↔ (withholdingAgentRemitsTax = .established ∧ taxPeriodAndDeclarationDeadlineFollowPrecedingTwoParagraphs = .established) := by
  cases withholdingAgentRemitsTax <;> cases taxPeriodAndDeclarationDeadlineFollowPrecedingTwoParagraphs <;> decide

theorem art30_withholding_agent_follows_preceding_two_paragraphs_negated_iff (withholdingAgentRemitsTax : FactStatus) (taxPeriodAndDeclarationDeadlineFollowPrecedingTwoParagraphs : FactStatus) :
    art30WithholdingAgentFollowsPrecedingTwoParagraphs.expected withholdingAgentRemitsTax taxPeriodAndDeclarationDeadlineFollowPrecedingTwoParagraphs = .negated ↔ (withholdingAgentRemitsTax = .established ∧ taxPeriodAndDeclarationDeadlineFollowPrecedingTwoParagraphs = .negated) := by
  cases withholdingAgentRemitsTax <;> cases taxPeriodAndDeclarationDeadlineFollowPrecedingTwoParagraphs <;> decide

theorem art30_withholding_agent_follows_preceding_two_paragraphs_gate_undetermined_witness :
    art30WithholdingAgentFollowsPrecedingTwoParagraphs.expected .undetermined .established = .undetermined := by decide

theorem art30_withholding_agent_follows_preceding_two_paragraphs_provision_article : art30WithholdingAgentFollowsPrecedingTwoParagraphs.provision.article = .ordinary 30 := by decide

theorem art30_imported_goods_customs_deadline_states :
    art30ImportedGoodsCustomsDeadline.expected .established .established = .established ∧
    art30ImportedGoodsCustomsDeadline.expected .established .negated = .negated ∧
    art30ImportedGoodsCustomsDeadline.expected .established .undetermined = .undetermined := by decide

theorem art30_imported_goods_customs_deadline_established_iff (taxpayerImportsGoods : FactStatus) (declareAndPayWithinCustomsPrescribedPeriod : FactStatus) :
    art30ImportedGoodsCustomsDeadline.expected taxpayerImportsGoods declareAndPayWithinCustomsPrescribedPeriod = .established ↔ (taxpayerImportsGoods = .established ∧ declareAndPayWithinCustomsPrescribedPeriod = .established) := by
  cases taxpayerImportsGoods <;> cases declareAndPayWithinCustomsPrescribedPeriod <;> decide

theorem art30_imported_goods_customs_deadline_negated_iff (taxpayerImportsGoods : FactStatus) (declareAndPayWithinCustomsPrescribedPeriod : FactStatus) :
    art30ImportedGoodsCustomsDeadline.expected taxpayerImportsGoods declareAndPayWithinCustomsPrescribedPeriod = .negated ↔ (taxpayerImportsGoods = .established ∧ declareAndPayWithinCustomsPrescribedPeriod = .negated) := by
  cases taxpayerImportsGoods <;> cases declareAndPayWithinCustomsPrescribedPeriod <;> decide

theorem art30_imported_goods_customs_deadline_gate_undetermined_witness :
    art30ImportedGoodsCustomsDeadline.expected .undetermined .established = .undetermined := by decide

theorem art30_imported_goods_customs_deadline_provision_article : art30ImportedGoodsCustomsDeadline.provision.article = .ordinary 30 := by decide

theorem art31_prepayment_duty_ten_or_fifteen_day_period_states :
    art31PrepaymentDutyTenOrFifteenDayPeriod.expected .established .established .established = .established ∧
    art31PrepaymentDutyTenOrFifteenDayPeriod.expected .established .established .negated = .negated ∧
    art31PrepaymentDutyTenOrFifteenDayPeriod.expected .established .established .undetermined = .undetermined := by decide

theorem art31_prepayment_duty_ten_or_fifteen_day_period_established_iff (tenOrFifteenDaysAsTaxPeriod : FactStatus) (fiveDaysFromPeriodEndDeterminedExternally : FactStatus) (prepayTaxWithinDeadline : FactStatus) :
    art31PrepaymentDutyTenOrFifteenDayPeriod.expected tenOrFifteenDaysAsTaxPeriod fiveDaysFromPeriodEndDeterminedExternally prepayTaxWithinDeadline = .established ↔ ((tenOrFifteenDaysAsTaxPeriod = .established ∧ fiveDaysFromPeriodEndDeterminedExternally = .established) ∧ prepayTaxWithinDeadline = .established) := by
  cases tenOrFifteenDaysAsTaxPeriod <;> cases fiveDaysFromPeriodEndDeterminedExternally <;> cases prepayTaxWithinDeadline <;> decide

theorem art31_prepayment_duty_ten_or_fifteen_day_period_negated_iff (tenOrFifteenDaysAsTaxPeriod : FactStatus) (fiveDaysFromPeriodEndDeterminedExternally : FactStatus) (prepayTaxWithinDeadline : FactStatus) :
    art31PrepaymentDutyTenOrFifteenDayPeriod.expected tenOrFifteenDaysAsTaxPeriod fiveDaysFromPeriodEndDeterminedExternally prepayTaxWithinDeadline = .negated ↔ ((tenOrFifteenDaysAsTaxPeriod = .established ∧ fiveDaysFromPeriodEndDeterminedExternally = .established) ∧ prepayTaxWithinDeadline = .negated) := by
  cases tenOrFifteenDaysAsTaxPeriod <;> cases fiveDaysFromPeriodEndDeterminedExternally <;> cases prepayTaxWithinDeadline <;> decide

theorem art31_prepayment_duty_ten_or_fifteen_day_period_gate_undetermined_witness :
    art31PrepaymentDutyTenOrFifteenDayPeriod.expected .established .undetermined .established = .undetermined ∧
    art31PrepaymentDutyTenOrFifteenDayPeriod.expected .undetermined .established .established = .undetermined ∧
    art31PrepaymentDutyTenOrFifteenDayPeriod.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art31_prepayment_duty_ten_or_fifteen_day_period_provision_article : art31PrepaymentDutyTenOrFifteenDayPeriod.provision.article = .ordinary 31 := by decide

theorem art31_alternate_law_or_regulation_prepayment_exception_states :
    art31AlternateLawOrRegulationPrepaymentException.expected .established .established = .established ∧
    art31AlternateLawOrRegulationPrepaymentException.expected .established .negated = .negated ∧
    art31AlternateLawOrRegulationPrepaymentException.expected .established .undetermined = .undetermined := by decide

theorem art31_alternate_law_or_regulation_prepayment_exception_established_iff (lawsOrAdministrativeRegulationsProvideOtherwiseOnPrepayment : FactStatus) (followThoseProvisions : FactStatus) :
    art31AlternateLawOrRegulationPrepaymentException.expected lawsOrAdministrativeRegulationsProvideOtherwiseOnPrepayment followThoseProvisions = .established ↔ (lawsOrAdministrativeRegulationsProvideOtherwiseOnPrepayment = .established ∧ followThoseProvisions = .established) := by
  cases lawsOrAdministrativeRegulationsProvideOtherwiseOnPrepayment <;> cases followThoseProvisions <;> decide

theorem art31_alternate_law_or_regulation_prepayment_exception_negated_iff (lawsOrAdministrativeRegulationsProvideOtherwiseOnPrepayment : FactStatus) (followThoseProvisions : FactStatus) :
    art31AlternateLawOrRegulationPrepaymentException.expected lawsOrAdministrativeRegulationsProvideOtherwiseOnPrepayment followThoseProvisions = .negated ↔ (lawsOrAdministrativeRegulationsProvideOtherwiseOnPrepayment = .established ∧ followThoseProvisions = .negated) := by
  cases lawsOrAdministrativeRegulationsProvideOtherwiseOnPrepayment <;> cases followThoseProvisions <;> decide

theorem art31_alternate_law_or_regulation_prepayment_exception_gate_undetermined_witness :
    art31AlternateLawOrRegulationPrepaymentException.expected .undetermined .established = .undetermined := by decide

theorem art31_alternate_law_or_regulation_prepayment_exception_provision_article : art31AlternateLawOrRegulationPrepaymentException.provision.article = .ordinary 31 := by decide

theorem art32_tax_authority_levies_vat_states :
    art32TaxAuthorityLeviesVat.expected .established .established = .established ∧
    art32TaxAuthorityLeviesVat.expected .established .negated = .negated ∧
    art32TaxAuthorityLeviesVat.expected .established .undetermined = .undetermined := by decide

theorem art32_tax_authority_levies_vat_established_iff (vatLevyApplicable : FactStatus) (taxAuthorityLeviesVat : FactStatus) :
    art32TaxAuthorityLeviesVat.expected vatLevyApplicable taxAuthorityLeviesVat = .established ↔ (vatLevyApplicable = .established ∧ taxAuthorityLeviesVat = .established) := by
  cases vatLevyApplicable <;> cases taxAuthorityLeviesVat <;> decide

theorem art32_tax_authority_levies_vat_negated_iff (vatLevyApplicable : FactStatus) (taxAuthorityLeviesVat : FactStatus) :
    art32TaxAuthorityLeviesVat.expected vatLevyApplicable taxAuthorityLeviesVat = .negated ↔ (vatLevyApplicable = .established ∧ taxAuthorityLeviesVat = .negated) := by
  cases vatLevyApplicable <;> cases taxAuthorityLeviesVat <;> decide

theorem art32_tax_authority_levies_vat_gate_undetermined_witness :
    art32TaxAuthorityLeviesVat.expected .undetermined .established = .undetermined := by decide

theorem art32_tax_authority_levies_vat_provision_article : art32TaxAuthorityLeviesVat.provision.article = .ordinary 32 := by decide

theorem art32_customs_collects_on_imports_states :
    art32CustomsCollectsOnImports.expected .established .established = .established ∧
    art32CustomsCollectsOnImports.expected .established .negated = .negated ∧
    art32CustomsCollectsOnImports.expected .established .undetermined = .undetermined := by decide

theorem art32_customs_collects_on_imports_established_iff (goodsImported : FactStatus) (customsCollectsVatOnImports : FactStatus) :
    art32CustomsCollectsOnImports.expected goodsImported customsCollectsVatOnImports = .established ↔ (goodsImported = .established ∧ customsCollectsVatOnImports = .established) := by
  cases goodsImported <;> cases customsCollectsVatOnImports <;> decide

theorem art32_customs_collects_on_imports_negated_iff (goodsImported : FactStatus) (customsCollectsVatOnImports : FactStatus) :
    art32CustomsCollectsOnImports.expected goodsImported customsCollectsVatOnImports = .negated ↔ (goodsImported = .established ∧ customsCollectsVatOnImports = .negated) := by
  cases goodsImported <;> cases customsCollectsVatOnImports <;> decide

theorem art32_customs_collects_on_imports_gate_undetermined_witness :
    art32CustomsCollectsOnImports.expected .undetermined .established = .undetermined := by decide

theorem art32_customs_collects_on_imports_provision_article : art32CustomsCollectsOnImports.provision.article = .ordinary 32 := by decide

theorem art32_customs_information_sharing_duty_states :
    art32CustomsInformationSharingDuty.expected .established .established = .established ∧
    art32CustomsInformationSharingDuty.expected .established .negated = .negated ∧
    art32CustomsInformationSharingDuty.expected .established .undetermined = .undetermined := by decide

theorem art32_customs_information_sharing_duty_established_iff (customsCollectsVatAndHandlesExportDeclarations : FactStatus) (customsProvidesInformationToTaxAuthority : FactStatus) :
    art32CustomsInformationSharingDuty.expected customsCollectsVatAndHandlesExportDeclarations customsProvidesInformationToTaxAuthority = .established ↔ (customsCollectsVatAndHandlesExportDeclarations = .established ∧ customsProvidesInformationToTaxAuthority = .established) := by
  cases customsCollectsVatAndHandlesExportDeclarations <;> cases customsProvidesInformationToTaxAuthority <;> decide

theorem art32_customs_information_sharing_duty_negated_iff (customsCollectsVatAndHandlesExportDeclarations : FactStatus) (customsProvidesInformationToTaxAuthority : FactStatus) :
    art32CustomsInformationSharingDuty.expected customsCollectsVatAndHandlesExportDeclarations customsProvidesInformationToTaxAuthority = .negated ↔ (customsCollectsVatAndHandlesExportDeclarations = .established ∧ customsProvidesInformationToTaxAuthority = .negated) := by
  cases customsCollectsVatAndHandlesExportDeclarations <;> cases customsProvidesInformationToTaxAuthority <;> decide

theorem art32_customs_information_sharing_duty_gate_undetermined_witness :
    art32CustomsInformationSharingDuty.expected .undetermined .established = .undetermined := by decide

theorem art32_customs_information_sharing_duty_provision_article : art32CustomsInformationSharingDuty.provision.article = .ordinary 32 := by decide

theorem art32_state_council_rules_for_inbound_articles_states :
    art32StateCouncilRulesForInboundArticles.expected .established .established .established = .established ∧
    art32StateCouncilRulesForInboundArticles.expected .established .established .negated = .negated ∧
    art32StateCouncilRulesForInboundArticles.expected .established .established .undetermined = .undetermined := by decide

theorem art32_state_council_rules_for_inbound_articles_established_iff (individualCarriesOrMailsInboundArticles : FactStatus) (stateCouncilPrescribesLevyMeasures : FactStatus) (filedWithNpcStandingCommitteeForRecord : FactStatus) :
    art32StateCouncilRulesForInboundArticles.expected individualCarriesOrMailsInboundArticles stateCouncilPrescribesLevyMeasures filedWithNpcStandingCommitteeForRecord = .established ↔ (individualCarriesOrMailsInboundArticles = .established ∧ (stateCouncilPrescribesLevyMeasures = .established ∧ filedWithNpcStandingCommitteeForRecord = .established)) := by
  cases individualCarriesOrMailsInboundArticles <;> cases stateCouncilPrescribesLevyMeasures <;> cases filedWithNpcStandingCommitteeForRecord <;> decide

theorem art32_state_council_rules_for_inbound_articles_negated_iff (individualCarriesOrMailsInboundArticles : FactStatus) (stateCouncilPrescribesLevyMeasures : FactStatus) (filedWithNpcStandingCommitteeForRecord : FactStatus) :
    art32StateCouncilRulesForInboundArticles.expected individualCarriesOrMailsInboundArticles stateCouncilPrescribesLevyMeasures filedWithNpcStandingCommitteeForRecord = .negated ↔ (individualCarriesOrMailsInboundArticles = .established ∧ (stateCouncilPrescribesLevyMeasures = .negated ∨ filedWithNpcStandingCommitteeForRecord = .negated)) := by
  cases individualCarriesOrMailsInboundArticles <;> cases stateCouncilPrescribesLevyMeasures <;> cases filedWithNpcStandingCommitteeForRecord <;> decide

theorem art32_state_council_rules_for_inbound_articles_gate_undetermined_witness :
    art32StateCouncilRulesForInboundArticles.expected .undetermined .established .established = .undetermined := by decide

theorem art32_state_council_rules_for_inbound_articles_provision_article : art32StateCouncilRulesForInboundArticles.provision.article = .ordinary 32 := by decide

theorem art33_export_zero_rate_refund_declaration_duty_states :
    art33ExportZeroRateRefundDeclarationDuty.expected .established .established .established = .established ∧
    art33ExportZeroRateRefundDeclarationDuty.expected .established .established .negated = .negated ∧
    art33ExportZeroRateRefundDeclarationDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art33_export_zero_rate_refund_declaration_duty_established_iff (taxpayerExportsGoodsOrCrossBorderSellsServicesOrIntangibles : FactStatus) (zeroRateApplies : FactStatus) (declaresRefundOrExemptionToTaxAuthority : FactStatus) :
    art33ExportZeroRateRefundDeclarationDuty.expected taxpayerExportsGoodsOrCrossBorderSellsServicesOrIntangibles zeroRateApplies declaresRefundOrExemptionToTaxAuthority = .established ↔ ((taxpayerExportsGoodsOrCrossBorderSellsServicesOrIntangibles = .established ∧ zeroRateApplies = .established) ∧ declaresRefundOrExemptionToTaxAuthority = .established) := by
  cases taxpayerExportsGoodsOrCrossBorderSellsServicesOrIntangibles <;> cases zeroRateApplies <;> cases declaresRefundOrExemptionToTaxAuthority <;> decide

theorem art33_export_zero_rate_refund_declaration_duty_negated_iff (taxpayerExportsGoodsOrCrossBorderSellsServicesOrIntangibles : FactStatus) (zeroRateApplies : FactStatus) (declaresRefundOrExemptionToTaxAuthority : FactStatus) :
    art33ExportZeroRateRefundDeclarationDuty.expected taxpayerExportsGoodsOrCrossBorderSellsServicesOrIntangibles zeroRateApplies declaresRefundOrExemptionToTaxAuthority = .negated ↔ ((taxpayerExportsGoodsOrCrossBorderSellsServicesOrIntangibles = .established ∧ zeroRateApplies = .established) ∧ declaresRefundOrExemptionToTaxAuthority = .negated) := by
  cases taxpayerExportsGoodsOrCrossBorderSellsServicesOrIntangibles <;> cases zeroRateApplies <;> cases declaresRefundOrExemptionToTaxAuthority <;> decide

theorem art33_export_zero_rate_refund_declaration_duty_gate_undetermined_witness :
    art33ExportZeroRateRefundDeclarationDuty.expected .undetermined .established .established = .undetermined ∧
    art33ExportZeroRateRefundDeclarationDuty.expected .established .undetermined .established = .undetermined ∧
    art33ExportZeroRateRefundDeclarationDuty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art33_export_zero_rate_refund_declaration_duty_provision_article : art33ExportZeroRateRefundDeclarationDuty.provision.article = .ordinary 33 := by decide

theorem art33_state_council_refund_measures_states :
    art33StateCouncilRefundMeasures.expected .established .established = .established ∧
    art33StateCouncilRefundMeasures.expected .established .negated = .negated ∧
    art33StateCouncilRefundMeasures.expected .established .undetermined = .undetermined := by decide

theorem art33_state_council_refund_measures_established_iff (exportRefundOrExemptionMeasuresApply : FactStatus) (prescribedByStateCouncil : FactStatus) :
    art33StateCouncilRefundMeasures.expected exportRefundOrExemptionMeasuresApply prescribedByStateCouncil = .established ↔ (exportRefundOrExemptionMeasuresApply = .established ∧ prescribedByStateCouncil = .established) := by
  cases exportRefundOrExemptionMeasuresApply <;> cases prescribedByStateCouncil <;> decide

theorem art33_state_council_refund_measures_negated_iff (exportRefundOrExemptionMeasuresApply : FactStatus) (prescribedByStateCouncil : FactStatus) :
    art33StateCouncilRefundMeasures.expected exportRefundOrExemptionMeasuresApply prescribedByStateCouncil = .negated ↔ (exportRefundOrExemptionMeasuresApply = .established ∧ prescribedByStateCouncil = .negated) := by
  cases exportRefundOrExemptionMeasuresApply <;> cases prescribedByStateCouncil <;> decide

theorem art33_state_council_refund_measures_gate_undetermined_witness :
    art33StateCouncilRefundMeasures.expected .undetermined .established = .undetermined := by decide

theorem art33_state_council_refund_measures_provision_article : art33StateCouncilRefundMeasures.provision.article = .ordinary 33 := by decide

theorem art34_lawful_invoice_issuance_and_use_duty_states :
    art34LawfulInvoiceIssuanceAndUseDuty.expected .established .established = .established ∧
    art34LawfulInvoiceIssuanceAndUseDuty.expected .established .negated = .negated ∧
    art34LawfulInvoiceIssuanceAndUseDuty.expected .established .undetermined = .undetermined := by decide

theorem art34_lawful_invoice_issuance_and_use_duty_established_iff (taxpayerIssuesOrUsesVatInvoices : FactStatus) (lawfullyIssuesAndUsesVatInvoices : FactStatus) :
    art34LawfulInvoiceIssuanceAndUseDuty.expected taxpayerIssuesOrUsesVatInvoices lawfullyIssuesAndUsesVatInvoices = .established ↔ (taxpayerIssuesOrUsesVatInvoices = .established ∧ lawfullyIssuesAndUsesVatInvoices = .established) := by
  cases taxpayerIssuesOrUsesVatInvoices <;> cases lawfullyIssuesAndUsesVatInvoices <;> decide

theorem art34_lawful_invoice_issuance_and_use_duty_negated_iff (taxpayerIssuesOrUsesVatInvoices : FactStatus) (lawfullyIssuesAndUsesVatInvoices : FactStatus) :
    art34LawfulInvoiceIssuanceAndUseDuty.expected taxpayerIssuesOrUsesVatInvoices lawfullyIssuesAndUsesVatInvoices = .negated ↔ (taxpayerIssuesOrUsesVatInvoices = .established ∧ lawfullyIssuesAndUsesVatInvoices = .negated) := by
  cases taxpayerIssuesOrUsesVatInvoices <;> cases lawfullyIssuesAndUsesVatInvoices <;> decide

theorem art34_lawful_invoice_issuance_and_use_duty_gate_undetermined_witness :
    art34LawfulInvoiceIssuanceAndUseDuty.expected .undetermined .established = .undetermined := by decide

theorem art34_lawful_invoice_issuance_and_use_duty_provision_article : art34LawfulInvoiceIssuanceAndUseDuty.provision.article = .ordinary 34 := by decide

theorem art35_information_sharing_and_cooperation_mechanism_states :
    art35InformationSharingAndCooperationMechanism.expected .established .established = .established ∧
    art35InformationSharingAndCooperationMechanism.expected .established .negated = .negated ∧
    art35InformationSharingAndCooperationMechanism.expected .established .undetermined = .undetermined := by decide

theorem art35_information_sharing_and_cooperation_mechanism_established_iff (taxAuthorityAndListedDepartments : FactStatus) (establishVatTaxInformationSharingAndCooperationMechanism : FactStatus) :
    art35InformationSharingAndCooperationMechanism.expected taxAuthorityAndListedDepartments establishVatTaxInformationSharingAndCooperationMechanism = .established ↔ (taxAuthorityAndListedDepartments = .established ∧ establishVatTaxInformationSharingAndCooperationMechanism = .established) := by
  cases taxAuthorityAndListedDepartments <;> cases establishVatTaxInformationSharingAndCooperationMechanism <;> decide

theorem art35_information_sharing_and_cooperation_mechanism_negated_iff (taxAuthorityAndListedDepartments : FactStatus) (establishVatTaxInformationSharingAndCooperationMechanism : FactStatus) :
    art35InformationSharingAndCooperationMechanism.expected taxAuthorityAndListedDepartments establishVatTaxInformationSharingAndCooperationMechanism = .negated ↔ (taxAuthorityAndListedDepartments = .established ∧ establishVatTaxInformationSharingAndCooperationMechanism = .negated) := by
  cases taxAuthorityAndListedDepartments <;> cases establishVatTaxInformationSharingAndCooperationMechanism <;> decide

theorem art35_information_sharing_and_cooperation_mechanism_gate_undetermined_witness :
    art35InformationSharingAndCooperationMechanism.expected .undetermined .established = .undetermined := by decide

theorem art35_information_sharing_and_cooperation_mechanism_provision_article : art35InformationSharingAndCooperationMechanism.provision.article = .ordinary 35 := by decide

theorem art35_department_assistance_duty_states :
    art35DepartmentAssistanceDuty.expected .established .established .established = .established ∧
    art35DepartmentAssistanceDuty.expected .established .established .negated = .negated ∧
    art35DepartmentAssistanceDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art35_department_assistance_duty_established_iff (departmentsActUnderLawsAndAdministrativeRegulations : FactStatus) (withinTheirRespectiveDuties : FactStatus) (supportAndAssistTaxAuthorityInVatAdministration : FactStatus) :
    art35DepartmentAssistanceDuty.expected departmentsActUnderLawsAndAdministrativeRegulations withinTheirRespectiveDuties supportAndAssistTaxAuthorityInVatAdministration = .established ↔ ((departmentsActUnderLawsAndAdministrativeRegulations = .established ∧ withinTheirRespectiveDuties = .established) ∧ supportAndAssistTaxAuthorityInVatAdministration = .established) := by
  cases departmentsActUnderLawsAndAdministrativeRegulations <;> cases withinTheirRespectiveDuties <;> cases supportAndAssistTaxAuthorityInVatAdministration <;> decide

theorem art35_department_assistance_duty_negated_iff (departmentsActUnderLawsAndAdministrativeRegulations : FactStatus) (withinTheirRespectiveDuties : FactStatus) (supportAndAssistTaxAuthorityInVatAdministration : FactStatus) :
    art35DepartmentAssistanceDuty.expected departmentsActUnderLawsAndAdministrativeRegulations withinTheirRespectiveDuties supportAndAssistTaxAuthorityInVatAdministration = .negated ↔ ((departmentsActUnderLawsAndAdministrativeRegulations = .established ∧ withinTheirRespectiveDuties = .established) ∧ supportAndAssistTaxAuthorityInVatAdministration = .negated) := by
  cases departmentsActUnderLawsAndAdministrativeRegulations <;> cases withinTheirRespectiveDuties <;> cases supportAndAssistTaxAuthorityInVatAdministration <;> decide

theorem art35_department_assistance_duty_gate_undetermined_witness :
    art35DepartmentAssistanceDuty.expected .undetermined .established .established = .undetermined ∧
    art35DepartmentAssistanceDuty.expected .established .undetermined .established = .undetermined ∧
    art35DepartmentAssistanceDuty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art35_department_assistance_duty_provision_article : art35DepartmentAssistanceDuty.provision.article = .ordinary 35 := by decide

theorem art36_administration_referral_to_tax_collection_law_states :
    art36AdministrationReferralToTaxCollectionLaw.expected .established .established = .established ∧
    art36AdministrationReferralToTaxCollectionLaw.expected .established .negated = .negated ∧
    art36AdministrationReferralToTaxCollectionLaw.expected .established .undetermined = .undetermined := by decide

theorem art36_administration_referral_to_tax_collection_law_established_iff (vatAdministration : FactStatus) (followsThisLawAndTaxCollectionAdministrationLaw : FactStatus) :
    art36AdministrationReferralToTaxCollectionLaw.expected vatAdministration followsThisLawAndTaxCollectionAdministrationLaw = .established ↔ (vatAdministration = .established ∧ followsThisLawAndTaxCollectionAdministrationLaw = .established) := by
  cases vatAdministration <;> cases followsThisLawAndTaxCollectionAdministrationLaw <;> decide

theorem art36_administration_referral_to_tax_collection_law_negated_iff (vatAdministration : FactStatus) (followsThisLawAndTaxCollectionAdministrationLaw : FactStatus) :
    art36AdministrationReferralToTaxCollectionLaw.expected vatAdministration followsThisLawAndTaxCollectionAdministrationLaw = .negated ↔ (vatAdministration = .established ∧ followsThisLawAndTaxCollectionAdministrationLaw = .negated) := by
  cases vatAdministration <;> cases followsThisLawAndTaxCollectionAdministrationLaw <;> decide

theorem art36_administration_referral_to_tax_collection_law_gate_undetermined_witness :
    art36AdministrationReferralToTaxCollectionLaw.expected .undetermined .established = .undetermined := by decide

theorem art36_administration_referral_to_tax_collection_law_provision_article : art36AdministrationReferralToTaxCollectionLaw.provision.article = .ordinary 36 := by decide

theorem art37_liability_referral_states :
    art37LiabilityReferral.expected .established .established = .established ∧
    art37LiabilityReferral.expected .established .negated = .negated ∧
    art37LiabilityReferral.expected .established .undetermined = .undetermined := by decide

theorem art37_liability_referral_established_iff (taxpayerWithholdingAgentTaxAuthorityOrStaffViolatesThisLaw : FactStatus) (liabilityUnderTaxCollectionAdministrationLawAndRelatedLawsRegulations : FactStatus) :
    art37LiabilityReferral.expected taxpayerWithholdingAgentTaxAuthorityOrStaffViolatesThisLaw liabilityUnderTaxCollectionAdministrationLawAndRelatedLawsRegulations = .established ↔ (taxpayerWithholdingAgentTaxAuthorityOrStaffViolatesThisLaw = .established ∧ liabilityUnderTaxCollectionAdministrationLawAndRelatedLawsRegulations = .established) := by
  cases taxpayerWithholdingAgentTaxAuthorityOrStaffViolatesThisLaw <;> cases liabilityUnderTaxCollectionAdministrationLawAndRelatedLawsRegulations <;> decide

theorem art37_liability_referral_negated_iff (taxpayerWithholdingAgentTaxAuthorityOrStaffViolatesThisLaw : FactStatus) (liabilityUnderTaxCollectionAdministrationLawAndRelatedLawsRegulations : FactStatus) :
    art37LiabilityReferral.expected taxpayerWithholdingAgentTaxAuthorityOrStaffViolatesThisLaw liabilityUnderTaxCollectionAdministrationLawAndRelatedLawsRegulations = .negated ↔ (taxpayerWithholdingAgentTaxAuthorityOrStaffViolatesThisLaw = .established ∧ liabilityUnderTaxCollectionAdministrationLawAndRelatedLawsRegulations = .negated) := by
  cases taxpayerWithholdingAgentTaxAuthorityOrStaffViolatesThisLaw <;> cases liabilityUnderTaxCollectionAdministrationLawAndRelatedLawsRegulations <;> decide

theorem art37_liability_referral_gate_undetermined_witness :
    art37LiabilityReferral.expected .undetermined .established = .undetermined := by decide

theorem art37_liability_referral_provision_article : art37LiabilityReferral.provision.article = .ordinary 37 := by decide

end CnLaw.Semantics.Economic.ValueAddedTax.PreferentialPolicyAndCollectionAdministration
