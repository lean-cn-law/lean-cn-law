## 《证券法》证券交易：交易条件、短线交易与禁止的交易行为（`CnLaw/Semantics/CivilCommercial/Securities/SecuritiesTrading.lean`）

模块 `CnLaw.Semantics.CivilCommercial.Securities.SecuritiesTrading`，命名空间 `CnLaw.Semantics.SecuritiesTrading`。

依据 `corpus/securities_law.md` 第 35 至 61 条（2019-12-28 第二次修订，2020-03-01 施行）。本模块已登记全部 27 个条号的法源，其中 19 个条号有独立判断。第 39、41、43、46、47、48、49、60 条仅登记法源，未设独立判断。下表按条款列出 57 个公开定理，包括边界算例和列举完整性证明。

人员身份、行为、信息是否公开及损失等由外部输入。第 42、44 条的六个月期限按整数月判断，月内具体到期日不在模型范围内。

第 44 条适用于上市公司及股票在国务院批准的其他全国性证券交易场所交易的公司的持股 5% 以上股东、董事、监事和高级管理人员。模型分别判断交易间隔、收益归入和法定例外。收益归入函数只检查主体是否适用，以及是否先买后卖或先卖后买；交易间隔和例外须另行核对。

| 条款与边界 | 可执行定义 | 定理与边界算例 |
|---|---|---|
| 第 35 条：证券须依法发行并交付；未经依法发行，即使已交付也不得买卖 | `tradableSecurity` | `tradableSecurity_iff`、`unlawfullyIssued_not_tradable` |
| 第 36 条第 1 款：法律限制转让期限的，在限期内不得转让 | `transferPermitted` | `transferPermitted_iff` |
| 第 37 条：公开发行的证券在证券交易所或国务院批准的其他全国性证券交易场所交易；非公开发行的证券还可在按规定设立的区域性股权市场转让 | `tradingVenueAllowed` | `tradingVenueAllowed_iff` |
| 第 38 条：在证券交易所上市交易须采用公开的集中交易方式或证监会批准的其他方式 | `tradingMethodLawful` | `tradingMethodLawful_iff` |
| 第 40 条第 1 款：对所列五类人员，按是否处于任期或法定限期判断持有、买卖股票等股权性质证券的禁令是否适用 | `RestrictedPerson`、`holdingProhibited` | `holdingProhibited_iff` |
| 第 40 条第 2 款：成为所列人员时已持有该类证券的，必须依法转让；两个条件缺一即不触发 | `mustTransferOnJoining` | `mustTransferOnJoining_iff`、`mustTransferOnJoining_false_iff`、`mustTransferOnJoining_witness` |
| 第 40 条第 3 款：证券公司实施股权激励或员工持股计划时，其从业人员可按证监会规定持有、卖出本公司股权性质证券；例外单独判断 | `esopExemption` | `esopExemption_iff` |
| 第 42 条第 1 款：为发行出具审计报告、法律意见书等文件的机构和人员，在承销期内及期满后六个月内不得买卖该证券；期满后第六个月在内，第七个月在外 | `issuanceEngagementBlackout` | `issuanceEngagementBlackout_iff`、`issuance_blackout_six_months_in`、`issuance_blackout_seven_months_out` |
| 第 42 条第 2 款：其他受本款约束的业务，自接受委托日或更早的实际开展工作之日起，至文件公开后第五日止，不得买卖该证券，含首尾两日；起算日由外部给定 | `engagementBlackout` | `engagementBlackout_iff`、`engagement_blackout_boundary` |
| 第 44 条第 1 款：短线交易窗口要求第二次交易月份不早于首次交易月份，且间隔不超过六个月；相隔六个月计入，七个月排除 | `shortSwingWindow` | `shortSwingWindow_iff`、`short_swing_six_months_included` |
| 第 44 条第 1 款：适用主体在六个月内先买后卖或先卖后买，收益归公司；模型取卖价超过买价的差额，卖价不高于买价时收益为零 | `shortSwingProfit`、`shortSwingDisgorged` | `shortSwingProfit_positive_iff`、`shortSwingProfit_zero_iff`、`shortSwingDisgorged_iff` |
| 第 44 条第 1 款但书：证券公司因购入包销售后剩余股票而持股达到 5% 以上，或有证监会规定的其他情形，适用例外 | `shortSwingExempt` | `shortSwingExempt_iff` |
| 第 44 条第 2 款：董事、监事、高级管理人员及自然人股东的持股量，合计本人、配偶、父母、子女及利用他人账户持有的数量，合计数不低于本人持股量 | `relatedHoldings` | `relatedHoldings_eq_sum`、`relatedHoldings_ge_own` |
| 第 44 条第 3 款：董事会执行日须在股东请求日至请求日后第三十日之间，含两端；请求前或请求后第三十一日执行均不算按期履行 | `boardExecutionTimely` | `boardExecutionTimely_iff`、`board_execution_before_request_false`、`board_30_day_boundary` |
| 第 44 条第 3 款：股东已请求而董事会未在三十日内执行的，股东可为公司利益以自己名义直接起诉 | `shareholderDerivativeSuit` | `shareholderDerivativeSuit_iff` |
| 第 44 条第 4 款：董事会未按规定收回收益时，负有责任的董事承担连带责任 | `liableDirector` | `liableDirector_iff` |
| 第 45 条：程序化交易须符合证监会规定并向交易所报告；影响系统安全或正常交易秩序即不合规 | `programmaticTradingLawful` | `programmaticTradingLawful_iff`、`programmatic_trading_affects_system_barred` |
| 第 50 条：利用内幕信息交易的禁令适用于内幕信息知情人和非法获取内幕信息的人，任一身份即符合主体条件 | `insiderSubject` | `insiderSubject_iff` |
| 第 51 条：列举的九类主体均属内幕信息知情人；核对类别数量和列举完整性 | `InsiderCategory`、`listedInsider`、`insiderCategories` | `listedInsider_total`、`insiderCategories_length`、`insiderCategories_complete` |
| 第 52 条：模型以重大性和未公开两项输入判断内幕信息；第 80 条第 2 款、第 81 条第 2 款所列重大事件按尚未公开的情形核验 | `insideInformation` | `insideInformation_iff`、`statutoryMajorEvents_are_inside` |
| 第 53 条第 1、3 款：信息公开前，知情人和非法获取者不得买卖该公司证券、泄露信息或建议他人买卖；赔偿额取输入的投资者损失，模型不判断因果关系 | `insiderConductLawful`、`insiderDamages` | `insiderConductLawful_iff`、`insiderDamages_eq` |
| 第 54 条第 1 款：所列人员不得违规利用职务便利获取的内幕信息以外的其他未公开信息进行相关交易，或明示、暗示他人交易 | `undisclosedInfoConductLawful` | `undisclosedInfoConductLawful_iff` |
| 第 55 条第 1 款：核对八类操纵手段及列举完整性；另行判断是否实施操纵行为且影响或意图影响交易价格或交易量 | `ManipulationKind`、`manipulationForbidden`、`manipulationCategories`、`manipulationPunishable` | `manipulationForbidden_total`、`manipulationCategories_length`、`manipulationCategories_complete`、`manipulationPunishable_iff` |
| 第 56 条第 1、2 款：禁止编造、传播虚假或误导性信息扰乱市场；所列机构及人员作出虚假陈述或信息误导，即使未扰乱市场也不合规 | `falseInformationLawful` | `falseInformationLawful_iff` |
| 第 56 条第 3 款：传播媒介及相关报道人员不得从事与工作职责有利益冲突的证券买卖；利益冲突由外部认定 | `mediaConflictTrade` | `mediaConflictTrade_iff` |
| 第 57 条第 1 款：证券公司及其从业人员不得实施所列五类损害客户利益的行为；核对类别数量和列举完整性 | `ClientHarmKind`、`clientHarmForbidden`、`clientHarmCategories` | `clientHarmForbidden_total`、`clientHarmCategories_length`、`clientHarmCategories_complete` |
| 第 57 条第 2 款：对上述任一类行为，违反第 1 款且给客户造成的损失大于零时才触发赔偿责任；无违法事实或损失为零时均不触发 | `clientHarmLiability` | `clientHarmLiability_iff`、`clientHarmLiability_false_of_lawful`、`clientHarmLiability_false_of_no_loss`、`clientHarmLiability_witness` |
| 第 58 条：不得违规出借自己的证券账户或借用他人证券账户交易；两种行为均不存在才通过检查 | `accountUseLawful` | `accountUseLawful_iff` |
| 第 59 条第 2 款：投资者违规利用财政资金或银行信贷资金买卖证券即触发禁令；返回真表示禁止 | `publicFundsTradingProhibited` | `publicFundsTradingProhibited_iff`、`publicFundsTradingProhibited_false_iff`、`publicFundsTradingProhibited_witness` |
| 第 61 条：所列机构及其从业人员发现禁止的交易行为应及时向证券监督管理机构报告；模型仅在已发现而未报告时判为不合规，不另行计算报告时限 | `reportDuty` | `reportDuty_iff` |
