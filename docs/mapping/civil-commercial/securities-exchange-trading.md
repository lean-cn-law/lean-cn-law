## 证券交易场所的职能与集中交易义务

[《中华人民共和国证券法》](https://www.csrc.gov.cn/jilin/c105398/c1268060/1268060/files/%E4%B8%AD%E5%8D%8E%E4%BA%BA%E6%B0%91%E5%85%B1%E5%92%8C%E5%9B%BD%E8%AF%81%E5%88%B8%E6%B3%95%282019%E4%BF%AE%E8%AE%A2%29.pdf#page=21)（`cn_03_013`）于 2019-12-28 修订公布，2020-03-01 施行。[中国证监会法规库](https://neris.csrc.gov.cn/falvfagui/rdqsHeader/mainbody?navbarId=1&secFutrsLawId=0fc431a2a10b47909beef058f6ac3335)列为现行有效。所引文字经证监会公布的全文核对，与固定镜像 `lexifina/china-law@8cfb75cf/法律/证券法` 一致。

模块 `CnLaw.Semantics.CivilCommercial.TradingVenues.ExchangeTrading`，命名空间 `CnLaw.Semantics.TradingVenues.ExchangeTrading`。

先看场所能提供什么服务，再分别查投资者、证券公司、登记结算机构与交易所的行为。每行只核同一事项，主体固定为该行所指角色。主体不符、记录冲突或无法归属时，该行事实全部输入未定。其余事实逐项区分成立、否定、未定。必要条件已明确欠缺时，其他事实待核也不能补足。

| 条款 | 核验边界 | 证明 |
| --- | --- | --- |
| 第97条 | 证券交易所符合市场分层的主体条件。其他全国性证券交易场所须经国务院批准，批准待核则未定。类别不明或不匹配也未定。 | `exchange_tier_approval` |
| 第98条 | 区域性股权市场须按国务院规定设立。非公开发行证券的发行、转让任一业务即可，不要求两者兼有。 | `exchange_regionalScope_criteria` |
| 第106条 | 投资者须与同一证券公司签订委托协议、实名开户并委托其代买卖。少一项即未满足全部要求。 | `exchange_mandate_criteria` |
| 第107条第1款 | 证券公司为投资者开户却未按规定核对身份信息，才命中核对遗漏。信息真实不能代替核对。 | `exchange_identityOmission_criteria` |
| 第107条第2款 | 证券公司提供投资者账户且供他人使用即触及禁令，无须等到他人交易。 | `exchange_accountDiversion_criteria` |
| 第107条第3款 | 投资者交易时实际使用非实名开立的账户才命中本项。 | `exchange_tradingAccountBreach_criteria` |
| 第106、107条 | 固定委托三项均满足，开户核对与交易实际使用实名账户仍各自决定相应遗漏或违反。 | `exchange_mandate_independence` |
| 第108条 | 证券公司场内申报须有投资者委托并依交易规则申报。仅有委托仍可能申报不合规。 | `exchange_orderSubmission_criteria` |
| 第108条 | 已有成交结果时，登记结算机构须按规则与证券公司办理证券和资金清算交收，并为其客户登记过户。仅资金交收缺失也未满足全部要求。 | `exchange_settlementPerformance_criteria` |
| 第106、108条 | 固定已实名开户且已委托，签约与按规则申报分别决定两个阶段的结果。 | `exchange_instruction_stages` |
| 第109条第1款 | 交易所实时公布即时行情、按交易日制作行情表、公布该表，三项缺一不可。 | `exchange_marketDisclosure_criteria` |
| 第109条第2款 | 拟发布即时行情且未经交易所许可即触及禁令。许可未知时，拟发布者是否受禁仍未定。 | `exchange_quoteBar_criteria` |
| 第109条第1–2款 | 即使交易所已完成三项公布要求，第三人拟发布即时行情仍须单独查许可。 | `exchange_redistribution_permission` |

第97条只核授权主体，第98条只核服务范围。分层因素和委托渠道均为开放列举。第108条未判断证券公司清算交收责任的具体内容，第109条未评价公平交易保障或行情权益归属。否定某项禁止条件不能推出全面许可，模型不裁断处罚或交易效力。
