## 证券公司何时可以经营，变更业务后还要核对什么？

模块 `CnLaw.Semantics.Economic.SecuritiesCompany.BusinessAccess`，命名空间 `CnLaw.Semantics.SecuritiesCompany.BusinessAccess`。

[《中华人民共和国证券法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212252/content.html)（`cn_03_013`）于2019-12-28修订公布，2020-03-01施行。[证监会法规库](https://neris.csrc.gov.cn/falvfagui/rdqsHeader/mainbody?navbarId=1&secFutrsLawId=0fc431a2a10b47909beef058f6ac3335)标为现行有效。2026-12-19核对第118至123条，国家税务总局刊载正文与固定镜像 `lexifina/china-law@8cfb75cf/法律/证券法` 一致。检索全国人大网等官方渠道，未见2026-08-28后通过的新修订或修改决定。

第118条第2款的名义禁令和第123条第2款的关联融资、独立担保沿用[证券公司业务管控专题](../civil-commercial/securities-company-controls.md)。本专题补充第119、120条，首次覆盖第121、122条。

| 条款 | 事实改变时的结果 | 证明 |
| --- | --- | --- |
| 119.3 | 沿用主干的申请时限判断。将主干无证经营判断中的经营设为成立，询问若经营是否受禁，不推断已经营。持证未明时禁令待核。从领取营业执照到向国务院证券监督管理机构申请经营证券业务许可证，依法计入14、15日均在限内，16日超限。“内”含本数。日数缺失仅使及时性待核，已经按时申请仍可能因无证而禁止经营。 | `broker_filing_components`、`broker_filing_days`、`broker_filing_missing` |
| 120.1 | 第5项融资融券与主干同值。新增八项法定顺序和其余七项的准入核对。无证时即使按期申请也不满足许可条件。对第1至8项内的具体业务，须同时查该项核准与持证。已持证但核准未知时许可条件待核。 | `broker_access_elements`、`broker_category_order`、`broker_item_access`、`broker_licence_independent` |
| 121.1 | 仅经营第1至3项中的业务，基准为5000万元。第4至8项按不同项号计数，1项为1亿元，2项以上含2项为5亿元。混合经营取适用下限的较高值。经纪加两笔融资融券仍为1亿元。缺少完整清单或清单为空时不选档。 | `broker_floor_missing`、`broker_portfolio_tiers`、`broker_duplicate_item` |
| 121.2 | 调整限额不得少于基准。低1分不满足，等于或高1分满足数额要求。缺金额或无法选档则待核。 | `broker_adjustment_pending`、`broker_adjustment_limit`、`broker_adjustment_cent` |
| 122 | 证券业务范围、主要股东、实际控制人任一变更即须核准。已获本次核准时要求仍成立，缺项消失。两项未变、另一项未明且未获核准时，要求与缺项均待核。合并至破产等另列情形未建模。 | `broker_change_trigger`、`broker_change_outstanding`、`broker_change_gap_cases` |
| 119.3、120.1、122 | 主体不是证券公司或身份未核时，公司专属判断均待核。 | `broker_unverified_company` |

日数由外部核定起算和顺延，不推算日期。证据矛盾的事实记为未定。资本按整数分计算，仅比较法定基准与拟调整金额，不判实缴或审慎监管要求。第4项承销与保荐按同一项处理，第8项的归类须另核。业务清单须已按证券公司的实际业务归类，部分清单按缺失处理。

[证监会《证券公司融资融券业务管理办法》](https://www.csrc.gov.cn/csrc/c101833/c1021892/1021892/files/%E9%99%84%E4%BB%B6%EF%BC%9A%E3%80%8A%E8%AF%81%E5%88%B8%E5%85%AC%E5%8F%B8%E8%9E%8D%E8%B5%84%E8%9E%8D%E5%88%B8%E4%B8%9A%E5%8A%A1%E7%AE%A1%E7%90%86%E5%8A%9E%E6%B3%95%E3%80%8B.pdf#page=1)第2、12条另涉业务性质及信用账户限制。开户资格、关联关系和合规事实须另核，未命中某项禁令不能推出全面许可。未发现足以认定规范冲突的依据，独立原文对照与法学复核待开展。
