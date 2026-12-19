---

## 证券公司的客户委托、成交报告与记录保存

模块 `CnLaw.Semantics.CivilCommercial.SecuritiesBrokerage.ClientOrders`，命名空间 `CnLaw.Semantics.SecuritiesBrokerage.ClientOrders`。

[《中华人民共和国证券法》正文](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_725883cb6dda4fdf965a3d14358e279f.html)（`cn_03_013`）于 2019-12-28 修订公布，2020-03-01 施行。[商务部法规库](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=69345)标为现行有效。2026-12-19 核对下列引文，与固定镜像 `lexifina/china-law@8cfb75cf/法律/证券法` 一致。检索全国人大网未见 2026-08-28 后通过的修废决定。

| 条款 | 核验问题与边界 | 证明 |
| --- | --- | --- |
| 132.1 | 公司办理经纪业务即应置备统一委托书。采用其他方式还须作委托记录。方式未明时，置备义务仍确定。 | `brokerage_form_and_record` |
| 132.2 | 客户买卖委托记录须按规定期限保存在证券公司。履行未明时，不能认定保存有缺失。 | `brokerage_retention_failure` |
| 132.2、133.1 | 同一笔已接受的委托，即使成交待核也须保存记录。成交后才须按规定制作报告单并交付客户。 | `brokerage_fill_split` |
| 133.1 | 成交后，制作不合要求或未交付，任一项即足以认定手续未齐。无缺失也可能源于未成交。 | `brokerage_report_incomplete`、`brokerage_report_no_shortfall` |
| 134.2 | 公司允许他人以公司名义直接参与证券集中交易即命中禁令。仅有他人冒用，未获允许，缺少本款要件。 | `brokerage_name_access_bounds` |
| 135 | 对客户证券买卖承诺收益或赔偿损失，任一项确证即足够。两项均否才排除。 | `brokerage_promise_alternatives` |
| 136.2 | 从业人员私下接受客户买卖证券委托即命中。即便公司未允许他人使用公司名义，也可单独成立。 | `brokerage_staff_acceptance`、`brokerage_separate_actors` |
| 137.2 | 客户开户资料、委托记录、交易记录和内部管理或业务经营相关信息的保存期限不得少于 20 年。19 年不足，20、21 年达下限，期限缺失待核。 | `brokerage_retention_years`、`brokerage_retention_unknown`、`brokerage_twenty_year_boundary` |
| 132.2、133.1、137.2 | 未成交且未制单、未交付时，无成交报告义务。任何短于 20 年的委托记录保存方案仍不达标。 | `brokerage_unfilled_order` |

主体或场景未确认适用时，个案结论待核。第 132、133 条联核以公司已接受的委托为例，不推断其他委托无需保存。明确未成交却有同笔合规制单或交付证据时，报告义务及缺失两项均待核，保存义务不变。这是处理矛盾证据的约定。交付不证明制作合规。模型不判断迟延、处罚或公司承担全部责任的条件。

期限输入为拟定保存期所含完整公历年数，不换算固定天数。只核最低年限，不推算起止日期，不推定届满即可销毁。未覆盖第 133 条代理交易与对账、第 134 条全权委托、第 136 条第 1 款和第 137 条查询及禁止隐匿等规则。
