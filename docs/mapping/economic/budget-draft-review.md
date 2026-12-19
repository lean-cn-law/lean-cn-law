## 预算草案怎样编制、报告和审查

模块 `CnLaw.Semantics.Economic.Budget.DraftReview`，命名空间 `CnLaw.Semantics.Budget.DraftReview`。

[《中华人民共和国预算法》](https://jdjc.mof.gov.cn/fgzd/202111/t20211111_3765227.htm)（`cn_05_019`）于 2018-12-29 第二次修正并施行。2026-12-19 核对财政部全文，所引文字与固定镜像 `lexifina/china-law@8cfb75cf/法律/预算法` 一致。检索未见 2026-08-28 后通过的新修订。

| 条款项 | 核验问题与边界 | 定理 |
| --- | --- | --- |
| 32.2 | 各级政府依法决定或制定行政措施，涉及财政收入或支出增减即触发义务。到批准时，未事先提出或未在草案安排，任一缺项即构成履行缺口。 | `fiscal_change_trigger`, `fiscal_draft_omission` |
| 36.2 | 逐笔比较政府收入。实列少于应列 1 分即少列，等额或多 1 分均不属少列。确认漏列按 0 分，缺金额待核。另查隐瞒及其他问题。 | `budget_understatement_test`, `budget_fen_neighbors`, `budget_amount_unknown` |
| 37.1 | 各级预算支出须同时按功能和经济性质分类。任一确定缺失即不满足。 | `budget_dual_classification` |
| 38.1 | 一般性转移支付核国务院规定的基本标准和计算方法。专项转移支付核分地区和分项目。分别核定类型后，两项都要满足。 | `transfer_standard_and_method`, `transfer_region_and_project` |
| 46.1 | 报审的本级一般公共预算支出按功能到项。基本支出按经济性质还须到款。已分类仍可能深度不足。功能到项、经济未到款时，基本支出身份未明则待核。 | `general_budget_detail_test`, `basic_expenditure_detail_gap` |
| 47.2 | 地方政府须在本级人大会议期间向大会报告总预算草案及总预算执行情况。漏报执行情况即不满足。 | `local_budget_report_test` |
| 48.1.5 | 全国和地方各级人大须重点审查编制完整性及是否符合第 46 条。即使一笔基本支出未到款，仍可完成两方面审查。 | `budget_review_both_questions`, `reviewed_despite_detail_failure` |
| 32–48（本专题各问） | 适用范围未经确认即未决。 | `budget_unverified_scope` |

每问先核主体、对象和记录一致性。范围不符、未核或记录矛盾均返回未决。其余事实按成立、否定、未定分别输入，批准前的先后顺序由外部核定。

第 46 条只计算一般公共预算这一句。第 48 条另取对第 46 条整体的审查行为证据，不能用一笔支出的达标结果代替。模型不判断整份草案合法性、批准结果或责任。
