## 预算收入如何收缴，哪些事项不得用退库处理

模块 `CnLaw.Semantics.Economic.Budget.TreasuryExecution`，命名空间 `CnLaw.Semantics.Budget.TreasuryExecution`。

[《中华人民共和国预算法》](https://sjj.beijing.gov.cn/zwxx/zcwj/xflfg/202611/t20261103_4930559.html)（`cn_05_019`）[第二次修正于 2018-12-29 公布并施行](https://www.sdcourt.gov.cn/jningweisfy/385991/385992/7106187/index.html)。[全国人大现行有效法律目录](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=18)列明该版。2026-12-19 检索未见 2026-08-28 后通过新修订。所引文字与固定镜像 `lexifina/china-law@8cfb75cf/法律/预算法` 一致。

| 条款 | 判断与边界 | 证明 |
| --- | --- | --- |
| 55(1) | 征收部门或单位依法及时足额征收应征收入，三项缺一即不满足首句。足额但逾期仍不满足。 | `budget_collection_test` |
| 56(2) | 特定专用资金有法律明文或国务院批准即可满足依据条件。一项成立时另一项未核不妨碍判断，设立方式仍须符合国务院规定。 | `budget_account_conditions`、`budget_account_alternatives` |
| 57(1) | 财政部门拨付预算支出资金须及时足额，遵守法律、行政法规和国务院财政部门规定。仅最后一类规定的遵守情况未核时，其余均满足仍待核。 | `budget_disbursement_test`、`budget_disbursement_scope` |
| 59(4) | 对已入库库款，未经本级财政部门同意且法律、行政法规均无另行规定，才能据该句认定无权支配。若仅行政法规例外待核，结论未决。排除该限制不授予权限。 | `budget_control_bar`、`budget_control_pending` |
| 60(1) | 已入库且法律、行政法规或国务院决定要求退付，才触发首句。主管财政部门或其授权机构应及时办理。若应由财政支出安排，禁止退库。即使有国务院决定要求退付，模型仍显示禁令并将办理要求列为未决。排除支出条件后，授权机构可承办并须及时办理。 | `budget_refund_sources`、`budget_refund_handler`、`budget_refund_collision`、`budget_refund_delegate` |
| 63(1) | 部门或单位截留、动用应缴预算收入，任一即命中禁止。即使征收时依法、及时、足额，随后未截留却动用仍命中。 | `budget_revenue_use`、`budget_collection_then_use` |

每次只核同一笔款。同一事实证据矛盾时输入未定。征收、拨付、退付办理及应缴收入的行为人身份不符或未核时，对该人的判断未决。退库禁令单独判断。退付与财政支出依据同时出现是检验输入冲突的合成情形，不能据此认定立法缺陷。

及时、足额、授权及合规事实须另核。[《中华人民共和国预算法实施条例》](https://app.www.gov.cn/govdata/gov/202008/20/461993/article.html)第 97 条规定自 2020-10-01 施行。第 52 条要求开设、变更财政专户经财政部核准，第 68 条另定退库审批。模型不认定实际获批、退付完毕、法律责任或其他分句全部合规。
