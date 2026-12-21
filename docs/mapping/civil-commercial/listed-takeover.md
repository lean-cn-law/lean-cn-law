## 上市公司收购中的交易限制、股东退出与报告义务

模块 `CnLaw.Semantics.CivilCommercial.ListedTakeover.TradingAndCompletion`，命名空间 `CnLaw.Semantics.ListedTakeover`。

[《中华人民共和国证券法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_725883cb6dda4fdf965a3d14358e279f.html)（`cn_03_013`）于2019-12-28修订公布，2020-03-01施行。[证监会法规库](https://neris.csrc.gov.cn/falvfagui/rdqsHeader/mainbody?navbarId=1&secFutrsLawId=0fc431a2a10b47909beef058f6ac3335)列为现行有效。2026-12-19检索未见2026-08-28后通过的修废决定。表列8处引文与固定镜像 `lexifina/china-law@8cfb75cf/法律/证券法` 一致。

收购期限届满时先查股权分布。判断限售、换股和收购人报告时，另查收购何时完成。每项输入限同一交易，须核定主体、标的与记录一致性，范围不符或事实冲突按待核处理。否定仅针对所查要件，不据此认定免责。

| 条款 | 主体、条件和边界 | 定理 |
| --- | --- | --- |
| 70 | 要约收购人在收购期内不得卖出目标股票。期外本条三项判断均为否。买入分别检验形式在要约外、条件超出要约。 | `takeover_scope_result`、`tender_trade_scope`、`tender_purchase_conditions` |
| 70 | 期内只偏离一项，两种读法得出相反的确定结论。形式待核而条件超出时，并列禁令成立，累积要件待核。 | `tender_opposite_results`、`tender_purchase_disagreement`、`tender_pending_form` |
| 70 | 两说同限于要约收购人期内拟买入目标股票。仅形式偏离时，并列禁令成立，累积要件不成立。两项均偏离时两说均成立。两候选分别登记，均未核实，不能据此得出现行结论。 | `tender_candidate_binding`、`tender_candidate_branches`、`tender_candidate_outcomes`、`tender_candidates_unverified` |
| 72 | 协议双方可临时委托证券登记结算机构保管协议转让的股票，并将资金存入指定银行。只安排保管，未存指定银行，不符合完整方案。单项效力另核。 | `takeover_custody_test` |
| 74(1) | 期限届满且股权分布不符合上市要求，交易所应依法终止上市。仍持股者有权按要约同等条件出售，收购人应收购。持股待核不阻断退市义务。 | `takeover_delist_test`、`takeover_residual_right`、`takeover_residual_scope_unconfirmed` |
| 74(2) | 收购完成后，目标公司不再具备股份有限公司条件才须变更企业形式。单凭退市不能推出变更义务。 | `takeover_form_after_completion`、`takeover_form_scope_unconfirmed` |
| 75 | 收购人所持目标上市公司股票以完成后18个公历月为基础限售期。末日前1日、末日均在期内，后1日已越界。日期无效、缺值或经过0日均待核。 | `takeover_lock_missing`、`takeover_lock_invalid`、`takeover_lock_duration`、`takeover_lock_neighbors`、`takeover_lock_scope_unconfirmed` |
| 76(1) | 收购完成后合并并解散目标公司，收购人须更换原股票。仅合并不足。否认完成却确认后续合并或解散，返回待核。 | `takeover_exchange_test`、`takeover_exchange_scope_unconfirmed` |
| 76(2) | 完成即触发收购人向证券监管机构、证券交易所报告并公告的义务。三项最迟计入日为14、15日均合限，16日逾期。有缺值但已知一项逾期，仍可否定全部按期。 | `takeover_fifteen_result`、`takeover_report_unready`、`takeover_report_deadline`、`takeover_report_incomplete`、`takeover_report_components` |
| 77(2) | 上市公司分立或被其他公司合并，任一成立即须向证券监管机构报告并公告。另一项未知不影响触发，不移用收购人的15日期限。 | `takeover_company_reporting` |

### 待法学复核的读法与计算前提

- 第70条的“和”若连接两项禁令，形式偏离即足。若连接同一次买入须同时具备的特征，条件未超出就不满足。例为要约外形式按原条件买入。[《上市公司收购管理办法》](https://www.csrc.gov.cn/csrc/c106256/c1653983/content.shtml)第38条沿用该连接词，且另写公告后的时间范围。该条不能据以选定任一读法。模型只比较法条读法，不认定有权解释冲突或立法缺陷。
- 第74条的余股出售部分只核权利触发，不推算没有可比要约时的条件，也不判断是否已行权。第75条按完成次日起算，取对应日，无对应日取月末，不作假日顺延。2022-08-31完成，至2024-02-29经过547日，第548日越界。上述办法第74条另列同一实际控制人控制的不同主体间转让及第6章要求，个案须另核，期间结果不能直接决定能否转让。
- 第76条第2款由外部核定起算、顺延及各行为计入日数，0表示完成后当日。未完成却填入履行日期时待核。缺少时间记录不推定漏报。第77条第1款的制定办法权限不在本专题内。
