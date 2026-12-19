## 证券公司何时可以开展融资融券业务

模块 `CnLaw.Semantics.Economic.SecuritiesCompany.MarginBusiness`，命名空间 `CnLaw.Semantics.SecuritiesCompany.MarginBusiness`。

[《中华人民共和国证券法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_725883cb6dda4fdf965a3d14358e279f.html)（`cn_03_013`）于 2019-12-28 修订公布，2020-03-01 施行。2026-12-19 核对[证监会法规库](https://neris.csrc.gov.cn/falvfagui/rdqsHeader/mainbody?navbarId=1&secFutrsLawId=0fc431a2a10b47909beef058f6ac3335)所列现行版本，表中引文与固定镜像 `lexifina/china-law@8cfb75cf/法律/证券法` 一致。

设立已经获批，证券公司也按时申请了经营证券业务许可证，但仍未领到许可证。此时第118条第2款的禁令不适用，第119条第3款的禁令仍适用。即使取得许可证，还要核对批准的业务范围。

| 条款 | 判断与边界 | 证明 |
| --- | --- | --- |
| 118(2) | 任何单位或个人未经设立批准，实际以证券公司名义开展证券业务，才命中本款禁令。 | `firm_name_ban_bounds` |
| 119(3) | 自领取营业执照起，按依法计入的日数核对向国务院证券监督管理机构提出的申请。“十五日内”包含本数，0、14、15 日合限，16 日超期。 | `permit_filing_window`、`permit_filing_neighbors` |
| 119(3) | 未申请或计日未明时，申请及时性待核，仍单独核对无证经营禁令。主体不符或未明则两项均未定。 | `permit_missing_days`、`permit_wrong_subject` |
| 120(1)(5) | 证券公司须持证且核准范围包含融资融券。只核准其他业务不能满足本项。 | `margin_entry_bounds`、`timely_filing_no_margin`、`margin_permit_independence` |
| 122 | 业务范围、主要股东、实际控制人的变更与合并、分立、停业、解散、破产共 8 类事项逐项查明。已经核准仍属须核准事项。若增办本项构成范围变更且共用同一核准事实，持证时欠缺该核准恰对应本项准入条件不满足。 | `firm_change_review`、`margin_expansion_gap` |
| 123(2) | 所查融资或担保的受益人是股东或股东的关联人即进入检查。例外要求对本公司客户依规提供融资融券。关联人是客户且本笔属于融资融券时，依规情况未明则禁令待核。改为普通融资则禁止。 | `related_funding_target`、`related_funding_exception`、`related_margin_pending` |
| 128(1) | 内控制度健全且已采取的隔离措施对公司与客户之间、不同客户之间两类利益冲突均有效才满足检查。可以由同一措施覆盖。 | `firm_conflict_controls` |

同一事实的证据冲突未解时输入未定。证券公司专属判断在主体不符或未明时返回未定，第123条的受益人关系仍可单查。计日起点、顺延和实际日数由外部核定，不计算尚未申请者是否已逾期。设立条件、其他业务准入、混合操作及处罚不在本次证明范围。

[《证券公司融资融券业务管理办法》](https://www.csrc.gov.cn/csrc/c106256/c1654005/1654005/files/348d63279bf04b8cb224718d26a4f73c.pdf)第12条第2、4款另限信用账户开立，并专门界定该处股东范围（第53条规定自公布之日即 2015-07-01 施行）。该范围不直接代入第123条。依规情况须另核，本款禁令不适用也不能据此准许开户。
