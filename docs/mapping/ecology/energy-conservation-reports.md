---

## 节约能源法 · 重点用能单位和年度报告

[《中华人民共和国节约能源法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/tzsbs/art/2023/art_0cfc85aa82984eb2b10a5c8b63368bf0.html)（`cn_07_011`）采用 2018-10-26 第二次修正文本。[修改决定第七部分及末段](https://www.xinhuanet.com/politics/2018-10/27/c_1123620808.htm)自公布之日起施行。第87条另载原修订文本的施行日 2008-04-01。
[模型](../../../CnLaw/Semantics/Ecology/EnergyConservation/AnnualReport.lean)的导入路径为 `CnLaw.Semantics.Ecology.EnergyConservation.AnnualReport`，定理命名空间为 `CnLaw.Semantics.EnergyConservation.AnnualReport`。

| 条款 | 具体判断 | 公开定理 |
| --- | --- | --- |
| 第52条第2款两项 | 年综合能源消费总量达一万吨标准煤即入列。五千吨以上、不满一万吨时，国务院有关部门或省级人民政府管理节能工作的部门任一有效指定即足够。 | `keyUser_iff`、`classification_pending_iff`、`designation_matters_iff`、`equivalent_totals` |
| 第53条 | 报送期已届满，分别查向主管部门报送、报告是否涉及上年度及其他报送要求。报告年度缺证和未报分开。 | `filingBreach_iff` |
| 第54条首句 | 主管部门应当审查重点用能单位已经报送的报告，即使内容失实也要审查。 | `reviewDue_iff`、`missing_vs_false` |
| 第82条 | 未按规定报送或已报内容不实，主管部门责令限期改正。有效责令后逾期不改正才进入普通罚款档。 | `correctionDue_iff`、`fine_iff`、`missing_total_blocks_fine`、`wrong_year_and_fine_edges` |

**合成边界**　总量为精确非负有理数，单位为吨标准煤。4,999.999 吨即使有指定也不入列。5,000 吨未获任何指定时不入列，若一项指定待核、另一项否定则待核。9,999.999 吨与 10,000 吨在均无指定时结论相反。年总量缺证即使两个指定均已确认也保留未定，不能据此确认第82条罚款。

以省级主管部门有效指定的 5,000 吨单位为例，2026 年报送期满，其他要求满足，内容属实。所报年度为 2025 年时不触发限期改正，误报 2026 年则触发，年度不明则待核。未报和按时报送上年度报告但内容失实都触发责令，只有后者有该份报告可审查。改正期未满或按期改正均不触发罚款。逾期未改时按分核验，1,000,000 至 5,000,000 分含两端，0（省略罚款）、999,999 和 5,000,001 分均不通过。

**适用边界**　对照[《重点用能单位节能管理办法》](https://zfxxgk.ndrc.gov.cn/web/iteminfo.jsp?id=18518)（2018-05-01 施行）第2、13、30条。按法人单位核算的总量、适用统计年度、指定效力、实际报送及主管部门权限均须外部核定。报告是否及时、法定内容是否完整等由 `otherFilingRequirements` 给出，内容失实另核。具体截止日及折算系数不在模型内。第54条后句的整改与第83条罚则另核，未判断减免、竞合或地方补充规则。独立 Norm 比对待核。
