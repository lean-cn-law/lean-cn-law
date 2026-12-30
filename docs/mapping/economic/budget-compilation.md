## 预算编制时怎样查漏项和混编

模块 `CnLaw.Semantics.Economic.Budget.Compilation`，命名空间 `CnLaw.Semantics.Budget.Compilation`。

[《中华人民共和国预算法》](https://sjj.beijing.gov.cn/zwxx/zcwj/xflfg/202611/t20261103_4930559.html)（`cn_05_019`，2018-12-29 第二次修正并施行）。2026-12-30 逐款对照北京市审计局公布的文本与仓库所收原文。[辽宁省审计厅转载文本](https://sjt.ln.gov.cn/sjt/sjzc/flfg/2026092410042787974/index.shtml)亦列该版。参见[专题与反例](../../topics/economic/budget-compilation.md)。

| 条款 | 核验问题与边界 | 证明 |
| --- | --- | --- |
| 4(1) | 预算由收入和支出两面组成。第二款的纳入义务覆盖同样两面，主体是政府。 | `budget_scope_correspondence` |
| 4(2) | 政府收入和支出分别逐笔核查。两份清单都已证实穷尽且各笔均纳入才通过。即使另一侧尚未查清，一笔确定遗漏就足以否定。 | `budget_both_sides`、`budget_known_omission`、`budget_scope_correspondence` |
| 5(1) | 预算目录列出四类预算。对照第二款，四类都在完整、独立的检查范围内，除一般公共预算外的三类另查衔接。 | `budget_catalogue_roles` |
| 5(2) | 四类预算逐类查完整和独立。政府性基金、国有资本经营、社会保险基金预算另查与一般公共预算的衔接。前项通过，国有资本经营预算的衔接仍可能未决。 | `budget_four_books`、`budget_three_links`、`budget_no_self_link`、`budget_catalogue_roles` |
| 8(1) | 本部门预算和所属各单位预算都须纳入。本部门已纳入、单位清单为空时，确认无所属单位则通过，未查清则未决。 | `budget_unit_roster`、`budget_empty_roster` |
| 9(1) | 对一笔资金同时核对法定筹集依据、期限、特定对象、筹集方式及特定公共事业发展专用。缺一项证据时保留未决，若已有确定不符则否定。 | `budget_fund_match` |
| 9(2) | 两笔分属不同基金项目且不加区分地合编，构成混编。另查所审项目是否依据收入情况、实际支出需要并做到以收定支。这三项均满足仍可能混编。 | `budget_fund_pooling`、`budget_fund_bases` |
| 10(1) | 该笔资金须为国有资本收益，并已针对该收益作出支出安排。仅证明调入安排不足以证明收益来源。 | `budget_capital_match` |
| 10(2) | 按收支平衡原则编制且未列赤字时，仍须安排资金调入一般公共预算。安排未核则未决，确认没有安排则不满足。实际划款另查。 | `budget_capital_requirements` |
| 11(1) | 一笔资金的来源可以是社会保险缴款、一般公共预算安排或其他筹集方式。还须核实社会保险专项用途，来源不明时不能默认归入其他方式。 | `budget_insurance_match` |
| 11(2) | 统筹层次或社保项目任一不同，都须区分编制。合编时即使项目相同，层次不同仍构成混编，层次未核则混编未决。第二项要求所查两笔未混编且预算平衡。 | `budget_insurance_dimensions`、`budget_insurance_joint`、`budget_same_project_contrast` |

编制检查只查同一年度、归属已核定的记录。事实未查明或证据冲突时，该项未决。清单缺少穷尽证明只表示范围待核。第9、11条只对所选两笔查混编，保留分项的汇总不算混编。要排查整份预算，须核遍相关记录对。

参照[《中华人民共和国预算法实施条例》](https://app.www.gov.cn/govdata/gov/202008/20/461993/article.html)（第97条规定自2020-10-01施行）第3、35至39条，基金预算编制还涉及上年结余等来源，社会保险基金须考虑精算平衡。以收定支、平衡及衔接均由外部核定，不按当年本级收入和支出简单相减，也不设调入比例。以上证明限于所列条件。

编制检查以归属已核定的记录为输入。第9至11条第一款的资金核对可以在归属尚待查明时单独进行，结果只涉及所选资金与用途。
