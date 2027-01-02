## 《环境保护税法》第九条：按污染当量数排序征收及项目数调整

[《中华人民共和国环境保护税法》第九条](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193032/content.html)（`cn_05_049`，2025-10-28 修正文本）。

模块 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutantSelection` · 命名空间 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutantSelection`

| 条款 | 前提、结论与边界 | 证明 |
| --- | --- | --- |
| 第九条第一款 | 核对大气污染物前三项。证明成立时的确切项数及每一编号的归属。 | `art9_paragraph1_iff`, `art9_paragraph1_negated_iff`, `art9_paragraph1_selection`, `art9_paragraph1_edges` |
| 第九条第二款 | 第一类水污染物取前五项，其他类取前三项。两类不得交叉，分别证明项数和成员。 | `art9_paragraph2_iff`, `art9_paragraph2_negated_iff`, `art9_paragraph2_selection`, `art9_paragraph2_edges` |
| 第九条第三款 | 省级政府增加同一排放口的项目数时，核对特殊减排需要、报同级人大常委会决定及报全国人大常委会和国务院备案。 | `art9_paragraph3_iff`, `art9_paragraph3_negated_iff`, `art9_paragraph3_edges` |

对每一个排放口分别核对。大气污染物还包括没有排放口的情形。第一、二款使用通常限额，第三款单独核对增加项目数的条件与程序。程序成立也不会自动算出当地的新限额。

`RankedGroup.ranked` 列出本组全部应税污染物的编号，`taxed` 列出实际征税的编号。编号标识污染物，不表示当量数。名单完整性、按附表分组及按污染当量数从大到小排列的证据由外部提供。水污染物两类共用一套编号。两份名单各自不得重复，征税名单不得含组外编号。应征数为限额与本组项数中的较小值。

排序成立后，模型取名单的前若干项，用 `List.Perm` 核对实际成员，允许列举顺序不同。排序被否定时不成立。遇到并列等情形，证据不足以确定排序时保留待定，不按编号决定先后。即使排序待定，数量错误、编号重复或组外征税仍可直接排除。

[`data/semantic_coverage/environmental-tax-pollutant-selection.json`](../../../data/semantic_coverage/environmental-tax-pollutant-selection.json)。
