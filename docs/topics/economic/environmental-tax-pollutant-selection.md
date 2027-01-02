# 按污染当量数排序征收及项目数调整：环境保护税法第9条

[English](../../en/topics/economic/environmental-tax-pollutant-selection.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPollutantSelection.lean) · [映射分片](../../mapping/economic/environmental-tax-pollutant-selection.md)

[《中华人民共和国环境保护税法》第九条](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193032/content.html)（`cn_05_049`，2025-10-28 修正文本）。

## 规则与范围

对每一个排放口分别核对。大气污染物还包括没有排放口的情形。第一、二款使用通常限额，第三款单独核对增加项目数的条件与程序。程序成立也不会自动算出当地的新限额。

`RankedGroup.ranked` 列出本组全部应税污染物的编号，`taxed` 列出实际征税的编号。编号标识污染物，不表示当量数。名单完整性、按附表分组及按污染当量数从大到小排列的证据由外部提供。水污染物两类共用一套编号。两份名单各自不得重复，征税名单不得含组外编号。应征数为限额与本组项数中的较小值。

排序成立后，模型取名单的前若干项，用 `List.Perm` 核对实际成员，允许列举顺序不同。排序被否定时不成立。遇到并列等情形，证据不足以确定排序时保留待定，不按编号决定先后。即使排序待定，数量错误、编号重复或组外征税仍可直接排除。

## 算例与边界

- 大气污染物 A、B、C、D 的污染当量数为 100、80、60、40。排序成立后，征收 A、B、C 或 C、A、B 均通过。征收 B、C、D 漏了 A，虽有三项也不通过。
- 第一类水污染物依次为 1 至 6，其他类依次为 11 至 14。应征 1 至 5 和 11 至 13。保持另一组不变，改征 2 至 6 或 12 至 14 均不通过。若两组共用同一个污染物编号，也不通过。
- 只有两项时取两项。未增加项目数时，第三款的程序不触发。已增加而缺少法定备案时，第三款核验不通过。

## 如何核验

`lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutantSelection`
