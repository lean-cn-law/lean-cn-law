## 非居民个人的四项所得怎样适用税率表一？

模块 `CnLaw.Findings.NationalAudit.NonresidentIncomeTax`，命名空间 `CnLaw.Findings.NationalAudit.NonresidentIncomeTax`。

[经济法第 39 项复核意见](https://github.com/lean-cn-law/lean-cn-law/issues/445#issuecomment-7720987878)指出，线索 `532aaf0e8b05` 的[原计算](../../../CnLaw/Findings/NationalAudit/Economic.lean)只匹配第 2、3 条正文。[《个人所得税法》](https://www.chinatax.gov.cn/chinatax/n810219/n810744/n3752930/n3752974/c3970366/content.html)（2018 年修正，以下适用 2019 年 1 月 1 日起的规则）税率表一注 2 要求将表一按月换算后用于非居民个人的前四项所得。正文匹配为空，不能推出整部法律没有规定税率。

依据第 2 条第 2 款、第 3 条、第 6 条第 1 款第 2 项和第 2 款、第 11 条第 2 款及[《个人所得税扣缴申报管理办法（试行）》第 9 条](https://12366.chinatax.gov.cn/bzds/069/069-5-5.html)，分项核算。假设身份和境内应税收入已核定，适用一般规则，无其他减免或扣除。分别代入 30,000 元，四行是独立情形。

| 所得 | 应纳税所得额 | 税额 |
| --- | ---: | ---: |
| 一个月的工资薪金 | 30,000 − 5,000 = 25,000 元 | 3,590 元 |
| 一次劳务报酬 | 30,000 × 80% = 24,000 元 | 3,390 元 |
| 一次稿酬 | 30,000 × 80% × 70% = 16,800 元 | 1,950 元 |
| 一次特许权使用费 | 30,000 × 80% = 24,000 元 | 3,390 元 |

[复核证明](../../../CnLaw/Findings/NationalAudit/NonresidentIncomeTax.lean)把年表各档上限除以 12，税率不变。工资正好 30,000 元时，应纳税所得额仍在 20% 档，速算扣除数为 1,410 元。工资再多 1 分，仅超出部分按 25% 计算。

| 核对内容 | 定理 |
| --- | --- |
| 四项逐笔或逐月计税，另外五项沿用正文税率 | `note_covers_iff`、`other_rates`、`four_bases` |
| 七档上限、税率与速算扣除数，速算与分段累加的一致性 | `converted_rows`、`monthly_valid`、`monthly_marginal`、`exact_monthly_tax` |
| 税额与税基减税额均不下降，六个档界前后各 1 分的边际变化 | `tax_and_net_monotone`、`six_edges` |
| 等额收入对照、工资减除额两侧与按次所得 1 分的中间精度 | `same_gross`、`sub_fen` |

收入输入为整数分，税基用 1/25 分、税额用 1/2500 分表示，保留征管舍入前的值。个人身份变化、收入来源和归属期、按次划分、特殊薪酬和协定待遇另核。
