## Does a fine of exactly three times the mineral value prove that the authority used a multiplier?

**The amount alone cannot establish that.** [Chuxiong decision No. 6 of 2026](https://www.cxs.gov.cn/info/11395/904979.htm) lists CNY 48,143.14 as the value confiscated, a fine of 144,429.42 and a total of 192,572.56. If the first figure represents the market value of the minerals unlawfully extracted, the fine is exactly three times that value. It also falls between 100,000 and 1 million. To identify the method, check the reasons for the fine. Keep the confiscation separate.

[The community review of environmental law item 3](https://github.com/lean-cn-law/lean-cn-law/issues/447#issuecomment-7757441734) and [practice record 391](https://github.com/lean-cn-law/lean-cn-law/blob/f6f488f1d3e5323e8b32ae7dc947ad24d0f7c513/reports/practice-review/verdicts-726/verdicts.jsonl?plain=1#L391) test the statutory ceilings on either side of 100,000. A [follow-up search](https://github.com/lean-cn-law/lean-cn-law/issues/447#issuecomment-7757723033) flagged three possible uses of multipliers among seven court documents with amounts. This note examines five additional government records for evidence of the method.

### How to check a fine under Article 64

The [Mineral Resources Law as revised in 2024](https://www.cgs.gov.cn/zcwj/202604/t20260417_855805.html) took effect on 1 July 2025. Article 64(1) covers extraction without a mining right. Paragraph 2 applies the preceding penalties to extraction beyond the registered area. If a mining right holder operates without a mining licence, check the order to correct and refusal requirements in Article 67(1) separately.

Assume the relevant violation is established. If nothing was extracted, the ordinary fine ranges from CNY 100,000 to 1 million. If there was output, use its market value `V`. Below 100,000 the fixed range applies. At or above 100,000 the range is three to five times market value. A missing valuation requires more evidence. Refusal to stop affects the power to order suspension for rectification. Paragraph 2 has additional conditions for licence revocation.

The table assumes actual extraction and `0 ≤ V < 100,000` in yuan. The [paragraph 1](../../../../CnLaw/Semantics/Ecology/MineralResources/Article64FineInversion.lean#L45-L67) and [paragraph 2](../../../../CnLaw/Semantics/Ecology/MineralResources/Article64FineInversion.lean#L267-L288) models count both endpoints in integer fen. Computing multiples here tests what one can infer from the document. Only the fixed ordinary range applies at these values.

| Market value in yuan | Overlap with the hypothetical three-to-fivefold range | Endpoint check |
| --- | --- | --- |
| 0 to 19,999.99 | None | Even five times the value reaches at most 99,999.95 |
| 20,000 to 33,333.33 | Partial | Five times 20,000 reaches 100,000. Three times 33,333.33 still falls one fen short |
| 33,333.34 to 99,999.99 | All amounts in the hypothetical range also fit the fixed range | The lowest triple is 100,000.02 and the highest quintuple is 499,999.95 |

For a particular fine `F`, test both `3V ≤ F ≤ 5V` and `F ≥ 100,000`. In this table `5V` is always below the fixed ceiling. If both tests pass, the numbers cannot distinguish the methods. At exactly 100,000 of market value, switch to the ordinary range of 300,000 to 500,000.

### What the five records establish

| Record | Figures in yuan | Evidence still needed |
| --- | --- | --- |
| [Tieli demand for compliance No. 03 of 2026](https://www.tls.gov.cn/newtlsrmzf/c104440/202612/438998.shtml) | The demand expressly gives `3,034.18 × 5 = 15,170.90` for sand and gravel taken in March. That is 84,829.10 below the ordinary floor | Check the 25 May penalty decision and any grounds for a below-range fine. The 26 November demand records noncompliance. A pre-application demand under [Article 54 of the Administrative Compulsion Law](https://www.samr.gov.cn/fgs/zcfg/art/2023/art_3dacc237ebea4f4083529f4b20141266.html) does not establish that a court granted enforcement |
| Chuxiong coal extraction beyond the registered area, 17 June 2026 | The fine equals triple the stated value. The document cites Yunnan criteria and uses language of a proposed sanction without specifying a multiplier | Check the served text, valuation and exact entry relied on |
| [Yuanling decision No. 05, 9 October 2026](https://www.yuanling.gov.cn/yuanling/c132243/202610/160f913f08264752b6b6e2a2697affe0.shtml) | `153.84 × (1 − 60%) × 100 = 6,153.60`. The text gives 6,154, expressly applies the fixed range and cites a first offence and unsold ore among the reasons for a lower-end fine of 110,000 | Check the 18 August valuation for the difference of 0.40. Both values select the same range. The ore had been mined even though unsold |
| [Leshan Shizhong District, minerals decision No. 5 of 2026](https://www.lsszq.gov.cn/szq/tzgg/861562132267077.shtml) | Approximate market value 6,550.50, fine 100,000, separate confiscation of 131.01 cubic metres of sand and gravel | The heading says decision but the operative text describes a proposal. Verify the final version served |
| [Daye decision of 10 August 2026](https://hbdaye.gov.cn/zfxxgk/dfbmptlj/szbm/zyzyghj/fdzdgkzgj/cfqzzgj/zgjxzcfjd/202612/t20261210_1380669.html) | The authority describes a lower fine within the range but masks the amount | Leave it unknown. Entering zero would create a spurious below-range observation |

### Which rules need a date check?

The Chuxiong text places the start in early October 2025 and describes the violation as continuing. Under Article 20 of [Yunnan natural resources notice No. 1 of 2024](https://dnr.yn.gov.cn/html/2024/qtwjnew_0208/45582.html), the measures took effect on 10 March 2024. Article 18 normally excludes the lower endpoint denoted by 以上 and includes the upper endpoint denoted by 以下, subject to express exceptions. That convention governs the local criteria. Identify the version and entry applied. If Article 12 calls for collective deliberation, check the written reasons in the file.

Under Articles 69 and 79 of the [implementing regulations](https://www.forestry.gov.cn/lyj/1/szxx/20260520/671712.html), effective 15 June 2026, an Article 64 violation involving strategic minerals requires a heavier penalty. Check the end of the conduct and the applicable mineral list. Under [Articles 32 and 37 of the Administrative Penalty Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/tzsbs/art/2023/art_3712fbfaaed942b3b6b66f14d5288723.html), examine grounds for a lighter or reduced penalty and the choice of law over time separately. The decision date alone cannot settle these issues.

AI-assisted review of `4926cb9b6afd` on 2 January 2027, pending independent legal review. The search covered government decisions and demands published since the revised law took effect, using Chinese terms for Article 64, mineral market value, mining beyond boundaries and multiples of value, followed by document numbers. The sample lacks a record at or above 100,000 of market value that explains the calculation.
