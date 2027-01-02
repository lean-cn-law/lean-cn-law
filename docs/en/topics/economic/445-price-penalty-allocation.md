## Two fines in one decision. Which item accounts for the CNY 278?

[Hongjiang decision No. 16 of 2026](https://www.hjs.gov.cn/hjs/c134098/202605/4c595d776ac14c9d9f9ebbe29f4c6ef7.shtml) records fines and confiscation totalling CNY 4,278. Treating the CNY 278 as gains from price fraud would give a fivefold ceiling of CNY 1,390, apparently below the CNY 3,000 fine. The itemised decision explains the difference.

| Decision of the Hongjiang market regulator, 6 May 2026 | Evidence of unlawful gains | Disposition |
| --- | --- | --- |
| False reference prices for online group purchases | The decision reports platform turnover but says platform revenue could not be isolated from total revenue. Unlawful gains could not be determined | Warning and a fine of CNY 3,000 |
| Charging above the displayed price at offline checkout | Rounding up 556 transactions resulted in total overcharges of CNY 278 | Confiscation of CNY 278 and a fine of CNY 1,000 |

The fines total CNY 4,000. Confiscation of CNY 278 belongs to the second item. For the first, the decision cites Articles 7, 11(1) and 18 of the [provisions on penalties for pricing violations](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/jls/art/2023/art_24015b958b234283ae089ee0ee426c0a.html). It applied the individual operator rule to this individual business and cited the lighter fine below CNY 30,000 in [Hunan’s guidelines, Chapter 10, Section 1, item 8](https://amr.hunan.gov.cn/amr/zwx/xxgkmlx/zcfgx/gfxwjx/202305/29339430/files/f1c72710aa3443f4be21e2120317db8b.pdf#page=314). The second item falls under Articles 13 and 42 of the [Price Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/jls/art/2023/art_3da9131ab041449d9af2af886ee33766.html). The decision records an order to correct within a time limit and subsequent correction.

### Which word changes the answer?

Search the reasoning for the second item in the Hongjiang decision for “1500”. The quotation says **不少于**, at least CNY 1,500. [Page 318 of the Hunan regulator’s attachment](https://amr.hunan.gov.cn/amr/zwx/xxgkmlx/zcfgx/gfxwjx/202305/29339430/files/f1c72710aa3443f4be21e2120317db8b.pdf#page=318), Chapter 10, Section 1, item 11, point 2 says **少于**, less than CNY 1,500. [Article 19 of the implementing measures](https://amr.hunan.gov.cn/amr/zwx/xxgkmlx/zcfgx/gfxwjx/202305/29339430/files/f1c72710aa3443f4be21e2120317db8b.pdf#page=10) expressly excludes the endpoint for 少于. Article 23 sets the effective date at 1 July 2023. The changes listed in [Hunan amendment No. 11 of 2025](https://amr.hunan.gov.cn/amr/zwx/xxgkmlx/zcfgx/gfxwjx/202504/t20250401_33628775.html) do not cover these two pricing entries.

| Proposed additional fine in CNY | Lighter amount under the Hunan attachment | Amount under the decision’s quotation | Article 42 ceiling of CNY 5,000 |
| --- | --- | --- | --- |
| 1,000.00 (actual) | Meets | Fails | Within |
| 1,499.99 | Meets | Fails | Within |
| 1,500.00 | Fails | Meets | Within |
| 1,500.01 | Fails | Meets | Within |

Test the [fine amount](../../../../CnLaw/Semantics/Economic/Price/RegulationAndSupervision.lean#L335-L361) and the [entire proposed disposition](../../../../CnLaw/Semantics/Economic/Price/FineChoice.lean#L12-L44) separately. Enter a confirmed violation, correction ordered, 27,800 fen due for confiscation, 27,800 fen proposed for confiscation and a fine of 100,000 fen. Both checks pass. Changing only proposed confiscation to zero leaves the fine within the ceiling but defeats the whole plan. Changing only the amount due to unknown leaves the plan undetermined. Neither check assesses the local reasons for the exercise of discretion.

For the first item, the decision’s quotation of Article 7 also lists suspension for rectification separately before the serious-circumstances clause. The 2010 revision places suspension and licence revocation together under serious circumstances. Neither measure appears in the disposition. Record the wording and the measures actually ordered separately.

### Why is the fine in another price fraud case also below CNY 50,000?

[Yunfu decision No. 10 of 2022](https://www.yunfu.gov.cn/scjgj/xxgk/xzcf/content/post_1562361.html) records a company’s fictitious original prices, no recorded transactions for the goods during the period checked and a finding of no unlawful gains. The Yunfu market regulator cited steps to remove or mitigate harm and cooperation with the investigation. On 18 February 2022 it imposed a warning and a fine of CNY 20,000. The text says “从减轻处罚”. Preserve that wording and check the grounds for going below the statutory range. Hongjiang involved the individual operator rule and unascertainable gains. The two decisions differ in operator type and circumstances as well as evidence of gains.

[Practice record 247](https://github.com/lean-cn-law/lean-cn-law/blob/f6f488f1d3e5323e8b32ae7dc947ad24d0f7c513/reports/practice-review/verdicts-726/verdicts.jsonl?plain=1#L247) and the [community’s threshold calculations](https://github.com/lean-cn-law/lean-cn-law/issues/445#issuecomment-8082767531) compare statutory fine ranges. Take an ordinary Article 7 case involving a non-individual operator with no reduction below the statutory range. The no-gain band is CNY 50,000 to 500,000. For established positive gains `G`, compare `5G` using the [existing theorem](../../../../CnLaw/Findings/AdminRegsZ3Discoveries.lean#L362-L376). Below CNY 10,000 in gains the ceiling falls below the no-gain minimum. At CNY 10,000 the bands touch. At CNY 100,000 the ceilings coincide. This calculation compares a single fine and cannot determine the actual exercise of discretion.

### Two dates to check in a new case

1. **20 March 2026.** Articles 3, 7, 11 and 14 of [SAMR Order No. 118](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2026/art_53dd6551a84e4300babb0a8e6025fbb1.html) address direct attribution, overcharges or underpayments, refunds and unascertainable amounts. Amounts lawfully refunded count as gains and are excluded from confiscation. Check Article 16 of the pricing penalty provisions on repayment, public notices to locate payers and confiscation. When applying Article 14 to forgo a separate calculation or count only the ascertainable portion, check the investigation and approval by the principal official of the market regulator. Missing records alone cannot establish Article 18 unascertainability. The Hongjiang conduct occurred in 2025 and the decision in 2026. This account follows the grounds recorded in the decision.
2. **1 January 2027.** Article 11 of [SAMR Order No. 129](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2026/art_e1e110a177e14cc5b74fda00c814c3d6.html) includes the boundary of the lowest 30% of the range for a lighter fine. For CNY 50,000 to 500,000, the point is `50,000 + (500,000 − 50,000) × 30% = 185,000`. Item 8 in the earlier Hunan attachment uses less than CNY 185,000. CNY 184,999.99 meets both amount tests, CNY 185,000 meets only the new national test, and CNY 185,000.01 meets neither. Check the latest local guidelines and reasons stated in an ordinary-procedure decision under Articles 5, 8 and 10.

AI-assisted review of `0e054bda37fe` on 2 January 2027, pending independent legal review. The search covered public government and court pages since 2021, focusing on Guangdong and Hunan. It combined 价格欺诈, 违法所得无法确定, 无违法所得, 从轻 and 减轻 with 处罚决定书, then checked both decision numbers for reconsideration, litigation and corrections. No subsequent document changing these outcomes was verified.
