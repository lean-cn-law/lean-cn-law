## Do the two decisions on herbal decoction pieces show a fine over CNY 200,000 for low-value retail sales?

**Both authorities applied Article 117(2) of the Drug Administration Law. Both issued warnings and confiscated proceeds. Neither decision listed a separate fine.** One concerned use by a medical institution, the other production and sale. The question about a small retail transaction remains open.

[Community item 15](https://github.com/lean-cn-law/lean-cn-law/issues/444) uses a pharmacy selling goods valued at CNY 9,000. [Earlier review](https://github.com/lean-cn-law/lean-cn-law/pull/2722) compared the statutory ceilings. [Practice record 204](https://github.com/lean-cn-law/lean-cn-law/blob/f6f488f1d3e5323e8b32ae7dc947ad24d0f7c513/reports/practice-review/verdicts-726/verdicts.jsonl?plain=1#L204) asks for a retail case with goods worth less than 10,000 and an actual fine above 200,000 under paragraph 2. Keep goods value, confiscation and fine in separate fields.

### Fuxin, what does CNY 91,492 represent?

The [Fuxin market regulator's decision](https://scjg.fuxin.gov.cn/content/2023/805697.html) is dated 25 June 2023. The web page is dated 27 June. Document 阜市监罚告（2023）56号 is the prior notice of 21 June. The authority found that a hospital had used substandard drugs. It recorded an expert finding on 10 April of no effect on safety or efficacy. Applying Articles 119 and 117(2) of the [Drug Administration Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_b73ec9dabb2d468281d6c994b4bcdaf8.html), it ordered immediate correction and gave a warning. It separately confiscated unlawful proceeds under Article 28(2) of the [Administrative Penalty Law](https://nmca.miit.gov.cn/zwgk/zcwj/flfg/art/2021/art_c822683e0d1d483fa92252b393816750.html).

| Product in decision | Quantity sold and original price | Potential overstatement |
| --- | ---: | --- |
| Red ginseng slices | 33,000 g × 1.6 yuan/g = 52,800 yuan | Substituting the 35,000 g purchased adds 3,200 yuan |
| Schisandra fruit | 68,000 g × 0.569 yuan/g = 38,692 yuan | Rounding the price first to 0.57 yuan/g adds 68 yuan |

The sum matches the confiscation of 91,492. The payment instructions mention consequences for late payment of a fine. Article 72, paragraph 1, item 1 calculates the surcharge on a fine. That reminder supplies no fine amount. Sales receipts explain the proceeds, while the decision classifies the conduct as use of substandard drugs. The [Article 119 model](../../../../CnLaw/Semantics/Administrative/DrugAdministrationDisjoint/EnterpriseLiabilityDisjoint.lean#L53-L78) and [#3148](https://github.com/lean-cn-law/lean-cn-law/pull/3148) identify when a user falls under the retail penalty provisions. The hospital remains a user in this sample.

### Guangdong, can weight explain the confiscation?

The [Guangzhou](https://www.gz.gov.cn/zwgk/zdly/spypaq/xzcfxx/content/post_9096252.html) and [Yuexiu](https://www.yuexiu.gov.cn/yxdt/rdzt/zdlyxxgk/spypaq/xzcfxx/content/post_9112821.html) portals link to the same [decision, 粤药监药罚〔2023〕4001号](https://www.gz.gov.cn/attachment/7/7382/7382777/9096252.pdf). The number, date and attachment match. Count one decision by the Guangdong drug regulator, dated 1 June 2023.

- Pages 1–2 give a total of 180 kg of stiff silkworm (僵蚕) produced and sold, excluding retained samples. The 90.455 kg recalled plus 89.545 kg actually sold account for that total. Goods value was CNY 21,200.
- Pages 3–5 record immediate correction, a warning and confiscation of CNY 10,593.53. The portal's 1.059353 in units of 10,000 yuan matches. Allocating goods value by weight gives `21,200 × 89.545 ÷ 180`, or 10,546.41 to the nearest fen, 47.12 below the confiscation. The decision gives no transaction prices or calculation. The allocation fails to reproduce the amount. Actual transaction records would help.

The decision records failures under both appearance and identification. Experts found the product retained the characteristics of 僵蚕 and attributed noncompliance to detected starch. They found it substandard with no effect on safety or efficacy. Under [national guidance issued in 2022](https://yjj.sh.gov.cn/qtgzwj/20220225/d9a93da90a124defac82264549cd1c67.html), [Annex 1](https://yjj.sh.gov.cn/cmsres/57/573f68ddc058415b94c5b3c247046502/e82ec72ccbb37de48eb6e4929011c8bf.docx), items IV and V require checking origin, processing, exclusions and Article 98(3)(7). Item V lists appearance and tests (检查), requiring other failures to be ruled out for the latter. Item VII allows risk assessment and, where necessary, expert consultation. The decision does not explain how identification (鉴别) fits item V. Its reliance on paragraph 2 is clear. Its reasoning on item V remains incomplete in the public record.

### Fujian, what happens at a rounded excess of 30%?

The two 2023 cases predate this separate provincial rule. The [2025 Fujian guidance](https://yjj.scjgj.fujian.gov.cn/zwgk/gfxwj/2025/202506/t20250617_6928332.htm) (闽药监规〔2025〕1号), [issued text, pp. 3–5](https://yjj.scjgj.fujian.gov.cn/zwgk/zfxxgkzl/zc/xzgfxwj/202603/P020260302354603846045.pdf#page=3), puts moisture or loss on drying in Article 6 and ash in Article 7. In the [policy explanation](https://yjj.scjgj.fujian.gov.cn/zwgk/zcjd/bmzfwjjd/202506/t20250617_6928335.htm), the comparison table labels the row Article 6 but the revised text in that row starts with Article 7. The references here follow the issued text.

Article 9 calculates `(reported value − limit) ÷ limit × 100%` and rounds half up to the nearest integer. Borrowing 17.1% and 16.0% from the Fuxin decision for arithmetic alone gives a difference of 1.1 percentage points, a relative excess of 6.875%, rounded to 7%. This calculation does not assess the earlier decision.

Hold the limit at 16.00%. Assume the general conditions are satisfied. Consider only the upper end above a rounded excess of 20%, with evidence of no insect damage and the additional compliant test findings required by the second paragraph of Article 6.

| Hypothetical report | Rounded excess | Wording reached |
| --- | ---: | --- |
| 20.71% | 29% | Paragraph 2 permits a finding of no effect |
| 20.72% up to but excluding 20.88% | 30% | Paragraph 2 expressly includes 30%. The final paragraph requires a finding of an effect at “30%以上” |
| 20.88% | 31% | Above the paragraph 2 limit, within the final paragraph |

An inclusive reading of “以上” reaches both provisions at 30%. Paragraph 2 gives permission and the last paragraph imposes a duty. Reading the last threshold as strictly above 30% removes the overlap. Rounding extends the issue to raw excesses in `[29.5%, 30.5%)`. If the additional facts are missing, leave that condition open. Article 10 provides a process for difficult cases without expressly reconciling the endpoints. A decision applying this version or an explanation from the authority would help.

### What evidence would change the answer?

The [retail ceiling model](../../../../CnLaw/Findings/NationalAudit/Administrative.lean#L114-L139) compares `20 × max(CNY 10,000, goods value)` under paragraph 1 with CNY 500,000 under paragraph 2. The former is lower for goods worth less than 25,000. Paragraph 2 requires correction within a time limit and a warning. An additional fine of 100,000 to 500,000 is discretionary.

The narrower inquiry needs a single record showing retail conduct, application of paragraph 2, goods worth strictly less than 10,000 and a separate fine strictly above 200,000. Exactly 10,000 or exactly 200,000 fails the corresponding test. With one field missing and the rest satisfied, leave the result open. For cases governed by the [revised implementing regulations](https://da.jiangsu.gov.cn/art/2026/1/28/art_84619_11722794.html) effective 15 May 2026, also check Article 86 for the entity covered, compliance with incoming inspection and acceptance duties and sufficient evidence of lack of knowledge. Exemption from punishment under that article differs from a warning with no additional fine under Article 117(2).
