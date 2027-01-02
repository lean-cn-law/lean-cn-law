## How can a fine of CNY 19,999.99 for unlicensed labour dispatch be checked?

Assume a single ordinary fine for established unlicensed labour dispatch, positive unlawful proceeds, amounts in whole fen and no legally required restitution. With proceeds of 10,000 yuan, a fine of 19,999.99 fits the national range of one to five times proceeds. Yet **no positive amount of proceeds produces that fine** under the four bands in Shijiazhuang's 2022 text. Check which version the authority used and any reason for a departure.

The [initial review](https://github.com/lean-cn-law/lean-cn-law/issues/446#issuecomment-7793471206) flagged the top-up to 10,000 for small amounts. A [check of the municipal originals](https://github.com/lean-cn-law/lean-cn-law/issues/446#issuecomment-7795336112) verified the clause and the retention list. [A subsequent comment](https://github.com/lean-cn-law/lean-cn-law/issues/446#issuecomment-7795870577) examined the power to set discretionary criteria. [Practice record 342](https://github.com/lean-cn-law/lean-cn-law/blob/f6f488f1d3e5323e8b32ae7dc947ad24d0f7c513/reports/practice-review/verdicts-726/verdicts.jsonl?plain=1#L342) compares the national ceilings. This note works backwards from a fine and compares the provincial and municipal texts with four enforcement records.

### Separate the amounts

Article 57(2) of the [Labour Contract Law as amended in 2012](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193025/content.html) sets the licensing requirement. Under Article 92(1), as applicable from 1 July 2013, the authority orders the business to stop. It confiscates unlawful proceeds and imposes a fine of one to five times the proceeds. Without proceeds, a fine up to 50,000 is discretionary. Paragraph 2 separately provides for per-person fines. Check how proceeds were calculated, restitution and any grounds for mitigation or exemption under [Articles 28 and 32–34 of the Administrative Penalty Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/tzsbs/art/2023/art_3712fbfaaed942b3b6b66f14d5288723.html). The [current-law model](../../../../CnLaw/Semantics/Social/LaborContract/LaborDispatchFine.lean#L36-L50) leaves unknown proceeds for review.

For proceeds of 1,999.99 yuan, keep the confiscation of that amount separate. The ordinary national fine ceiling is 9,999.95. The municipal top-up yields 10,000. The repository's [proposed amendment](../../../../CnLaw/Semantics/Social/LaborContract/LaborDispatchFinePatched.lean#L85-L96) retains confiscation and would make the fine optional with a ceiling of 50,000. This proposal supplies no current authority for a fine.

### Which amounts can the four bands produce?

The [municipal notice No. 1 of 2022](https://rsj.sjz.gov.cn/columns/353a053e-aeea-4332-b1f0-012dfdadcc4d/202209/27/49bc7ef3-c687-4556-9371-656bd893b046.html) includes [Articles 13 and 15 of the rules](https://rsj.sjz.gov.cn/atm/7/20220927112143539.pdf#page=9) and [Article 26 of the standards](https://rsj.sjz.gov.cn/atm/7/20220927112143539.pdf#page=32). Proceeds of exactly 10,000, 30,000 and 50,000 enter the next band. Both fine endpoints count. In the first band, take one to two times proceeds and raise any result below 10,000 to 10,000. Page 1, entry 3 of the [2026 municipal retention list](https://rsj.sjz.gov.cn/columns/353a053e-aeea-4332-b1f0-012dfdadcc4d/202609/03/4a818e30-6e1d-4a19-9980-de5688554ca6.html) identifies the notice.

Let `g` be confirmed positive proceeds and `F` one fine. Figures are in yuan. Assume every whole fen in each interval is available and set aside individual adjustments.

| Proceeds `g` | Fine at the stated proceeds | All fines as proceeds vary within the band |
| --- | --- | --- |
| 0.01 to 9,999.99 | 10,000 to `max(10,000, 2g)` | 10,000 to 19,999.98 |
| 10,000 to 29,999.99 | `2g` to `3g` | 20,000 to 89,999.97 |
| 30,000 to 49,999.99 | `3g` to `4g` | 90,000 to 199,999.96 |
| From 50,000 | `4g` to `5g` | From 200,000 |

In the first band, proceeds of 9,999.99 cover the whole row. Within each later band, one more fen of proceeds raises the lower endpoint by at most four fen, while the previous interval is at least 10,000 yuan wide. Adjacent intervals overlap. That leaves just six missing amounts at or above 10,000.

- 19,999.99 yuan.
- 89,999.98 and 89,999.99 yuan.
- 199,999.97, 199,999.98 and 199,999.99 yuan.

Requiring the same proceeds to satisfy the national range leaves these six gaps unchanged. The first row's example still covers its entire range. All other rows stay within one to five times proceeds. **Once proceeds are known, use that figure.** In the first band a fine after the top-up fits the national range exactly when `g ≥ 2,000`. At 2,000 the ceiling just reaches 10,000.

### Why the version matters

[Hebei notice No. 3 of 2021](https://xushui.gov.cn/cms/view/uploadfile/20240628174320389.pdf#page=1) also contains the top-up in [Article 30 of its standards](https://xushui.gov.cn/cms/view/uploadfile/20240628174320389.pdf#page=32) and [the continuation](https://xushui.gov.cn/cms/view/uploadfile/20240628174320389.pdf#page=33). Its three bands end with a range of three to five times proceeds. The city splits the range again at 50,000. For proceeds of 45,000, a fine of 199,999.99 lies strictly between the provincial endpoints of 135,000 and 225,000 and exceeds the city's ceiling of 180,000.

[Articles 14–16 of the provincial rules](https://xushui.gov.cn/cms/view/uploadfile/20240628174320389.pdf#page=9) include the upper endpoint and exclude lower endpoints other than the bottom of the discretion scale. The term is five years from 15 October 2021. Check separately how the endpoint convention applies to proceeds and to multipliers. The example avoids both sets of endpoints. For cases after mid-October 2026, check for a renewal or replacement. [Luancheng's item 65, table entry 28](https://www.luancheng.gov.cn/columns/6f63fbc7-901e-4be7-8338-6f03e8a2cf04/202402/26/20fe55ff-5f31-45d2-bf59-303e32388322.html) also lists three bands. Neither that compilation nor the municipal retention list establishes a provincial extension.

Without proceeds, the provincial text permits a fine of 10,000 and the city permits a fine up to 10,000. Check the separate circumstances in [Article 26 as published by Qiaoxi District](https://www.sjzqx.gov.cn/columns/14fc8be0-bf64-43da-8ec4-500f938a56e6/202608/07/ac6cf1f0-34cf-4919-a702-164dd7c99254.html), including obstruction preventing verification and serious consequences. A blank amount proves none of these facts.

### What the four records show

| Place and record | Proceeds confiscated (yuan) | Fine (yuan) | Check |
| --- | ---: | ---: | --- |
| [Guangming, Shenzhen, cases 1 and 4](https://www.szgm.gov.cn/gmrlzyj/gkmlpt/content/12/12923/post_12923616.html) | 2,049 and 7,098.03 | 6,147 and 28,392.12 | Three and four times proceeds. Totals are 8,196 and 35,490.15. Case 1 mentions licensing in the decision summary and separately reproduces Article 92(1) for the penalty |
| [Enping, case 1 published by Jiangmen](https://www.kaiping.gov.cn/kpsrlzyhshbzj/xxfb/zscd/content/post_3533448.html) | 8,289.08 | 16,578.16 | Exactly double. Denial of the licence application is separate |
| [Haidian, Beijing, decision of 18 September 2025](https://rsj.beijing.gov.cn/xxgk/tzgg/202603/t20260331_4570554.html) | 279,647.60 | 838,942.80 | Three times proceeds. The notice reports correction of the conduct and noncompliance with the penalty decision |

All four fit the national range. Both Guangming cases and the Enping case involve proceeds below 10,000. These records concern their own jurisdictions. Shijiazhuang's bands cannot be used to judge them.

[Hebei's rules on setting and administering discretion criteria](https://sft.hebei.gov.cn/system/2023/07/14/030236630.shtml) took effect on 1 August 2023. Under Articles 7, 20 and 21, check the tiers and ranges set by the higher authority and the criteria cited in the enforcement document. In cases of manifest inappropriateness, clear unfairness or changed circumstances, a departure from the authority's own criteria calls for approval by its principal officer or a record of collective deliberation. For a departure from a superior authority's criteria, check approval by that authority. The statutory range still governs.

AI-assisted review of `69c40fd583d9` on 2 January 2027. Searches of government publications since July 2013 covered criteria, retention lists and enforcement records. Terms included both notice numbers, unlicensed labour dispatch, unlawful proceeds, top-ups and fines. The search did not establish a provincial renewal or identify a Shijiazhuang decision applying the top-up below 2,000 of proceeds. Application across levels and effects in individual cases await independent legal review.
