## A filing notice says “joint creditor”. Which role should the reader check?

Two Wuhan liquidation notices explain that a person who has yet to pay for the debtor cannot file a future recourse claim for the same debt once the creditor has filed the entire claim. The Chinese terms for the eligible applicants differ by one character.

| Administrator’s notice on the national enterprise bankruptcy information platform | Court accepting the case and location in notice | Wording for the applicant |
| --- | --- | --- |
| [Notice of 10 September 2026](https://pccz.court.gov.cn/pcajxxw/pcgg/ggxq?id=cf7376acf7cc4dfab6a9983505571bab) | Wuhan Qingshan District People’s Court, 18 August 2026, (2026) 鄂 0107 破申 16 号. Part III, table, item 3 | Guarantor of the debtor or another **joint and several debtor** (连带债务人) |
| [Announcement of 28 March 2026](https://pccz.court.gov.cn/pcajxxw/pcgg/ggxq?id=5e8f8277f88f4d66bc63228075810418) | Wuhan Intermediate People’s Court, 19 March 2026, (2026) 鄂 01 破申 12 号. Part IV, item 3 | Both sentences, before and after payment, refer to another **joint and several creditor** (连带债权人) |

Both paragraphs of Article 51 of the [Enterprise Bankruptcy Law](https://xzfy.moj.gov.cn/c/2021-01-06/487747.shtml) call for a guarantor or another joint and several debtor. Article 518 of the [Civil Code](https://ipc.court.gov.cn/zh-cn/news/view-371.html) distinguishes persons who can demand performance from persons obliged to perform. Joint creditors can still check their own original claims under Article 44 of the bankruptcy law and related provisions. Creditor status alone does not establish a future recourse claim under Article 51.

### Whose result would change?

Assume only the principal debtor is in bankruptcy. Neither applicant is a guarantor, neither has paid on the debtor’s behalf, and the original creditor has filed nothing. Vary only the status relevant to Article 51(2).

| Applicant | Statute and [existing model](../../../../CnLaw/Semantics/CivilCommercial/Bankruptcy/ClaimsAndCreditorsMeeting.lean#L475-L526) | If the March wording is applied literally |
| --- | --- | --- |
| Joint and several debtor with no corresponding creditor status | Qualifies | Omitted |
| Joint and several creditor with no corresponding debtor status | Does not qualify | Included |

Reproduce the comparison with the [three-valued operations](../../../../CnLaw/Kernel/Organization.lean#L45-L79). Encode negative, undetermined and established as 0, 1 and 2. Take guarantor status `S`, other joint debtor status `D`, joint creditor status `C`, payment for the debtor `P` and full filing by the original creditor `F`. Set `R = max(S,D)`. The current and future filing outputs are `min(R,P)` and `min(R,2-P,2-F)`. Substitute `C` for `D` and hold everything else fixed. With three values per input, at least one output changes in 56 of 243 combinations.

The notices establish the wording of the filing instructions. To check whether anyone filed an extra claim or missed one, examine the register, schedule of claims, creditors’ meeting records and judicial confirmation under Articles 57 and 58. The case acceptance numbers do not identify orders confirming claims.

### What if the guarantor has paid nothing and the creditor files only 60?

The [civil and commercial law review](https://github.com/lean-cn-law/lean-cn-law/issues/443#issuecomment-7935295609) raises the obsolete citation and partial filing. The [SPC announcement and provisions reproduced by the Changzhou Intermediate Court](https://fy.changzhou.gov.cn/html/czfy/2002/BQBJQCKD_0802/6845.html) identify Fa Shi [2002] No. 23, announced on 30 July 2002 and effective 1 September 2002. Article 55, item 9 cites [former Article 32 of the Guarantee Law](https://jjjcz.mee.gov.cn/djfg/gjflfg/fl/199506/t19950601_444164.html), which addressed participation in distributions and advance recourse where the creditor had filed no claim. Civil Code Article 1260 repealed that law on 1 January 2021.

Take a single claim of 100 and a guarantor who has paid nothing. Test each row separately against Article 51(2) of the Enterprise Bankruptcy Law, effective 1 June 2007. All figures are illustrative.

| Creditor’s filing | Former no-filing condition | Existing model for filing a future recourse claim |
| --- | --- | --- |
| Confirmed no filing | Met | Established |
| Only 60 filed | Not met | Established, full-filing exclusion not triggered |
| All 100 filed | Not met | Negative |
| Records missing, filing unknown | Unresolved | Undetermined |

Treating any filing as full filing would exclude the second row too early. The model has no amount field. An established result cannot determine whether the guarantor’s admitted amount is 40 or 100. Check the guarantee’s scope, overlap, timing and any supplementary filing under Article 56. [Practice record 78](https://github.com/lean-cn-law/lean-cn-law/blob/f6f488f1d3e5323e8b32ae7dc947ad24d0f7c513/reports/practice-review/verdicts-726/verdicts.jsonl?plain=1#L78) addresses whether a statutory basis for filing exists today. The historical cross-reference is verifiable. The admitted amount after partial filing still needs a decision on matching facts.

### What changes after payment or actual recovery?

- **Filing and recovery.** Article 51(1) concerns filing a recourse claim after payment for the debtor. Under Civil Code Article 700, check any agreement, the extent of liability discharged and the creditor’s interests. Under Article 23(2) of the [judicial interpretation on security](https://www.court.gov.cn/zixun/xiangqing/282721.html), a security provider cannot take the creditor’s place in receiving distributions before the creditor is paid in full. A provider who pays the creditor’s entire claim may take that place. Track partial payments separately. Filing 100 does not establish receipt of 100.
- **Return of excess.** On a claim of 100, assume the provider pays 40 and the creditor also receives 70 from the estate. The total is 110. Under the same paragraph, the provider can seek the excess of 10 from the creditor, within the 40 paid. Replace 70 with 60 and the excess is zero.
- **Non-filing and release.** Article 24 also requires actual or constructive knowledge of the bankruptcy, neither filing nor notice to the provider, and resulting inability to exercise advance recourse. Check the exception for the provider’s own fault. Release is limited to the amount potentially recoverable in the bankruptcy. Filing 60 cannot simply be treated as no filing.
- **Both parties in bankruptcy.** If both debtor and guarantor are in bankruptcy and the creditor files the full amount in each, see [Article 5 of the third bankruptcy interpretation](https://fgw.sh.gov.cn/cmsres/e7/e7bf737637c24cbead62ec419f79d3f6/6d67f5b5c1022694ddb3a54c3a0a1fa7.pdf#page=2) and the [existing two-estate analysis](https://github.com/lean-cn-law/lean-cn-law/pull/1180). Specific rules cap aggregate recovery and remove the guarantor’s recourse after performance in that setting.

AI-assisted review of lead `8803375cc242` on 2 January 2027, pending independent legal review. The search covered public court pages nationwide and the national enterprise bankruptcy information platform. It checked the 2002 announcement and document number, then searched notices and rulings since 2021 for 将来求偿权, 部分申报, 代替债权人 and 申报全部债权的除外. No final ruling resolving these status and partial-filing questions in the two cases was verified.
