## Four ten-day permits. Why does the renewal date fall before some decisions and after others?

Four temporary outdoor advertising permits in Haizhu, Guangzhou, ran from 20 to 29 November 2020. Counting back 30 days from 29 November gives 30 October. Two decisions came 21 days before that date. The other two came 10 and 11 days after it. **The length of the display period alone cannot tell us whether the holder had time to seek renewal after obtaining the permit.**

[Item 74 of the administrative law review](https://github.com/lean-cn-law/lean-cn-law/blob/b5f7e85512b2b1b5387ee05a87e07677a68d8050/reports/national_300_semantic_audit/04_administrative.md#L920-L930) assumes that ten days elapse between acquisition and expiry. [Practice record 494](https://github.com/lean-cn-law/lean-cn-law/blob/b5f7e85512b2b1b5387ee05a87e07677a68d8050/reports/practice-review/verdicts-726/verdicts.jsonl?plain=1#L494) uses a twenty-day example and asks whether renewal is available and whether a special deadline applies. Guangzhou supplies dates for individual decisions. Jiangmen has a provision expressly allowing an application to extend a short display. These are separate jurisdictions and separate inquiries.

### What can we calculate from the three Haizhu registers?

The district bureau published decisions for [1–23 October](https://www.haizhu.gov.cn/hzdt/ztlm/sdlyjczwgk/szfw/xzxk/content/mpost_6878896.html), [7–20 November](https://www.haizhu.gov.cn/hzdt/ztlm/sdlyjczwgk/szfw/content/post_6934431.html) and [19–31 December](https://www.haizhu.gov.cn/hzdt/ztlm/sdlyjczwgk/szfw/content/post_7014070.html). The three tables contain 11, 12 and 6 entries. Of 16 temporary outdoor advertising entries, the instrument titles identify seven temporary permits and nine notices. The table counts permits by document number. Omit the prefix 海城管临广准字〔2020〕 for the first five rows and 海城管临广2020- for the last two. All dates are in 2020 unless indicated.

| Number ending | Decision | Valid from | Valid through | Days inclusive | End less 30 days | Relative to decision |
| --- | --- | --- | --- | ---: | --- | --- |
| 10号 | 9 Oct | 20 Nov | 29 Nov | 10 | 30 Oct | 21 days later |
| 11号 | 9 Oct | 20 Nov | 29 Nov | 10 | 30 Oct | 21 days later |
| 18号 | 9 Nov | 20 Nov | 29 Nov | 10 | 30 Oct | 10 days earlier |
| 19号 | 10 Nov | 20 Nov | 29 Nov | 10 | 30 Oct | 11 days earlier |
| 20号 | 11 Nov | 15 Nov | 1 Dec | 17 | 1 Nov | 10 days earlier |
| 12-005 | 21 Dec | 24 Dec | 28 Dec | 5 | 28 Nov | 23 days earlier |
| 12-006 | 22 Dec | 31 Dec | 10 Jan 2021 | 11 | 11 Dec | 11 days earlier |

Using calendar-day differences, the calculated date precedes five decisions and follows two. Compare it with the start of validity and it precedes all seven. The registers give no actual date of acquisition, renewal request or outcome.

Under Article 50(1) of the [Administrative Licensing Law as amended in 2019](https://jtj.weihai.gov.cn/art/2026/4/17/art_25901_3882447.html), a holder seeking to renew a lawfully obtained licence ordinarily applies to the deciding authority thirty days before expiry, subject to other provisions in laws, regulations or rules. Article 44 separately gives the authority ten days from its decision to issue and serve the instrument or take the other listed steps. Article 82 specifies working days for periods governing the authority's implementation of licensing. The table assumes no fixed delivery lag. The counting rule for the applicant and the treatment of a filing on the boundary date remain open.

### Reproducing the calculation with three dates

Let `G` be the decision date, `S` the first day of validity and `E` the last. Convert each date to a day number. The lead time is `L = S − G`. The inclusive length in the table is `n = E − S + 1`.

- The signed difference is `(E − 30) − G = L + n − 31`. For a ten-day permit the two dates coincide at a lead time of 21 days. At 20 the calculated date is a day earlier, at 22 a day later.
- For no. 10, `L` is 42. For no. 18 it is 11. If acquisition comes `w` days after the decision, subtract `w` again. A negative value stays negative. A positive one still depends on the date of acquisition.
- The [repository theorem over integers](../../../../CnLaw/Findings/NationalAudit/Administrative.lean#L252-L260) uses `grantDay + validityDays − 30`. For comparison with the decision date, the second argument must be `E − G`. Entering `n` instead introduces an error of `L − 1` days, measured as correct date minus computed date. For no. 10 that would give 19 September, 41 days too early. Change both inputs when switching to the actual date of acquisition.

If expiry is ten days after acquisition, the calculated date is twenty days before acquisition. If acquisition is on the first day of a ten-day inclusive period, only nine days elapse. The calculated date is then twenty-one days earlier.

### Did the ordinary renewal provision in Guangzhou cover temporary permits?

The [city's explanation of Order 173](https://sfj.gz.gov.cn/ztlm/xzlf/gzjd/content/post_5883708.html) dates its entry into force to 1 June 2020. Compare Articles 15–18 on [PDF page 7](https://www.gz.gov.cn/attachment/0/89/89077/5881619.pdf#page=7) and [page 8](https://www.gz.gov.cn/attachment/0/89/89077/5881619.pdf#page=8) of the municipal gazette with Article 28 on [page 10](https://www.gz.gov.cn/attachment/0/89/89077/5881619.pdf#page=10).

- Article 15, paragraph 2 supports a broad reading. A person wishing to continue a display must apply to the original issuer 30 days before expiry. The issuer must decide before expiry, with renewal deemed granted if it fails to decide in time. That paragraph contains no express exception for temporary permits. Article 18 requires both instruments to state a duration.
- The surrounding provisions support separate treatment. Article 15, paragraph 1 sets a general ceiling of five years. Articles 16 and 17 address temporary permits separately. Qualifying displays for listed activities ordinarily require application five working days in advance. With complete materials, a decision is due within three working days of acceptance. The maximum duration is three months, except for major citywide events approved by the municipal government. Article 28 gives seven days to remove a display after expiry if it is discontinued or an extension was refused. Temporary displays have a separate three-day rule.

The five working days concern the initial application. To assess an extension we would need to know whether continued display is allowed, whether the authority handles it as renewal or a fresh application and what was actually filed.

### What exactly can be extended in Jiangmen?

Article 11 of the [2011 revision of the national urban appearance and environmental sanitation regulations](https://xzfg.moj.gov.cn/law/download?LawID=882&t=1778199810364&type=pdf#page=3) requires consent from the relevant municipal authority for large outdoor advertisements before the prescribed approval formalities. Both the [urban management bureau](https://www.jiangmen.gov.cn/bmpd/jmscsglhzhzfj/zwgk/tzgg/content/post_1889138.html) and the [housing bureau](https://www.jiangmen.gov.cn/bmpd/jmszfhcxjsj/ztzl/pfxxzl/fzzf/content/post_941753.html) publish the Jiangmen ordinance on outdoor advertising structures and signs, effective 1 December 2018. Check the geographical limits and special roadside rules in Articles 2 and 46 first.

| Facts to establish | Initial display | Extension and expiry |
| --- | --- | --- |
| Large structures under Articles 15–17 | Check the size standard separately. The written decision specifies the term. Depending on type it is one, three or five years, limited by the right to use the supporting site or structure | Apply thirty days in advance. At most two renewals of up to one year each. Remove within ten days after expiry without renewal |
| Temporary facilities for events under Articles 25–27 | The organiser applies seven days before the event. The county-level authority handles and answers the request within three working days of receipt. The term is at most ten days | A major event may qualify for up to two extensions of five days each on application. Remove the facilities and restore the site within three days after expiry |

A major event and a large structure require separate evidence. Ten initial days plus two five-day extensions give a ceiling of twenty days. Six plus four extra days exceed the individual limit. Four plus three plus three exceed the limit on the number of extensions. Even treating twenty days as a single inclusive period, the lead time must reach 11 days for the calculated date to fall on or after the decision. At the first request use the end date then authorised.

Article 27 allows an application without specifying the lead time there. [Jiangmen bureau notice 91 of 2019](https://www.jiangmen.gov.cn/bmpd/jmscsglhzhzfj/zwgk/tzgg/content/post_1536392.html) pairs it with the duty to remove under Article 42. These texts leave three points for proof in a particular case. Did the holder obtain an administrative licence? Does extension amount to renewal under Article 50? How does Article 17 apply to a large structure used temporarily? A further thirty-day rule concerned publishers renewing an outdoor advertising registration certificate with the original industry and commerce authority under Article 20 of [former Guangdong Order 187](https://www.jiangmen.gov.cn/bmpd/jmszfhcxjsj/ztzl/pfxxzl/fzzf/content/post_941757.html). The province listed it in annex 1, item 6 of the [2019 repeal decision](https://jsj.zs.gov.cn/zwgk/zcwj/gfxwj/content/post_1683445.html).

### What evidence would resolve the question?

[Section 3.3 of the existing review](general-admin-procedure-review-444.md) discusses sectoral rules. A [review of the proposed Article 50 model](https://github.com/lean-cn-law/lean-cn-law/pull/4168#pullrequestreview-6533567336) also flags short permits. The [code in that submission](https://github.com/lean-cn-law/lean-cn-law/blob/adc612c2c155666c1a2d96fdeb813a8b593ce8ed/CnLaw/Semantics/Administrative/Licensing/GeneralPrinciplesChangeAndFees.lean#L231-L269) treats ordinary timing, special provisions and failure to decide separately.

For **one permit number**, seek proof of acquisition, the display decision, the request with proof of receipt, and the response or evidence that no decision was made. Establish eligibility for renewal and any special rules before calculating a filing date. For paragraph 2 check for a relevant application and failure to decide by the applicable deadline. Article 51 also calls for checking the special procedures in its section. A negative difference alone establishes neither forfeiture, mandatory acceptance nor deemed renewal. The dates and the allocation of functions between provisions are verifiable. A complete individual file is still needed.
